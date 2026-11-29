import CoreGeisha.Escape

namespace CoreGeisha

inductive ScopeAllocKind where
  | array | bytes | string
  deriving Repr, BEq

inductive ScopeAllocStrategy where
  | stack (capacity : Nat)
  | scratch (capacity : Nat)
  | free
  deriving Repr, BEq

private def scalarStorageBytes : Ty → Option Nat
  | .void | .bool | .char => some 1
  | .int | .float32 => some 4
  | .int64 | .float => some 8
  | _ => none

/-- Only the dumper's reserved names denote trusted allocation and borrow primitives. -/
def scopeBuiltin (name : Ident) : Option String :=
  match name.splitOn "$" with
  | ["", "gs", "scope", builtin] => some builtin
  | ["", "gs", "scope", builtin, suffix] =>
    if suffix.toNat?.isSome then some builtin else none
  | _ => none

private def arrayStrategy (width : Nat) : Expr → ScopeAllocStrategy
  | .lit (.int n) =>
    let bytes := 8 + width * n.toInt.toNat
    if 0 ≤ n.toInt ∧ bytes ≤ 256 then .stack bytes else .free
  | _ => .scratch 256

private def scopedArrayAllocation (externs : List ExternDecl) (f : Ident) (n : Expr) :
    Option (ScopeAllocKind × ScopeAllocStrategy) :=
  match externs.find? (fun d : ExternDecl => d.name == f) with
  | some d =>
    match d.retTy with
    | .mutArray element =>
      match scalarStorageBytes element with
      | some width => some (.array, arrayStrategy width n)
      | none => none
    | _ => none
  | none => none

def scopeAllocation (externs : List ExternDecl) : Expr → Option (ScopeAllocKind × ScopeAllocStrategy)
  | .bin .strConcat _ _ => some (.string, .scratch 256)
  | .applyDir f (n :: rest) =>
    match scopeBuiltin f, rest with
    | some "strConcat", [_] | some "strSlice", [_, _] => some (.string, .scratch 256)
    | some "ptrAllocBytes", [] =>
      match n with
      | .lit (.int n) =>
        if 0 ≤ n.toInt then
          some (.bytes, if n.toInt ≤ 256 then .stack n.toInt.toNat else .free)
        else none
      | _ => some (.bytes, .scratch 256)
    | some "arrayNew", [_] | some "arrayNewZeroed", [] => scopedArrayAllocation externs f n
    | _, _ => none
  | _ => none

def scopeBorrow (kind : ScopeAllocKind) (fn : Ident) (index : Nat) : Bool :=
  match kind, scopeBuiltin fn with
  | .array, some name =>
    index == 0 && ["arrayLen", "arrayGet", "arraySet", "arrayClearSlot"].contains name
  | .bytes, some name => index == 0 && ["ptrByteAt", "ptrSetByte"].contains name
  | .string, some name =>
    (index == 0 && ["strLen", "strByteAt", "strSlice", "printLn"].contains name)
      || (index < 2 && name == "strConcat")
  | _, _ => false

private def stringBin : BinOp → Bool
  | .strConcat | .eqStr | .neStr | .ltStr | .leStr | .gtStr | .geStr => true
  | _ => false

mutual
def scopedUses (kind : ScopeAllocKind) (x : Ident) : Expr → Bool
  | .applyDir f args => scopedArguments kind x f 0 args
  | .bin op left right =>
    let borrow := kind == .string && stringBin op
    ((borrow && asVar? left == some x) || scopedUses kind x left)
      && ((borrow && asVar? right == some x) || scopedUses kind x right)
  | .let_ y value body => y != x && scopedUses kind x value && scopedUses kind x body
  | .if_ c t e => scopedUses kind x c && scopedUses kind x t && scopedUses kind x e
  | .while_ c b => scopedUses kind x c && scopedUses kind x b
  | .match_ s arms => scopedUses kind x s && scopedArms kind x arms
  | .makeData _ _ es | .tuple es | .block es | .concPrim _ es => scopedTerms kind x es
  | .apply f es => scopedUses kind x f && scopedTerms kind x es
  | .un _ e | .getTag e | .cellNew e | .cellGet e | .spawn e | .await e => scopedUses kind x e
  | .cellSet lhs rhs => scopedUses kind x lhs && scopedUses kind x rhs
  | .var y => y != x
  | .lam m ps ret body => !((freeVars (.lam m ps ret body)).contains x)
  | .lit _ | .loc _ | .taskRef _ | .syncRef _ _ | .trap _ => true

def scopedArguments (kind : ScopeAllocKind) (x f : Ident) (i : Nat) : List Expr → Bool
  | [] => true
  | e :: es =>
    ((scopeBorrow kind f i && asVar? e == some x) || scopedUses kind x e)
      && scopedArguments kind x f (i + 1) es

def scopedTerms (kind : ScopeAllocKind) (x : Ident) : List Expr → Bool
  | [] => true
  | e :: es => scopedUses kind x e && scopedTerms kind x es

def scopedArms (kind : ScopeAllocKind) (x : Ident) : List (Pat × Expr) → Bool
  | [] => true
  | (p, e) :: es =>
    !((patBoundNames p).contains x) && scopedUses kind x e && scopedArms kind x es
end

def checkScopeLet (externs : List ExternDecl) (kind : ScopeAllocKind)
    (strategy : ScopeAllocStrategy) (x : Ident) (init body : Expr) : Bool :=
  scopeAllocation externs init == some (kind, strategy) && scopedUses kind x body

/-- An array admitted by the checker has a layout with no traced GC edges. -/
theorem scoped_array_needs_scalar_element
    {externs : List ExternDecl} {binding : Ident} {length : Expr}
    {strategy : ScopeAllocStrategy}
    (h : scopedArrayAllocation externs binding length = some (.array, strategy)) :
    ∃ d elem width, externs.find? (·.name == binding) = some d
      ∧ d.retTy = .mutArray elem ∧ scalarStorageBytes elem = some width := by
  unfold scopedArrayAllocation at h
  split at h <;> try contradiction
  rename_i d hd
  split at h <;> try contradiction
  rename_i elem hty
  split at h <;> try contradiction
  rename_i width hscalar
  exact ⟨d, elem, width, hd, hty, hscalar⟩

theorem scoped_argument_requires_borrow {kind : ScopeAllocKind} {x f : Ident}
    {i : Nat} {before after : List Expr}
    (h : scopedArguments kind x f i (before ++ .var x :: after) = true) :
    scopeBorrow kind f (i + before.length) = true := by
  induction before generalizing i with
  | nil =>
    simp [scopedArguments, scopedUses, asVar?] at h
    simpa using h.1
  | cons a rest ih =>
    simp only [List.cons_append, scopedArguments, Bool.and_eq_true] at h
    have hrest := ih h.2
    simpa [Nat.add_assoc, Nat.add_comm 1 rest.length] using hrest

theorem array_stack_capacity_covers_payload (n : Int32) (width capacity : Nat)
    (h : arrayStrategy width (.lit (.int n)) = .stack capacity) :
    0 ≤ n.toInt ∧ 8 + width * n.toInt.toNat = capacity ∧ capacity ≤ 256 := by
  by_cases hb : 0 ≤ n.toInt ∧ 8 + width * n.toInt.toNat ≤ 256
  · have hsize : 8 + width * n.toInt.toNat = capacity := by
      simpa only [arrayStrategy, ite_eq_left hb, ScopeAllocStrategy.stack.injEq] using h
    exact ⟨hb.1, hsize, hsize ▸ hb.2⟩
  · simp only [arrayStrategy, ite_eq_right hb, reduceCtorEq] at h

/-- Lowering the adaptive slot has three outcomes. Only raw allocations can
    preserve the legacy GC path on a negative signed size. Array guards and
    string sizing otherwise supply a nonnegative byte count. -/
inductive ScratchPlacement where
  | legacyGc | slot | ownedHeap
  deriving Repr, DecidableEq

def scratchPlacement (capacity : Nat) (bytes : Int) : ScratchPlacement :=
  if bytes < 0 then .legacyGc
  else if bytes ≤ capacity then .slot
  else .ownedHeap

def ScratchPlacement.releaseOnExit : ScratchPlacement → Bool
  | .ownedHeap => true
  | .slot | .legacyGc => false

theorem scratch_slot_in_bounds (capacity : Nat) (bytes : Int)
    (h : scratchPlacement capacity bytes = .slot) :
    0 ≤ bytes ∧ bytes ≤ capacity := by
  unfold scratchPlacement at h
  split at h <;> try contradiction
  rename_i hn
  split at h <;> try contradiction
  rename_i hcap
  exact ⟨Int.not_lt.mp hn, hcap⟩

theorem scratch_release_iff_owned (capacity : Nat) (bytes : Int) :
    (scratchPlacement capacity bytes).releaseOnExit = true ↔ (capacity : Int) < bytes := by
  unfold scratchPlacement
  split
  · simp only [ScratchPlacement.releaseOnExit, Bool.false_eq_true, false_iff]
    omega
  · split <;> simp [ScratchPlacement.releaseOnExit, *] <;> omega

theorem scratch_gc_fallback_is_not_released (capacity : Nat) (bytes : Int) (h : bytes < 0) :
    scratchPlacement capacity bytes = .legacyGc ∧
      (scratchPlacement capacity bytes).releaseOnExit = false := by
  simp [scratchPlacement, ScratchPlacement.releaseOnExit, h]

/-- The accepted fragment of memory operations. A borrow can read or change
    bytes. A scope exit drops the private block and has no observable output. -/
inductive AtomicOp where
  | load (offset : Nat)
  | store (offset : Nat) (value : UInt8)
  deriving Repr

def atomicStep : AtomicOp → Array UInt8 → Array UInt8 × Option UInt8
  | .load n, bytes => (bytes, bytes[n]?)
  | .store n value, bytes => (bytes.setIfInBounds n value, none)

def runAtomicOps (ops : List AtomicOp) (bytes : Array UInt8) : Array UInt8 × List (Option UInt8) :=
  match ops with
  | [] => (bytes, [])
  | op :: rest =>
    let (next, value) := atomicStep op bytes
    let (last, values) := runAtomicOps rest next
    (last, value :: values)

inductive ScopedFault where
  | dangling | doubleFree
  deriving Repr

inductive ScopedEvent where
  | use (op : AtomicOp)
  | release
  deriving Repr

def scopedStep (state : Option (Array UInt8)) :
    ScopedEvent → Except ScopedFault (Option (Array UInt8) × Option UInt8)
  | .use op =>
    match state with
    | none => .error .dangling
    | some bytes =>
      let (next, value) := atomicStep op bytes
      .ok (some next, value)
  | .release =>
    match state with
    | none => .error .doubleFree
    | some _ => .ok (none, none)

def runScoped (state : Option (Array UInt8)) :
    List ScopedEvent → Except ScopedFault (Option (Array UInt8) × List (Option UInt8))
  | [] => .ok (state, [])
  | e :: rest => do
    let (next, value) ← scopedStep state e
    let (last, values) ← runScoped next rest
    pure (last, value :: values)

/-- Every sequence of direct borrows followed by the single lexical exit
    completes without a lifetime fault. The reads agree with heap execution. -/
theorem scoped_borrows_simulate_heap (bytes : Array UInt8) (ops : List AtomicOp) :
    runScoped (some bytes) (ops.map ScopedEvent.use ++ [.release]) =
      .ok (none, (runAtomicOps ops bytes).2 ++ [none]) := by
  induction ops generalizing bytes with
  | nil => rfl
  | cons op rest ih =>
    cases h : atomicStep op bytes with
    | mk next value =>
      simp [runScoped, scopedStep, runAtomicOps, h, Bind.bind, Except.bind, ih next] <;> rfl


/-- Each iteration gets a fresh lifetime, including when the physical slot
    is reused. No borrow from a previous iteration is carried in the trace. -/
theorem scoped_loop_iterations_safe (iterations : List (Array UInt8 × List AtomicOp)) :
    ∀ item ∈ iterations, runScoped (some item.1) (item.2.map ScopedEvent.use ++ [.release]) =
      .ok (none, (runAtomicOps item.2 item.1).2 ++ [none]) := by
  intro item _
  exact scoped_borrows_simulate_heap item.1 item.2

theorem release_before_last_use_is_dangling :
    runScoped (some #[0]) [.release, .use (.load 0)] = .error .dangling := rfl

theorem release_twice_is_double_free :
    runScoped (some #[0]) [.release, .release] = .error .doubleFree := rfl

theorem returned_scope_pointer_is_rejected :
    scopedUses .array "buffer" (.var "buffer") = false := by decide

theorem scope_used_as_array_store_value_is_rejected :
    scopedUses .array "buffer"
      (.applyDir "$gs$scope$arraySet" [.var "destination", .lit (.int 0), .var "buffer"]) =
      false := by
  have h : scopeBorrow .array "$gs$scope$arraySet" 2 = false := by
    unfold scopeBorrow
    split <;> simp
  simp [scopedUses, scopedArguments, asVar?, h]

end CoreGeisha
