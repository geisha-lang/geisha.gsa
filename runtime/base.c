#include "include/sdrvalue.h"
#include "include/gc.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void printLn(const char *s, void *fv)
{
    (void)fv;
    if (s == NULL) {
        puts("");
    } else {
        puts(s);
    }
    fflush(stdout);
}

void sdr_print_ln(const void *s, void *fv)
{
    (void)fv;
    if (s != NULL) {
        int64_t len = 0;
        memcpy(&len, s, sizeof(len));
        if (len > 0) {
            (void)fwrite((const char *)s + 8, 1, (size_t)len, stdout);
        }
    }
    putchar('\n');
    fflush(stdout);
}

void putChar(const char c, void *fv)
{
    (void)fv;
    putchar((unsigned char)c);
    fflush(stdout);
}

void putNumber(const int64_t n, void *fv)
{
    (void)fv;
    printf("%" PRId64, n);
    fflush(stdout);
}

void putFloat(const double f, void *fv)
{
    (void)fv;
    printf("%g", f);
    fflush(stdout);
}

void putF32(const float f, void *fv)
{
    (void)fv;
    printf("%g", (double)f);
    fflush(stdout);
}

int32_t sdr_fmt_f64(double f, char *buf, int32_t cap)
{
    if (buf == NULL || cap <= 0) return 0;
    uint64_t bits = 0;
    memcpy(&bits, &f, sizeof(bits));
    const char *special = NULL;
    if ((bits & 0x7FF0000000000000ULL) == 0x7FF0000000000000ULL) {
        if ((bits & 0x000FFFFFFFFFFFFFULL) != 0ULL) {
            special = "NaN";
        } else {
            special = (bits >> 63) ? "-inf" : "inf";
        }
    } else if ((bits & 0x7FFFFFFFFFFFFFFFULL) == 0ULL) {
        special = (bits >> 63) ? "-0.0" : "0.0";
    }
    if (special != NULL) {
        int32_t n = (int32_t)strlen(special);
        if (n > cap) n = cap;
        memcpy(buf, special, (size_t)n);
        return n;
    }

    char tmp[64];
    int n = snprintf(tmp, sizeof(tmp) - 4, "%.15g", f);
    for (int i = 0; i < n; i++) {
        if (tmp[i] == ',') tmp[i] = '.';
    }
    if (n <= 0 || strtod(tmp, NULL) != f) {
        n = snprintf(tmp, sizeof(tmp) - 4, "%.17g", f);
        for (int i = 0; i < n; i++) {
            if (tmp[i] == ',') tmp[i] = '.';
        }
    }
    if (n <= 0) return 0;

    int has_dot_or_exp = 0;
    for (int i = 0; i < n; i++) {
        char c = tmp[i];
        if (c == '.' || c == 'e' || c == 'E') {
            has_dot_or_exp = 1;
            break;
        }
    }
    if (!has_dot_or_exp && (size_t)(n + 2) < sizeof(tmp)) {
        tmp[n++] = '.';
        tmp[n++] = '0';
        tmp[n] = '\0';
    }
    int32_t out_n = (n > cap) ? cap : (int32_t)n;
    memcpy(buf, tmp, (size_t)out_n);
    return out_n;
}

int32_t sdr_str_cmp(const char *a, const char *b)
{
    if (a == b) return 0;
    if (a == NULL) return -1;
    if (b == NULL) return 1;
    int r = strcmp(a, b);
    return (r < 0) ? -1 : (r > 0 ? 1 : 0);
}

int32_t sdr_str_cmp_len(const void *a, const void *b)
{
    if (a == b) return 0;
    if (a == NULL) return -1;
    if (b == NULL) return 1;
    int64_t la = 0;
    int64_t lb = 0;
    memcpy(&la, a, sizeof(la));
    memcpy(&lb, b, sizeof(lb));
    if (la < 0) la = 0;
    if (lb < 0) lb = 0;
    int64_t min_len = (la < lb) ? la : lb;
    if (min_len > 0) {
        int r = memcmp((const char *)a + 8, (const char *)b + 8, (size_t)min_len);
        if (r != 0) return (r < 0) ? -1 : 1;
    }
    return (la < lb) ? -1 : (la > lb ? 1 : 0);
}

void sdr_match_fail(void)
{
    fprintf(stderr, "Runtime error: non-exhaustive pattern match failed\n");
    abort();
}

void sdr_bounds_fail64(int64_t idx, int64_t len)
{
    fprintf(stderr, "Runtime error: array index %lld out of bounds (length %lld)\n",
            (long long)idx, (long long)len);
    abort();
}

void sdr_div_zero_fail(void)
{
    fprintf(stderr, "Runtime error: integer division or remainder by zero\n");
    abort();
}

static void sdr_write_len_str_stderr(const char *prefix, const void *msg, const char *fallback)
{
    fputs(prefix, stderr);
    if (msg != NULL) {
        int64_t len = 0;
        memcpy(&len, msg, sizeof(len));
        if (len > 0) {
            (void)fwrite((const char *)msg + 8, 1, (size_t)len, stderr);
        }
    } else {
        fputs(fallback, stderr);
    }
    fputc('\n', stderr);
    fflush(stderr);
}

void sdr_contract_fail(const char *msg)
{
    fprintf(stderr, "Contract error: %s\n", msg ? msg : "assertion failed");
    abort();
}

void sdr_contract_fail_len(const void *msg)
{
    sdr_write_len_str_stderr("Contract error: ", msg, "assertion failed");
    abort();
}

void sdr_panic(const char *msg)
{
    fprintf(stderr, "Panic: %s\n", msg ? msg : "explicit panic");
    abort();
}

void sdr_panic_len(const void *msg)
{
    sdr_write_len_str_stderr("Panic: ", msg, "explicit panic");
    abort();
}

void *sdr_ptr_from_int(int64_t addr)
{
    if (addr == 0)
        return NULL;
#if UINTPTR_MAX < UINT64_MAX
    if ((uint64_t)addr > (uint64_t)UINTPTR_MAX)
        return NULL;
#endif
    return (void *)(uintptr_t)addr;
}

void sdr_main_report_err(const char *msg)
{
    fprintf(stderr, "error: %s\n", msg ? msg : "main returned Err");
}

void sdr_main_report_err_len(const void *msg)
{
    sdr_write_len_str_stderr("error: ", msg, "main returned Err");
}
