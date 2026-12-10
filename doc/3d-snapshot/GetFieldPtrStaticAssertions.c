#include <stddef.h>
#include <stdint.h>
#include "GetFieldPtrBase.h"
typedef uint8_t UINT8;
typedef uint16_t UINT16;
typedef uint32_t UINT32;
typedef uint64_t UINT64;
#define EVERPARSE_STATIC_ASSERT(e) typedef char __EVERPARSE_STATIC_ASSERT__[(e)?1:-1];
EVERPARSE_STATIC_ASSERT(sizeof(S) == 30);
EVERPARSE_STATIC_ASSERT(offsetof(S, f1) == 0);
EVERPARSE_STATIC_ASSERT(offsetof(S, f2) == 10);
