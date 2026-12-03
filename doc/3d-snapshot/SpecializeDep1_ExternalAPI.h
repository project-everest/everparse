#ifndef __SPECIALIZEDEP1_EXTERNALAPI_H
#define __SPECIALIZEDEP1_EXTERNALAPI_H

#include <stdint.h>
#include <stdlib.h>
#include <stdbool.h>
#include <string.h>

#include "EverParse.h"
#include "EverParseEndianness.h"

#ifdef __cplusplus
extern "C" {
#endif

extern BOOLEAN ProbeAndCopy(uint64_t, uint64_t, uint64_t, uint64_t, EVERPARSE_COPY_BUFFER_T);
extern uint8_t ProbeAndReadU8(BOOLEAN *, uint64_t, uint64_t, EVERPARSE_COPY_BUFFER_T);
extern BOOLEAN WriteU8(uint8_t, uint64_t, EVERPARSE_COPY_BUFFER_T);
extern uint32_t ProbeAndReadU32(BOOLEAN *, uint64_t, uint64_t, EVERPARSE_COPY_BUFFER_T);
extern BOOLEAN WriteU32(uint32_t, uint64_t, EVERPARSE_COPY_BUFFER_T);
extern BOOLEAN WriteU64(uint64_t, uint64_t, EVERPARSE_COPY_BUFFER_T);
extern BOOLEAN ProbeInit(const char *, uint64_t, EVERPARSE_COPY_BUFFER_T);
extern uint64_t UlongToPtr(uint32_t);



#ifdef __cplusplus
}
#endif
#endif

