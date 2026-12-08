#ifndef __PROBE_EXTERNALAPI_H
#define __PROBE_EXTERNALAPI_H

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
extern BOOLEAN ProbeInit(const char *, uint64_t, EVERPARSE_COPY_BUFFER_T);
extern BOOLEAN ProbeAndCopyAlt(uint64_t, uint64_t, uint64_t, uint64_t, EVERPARSE_COPY_BUFFER_T);
extern uint64_t UlongToPtr(uint32_t);



#ifdef __cplusplus
}
#endif
#endif

