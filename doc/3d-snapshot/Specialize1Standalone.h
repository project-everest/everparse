#ifndef __SPECIALIZE1STANDALONE_H
#define __SPECIALIZE1STANDALONE_H

#include <stdint.h>
#include <stdlib.h>
#include <stdbool.h>
#include <string.h>

#include "EverParse.h"
#include "EverParseEndianness.h"

#ifdef __cplusplus
extern "C" {
#endif


uint64_t Specialize1standaloneValidateR(BOOLEAN requestor32, EVERPARSE_COPY_BUFFER_T destS, EVERPARSE_COPY_BUFFER_T destT, uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start);


#ifdef __cplusplus
}
#endif
#endif

