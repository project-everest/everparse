#ifndef __PROBE_H
#define __PROBE_H

#include <stdint.h>
#include <stdlib.h>
#include <stdbool.h>
#include <string.h>

#include "EverParse.h"
#include "EverParseEndianness.h"

#ifdef __cplusplus
extern "C" {
#endif


uint64_t ProbeValidateS(EVERPARSE_COPY_BUFFER_T dest, uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start);
uint64_t ProbeValidateU(EVERPARSE_COPY_BUFFER_T destS, EVERPARSE_COPY_BUFFER_T destT, uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start);
uint64_t ProbeValidateV(EVERPARSE_COPY_BUFFER_T destS, EVERPARSE_COPY_BUFFER_T destT, uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start);
uint64_t ProbeValidateIndirect(uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start);
uint64_t ProbeValidateI(EVERPARSE_COPY_BUFFER_T dest, uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start);
uint64_t ProbeValidateMultiProbe(EVERPARSE_COPY_BUFFER_T destT1, EVERPARSE_COPY_BUFFER_T destT2, uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start);
uint64_t ProbeValidateMaybeT(EVERPARSE_COPY_BUFFER_T dest, uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start);
uint64_t ProbeValidateCoercePtr(EVERPARSE_COPY_BUFFER_T dest, uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start);
uint64_t ProbeValidateProbeOnly(uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start);
uint64_t ProbeValidateBothEntrypoints(uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start);
uint64_t ProbeValidateNamedPlainEp(uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start);
uint64_t ProbeValidateNamedProbeEp(uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start);
uint64_t ProbeValidateNamedBothEp(uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start);


#ifdef __cplusplus
}
#endif
#endif

