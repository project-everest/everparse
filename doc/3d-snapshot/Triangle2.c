#include "Triangle2.h"

static uint8_t Triangle2ValidateTriangleCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);

static uint8_t Triangle2ValidateTriangleCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  /* Validating field corners */
  size_t fieldStartTriangle = slPos[0];
  BOOLEAN hasBytesFor = ((size_t)12 <= (slLen - fieldStartTriangle));
  uint8_t resultAfterTriangle;
  if (hasBytesFor) {
    slPos[0] = (fieldStartTriangle + (size_t)12);
    resultAfterTriangle = EVERPARSE_STATUS_SUCCESS;
  }
  else {
    resultAfterTriangle = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  if (resultAfterTriangle != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("_triangle", "corners", EverParse3dErrorReasonOfResult(resultAfterTriangle), EverParse3dLegacyKind(resultAfterTriangle), ctxt, slBase, (uint64_t)fieldStartTriangle));
  }
  return resultAfterTriangle;
}

uint64_t Triangle2ValidateTriangle(uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = Triangle2ValidateTriangleCore(ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}


