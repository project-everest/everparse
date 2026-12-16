#include "HelloWorld.h"

static uint8_t HelloWorldValidatePointCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);

static uint8_t HelloWorldValidatePointCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  size_t fieldStartPoint = slPos[0];
  BOOLEAN hasBytesForX = ((size_t)4 <= (slLen - fieldStartPoint));
  uint8_t resultAfterPoint;
  if (hasBytesForX) {
    slPos[0] = (fieldStartPoint + (size_t)4);
    resultAfterPoint = EVERPARSE_STATUS_SUCCESS;
  }
  else {
    resultAfterPoint = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  if (resultAfterPoint != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("_point", "x", EverParse3dErrorReasonOfResult(resultAfterPoint), EverParse3dLegacyKind(resultAfterPoint), ctxt, slBase, (uint64_t)fieldStartPoint));
  }
  return resultAfterPoint;
}

uint64_t HelloWorldValidatePoint(uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = HelloWorldValidatePointCore(ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}


