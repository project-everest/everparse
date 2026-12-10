#include "PointArch_32_64.h"

static inline uint8_t PointArch3264ValidateIntCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static uint8_t PointArch3264ValidatePointCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);

static inline uint8_t PointArch3264ValidateIntCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  #if defined(ARCH64)
  {
    /* Validating field x */
    size_t fieldStartInt = slPos[0];
    /* Checking that we have enough space for a UINT64, i.e., 8 bytes */
    BOOLEAN hasBytesForX = ((size_t)8 <= (slLen - fieldStartInt));
    uint8_t resultAfterInt;
    if (hasBytesForX) {
      slPos[0] = (fieldStartInt + (size_t)8);
      resultAfterInt = EVERPARSE_STATUS_SUCCESS;
    }
    else {
      resultAfterInt = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
    }
    if (resultAfterInt != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("_INT", "x", EverParse3dErrorReasonOfResult(resultAfterInt), EverParse3dLegacyKind(resultAfterInt), ctxt, slBase, (uint64_t)fieldStartInt));
    }
    return resultAfterInt;
  }
  #else
  {
    /* Validating field x */
    size_t fieldStartInt_1 = slPos[0];
    /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
    BOOLEAN hasBytesForX_1 = ((size_t)4 <= (slLen - fieldStartInt_1));
    uint8_t resultAfterInt_1;
    if (hasBytesForX_1) {
      slPos[0] = (fieldStartInt_1 + (size_t)4);
      resultAfterInt_1 = EVERPARSE_STATUS_SUCCESS;
    }
    else {
      resultAfterInt_1 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
    }
    if (resultAfterInt_1 != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("_INT", "x", EverParse3dErrorReasonOfResult(resultAfterInt_1), EverParse3dLegacyKind(resultAfterInt_1), ctxt, slBase, (uint64_t)fieldStartInt_1));
    }
    return resultAfterInt_1;
  }
  #endif
}

static uint8_t PointArch3264ValidatePointCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  /* Validating field x */
  size_t fieldStartPoint = slPos[0];
  uint8_t resultAfterPoint = PointArch3264ValidateIntCore(ctxt, errorHandlerFn, slBase, slLen, slPos);
  if (resultAfterPoint != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("_POINT", "x", EverParse3dErrorReasonOfResult(resultAfterPoint), EverParse3dLegacyKind(resultAfterPoint), ctxt, slBase, (uint64_t)fieldStartPoint));
  }
  if (resultAfterPoint != EVERPARSE_STATUS_SUCCESS) {
    return resultAfterPoint;
  }
  else {
    /* Validating field y */
    size_t fieldStartPoint1 = slPos[0];
    uint8_t resultAfterPoint1 = PointArch3264ValidateIntCore(ctxt, errorHandlerFn, slBase, slLen, slPos);
    if (resultAfterPoint1 != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("_POINT", "y", EverParse3dErrorReasonOfResult(resultAfterPoint1), EverParse3dLegacyKind(resultAfterPoint1), ctxt, slBase, (uint64_t)fieldStartPoint1));
    }
    return resultAfterPoint1;
  }
}

uint64_t PointArch3264ValidatePoint(uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = PointArch3264ValidatePointCore(ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}


