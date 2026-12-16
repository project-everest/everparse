#include "ReadPair.h"

static uint8_t ReadPairValidatePairCore(uint32_t *x, uint32_t *y, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);

static uint8_t ReadPairValidatePairCore(uint32_t *x, uint32_t *y, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  /* Validating field first */
  size_t fieldStartPair = slPos[0];
  /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
  BOOLEAN hasBytesForFirst = ((size_t)4 <= (slLen - fieldStartPair));
  uint8_t resultAfterPair;
  if (hasBytesForFirst) {
    slPos[0] = (fieldStartPair + (size_t)4);
    uint32_t first = EverParse3dReadUint32(slBase, fieldStartPair);
    x[0] = first;
    if (TRUE) {
      resultAfterPair = EVERPARSE_STATUS_SUCCESS;
    }
    else {
      resultAfterPair = EVERPARSE_STATUS_ERROR_ACTION_FAILED;
    }
  }
  else {
    resultAfterPair = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  if (resultAfterPair != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("_Pair", "first", EverParse3dErrorReasonOfResult(resultAfterPair), EverParse3dLegacyKind(resultAfterPair), ctxt, slBase, (uint64_t)fieldStartPair));
  }
  if (resultAfterPair != EVERPARSE_STATUS_SUCCESS) {
    return resultAfterPair;
  }
  else {
    /* Validating field second */
    size_t fieldStartPair1 = slPos[0];
    /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
    BOOLEAN hasBytesForSecond = ((size_t)4 <= (slLen - fieldStartPair1));
    uint8_t resultAfterPair1;
    if (hasBytesForSecond) {
      slPos[0] = (fieldStartPair1 + (size_t)4);
      uint32_t second = EverParse3dReadUint32(slBase, fieldStartPair1);
      y[0] = second;
      if (TRUE) {
        resultAfterPair1 = EVERPARSE_STATUS_SUCCESS;
      }
      else {
        resultAfterPair1 = EVERPARSE_STATUS_ERROR_ACTION_FAILED;
      }
    }
    else {
      resultAfterPair1 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
    }
    if (resultAfterPair1 != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("_Pair", "second", EverParse3dErrorReasonOfResult(resultAfterPair1), EverParse3dLegacyKind(resultAfterPair1), ctxt, slBase, (uint64_t)fieldStartPair1));
    }
    return resultAfterPair1;
  }
}

uint64_t ReadPairValidatePair(uint32_t *x, uint32_t *y, uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = ReadPairValidatePairCore(x, y, ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}


