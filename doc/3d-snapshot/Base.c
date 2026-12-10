#include "Base.h"

static uint8_t BaseValidateUlongCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos, size_t *pos);
static uint8_t BaseValidatePairCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);

static uint8_t BaseValidateUlongCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos, size_t *pos) {
  size_t streamPositionAtMissing = slPos[0];
  size_t offsetOfMissing = pos[0];
  /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
  size_t offsetBeforeMissing = pos[0];
  size_t positionBeforeMissing = slPos[0];
  BOOLEAN hasBytesForMissing;
  if (offsetBeforeMissing <= (slLen - positionBeforeMissing)) {
    hasBytesForMissing = (4 <= ((slLen - positionBeforeMissing) - offsetBeforeMissing));
  }
  else {
    hasBytesForMissing = FALSE;
  }
  uint8_t resultAfterMissing;
  if (hasBytesForMissing) {
    pos[0] = (offsetBeforeMissing + 4);
    resultAfterMissing = EVERPARSE_STATUS_SUCCESS;
  }
  else {
    resultAfterMissing = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  if (resultAfterMissing != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("___ULONG", "missing", EverParse3dErrorReasonOfResult(resultAfterMissing), EverParse3dLegacyKind(resultAfterMissing), ctxt, slBase, ((uint64_t)streamPositionAtMissing + (uint64_t)offsetOfMissing)));
  }
  return resultAfterMissing;
}

uint64_t BaseValidateUlong(uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  size_t lookahead = 0;
  uint8_t status = BaseValidateUlongCore(ctxt, handler, input, len, &cursor, &lookahead);
  uint64_t position;
  if (status == EVERPARSE_STATUS_SUCCESS) {
    position = (start + (uint64_t)lookahead);
  }
  else {
    position = start;
  }
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}

static uint8_t BaseValidatePairCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  size_t fieldStartPair = slPos[0];
  BOOLEAN hasBytesForFirst = ((size_t)8 <= (slLen - fieldStartPair));
  uint8_t resultAfterPair;
  if (hasBytesForFirst) {
    slPos[0] = (fieldStartPair + (size_t)8);
    resultAfterPair = EVERPARSE_STATUS_SUCCESS;
  }
  else {
    resultAfterPair = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  if (resultAfterPair != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("_Pair", "first", EverParse3dErrorReasonOfResult(resultAfterPair), EverParse3dLegacyKind(resultAfterPair), ctxt, slBase, (uint64_t)fieldStartPair));
  }
  return resultAfterPair;
}

uint64_t BaseValidatePair(uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = BaseValidatePairCore(ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}


