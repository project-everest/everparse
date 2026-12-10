#include "GetFieldPtr.h"

static uint8_t GetFieldPtrValidateTCore(uint8_t **out, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static uint8_t GetFieldPtrValidateTactCore(uint8_t **out, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);

static uint8_t GetFieldPtrValidateTCore(uint8_t **out, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  /* Validating field f1 */
  size_t fieldStartT = slPos[0];
  BOOLEAN hasBytesFor = ((size_t)10 <= (slLen - fieldStartT));
  uint8_t resultAfterT;
  if (hasBytesFor) {
    slPos[0] = (fieldStartT + (size_t)10);
    resultAfterT = EVERPARSE_STATUS_SUCCESS;
  }
  else {
    resultAfterT = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  if (resultAfterT != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("_T", "f1", EverParse3dErrorReasonOfResult(resultAfterT), EverParse3dLegacyKind(resultAfterT), ctxt, slBase, (uint64_t)fieldStartT));
  }
  if (resultAfterT != EVERPARSE_STATUS_SUCCESS) {
    return resultAfterT;
  }
  else {
    /* Validating field f2 */
    size_t fieldStartT1 = slPos[0];
    size_t fieldStartF2 = slPos[0];
    size_t fieldStartT2 = slPos[0];
    BOOLEAN hasBytesFor1 = ((size_t)20 <= (slLen - fieldStartT2));
    uint8_t resultAfterT1;
    if (hasBytesFor1) {
      slPos[0] = (fieldStartT2 + (size_t)20);
      resultAfterT1 = EVERPARSE_STATUS_SUCCESS;
    }
    else {
      resultAfterT1 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
    }
    if (resultAfterT1 != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("_T", "f2.base", EverParse3dErrorReasonOfResult(resultAfterT1), EverParse3dLegacyKind(resultAfterT1), ctxt, slBase, (uint64_t)fieldStartT2));
    }
    uint8_t resultAfterT2;
    if (resultAfterT1 == EVERPARSE_STATUS_SUCCESS) {
      size_t startPosSz = (size_t)(uint64_t)fieldStartF2;
      uint8_t *hd = (slBase + startPosSz);
      out[0] = hd;
      if (TRUE) {
        resultAfterT2 = EVERPARSE_STATUS_SUCCESS;
      }
      else {
        resultAfterT2 = EVERPARSE_STATUS_ERROR_ACTION_FAILED;
      }
    }
    else {
      resultAfterT2 = resultAfterT1;
    }
    if (resultAfterT2 != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("_T", "f2", EverParse3dErrorReasonOfResult(resultAfterT2), EverParse3dLegacyKind(resultAfterT2), ctxt, slBase, (uint64_t)fieldStartT1));
    }
    return resultAfterT2;
  }
}

uint64_t GetFieldPtrValidateT(uint8_t **out, uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = GetFieldPtrValidateTCore(out, ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}

static uint8_t GetFieldPtrValidateTactCore(uint8_t **out, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  /* Validating field f1 */
  size_t fieldStartTact = slPos[0];
  BOOLEAN hasBytesFor = ((size_t)10 <= (slLen - fieldStartTact));
  uint8_t resultAfterTact;
  if (hasBytesFor) {
    slPos[0] = (fieldStartTact + (size_t)10);
    resultAfterTact = EVERPARSE_STATUS_SUCCESS;
  }
  else {
    resultAfterTact = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  if (resultAfterTact != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("_TAct", "f1", EverParse3dErrorReasonOfResult(resultAfterTact), EverParse3dLegacyKind(resultAfterTact), ctxt, slBase, (uint64_t)fieldStartTact));
  }
  if (resultAfterTact != EVERPARSE_STATUS_SUCCESS) {
    return resultAfterTact;
  }
  else {
    /* Validating field f2 */
    size_t fieldStartTact1 = slPos[0];
    size_t fieldStartF2 = slPos[0];
    size_t fieldStartTact2 = slPos[0];
    BOOLEAN hasBytesFor1 = ((size_t)20 <= (slLen - fieldStartTact2));
    uint8_t resultAfterTact1;
    if (hasBytesFor1) {
      slPos[0] = (fieldStartTact2 + (size_t)20);
      resultAfterTact1 = EVERPARSE_STATUS_SUCCESS;
    }
    else {
      resultAfterTact1 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
    }
    if (resultAfterTact1 != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("_TAct", "f2.base", EverParse3dErrorReasonOfResult(resultAfterTact1), EverParse3dLegacyKind(resultAfterTact1), ctxt, slBase, (uint64_t)fieldStartTact2));
    }
    uint8_t resultAfterTact2;
    if (resultAfterTact1 == EVERPARSE_STATUS_SUCCESS) {
      size_t startPosSz = (size_t)(uint64_t)fieldStartF2;
      uint8_t *hd = (slBase + startPosSz);
      out[0] = hd;
      if (TRUE) {
        resultAfterTact2 = EVERPARSE_STATUS_SUCCESS;
      }
      else {
        resultAfterTact2 = EVERPARSE_STATUS_ERROR_ACTION_FAILED;
      }
    }
    else {
      resultAfterTact2 = resultAfterTact1;
    }
    if (resultAfterTact2 != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("_TAct", "f2", EverParse3dErrorReasonOfResult(resultAfterTact2), EverParse3dLegacyKind(resultAfterTact2), ctxt, slBase, (uint64_t)fieldStartTact1));
    }
    return resultAfterTact2;
  }
}

uint64_t GetFieldPtrValidateTact(uint8_t **out, uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = GetFieldPtrValidateTactCore(out, ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}


