#include "Derived.h"

static uint8_t DerivedValidateTripleCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static uint8_t DerivedValidateQuadCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);

static uint8_t DerivedValidateTripleCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  size_t fieldStartTriple = slPos[0];
  BOOLEAN hasBytesForPair = ((size_t)12 <= (slLen - fieldStartTriple));
  uint8_t resultAfterTriple;
  if (hasBytesForPair) {
    slPos[0] = (fieldStartTriple + (size_t)12);
    resultAfterTriple = EVERPARSE_STATUS_SUCCESS;
  }
  else {
    resultAfterTriple = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  if (resultAfterTriple != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("_Triple", "pair", EverParse3dErrorReasonOfResult(resultAfterTriple), EverParse3dLegacyKind(resultAfterTriple), ctxt, slBase, (uint64_t)fieldStartTriple));
  }
  return resultAfterTriple;
}

uint64_t DerivedValidateTriple(uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = DerivedValidateTripleCore(ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}

static uint8_t DerivedValidateQuadCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  size_t fieldStartQuad = slPos[0];
  BOOLEAN hasBytesFor12 = ((size_t)16 <= (slLen - fieldStartQuad));
  uint8_t resultAfterQuad;
  if (hasBytesFor12) {
    slPos[0] = (fieldStartQuad + (size_t)16);
    resultAfterQuad = EVERPARSE_STATUS_SUCCESS;
  }
  else {
    resultAfterQuad = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  if (resultAfterQuad != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("_Quad", "_12", EverParse3dErrorReasonOfResult(resultAfterQuad), EverParse3dLegacyKind(resultAfterQuad), ctxt, slBase, (uint64_t)fieldStartQuad));
  }
  return resultAfterQuad;
}

uint64_t DerivedValidateQuad(uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = DerivedValidateQuadCore(ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}


