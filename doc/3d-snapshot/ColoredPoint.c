#include "ColoredPoint.h"

static uint8_t ColoredPointValidateColoredPoint1Core(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static uint8_t ColoredPointValidateColoredPoint2Core(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);

static uint8_t ColoredPointValidateColoredPoint1Core(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  size_t fieldStartColoredPoint1 = slPos[0];
  BOOLEAN hasBytesForColor = ((size_t)5 <= (slLen - fieldStartColoredPoint1));
  uint8_t resultAfterColoredPoint1;
  if (hasBytesForColor) {
    slPos[0] = (fieldStartColoredPoint1 + (size_t)5);
    resultAfterColoredPoint1 = EVERPARSE_STATUS_SUCCESS;
  }
  else {
    resultAfterColoredPoint1 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  if (resultAfterColoredPoint1 != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("_coloredPoint1", "color", EverParse3dErrorReasonOfResult(resultAfterColoredPoint1), EverParse3dLegacyKind(resultAfterColoredPoint1), ctxt, slBase, (uint64_t)fieldStartColoredPoint1));
  }
  return resultAfterColoredPoint1;
}

uint64_t ColoredPointValidateColoredPoint1(uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = ColoredPointValidateColoredPoint1Core(ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}

static uint8_t ColoredPointValidateColoredPoint2Core(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  size_t fieldStartColoredPoint2 = slPos[0];
  BOOLEAN hasBytesForPt = ((size_t)5 <= (slLen - fieldStartColoredPoint2));
  uint8_t resultAfterColoredPoint2;
  if (hasBytesForPt) {
    slPos[0] = (fieldStartColoredPoint2 + (size_t)5);
    resultAfterColoredPoint2 = EVERPARSE_STATUS_SUCCESS;
  }
  else {
    resultAfterColoredPoint2 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  if (resultAfterColoredPoint2 != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("_coloredPoint2", "pt", EverParse3dErrorReasonOfResult(resultAfterColoredPoint2), EverParse3dLegacyKind(resultAfterColoredPoint2), ctxt, slBase, (uint64_t)fieldStartColoredPoint2));
  }
  return resultAfterColoredPoint2;
}

uint64_t ColoredPointValidateColoredPoint2(uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = ColoredPointValidateColoredPoint2Core(ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}


