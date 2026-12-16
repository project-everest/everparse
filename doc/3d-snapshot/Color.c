#include "Color.h"

static uint8_t ColorValidateColoredPointCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);

static uint8_t ColorValidateColoredPointCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  /* Validating field col */
  size_t fieldStartColoredPoint = slPos[0];
  /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
  BOOLEAN hasBytesForColRefinement = ((size_t)4 <= (slLen - fieldStartColoredPoint));
  uint8_t resultAfterColoredPoint;
  if (hasBytesForColRefinement) {
    /* reading field_value */
    slPos[0] = (fieldStartColoredPoint + (size_t)4);
    uint32_t colRefinement = EverParse3dReadUint32(slBase, fieldStartColoredPoint);
    /* start: checking constraint */
    BOOLEAN colRefinementConstraintIsOk = ((COLOR_RED == colRefinement) || ((COLOR_GREEN == colRefinement) || (COLOR_BLUE == colRefinement)));
    /* end: checking constraint */
    if (colRefinementConstraintIsOk) {
      resultAfterColoredPoint = EVERPARSE_STATUS_SUCCESS;
    }
    else {
      resultAfterColoredPoint = EVERPARSE_STATUS_ERROR_CONSTRAINT_FAILED;
    }
  }
  else {
    resultAfterColoredPoint = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  if (resultAfterColoredPoint != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("_coloredPoint", "col.refinement", EverParse3dErrorReasonOfResult(resultAfterColoredPoint), EverParse3dLegacyKind(resultAfterColoredPoint), ctxt, slBase, (uint64_t)fieldStartColoredPoint));
  }
  if (resultAfterColoredPoint != EVERPARSE_STATUS_SUCCESS) {
    return resultAfterColoredPoint;
  }
  else {
    size_t fieldStartColoredPoint1 = slPos[0];
    BOOLEAN hasBytesForX = ((size_t)8 <= (slLen - fieldStartColoredPoint1));
    uint8_t resultAfterColoredPoint1;
    if (hasBytesForX) {
      slPos[0] = (fieldStartColoredPoint1 + (size_t)8);
      resultAfterColoredPoint1 = EVERPARSE_STATUS_SUCCESS;
    }
    else {
      resultAfterColoredPoint1 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
    }
    if (resultAfterColoredPoint1 != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("_coloredPoint", "x", EverParse3dErrorReasonOfResult(resultAfterColoredPoint1), EverParse3dLegacyKind(resultAfterColoredPoint1), ctxt, slBase, (uint64_t)fieldStartColoredPoint1));
    }
    return resultAfterColoredPoint1;
  }
}

uint64_t ColorValidateColoredPoint(uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = ColorValidateColoredPointCore(ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}


