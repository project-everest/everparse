#include "BoundedSumConst.h"

static uint8_t BoundedSumConstValidateBoundedSumCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);

static uint8_t BoundedSumConstValidateBoundedSumCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
  size_t fieldStartBoundedSum = slPos[0];
  BOOLEAN hasBytesForLeft = ((size_t)4 <= (slLen - fieldStartBoundedSum));
  if (!(hasBytesForLeft)) {
    (void)(errorHandlerFn("_boundedSum", "left", EverParse3dErrorReasonOfResult(EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA), EverParse3dLegacyKind(EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA), ctxt, slBase, (uint64_t)fieldStartBoundedSum));
    return EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  else {
    slPos[0] = (fieldStartBoundedSum + (size_t)4);
    uint32_t left = EverParse3dReadUint32(slBase, fieldStartBoundedSum);
    /* Validating field right */
    size_t fieldStartBoundedSum1 = slPos[0];
    /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
    BOOLEAN hasBytesForRightRefinement = ((size_t)4 <= (slLen - fieldStartBoundedSum1));
    uint8_t resultAfterBoundedSum;
    if (hasBytesForRightRefinement) {
      /* reading field_value */
      slPos[0] = (fieldStartBoundedSum1 + (size_t)4);
      uint32_t rightRefinement = EverParse3dReadUint32(slBase, fieldStartBoundedSum1);
      /* start: checking constraint */
      BOOLEAN rightRefinementConstraintIsOk = ((left <= (uint32_t)42) && (rightRefinement <= ((uint32_t)42 - left)));
      /* end: checking constraint */
      if (rightRefinementConstraintIsOk) {
        resultAfterBoundedSum = EVERPARSE_STATUS_SUCCESS;
      }
      else {
        resultAfterBoundedSum = EVERPARSE_STATUS_ERROR_CONSTRAINT_FAILED;
      }
    }
    else {
      resultAfterBoundedSum = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
    }
    if (resultAfterBoundedSum != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("_boundedSum", "right.refinement", EverParse3dErrorReasonOfResult(resultAfterBoundedSum), EverParse3dLegacyKind(resultAfterBoundedSum), ctxt, slBase, (uint64_t)fieldStartBoundedSum1));
    }
    return resultAfterBoundedSum;
  }
}

uint64_t BoundedSumConstValidateBoundedSum(uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = BoundedSumConstValidateBoundedSumCore(ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}


