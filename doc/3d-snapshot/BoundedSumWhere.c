#include "BoundedSumWhere.h"

static uint8_t BoundedSumWhereValidateBoundedSumCore(uint32_t bound, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);

static uint8_t BoundedSumWhereValidateBoundedSumCore(uint32_t bound, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  size_t fieldStartBoundedSum = slPos[0];
  /* Validating field __precondition */
  BOOLEAN preconditionConstraintIsOk = (bound <= (uint32_t)1729);
  uint8_t resultAfterBoundedSum;
  if (!(preconditionConstraintIsOk)) {
    resultAfterBoundedSum = EVERPARSE_STATUS_ERROR_CONSTRAINT_FAILED;
  }
  else {
    /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
    size_t fieldStartBoundedSum1 = slPos[0];
    BOOLEAN hasBytesForLeft = ((size_t)4 <= (slLen - fieldStartBoundedSum1));
    if (!(hasBytesForLeft)) {
      (void)(errorHandlerFn("_boundedSum", "left", EverParse3dErrorReasonOfResult(EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA), EverParse3dLegacyKind(EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA), ctxt, slBase, (uint64_t)fieldStartBoundedSum1));
      resultAfterBoundedSum = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
    }
    else {
      slPos[0] = (fieldStartBoundedSum1 + (size_t)4);
      uint32_t left = EverParse3dReadUint32(slBase, fieldStartBoundedSum1);
      /* Validating field right */
      size_t fieldStartBoundedSum2 = slPos[0];
      /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
      BOOLEAN hasBytesForRightRefinement = ((size_t)4 <= (slLen - fieldStartBoundedSum2));
      uint8_t resultAfterBoundedSum_1;
      if (hasBytesForRightRefinement) {
        /* reading field_value */
        slPos[0] = (fieldStartBoundedSum2 + (size_t)4);
        uint32_t rightRefinement = EverParse3dReadUint32(slBase, fieldStartBoundedSum2);
        /* start: checking constraint */
        BOOLEAN rightRefinementConstraintIsOk = ((left <= bound) && (rightRefinement <= (bound - left)));
        /* end: checking constraint */
        if (rightRefinementConstraintIsOk) {
          resultAfterBoundedSum_1 = EVERPARSE_STATUS_SUCCESS;
        }
        else {
          resultAfterBoundedSum_1 = EVERPARSE_STATUS_ERROR_CONSTRAINT_FAILED;
        }
      }
      else {
        resultAfterBoundedSum_1 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
      }
      if (resultAfterBoundedSum_1 != EVERPARSE_STATUS_SUCCESS) {
        (void)(errorHandlerFn("_boundedSum", "right.refinement", EverParse3dErrorReasonOfResult(resultAfterBoundedSum_1), EverParse3dLegacyKind(resultAfterBoundedSum_1), ctxt, slBase, (uint64_t)fieldStartBoundedSum2));
      }
      resultAfterBoundedSum = resultAfterBoundedSum_1;
    }
  }
  if (resultAfterBoundedSum != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("_boundedSum", "__precondition", EverParse3dErrorReasonOfResult(resultAfterBoundedSum), EverParse3dLegacyKind(resultAfterBoundedSum), ctxt, slBase, (uint64_t)fieldStartBoundedSum));
  }
  return resultAfterBoundedSum;
}

uint64_t BoundedSumWhereValidateBoundedSum(uint32_t bound, uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = BoundedSumWhereValidateBoundedSumCore(bound, ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}


