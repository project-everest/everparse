#include "OrderedPair.h"

static uint8_t OrderedPairValidateOrderedPairCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);

static uint8_t OrderedPairValidateOrderedPairCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
  size_t fieldStartOrderedPair = slPos[0];
  BOOLEAN hasBytesForLesser = ((size_t)4 <= (slLen - fieldStartOrderedPair));
  if (!(hasBytesForLesser)) {
    (void)(errorHandlerFn("_orderedPair", "lesser", EverParse3dErrorReasonOfResult(EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA), EverParse3dLegacyKind(EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA), ctxt, slBase, (uint64_t)fieldStartOrderedPair));
    return EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  else {
    slPos[0] = (fieldStartOrderedPair + (size_t)4);
    uint32_t lesser = EverParse3dReadUint32(slBase, fieldStartOrderedPair);
    /* Validating field greater */
    size_t fieldStartOrderedPair1 = slPos[0];
    /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
    BOOLEAN hasBytesForGreaterRefinement = ((size_t)4 <= (slLen - fieldStartOrderedPair1));
    uint8_t resultAfterOrderedPair;
    if (hasBytesForGreaterRefinement) {
      /* reading field_value */
      slPos[0] = (fieldStartOrderedPair1 + (size_t)4);
      uint32_t greaterRefinement = EverParse3dReadUint32(slBase, fieldStartOrderedPair1);
      /* start: checking constraint */
      BOOLEAN greaterRefinementConstraintIsOk = (lesser <= greaterRefinement);
      /* end: checking constraint */
      if (greaterRefinementConstraintIsOk) {
        resultAfterOrderedPair = EVERPARSE_STATUS_SUCCESS;
      }
      else {
        resultAfterOrderedPair = EVERPARSE_STATUS_ERROR_CONSTRAINT_FAILED;
      }
    }
    else {
      resultAfterOrderedPair = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
    }
    if (resultAfterOrderedPair != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("_orderedPair", "greater.refinement", EverParse3dErrorReasonOfResult(resultAfterOrderedPair), EverParse3dLegacyKind(resultAfterOrderedPair), ctxt, slBase, (uint64_t)fieldStartOrderedPair1));
    }
    return resultAfterOrderedPair;
  }
}

uint64_t OrderedPairValidateOrderedPair(uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = OrderedPairValidateOrderedPairCore(ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}


