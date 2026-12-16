#include "EnumConstraint.h"

static uint8_t EnumConstraintValidateEnumConstraintCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);

static uint8_t EnumConstraintValidateEnumConstraintCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  size_t fieldStartEnumConstraint = slPos[0];
  /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
  BOOLEAN hasBytesForCol = ((size_t)4 <= (slLen - fieldStartEnumConstraint));
  uint8_t resultAfterEnumConstraint;
  if (!(hasBytesForCol)) {
    resultAfterEnumConstraint = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  else {
    slPos[0] = (fieldStartEnumConstraint + (size_t)4);
    uint32_t col = EverParse3dReadUint32(slBase, fieldStartEnumConstraint);
    BOOLEAN colConstraintIsOk = (((col == ENUMCONSTRAINT_RED) || (col == ENUMCONSTRAINT_GREEN)) || (col == ENUMCONSTRAINT_BLUE));
    if (!(colConstraintIsOk)) {
      resultAfterEnumConstraint = EVERPARSE_STATUS_ERROR_CONSTRAINT_FAILED;
    }
    else {
      /* Validating field x */
      size_t fieldStartEnumConstraint1 = slPos[0];
      /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
      BOOLEAN hasBytesForXRefinement = ((size_t)4 <= (slLen - fieldStartEnumConstraint1));
      uint8_t resultAfterEnumConstraint_1;
      if (hasBytesForXRefinement) {
        /* reading field_value */
        slPos[0] = (fieldStartEnumConstraint1 + (size_t)4);
        uint32_t xRefinement = EverParse3dReadUint32(slBase, fieldStartEnumConstraint1);
        /* start: checking constraint */
        BOOLEAN xRefinementConstraintIsOk = ((xRefinement == (uint32_t)0) || (col == ENUMCONSTRAINT_GREEN));
        /* end: checking constraint */
        if (xRefinementConstraintIsOk) {
          resultAfterEnumConstraint_1 = EVERPARSE_STATUS_SUCCESS;
        }
        else {
          resultAfterEnumConstraint_1 = EVERPARSE_STATUS_ERROR_CONSTRAINT_FAILED;
        }
      }
      else {
        resultAfterEnumConstraint_1 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
      }
      if (resultAfterEnumConstraint_1 != EVERPARSE_STATUS_SUCCESS) {
        (void)(errorHandlerFn("_enum_constraint", "x.refinement", EverParse3dErrorReasonOfResult(resultAfterEnumConstraint_1), EverParse3dLegacyKind(resultAfterEnumConstraint_1), ctxt, slBase, (uint64_t)fieldStartEnumConstraint1));
      }
      resultAfterEnumConstraint = resultAfterEnumConstraint_1;
    }
  }
  if (resultAfterEnumConstraint != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("_enum_constraint", "col", EverParse3dErrorReasonOfResult(resultAfterEnumConstraint), EverParse3dLegacyKind(resultAfterEnumConstraint), ctxt, slBase, (uint64_t)fieldStartEnumConstraint));
  }
  return resultAfterEnumConstraint;
}

uint64_t EnumConstraintValidateEnumConstraint(uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = EnumConstraintValidateEnumConstraintCore(ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}


