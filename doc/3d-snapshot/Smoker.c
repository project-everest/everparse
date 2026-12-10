#include "Smoker.h"

static uint8_t SmokerValidateSmokerCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);

static uint8_t SmokerValidateSmokerCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  size_t fieldStartSmoker = slPos[0];
  /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
  BOOLEAN hasBytesForAge = ((size_t)4 <= (slLen - fieldStartSmoker));
  uint8_t resultAfterSmoker;
  if (!(hasBytesForAge)) {
    resultAfterSmoker = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  else {
    slPos[0] = (fieldStartSmoker + (size_t)4);
    uint32_t age = EverParse3dReadUint32(slBase, fieldStartSmoker);
    BOOLEAN ageConstraintIsOk = (age >= (uint32_t)21);
    if (!(ageConstraintIsOk)) {
      resultAfterSmoker = EVERPARSE_STATUS_ERROR_CONSTRAINT_FAILED;
    }
    else {
      /* Validating field cigarettesConsumed */
      size_t fieldStartSmoker1 = slPos[0];
      /* Checking that we have enough space for a UINT8, i.e., 1 byte */
      BOOLEAN hasBytesForCigarettesConsumed = ((size_t)1 <= (slLen - fieldStartSmoker1));
      uint8_t resultAfterSmoker_1;
      if (hasBytesForCigarettesConsumed) {
        slPos[0] = (fieldStartSmoker1 + (size_t)1);
        resultAfterSmoker_1 = EVERPARSE_STATUS_SUCCESS;
      }
      else {
        resultAfterSmoker_1 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
      }
      if (resultAfterSmoker_1 != EVERPARSE_STATUS_SUCCESS) {
        (void)(errorHandlerFn("_smoker", "cigarettesConsumed", EverParse3dErrorReasonOfResult(resultAfterSmoker_1), EverParse3dLegacyKind(resultAfterSmoker_1), ctxt, slBase, (uint64_t)fieldStartSmoker1));
      }
      resultAfterSmoker = resultAfterSmoker_1;
    }
  }
  if (resultAfterSmoker != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("_smoker", "age", EverParse3dErrorReasonOfResult(resultAfterSmoker), EverParse3dLegacyKind(resultAfterSmoker), ctxt, slBase, (uint64_t)fieldStartSmoker));
  }
  return resultAfterSmoker;
}

uint64_t SmokerValidateSmoker(uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = SmokerValidateSmokerCore(ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}


