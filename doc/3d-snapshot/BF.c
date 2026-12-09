#include "BF.h"

static inline uint8_t BfValidateBf2bisCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static inline uint8_t BfValidateBf3Core(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static uint8_t BfValidateDummyCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);

static inline uint8_t BfValidateBf2bisCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  /* Checking that we have enough space for a UINT16, i.e., 2 bytes */
  size_t fieldStartBf2bis = slPos[0];
  BOOLEAN hasBytesForBitfield0 = ((size_t)2 <= (slLen - fieldStartBf2bis));
  if (!(hasBytesForBitfield0)) {
    (void)(errorHandlerFn("_BF2bis", "__bitfield_0", EverParse3dErrorReasonOfResult(EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA), EverParse3dLegacyKind(EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA), ctxt, slBase, (uint64_t)fieldStartBf2bis));
    return EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  else {
    slPos[0] = (fieldStartBf2bis + (size_t)2);
    uint16_t bitfield0 = EverParse3dReadUint16(slBase, fieldStartBf2bis);
    size_t fieldStartBf2bis1 = slPos[0];
    /* Checking that we have enough space for a UINT16, i.e., 2 bytes */
    BOOLEAN hasBytesForBitfield1 = ((size_t)2 <= (slLen - fieldStartBf2bis1));
    uint8_t resultAfterBf2bis;
    if (!(hasBytesForBitfield1)) {
      resultAfterBf2bis = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
    }
    else {
      slPos[0] = (fieldStartBf2bis1 + (size_t)2);
      uint16_t bitfield1 = EverParse3dReadUint16(slBase, fieldStartBf2bis1);
      BOOLEAN bitfield1ConstraintIsOk = (EverParseGetBitfield16(bitfield1, 0, 12) < EverParseGetBitfield16(bitfield0, 0, 6));
      if (!(bitfield1ConstraintIsOk)) {
        resultAfterBf2bis = EVERPARSE_STATUS_ERROR_CONSTRAINT_FAILED;
      }
      else {
        /* Validating field z */
        size_t fieldStartBf2bis2 = slPos[0];
        /* Checking that we have enough space for a UINT8, i.e., 1 byte */
        BOOLEAN hasBytesForZ = ((size_t)1 <= (slLen - fieldStartBf2bis2));
        uint8_t resultAfterBf2bis_1;
        if (hasBytesForZ) {
          slPos[0] = (fieldStartBf2bis2 + (size_t)1);
          resultAfterBf2bis_1 = EVERPARSE_STATUS_SUCCESS;
        }
        else {
          resultAfterBf2bis_1 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
        }
        if (resultAfterBf2bis_1 != EVERPARSE_STATUS_SUCCESS) {
          (void)(errorHandlerFn("_BF2bis", "z", EverParse3dErrorReasonOfResult(resultAfterBf2bis_1), EverParse3dLegacyKind(resultAfterBf2bis_1), ctxt, slBase, (uint64_t)fieldStartBf2bis2));
        }
        resultAfterBf2bis = resultAfterBf2bis_1;
      }
    }
    if (resultAfterBf2bis != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("_BF2bis", "__bitfield_1", EverParse3dErrorReasonOfResult(resultAfterBf2bis), EverParse3dLegacyKind(resultAfterBf2bis), ctxt, slBase, (uint64_t)fieldStartBf2bis1));
    }
    return resultAfterBf2bis;
  }
}

static inline uint8_t BfValidateBf3Core(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  /* Checking that we have enough space for a UINT16BE, i.e., 2 bytes */
  size_t fieldStartBf3 = slPos[0];
  BOOLEAN hasBytesForBitfield0 = ((size_t)2 <= (slLen - fieldStartBf3));
  if (!(hasBytesForBitfield0)) {
    (void)(errorHandlerFn("_BF3", "__bitfield_0", EverParse3dErrorReasonOfResult(EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA), EverParse3dLegacyKind(EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA), ctxt, slBase, (uint64_t)fieldStartBf3));
    return EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  else {
    slPos[0] = (fieldStartBf3 + (size_t)2);
    uint16_t bitfield0 = EverParse3dReadUint16Be(slBase, fieldStartBf3);
    size_t fieldStartBf31 = slPos[0];
    /* Checking that we have enough space for a UINT16BE, i.e., 2 bytes */
    BOOLEAN hasBytesForBitfield1 = ((size_t)2 <= (slLen - fieldStartBf31));
    uint8_t resultAfterBf3;
    if (!(hasBytesForBitfield1)) {
      resultAfterBf3 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
    }
    else {
      slPos[0] = (fieldStartBf31 + (size_t)2);
      uint16_t bitfield1 = EverParse3dReadUint16Be(slBase, fieldStartBf31);
      BOOLEAN bitfield1ConstraintIsOk = (EverParseGetBitfield16MsbFirst(bitfield1, 0, 12) < EverParseGetBitfield16MsbFirst(bitfield0, 0, 6));
      if (!(bitfield1ConstraintIsOk)) {
        resultAfterBf3 = EVERPARSE_STATUS_ERROR_CONSTRAINT_FAILED;
      }
      else {
        /* Validating field z */
        size_t fieldStartBf32 = slPos[0];
        /* Checking that we have enough space for a UINT8BE, i.e., 1 byte */
        BOOLEAN hasBytesForZ = ((size_t)1 <= (slLen - fieldStartBf32));
        uint8_t resultAfterBf3_1;
        if (hasBytesForZ) {
          slPos[0] = (fieldStartBf32 + (size_t)1);
          resultAfterBf3_1 = EVERPARSE_STATUS_SUCCESS;
        }
        else {
          resultAfterBf3_1 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
        }
        if (resultAfterBf3_1 != EVERPARSE_STATUS_SUCCESS) {
          (void)(errorHandlerFn("_BF3", "z", EverParse3dErrorReasonOfResult(resultAfterBf3_1), EverParse3dLegacyKind(resultAfterBf3_1), ctxt, slBase, (uint64_t)fieldStartBf32));
        }
        resultAfterBf3 = resultAfterBf3_1;
      }
    }
    if (resultAfterBf3 != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("_BF3", "__bitfield_1", EverParse3dErrorReasonOfResult(resultAfterBf3), EverParse3dLegacyKind(resultAfterBf3), ctxt, slBase, (uint64_t)fieldStartBf31));
    }
    return resultAfterBf3;
  }
}

static uint8_t BfValidateDummyCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  /* Validating field emp2 */
  size_t fieldStartDummy = slPos[0];
  uint8_t resultAfterDummy = BfValidateBf2bisCore(ctxt, errorHandlerFn, slBase, slLen, slPos);
  if (resultAfterDummy != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("_dummy", "emp2", EverParse3dErrorReasonOfResult(resultAfterDummy), EverParse3dLegacyKind(resultAfterDummy), ctxt, slBase, (uint64_t)fieldStartDummy));
  }
  if (resultAfterDummy != EVERPARSE_STATUS_SUCCESS) {
    return resultAfterDummy;
  }
  else {
    /* Validating field emp3 */
    size_t fieldStartDummy1 = slPos[0];
    uint8_t resultAfterDummy1 = BfValidateBf3Core(ctxt, errorHandlerFn, slBase, slLen, slPos);
    if (resultAfterDummy1 != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("_dummy", "emp3", EverParse3dErrorReasonOfResult(resultAfterDummy1), EverParse3dLegacyKind(resultAfterDummy1), ctxt, slBase, (uint64_t)fieldStartDummy1));
    }
    return resultAfterDummy1;
  }
}

uint64_t BfValidateDummy(uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = BfValidateDummyCore(ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}


