#include "TaggedUnion.h"

static inline uint8_t TaggedUnionValidateIntPayloadCore(uint32_t size, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static uint8_t TaggedUnionValidateIntegerCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);

static inline uint8_t TaggedUnionValidateIntPayloadCore(uint32_t size, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  if (size == (uint32_t)TAGGEDUNION_SIZE8) {
    /* Validating field value8 */
    size_t fieldStartIntPayload = slPos[0];
    /* Checking that we have enough space for a UINT8, i.e., 1 byte */
    BOOLEAN hasBytesForValue8 = ((size_t)1 <= (slLen - fieldStartIntPayload));
    uint8_t resultAfterIntPayload;
    if (hasBytesForValue8) {
      slPos[0] = (fieldStartIntPayload + (size_t)1);
      resultAfterIntPayload = EVERPARSE_STATUS_SUCCESS;
    }
    else {
      resultAfterIntPayload = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
    }
    if (resultAfterIntPayload != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("_int_payload", "value8", EverParse3dErrorReasonOfResult(resultAfterIntPayload), EverParse3dLegacyKind(resultAfterIntPayload), ctxt, slBase, (uint64_t)fieldStartIntPayload));
    }
    return resultAfterIntPayload;
  }
  else {
    if (size == (uint32_t)TAGGEDUNION_SIZE16) {
      /* Validating field value16 */
      size_t fieldStartIntPayload_1 = slPos[0];
      /* Checking that we have enough space for a UINT16, i.e., 2 bytes */
      BOOLEAN hasBytesForValue16 = ((size_t)2 <= (slLen - fieldStartIntPayload_1));
      uint8_t resultAfterIntPayload_1;
      if (hasBytesForValue16) {
        slPos[0] = (fieldStartIntPayload_1 + (size_t)2);
        resultAfterIntPayload_1 = EVERPARSE_STATUS_SUCCESS;
      }
      else {
        resultAfterIntPayload_1 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
      }
      if (resultAfterIntPayload_1 != EVERPARSE_STATUS_SUCCESS) {
        (void)(errorHandlerFn("_int_payload", "value16", EverParse3dErrorReasonOfResult(resultAfterIntPayload_1), EverParse3dLegacyKind(resultAfterIntPayload_1), ctxt, slBase, (uint64_t)fieldStartIntPayload_1));
      }
      return resultAfterIntPayload_1;
    }
    else {
      if (size == (uint32_t)TAGGEDUNION_SIZE32) {
        /* Validating field value32 */
        size_t fieldStartIntPayload_2 = slPos[0];
        /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
        BOOLEAN hasBytesForValue32 = ((size_t)4 <= (slLen - fieldStartIntPayload_2));
        uint8_t resultAfterIntPayload_2;
        if (hasBytesForValue32) {
          slPos[0] = (fieldStartIntPayload_2 + (size_t)4);
          resultAfterIntPayload_2 = EVERPARSE_STATUS_SUCCESS;
        }
        else {
          resultAfterIntPayload_2 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
        }
        if (resultAfterIntPayload_2 != EVERPARSE_STATUS_SUCCESS) {
          (void)(errorHandlerFn("_int_payload", "value32", EverParse3dErrorReasonOfResult(resultAfterIntPayload_2), EverParse3dLegacyKind(resultAfterIntPayload_2), ctxt, slBase, (uint64_t)fieldStartIntPayload_2));
        }
        return resultAfterIntPayload_2;
      }
      else {
        size_t scanOffset = 0;
        size_t streamPositionAtX17 = slPos[0];
        uint8_t resultAfterX17 = EVERPARSE_STATUS_ERROR_IMPOSSIBLE;
        if (resultAfterX17 != EVERPARSE_STATUS_SUCCESS) {
          (void)(errorHandlerFn("_int_payload", "_x_17", EverParse3dErrorReasonOfResult(resultAfterX17), EverParse3dLegacyKind(resultAfterX17), ctxt, slBase, ((uint64_t)streamPositionAtX17 + (uint64_t)scanOffset)));
        }
        if (resultAfterX17 == EVERPARSE_STATUS_SUCCESS) {
          size_t currentPosition = slPos[0];
          slPos[0] = (currentPosition + scanOffset);
          return EVERPARSE_STATUS_SUCCESS;
        }
        else {
          return resultAfterX17;
        }
      }
    }
  }
}

static uint8_t TaggedUnionValidateIntegerCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
  size_t fieldStartInteger = slPos[0];
  BOOLEAN hasBytesForSize = ((size_t)4 <= (slLen - fieldStartInteger));
  if (!(hasBytesForSize)) {
    (void)(errorHandlerFn("_integer", "size", EverParse3dErrorReasonOfResult(EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA), EverParse3dLegacyKind(EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA), ctxt, slBase, (uint64_t)fieldStartInteger));
    return EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  else {
    slPos[0] = (fieldStartInteger + (size_t)4);
    uint32_t size = EverParse3dReadUint32(slBase, fieldStartInteger);
    /* Validating field payload */
    size_t fieldStartInteger1 = slPos[0];
    uint8_t resultAfterInteger = TaggedUnionValidateIntPayloadCore(size, ctxt, errorHandlerFn, slBase, slLen, slPos);
    if (resultAfterInteger != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("_integer", "payload", EverParse3dErrorReasonOfResult(resultAfterInteger), EverParse3dLegacyKind(resultAfterInteger), ctxt, slBase, (uint64_t)fieldStartInteger1));
    }
    return resultAfterInteger;
  }
}

uint64_t TaggedUnionValidateInteger(uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = TaggedUnionValidateIntegerCore(ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}


