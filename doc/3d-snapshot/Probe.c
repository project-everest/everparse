#include "Probe.h"
#include "Probe_ExternalAPI.h"


static inline uint8_t ProbeValidateTCore(uint32_t bound, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static uint8_t ProbeValidateSCore(EVERPARSE_COPY_BUFFER_T dest, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static uint8_t ProbeValidateUCore(EVERPARSE_COPY_BUFFER_T destS, EVERPARSE_COPY_BUFFER_T destT, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static uint8_t ProbeValidateVCore(EVERPARSE_COPY_BUFFER_T destS, EVERPARSE_COPY_BUFFER_T destT, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static uint8_t ProbeValidateIndirectCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static inline uint8_t ProbeValidateTtCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static uint8_t ProbeValidateICore(EVERPARSE_COPY_BUFFER_T dest, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static uint8_t ProbeValidateMultiProbeCore(EVERPARSE_COPY_BUFFER_T destT1, EVERPARSE_COPY_BUFFER_T destT2, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static uint8_t ProbeValidateMaybeTCore(EVERPARSE_COPY_BUFFER_T dest, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static uint8_t ProbeValidateCoercePtrCore(EVERPARSE_COPY_BUFFER_T dest, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static uint8_t ProbeValidateProbeOnlyCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static uint8_t ProbeValidateBothEntrypointsCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static uint8_t ProbeValidateNamedPlainEpCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static uint8_t ProbeValidateNamedProbeEpCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static uint8_t ProbeValidateNamedBothEpCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);

static inline uint8_t ProbeValidateTCore(uint32_t bound, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  size_t fieldStartT = slPos[0];
  /* Checking that we have enough space for a UINT16, i.e., 2 bytes */
  BOOLEAN hasBytesForX = ((size_t)2 <= (slLen - fieldStartT));
  uint8_t resultAfterT;
  if (!(hasBytesForX)) {
    resultAfterT = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  else {
    slPos[0] = (fieldStartT + (size_t)2);
    uint16_t x = EverParse3dReadUint16(slBase, fieldStartT);
    BOOLEAN xConstraintIsOk = ((uint32_t)x >= bound);
    if (!(xConstraintIsOk)) {
      resultAfterT = EVERPARSE_STATUS_ERROR_CONSTRAINT_FAILED;
    }
    else {
      /* Validating field y */
      size_t fieldStartT1 = slPos[0];
      /* Checking that we have enough space for a UINT16, i.e., 2 bytes */
      BOOLEAN hasBytesForYRefinement = ((size_t)2 <= (slLen - fieldStartT1));
      uint8_t resultAfterT_1;
      if (hasBytesForYRefinement) {
        /* reading field_value */
        slPos[0] = (fieldStartT1 + (size_t)2);
        uint16_t yRefinement = EverParse3dReadUint16(slBase, fieldStartT1);
        /* start: checking constraint */
        BOOLEAN yRefinementConstraintIsOk = (yRefinement >= x);
        /* end: checking constraint */
        if (yRefinementConstraintIsOk) {
          resultAfterT_1 = EVERPARSE_STATUS_SUCCESS;
        }
        else {
          resultAfterT_1 = EVERPARSE_STATUS_ERROR_CONSTRAINT_FAILED;
        }
      }
      else {
        resultAfterT_1 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
      }
      if (resultAfterT_1 != EVERPARSE_STATUS_SUCCESS) {
        (void)(errorHandlerFn("_T", "y.refinement", EverParse3dErrorReasonOfResult(resultAfterT_1), EverParse3dLegacyKind(resultAfterT_1), ctxt, slBase, (uint64_t)fieldStartT1));
      }
      resultAfterT = resultAfterT_1;
    }
  }
  if (resultAfterT != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("_T", "x", EverParse3dErrorReasonOfResult(resultAfterT), EverParse3dLegacyKind(resultAfterT), ctxt, slBase, (uint64_t)fieldStartT));
  }
  return resultAfterT;
}

static uint8_t ProbeValidateSCore(EVERPARSE_COPY_BUFFER_T dest, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  /* Checking that we have enough space for a UINT8, i.e., 1 byte */
  size_t fieldStartS = slPos[0];
  BOOLEAN hasBytesForBound = ((size_t)1 <= (slLen - fieldStartS));
  if (!(hasBytesForBound)) {
    (void)(errorHandlerFn("_S", "bound", EverParse3dErrorReasonOfResult(EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA), EverParse3dLegacyKind(EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA), ctxt, slBase, (uint64_t)fieldStartS));
    return EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  else {
    slPos[0] = (fieldStartS + (size_t)1);
    uint8_t bound = EverParse3dReadUint8(slBase, fieldStartS);
    size_t fieldStartS1 = slPos[0];
    /* Checking that we have enough space for a UINT64, i.e., 8 bytes */
    BOOLEAN hasBytesForTpointer = ((size_t)8 <= (slLen - fieldStartS1));
    uint8_t resultAfterS;
    if (hasBytesForTpointer) {
      slPos[0] = (fieldStartS1 + (size_t)8);
      uint64_t tpointer = EverParse3dReadUint64(slBase, fieldStartS1);
      uint64_t readOffset = 0;
      uint64_t writeOffset = 0;
      BOOLEAN failed = ((uint8_t)0U);
      BOOLEAN ok = (ProbeInit("_S.tpointer", (uint64_t)4, dest));
      if (ok != 0) {
        uint64_t rd = readOffset;
        uint64_t wr = writeOffset;
        BOOLEAN ok1 = (ProbeAndCopy((uint64_t)4, rd, wr, tpointer, dest));
        if (ok1 != 0) {
          readOffset = (rd + (uint64_t)4);
          writeOffset = (wr + (uint64_t)4);
        }
        else {
          failed = 1;
        }
      }
      else {
        failed = 1;
      }
      uint64_t b;
      if (failed != 0) {
        (void)(errorHandlerFn("_S", "tpointer", "probe", 0, ctxt, (uint8_t *)(EverParseStreamOf(dest)), 0));
        b = 0;
      }
      else {
        b = writeOffset;
      }
      BOOLEAN actionSuccessTpointer;
      if (b != 0) {
        uint8_t *base = (uint8_t *)(EverParseStreamOf(dest));
        size_t len = (size_t)(EverParseStreamLen(dest));
        size_t cursor = 0;
        uint8_t res = ProbeValidateTCore((uint32_t)bound, ctxt, errorHandlerFn, base, len, &cursor);
        actionSuccessTpointer = (res == EVERPARSE_STATUS_SUCCESS);
      }
      else {
        (void)(errorHandlerFn("_S", "tpointer", EverParse3dErrorReasonOfResult(EVERPARSE_STATUS_ERROR_PROBE_FAILED), EverParse3dLegacyKind(EVERPARSE_STATUS_ERROR_PROBE_FAILED), ctxt, slBase, (uint64_t)fieldStartS1));
        actionSuccessTpointer = FALSE;
      }
      if (actionSuccessTpointer) {
        resultAfterS = EVERPARSE_STATUS_SUCCESS;
      }
      else {
        resultAfterS = EVERPARSE_STATUS_ERROR_ACTION_FAILED;
      }
    }
    else {
      resultAfterS = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
    }
    if (resultAfterS != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("_S", "tpointer", EverParse3dErrorReasonOfResult(resultAfterS), EverParse3dLegacyKind(resultAfterS), ctxt, slBase, (uint64_t)fieldStartS1));
    }
    return resultAfterS;
  }
}

uint64_t ProbeValidateS(EVERPARSE_COPY_BUFFER_T dest, uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = ProbeValidateSCore(dest, ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}

static uint8_t ProbeValidateUCore(EVERPARSE_COPY_BUFFER_T destS, EVERPARSE_COPY_BUFFER_T destT, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  /* Validating field tag */
  size_t fieldStartU = slPos[0];
  /* Checking that we have enough space for a UINT8, i.e., 1 byte */
  BOOLEAN hasBytesForTag = ((size_t)1 <= (slLen - fieldStartU));
  uint8_t resultAfterU;
  if (hasBytesForTag) {
    slPos[0] = (fieldStartU + (size_t)1);
    resultAfterU = EVERPARSE_STATUS_SUCCESS;
  }
  else {
    resultAfterU = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  if (resultAfterU != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("_U", "tag", EverParse3dErrorReasonOfResult(resultAfterU), EverParse3dLegacyKind(resultAfterU), ctxt, slBase, (uint64_t)fieldStartU));
  }
  if (resultAfterU != EVERPARSE_STATUS_SUCCESS) {
    return resultAfterU;
  }
  else {
    size_t fieldStartU1 = slPos[0];
    /* Checking that we have enough space for a UINT64, i.e., 8 bytes */
    BOOLEAN hasBytesForSpointer = ((size_t)8 <= (slLen - fieldStartU1));
    uint8_t resultAfterU1;
    if (hasBytesForSpointer) {
      slPos[0] = (fieldStartU1 + (size_t)8);
      uint64_t spointer = EverParse3dReadUint64(slBase, fieldStartU1);
      uint64_t readOffset = 0;
      uint64_t writeOffset = 0;
      BOOLEAN failed = ((uint8_t)0U);
      BOOLEAN ok = (ProbeInit("_U.spointer", (uint64_t)9, destS));
      if (ok != 0) {
        uint64_t rd = readOffset;
        uint64_t wr = writeOffset;
        BOOLEAN ok1 = (ProbeAndCopy((uint64_t)9, rd, wr, spointer, destS));
        if (ok1 != 0) {
          readOffset = (rd + (uint64_t)9);
          writeOffset = (wr + (uint64_t)9);
        }
        else {
          failed = 1;
        }
      }
      else {
        failed = 1;
      }
      uint64_t b;
      if (failed != 0) {
        (void)(errorHandlerFn("_U", "spointer", "probe", 0, ctxt, (uint8_t *)(EverParseStreamOf(destS)), 0));
        b = 0;
      }
      else {
        b = writeOffset;
      }
      BOOLEAN actionSuccessSpointer;
      if (b != 0) {
        uint8_t *base = (uint8_t *)(EverParseStreamOf(destS));
        size_t len = (size_t)(EverParseStreamLen(destS));
        size_t cursor = 0;
        uint8_t res = ProbeValidateSCore(destT, ctxt, errorHandlerFn, base, len, &cursor);
        actionSuccessSpointer = (res == EVERPARSE_STATUS_SUCCESS);
      }
      else {
        (void)(errorHandlerFn("_U", "spointer", EverParse3dErrorReasonOfResult(EVERPARSE_STATUS_ERROR_PROBE_FAILED), EverParse3dLegacyKind(EVERPARSE_STATUS_ERROR_PROBE_FAILED), ctxt, slBase, (uint64_t)fieldStartU1));
        actionSuccessSpointer = FALSE;
      }
      if (actionSuccessSpointer) {
        resultAfterU1 = EVERPARSE_STATUS_SUCCESS;
      }
      else {
        resultAfterU1 = EVERPARSE_STATUS_ERROR_ACTION_FAILED;
      }
    }
    else {
      resultAfterU1 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
    }
    if (resultAfterU1 != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("_U", "spointer", EverParse3dErrorReasonOfResult(resultAfterU1), EverParse3dLegacyKind(resultAfterU1), ctxt, slBase, (uint64_t)fieldStartU1));
    }
    return resultAfterU1;
  }
}

uint64_t ProbeValidateU(EVERPARSE_COPY_BUFFER_T destS, EVERPARSE_COPY_BUFFER_T destT, uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = ProbeValidateUCore(destS, destT, ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}

static uint8_t ProbeValidateVCore(EVERPARSE_COPY_BUFFER_T destS, EVERPARSE_COPY_BUFFER_T destT, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  /* Checking that we have enough space for a UINT8, i.e., 1 byte */
  size_t fieldStartV = slPos[0];
  BOOLEAN hasBytesForTag = ((size_t)1 <= (slLen - fieldStartV));
  if (!(hasBytesForTag)) {
    (void)(errorHandlerFn("_V", "tag", EverParse3dErrorReasonOfResult(EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA), EverParse3dLegacyKind(EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA), ctxt, slBase, (uint64_t)fieldStartV));
    return EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  else {
    slPos[0] = (fieldStartV + (size_t)1);
    uint8_t tag = EverParse3dReadUint8(slBase, fieldStartV);
    size_t fieldStartV1 = slPos[0];
    /* Checking that we have enough space for a UINT64, i.e., 8 bytes */
    BOOLEAN hasBytesForSptr = ((size_t)8 <= (slLen - fieldStartV1));
    uint8_t resultAfterV;
    if (hasBytesForSptr) {
      slPos[0] = (fieldStartV1 + (size_t)8);
      uint64_t sptr = EverParse3dReadUint64(slBase, fieldStartV1);
      uint64_t readOffset = 0;
      uint64_t writeOffset = 0;
      BOOLEAN failed = ((uint8_t)0U);
      BOOLEAN ok = (ProbeInit("_V.sptr", (uint64_t)9, destS));
      if (ok != 0) {
        uint64_t rd = readOffset;
        uint64_t wr = writeOffset;
        BOOLEAN ok1 = (ProbeAndCopy((uint64_t)9, rd, wr, sptr, destS));
        if (ok1 != 0) {
          readOffset = (rd + (uint64_t)9);
          writeOffset = (wr + (uint64_t)9);
        }
        else {
          failed = 1;
        }
      }
      else {
        failed = 1;
      }
      uint64_t b;
      if (failed != 0) {
        (void)(errorHandlerFn("_V", "sptr", "probe", 0, ctxt, (uint8_t *)(EverParseStreamOf(destS)), 0));
        b = 0;
      }
      else {
        b = writeOffset;
      }
      BOOLEAN actionSuccessSptr;
      if (b != 0) {
        uint8_t *base = (uint8_t *)(EverParseStreamOf(destS));
        size_t len = (size_t)(EverParseStreamLen(destS));
        size_t cursor = 0;
        uint8_t res = ProbeValidateSCore(destT, ctxt, errorHandlerFn, base, len, &cursor);
        actionSuccessSptr = (res == EVERPARSE_STATUS_SUCCESS);
      }
      else {
        (void)(errorHandlerFn("_V", "sptr", EverParse3dErrorReasonOfResult(EVERPARSE_STATUS_ERROR_PROBE_FAILED), EverParse3dLegacyKind(EVERPARSE_STATUS_ERROR_PROBE_FAILED), ctxt, slBase, (uint64_t)fieldStartV1));
        actionSuccessSptr = FALSE;
      }
      if (actionSuccessSptr) {
        resultAfterV = EVERPARSE_STATUS_SUCCESS;
      }
      else {
        resultAfterV = EVERPARSE_STATUS_ERROR_ACTION_FAILED;
      }
    }
    else {
      resultAfterV = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
    }
    if (resultAfterV != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("_V", "sptr", EverParse3dErrorReasonOfResult(resultAfterV), EverParse3dLegacyKind(resultAfterV), ctxt, slBase, (uint64_t)fieldStartV1));
    }
    if (resultAfterV != EVERPARSE_STATUS_SUCCESS) {
      return resultAfterV;
    }
    else {
      size_t fieldStartV2 = slPos[0];
      /* Checking that we have enough space for a UINT64, i.e., 8 bytes */
      BOOLEAN hasBytesForTptr = ((size_t)8 <= (slLen - fieldStartV2));
      uint8_t resultAfterV1;
      if (hasBytesForTptr) {
        slPos[0] = (fieldStartV2 + (size_t)8);
        uint64_t tptr = EverParse3dReadUint64(slBase, fieldStartV2);
        uint64_t readOffset_1 = 0;
        uint64_t writeOffset_1 = 0;
        BOOLEAN failed_1 = ((uint8_t)0U);
        BOOLEAN ok_1 = (ProbeInit("_V.tptr", (uint64_t)8, destT));
        if (ok_1 != 0) {
          uint64_t rd_1 = readOffset_1;
          uint64_t wr_1 = writeOffset_1;
          BOOLEAN ok1_1 = (ProbeAndCopy((uint64_t)8, rd_1, wr_1, tptr, destT));
          if (ok1_1 != 0) {
            readOffset_1 = (rd_1 + (uint64_t)8);
            writeOffset_1 = (wr_1 + (uint64_t)8);
          }
          else {
            failed_1 = 1;
          }
        }
        else {
          failed_1 = 1;
        }
        uint64_t b_1;
        if (failed_1 != 0) {
          (void)(errorHandlerFn("_V", "tptr", "probe", 0, ctxt, (uint8_t *)(EverParseStreamOf(destT)), 0));
          b_1 = 0;
        }
        else {
          b_1 = writeOffset_1;
        }
        BOOLEAN actionSuccessTptr;
        if (b_1 != 0) {
          uint8_t *base_1 = (uint8_t *)(EverParseStreamOf(destT));
          size_t len_1 = (size_t)(EverParseStreamLen(destT));
          size_t cursor_1 = 0;
          uint8_t res_1 = ProbeValidateTCore((uint32_t)17, ctxt, errorHandlerFn, base_1, len_1, &cursor_1);
          actionSuccessTptr = (res_1 == EVERPARSE_STATUS_SUCCESS);
        }
        else {
          (void)(errorHandlerFn("_V", "tptr", EverParse3dErrorReasonOfResult(EVERPARSE_STATUS_ERROR_PROBE_FAILED), EverParse3dLegacyKind(EVERPARSE_STATUS_ERROR_PROBE_FAILED), ctxt, slBase, (uint64_t)fieldStartV2));
          actionSuccessTptr = FALSE;
        }
        if (actionSuccessTptr) {
          resultAfterV1 = EVERPARSE_STATUS_SUCCESS;
        }
        else {
          resultAfterV1 = EVERPARSE_STATUS_ERROR_ACTION_FAILED;
        }
      }
      else {
        resultAfterV1 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
      }
      if (resultAfterV1 != EVERPARSE_STATUS_SUCCESS) {
        (void)(errorHandlerFn("_V", "tptr", EverParse3dErrorReasonOfResult(resultAfterV1), EverParse3dLegacyKind(resultAfterV1), ctxt, slBase, (uint64_t)fieldStartV2));
      }
      if (resultAfterV1 != EVERPARSE_STATUS_SUCCESS) {
        return resultAfterV1;
      }
      else {
        size_t fieldStartV3 = slPos[0];
        /* Checking that we have enough space for a UINT64, i.e., 8 bytes */
        BOOLEAN hasBytesForT2ptr = ((size_t)8 <= (slLen - fieldStartV3));
        uint8_t resultAfterV2;
        if (hasBytesForT2ptr) {
          slPos[0] = (fieldStartV3 + (size_t)8);
          uint64_t t2ptr = EverParse3dReadUint64(slBase, fieldStartV3);
          uint64_t readOffset_2 = 0;
          uint64_t writeOffset_2 = 0;
          BOOLEAN failed_2 = ((uint8_t)0U);
          BOOLEAN ok_2 = (ProbeInit("_V.t2ptr", (uint64_t)8, destT));
          if (ok_2 != 0) {
            uint64_t rd_2 = readOffset_2;
            uint64_t wr_2 = writeOffset_2;
            BOOLEAN ok1_2 = (ProbeAndCopy((uint64_t)8, rd_2, wr_2, t2ptr, destT));
            if (ok1_2 != 0) {
              readOffset_2 = (rd_2 + (uint64_t)8);
              writeOffset_2 = (wr_2 + (uint64_t)8);
            }
            else {
              failed_2 = 1;
            }
          }
          else {
            failed_2 = 1;
          }
          uint64_t b_2;
          if (failed_2 != 0) {
            (void)(errorHandlerFn("_V", "t2ptr", "probe", 0, ctxt, (uint8_t *)(EverParseStreamOf(destT)), 0));
            b_2 = 0;
          }
          else {
            b_2 = writeOffset_2;
          }
          BOOLEAN actionSuccessT2ptr;
          if (b_2 != 0) {
            uint8_t *base_2 = (uint8_t *)(EverParseStreamOf(destT));
            size_t len_2 = (size_t)(EverParseStreamLen(destT));
            size_t cursor_2 = 0;
            uint8_t res_2 = ProbeValidateTCore((uint32_t)tag, ctxt, errorHandlerFn, base_2, len_2, &cursor_2);
            actionSuccessT2ptr = (res_2 == EVERPARSE_STATUS_SUCCESS);
          }
          else {
            (void)(errorHandlerFn("_V", "t2ptr", EverParse3dErrorReasonOfResult(EVERPARSE_STATUS_ERROR_PROBE_FAILED), EverParse3dLegacyKind(EVERPARSE_STATUS_ERROR_PROBE_FAILED), ctxt, slBase, (uint64_t)fieldStartV3));
            actionSuccessT2ptr = FALSE;
          }
          if (actionSuccessT2ptr) {
            resultAfterV2 = EVERPARSE_STATUS_SUCCESS;
          }
          else {
            resultAfterV2 = EVERPARSE_STATUS_ERROR_ACTION_FAILED;
          }
        }
        else {
          resultAfterV2 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
        }
        if (resultAfterV2 != EVERPARSE_STATUS_SUCCESS) {
          (void)(errorHandlerFn("_V", "t2ptr", EverParse3dErrorReasonOfResult(resultAfterV2), EverParse3dLegacyKind(resultAfterV2), ctxt, slBase, (uint64_t)fieldStartV3));
        }
        return resultAfterV2;
      }
    }
  }
}

uint64_t ProbeValidateV(EVERPARSE_COPY_BUFFER_T destS, EVERPARSE_COPY_BUFFER_T destT, uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = ProbeValidateVCore(destS, destT, ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}

static uint8_t ProbeValidateIndirectCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  size_t fieldStartIndirect = slPos[0];
  BOOLEAN hasBytesForFst = ((size_t)9 <= (slLen - fieldStartIndirect));
  uint8_t resultAfterIndirect;
  if (hasBytesForFst) {
    slPos[0] = (fieldStartIndirect + (size_t)9);
    resultAfterIndirect = EVERPARSE_STATUS_SUCCESS;
  }
  else {
    resultAfterIndirect = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  if (resultAfterIndirect != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("_Indirect", "fst", EverParse3dErrorReasonOfResult(resultAfterIndirect), EverParse3dLegacyKind(resultAfterIndirect), ctxt, slBase, (uint64_t)fieldStartIndirect));
  }
  return resultAfterIndirect;
}

uint64_t ProbeValidateIndirect(uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = ProbeValidateIndirectCore(ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}

static inline uint8_t ProbeValidateTtCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  size_t fieldStartTt = slPos[0];
  BOOLEAN hasBytesForFst = ((size_t)9 <= (slLen - fieldStartTt));
  uint8_t resultAfterTt;
  if (hasBytesForFst) {
    slPos[0] = (fieldStartTt + (size_t)9);
    resultAfterTt = EVERPARSE_STATUS_SUCCESS;
  }
  else {
    resultAfterTt = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  if (resultAfterTt != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("_TT", "fst", EverParse3dErrorReasonOfResult(resultAfterTt), EverParse3dLegacyKind(resultAfterTt), ctxt, slBase, (uint64_t)fieldStartTt));
  }
  return resultAfterTt;
}

static uint8_t ProbeValidateICore(EVERPARSE_COPY_BUFFER_T dest, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  size_t fieldStartI = slPos[0];
  /* Checking that we have enough space for a UINT64, i.e., 8 bytes */
  BOOLEAN hasBytesForTtptr = ((size_t)8 <= (slLen - fieldStartI));
  uint8_t resultAfterI;
  if (hasBytesForTtptr) {
    slPos[0] = (fieldStartI + (size_t)8);
    uint64_t ttptr = EverParse3dReadUint64(slBase, fieldStartI);
    uint64_t readOffset = 0;
    uint64_t writeOffset = 0;
    BOOLEAN failed = ((uint8_t)0U);
    BOOLEAN ok = (ProbeInit("_I.ttptr", (uint64_t)9, dest));
    if (ok != 0) {
      uint64_t rd = readOffset;
      uint64_t wr = writeOffset;
      BOOLEAN ok1 = (ProbeAndCopy((uint64_t)9, rd, wr, ttptr, dest));
      if (ok1 != 0) {
        readOffset = (rd + (uint64_t)9);
        writeOffset = (wr + (uint64_t)9);
      }
      else {
        failed = 1;
      }
    }
    else {
      failed = 1;
    }
    uint64_t b;
    if (failed != 0) {
      (void)(errorHandlerFn("_I", "ttptr", "probe", 0, ctxt, (uint8_t *)(EverParseStreamOf(dest)), 0));
      b = 0;
    }
    else {
      b = writeOffset;
    }
    BOOLEAN actionSuccessTtptr;
    if (b != 0) {
      uint8_t *base = (uint8_t *)(EverParseStreamOf(dest));
      size_t len = (size_t)(EverParseStreamLen(dest));
      size_t cursor = 0;
      uint8_t res = ProbeValidateTtCore(ctxt, errorHandlerFn, base, len, &cursor);
      actionSuccessTtptr = (res == EVERPARSE_STATUS_SUCCESS);
    }
    else {
      (void)(errorHandlerFn("_I", "ttptr", EverParse3dErrorReasonOfResult(EVERPARSE_STATUS_ERROR_PROBE_FAILED), EverParse3dLegacyKind(EVERPARSE_STATUS_ERROR_PROBE_FAILED), ctxt, slBase, (uint64_t)fieldStartI));
      actionSuccessTtptr = FALSE;
    }
    if (actionSuccessTtptr) {
      resultAfterI = EVERPARSE_STATUS_SUCCESS;
    }
    else {
      resultAfterI = EVERPARSE_STATUS_ERROR_ACTION_FAILED;
    }
  }
  else {
    resultAfterI = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  if (resultAfterI != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("_I", "ttptr", EverParse3dErrorReasonOfResult(resultAfterI), EverParse3dLegacyKind(resultAfterI), ctxt, slBase, (uint64_t)fieldStartI));
  }
  return resultAfterI;
}

uint64_t ProbeValidateI(EVERPARSE_COPY_BUFFER_T dest, uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = ProbeValidateICore(dest, ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}

static uint8_t ProbeValidateMultiProbeCore(EVERPARSE_COPY_BUFFER_T destT1, EVERPARSE_COPY_BUFFER_T destT2, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  /* Validating field fst */
  size_t fieldStartMultiProbe = slPos[0];
  /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
  BOOLEAN hasBytesForFst = ((size_t)4 <= (slLen - fieldStartMultiProbe));
  uint8_t resultAfterMultiProbe;
  if (hasBytesForFst) {
    slPos[0] = (fieldStartMultiProbe + (size_t)4);
    resultAfterMultiProbe = EVERPARSE_STATUS_SUCCESS;
  }
  else {
    resultAfterMultiProbe = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  if (resultAfterMultiProbe != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("_MultiProbe", "fst", EverParse3dErrorReasonOfResult(resultAfterMultiProbe), EverParse3dLegacyKind(resultAfterMultiProbe), ctxt, slBase, (uint64_t)fieldStartMultiProbe));
  }
  if (resultAfterMultiProbe != EVERPARSE_STATUS_SUCCESS) {
    return resultAfterMultiProbe;
  }
  else {
    /* Validating field snd */
    size_t fieldStartMultiProbe1 = slPos[0];
    /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
    BOOLEAN hasBytesForSnd = ((size_t)4 <= (slLen - fieldStartMultiProbe1));
    uint8_t resultAfterMultiProbe1;
    if (hasBytesForSnd) {
      slPos[0] = (fieldStartMultiProbe1 + (size_t)4);
      resultAfterMultiProbe1 = EVERPARSE_STATUS_SUCCESS;
    }
    else {
      resultAfterMultiProbe1 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
    }
    if (resultAfterMultiProbe1 != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("_MultiProbe", "snd", EverParse3dErrorReasonOfResult(resultAfterMultiProbe1), EverParse3dLegacyKind(resultAfterMultiProbe1), ctxt, slBase, (uint64_t)fieldStartMultiProbe1));
    }
    if (resultAfterMultiProbe1 != EVERPARSE_STATUS_SUCCESS) {
      return resultAfterMultiProbe1;
    }
    else {
      /* Validating field tag */
      size_t fieldStartMultiProbe2 = slPos[0];
      /* Checking that we have enough space for a UINT8, i.e., 1 byte */
      BOOLEAN hasBytesForTag = ((size_t)1 <= (slLen - fieldStartMultiProbe2));
      uint8_t resultAfterMultiProbe2;
      if (hasBytesForTag) {
        slPos[0] = (fieldStartMultiProbe2 + (size_t)1);
        resultAfterMultiProbe2 = EVERPARSE_STATUS_SUCCESS;
      }
      else {
        resultAfterMultiProbe2 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
      }
      if (resultAfterMultiProbe2 != EVERPARSE_STATUS_SUCCESS) {
        (void)(errorHandlerFn("_MultiProbe", "tag", EverParse3dErrorReasonOfResult(resultAfterMultiProbe2), EverParse3dLegacyKind(resultAfterMultiProbe2), ctxt, slBase, (uint64_t)fieldStartMultiProbe2));
      }
      if (resultAfterMultiProbe2 != EVERPARSE_STATUS_SUCCESS) {
        return resultAfterMultiProbe2;
      }
      else {
        size_t fieldStartMultiProbe3 = slPos[0];
        /* Checking that we have enough space for a UINT64, i.e., 8 bytes */
        BOOLEAN hasBytesForTptr1 = ((size_t)8 <= (slLen - fieldStartMultiProbe3));
        uint8_t resultAfterMultiProbe3;
        if (hasBytesForTptr1) {
          slPos[0] = (fieldStartMultiProbe3 + (size_t)8);
          uint64_t tptr1 = EverParse3dReadUint64(slBase, fieldStartMultiProbe3);
          uint64_t readOffset = 0;
          uint64_t writeOffset = 0;
          BOOLEAN failed = ((uint8_t)0U);
          BOOLEAN ok = (ProbeInit("_MultiProbe.tptr1", (uint64_t)4, destT1));
          if (ok != 0) {
            uint64_t rd = readOffset;
            uint64_t wr = writeOffset;
            BOOLEAN ok1 = (ProbeAndCopy((uint64_t)4, rd, wr, tptr1, destT1));
            if (ok1 != 0) {
              readOffset = (rd + (uint64_t)4);
              writeOffset = (wr + (uint64_t)4);
            }
            else {
              failed = 1;
            }
          }
          else {
            failed = 1;
          }
          uint64_t b;
          if (failed != 0) {
            (void)(errorHandlerFn("_MultiProbe", "tptr1", "probe", 0, ctxt, (uint8_t *)(EverParseStreamOf(destT1)), 0));
            b = 0;
          }
          else {
            b = writeOffset;
          }
          BOOLEAN actionSuccessTptr1;
          if (b != 0) {
            uint8_t *base = (uint8_t *)(EverParseStreamOf(destT1));
            size_t len = (size_t)(EverParseStreamLen(destT1));
            size_t cursor = 0;
            uint8_t res = ProbeValidateTCore((uint32_t)17, ctxt, errorHandlerFn, base, len, &cursor);
            actionSuccessTptr1 = (res == EVERPARSE_STATUS_SUCCESS);
          }
          else {
            (void)(errorHandlerFn("_MultiProbe", "tptr1", EverParse3dErrorReasonOfResult(EVERPARSE_STATUS_ERROR_PROBE_FAILED), EverParse3dLegacyKind(EVERPARSE_STATUS_ERROR_PROBE_FAILED), ctxt, slBase, (uint64_t)fieldStartMultiProbe3));
            actionSuccessTptr1 = FALSE;
          }
          if (actionSuccessTptr1) {
            resultAfterMultiProbe3 = EVERPARSE_STATUS_SUCCESS;
          }
          else {
            resultAfterMultiProbe3 = EVERPARSE_STATUS_ERROR_ACTION_FAILED;
          }
        }
        else {
          resultAfterMultiProbe3 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
        }
        if (resultAfterMultiProbe3 != EVERPARSE_STATUS_SUCCESS) {
          (void)(errorHandlerFn("_MultiProbe", "tptr1", EverParse3dErrorReasonOfResult(resultAfterMultiProbe3), EverParse3dLegacyKind(resultAfterMultiProbe3), ctxt, slBase, (uint64_t)fieldStartMultiProbe3));
        }
        if (resultAfterMultiProbe3 != EVERPARSE_STATUS_SUCCESS) {
          return resultAfterMultiProbe3;
        }
        else {
          size_t fieldStartMultiProbe4 = slPos[0];
          /* Checking that we have enough space for a UINT64, i.e., 8 bytes */
          BOOLEAN hasBytesForTptr2 = ((size_t)8 <= (slLen - fieldStartMultiProbe4));
          uint8_t resultAfterMultiProbe4;
          if (hasBytesForTptr2) {
            slPos[0] = (fieldStartMultiProbe4 + (size_t)8);
            uint64_t tptr2 = EverParse3dReadUint64(slBase, fieldStartMultiProbe4);
            uint64_t readOffset_1 = 0;
            uint64_t writeOffset_1 = 0;
            BOOLEAN failed_1 = ((uint8_t)0U);
            BOOLEAN ok_1 = (ProbeInit("_MultiProbe.tptr2", (uint64_t)4, destT2));
            if (ok_1 != 0) {
              uint64_t rd_1 = readOffset_1;
              uint64_t wr_1 = writeOffset_1;
              BOOLEAN ok1_1 = (ProbeAndCopyAlt((uint64_t)4, rd_1, wr_1, tptr2, destT2));
              if (ok1_1 != 0) {
                readOffset_1 = (rd_1 + (uint64_t)4);
                writeOffset_1 = (wr_1 + (uint64_t)4);
              }
              else {
                failed_1 = 1;
              }
            }
            else {
              failed_1 = 1;
            }
            uint64_t b_1;
            if (failed_1 != 0) {
              (void)(errorHandlerFn("_MultiProbe", "tptr2", "probe", 0, ctxt, (uint8_t *)(EverParseStreamOf(destT2)), 0));
              b_1 = 0;
            }
            else {
              b_1 = writeOffset_1;
            }
            BOOLEAN actionSuccessTptr2;
            if (b_1 != 0) {
              uint8_t *base_1 = (uint8_t *)(EverParseStreamOf(destT2));
              size_t len_1 = (size_t)(EverParseStreamLen(destT2));
              size_t cursor_1 = 0;
              uint8_t res_1 = ProbeValidateTCore((uint32_t)42, ctxt, errorHandlerFn, base_1, len_1, &cursor_1);
              actionSuccessTptr2 = (res_1 == EVERPARSE_STATUS_SUCCESS);
            }
            else {
              (void)(errorHandlerFn("_MultiProbe", "tptr2", EverParse3dErrorReasonOfResult(EVERPARSE_STATUS_ERROR_PROBE_FAILED), EverParse3dLegacyKind(EVERPARSE_STATUS_ERROR_PROBE_FAILED), ctxt, slBase, (uint64_t)fieldStartMultiProbe4));
              actionSuccessTptr2 = FALSE;
            }
            if (actionSuccessTptr2) {
              resultAfterMultiProbe4 = EVERPARSE_STATUS_SUCCESS;
            }
            else {
              resultAfterMultiProbe4 = EVERPARSE_STATUS_ERROR_ACTION_FAILED;
            }
          }
          else {
            resultAfterMultiProbe4 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
          }
          if (resultAfterMultiProbe4 != EVERPARSE_STATUS_SUCCESS) {
            (void)(errorHandlerFn("_MultiProbe", "tptr2", EverParse3dErrorReasonOfResult(resultAfterMultiProbe4), EverParse3dLegacyKind(resultAfterMultiProbe4), ctxt, slBase, (uint64_t)fieldStartMultiProbe4));
          }
          return resultAfterMultiProbe4;
        }
      }
    }
  }
}

uint64_t ProbeValidateMultiProbe(EVERPARSE_COPY_BUFFER_T destT1, EVERPARSE_COPY_BUFFER_T destT2, uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = ProbeValidateMultiProbeCore(destT1, destT2, ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}

static uint8_t ProbeValidateMaybeTCore(EVERPARSE_COPY_BUFFER_T dest, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
  size_t fieldStartMaybeT = slPos[0];
  BOOLEAN hasBytesForBound = ((size_t)4 <= (slLen - fieldStartMaybeT));
  if (!(hasBytesForBound)) {
    (void)(errorHandlerFn("_MaybeT", "Bound", EverParse3dErrorReasonOfResult(EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA), EverParse3dLegacyKind(EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA), ctxt, slBase, (uint64_t)fieldStartMaybeT));
    return EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  else {
    slPos[0] = (fieldStartMaybeT + (size_t)4);
    uint32_t bound = EverParse3dReadUint32(slBase, fieldStartMaybeT);
    size_t fieldStartMaybeT1 = slPos[0];
    /* Checking that we have enough space for a UINT64, i.e., 8 bytes */
    BOOLEAN hasBytesForPtr = ((size_t)8 <= (slLen - fieldStartMaybeT1));
    uint8_t resultAfterMaybeT;
    if (hasBytesForPtr) {
      slPos[0] = (fieldStartMaybeT1 + (size_t)8);
      uint64_t ptr = EverParse3dReadUint64(slBase, fieldStartMaybeT1);
      BOOLEAN actionSuccessPtr;
      if (ptr == 0) {
        actionSuccessPtr = TRUE;
      }
      else {
        uint64_t readOffset = 0;
        uint64_t writeOffset = 0;
        BOOLEAN failed = ((uint8_t)0U);
        BOOLEAN ok = (ProbeInit("_MaybeT.ptr", (uint64_t)4, dest));
        if (ok != 0) {
          uint64_t rd = readOffset;
          uint64_t wr = writeOffset;
          BOOLEAN ok1 = (ProbeAndCopy((uint64_t)4, rd, wr, ptr, dest));
          if (ok1 != 0) {
            readOffset = (rd + (uint64_t)4);
            writeOffset = (wr + (uint64_t)4);
          }
          else {
            failed = 1;
          }
        }
        else {
          failed = 1;
        }
        uint64_t b;
        if (failed != 0) {
          (void)(errorHandlerFn("_MaybeT", "ptr", "probe", 0, ctxt, (uint8_t *)(EverParseStreamOf(dest)), 0));
          b = 0;
        }
        else {
          b = writeOffset;
        }
        if (b != 0) {
          uint8_t *base = (uint8_t *)(EverParseStreamOf(dest));
          size_t len = (size_t)(EverParseStreamLen(dest));
          size_t cursor = 0;
          uint8_t res = ProbeValidateTCore(bound, ctxt, errorHandlerFn, base, len, &cursor);
          actionSuccessPtr = (res == EVERPARSE_STATUS_SUCCESS);
        }
        else {
          (void)(errorHandlerFn("_MaybeT", "ptr", EverParse3dErrorReasonOfResult(EVERPARSE_STATUS_ERROR_PROBE_FAILED), EverParse3dLegacyKind(EVERPARSE_STATUS_ERROR_PROBE_FAILED), ctxt, slBase, (uint64_t)fieldStartMaybeT1));
          actionSuccessPtr = FALSE;
        }
      }
      if (actionSuccessPtr) {
        resultAfterMaybeT = EVERPARSE_STATUS_SUCCESS;
      }
      else {
        resultAfterMaybeT = EVERPARSE_STATUS_ERROR_ACTION_FAILED;
      }
    }
    else {
      resultAfterMaybeT = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
    }
    if (resultAfterMaybeT != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("_MaybeT", "ptr", EverParse3dErrorReasonOfResult(resultAfterMaybeT), EverParse3dLegacyKind(resultAfterMaybeT), ctxt, slBase, (uint64_t)fieldStartMaybeT1));
    }
    return resultAfterMaybeT;
  }
}

uint64_t ProbeValidateMaybeT(EVERPARSE_COPY_BUFFER_T dest, uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = ProbeValidateMaybeTCore(dest, ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}

static uint8_t ProbeValidateCoercePtrCore(EVERPARSE_COPY_BUFFER_T dest, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
  size_t fieldStartCoercePtr = slPos[0];
  BOOLEAN hasBytesForBound = ((size_t)4 <= (slLen - fieldStartCoercePtr));
  if (!(hasBytesForBound)) {
    (void)(errorHandlerFn("_CoercePtr", "Bound", EverParse3dErrorReasonOfResult(EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA), EverParse3dLegacyKind(EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA), ctxt, slBase, (uint64_t)fieldStartCoercePtr));
    return EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  else {
    slPos[0] = (fieldStartCoercePtr + (size_t)4);
    uint32_t bound = EverParse3dReadUint32(slBase, fieldStartCoercePtr);
    size_t fieldStartCoercePtr1 = slPos[0];
    /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
    BOOLEAN hasBytesForPtr = ((size_t)4 <= (slLen - fieldStartCoercePtr1));
    uint8_t resultAfterCoercePtr;
    if (hasBytesForPtr) {
      slPos[0] = (fieldStartCoercePtr1 + (size_t)4);
      uint32_t ptr = EverParse3dReadUint32(slBase, fieldStartCoercePtr1);
      uint64_t src64 = (UlongToPtr(ptr));
      uint64_t readOffset = 0;
      uint64_t writeOffset = 0;
      BOOLEAN failed = ((uint8_t)0U);
      BOOLEAN ok = (ProbeInit("_CoercePtr.ptr", (uint64_t)4, dest));
      if (ok != 0) {
        uint64_t rd = readOffset;
        uint64_t wr = writeOffset;
        BOOLEAN ok1 = (ProbeAndCopy((uint64_t)4, rd, wr, src64, dest));
        if (ok1 != 0) {
          readOffset = (rd + (uint64_t)4);
          writeOffset = (wr + (uint64_t)4);
        }
        else {
          failed = 1;
        }
      }
      else {
        failed = 1;
      }
      uint64_t b;
      if (failed != 0) {
        (void)(errorHandlerFn("_CoercePtr", "ptr", "probe", 0, ctxt, (uint8_t *)(EverParseStreamOf(dest)), 0));
        b = 0;
      }
      else {
        b = writeOffset;
      }
      BOOLEAN actionSuccessPtr;
      if (b != 0) {
        uint8_t *base = (uint8_t *)(EverParseStreamOf(dest));
        size_t len = (size_t)(EverParseStreamLen(dest));
        size_t cursor = 0;
        uint8_t res = ProbeValidateTCore(bound, ctxt, errorHandlerFn, base, len, &cursor);
        actionSuccessPtr = (res == EVERPARSE_STATUS_SUCCESS);
      }
      else {
        (void)(errorHandlerFn("_CoercePtr", "ptr", EverParse3dErrorReasonOfResult(EVERPARSE_STATUS_ERROR_PROBE_FAILED), EverParse3dLegacyKind(EVERPARSE_STATUS_ERROR_PROBE_FAILED), ctxt, slBase, (uint64_t)fieldStartCoercePtr1));
        actionSuccessPtr = FALSE;
      }
      if (actionSuccessPtr) {
        resultAfterCoercePtr = EVERPARSE_STATUS_SUCCESS;
      }
      else {
        resultAfterCoercePtr = EVERPARSE_STATUS_ERROR_ACTION_FAILED;
      }
    }
    else {
      resultAfterCoercePtr = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
    }
    if (resultAfterCoercePtr != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("_CoercePtr", "ptr", EverParse3dErrorReasonOfResult(resultAfterCoercePtr), EverParse3dLegacyKind(resultAfterCoercePtr), ctxt, slBase, (uint64_t)fieldStartCoercePtr1));
    }
    return resultAfterCoercePtr;
  }
}

uint64_t ProbeValidateCoercePtr(EVERPARSE_COPY_BUFFER_T dest, uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = ProbeValidateCoercePtrCore(dest, ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}

static uint8_t ProbeValidateProbeOnlyCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  size_t fieldStartProbeOnly = slPos[0];
  BOOLEAN hasBytesForX = ((size_t)8 <= (slLen - fieldStartProbeOnly));
  uint8_t resultAfterProbeOnly;
  if (hasBytesForX) {
    slPos[0] = (fieldStartProbeOnly + (size_t)8);
    resultAfterProbeOnly = EVERPARSE_STATUS_SUCCESS;
  }
  else {
    resultAfterProbeOnly = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  if (resultAfterProbeOnly != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("_ProbeOnly", "x", EverParse3dErrorReasonOfResult(resultAfterProbeOnly), EverParse3dLegacyKind(resultAfterProbeOnly), ctxt, slBase, (uint64_t)fieldStartProbeOnly));
  }
  return resultAfterProbeOnly;
}

uint64_t ProbeValidateProbeOnly(uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = ProbeValidateProbeOnlyCore(ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}

static uint8_t ProbeValidateBothEntrypointsCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  size_t fieldStartBothEntrypoints = slPos[0];
  BOOLEAN hasBytesForX = ((size_t)8 <= (slLen - fieldStartBothEntrypoints));
  uint8_t resultAfterBothEntrypoints;
  if (hasBytesForX) {
    slPos[0] = (fieldStartBothEntrypoints + (size_t)8);
    resultAfterBothEntrypoints = EVERPARSE_STATUS_SUCCESS;
  }
  else {
    resultAfterBothEntrypoints = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  if (resultAfterBothEntrypoints != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("_BothEntrypoints", "x", EverParse3dErrorReasonOfResult(resultAfterBothEntrypoints), EverParse3dLegacyKind(resultAfterBothEntrypoints), ctxt, slBase, (uint64_t)fieldStartBothEntrypoints));
  }
  return resultAfterBothEntrypoints;
}

uint64_t ProbeValidateBothEntrypoints(uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = ProbeValidateBothEntrypointsCore(ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}

static uint8_t ProbeValidateNamedPlainEpCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  size_t fieldStartNamedPlainEp = slPos[0];
  BOOLEAN hasBytesForX = ((size_t)8 <= (slLen - fieldStartNamedPlainEp));
  uint8_t resultAfterNamedPlainEp;
  if (hasBytesForX) {
    slPos[0] = (fieldStartNamedPlainEp + (size_t)8);
    resultAfterNamedPlainEp = EVERPARSE_STATUS_SUCCESS;
  }
  else {
    resultAfterNamedPlainEp = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  if (resultAfterNamedPlainEp != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("_NamedPlainEp", "x", EverParse3dErrorReasonOfResult(resultAfterNamedPlainEp), EverParse3dLegacyKind(resultAfterNamedPlainEp), ctxt, slBase, (uint64_t)fieldStartNamedPlainEp));
  }
  return resultAfterNamedPlainEp;
}

uint64_t ProbeValidateNamedPlainEp(uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = ProbeValidateNamedPlainEpCore(ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}

static uint8_t ProbeValidateNamedProbeEpCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  size_t fieldStartNamedProbeEp = slPos[0];
  BOOLEAN hasBytesForX = ((size_t)8 <= (slLen - fieldStartNamedProbeEp));
  uint8_t resultAfterNamedProbeEp;
  if (hasBytesForX) {
    slPos[0] = (fieldStartNamedProbeEp + (size_t)8);
    resultAfterNamedProbeEp = EVERPARSE_STATUS_SUCCESS;
  }
  else {
    resultAfterNamedProbeEp = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  if (resultAfterNamedProbeEp != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("_NamedProbeEp", "x", EverParse3dErrorReasonOfResult(resultAfterNamedProbeEp), EverParse3dLegacyKind(resultAfterNamedProbeEp), ctxt, slBase, (uint64_t)fieldStartNamedProbeEp));
  }
  return resultAfterNamedProbeEp;
}

uint64_t ProbeValidateNamedProbeEp(uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = ProbeValidateNamedProbeEpCore(ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}

static uint8_t ProbeValidateNamedBothEpCore(EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  size_t fieldStartNamedBothEp = slPos[0];
  BOOLEAN hasBytesForX = ((size_t)8 <= (slLen - fieldStartNamedBothEp));
  uint8_t resultAfterNamedBothEp;
  if (hasBytesForX) {
    slPos[0] = (fieldStartNamedBothEp + (size_t)8);
    resultAfterNamedBothEp = EVERPARSE_STATUS_SUCCESS;
  }
  else {
    resultAfterNamedBothEp = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  if (resultAfterNamedBothEp != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("_NamedBothEp", "x", EverParse3dErrorReasonOfResult(resultAfterNamedBothEp), EverParse3dLegacyKind(resultAfterNamedBothEp), ctxt, slBase, (uint64_t)fieldStartNamedBothEp));
  }
  return resultAfterNamedBothEp;
}

uint64_t ProbeValidateNamedBothEp(uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = ProbeValidateNamedBothEpCore(ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}


