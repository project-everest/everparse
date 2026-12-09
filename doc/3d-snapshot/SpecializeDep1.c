#include "SpecializeDep1.h"
#include "SpecializeDep1_ExternalAPI.h"


static void SpecializeDep1CopyBytes(uint64_t numbytes, const char * tn, const char * fieldName, const char * fd, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER err, uint64_t *readOffset, uint64_t *writeOffset, BOOLEAN *failed, uint64_t src, uint64_t sz, EVERPARSE_COPY_BUFFER_T dest);
static void SpecializeDep1Specialized32ProbeUnion(uint8_t tag, const char * tn, const char * fieldName, const char * fd, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER err, uint64_t *readOffset, uint64_t *writeOffset, BOOLEAN *failed, uint64_t src, uint64_t sz, EVERPARSE_COPY_BUFFER_T dest);
static void SpecializeDep1Specialized32ProbeTlv(uint16_t ___Len, const char * tn, const char * fieldName, const char * fd, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER err, uint64_t *readOffset, uint64_t *writeOffset, BOOLEAN *failed, uint64_t src, uint64_t sz, EVERPARSE_COPY_BUFFER_T dest);
static inline uint8_t SpecializeDep1ValidateUnionCore(uint8_t tag, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static inline uint8_t SpecializeDep1ValidateTlvCore(uint16_t ___Len, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static inline uint8_t SpecializeDep1ValidateSpecializedWrapper32Core(uint16_t ___Len, EVERPARSE_COPY_BUFFER_T ___Output, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static inline uint8_t SpecializeDep1ValidateWrapperCore(void (*___probe_tlv)(uint16_t, const char *, const char *, const char *, EVERPARSE_APP_CTXT, void (*)(const char *, const char *, const char *, uint64_t, uint8_t *, uint8_t *, uint64_t), uint64_t *, uint64_t *, BOOLEAN *, uint64_t, uint64_t, EVERPARSE_COPY_BUFFER_T), uint16_t ___Len, EVERPARSE_COPY_BUFFER_T ___Output, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static void SpecializeDep1EntryProbeWrapper0Tlv(uint16_t ____arg0, const char * tn, const char * fieldName, const char * fd, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER err, uint64_t *readOffset, uint64_t *writeOffset, BOOLEAN *failed, uint64_t src, uint64_t sz, EVERPARSE_COPY_BUFFER_T dest);
static uint8_t SpecializeDep1ValidateEntryCore(BOOLEAN ___Requestor32, uint16_t ___Len, EVERPARSE_COPY_BUFFER_T ___Output, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);

static void SpecializeDep1CopyBytes(uint64_t numbytes, const char * tn, const char * fieldName, const char * fd, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER err, uint64_t *readOffset, uint64_t *writeOffset, BOOLEAN *failed, uint64_t src, uint64_t sz, EVERPARSE_COPY_BUFFER_T dest) {
  (void)tn;
  (void)fieldName;
  (void)fd;
  (void)ctxt;
  (void)err;
  (void)sz;
  uint64_t rd = readOffset[0];
  uint64_t wr = writeOffset[0];
  BOOLEAN ok = (ProbeAndCopy(numbytes, rd, wr, src, dest));
  if (ok != 0) {
    readOffset[0] = (rd + numbytes);
    writeOffset[0] = (wr + numbytes);
  }
  else {
    failed[0] = 1;
  }
}

static void SpecializeDep1Specialized32ProbeUnion(uint8_t tag, const char * tn, const char * fieldName, const char * fd, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER err, uint64_t *readOffset, uint64_t *writeOffset, BOOLEAN *failed, uint64_t src, uint64_t sz, EVERPARSE_COPY_BUFFER_T dest) {
  if (tag == 0) {
    SpecializeDep1CopyBytes(1, tn, fieldName, fd, ctxt, err, readOffset, writeOffset, failed, src, sz, dest);
    BOOLEAN hasFailed = failed[0];
    if (hasFailed != 0) {
      (void)(err(tn, fieldName, "case0", 0, ctxt, (uint8_t *)(EverParseStreamOf(dest)), 0));
    }
  }
  else {
    if (tag == 1) {
      SpecializeDep1CopyBytes(2, tn, fieldName, fd, ctxt, err, readOffset, writeOffset, failed, src, sz, dest);
      BOOLEAN hasFailed_1 = failed[0];
      if (hasFailed_1 != 0) {
        (void)(err(tn, fieldName, "case1", 0, ctxt, (uint8_t *)(EverParseStreamOf(dest)), 0));
      }
    }
    else {
      SpecializeDep1CopyBytes(4, tn, fieldName, fd, ctxt, err, readOffset, writeOffset, failed, src, sz, dest);
      BOOLEAN hasFailed_2 = failed[0];
      if (hasFailed_2 != 0) {
        (void)(err(tn, fieldName, "other", 0, ctxt, (uint8_t *)(EverParseStreamOf(dest)), 0));
      }
    }
  }
  BOOLEAN hasFailed_3 = failed[0];
  if (hasFailed_3 != 0) {
    (void)(err(tn, fieldName, "field", 0, ctxt, (uint8_t *)(EverParseStreamOf(dest)), 0));
  }
}

static void SpecializeDep1Specialized32ProbeTlv(uint16_t ___Len, const char * tn, const char * fieldName, const char * fd, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER err, uint64_t *readOffset, uint64_t *writeOffset, BOOLEAN *failed, uint64_t src, uint64_t sz, EVERPARSE_COPY_BUFFER_T dest) {
  uint64_t rd = readOffset[0];
  uint8_t v = (ProbeAndReadU8(failed, rd, src, dest));
  BOOLEAN hasFailed = failed[0];
  uint8_t res1;
  if (hasFailed != 0) {
    (void)(err(tn, fieldName, fd, 0, ctxt, (uint8_t *)(EverParseStreamOf(dest)), 0));
    res1 = v;
  }
  else {
    readOffset[0] = (rd + 1);
    res1 = v;
  }
  BOOLEAN hasFailed1 = failed[0];
  if (hasFailed1 != 0) {
    (void)(err(tn, fieldName, "tag", 0, ctxt, (uint8_t *)(EverParseStreamOf(dest)), 0));
  }
  else {
    uint64_t wr = writeOffset[0];
    BOOLEAN ok = (WriteU8(res1, wr, dest));
    if (ok != 0) {
      writeOffset[0] = (wr + 1);
    }
    else {
      failed[0] = 1;
    }
    BOOLEAN hasFailed2 = failed[0];
    if (hasFailed2 != 0) {
      (void)(err(tn, fieldName, "tag", 0, ctxt, (uint8_t *)(EverParseStreamOf(dest)), 0));
    }
    else {
      SpecializeDep1CopyBytes(4, tn, fieldName, fd, ctxt, err, readOffset, writeOffset, failed, src, sz, dest);
      BOOLEAN hasFailed3 = failed[0];
      if (hasFailed3 != 0) {
        (void)(err(tn, fieldName, "length", 0, ctxt, (uint8_t *)(EverParseStreamOf(dest)), 0));
      }
      else {
        uint64_t ctr = (uint64_t)(uint32_t)___Len;
        BOOLEAN stop = FALSE;
        while (!(stop)) {
          uint64_t c0 = ctr;
          BOOLEAN hf0 = failed[0];
          if (hf0 != 0) {
            stop = TRUE;
          }
          else {
            if (c0 == 0) {
              stop = TRUE;
            }
            else {
              uint64_t r0 = readOffset[0];
              SpecializeDep1Specialized32ProbeUnion(res1, tn, fieldName, fd, ctxt, err, readOffset, writeOffset, failed, src, sz, dest);
              BOOLEAN hasFailed4 = failed[0];
              if (hasFailed4 != 0) {
                (void)(err(tn, fieldName, "payload", 0, ctxt, (uint8_t *)(EverParseStreamOf(dest)), 0));
              }
              BOOLEAN hf1 = failed[0];
              uint64_t r1 = readOffset[0];
              if (hf1 != 0) {
                (void)(err(tn, fieldName, fd, 0, ctxt, (uint8_t *)(EverParseStreamOf(dest)), 0));
                stop = TRUE;
              }
              else {
                if (r1 == r0) {
                  (void)(err(tn, fieldName, fd, 0, ctxt, (uint8_t *)(EverParseStreamOf(dest)), 0));
                  failed[0] = 1;
                  stop = TRUE;
                }
                else {
                  uint64_t bytesRead = (r1 - r0);
                  if (c0 < bytesRead) {
                    (void)(err(tn, fieldName, fd, 0, ctxt, (uint8_t *)(EverParseStreamOf(dest)), 0));
                    failed[0] = 1;
                    stop = TRUE;
                  }
                  else {
                    ctr = (c0 - bytesRead);
                  }
                }
              }
            }
          }
        }
      }
    }
  }
}

static inline uint8_t SpecializeDep1ValidateUnionCore(uint8_t tag, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  if (tag == 0) {
    /* Validating field case0 */
    size_t fieldStartUnion = slPos[0];
    /* Checking that we have enough space for a UINT8, i.e., 1 byte */
    BOOLEAN hasBytesForCase0 = ((size_t)1 <= (slLen - fieldStartUnion));
    uint8_t resultAfterUnion;
    if (hasBytesForCase0) {
      slPos[0] = (fieldStartUnion + (size_t)1);
      resultAfterUnion = EVERPARSE_STATUS_SUCCESS;
    }
    else {
      resultAfterUnion = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
    }
    if (resultAfterUnion != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("_UNION", "case0", EverParse3dErrorReasonOfResult(resultAfterUnion), EverParse3dLegacyKind(resultAfterUnion), ctxt, slBase, (uint64_t)fieldStartUnion));
    }
    return resultAfterUnion;
  }
  else {
    if (tag == 1) {
      /* Validating field case1 */
      size_t fieldStartUnion_1 = slPos[0];
      /* Checking that we have enough space for a UINT16, i.e., 2 bytes */
      BOOLEAN hasBytesForCase1 = ((size_t)2 <= (slLen - fieldStartUnion_1));
      uint8_t resultAfterUnion_1;
      if (hasBytesForCase1) {
        slPos[0] = (fieldStartUnion_1 + (size_t)2);
        resultAfterUnion_1 = EVERPARSE_STATUS_SUCCESS;
      }
      else {
        resultAfterUnion_1 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
      }
      if (resultAfterUnion_1 != EVERPARSE_STATUS_SUCCESS) {
        (void)(errorHandlerFn("_UNION", "case1", EverParse3dErrorReasonOfResult(resultAfterUnion_1), EverParse3dLegacyKind(resultAfterUnion_1), ctxt, slBase, (uint64_t)fieldStartUnion_1));
      }
      return resultAfterUnion_1;
    }
    else {
      /* Validating field other */
      size_t fieldStartUnion_2 = slPos[0];
      /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
      BOOLEAN hasBytesForOther = ((size_t)4 <= (slLen - fieldStartUnion_2));
      uint8_t resultAfterUnion_2;
      if (hasBytesForOther) {
        slPos[0] = (fieldStartUnion_2 + (size_t)4);
        resultAfterUnion_2 = EVERPARSE_STATUS_SUCCESS;
      }
      else {
        resultAfterUnion_2 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
      }
      if (resultAfterUnion_2 != EVERPARSE_STATUS_SUCCESS) {
        (void)(errorHandlerFn("_UNION", "other", EverParse3dErrorReasonOfResult(resultAfterUnion_2), EverParse3dLegacyKind(resultAfterUnion_2), ctxt, slBase, (uint64_t)fieldStartUnion_2));
      }
      return resultAfterUnion_2;
    }
  }
}

static inline uint8_t SpecializeDep1ValidateTlvCore(uint16_t ___Len, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  /* Checking that we have enough space for a UINT8, i.e., 1 byte */
  size_t fieldStartTlv = slPos[0];
  BOOLEAN hasBytesForTag = ((size_t)1 <= (slLen - fieldStartTlv));
  if (!(hasBytesForTag)) {
    (void)(errorHandlerFn("_TLV", "tag", EverParse3dErrorReasonOfResult(EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA), EverParse3dLegacyKind(EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA), ctxt, slBase, (uint64_t)fieldStartTlv));
    return EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  else {
    slPos[0] = (fieldStartTlv + (size_t)1);
    uint8_t tag = EverParse3dReadUint8(slBase, fieldStartTlv);
    size_t fieldStartTlv1 = slPos[0];
    /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
    BOOLEAN hasBytesForLength = ((size_t)4 <= (slLen - fieldStartTlv1));
    uint8_t resultAfterTlv;
    if (!(hasBytesForLength)) {
      resultAfterTlv = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
    }
    else {
      slPos[0] = (fieldStartTlv1 + (size_t)4);
      uint32_t length = EverParse3dReadUint32(slBase, fieldStartTlv1);
      BOOLEAN lengthConstraintIsOk = (length == (uint32_t)___Len);
      if (!(lengthConstraintIsOk)) {
        resultAfterTlv = EVERPARSE_STATUS_ERROR_CONSTRAINT_FAILED;
      }
      else {
        /* Validating field payload */
        size_t fieldStartTlv2 = slPos[0];
        size_t nSz = (size_t)(uint32_t)___Len;
        size_t positionBefore = slPos[0];
        BOOLEAN hasBytes = (nSz <= (slLen - positionBefore));
        uint8_t resultAfterTlv_1;
        if (!(hasBytes)) {
          resultAfterTlv_1 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
        }
        else {
          size_t currentPosition = slPos[0];
          size_t tr = (currentPosition + nSz);
          uint8_t res = EVERPARSE_STATUS_SUCCESS;
          BOOLEAN stop = FALSE;
          while (!(stop)) {
            size_t positionBeforeListElement = slPos[0];
            BOOLEAN hasMore = (1 <= (tr - positionBeforeListElement));
            if (!(hasMore)) {
              stop = TRUE;
            }
            else {
              size_t fieldStartTlv3 = slPos[0];
              uint8_t resultAfterTlv_2 = SpecializeDep1ValidateUnionCore(tag, ctxt, errorHandlerFn, slBase, tr, slPos);
              if (resultAfterTlv_2 != EVERPARSE_STATUS_SUCCESS) {
                (void)(errorHandlerFn("_TLV", "payload.element", EverParse3dErrorReasonOfResult(resultAfterTlv_2), EverParse3dLegacyKind(resultAfterTlv_2), ctxt, slBase, (uint64_t)fieldStartTlv3));
              }
              if (!(resultAfterTlv_2 == EVERPARSE_STATUS_SUCCESS)) {
                res = resultAfterTlv_2;
                stop = TRUE;
              }
            }
          }
          if (res == EVERPARSE_STATUS_SUCCESS) {
            resultAfterTlv_1 = res;
          }
          else {
            resultAfterTlv_1 = res;
          }
        }
        if (resultAfterTlv_1 != EVERPARSE_STATUS_SUCCESS) {
          (void)(errorHandlerFn("_TLV", "payload", EverParse3dErrorReasonOfResult(resultAfterTlv_1), EverParse3dLegacyKind(resultAfterTlv_1), ctxt, slBase, (uint64_t)fieldStartTlv2));
        }
        resultAfterTlv = resultAfterTlv_1;
      }
    }
    if (resultAfterTlv != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("_TLV", "length", EverParse3dErrorReasonOfResult(resultAfterTlv), EverParse3dLegacyKind(resultAfterTlv), ctxt, slBase, (uint64_t)fieldStartTlv1));
    }
    return resultAfterTlv;
  }
}

static inline uint8_t SpecializeDep1ValidateSpecializedWrapper32Core(uint16_t ___Len, EVERPARSE_COPY_BUFFER_T ___Output, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  size_t fieldStartSpecializedWrapper32 = slPos[0];
  /* Validating field __precondition */
  BOOLEAN preconditionConstraintIsOk = (___Len > (uint16_t)5);
  uint8_t resultAfterSpecializedWrapper32;
  if (!(preconditionConstraintIsOk)) {
    resultAfterSpecializedWrapper32 = EVERPARSE_STATUS_ERROR_CONSTRAINT_FAILED;
  }
  else {
    size_t fieldStartSpecializedWrapper321 = slPos[0];
    /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
    BOOLEAN hasBytesForTlv = ((size_t)4 <= (slLen - fieldStartSpecializedWrapper321));
    uint8_t resultAfterSpecializedWrapper32_1;
    if (hasBytesForTlv) {
      slPos[0] = (fieldStartSpecializedWrapper321 + (size_t)4);
      uint32_t tlv = EverParse3dReadUint32(slBase, fieldStartSpecializedWrapper321);
      uint64_t src64 = (UlongToPtr(tlv));
      uint64_t readOffset = 0;
      uint64_t writeOffset = 0;
      BOOLEAN failed = ((uint8_t)0U);
      uint64_t sz = (uint64_t)___Len;
      BOOLEAN ok = (ProbeInit("___specialized_WRAPPER_32.tlv", sz, ___Output));
      if (ok != 0) {
        SpecializeDep1Specialized32ProbeTlv((___Len - (uint16_t)5), "___specialized_WRAPPER_32", "tlv", "probe", ctxt, errorHandlerFn, &readOffset, &writeOffset, &failed, src64, sz, ___Output);
      }
      else {
        failed = 1;
      }
      uint64_t b;
      if (failed != 0) {
        (void)(errorHandlerFn("___specialized_WRAPPER_32", "tlv", "probe", 0, ctxt, (uint8_t *)(EverParseStreamOf(___Output)), 0));
        b = 0;
      }
      else {
        b = writeOffset;
      }
      BOOLEAN actionSuccessTlv;
      if (b != 0) {
        uint8_t *base = (uint8_t *)(EverParseStreamOf(___Output));
        size_t len = (size_t)(EverParseStreamLen(___Output));
        size_t cursor = 0;
        uint8_t res = SpecializeDep1ValidateTlvCore((___Len - (uint16_t)5), ctxt, errorHandlerFn, base, len, &cursor);
        actionSuccessTlv = (res == EVERPARSE_STATUS_SUCCESS);
      }
      else {
        (void)(errorHandlerFn("___specialized_WRAPPER_32", "tlv", EverParse3dErrorReasonOfResult(EVERPARSE_STATUS_ERROR_PROBE_FAILED), EverParse3dLegacyKind(EVERPARSE_STATUS_ERROR_PROBE_FAILED), ctxt, slBase, (uint64_t)fieldStartSpecializedWrapper321));
        actionSuccessTlv = FALSE;
      }
      if (actionSuccessTlv) {
        resultAfterSpecializedWrapper32_1 = EVERPARSE_STATUS_SUCCESS;
      }
      else {
        resultAfterSpecializedWrapper32_1 = EVERPARSE_STATUS_ERROR_ACTION_FAILED;
      }
    }
    else {
      resultAfterSpecializedWrapper32_1 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
    }
    if (resultAfterSpecializedWrapper32_1 != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("___specialized_WRAPPER_32", "tlv", EverParse3dErrorReasonOfResult(resultAfterSpecializedWrapper32_1), EverParse3dLegacyKind(resultAfterSpecializedWrapper32_1), ctxt, slBase, (uint64_t)fieldStartSpecializedWrapper321));
    }
    resultAfterSpecializedWrapper32 = resultAfterSpecializedWrapper32_1;
  }
  if (resultAfterSpecializedWrapper32 != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("___specialized_WRAPPER_32", "__precondition", EverParse3dErrorReasonOfResult(resultAfterSpecializedWrapper32), EverParse3dLegacyKind(resultAfterSpecializedWrapper32), ctxt, slBase, (uint64_t)fieldStartSpecializedWrapper32));
  }
  return resultAfterSpecializedWrapper32;
}

static inline uint8_t SpecializeDep1ValidateWrapperCore(void (*___probe_tlv)(uint16_t, const char *, const char *, const char *, EVERPARSE_APP_CTXT, void (*)(const char *, const char *, const char *, uint64_t, uint8_t *, uint8_t *, uint64_t), uint64_t *, uint64_t *, BOOLEAN *, uint64_t, uint64_t, EVERPARSE_COPY_BUFFER_T), uint16_t ___Len, EVERPARSE_COPY_BUFFER_T ___Output, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  size_t fieldStartWrapper = slPos[0];
  /* Validating field __precondition */
  BOOLEAN preconditionConstraintIsOk = (___Len > (uint16_t)5);
  uint8_t resultAfterWrapper;
  if (!(preconditionConstraintIsOk)) {
    resultAfterWrapper = EVERPARSE_STATUS_ERROR_CONSTRAINT_FAILED;
  }
  else {
    size_t fieldStartWrapper1 = slPos[0];
    /* Checking that we have enough space for a UINT64, i.e., 8 bytes */
    BOOLEAN hasBytesForTlv = ((size_t)8 <= (slLen - fieldStartWrapper1));
    uint8_t resultAfterWrapper_1;
    if (hasBytesForTlv) {
      slPos[0] = (fieldStartWrapper1 + (size_t)8);
      uint64_t tlv = EverParse3dReadUint64(slBase, fieldStartWrapper1);
      uint64_t readOffset = 0;
      uint64_t writeOffset = 0;
      BOOLEAN failed = ((uint8_t)0U);
      uint64_t sz = (uint64_t)___Len;
      BOOLEAN ok = (ProbeInit("_WRAPPER.tlv", sz, ___Output));
      if (ok != 0) {
        (void)(___probe_tlv((___Len - (uint16_t)5), "_WRAPPER", "tlv", "probe", ctxt, errorHandlerFn, &readOffset, &writeOffset, &failed, tlv, sz, ___Output));
      }
      else {
        failed = 1;
      }
      uint64_t b;
      if (failed != 0) {
        (void)(errorHandlerFn("_WRAPPER", "tlv", "probe", 0, ctxt, (uint8_t *)(EverParseStreamOf(___Output)), 0));
        b = 0;
      }
      else {
        b = writeOffset;
      }
      BOOLEAN actionSuccessTlv;
      if (b != 0) {
        uint8_t *base = (uint8_t *)(EverParseStreamOf(___Output));
        size_t len = (size_t)(EverParseStreamLen(___Output));
        size_t cursor = 0;
        uint8_t res = SpecializeDep1ValidateTlvCore((___Len - (uint16_t)5), ctxt, errorHandlerFn, base, len, &cursor);
        actionSuccessTlv = (res == EVERPARSE_STATUS_SUCCESS);
      }
      else {
        (void)(errorHandlerFn("_WRAPPER", "tlv", EverParse3dErrorReasonOfResult(EVERPARSE_STATUS_ERROR_PROBE_FAILED), EverParse3dLegacyKind(EVERPARSE_STATUS_ERROR_PROBE_FAILED), ctxt, slBase, (uint64_t)fieldStartWrapper1));
        actionSuccessTlv = FALSE;
      }
      if (actionSuccessTlv) {
        resultAfterWrapper_1 = EVERPARSE_STATUS_SUCCESS;
      }
      else {
        resultAfterWrapper_1 = EVERPARSE_STATUS_ERROR_ACTION_FAILED;
      }
    }
    else {
      resultAfterWrapper_1 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
    }
    if (resultAfterWrapper_1 != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("_WRAPPER", "tlv", EverParse3dErrorReasonOfResult(resultAfterWrapper_1), EverParse3dLegacyKind(resultAfterWrapper_1), ctxt, slBase, (uint64_t)fieldStartWrapper1));
    }
    resultAfterWrapper = resultAfterWrapper_1;
  }
  if (resultAfterWrapper != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("_WRAPPER", "__precondition", EverParse3dErrorReasonOfResult(resultAfterWrapper), EverParse3dLegacyKind(resultAfterWrapper), ctxt, slBase, (uint64_t)fieldStartWrapper));
  }
  return resultAfterWrapper;
}

static void SpecializeDep1EntryProbeWrapper0Tlv(uint16_t ____arg0, const char * tn, const char * fieldName, const char * fd, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER err, uint64_t *readOffset, uint64_t *writeOffset, BOOLEAN *failed, uint64_t src, uint64_t sz, EVERPARSE_COPY_BUFFER_T dest) {
  (void)____arg0;
  (void)fd;
  BOOLEAN hasFailed = failed[0];
  if (hasFailed != 0) {
    (void)(err(tn, fieldName, "probe_and_copy_init_sz", 0, ctxt, (uint8_t *)(EverParseStreamOf(dest)), 0));
  }
  else {
    uint64_t rd = readOffset[0];
    uint64_t wr = writeOffset[0];
    BOOLEAN ok = (ProbeAndCopy(sz, rd, wr, src, dest));
    if (ok != 0) {
      readOffset[0] = (rd + sz);
      writeOffset[0] = (wr + sz);
    }
    else {
      failed[0] = 1;
    }
  }
}

static uint8_t SpecializeDep1ValidateEntryCore(BOOLEAN ___Requestor32, uint16_t ___Len, EVERPARSE_COPY_BUFFER_T ___Output, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  if (___Requestor32) {
    /* Validating field w32 */
    size_t fieldStartEntry = slPos[0];
    uint8_t resultAfterEntry = SpecializeDep1ValidateSpecializedWrapper32Core(___Len, ___Output, ctxt, errorHandlerFn, slBase, slLen, slPos);
    if (resultAfterEntry != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("_ENTRY", "w32", EverParse3dErrorReasonOfResult(resultAfterEntry), EverParse3dLegacyKind(resultAfterEntry), ctxt, slBase, (uint64_t)fieldStartEntry));
    }
    return resultAfterEntry;
  }
  else {
    if (___Requestor32 == FALSE) {
      /* Validating field w64 */
      size_t fieldStartEntry_1 = slPos[0];
      uint8_t resultAfterEntry_1 = SpecializeDep1ValidateWrapperCore(SpecializeDep1EntryProbeWrapper0Tlv, ___Len, ___Output, ctxt, errorHandlerFn, slBase, slLen, slPos);
      if (resultAfterEntry_1 != EVERPARSE_STATUS_SUCCESS) {
        (void)(errorHandlerFn("_ENTRY", "w64", EverParse3dErrorReasonOfResult(resultAfterEntry_1), EverParse3dLegacyKind(resultAfterEntry_1), ctxt, slBase, (uint64_t)fieldStartEntry_1));
      }
      return resultAfterEntry_1;
    }
    else {
      size_t scanOffset = 0;
      size_t streamPositionAtX14 = slPos[0];
      uint8_t resultAfterX14 = EVERPARSE_STATUS_ERROR_IMPOSSIBLE;
      if (resultAfterX14 != EVERPARSE_STATUS_SUCCESS) {
        (void)(errorHandlerFn("_ENTRY", "_x_14", EverParse3dErrorReasonOfResult(resultAfterX14), EverParse3dLegacyKind(resultAfterX14), ctxt, slBase, ((uint64_t)streamPositionAtX14 + (uint64_t)scanOffset)));
      }
      if (resultAfterX14 == EVERPARSE_STATUS_SUCCESS) {
        size_t currentPosition = slPos[0];
        slPos[0] = (currentPosition + scanOffset);
        return EVERPARSE_STATUS_SUCCESS;
      }
      else {
        return resultAfterX14;
      }
    }
  }
}

uint64_t SpecializeDep1ValidateEntry(BOOLEAN ___Requestor32, uint16_t ___Len, EVERPARSE_COPY_BUFFER_T ___Output, uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = SpecializeDep1ValidateEntryCore((___Requestor32 != 0), ___Len, ___Output, ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}


