#include "Specialize1.h"
#include "Specialize1_ExternalAPI.h"


static void Specialize1CopyBytes(uint64_t numbytes, const char * tn, const char * fieldName, const char * fd, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER err, uint64_t *readOffset, uint64_t *writeOffset, BOOLEAN *failed, uint64_t src, uint64_t sz, EVERPARSE_COPY_BUFFER_T dest);
static void Specialize1SkipBytesWrite(uint64_t numbytes, const char * tn, const char * fieldName, const char * fd, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER err, uint64_t *readOffset, uint64_t *writeOffset, BOOLEAN *failed, uint64_t src, uint64_t sz, EVERPARSE_COPY_BUFFER_T dest);
static void Specialize1ReadAndCoercePointer(const char * fieldname, const char * tn, const char * fieldName, const char * fd, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER err, uint64_t *readOffset, uint64_t *writeOffset, BOOLEAN *failed, uint64_t src, uint64_t sz, EVERPARSE_COPY_BUFFER_T dest);
static void Specialize1Specialized32ProbeS64(uint32_t bound, const char * tn, const char * fieldName, const char * fd, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER err, uint64_t *readOffset, uint64_t *writeOffset, BOOLEAN *failed, uint64_t src, uint64_t sz, EVERPARSE_COPY_BUFFER_T dest);
static inline uint8_t Specialize1ValidateTCore(uint32_t bound, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static inline uint8_t Specialize1ValidateS64Core(void (*___probe_ptrT)(uint32_t, const char *, const char *, const char *, EVERPARSE_APP_CTXT, void (*)(const char *, const char *, const char *, uint64_t, uint8_t *, uint8_t *, uint64_t), uint64_t *, uint64_t *, BOOLEAN *, uint64_t, uint64_t, EVERPARSE_COPY_BUFFER_T), uint32_t bound, EVERPARSE_COPY_BUFFER_T dest, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static void Specialize1Specialized32ProbeT(uint32_t bound, const char * tn, const char * fieldName, const char * fd, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER err, uint64_t *readOffset, uint64_t *writeOffset, BOOLEAN *failed, uint64_t src, uint64_t sz, EVERPARSE_COPY_BUFFER_T dest);
static inline uint8_t Specialize1ValidateSpecializedR32Core(EVERPARSE_COPY_BUFFER_T destS, EVERPARSE_COPY_BUFFER_T destT, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static inline uint8_t Specialize1ValidateR64Core(void (*___probe__S64_0)(uint32_t, const char *, const char *, const char *, EVERPARSE_APP_CTXT, void (*)(const char *, const char *, const char *, uint64_t, uint8_t *, uint8_t *, uint64_t), uint64_t *, uint64_t *, BOOLEAN *, uint64_t, uint64_t, EVERPARSE_COPY_BUFFER_T), void (*___probe_ptrS)(uint32_t, const char *, const char *, const char *, EVERPARSE_APP_CTXT, void (*)(const char *, const char *, const char *, uint64_t, uint8_t *, uint8_t *, uint64_t), uint64_t *, uint64_t *, BOOLEAN *, uint64_t, uint64_t, EVERPARSE_COPY_BUFFER_T), EVERPARSE_COPY_BUFFER_T destS, EVERPARSE_COPY_BUFFER_T destT, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static void Specialize1RProbeFieldR640T(uint32_t ____arg0, const char * tn, const char * fieldName, const char * fd, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER err, uint64_t *readOffset, uint64_t *writeOffset, BOOLEAN *failed, uint64_t src, uint64_t sz, EVERPARSE_COPY_BUFFER_T dest);
static void Specialize1RProbeFieldR641S64(uint32_t ____arg0, const char * tn, const char * fieldName, const char * fd, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER err, uint64_t *readOffset, uint64_t *writeOffset, BOOLEAN *failed, uint64_t src, uint64_t sz, EVERPARSE_COPY_BUFFER_T dest);
static uint8_t Specialize1ValidateRCore(BOOLEAN requestor32, EVERPARSE_COPY_BUFFER_T destS, EVERPARSE_COPY_BUFFER_T destT, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static void Specialize1R32AttemptProbePtrSS32attempt(uint32_t ____arg0, const char * tn, const char * fieldName, const char * fd, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER err, uint64_t *readOffset, uint64_t *writeOffset, BOOLEAN *failed, uint64_t src, uint64_t sz, EVERPARSE_COPY_BUFFER_T dest);
static void Specialize1S32attemptProbePtrTT(uint32_t ____arg0, const char * tn, const char * fieldName, const char * fd, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER err, uint64_t *readOffset, uint64_t *writeOffset, BOOLEAN *failed, uint64_t src, uint64_t sz, EVERPARSE_COPY_BUFFER_T dest);
static inline uint8_t Specialize1ValidateS32AttemptCore(uint32_t bound, EVERPARSE_COPY_BUFFER_T dest, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static inline uint8_t Specialize1ValidateR32AttemptCore(EVERPARSE_COPY_BUFFER_T destS, EVERPARSE_COPY_BUFFER_T destT, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);
static void Specialize1RmuxProbeFieldR640T(uint32_t ____arg0, const char * tn, const char * fieldName, const char * fd, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER err, uint64_t *readOffset, uint64_t *writeOffset, BOOLEAN *failed, uint64_t src, uint64_t sz, EVERPARSE_COPY_BUFFER_T dest);
static void Specialize1RmuxProbeFieldR641S64(uint32_t ____arg0, const char * tn, const char * fieldName, const char * fd, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER err, uint64_t *readOffset, uint64_t *writeOffset, BOOLEAN *failed, uint64_t src, uint64_t sz, EVERPARSE_COPY_BUFFER_T dest);
static uint8_t Specialize1ValidateRmuxCore(BOOLEAN requestor32, EVERPARSE_COPY_BUFFER_T destS, EVERPARSE_COPY_BUFFER_T destT, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos);

static void Specialize1CopyBytes(uint64_t numbytes, const char * tn, const char * fieldName, const char * fd, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER err, uint64_t *readOffset, uint64_t *writeOffset, BOOLEAN *failed, uint64_t src, uint64_t sz, EVERPARSE_COPY_BUFFER_T dest) {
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

static void Specialize1SkipBytesWrite(uint64_t numbytes, const char * tn, const char * fieldName, const char * fd, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER err, uint64_t *readOffset, uint64_t *writeOffset, BOOLEAN *failed, uint64_t src, uint64_t sz, EVERPARSE_COPY_BUFFER_T dest) {
  (void)tn;
  (void)fieldName;
  (void)fd;
  (void)ctxt;
  (void)err;
  (void)readOffset;
  (void)src;
  (void)sz;
  (void)dest;
  uint64_t wr = writeOffset[0];
  if (wr <= ((UINT64_MAX) - numbytes)) {
    writeOffset[0] = (wr + numbytes);
  }
  else {
    failed[0] = 1;
  }
}

static void Specialize1ReadAndCoercePointer(const char * fieldname, const char * tn, const char * fieldName, const char * fd, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER err, uint64_t *readOffset, uint64_t *writeOffset, BOOLEAN *failed, uint64_t src, uint64_t sz, EVERPARSE_COPY_BUFFER_T dest) {
  (void)sz;
  uint64_t rd = readOffset[0];
  uint32_t v = (ProbeAndReadU32(failed, rd, src, dest));
  BOOLEAN hasFailed = failed[0];
  uint32_t res1;
  if (hasFailed != 0) {
    (void)(err(tn, fieldName, fd, 0, ctxt, (uint8_t *)(EverParseStreamOf(dest)), 0));
    res1 = v;
  }
  else {
    readOffset[0] = (rd + 4);
    res1 = v;
  }
  BOOLEAN hasFailed1 = failed[0];
  if (hasFailed1 != 0) {
    (void)(err(tn, fieldName, fieldname, 0, ctxt, (uint8_t *)(EverParseStreamOf(dest)), 0));
  }
  else {
    uint64_t res11 = (UlongToPtr(res1));
    BOOLEAN hasFailed2 = failed[0];
    if (hasFailed2 != 0) {
      (void)(err(tn, fieldName, fieldname, 0, ctxt, (uint8_t *)(EverParseStreamOf(dest)), 0));
    }
    else {
      uint64_t wr = writeOffset[0];
      BOOLEAN ok = (WriteU64(res11, wr, dest));
      if (ok != 0) {
        writeOffset[0] = (wr + 8);
      }
      else {
        failed[0] = 1;
      }
    }
  }
}

static void Specialize1Specialized32ProbeS64(uint32_t bound, const char * tn, const char * fieldName, const char * fd, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER err, uint64_t *readOffset, uint64_t *writeOffset, BOOLEAN *failed, uint64_t src, uint64_t sz, EVERPARSE_COPY_BUFFER_T dest) {
  (void)bound;
  Specialize1CopyBytes(4, tn, fieldName, fd, ctxt, err, readOffset, writeOffset, failed, src, sz, dest);
  BOOLEAN hasFailed = failed[0];
  if (hasFailed != 0) {
    (void)(err(tn, fieldName, "s1", 0, ctxt, (uint8_t *)(EverParseStreamOf(dest)), 0));
  }
  else {
    Specialize1SkipBytesWrite(4, tn, fieldName, fd, ctxt, err, readOffset, writeOffset, failed, src, sz, dest);
    BOOLEAN hasFailed1 = failed[0];
    if (hasFailed1 != 0) {
      (void)(err(tn, fieldName, "alignment", 0, ctxt, (uint8_t *)(EverParseStreamOf(dest)), 0));
    }
    else {
      Specialize1ReadAndCoercePointer("ptrT", tn, fieldName, fd, ctxt, err, readOffset, writeOffset, failed, src, sz, dest);
      BOOLEAN hasFailed2 = failed[0];
      if (hasFailed2 != 0) {
        (void)(err(tn, fieldName, "ptrT", 0, ctxt, (uint8_t *)(EverParseStreamOf(dest)), 0));
      }
      else {
        Specialize1CopyBytes(4, tn, fieldName, fd, ctxt, err, readOffset, writeOffset, failed, src, sz, dest);
        BOOLEAN hasFailed3 = failed[0];
        if (hasFailed3 != 0) {
          (void)(err(tn, fieldName, "s2", 0, ctxt, (uint8_t *)(EverParseStreamOf(dest)), 0));
        }
        else {
          Specialize1SkipBytesWrite(4, tn, fieldName, fd, ctxt, err, readOffset, writeOffset, failed, src, sz, dest);
          BOOLEAN hasFailed4 = failed[0];
          if (hasFailed4 != 0) {
            (void)(err(tn, fieldName, "alignment", 0, ctxt, (uint8_t *)(EverParseStreamOf(dest)), 0));
          }
        }
      }
    }
  }
}

static inline uint8_t Specialize1ValidateTCore(uint32_t bound, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  /* Validating field t1 */
  size_t fieldStartT = slPos[0];
  /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
  BOOLEAN hasBytesForT1 = ((size_t)4 <= (slLen - fieldStartT));
  uint8_t resultAfterT;
  if (hasBytesForT1) {
    slPos[0] = (fieldStartT + (size_t)4);
    resultAfterT = EVERPARSE_STATUS_SUCCESS;
  }
  else {
    resultAfterT = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  if (resultAfterT != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("_T", "t1", EverParse3dErrorReasonOfResult(resultAfterT), EverParse3dLegacyKind(resultAfterT), ctxt, slBase, (uint64_t)fieldStartT));
  }
  if (resultAfterT != EVERPARSE_STATUS_SUCCESS) {
    return resultAfterT;
  }
  else {
    /* Validating field t2 */
    size_t fieldStartT1 = slPos[0];
    /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
    BOOLEAN hasBytesForT2Refinement = ((size_t)4 <= (slLen - fieldStartT1));
    uint8_t resultAfterT1;
    if (hasBytesForT2Refinement) {
      /* reading field_value */
      slPos[0] = (fieldStartT1 + (size_t)4);
      uint32_t t2Refinement = EverParse3dReadUint32(slBase, fieldStartT1);
      /* start: checking constraint */
      BOOLEAN t2RefinementConstraintIsOk = (t2Refinement <= bound);
      /* end: checking constraint */
      if (t2RefinementConstraintIsOk) {
        resultAfterT1 = EVERPARSE_STATUS_SUCCESS;
      }
      else {
        resultAfterT1 = EVERPARSE_STATUS_ERROR_CONSTRAINT_FAILED;
      }
    }
    else {
      resultAfterT1 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
    }
    if (resultAfterT1 != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("_T", "t2.refinement", EverParse3dErrorReasonOfResult(resultAfterT1), EverParse3dLegacyKind(resultAfterT1), ctxt, slBase, (uint64_t)fieldStartT1));
    }
    return resultAfterT1;
  }
}

static inline uint8_t Specialize1ValidateS64Core(void (*___probe_ptrT)(uint32_t, const char *, const char *, const char *, EVERPARSE_APP_CTXT, void (*)(const char *, const char *, const char *, uint64_t, uint8_t *, uint8_t *, uint64_t), uint64_t *, uint64_t *, BOOLEAN *, uint64_t, uint64_t, EVERPARSE_COPY_BUFFER_T), uint32_t bound, EVERPARSE_COPY_BUFFER_T dest, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  size_t fieldStartS64 = slPos[0];
  /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
  BOOLEAN hasBytesForS1 = ((size_t)4 <= (slLen - fieldStartS64));
  uint8_t resultAfterS64;
  if (!(hasBytesForS1)) {
    resultAfterS64 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  else {
    slPos[0] = (fieldStartS64 + (size_t)4);
    uint32_t s1 = EverParse3dReadUint32(slBase, fieldStartS64);
    BOOLEAN s1ConstraintIsOk = (s1 <= bound);
    if (!(s1ConstraintIsOk)) {
      resultAfterS64 = EVERPARSE_STATUS_ERROR_CONSTRAINT_FAILED;
    }
    else {
      /* Validating field ___alignment_padding_4 */
      size_t fieldStartS641 = slPos[0];
      BOOLEAN hasBytesFor = ((size_t)4 <= (slLen - fieldStartS641));
      uint8_t resultAfterS64_1;
      if (hasBytesFor) {
        slPos[0] = (fieldStartS641 + (size_t)4);
        resultAfterS64_1 = EVERPARSE_STATUS_SUCCESS;
      }
      else {
        resultAfterS64_1 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
      }
      if (resultAfterS64_1 != EVERPARSE_STATUS_SUCCESS) {
        (void)(errorHandlerFn("_S64", "___alignment_padding_4", EverParse3dErrorReasonOfResult(resultAfterS64_1), EverParse3dLegacyKind(resultAfterS64_1), ctxt, slBase, (uint64_t)fieldStartS641));
      }
      if (resultAfterS64_1 != EVERPARSE_STATUS_SUCCESS) {
        resultAfterS64 = resultAfterS64_1;
      }
      else {
        size_t fieldStartS642 = slPos[0];
        /* Checking that we have enough space for a UINT64, i.e., 8 bytes */
        BOOLEAN hasBytesForPtrT = ((size_t)8 <= (slLen - fieldStartS642));
        uint8_t resultAfterS641;
        if (hasBytesForPtrT) {
          slPos[0] = (fieldStartS642 + (size_t)8);
          uint64_t ptrT = EverParse3dReadUint64(slBase, fieldStartS642);
          uint64_t readOffset = 0;
          uint64_t writeOffset = 0;
          BOOLEAN failed = ((uint8_t)0U);
          uint64_t sz = (uint64_t)8;
          BOOLEAN ok = (ProbeInit("_S64.ptrT", sz, dest));
          if (ok != 0) {
            (void)(___probe_ptrT(s1, "_S64", "ptrT", "probe", ctxt, errorHandlerFn, &readOffset, &writeOffset, &failed, ptrT, sz, dest));
          }
          else {
            failed = 1;
          }
          uint64_t b;
          if (failed != 0) {
            (void)(errorHandlerFn("_S64", "ptrT", "probe", 0, ctxt, (uint8_t *)(EverParseStreamOf(dest)), 0));
            b = 0;
          }
          else {
            b = writeOffset;
          }
          BOOLEAN actionSuccessPtrT;
          if (b != 0) {
            uint8_t *base = (uint8_t *)(EverParseStreamOf(dest));
            size_t len = (size_t)(EverParseStreamLen(dest));
            size_t cursor = 0;
            uint8_t res = Specialize1ValidateTCore(s1, ctxt, errorHandlerFn, base, len, &cursor);
            actionSuccessPtrT = (res == EVERPARSE_STATUS_SUCCESS);
          }
          else {
            (void)(errorHandlerFn("_S64", "ptrT", EverParse3dErrorReasonOfResult(EVERPARSE_STATUS_ERROR_PROBE_FAILED), EverParse3dLegacyKind(EVERPARSE_STATUS_ERROR_PROBE_FAILED), ctxt, slBase, (uint64_t)fieldStartS642));
            actionSuccessPtrT = FALSE;
          }
          if (actionSuccessPtrT) {
            resultAfterS641 = EVERPARSE_STATUS_SUCCESS;
          }
          else {
            resultAfterS641 = EVERPARSE_STATUS_ERROR_ACTION_FAILED;
          }
        }
        else {
          resultAfterS641 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
        }
        if (resultAfterS641 != EVERPARSE_STATUS_SUCCESS) {
          (void)(errorHandlerFn("_S64", "ptrT", EverParse3dErrorReasonOfResult(resultAfterS641), EverParse3dLegacyKind(resultAfterS641), ctxt, slBase, (uint64_t)fieldStartS642));
        }
        if (resultAfterS641 != EVERPARSE_STATUS_SUCCESS) {
          resultAfterS64 = resultAfterS641;
        }
        else {
          size_t fieldStartS643 = slPos[0];
          BOOLEAN hasBytesForS2 = ((size_t)8 <= (slLen - fieldStartS643));
          uint8_t resultAfterS642;
          if (hasBytesForS2) {
            slPos[0] = (fieldStartS643 + (size_t)8);
            resultAfterS642 = EVERPARSE_STATUS_SUCCESS;
          }
          else {
            resultAfterS642 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
          }
          if (resultAfterS642 != EVERPARSE_STATUS_SUCCESS) {
            (void)(errorHandlerFn("_S64", "s2", EverParse3dErrorReasonOfResult(resultAfterS642), EverParse3dLegacyKind(resultAfterS642), ctxt, slBase, (uint64_t)fieldStartS643));
          }
          resultAfterS64 = resultAfterS642;
        }
      }
    }
  }
  if (resultAfterS64 != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("_S64", "s1", EverParse3dErrorReasonOfResult(resultAfterS64), EverParse3dLegacyKind(resultAfterS64), ctxt, slBase, (uint64_t)fieldStartS64));
  }
  return resultAfterS64;
}

static void Specialize1Specialized32ProbeT(uint32_t bound, const char * tn, const char * fieldName, const char * fd, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER err, uint64_t *readOffset, uint64_t *writeOffset, BOOLEAN *failed, uint64_t src, uint64_t sz, EVERPARSE_COPY_BUFFER_T dest) {
  (void)bound;
  Specialize1CopyBytes(8, tn, fieldName, fd, ctxt, err, readOffset, writeOffset, failed, src, sz, dest);
  BOOLEAN hasFailed = failed[0];
  if (hasFailed != 0) {
    (void)(err(tn, fieldName, "t1", 0, ctxt, (uint8_t *)(EverParseStreamOf(dest)), 0));
  }
}

static inline uint8_t Specialize1ValidateSpecializedR32Core(EVERPARSE_COPY_BUFFER_T destS, EVERPARSE_COPY_BUFFER_T destT, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
  size_t fieldStartSpecializedR32 = slPos[0];
  BOOLEAN hasBytesForR1 = ((size_t)4 <= (slLen - fieldStartSpecializedR32));
  if (!(hasBytesForR1)) {
    (void)(errorHandlerFn("___specialized_R32", "r1", EverParse3dErrorReasonOfResult(EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA), EverParse3dLegacyKind(EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA), ctxt, slBase, (uint64_t)fieldStartSpecializedR32));
    return EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  else {
    slPos[0] = (fieldStartSpecializedR32 + (size_t)4);
    uint32_t r1 = EverParse3dReadUint32(slBase, fieldStartSpecializedR32);
    size_t fieldStartSpecializedR321 = slPos[0];
    /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
    BOOLEAN hasBytesForPtrS = ((size_t)4 <= (slLen - fieldStartSpecializedR321));
    uint8_t resultAfterSpecializedR32;
    if (hasBytesForPtrS) {
      slPos[0] = (fieldStartSpecializedR321 + (size_t)4);
      uint32_t ptrS = EverParse3dReadUint32(slBase, fieldStartSpecializedR321);
      uint64_t src64 = (UlongToPtr(ptrS));
      uint64_t readOffset = 0;
      uint64_t writeOffset = 0;
      BOOLEAN failed = ((uint8_t)0U);
      uint64_t sz = (uint64_t)24;
      BOOLEAN ok = (ProbeInit("___specialized_R32.ptrS", sz, destS));
      if (ok != 0) {
        Specialize1Specialized32ProbeS64(r1, "___specialized_R32", "ptrS", "probe", ctxt, errorHandlerFn, &readOffset, &writeOffset, &failed, src64, sz, destS);
      }
      else {
        failed = 1;
      }
      uint64_t b;
      if (failed != 0) {
        (void)(errorHandlerFn("___specialized_R32", "ptrS", "probe", 0, ctxt, (uint8_t *)(EverParseStreamOf(destS)), 0));
        b = 0;
      }
      else {
        b = writeOffset;
      }
      BOOLEAN actionSuccessPtrS;
      if (b != 0) {
        uint8_t *base = (uint8_t *)(EverParseStreamOf(destS));
        size_t len = (size_t)(EverParseStreamLen(destS));
        size_t cursor = 0;
        uint8_t res = Specialize1ValidateS64Core(Specialize1Specialized32ProbeT, r1, destT, ctxt, errorHandlerFn, base, len, &cursor);
        actionSuccessPtrS = (res == EVERPARSE_STATUS_SUCCESS);
      }
      else {
        (void)(errorHandlerFn("___specialized_R32", "ptrS", EverParse3dErrorReasonOfResult(EVERPARSE_STATUS_ERROR_PROBE_FAILED), EverParse3dLegacyKind(EVERPARSE_STATUS_ERROR_PROBE_FAILED), ctxt, slBase, (uint64_t)fieldStartSpecializedR321));
        actionSuccessPtrS = FALSE;
      }
      if (actionSuccessPtrS) {
        resultAfterSpecializedR32 = EVERPARSE_STATUS_SUCCESS;
      }
      else {
        resultAfterSpecializedR32 = EVERPARSE_STATUS_ERROR_ACTION_FAILED;
      }
    }
    else {
      resultAfterSpecializedR32 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
    }
    if (resultAfterSpecializedR32 != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("___specialized_R32", "ptrS", EverParse3dErrorReasonOfResult(resultAfterSpecializedR32), EverParse3dLegacyKind(resultAfterSpecializedR32), ctxt, slBase, (uint64_t)fieldStartSpecializedR321));
    }
    return resultAfterSpecializedR32;
  }
}

static inline uint8_t Specialize1ValidateR64Core(void (*___probe__S64_0)(uint32_t, const char *, const char *, const char *, EVERPARSE_APP_CTXT, void (*)(const char *, const char *, const char *, uint64_t, uint8_t *, uint8_t *, uint64_t), uint64_t *, uint64_t *, BOOLEAN *, uint64_t, uint64_t, EVERPARSE_COPY_BUFFER_T), void (*___probe_ptrS)(uint32_t, const char *, const char *, const char *, EVERPARSE_APP_CTXT, void (*)(const char *, const char *, const char *, uint64_t, uint8_t *, uint8_t *, uint64_t), uint64_t *, uint64_t *, BOOLEAN *, uint64_t, uint64_t, EVERPARSE_COPY_BUFFER_T), EVERPARSE_COPY_BUFFER_T destS, EVERPARSE_COPY_BUFFER_T destT, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
  size_t fieldStartR64 = slPos[0];
  BOOLEAN hasBytesForR1 = ((size_t)4 <= (slLen - fieldStartR64));
  if (!(hasBytesForR1)) {
    (void)(errorHandlerFn("_R64", "r1", EverParse3dErrorReasonOfResult(EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA), EverParse3dLegacyKind(EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA), ctxt, slBase, (uint64_t)fieldStartR64));
    return EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  else {
    slPos[0] = (fieldStartR64 + (size_t)4);
    uint32_t r1 = EverParse3dReadUint32(slBase, fieldStartR64);
    /* Validating field ___alignment_padding_6 */
    size_t fieldStartR641 = slPos[0];
    BOOLEAN hasBytesFor = ((size_t)4 <= (slLen - fieldStartR641));
    uint8_t resultAfterR64;
    if (hasBytesFor) {
      slPos[0] = (fieldStartR641 + (size_t)4);
      resultAfterR64 = EVERPARSE_STATUS_SUCCESS;
    }
    else {
      resultAfterR64 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
    }
    if (resultAfterR64 != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("_R64", "___alignment_padding_6", EverParse3dErrorReasonOfResult(resultAfterR64), EverParse3dLegacyKind(resultAfterR64), ctxt, slBase, (uint64_t)fieldStartR641));
    }
    if (resultAfterR64 != EVERPARSE_STATUS_SUCCESS) {
      return resultAfterR64;
    }
    else {
      size_t fieldStartR642 = slPos[0];
      /* Checking that we have enough space for a UINT64, i.e., 8 bytes */
      BOOLEAN hasBytesForPtrS = ((size_t)8 <= (slLen - fieldStartR642));
      uint8_t resultAfterR641;
      if (hasBytesForPtrS) {
        slPos[0] = (fieldStartR642 + (size_t)8);
        uint64_t ptrS = EverParse3dReadUint64(slBase, fieldStartR642);
        uint64_t readOffset = 0;
        uint64_t writeOffset = 0;
        BOOLEAN failed = ((uint8_t)0U);
        uint64_t sz = (uint64_t)24;
        BOOLEAN ok = (ProbeInit("_R64.ptrS", sz, destS));
        if (ok != 0) {
          (void)(___probe_ptrS(r1, "_R64", "ptrS", "probe", ctxt, errorHandlerFn, &readOffset, &writeOffset, &failed, ptrS, sz, destS));
        }
        else {
          failed = 1;
        }
        uint64_t b;
        if (failed != 0) {
          (void)(errorHandlerFn("_R64", "ptrS", "probe", 0, ctxt, (uint8_t *)(EverParseStreamOf(destS)), 0));
          b = 0;
        }
        else {
          b = writeOffset;
        }
        BOOLEAN actionSuccessPtrS;
        if (b != 0) {
          uint8_t *base = (uint8_t *)(EverParseStreamOf(destS));
          size_t len = (size_t)(EverParseStreamLen(destS));
          size_t cursor = 0;
          uint8_t res = Specialize1ValidateS64Core(___probe__S64_0, r1, destT, ctxt, errorHandlerFn, base, len, &cursor);
          actionSuccessPtrS = (res == EVERPARSE_STATUS_SUCCESS);
        }
        else {
          (void)(errorHandlerFn("_R64", "ptrS", EverParse3dErrorReasonOfResult(EVERPARSE_STATUS_ERROR_PROBE_FAILED), EverParse3dLegacyKind(EVERPARSE_STATUS_ERROR_PROBE_FAILED), ctxt, slBase, (uint64_t)fieldStartR642));
          actionSuccessPtrS = FALSE;
        }
        if (actionSuccessPtrS) {
          resultAfterR641 = EVERPARSE_STATUS_SUCCESS;
        }
        else {
          resultAfterR641 = EVERPARSE_STATUS_ERROR_ACTION_FAILED;
        }
      }
      else {
        resultAfterR641 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
      }
      if (resultAfterR641 != EVERPARSE_STATUS_SUCCESS) {
        (void)(errorHandlerFn("_R64", "ptrS", EverParse3dErrorReasonOfResult(resultAfterR641), EverParse3dLegacyKind(resultAfterR641), ctxt, slBase, (uint64_t)fieldStartR642));
      }
      return resultAfterR641;
    }
  }
}

static void Specialize1RProbeFieldR640T(uint32_t ____arg0, const char * tn, const char * fieldName, const char * fd, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER err, uint64_t *readOffset, uint64_t *writeOffset, BOOLEAN *failed, uint64_t src, uint64_t sz, EVERPARSE_COPY_BUFFER_T dest) {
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

static void Specialize1RProbeFieldR641S64(uint32_t ____arg0, const char * tn, const char * fieldName, const char * fd, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER err, uint64_t *readOffset, uint64_t *writeOffset, BOOLEAN *failed, uint64_t src, uint64_t sz, EVERPARSE_COPY_BUFFER_T dest) {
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

static uint8_t Specialize1ValidateRCore(BOOLEAN requestor32, EVERPARSE_COPY_BUFFER_T destS, EVERPARSE_COPY_BUFFER_T destT, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  if (requestor32) {
    /* Validating field r32 */
    size_t fieldStartR = slPos[0];
    uint8_t resultAfterR = Specialize1ValidateSpecializedR32Core(destS, destT, ctxt, errorHandlerFn, slBase, slLen, slPos);
    if (resultAfterR != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("___R", "r32", EverParse3dErrorReasonOfResult(resultAfterR), EverParse3dLegacyKind(resultAfterR), ctxt, slBase, (uint64_t)fieldStartR));
    }
    return resultAfterR;
  }
  else {
    /* Validating field r64 */
    size_t fieldStartR_1 = slPos[0];
    uint8_t resultAfterR_1 = Specialize1ValidateR64Core(Specialize1RProbeFieldR640T, Specialize1RProbeFieldR641S64, destS, destT, ctxt, errorHandlerFn, slBase, slLen, slPos);
    if (resultAfterR_1 != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("___R", "r64", EverParse3dErrorReasonOfResult(resultAfterR_1), EverParse3dLegacyKind(resultAfterR_1), ctxt, slBase, (uint64_t)fieldStartR_1));
    }
    return resultAfterR_1;
  }
}

uint64_t Specialize1ValidateR(BOOLEAN requestor32, EVERPARSE_COPY_BUFFER_T destS, EVERPARSE_COPY_BUFFER_T destT, uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = Specialize1ValidateRCore((requestor32 != 0), destS, destT, ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}

static void Specialize1R32AttemptProbePtrSS32attempt(uint32_t ____arg0, const char * tn, const char * fieldName, const char * fd, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER err, uint64_t *readOffset, uint64_t *writeOffset, BOOLEAN *failed, uint64_t src, uint64_t sz, EVERPARSE_COPY_BUFFER_T dest) {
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

static void Specialize1S32attemptProbePtrTT(uint32_t ____arg0, const char * tn, const char * fieldName, const char * fd, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER err, uint64_t *readOffset, uint64_t *writeOffset, BOOLEAN *failed, uint64_t src, uint64_t sz, EVERPARSE_COPY_BUFFER_T dest) {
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

static inline uint8_t Specialize1ValidateS32AttemptCore(uint32_t bound, EVERPARSE_COPY_BUFFER_T dest, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  size_t fieldStartS32Attempt = slPos[0];
  /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
  BOOLEAN hasBytesForF = ((size_t)4 <= (slLen - fieldStartS32Attempt));
  uint8_t resultAfterS32Attempt;
  if (!(hasBytesForF)) {
    resultAfterS32Attempt = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  else {
    slPos[0] = (fieldStartS32Attempt + (size_t)4);
    uint32_t f = EverParse3dReadUint32(slBase, fieldStartS32Attempt);
    BOOLEAN fConstraintIsOk = (f <= bound);
    if (!(fConstraintIsOk)) {
      resultAfterS32Attempt = EVERPARSE_STATUS_ERROR_CONSTRAINT_FAILED;
    }
    else {
      size_t fieldStartS32Attempt1 = slPos[0];
      /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
      BOOLEAN hasBytesForPtrT = ((size_t)4 <= (slLen - fieldStartS32Attempt1));
      uint8_t resultAfterS32Attempt_1;
      if (hasBytesForPtrT) {
        slPos[0] = (fieldStartS32Attempt1 + (size_t)4);
        uint32_t ptrT = EverParse3dReadUint32(slBase, fieldStartS32Attempt1);
        uint64_t src64 = (UlongToPtr(ptrT));
        uint64_t readOffset = 0;
        uint64_t writeOffset = 0;
        BOOLEAN failed = ((uint8_t)0U);
        uint64_t sz = (uint64_t)8;
        BOOLEAN ok = (ProbeInit("_S32_Attempt.ptrT", sz, dest));
        if (ok != 0) {
          Specialize1S32attemptProbePtrTT(f, "_S32_Attempt", "ptrT", "probe", ctxt, errorHandlerFn, &readOffset, &writeOffset, &failed, src64, sz, dest);
        }
        else {
          failed = 1;
        }
        uint64_t b;
        if (failed != 0) {
          (void)(errorHandlerFn("_S32_Attempt", "ptrT", "probe", 0, ctxt, (uint8_t *)(EverParseStreamOf(dest)), 0));
          b = 0;
        }
        else {
          b = writeOffset;
        }
        BOOLEAN actionSuccessPtrT;
        if (b != 0) {
          uint8_t *base = (uint8_t *)(EverParseStreamOf(dest));
          size_t len = (size_t)(EverParseStreamLen(dest));
          size_t cursor = 0;
          uint8_t res = Specialize1ValidateTCore(f, ctxt, errorHandlerFn, base, len, &cursor);
          actionSuccessPtrT = (res == EVERPARSE_STATUS_SUCCESS);
        }
        else {
          (void)(errorHandlerFn("_S32_Attempt", "ptrT", EverParse3dErrorReasonOfResult(EVERPARSE_STATUS_ERROR_PROBE_FAILED), EverParse3dLegacyKind(EVERPARSE_STATUS_ERROR_PROBE_FAILED), ctxt, slBase, (uint64_t)fieldStartS32Attempt1));
          actionSuccessPtrT = FALSE;
        }
        if (actionSuccessPtrT) {
          resultAfterS32Attempt_1 = EVERPARSE_STATUS_SUCCESS;
        }
        else {
          resultAfterS32Attempt_1 = EVERPARSE_STATUS_ERROR_ACTION_FAILED;
        }
      }
      else {
        resultAfterS32Attempt_1 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
      }
      if (resultAfterS32Attempt_1 != EVERPARSE_STATUS_SUCCESS) {
        (void)(errorHandlerFn("_S32_Attempt", "ptrT", EverParse3dErrorReasonOfResult(resultAfterS32Attempt_1), EverParse3dLegacyKind(resultAfterS32Attempt_1), ctxt, slBase, (uint64_t)fieldStartS32Attempt1));
      }
      if (resultAfterS32Attempt_1 != EVERPARSE_STATUS_SUCCESS) {
        resultAfterS32Attempt = resultAfterS32Attempt_1;
      }
      else {
        /* Validating field g */
        size_t fieldStartS32Attempt2 = slPos[0];
        /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
        BOOLEAN hasBytesForG = ((size_t)4 <= (slLen - fieldStartS32Attempt2));
        uint8_t resultAfterS32Attempt1;
        if (hasBytesForG) {
          slPos[0] = (fieldStartS32Attempt2 + (size_t)4);
          resultAfterS32Attempt1 = EVERPARSE_STATUS_SUCCESS;
        }
        else {
          resultAfterS32Attempt1 = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
        }
        if (resultAfterS32Attempt1 != EVERPARSE_STATUS_SUCCESS) {
          (void)(errorHandlerFn("_S32_Attempt", "g", EverParse3dErrorReasonOfResult(resultAfterS32Attempt1), EverParse3dLegacyKind(resultAfterS32Attempt1), ctxt, slBase, (uint64_t)fieldStartS32Attempt2));
        }
        resultAfterS32Attempt = resultAfterS32Attempt1;
      }
    }
  }
  if (resultAfterS32Attempt != EVERPARSE_STATUS_SUCCESS) {
    (void)(errorHandlerFn("_S32_Attempt", "f", EverParse3dErrorReasonOfResult(resultAfterS32Attempt), EverParse3dLegacyKind(resultAfterS32Attempt), ctxt, slBase, (uint64_t)fieldStartS32Attempt));
  }
  return resultAfterS32Attempt;
}

static inline uint8_t Specialize1ValidateR32AttemptCore(EVERPARSE_COPY_BUFFER_T destS, EVERPARSE_COPY_BUFFER_T destT, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
  size_t fieldStartR32Attempt = slPos[0];
  BOOLEAN hasBytesForF = ((size_t)4 <= (slLen - fieldStartR32Attempt));
  if (!(hasBytesForF)) {
    (void)(errorHandlerFn("_R32_Attempt", "f", EverParse3dErrorReasonOfResult(EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA), EverParse3dLegacyKind(EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA), ctxt, slBase, (uint64_t)fieldStartR32Attempt));
    return EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
  }
  else {
    slPos[0] = (fieldStartR32Attempt + (size_t)4);
    uint32_t f = EverParse3dReadUint32(slBase, fieldStartR32Attempt);
    size_t fieldStartR32Attempt1 = slPos[0];
    /* Checking that we have enough space for a UINT32, i.e., 4 bytes */
    BOOLEAN hasBytesForPtrS = ((size_t)4 <= (slLen - fieldStartR32Attempt1));
    uint8_t resultAfterR32Attempt;
    if (hasBytesForPtrS) {
      slPos[0] = (fieldStartR32Attempt1 + (size_t)4);
      uint32_t ptrS = EverParse3dReadUint32(slBase, fieldStartR32Attempt1);
      uint64_t src64 = (UlongToPtr(ptrS));
      uint64_t readOffset = 0;
      uint64_t writeOffset = 0;
      BOOLEAN failed = ((uint8_t)0U);
      uint64_t sz = (uint64_t)12;
      BOOLEAN ok = (ProbeInit("_R32_Attempt.ptrS", sz, destS));
      if (ok != 0) {
        Specialize1R32AttemptProbePtrSS32attempt(f, "_R32_Attempt", "ptrS", "probe", ctxt, errorHandlerFn, &readOffset, &writeOffset, &failed, src64, sz, destS);
      }
      else {
        failed = 1;
      }
      uint64_t b;
      if (failed != 0) {
        (void)(errorHandlerFn("_R32_Attempt", "ptrS", "probe", 0, ctxt, (uint8_t *)(EverParseStreamOf(destS)), 0));
        b = 0;
      }
      else {
        b = writeOffset;
      }
      BOOLEAN actionSuccessPtrS;
      if (b != 0) {
        uint8_t *base = (uint8_t *)(EverParseStreamOf(destS));
        size_t len = (size_t)(EverParseStreamLen(destS));
        size_t cursor = 0;
        uint8_t res = Specialize1ValidateS32AttemptCore(f, destT, ctxt, errorHandlerFn, base, len, &cursor);
        actionSuccessPtrS = (res == EVERPARSE_STATUS_SUCCESS);
      }
      else {
        (void)(errorHandlerFn("_R32_Attempt", "ptrS", EverParse3dErrorReasonOfResult(EVERPARSE_STATUS_ERROR_PROBE_FAILED), EverParse3dLegacyKind(EVERPARSE_STATUS_ERROR_PROBE_FAILED), ctxt, slBase, (uint64_t)fieldStartR32Attempt1));
        actionSuccessPtrS = FALSE;
      }
      if (actionSuccessPtrS) {
        resultAfterR32Attempt = EVERPARSE_STATUS_SUCCESS;
      }
      else {
        resultAfterR32Attempt = EVERPARSE_STATUS_ERROR_ACTION_FAILED;
      }
    }
    else {
      resultAfterR32Attempt = EVERPARSE_STATUS_ERROR_NOT_ENOUGH_DATA;
    }
    if (resultAfterR32Attempt != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("_R32_Attempt", "ptrS", EverParse3dErrorReasonOfResult(resultAfterR32Attempt), EverParse3dLegacyKind(resultAfterR32Attempt), ctxt, slBase, (uint64_t)fieldStartR32Attempt1));
    }
    return resultAfterR32Attempt;
  }
}

static void Specialize1RmuxProbeFieldR640T(uint32_t ____arg0, const char * tn, const char * fieldName, const char * fd, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER err, uint64_t *readOffset, uint64_t *writeOffset, BOOLEAN *failed, uint64_t src, uint64_t sz, EVERPARSE_COPY_BUFFER_T dest) {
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

static void Specialize1RmuxProbeFieldR641S64(uint32_t ____arg0, const char * tn, const char * fieldName, const char * fd, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER err, uint64_t *readOffset, uint64_t *writeOffset, BOOLEAN *failed, uint64_t src, uint64_t sz, EVERPARSE_COPY_BUFFER_T dest) {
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

static uint8_t Specialize1ValidateRmuxCore(BOOLEAN requestor32, EVERPARSE_COPY_BUFFER_T destS, EVERPARSE_COPY_BUFFER_T destT, EVERPARSE_APP_CTXT ctxt, EVERPARSE_ERROR_HANDLER errorHandlerFn, uint8_t *slBase, size_t slLen, size_t *slPos) {
  if (requestor32) {
    /* Validating field r32 */
    size_t fieldStartRmux = slPos[0];
    uint8_t resultAfterRmux = Specialize1ValidateR32AttemptCore(destS, destT, ctxt, errorHandlerFn, slBase, slLen, slPos);
    if (resultAfterRmux != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("_RMux", "r32", EverParse3dErrorReasonOfResult(resultAfterRmux), EverParse3dLegacyKind(resultAfterRmux), ctxt, slBase, (uint64_t)fieldStartRmux));
    }
    return resultAfterRmux;
  }
  else {
    /* Validating field r64 */
    size_t fieldStartRmux_1 = slPos[0];
    uint8_t resultAfterRmux_1 = Specialize1ValidateR64Core(Specialize1RmuxProbeFieldR640T, Specialize1RmuxProbeFieldR641S64, destS, destT, ctxt, errorHandlerFn, slBase, slLen, slPos);
    if (resultAfterRmux_1 != EVERPARSE_STATUS_SUCCESS) {
      (void)(errorHandlerFn("_RMux", "r64", EverParse3dErrorReasonOfResult(resultAfterRmux_1), EverParse3dLegacyKind(resultAfterRmux_1), ctxt, slBase, (uint64_t)fieldStartRmux_1));
    }
    return resultAfterRmux_1;
  }
}

uint64_t Specialize1ValidateRmux(BOOLEAN requestor32, EVERPARSE_COPY_BUFFER_T destS, EVERPARSE_COPY_BUFFER_T destT, uint8_t *ctxt, EVERPARSE_ERROR_HANDLER handler, uint8_t *input, uint64_t length, uint64_t start) {
  size_t len = (size_t)length;
  size_t initial = (size_t)start;
  size_t cursor = initial;
  uint8_t status = Specialize1ValidateRmuxCore((requestor32 != 0), destS, destT, ctxt, handler, input, len, &cursor);
  uint64_t position = (uint64_t)cursor;
  return ((EverParse3dLegacyKind(status) * EVERPARSE_VALIDATOR_ERROR_GENERIC) + position);
}


