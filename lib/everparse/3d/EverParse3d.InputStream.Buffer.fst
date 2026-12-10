module EverParse3d.InputStream.Buffer
open Pulse.Lib.Pervasives
#lang-pulse

(* The [buffer] backend: an input stream is a byte array [b] of length [len],
   together with a reference [pos] holding the number of bytes consumed so far.
   All three are passed as separate arguments, so that Custard extracts them as
   three C arguments instead of a struct. *)

module AP = Pulse.Lib.ArrayPtr
module R = Pulse.Lib.Reference
module SZ = FStar.SizeT
module U64 = FStar.UInt64
module U8 = FStar.UInt8
module I = EverParse3d.InputStream.Base
module Util = EverParse3d.Util
module LP = LowParse.Spec.Base
module API = LowParse.Pulse.ArrayPtr.Int
module Trade = Pulse.Lib.Trade.Util
module Common = EverParse3d.Actions.Common
module CB = EverParse3d.CopyBuffer
module EH = EverParse3d.Actions.ErrorHandler.Buffer

include EverParse3d.InputStream.Buffer.Types


ghost
fn stream_pts_to_is_suffix_of
  (b: base_t) (len: len_t) (pos: pos_t)
  (contents: Seq.seq U8.t) (v: Seq.seq U8.t)
requires stream_pts_to b len pos contents v
ensures stream_pts_to b len pos contents v ** pure (v `I.seq_is_suffix_of` contents)
{
  unfold (stream_pts_to b len pos contents v);
  Seq.lemma_eq_elim
    (Seq.slice contents (Seq.length contents - Seq.length v) (Seq.length contents))
    v;
  fold (stream_pts_to b len pos contents v);
}

inline_for_extraction
fn stream_get_position
  (b: base_t) (len: len_t) (pos: pos_t)
  (contents: Ghost.erased (Seq.seq U8.t)) (v: Ghost.erased (Seq.seq U8.t))
requires stream_pts_to b len pos contents v
returns res: SZ.t
ensures stream_pts_to b len pos contents v **
  pure (SZ.v res + Seq.length v == Seq.length contents)
{
  unfold (stream_pts_to b len pos contents v);
  let currentPosition = !pos;
  fold (stream_pts_to b len pos contents v);
  currentPosition
}

inline_for_extraction
fn stream_has
    (#[Util.solve_from_ctx ()] _extra: unit)
  (name: string)
  (b: base_t) (len: len_t) (pos: pos_t) (n: SZ.t)
  (contents: Ghost.erased (Seq.seq U8.t)) (v: Ghost.erased (Seq.seq U8.t))
requires stream_pts_to b len pos contents v
returns res: bool
ensures stream_pts_to b len pos contents v **
  pure (res == true <==> SZ.v n <= Seq.length v)
{
  unfold (stream_pts_to b len pos contents v);
  let [@@@rename_let ("positionBefore" ^ Common.pascal_case name)] p = !pos;
  fold (stream_pts_to b len pos contents v);
  (* Not binding the number of remaining bytes saves a C local. *)
  SZ.lte n (SZ.sub len p)
}

(* [off] is relative to the current position, and has no precondition; see the
   [has_at] field of EverParse3d.InputStream.Base.input_stream_inst. The guard
   below is what keeps [SZ.sub] from underflowing when [off] is out of range;
   the answer in that case is unspecified. *)
inline_for_extraction
fn stream_has_at
    (#[Util.solve_from_ctx ()] _extra: unit)
  (name: string)
  (b: base_t) (len: len_t) (pos: pos_t) (off: SZ.t) (n: SZ.t)
  (contents: Ghost.erased (Seq.seq U8.t)) (v: Ghost.erased (Seq.seq U8.t))
requires stream_pts_to b len pos contents v
returns res: bool
ensures stream_pts_to b len pos contents v ** pure (
  SZ.v off <= Seq.length v ==> (
    (res == true <==> SZ.v off + SZ.v n <= Seq.length v) /\
    (res == true ==> SZ.fits (SZ.v off + SZ.v n))
  )
)
{
  unfold (stream_pts_to b len pos contents v);
  let [@@@rename_let ("positionBefore" ^ Common.pascal_case name)] p = !pos;
  fold (stream_pts_to b len pos contents v);
  (* Not binding the number of remaining bytes saves a C local. *)
  if (SZ.lte off (SZ.sub len p)) {
    SZ.lte n (SZ.sub (SZ.sub len p) off)
  } else {
    false
  }
}

inline_for_extraction
fn stream_skip
    (#[Util.solve_from_ctx ()] _extra: unit)
  (b: base_t) (len: len_t) (pos: pos_t) (n: SZ.t)
  (contents: Ghost.erased (Seq.seq U8.t)) (v: Ghost.erased (Seq.seq U8.t))
requires stream_pts_to b len pos contents v ** pure (Seq.length v >= SZ.v n)
ensures exists* v' .
  stream_pts_to b len pos contents v' **
  pure (Seq.length v >= SZ.v n /\ v' `Seq.equal` Seq.slice v (SZ.v n) (Seq.length v))
{
  unfold (stream_pts_to b len pos contents v);
  let currentPosition = !pos;
  (* Storing the sum directly, rather than binding it first, saves a C local. *)
  pos := SZ.add currentPosition n;
  Seq.lemma_eq_elim
    (Seq.slice contents (SZ.v currentPosition + SZ.v n) (SZ.v len))
    (Seq.slice v (SZ.v n) (Seq.length v));
  fold (stream_pts_to b len pos contents (Seq.slice contents (SZ.v currentPosition + SZ.v n) (SZ.v len)));
}

inline_for_extraction
fn stream_empty
    (#[Util.solve_from_ctx ()] _extra: unit)
  (b: base_t) (len: len_t) (pos: pos_t)
  (contents: Ghost.erased (Seq.seq U8.t)) (v: Ghost.erased (Seq.seq U8.t))
requires stream_pts_to b len pos contents v
returns res: SZ.t
ensures stream_pts_to b len pos contents Seq.empty **
  pure (SZ.v res == Seq.length v)
{
  unfold (stream_pts_to b len pos contents v);
  let currentPosition = !pos;
  pos := len;
  Seq.lemma_eq_elim (Seq.slice contents (SZ.v len) (SZ.v len)) (Seq.empty #U8.t);
  fold (stream_pts_to b len pos contents (Seq.empty #U8.t));
  SZ.sub len currentPosition
}

(* Keep the native count-returning helper unchanged; the high-level operation
   needs only the guarantee that the stream has been drained. *)
inline_for_extraction
noextract
fn stream_empty_unit
    (#[Util.solve_from_ctx ()] _extra: unit)
  (b: base_t) (len: len_t) (pos: pos_t)
  (contents: Ghost.erased (Seq.seq U8.t)) (v: Ghost.erased (Seq.seq U8.t))
requires stream_pts_to b len pos contents v
ensures stream_pts_to b len pos contents Seq.empty
{
  let _count = stream_empty b len pos contents v;
  ()
}

(* Truncating a byte-array stream leaves the base pointer and the position cell
   alone and only shortens the length, so [trunc_t] is just [len_t] and
   [stream_truncate] extracts to a plain `size_t`-returning function. See the
   comment on [trunc_t] in EverParse3d.InputStream.Base. *)
inline_for_extraction
noextract
let stream_trunc_base (b: base_t) (len: len_t) (pos: pos_t) (tr: len_t) : Tot base_t = b

inline_for_extraction
noextract
let stream_trunc_len (b: base_t) (len: len_t) (pos: pos_t) (tr: len_t) : Tot len_t = tr

inline_for_extraction
noextract
let stream_trunc_pos (b: base_t) (len: len_t) (pos: pos_t) (tr: len_t) : Tot pos_t = pos

inline_for_extraction
fn stream_truncate
    (#[Util.solve_from_ctx ()] _extra: unit)
  (b: base_t) (len: len_t) (pos: pos_t) (n: SZ.t)
  (contents: Ghost.erased (Seq.seq U8.t)) (v: Ghost.erased (Seq.seq U8.t))
requires stream_pts_to b len pos contents v ** pure (SZ.v n <= Seq.length v)
returns res: len_t
ensures exists* contents' v1 v2 .
  stream_pts_to b res pos contents' v1 **
  stream_is_prefix_of b res pos b len pos contents v2 **
  pure (
    SZ.v n <= Seq.length v /\
    Seq.equal v1 (Seq.slice v 0 (SZ.v n)) /\
    Seq.equal v2 (Seq.slice v (SZ.v n) (Seq.length v)) /\
    Seq.length v <= Seq.length contents /\
    Seq.equal contents' (Seq.append (Seq.slice contents 0 (Seq.length contents - Seq.length v)) v1) /\
    Ghost.reveal v == Seq.append v1 v2 /\
    I.origin #base_t #len_t #pos_t #pts_to_inst (stream_trunc_base b len pos res) == I.origin #base_t #len_t #pos_t #pts_to_inst b
  )
{
  unfold (stream_pts_to b len pos contents v);
  let currentPosition = !pos;
  let truncatedLength = SZ.add currentPosition n;
  let s' = AP.ghost_split b truncatedLength;
  Seq.lemma_eq_elim
    (Ghost.reveal v)
    (Seq.append
      (Seq.slice contents (SZ.v currentPosition) (SZ.v truncatedLength))
      (Seq.slice contents (SZ.v truncatedLength) (SZ.v len)));
  fold (stream_pts_to b truncatedLength pos
          (Seq.slice contents 0 (SZ.v truncatedLength))
          (Seq.slice contents (SZ.v currentPosition) (SZ.v truncatedLength)));
  fold (stream_is_prefix_of b truncatedLength pos b len pos contents
          (Seq.slice contents (SZ.v truncatedLength) (SZ.v len)));
  truncatedLength
}

ghost
fn stream_untruncate
  (base_x: base_t) (len_x: len_t) (pos_x: pos_t)
  (base_y: base_t) (len_y: len_t) (pos_y: pos_t)
  (contents: Seq.seq U8.t) (v: Seq.seq U8.t)
  (contents0: Seq.seq U8.t) (suffix: Seq.seq U8.t)
requires
  stream_pts_to base_x len_x pos_x contents v **
  stream_is_prefix_of base_x len_x pos_x base_y len_y pos_y contents0 suffix **
  pure (contents0 == Seq.append contents suffix)
ensures stream_pts_to base_y len_y pos_y contents0 (Seq.append v suffix)
{
  unfold (stream_pts_to base_x len_x pos_x contents v);
  unfold (stream_is_prefix_of base_x len_x pos_x base_y len_y pos_y contents0 suffix);
  with s' . assert (AP.pts_to s' suffix);
  AP.join base_x s';
  with p . assert (R.pts_to pos_x p);
  rewrite (AP.pts_to base_x (Seq.append contents suffix))
    as (AP.pts_to base_y contents0);
  rewrite (R.pts_to pos_x p) as (R.pts_to pos_y p);
  Seq.lemma_eq_elim
    (Seq.append v suffix)
    (Seq.slice contents0 (SZ.v p) (SZ.v len_y));
  fold (stream_pts_to base_y len_y pos_y contents0 (Seq.append v suffix));
}

inline_for_extraction
fn stream_read
    (#[Util.solve_from_ctx ()] _extra: unit)
  (name: string)
  (t': Type0) (k: LP.parser_kind) (p: LP.parser k t') (r: API.leaf_reader_at p)
  (b: base_t) (len: len_t) (pos: pos_t) (n: SZ.t)
  (contents: Ghost.erased (Seq.seq U8.t)) (v: Ghost.erased (Seq.seq U8.t))
requires stream_pts_to b len pos contents v ** pure (
  k.LP.parser_kind_subkind == Some LP.ParserStrong /\
  k.LP.parser_kind_high == Some k.LP.parser_kind_low /\
  k.LP.parser_kind_low == SZ.v n /\
  Some? (LP.parse p v)
)
returns dst': t'
ensures exists* v' .
  stream_pts_to b len pos contents v' ** pure (
  Seq.length v >= SZ.v n /\
  LP.parse p (Seq.slice v 0 (SZ.v n)) == Some (dst', SZ.v n) /\
  LP.parse p v == Some (dst', SZ.v n) /\
  Seq.equal v' (Seq.slice v (SZ.v n) (Seq.length v))
)
{
  LP.parser_kind_prop_equiv k p;
  unfold (stream_pts_to b len pos contents v);
  let [@@@rename_let ("positionOf" ^ Common.pascal_case name)] p0 = !pos;
  (* The reader reads at offset [p0] of [b], i.e. from the remaining input [v]
     onwards. It looks at the first [n] bytes; the strong-prefix property
     makes the rest irrelevant. *)
  Seq.lemma_eq_elim (Seq.slice contents (SZ.v p0) (Seq.length contents)) v;
  (* The position is advanced *before* the value is read, although the read
     does not depend on it, so that this function's last statement is the read
     itself. A caller binds the result under a `rename_let` naming it after
     the 3D field it belongs to; if anything ran after the read, the result
     would be bound here first and the caller's binding would be a copy of
     that one, which copy propagation resolves in favour of this name rather
     than the caller's. The new position is stored directly rather than
     bound first, which would cost a C local. *)
  pos := SZ.add p0 n;
  LP.parse_strong_prefix p v (Seq.slice v 0 (SZ.v n));
  Seq.lemma_eq_elim
    (Seq.slice contents (SZ.v p0 + SZ.v n) (SZ.v len))
    (Seq.slice v (SZ.v n) (Seq.length v));
  let res = r b p0;
  fold (stream_pts_to b len pos contents (Seq.slice contents (SZ.v p0 + SZ.v n) (SZ.v len)));
  res
}

(* [stream_has] and [stream_read], given the current position [p0]. *)
inline_for_extraction
fn stream_has_from
    (#[Util.solve_from_ctx ()] _extra: unit)
  (name: string)
  (b: base_t) (len: len_t) (pos: pos_t) (p0: SZ.t) (n: SZ.t)
  (contents: Ghost.erased (Seq.seq U8.t)) (v: Ghost.erased (Seq.seq U8.t))
requires stream_pts_to b len pos contents v **
  pure (SZ.v p0 + Seq.length v == Seq.length contents)
returns res: bool
ensures stream_pts_to b len pos contents v **
  pure (res == true <==> SZ.v n <= Seq.length v)
{
  unfold (stream_pts_to b len pos contents v);
  fold (stream_pts_to b len pos contents v);
  SZ.lte n (SZ.sub len p0)
}

inline_for_extraction
fn stream_read_from
    (#[Util.solve_from_ctx ()] _extra: unit)
  (name: string)
  (t': Type0) (k: LP.parser_kind) (p: LP.parser k t') (r: API.leaf_reader_at p)
  (b: base_t) (len: len_t) (pos: pos_t) (p0: SZ.t) (n: SZ.t)
  (contents: Ghost.erased (Seq.seq U8.t)) (v: Ghost.erased (Seq.seq U8.t))
requires stream_pts_to b len pos contents v ** pure (
  SZ.v p0 + Seq.length v == Seq.length contents /\
  k.LP.parser_kind_subkind == Some LP.ParserStrong /\
  k.LP.parser_kind_high == Some k.LP.parser_kind_low /\
  k.LP.parser_kind_low == SZ.v n /\
  Some? (LP.parse p v)
)
returns dst': t'
ensures exists* v' .
  stream_pts_to b len pos contents v' ** pure (
  Seq.length v >= SZ.v n /\
  LP.parse p (Seq.slice v 0 (SZ.v n)) == Some (dst', SZ.v n) /\
  LP.parse p v == Some (dst', SZ.v n) /\
  Seq.equal v' (Seq.slice v (SZ.v n) (Seq.length v))
)
{
  LP.parser_kind_prop_equiv k p;
  unfold (stream_pts_to b len pos contents v);
  Seq.lemma_eq_elim (Seq.slice contents (SZ.v p0) (Seq.length contents)) v;
  (* As in [stream_read], the read is the last statement. *)
  pos := SZ.add p0 n;
  LP.parse_strong_prefix p v (Seq.slice v 0 (SZ.v n));
  Seq.lemma_eq_elim
    (Seq.slice contents (SZ.v p0 + SZ.v n) (SZ.v len))
    (Seq.slice v (SZ.v n) (Seq.length v));
  let res = r b p0;
  fold (stream_pts_to b len pos contents (Seq.slice contents (SZ.v p0 + SZ.v n) (SZ.v len)));
  res
}

inline_for_extraction
fn stream_skip_from
    (#[Util.solve_from_ctx ()] _extra: unit)
  (b: base_t) (len: len_t) (pos: pos_t) (p0: SZ.t) (n: SZ.t)
  (contents: Ghost.erased (Seq.seq U8.t)) (v: Ghost.erased (Seq.seq U8.t))
requires stream_pts_to b len pos contents v **
  pure (SZ.v p0 + Seq.length v == Seq.length contents /\ Seq.length v >= SZ.v n)
ensures exists* v' .
  stream_pts_to b len pos contents v' **
  pure (Seq.length v >= SZ.v n /\ v' `Seq.equal` Seq.slice v (SZ.v n) (Seq.length v))
{
  unfold (stream_pts_to b len pos contents v);
  pos := SZ.add p0 n;
  Seq.lemma_eq_elim
    (Seq.slice contents (SZ.v p0 + SZ.v n) (SZ.v len))
    (Seq.slice v (SZ.v n) (Seq.length v));
  fold (stream_pts_to b len pos contents (Seq.slice contents (SZ.v p0 + SZ.v n) (SZ.v len)));
}

noextract
inline_for_extraction
instance input_stream_buffer : I.input_stream_inst base_t len_t pos_t = {
  pts_to_inst = pts_to_inst;
  error_handler_t = EH.error_handler;
  error_handler_arrow_of_t = EH.error_handler_arrow_of;
  (* The buffer backend has no client context, so it erases. *)
  extra_t = unit;
  scan_t = SZ.t;
  scan_v = SZ.v;
  scan_fits = SZ.fits;
  scan_zero = 0sz;
  scan_add = SZ.add;
  scan_of_sizet = (fun x -> x);
  scan_to_u64 = I.native_scan_to_u64;
  pts_to_is_suffix_of = stream_pts_to_is_suffix_of;
  position_t = SZ.t;
  position_v = SZ.v;
  position_to_u64 = I.native_scan_to_u64;
  get_position = stream_get_position;
  has = stream_has;
  has_at = stream_has_at;
  read = stream_read;
  has_from = stream_has_from;
  read_from = stream_read_from;
  skip_from = stream_skip_from;
  skip = stream_skip;
  empty = stream_empty_unit;
  trunc_t = len_t;
  trunc_base = stream_trunc_base;
  trunc_len = stream_trunc_len;
  trunc_pos = stream_trunc_pos;
  truncate = stream_truncate;
  untruncate = stream_untruncate;
}

(* The error handler used when 3d is invoked with `--use_error_handler_macro`.
   Each backend provides its own; the 3D frontend passes the one matching the
   selected `--input_stream` to `validate_with_error_handler`. *)
[@@CMacro; FStar.Attributes.custard_extern "EVERPARSE_ERROR_HANDLER_MACRO"; FStar.Attributes.custard_c_header "EverParse.h"]
assume val error_handler_macro : Common.error_handler #base_t #len_t #pos_t

(* Copy buffers, used as the destination of probe actions. Only the `buffer`
   backend provides them.

   As in Low*, the handle is an abstract type with assumed projections, all
   implemented by the client in C: Custard emits them as `extern`
   declarations in `EverParse.h`, and `EverParseEndianness.h` gives
   `EVERPARSE_COPY_BUFFER_T` its `void *` typedef. Keeping the handle opaque
   is what lets a probe callback *repoint* it -- have `EverParseStreamOf`
   return a different pointer after the probe -- rather than copy into it.
   See `EverParse3d.CopyBuffer` for why that is sound to the same degree as
   the Low* backend.

   The four names are declared in EverParse3d.CopyBuffer.Buffer and re-exported
   here, keeping the client-facing ABI separate from the stream implementation.
   See that module for its C declaration attributes. *)
module CBB = EverParse3d.CopyBuffer.Buffer

inline_for_extraction
noextract
let copy_buffer_t = CBB.copy_buffer_t

inline_for_extraction
noextract
let stream_of = CBB.stream_of
inline_for_extraction
noextract
let stream_len = CBB.stream_len
inline_for_extraction
noextract
let stream_pos = CBB.stream_pos

inline_for_extraction
fn copy_buffer_reset
  (c: copy_buffer_t)
  (contents: Ghost.erased (Seq.seq U8.t)) (v: Ghost.erased (Seq.seq U8.t))
requires I.pts_to (stream_of c) (stream_len c) (stream_pos c) contents v
ensures I.pts_to (stream_of c) (stream_len c) (stream_pos c) contents contents
{
  rewrite (I.pts_to (stream_of c) (stream_len c) (stream_pos c) contents v)
    as (stream_pts_to (stream_of c) (stream_len c) (stream_pos c) contents v);
  unfold (stream_pts_to (stream_of c) (stream_len c) (stream_pos c) contents v);
  (stream_pos c) := 0sz;
  Seq.lemma_eq_elim (Seq.slice contents 0 (SZ.v (stream_len c))) contents;
  fold (stream_pts_to (stream_of c) (stream_len c) (stream_pos c) contents contents);
  rewrite (stream_pts_to (stream_of c) (stream_len c) (stream_pos c) contents contents)
    as (I.pts_to (stream_of c) (stream_len c) (stream_pos c) contents contents);
}

noextract inline_for_extraction
let copy_buffer_storage c contents v =
  I.pts_to (stream_of c) (stream_len c) (stream_pos c) contents v

inline_for_extraction noextract
fn copy_buffer_with_view
  (a: Type0) (c: copy_buffer_t)
  (contents: Ghost.erased (Seq.seq U8.t))
  (pre: slprop) (post: (a -> Seq.seq U8.t -> Tot slprop))
  (body: (base:base_t -> len:len_t -> pos:pos_t ->
    stt a
      (I.pts_to base len pos contents contents ** pre)
      (fun result -> exists* v. I.pts_to base len pos contents v ** post result v)))
requires copy_buffer_storage c contents contents ** pre
returns result: a
ensures exists* v. copy_buffer_storage c contents v ** post result v
{
  unfold (copy_buffer_storage c contents contents);
  copy_buffer_reset c contents contents;
  let result = body (stream_of c) (stream_len c) (stream_pos c);
  with v . assert (I.pts_to (stream_of c) (stream_len c) (stream_pos c) contents v);
  fold (copy_buffer_storage c contents v);
  result
}

inline_for_extraction noextract
let copy_buffer_report_error_t =
  typename:string -> fieldname:string -> reason:string ->
  ctxt:EverParse3d.AppCtxt.app_ctxt -> c:copy_buffer_t ->
  contents:Ghost.erased (Seq.seq U8.t) -> v:Ghost.erased (Seq.seq U8.t) ->
  stt unit
    (exists* vc. R.pts_to ctxt vc ** copy_buffer_storage c contents v)
    (fun _ -> exists* vc'. R.pts_to ctxt vc' ** copy_buffer_storage c contents v)

inline_for_extraction noextract
fn copy_buffer_report_error (handler: EH.error_handler) : copy_buffer_report_error_t
  = (typename: _) (fieldname: _) (reason: _)
    (ctxt: _) (c: _) (contents: _) (v: _)
{
  unfold (copy_buffer_storage c contents v);
  let position = I.get_position (stream_of c) (stream_len c) (stream_pos c) contents v;
  handler typename fieldname reason 0uy ctxt
    (stream_of c) (stream_len c) (stream_pos c) (I.native_scan_to_u64 position);
  fold (copy_buffer_storage c contents v);
}

noextract inline_for_extraction
instance copy_buffer_buffer : CB.copy_buffer copy_buffer_t base_t len_t pos_t = {
  storage = copy_buffer_storage;
  report_failed_array_element = false;
  with_view = copy_buffer_with_view;
  report_error = copy_buffer_report_error;
}

(* `field_ptr`: the address of the current position in the input stream.
   Only the `buffer` backend can provide it. *)
module AB = EverParse3d.Actions.Base

inline_for_extraction
fn field_ptr_impl
  (b: base_t) (len: len_t) (pos: pos_t)
  (contents: Ghost.erased (Seq.seq U8.t)) (v: Ghost.erased (Seq.seq U8.t))
  (start_pos: U64.t)
requires stream_pts_to b len pos contents v **
  pure (U64.v start_pos + Seq.length v <= Seq.length contents)
returns res: AP.ptr U8.t
ensures stream_pts_to b len pos contents v **
  pure (res == EverParse3d.PtrModel.ptr_at b (U64.v start_pos))
{
  unfold (stream_pts_to b len pos contents v);
  SZ.fits_lte (U64.v start_pos) (SZ.v len);
  let startPosSz = SZ.uint64_to_sizet start_pos;
  let s' = AP.split b startPosSz;
  EverParse3d.PtrModel.ptr_at_adjacent b (U64.v start_pos) s';
  AP.join b s';
  Seq.lemma_split contents (U64.v start_pos);
  Seq.lemma_eq_elim
    (Seq.append (Seq.slice contents 0 (U64.v start_pos)) (Seq.slice contents (U64.v start_pos) (Seq.length contents)))
    contents;
  fold (stream_pts_to b len pos contents v);
  s'
}

[@@EverParse3d.Actions.Common.specialize_backend]
noextract
inline_for_extraction
let field_ptr
: option (AB.field_ptr_t base_t len_t pos_t #input_stream_buffer)
= Some field_ptr_impl
