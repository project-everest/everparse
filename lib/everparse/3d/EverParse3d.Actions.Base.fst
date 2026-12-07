module EverParse3d.Actions.Base
#lang-pulse
friend EverParse3d.Prelude
open EverParse3d.ErrorCode
open EverParse3d.Prelude
open Pulse.Lib.Pervasives
module I = EverParse3d.InputStream.Base
module CP = EverParse3d.CopyBuffer

module PA = EverParse3d.ProbeActions
module Bool = EverParse3d.Boolean
module AppCtxt = EverParse3d.AppCtxt

open FStar.FunctionalExtensionality
open EverParse3d.Actions.Common
module U8 = FStar.UInt8
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module P = EverParse3d.Prelude
module SZ = FStar.SizeT
module Comment = Pulse.Lib.Comment

open EverParse3d.State
module S = EverParse3d.Actions.Spec
module PM = EverParse3d.PtrModel

(* The spec-level inputs of actions and validators. *)
let aenv_of_action (o: PM.ptr) (start_pos: U64.t) (contents_sl v_sl: Seq.seq U8.t) : GTot S.aenv = {
  S.a_start = U64.v start_pos;
  S.a_origin = o;
}

let vinput_read (o: PM.ptr) (contents_sl v_sl: Seq.seq U8.t) : GTot S.vinput = {
  S.contents = contents_sl;
  S.rest = v_sl;
  S.origin = o;
}

let vinput_no_read (o: PM.ptr) (contents_sl v_sl: Seq.seq U8.t) (pos: nat { pos <= Seq.length v_sl }) : GTot S.vinput = {
  S.contents = contents_sl;
  S.rest = Seq.slice v_sl pos (Seq.length v_sl);
  S.origin = o;
}

(* `start_pos` is the position at which the field this action is attached to
   begins, which is where `field_pos` and `field_ptr` must report. It cannot be
   read off the stream when the action runs: by then the field's validator has
   already consumed it, so the stream's own position is the field's *end*. It
   therefore has to be sampled before the field is validated and passed in,
   mirroring the `pos`/`posf` pair the Low* prelude threads through its own
   `action` type. `field_ptr_after` is specified relative to the current
   position, not the field start, so it ignores this and keeps reading the
   stream. *)
let action
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (extra_state: state_dict)
  (a: Type0)
  (use_error_handler: bool)
  (sp: S.action_spec extra_state a)
=
  ctxt: app_ctxt ->
  errorHandlerFn : (if use_error_handler then error_handler #base_t #len_t #pos_t else no_error_handler_t) ->
  slBase: base_t ->
  slLen: len_t ->
  slPos: pos_t ->
  contents_sl: Ghost.erased (Seq.seq U8.t) ->
  v_sl: Ghost.erased (Seq.seq U8.t) ->
  start_pos: U64.t ->
  extra: forevery_values extra_state ->
  stt a
    (exists* v_ctxt .
      pts_to ctxt v_ctxt **
      I.pts_to slBase slLen slPos contents_sl v_sl **
      forevery_state extra_state extra **
      pure (U64.v start_pos + Seq.length v_sl <= Seq.length contents_sl)
    )
    (fun res -> exists* v_ctxt' extra' .
      pts_to ctxt v_ctxt' **
      I.pts_to slBase slLen slPos contents_sl v_sl **
      forevery_state extra_state extra' **
      pure (S.spec_res_rel (sp (aenv_of_action (I.origin #base_t #len_t #pos_t slBase) start_pos contents_sl v_sl) extra) res extra')
    )

let vaction
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (extra_state: state_dict)
  (use_error_handler: bool)
  (sp: S.vaction_spec extra_state)
=
  ctxt: app_ctxt ->
  errorHandlerFn : (if use_error_handler then error_handler #base_t #len_t #pos_t else no_error_handler_t) ->
  slBase: base_t ->
  slLen: len_t ->
  slPos: pos_t ->
  contents_sl: Ghost.erased (Seq.seq U8.t) ->
  v_sl: Ghost.erased (Seq.seq U8.t) ->
  start_pos: U64.t ->
  extra: forevery_values extra_state ->
  stt bool
    (exists* v_ctxt .
      pts_to ctxt v_ctxt **
      I.pts_to slBase slLen slPos contents_sl v_sl **
      forevery_state extra_state extra **
      pure (U64.v start_pos + Seq.length v_sl <= Seq.length contents_sl)
    )
    (fun res -> exists* v_ctxt' extra' .
      pts_to ctxt v_ctxt' **
      I.pts_to slBase slLen slPos contents_sl v_sl **
      forevery_state extra_state extra' **
      pure (S.vaction_res_rel (sp (aenv_of_action (I.origin #base_t #len_t #pos_t slBase) start_pos contents_sl v_sl) extra) res extra')
    )

module LP = LowParse.Spec.Base

inline_for_extraction noextract
let validate_with_action_read
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
     (#nz:bool)
     (#wk: _)
     (#k:parser_kind nz wk)
     (#t:Type0)
     (p:parser k t)
     (extra_state: state_dict)
     (has_action:bool)
     (use_error_handler:bool)
     (s: S.vspec extra_state)
: Type u#4
= (ctxt: app_ctxt) ->
  (errorHandlerFn : (if use_error_handler then error_handler #base_t #len_t #pos_t else no_error_handler_t)) ->
  (slBase: base_t) ->
  (slLen: len_t) ->
  (slPos: pos_t) ->
  (extra: forevery_values extra_state) ->
  (contents_sl: Ghost.erased (Seq.seq U8.t)) ->
  (v_sl: Ghost.erased (Seq.seq U8.t)) ->
  stt U8.t
  (requires exists* v_ctxt .
    pts_to ctxt v_ctxt **
    I.pts_to slBase slLen slPos contents_sl v_sl **
    forevery_state extra_state extra
  )
  (ensures fun res -> exists* v_ctxt' v_sl' extra' .
    pts_to ctxt v_ctxt' **
    I.pts_to slBase slLen slPos contents_sl v_sl' **
    forevery_state extra_state extra' **
    pure (
      (res == validator_error_action_failed ==> has_action) /\
      (not has_action ==> extra' == extra) /\
      (is_validation_error res ==> None? (LP.parse p v_sl)) /\
      I.seq_is_suffix_of v_sl' v_sl /\
      (res == validator_success ==> (Some? (LP.parse p v_sl) /\ v_sl' == Seq.slice v_sl (snd (Some?.v (LP.parse p v_sl))) (Seq.length v_sl))) /\
      S.vres_rel (s (vinput_read (I.origin #base_t #len_t #pos_t slBase) contents_sl v_sl) extra) res extra'
  ))

inline_for_extraction noextract
let validate_with_action_no_read
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
     (#nz:bool)
     (#wk: _)
     (#k:parser_kind nz wk)
     (#t:Type0)
     (p:parser k t)
     (extra_state: state_dict)
     (has_action:bool)
     (use_error_handler:bool)
     (s: S.vspec extra_state)
: Type u#4
= (ctxt: app_ctxt) ->
  (errorHandlerFn : (if use_error_handler then error_handler #base_t #len_t #pos_t else no_error_handler_t)) ->
  (slBase: base_t) ->
  (slLen: len_t) ->
  (slPos: pos_t) ->
  (pos: ref inst.scan_t) ->
  (extra: forevery_values extra_state) ->
  (contents_sl: Ghost.erased (Seq.seq U8.t)) ->
  (v_sl: Ghost.erased (Seq.seq U8.t)) ->
  (v_pos: Ghost.erased inst.scan_t) ->
  stt U8.t
  (requires exists* v_ctxt .
    pts_to ctxt v_ctxt **
    I.pts_to slBase slLen slPos contents_sl v_sl ** // necessary for actions and the error handler
    pts_to pos v_pos **
    forevery_state extra_state extra **
    pure (inst.scan_v v_pos <= Seq.length v_sl)
  )
  (ensures fun res -> exists* v_ctxt' extra' v_pos' .
    pts_to ctxt v_ctxt' **
    I.pts_to slBase slLen slPos contents_sl v_sl **
    pts_to pos v_pos' **
    forevery_state extra_state extra' **
    pure (
      inst.scan_v v_pos <= Seq.length v_sl /\ (
      let pp = LP.parse p (Seq.slice v_sl (inst.scan_v v_pos) (Seq.length v_sl)) in
      (res == validator_error_action_failed ==> has_action) /\
      (not has_action ==> extra' == extra) /\
      (is_validation_error res ==> None? pp) /\
      (res == validator_success ==> (Some? pp /\ inst.scan_v v_pos' == inst.scan_v v_pos + snd (Some?.v pp))) /\
      S.vres_rel (s (vinput_no_read (I.origin #base_t #len_t #pos_t slBase) contents_sl v_sl (inst.scan_v v_pos)) extra) res extra'
  )))

inline_for_extraction noextract
fn validate_eta
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (#nz:bool)
      (#wk: _)
      (#k:parser_kind nz wk)
      (#[@@@erasable] t:Type)
      (#[@@@erasable] p:parser k t)
      (#[@@@erasable] extra_state: state_dict)
      (#has_action:bool)
      (#use_error_handler:bool)
      (#[@@@erasable] s: S.vspec extra_state)
      (v:validate_with_action_read #base_t #len_t #pos_t p extra_state has_action use_error_handler s)
: validate_with_action_read #base_t #len_t #pos_t p extra_state has_action use_error_handler (s)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  v ctxt errorHandlerFn slBase slLen slPos extra contents_sl v_sl
}

(* Change the spec index of a validator to a pointwise-equal spec *)
inline_for_extraction noextract
fn validate_with_action_read_ext
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (#nz:bool)
      (#wk: _)
      (#k:parser_kind nz wk)
      (#[@@@erasable] t:Type)
      (#[@@@erasable] p:parser k t)
      (#[@@@erasable] extra_state: state_dict)
      (#has_action:bool)
      (#use_error_handler:bool)
      (#[@@@erasable] s1: S.vspec extra_state)
      ([@@@erasable] s2: S.vspec extra_state)
      (v:validate_with_action_read #base_t #len_t #pos_t p extra_state has_action use_error_handler s1)
      ([@@@erasable] prf: squash (forall (i: S.vinput) (x: forevery_values extra_state) . s1 i x == s2 i x))
: validate_with_action_read #base_t #len_t #pos_t p extra_state has_action use_error_handler s2
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  v ctxt errorHandlerFn slBase slLen slPos extra contents_sl v_sl
}

inline_for_extraction noextract
fn validate_with_action_no_read_ext
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (#nz:bool)
      (#wk: _)
      (#k:parser_kind nz wk)
      (#[@@@erasable] t:Type)
      (#[@@@erasable] p:parser k t)
      (#[@@@erasable] extra_state: state_dict)
      (#has_action:bool)
      (#use_error_handler:bool)
      (#[@@@erasable] s1: S.vspec extra_state)
      ([@@@erasable] s2: S.vspec extra_state)
      (v:validate_with_action_no_read #base_t #len_t #pos_t p extra_state has_action use_error_handler s1)
      ([@@@erasable] prf: squash (forall (i: S.vinput) (x: forevery_values extra_state) . s1 i x == s2 i x))
: validate_with_action_no_read #base_t #len_t #pos_t p extra_state has_action use_error_handler s2
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (pos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
  (v_pos: _)
{
  v ctxt errorHandlerFn slBase slLen slPos pos extra contents_sl v_sl v_pos
}

inline_for_extraction noextract
fn act_with_comment
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (s: string)
      (extra_state: state_dict)
      (#use_error_handler:bool)
      (#res:Type)
      (#[@@@erasable] sa: S.action_spec extra_state res)
      (a:action #base_t #len_t #pos_t extra_state res use_error_handler sa)
: action #base_t #len_t #pos_t extra_state res use_error_handler (sa)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (contents_sl: _)
  (v_sl: _)
  (start_pos: _)
  (extra: _)
{
  Comment.comment s;
  a ctxt errorHandlerFn slBase slLen slPos contents_sl v_sl start_pos _
}

inline_for_extraction
let leaf_reader
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#nz:bool)
  (#k: parser_kind nz WeakKindStrongPrefix)
  (#t: Type u#a)
  (p: parser k t)
: Tot (Type u#(max 4 a))
=
  (* The 3D field being read, only used to name C locals; see
     [EverParse3d.InputStream.Base.input_stream_inst]. *)
  (name: string) ->
  (slBase: base_t) ->
  (slLen: len_t) ->
  (slPos: pos_t) ->
  (contents_sl: Ghost.erased (Seq.seq U8.t)) ->
  (v_sl: Ghost.erased (Seq.seq U8.t)) ->
  stt t
  (requires (
    I.pts_to slBase slLen slPos contents_sl v_sl **
    pure (Some? (LP.parse p v_sl))
  ))
  (ensures (fun res -> exists* v_sl' .
    I.pts_to slBase slLen slPos contents_sl v_sl' **
    pure
    begin match LP.parse p v_sl with
    | None -> False
    | Some (y, len) ->
      res == y /\
      v_sl' == Seq.slice v_sl len (Seq.length v_sl)
    end
  ))

(* Several combinators below tag their local bindings with `rename_let`, so that
   the extracted C names the temporaries after the 3D field they come from
   rather than `resKey`, `valKey`, ... Following the KaRaMeL `-fmicrosoft`
   conventions of the Low* backend, locals are camelCase and the field name is
   recased with [camel_case] or [pascal_case] (EverParse3d.Actions.Common), so
   that for a field `<field>` (`<Field>` once PascalCased) the names used are:

     <field>                    the value read by the leaf reader
     <field>ConstraintIsOk      the result of a refinement check
     actionSuccess<Field>       the boolean returned by an action
     fieldStart<Field>          the position at which <field> starts
     offsetIn<Field>            the offset reached by the non-consuming validator
                                of <field>, relative to the stream position
     resultAfter<Field>         the result of validating <field>

   The leaf validators and the input stream operations similarly name their
   locals after the field they are given (`offsetBefore<Field>`,
   `positionOf<Field>`, `bytesOf<Field>`, ...).

   Pulse validators keep the current position in the `slPos` reference and
   return an error code rather than the position they stopped at, hence
   `resultAfter` rather than `positionAfter`.

   `name` is a parameter of these combinators, so the attribute only becomes a
   string literal once the combinator is inlined into 3D-generated code; this
   relies on binder attributes being substituted (Pulse.Syntax.Naming). *)

inline_for_extraction noextract
fn validate_with_success_action
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
      (name: string)
      (#nz:bool)
      (#wk: _)
      (#k1:parser_kind nz wk)
      (#[@@@erasable] t1:Type)
      (#[@@@erasable] p1:parser k1 t1)
      (#[@@@erasable] extra: state_dict)
      (#has_action:bool)
      (#use_error_handler:bool)
      (#[@@@erasable] s1: S.vspec extra)
      (v1:validate_with_action_read #base_t #len_t #pos_t p1 extra has_action use_error_handler s1)
      (#[@@@erasable] sa: S.action_spec extra bool)
      (a:action #base_t #len_t #pos_t extra bool use_error_handler sa)
  : validate_with_action_read #base_t #len_t #pos_t p1 extra true use_error_handler (S.vspec_with_success_action p1 s1 sa)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  let [@@@rename_let ("fieldStart" ^ pascal_case name)] field_start = I.get_position slBase slLen slPos contents_sl v_sl;
  let [@@@rename_let ("resultAfter" ^ pascal_case name)] res_validate = v1 ctxt errorHandlerFn slBase slLen slPos extra contents_sl v_sl;
  if (res_validate = validator_success) {
    let [@@@rename_let ("actionSuccess" ^ pascal_case name)] res_action = a ctxt errorHandlerFn slBase slLen slPos _ _ (inst.position_to_u64 field_start) _;
    if (res_action) {
      validator_success
    } else {
      validator_error_action_failed
    }
  } else {
    res_validate
  }
}

inline_for_extraction noextract
fn validate_with_error_handler
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (error_handler_macro: error_handler #base_t #len_t #pos_t)
      (typename: string)
      (fieldname: string)
      (#nz: _)
      (#wk: _)
      (#k1:parser_kind nz wk)
      (#[@@@erasable] t1: Type)
      (#[@@@erasable] p1:parser k1 t1)
      (#[@@@erasable] extra_state: state_dict)
      (#has_action: _)
      (#use_error_handler:bool)
      (#[@@@erasable] s1: S.vspec extra_state)
      (v1:validate_with_action_read #base_t #len_t #pos_t p1 extra_state has_action use_error_handler s1)
  : validate_with_action_read #base_t #len_t #pos_t p1 extra_state has_action use_error_handler (s1)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  // Sample the position *before* running the field's validator: that is the
  // start of the field, which is what the error handler must report (see
  // doc/3d-lang.rst's `StartPosition`). By the time the handler runs, slPos
  // has already advanced past whatever the field consumed.
  let [@@@rename_let ("fieldStart" ^ pascal_case typename)] field_start =
    I.get_position slBase slLen slPos contents_sl v_sl;
  let [@@@rename_let ("resultAfter" ^ pascal_case typename)] res = v1 ctxt errorHandlerFn slBase slLen slPos extra contents_sl v_sl;
  // A non-terminal `if`, rather than `if ... then res else (...; res)`: the
  // latter makes the extracted C copy [res] into a join variable in both
  // branches, which costs a local.
  if (res <> validator_success) {
    (error_handler_arrow_of #base_t #len_t #pos_t #inst ((if use_error_handler then errorHandlerFn else error_handler_macro) <: error_handler #base_t #len_t #pos_t #inst)) typename fieldname (error_reason_of_result res) res ctxt slBase slLen slPos (inst.position_to_u64 field_start);
  };
  res
}

(* A validator that is also given the current position [p0], as returned by
   [I.get_position]. *)
inline_for_extraction noextract
let validate_with_action_read_from
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
     (#nz:bool)
     (#wk: _)
     (#k:parser_kind nz wk)
     (#t:Type0)
     (p:parser k t)
     (extra_state: state_dict)
     (has_action:bool)
     (use_error_handler:bool)
     (s: S.vspec extra_state)
: Type u#4
= (p0: inst.position_t) ->
  (ctxt: app_ctxt) ->
  (errorHandlerFn : (if use_error_handler then error_handler #base_t #len_t #pos_t else no_error_handler_t)) ->
  (slBase: base_t) ->
  (slLen: len_t) ->
  (slPos: pos_t) ->
  (extra: forevery_values extra_state) ->
  (contents_sl: Ghost.erased (Seq.seq U8.t)) ->
  (v_sl: Ghost.erased (Seq.seq U8.t)) ->
  stt U8.t
  (requires exists* v_ctxt .
    pts_to ctxt v_ctxt **
    I.pts_to slBase slLen slPos contents_sl v_sl **
    forevery_state extra_state extra **
    pure (inst.position_v p0 + Seq.length v_sl == Seq.length contents_sl)
  )
  (ensures fun res -> exists* v_ctxt' v_sl' extra' .
    pts_to ctxt v_ctxt' **
    I.pts_to slBase slLen slPos contents_sl v_sl' **
    forevery_state extra_state extra' **
    pure (
      (res == validator_error_action_failed ==> has_action) /\
      (not has_action ==> extra' == extra) /\
      (is_validation_error res ==> None? (LP.parse p v_sl)) /\
      I.seq_is_suffix_of v_sl' v_sl /\
      (res == validator_success ==> (Some? (LP.parse p v_sl) /\ v_sl' == Seq.slice v_sl (snd (Some?.v (LP.parse p v_sl))) (Seq.length v_sl))) /\
      S.vres_rel (s (vinput_read (I.origin #base_t #len_t #pos_t slBase) contents_sl v_sl) extra) res extra'
  ))

(* As [validate_with_error_handler], but the field start position is also
   given to [v1], which can then use it instead of loading the position
   again. *)
inline_for_extraction noextract
fn validate_with_error_handler_from
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (error_handler_macro: error_handler #base_t #len_t #pos_t)
      (typename: string)
      (fieldname: string)
      (#nz: _)
      (#wk: _)
      (#k1:parser_kind nz wk)
      (#[@@@erasable] t1: Type)
      (#[@@@erasable] p1:parser k1 t1)
      (#[@@@erasable] extra_state: state_dict)
      (#has_action: _)
      (#use_error_handler:bool)
      (#[@@@erasable] s1: S.vspec extra_state)
      (v1:validate_with_action_read_from #base_t #len_t #pos_t p1 extra_state has_action use_error_handler s1)
  : validate_with_action_read #base_t #len_t #pos_t p1 extra_state has_action use_error_handler (s1)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  let [@@@rename_let ("fieldStart" ^ pascal_case typename)] field_start =
    I.get_position slBase slLen slPos contents_sl v_sl;
  let [@@@rename_let ("resultAfter" ^ pascal_case typename)] res = v1 field_start ctxt errorHandlerFn slBase slLen slPos extra contents_sl v_sl;
  if (res <> validator_success) {
    (error_handler_arrow_of #base_t #len_t #pos_t #inst ((if use_error_handler then errorHandlerFn else error_handler_macro) <: error_handler #base_t #len_t #pos_t #inst)) typename fieldname (error_reason_of_result res) res ctxt slBase slLen slPos (inst.position_to_u64 field_start);
  };
  res
}

(* Run [v] from the current position, when no error handler needs it. *)
inline_for_extraction noextract
fn validate_of_from
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (name: string)
      (#nz: _)
      (#wk: _)
      (#k:parser_kind nz wk)
      (#[@@@erasable] t: Type)
      (#[@@@erasable] p:parser k t)
      (#[@@@erasable] extra_state: state_dict)
      (#has_action: _)
      (#use_error_handler:bool)
      (#[@@@erasable] s: S.vspec extra_state)
      (v:validate_with_action_read_from #base_t #len_t #pos_t p extra_state has_action use_error_handler s)
  : validate_with_action_read #base_t #len_t #pos_t p extra_state has_action use_error_handler s
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  let [@@@rename_let ("positionBefore" ^ pascal_case name)] p0 =
    I.get_position slBase slLen slPos contents_sl v_sl;
  v p0 ctxt errorHandlerFn slBase slLen slPos extra contents_sl v_sl
}

inline_for_extraction noextract
fn validate_with_action_read_from_ext
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (#nz:bool)
      (#wk: _)
      (#k:parser_kind nz wk)
      (#[@@@erasable] t:Type)
      (#[@@@erasable] p:parser k t)
      (#[@@@erasable] extra_state: state_dict)
      (#has_action:bool)
      (#use_error_handler:bool)
      (#[@@@erasable] s1: S.vspec extra_state)
      ([@@@erasable] s2: S.vspec extra_state)
      (v:validate_with_action_read_from #base_t #len_t #pos_t p extra_state has_action use_error_handler s1)
      ([@@@erasable] prf: squash (forall (i: S.vinput) (x: forevery_values extra_state) . s1 i x == s2 i x))
: validate_with_action_read_from #base_t #len_t #pos_t p extra_state has_action use_error_handler s2
=
  (p0: _)
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  v p0 ctxt errorHandlerFn slBase slLen slPos extra contents_sl v_sl
}

inline_for_extraction noextract
fn validate_ret
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (#extra_state: state_dict)
      (#use_error_handler:bool)
  : validate_with_action_read #base_t #len_t #pos_t (parse_ret ()) extra_state false use_error_handler (S.vspec_of_parser (parse_ret ()))
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  validator_success
}

(* [FStar.SizeT.t] is at least as large as [FStar.UInt32.t]. This is
   guaranteed by the `EVERPARSE_STATIC_ASSERT(sizeof(size_t) >= sizeof(uint32_t))`
   emitted by the 3D frontend in the generated Wrapper file. *)
assume val size_t_fits_u32 : squash SZ.fits_u32

inline_for_extraction noextract
fn validate_pair_slow
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
       (typename: string)
       (name1: string)
       (#nz1:_)
       (#k1:parser_kind nz1 WeakKindStrongPrefix)
       (#[@@@erasable] t1:Type)
       (#[@@@erasable] p1:parser k1 t1)
       (k1_const: bool)
       (#[@@@erasable] extra_state: state_dict)
       (#has_action1:bool)
       (#use_error_handler:bool)
       (#[@@@erasable] s1: S.vspec extra_state)
       (v1:validate_with_action_read #base_t #len_t #pos_t p1 extra_state has_action1 use_error_handler s1)
       (#nz2:_)
       (#wk2: _)
       (#k2:parser_kind nz2 wk2)
       (#[@@@erasable] t2:Type)
       (#[@@@erasable] p2:parser k2 t2)
       (k2_const: bool)
       (#has_action2:bool)
       (#[@@@erasable] s2: S.vspec extra_state)
       (v2:validate_with_action_read #base_t #len_t #pos_t p2 extra_state has_action2 use_error_handler s2)
  : validate_with_action_read
      #base_t #len_t #pos_t
      (p1 `parse_pair` p2)
      extra_state
      (has_action1 || has_action2)
      use_error_handler (S.vspec_pair_slow p1 s1 s2)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  LowParse.Spec.Combinators.nondep_then_eq p1 p2 v_sl;
  let [@@@rename_let ("resultAfter" ^ pascal_case name1)] res1 = v1 ctxt errorHandlerFn slBase slLen slPos _ _ _;
  if (res1 <> validator_success) {
    res1
  } else {
    v2 ctxt errorHandlerFn slBase slLen slPos _ _ _
  }
}


#push-options "--z3rlimit 32"

inline_for_extraction noextract
fn validate_dep_pair_with_refinement_and_action'
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
      (name1: string)
      (#nz1:_)
      (#k1:parser_kind nz1 WeakKindStrongPrefix)
      (#t1:Type)
      (#[@@@erasable] p1:parser k1 t1)
      (#[@@@erasable] extra_state: state_dict)
      (#has_action1:bool)
      (#use_error_handler:bool)
      (#[@@@erasable] s1: S.vspec extra_state)
      (v1:validate_with_action_no_read #base_t #len_t #pos_t p1 extra_state has_action1 use_error_handler s1)
      (r1: leaf_reader #base_t #len_t #pos_t p1)
      (f: t1 -> bool)
      (err: t1 -> constraint_error_code)
      (#[@@@erasable] sa: t1 -> S.action_spec extra_state bool)
      (a:(x_: t1 -> action #base_t #len_t #pos_t extra_state bool use_error_handler (sa x_)))
      (#nz2:_)
      (#wk2: _)
      (#k2:parser_kind nz2 wk2)
      (#[@@@erasable] t2:refine _ f -> Type)
      (#[@@@erasable] p2:(x:refine _ f -> parser k2 (t2 x)))
      (#has_action2:bool)
      (#[@@@erasable] s2: refine _ f -> S.vspec extra_state)
      (v2:(x: refine _ f -> validate_with_action_read #base_t #len_t #pos_t (p2 x) extra_state has_action2 use_error_handler (s2 x)))
  : validate_with_action_read
      #base_t #len_t #pos_t
      ((p1 `parse_filter` f) `parse_dep_pair` p2)
      extra_state
      true
      use_error_handler (S.vspec_dep_pair_with_refinement_slow p1 s1 f (Some sa) s2)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  LowParse.Spec.Combinators.parse_dtuple2_eq (parse_filter p1 f) p2 v_sl;
  LowParse.Spec.Combinators.parse_filter_eq p1 f v_sl;
  let [@@@rename_let ("fieldStart" ^ pascal_case name1)] field_start = I.get_position slBase slLen slPos contents_sl v_sl;
  let mut [@@@rename_let ("offsetIn" ^ pascal_case name1)] pos = inst.scan_zero;
  let [@@@rename_let ("resultAfter" ^ pascal_case name1)] resKey = v1 ctxt errorHandlerFn slBase slLen slPos pos _ _ _ _;
  if (resKey <> validator_success) {
    resKey
  } else {
    let [@@@rename_let ("" ^ camel_case name1)] valKey = r1 name1 slBase slLen slPos _ _;
    let [@@@rename_let (camel_case name1 ^ "ConstraintIsOk")] ok = f valKey;
    if (not ok) {
      err valKey
    } else {
      let [@@@rename_let ("actionSuccess" ^ pascal_case name1)] res_action = a valKey ctxt errorHandlerFn slBase slLen slPos _ _ (inst.position_to_u64 field_start) _;
      if (not res_action) {
        validator_error_action_failed
      } else {
      	 v2 valKey ctxt errorHandlerFn slBase slLen slPos _ _ _;
      }
    }
  }
}

(* When [p1] is total and consumes no input, [v1] can neither fail nor consume,
   so we skip it entirely and go straight to the leaf reader. *)
inline_for_extraction noextract
fn validate_dep_pair_with_refinement_and_action_total_zero_parser'
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
      (name1: string)
      (#nz1:_)
      (#k1:parser_kind nz1 WeakKindStrongPrefix)
      (#t1:Type)
      (#[@@@erasable] p1:parser k1 t1)
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
      (r1: leaf_reader #base_t #len_t #pos_t p1)
      ([@@@erasable] u: squash (
        k1.LP.parser_kind_high == Some 0 /\
        k1.LP.parser_kind_metadata == Some LP.ParserKindMetadataTotal
      ))
      (f: t1 -> bool)
      (err: t1 -> constraint_error_code)
      (#[@@@erasable] sa: t1 -> S.action_spec extra_state bool)
      (a:(x_: t1 -> action #base_t #len_t #pos_t extra_state bool use_error_handler (sa x_)))
      (#nz2:_)
      (#wk2: _)
      (#k2:parser_kind nz2 wk2)
      (#[@@@erasable] t2:refine _ f -> Type)
      (#[@@@erasable] p2:(x:refine _ f -> parser k2 (t2 x)))
      (#has_action2:bool)
      (#[@@@erasable] s2: refine _ f -> S.vspec extra_state)
      (v2:(x: refine _ f -> validate_with_action_read #base_t #len_t #pos_t (p2 x) extra_state has_action2 use_error_handler (s2 x)))
  : validate_with_action_read
      #base_t #len_t #pos_t
      ((p1 `parse_filter` f) `parse_dep_pair` p2)
      extra_state
      true
      use_error_handler (S.vspec_dep_pair_with_refinement_total_zero p1 f (Some sa) s2)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  LowParse.Spec.Combinators.parse_dtuple2_eq (parse_filter p1 f) p2 v_sl;
  LowParse.Spec.Combinators.parse_filter_eq p1 f v_sl;
  LP.parser_kind_prop_equiv k1 p1;
  let [@@@rename_let ("fieldStart" ^ pascal_case name1)] field_start = I.get_position slBase slLen slPos contents_sl v_sl;
  Comment.comment (normalize_term ("Validating field " ^ name1));
  let [@@@rename_let ("" ^ camel_case name1)] valKey = r1 name1 slBase slLen slPos _ _;
  let [@@@rename_let (camel_case name1 ^ "ConstraintIsOk")] ok = f valKey;
  if (not ok) {
    err valKey
  } else {
    let [@@@rename_let ("actionSuccess" ^ pascal_case name1)] res_action = a valKey ctxt errorHandlerFn slBase slLen slPos _ _ (inst.position_to_u64 field_start) _;
    if (not res_action) {
      validator_error_action_failed
    } else {
      v2 valKey ctxt errorHandlerFn slBase slLen slPos _ _ _;
    }
  }
}

inline_for_extraction noextract
let validate_dep_pair_with_refinement_and_action
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
      (p1_is_constant_size_without_actions: bool)
      (name1: string)
      (#nz1:_)
      (#k1:parser_kind nz1 WeakKindStrongPrefix)
      (#t1:Type)
      (#[@@@erasable] p1:parser k1 t1)
      (#[@@@erasable] extra_state: state_dict)
      (#has_action1:bool)
      (#use_error_handler:bool)
      (#[@@@erasable] s1: S.vspec extra_state)
      (v1:validate_with_action_no_read #base_t #len_t #pos_t p1 extra_state has_action1 use_error_handler s1)
      (r1: leaf_reader #base_t #len_t #pos_t p1)
      (f: t1 -> bool)
      (err: t1 -> constraint_error_code)
      (#[@@@erasable] sa: t1 -> S.action_spec extra_state bool)
      (a:(x_: t1 -> action #base_t #len_t #pos_t extra_state bool use_error_handler (sa x_)))
      (#nz2:_)
      (#wk2: _)
      (#k2:parser_kind nz2 wk2)
      (#[@@@erasable] t2:refine _ f -> Type)
      (#[@@@erasable] p2:(x:refine _ f -> parser k2 (t2 x)))
      (#has_action2:bool)
      (#[@@@erasable] s2: refine _ f -> S.vspec extra_state)
      (v2:(x: refine _ f -> validate_with_action_read #base_t #len_t #pos_t (p2 x) extra_state has_action2 use_error_handler (s2 x)))
  : validate_with_action_read
      #base_t #len_t #pos_t
      ((p1 `parse_filter` f) `parse_dep_pair` p2)
      extra_state
      true
      use_error_handler (S.vspec_dep_pair_with_refinement_gen p1_is_constant_size_without_actions p1 s1 f (Some sa) s2)
= if
    (p1_is_constant_size_without_actions &&
     (k1.LP.parser_kind_high = Some 0) &&
     (k1.LP.parser_kind_metadata = Some LP.ParserKindMetadataTotal))
  then
    validate_dep_pair_with_refinement_and_action_total_zero_parser' name1 r1 () f err a v2
  else
    validate_dep_pair_with_refinement_and_action' name1 v1 r1 f err a v2

#pop-options

inline_for_extraction noextract
fn validate_filter_slow
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
       (name: string)
       (#nz:_)
       (#k:parser_kind nz WeakKindStrongPrefix)
       (#t:Type)
       (#[@@@erasable] p:parser k t)
       (#[@@@erasable] extra_state: state_dict)
       (#has_action:_)
       (#use_error_handler:bool)
       (#[@@@erasable] s: S.vspec extra_state)
       (v:validate_with_action_no_read #base_t #len_t #pos_t p extra_state has_action use_error_handler s)
       (r:leaf_reader #base_t #len_t #pos_t p)
       (f:t -> bool)
       (err: t -> constraint_error_code)
       (cr:string)
       (cf:string)
  : validate_with_action_read #base_t #len_t #pos_t (p `parse_filter` f) extra_state has_action use_error_handler (S.vspec_filter p s f None)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  LowParse.Spec.Combinators.parse_filter_eq p f v_sl;
  let mut [@@@rename_let ("offsetIn" ^ pascal_case name)] pos = inst.scan_zero;
  let [@@@rename_let ("resultAfter" ^ pascal_case name)] resKey = v ctxt errorHandlerFn slBase slLen slPos pos _ _ _ _;
  if (resKey = validator_success) {
    Comment.comment cr;
    let [@@@rename_let ("" ^ camel_case name)] valKey = r name slBase slLen slPos _ _;
    Comment.comment (normalize_term ("start: " ^ cf));
    let [@@@rename_let (camel_case name ^ "ConstraintIsOk")] ok = f valKey;
    Comment.comment (normalize_term ("end: " ^ cf));
    if (ok) {
      validator_success
    } else {
      err valKey
    }
  } else {
    resKey
  }
}

(* [I.seq_is_suffix_of] is reflexive. *)
let seq_is_suffix_of_refl
  (v: Seq.seq LP.byte)
: Lemma
  (v `I.seq_is_suffix_of` v)
= Seq.lemma_eq_elim (Seq.slice v 0 (Seq.length v)) v

inline_for_extraction noextract
fn comment_opt (c: option string)
{
  if (Some? c) {
    Comment.comment (Some?.v c)
  }
}

(* When [p] is constant-size, total and action-free: check that enough bytes
   remain, then read the value directly, without running [v] (which would
   need a scan offset). *)
inline_for_extraction noextract
fn validate_filter_total_constant_size
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
       (name: string)
       (c: option string)
       (#nz:_)
       (#k:parser_kind nz WeakKindStrongPrefix)
       (#t:Type)
       (#[@@@erasable] p:parser k t)
       (#[@@@erasable] extra_state: state_dict)
       (has_action: bool)
       (#use_error_handler:bool)
       (#[@@@erasable] s: S.vspec extra_state)
       (r:leaf_reader #base_t #len_t #pos_t p)
       (sz: SZ.t)
       ([@@@erasable] u: squash (
         k.LP.parser_kind_high == Some k.LP.parser_kind_low /\
         k.LP.parser_kind_low == SZ.v sz /\
         k.LP.parser_kind_metadata == Some LP.ParserKindMetadataTotal /\
         (forall (i: S.vinput) (x: forevery_values extra_state) .
           Seq.length i.S.rest <= Seq.length i.S.contents ==>
           s i x == S.vspec_of_parser p i x)
       ))
       (f:t -> bool)
       (err: t -> constraint_error_code)
       (cr:string)
       (cf:string)
  : validate_with_action_read #base_t #len_t #pos_t (p `parse_filter` f) extra_state has_action use_error_handler (S.vspec_filter p s f None)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  LowParse.Spec.Combinators.parse_filter_eq p f v_sl;
  LP.parser_kind_prop_equiv k p;
  I.pts_to_is_suffix_of slBase slLen slPos contents_sl v_sl;
  comment_opt c;
  let [@@@rename_let ("hasBytesFor" ^ pascal_case name)] hasBytes = I.has name slBase slLen slPos sz contents_sl v_sl;
  if (hasBytes) {
    Comment.comment cr;
    let [@@@rename_let ("" ^ camel_case name)] valKey = r name slBase slLen slPos _ _;
    Comment.comment (normalize_term ("start: " ^ cf));
    let [@@@rename_let (camel_case name ^ "ConstraintIsOk")] ok = f valKey;
    Comment.comment (normalize_term ("end: " ^ cf));
    if (ok) {
      validator_success
    } else {
      err valKey
    }
  } else {
    seq_is_suffix_of_refl (Ghost.reveal v_sl);
    validator_error_not_enough_data
  }
}

inline_for_extraction noextract
let validate_filter
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
       (name: string)
       (#nz:_)
       (#k:parser_kind nz WeakKindStrongPrefix)
       (#t:Type)
       (#[@@@erasable] p:parser k t)
       (#[@@@erasable] extra_state: state_dict)
       (#has_action:_)
       (#use_error_handler:bool)
       (#[@@@erasable] s: S.vspec extra_state)
       (v:validate_with_action_no_read #base_t #len_t #pos_t p extra_state has_action use_error_handler s)
       (r:leaf_reader #base_t #len_t #pos_t p)
       (c: option string)
       ([@@@erasable] u: squash (not has_action ==>
         (forall (i: S.vinput) (x: forevery_values extra_state) .
           Seq.length i.S.rest <= Seq.length i.S.contents ==>
           s i x == S.vspec_of_parser p i x)))
       (f:t -> bool)
       (err: t -> constraint_error_code)
       (cr:string)
       (cf:string)
  : validate_with_action_read #base_t #len_t #pos_t (p `parse_filter` f) extra_state has_action use_error_handler (S.vspec_filter p s f None)
= if
    (not has_action &&
     (k.LP.parser_kind_high = Some k.LP.parser_kind_low) &&
     (k.LP.parser_kind_metadata = Some LP.ParserKindMetadataTotal) &&
     (k.LP.parser_kind_low < 4294967296))
  then
    validate_filter_total_constant_size name c has_action #_ #s r
      (SZ.uint32_to_sizet (FStar.UInt32.uint_to_t k.LP.parser_kind_low)) () f err cr cf
  else
    validate_filter_slow name v r f err cr cf

(* As [validate_filter_total_constant_size], reading with [r] from the
   given current position [p0]. *)
inline_for_extraction noextract
fn validate_filter_total_constant_size_from
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
       (name: string)
       (c: option string)
       (#nz:_)
       (#k:parser_kind nz WeakKindStrongPrefix)
       (#t:Type)
       (#[@@@erasable] p:parser k t)
       (#[@@@erasable] extra_state: state_dict)
       (has_action: bool)
       (#use_error_handler:bool)
       (#[@@@erasable] s: S.vspec extra_state)
       (r: P.reader p)
       (sz: SZ.t)
       ([@@@erasable] u: squash (
         k.LP.parser_kind_high == Some k.LP.parser_kind_low /\
         k.LP.parser_kind_low == SZ.v sz /\
         k.LP.parser_kind_metadata == Some LP.ParserKindMetadataTotal /\
         (forall (i: S.vinput) (x: forevery_values extra_state) .
           Seq.length i.S.rest <= Seq.length i.S.contents ==>
           s i x == S.vspec_of_parser p i x)
       ))
       (f:t -> bool)
       (err: t -> constraint_error_code)
       (cr:string)
       (cf:string)
  : validate_with_action_read_from #base_t #len_t #pos_t (p `parse_filter` f) extra_state has_action use_error_handler (S.vspec_filter p s f None)
=
  (p0: _)
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  LowParse.Spec.Combinators.parse_filter_eq p f v_sl;
  LP.parser_kind_prop_equiv k p;
  I.pts_to_is_suffix_of slBase slLen slPos contents_sl v_sl;
  comment_opt c;
  let [@@@rename_let ("hasBytesFor" ^ pascal_case name)] hasBytes = I.has_from name slBase slLen slPos p0 sz contents_sl v_sl;
  if (hasBytes) {
    Comment.comment cr;
    let [@@@rename_let ("" ^ camel_case name)] valKey = I.read_from name t k p r slBase slLen slPos p0 sz contents_sl v_sl;
    Comment.comment (normalize_term ("start: " ^ cf));
    let [@@@rename_let (camel_case name ^ "ConstraintIsOk")] ok = f valKey;
    Comment.comment (normalize_term ("end: " ^ cf));
    if (ok) {
      validator_success
    } else {
      err valKey
    }
  } else {
    seq_is_suffix_of_refl (Ghost.reveal v_sl);
    validator_error_not_enough_data
  }
}

inline_for_extraction noextract
let validate_filter_with_error_handler
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
  (error_handler_macro: error_handler #base_t #len_t #pos_t)
       (typename: string)
       (fieldname: string)
       (name: string)
       (#nz:_)
       (#k:parser_kind nz WeakKindStrongPrefix)
       (#t:Type)
       (#[@@@erasable] p:parser k t)
       (#[@@@erasable] extra_state: state_dict)
       (#has_action:_)
       (#use_error_handler:bool)
       (#[@@@erasable] s: S.vspec extra_state)
       (v:validate_with_action_no_read #base_t #len_t #pos_t p extra_state has_action use_error_handler s)
       (r:leaf_reader #base_t #len_t #pos_t p)
       (rr: option (P.reader p))
       (c: option string)
       ([@@@erasable] u: squash (not has_action ==>
         (forall (i: S.vinput) (x: forevery_values extra_state) .
           Seq.length i.S.rest <= Seq.length i.S.contents ==>
           s i x == S.vspec_of_parser p i x)))
       (f:t -> bool)
       (err: t -> constraint_error_code)
       (cr:string)
       (cf:string)
  : validate_with_action_read #base_t #len_t #pos_t (p `parse_filter` f) extra_state has_action use_error_handler (S.vspec_filter p s f None)
= match rr with
  | Some rr ->
    if
      (not has_action &&
       (k.LP.parser_kind_high = Some k.LP.parser_kind_low) &&
       (k.LP.parser_kind_metadata = Some LP.ParserKindMetadataTotal) &&
       (k.LP.parser_kind_low < 4294967296))
    then
      validate_with_error_handler_from error_handler_macro typename fieldname
        (validate_filter_total_constant_size_from name c has_action #_ #s rr
          (SZ.uint32_to_sizet (FStar.UInt32.uint_to_t k.LP.parser_kind_low)) () f err cr cf)
    else
      validate_with_error_handler error_handler_macro typename fieldname
        (validate_filter name v r c u f err cr cf)
  | None ->
    validate_with_error_handler error_handler_macro typename fieldname
      (validate_filter name v r c u f err cr cf)

inline_for_extraction noextract
fn validate_filter_with_action
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
       (name: string)
       (#nz:_)
       (#k:parser_kind nz WeakKindStrongPrefix)
       (#t:Type)
       (#[@@@erasable] p:parser k t)
       (#[@@@erasable] extra_state: state_dict)
       (#has_action:_)
       (#use_error_handler:bool)
       (#[@@@erasable] s: S.vspec extra_state)
       (v:validate_with_action_no_read #base_t #len_t #pos_t p extra_state has_action use_error_handler s)
       (r:leaf_reader #base_t #len_t #pos_t p)
       (f:t -> bool)
       (err: t -> constraint_error_code)
       (cr:string)
       (cf:string)
       (#[@@@erasable] sa: t -> S.action_spec extra_state bool)
       (a:(x_: t -> action #base_t #len_t #pos_t extra_state bool use_error_handler (sa x_)))
  : validate_with_action_read
      #base_t #len_t #pos_t
      (p `parse_filter` f)
      extra_state
      true
      use_error_handler (S.vspec_filter p s f (Some sa))
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  LowParse.Spec.Combinators.parse_filter_eq p f v_sl;
  let [@@@rename_let ("fieldStart" ^ pascal_case name)] field_start = I.get_position slBase slLen slPos contents_sl v_sl;
  let mut [@@@rename_let ("offsetIn" ^ pascal_case name)] pos = inst.scan_zero;
  let [@@@rename_let ("resultAfter" ^ pascal_case name)] resKey = v ctxt errorHandlerFn slBase slLen slPos pos _ _ _ _;
  if (resKey = validator_success) {
    Comment.comment cr;
    let [@@@rename_let ("" ^ camel_case name)] valKey = r name slBase slLen slPos _ _;
    Comment.comment (normalize_term ("start: " ^ cf));
    let [@@@rename_let (camel_case name ^ "ConstraintIsOk")] ok = f valKey;
    Comment.comment (normalize_term ("end: " ^ cf));
    if (ok) {
      let [@@@rename_let ("actionSuccess" ^ pascal_case name)] res_action = a valKey ctxt errorHandlerFn slBase slLen slPos _ _ (inst.position_to_u64 field_start) _;
      if (res_action) {
      	validator_success
      } else {
        validator_error_action_failed
      }
    } else {
      err valKey
    }
  } else {
    resKey
  }
}

inline_for_extraction noextract
fn validate_weaken_left
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
       (#nz:_)
       (#wk: _)
       (#k:parser_kind nz wk)
       (#[@@@erasable] t:Type)
       (#[@@@erasable] p:parser k t)
       (#[@@@erasable] extra_state: state_dict)
       (#has_action:_)
       (#use_error_handler:bool)
       (#[@@@erasable] s: S.vspec extra_state)
       (v:validate_with_action_read #base_t #len_t #pos_t p extra_state has_action use_error_handler s)
       (#nz':_)
       (#wk': _)
       (k':parser_kind nz' wk')
  : validate_with_action_read #base_t #len_t #pos_t (parse_weaken_left p k') extra_state has_action use_error_handler (s)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  v ctxt errorHandlerFn slBase slLen slPos _ _ _
}

inline_for_extraction noextract
fn validate_weaken_right
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
       (#nz:_)
       (#wk: _)
       (#k:parser_kind nz wk)
       (#[@@@erasable] t:Type)
       (#[@@@erasable] p:parser k t)
       (#[@@@erasable] extra_state: state_dict)
       (#has_action:_)
       (#use_error_handler:bool)
       (#[@@@erasable] s: S.vspec extra_state)
       (v:validate_with_action_read #base_t #len_t #pos_t p extra_state has_action use_error_handler s)
       (#nz':_)
       (#wk': _)
       (k':parser_kind nz' wk')
  : validate_with_action_read #base_t #len_t #pos_t (parse_weaken_right p k') extra_state has_action use_error_handler (s)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  v ctxt errorHandlerFn slBase slLen slPos _ _ _
}

#push-options "--z3rlimit 32"

noextract
inline_for_extraction
fn validate_weaken
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
       (name: string)
       (#nz:_)
       (#wk:_)
       (#k:parser_kind nz wk)
       (#t:Type)
       (#[@@@erasable] p:parser k t)
       (#[@@@erasable] d1: state_dict)
       (#has_action:_)
       (#use_error_handler:bool)
       (#[@@@erasable] s: S.vspec d1)
       (v:validate_with_action_read #base_t #len_t #pos_t p d1 has_action use_error_handler s)
      (d2: state_dict)
      (d2_extends: squash (state_dict_weaken_prop d1 d2))
: validate_with_action_read #base_t #len_t #pos_t p d2 has_action use_error_handler (S.vspec_weaken s d2 d2_extends)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  let d3 = state_dict_weaken_sub d2 d1;
  with extra2 . assert (forevery_state d2 extra2);
  rewrite (forevery_state d2 extra2) as (forevery_state (state_dict_prod d1 d3) extra2);
  forevery_state_dict_prod_unfold () _;
  with extra1 . assert (forevery_state d1 extra1);
  with extra3 . assert (forevery_state d3 extra3);
  forevery_values_ext d2 extra2 (mk_prod_value extra1 extra3 ());
  let res = v ctxt errorHandlerFn slBase slLen slPos _ _ _;
  forevery_state_dict_prod_fold d1 d3 ();
  with extra2' . rewrite (forevery_state (state_dict_prod d1 d3) extra2') as (forevery_state d2 extra2');
  res
}

#pop-options

noextract
inline_for_extraction
fn validate_call
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
       (name: string)
       (#nz:_)
       (#wk:_)
       (#k:parser_kind nz wk)
       (#t:Type)
       (#[@@@erasable] p:parser k t)
       (#[@@@erasable] d': state_dict)
       (#has_action:_)
       (#use_error_handler:bool)
       (#[@@@erasable] s: S.vspec d')
       (v:validate_with_action_read #base_t #len_t #pos_t p d' has_action use_error_handler s)
      (d: state_dict)
      (#[@@@erasable] f: Ghost.erased ((x: refine_bool_t string d.state_p) -> Tot (option (refine_bool_t string d'.state_p)))) // TODO: change to GTot once we switch to ghost bijections
      (#[@@@erasable] g: Ghost.erased (refine_bool_t string d'.state_p -> Tot (refine_bool_t string d.state_p)))
      ([@@@erasable] sq: squash (state_dict_rename_prop d d' f g))
: validate_with_action_read #base_t #len_t #pos_t p d has_action use_error_handler (S.vspec_call s d f g sq)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  state_dict_rename_call d d' f g sq extra;
  state_dict_rename_values_return_call d d' f g extra;
  let res = v ctxt errorHandlerFn slBase slLen slPos _ _ _;
  state_dict_rename_return d d' f g sq extra _;
  res
}

inline_for_extraction noextract
fn validate_impos
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
       (#extra_state: _)
       (#use_error_handler:bool)
       (_:unit)
  : validate_with_action_read #base_t #len_t #pos_t (parse_impos ()) extra_state false use_error_handler (S.vspec_of_parser (parse_impos ()))
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  validator_error_impossible
}

noextract inline_for_extraction
fn validate_ite
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
       (#nz:_)
       (#wk: _)
       (#k:parser_kind nz wk)
       (e:bool)
       (#[@@@erasable] a:squash e -> Type)
       (#[@@@erasable] b:squash (not e) -> Type)
       (#[@@@erasable] extra_state: _)
       (#ha1:_)
       (#ha2:_)
       (#use_error_handler:bool)
       (#[@@@erasable] s1: squash e -> S.vspec extra_state)
       (#[@@@erasable] s2: squash (not e) -> S.vspec extra_state)
       ([@@@erasable] p1:squash e -> parser k (a()))
       (v1:(x_: squash e -> validate_with_action_read #base_t #len_t #pos_t (p1()) extra_state ha1 use_error_handler (s1 x_)))
       ([@@@erasable] p2:squash (not e) -> parser k (b()))
       (v2:(x_: squash (not e) -> validate_with_action_read #base_t #len_t #pos_t (p2()) extra_state ha2 use_error_handler (s2 x_)))
  : validate_with_action_read
      #base_t #len_t #pos_t
      (parse_ite e p1 p2)
      extra_state
      (ha1 || ha2)
      use_error_handler (S.vspec_ite e s1 s2)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  if (e) {
    v1 () ctxt errorHandlerFn slBase slLen slPos _ _ _;
  } else {
    v2 () ctxt errorHandlerFn slBase slLen slPos _ _ _;
  }
}

module FLD = LowParse.Spec.FLData

(* Unfolding lemmas for the fixed-length-data-based combinators. Those
   hold by computation, so they cost nothing. *)

let parse_fldata_eq
  (#k: LP.parser_kind) (#t: Type) (p: LP.parser k t) (sz: nat) (input: LP.bytes)
: Lemma
  (LP.parse (FLD.parse_fldata p sz) input == (
    if Seq.length input < sz
    then None
    else match LP.parse p (Seq.slice input 0 sz) with
    | Some (v, consumed) ->
      if (consumed <: nat) = sz then Some (v, (sz <: LP.consumed_length input)) else None
    | _ -> None
  ))
= ()

let parse_t_exact_eq
  (n: U32.t) (#nz: _) (#wk: _) (#k: parser_kind nz wk) (#t: Type) (p: parser k t) (input: LP.bytes)
: Lemma
  (LP.parse (parse_t_exact n p) input == LP.parse (FLD.parse_fldata p (U32.v n)) input)
= ()

let parse_t_at_most_eq
  (n: U32.t) (#nz: _) (#wk: _) (#k: parser_kind nz wk) (#t: Type) (p: parser k t) (input: LP.bytes)
: Lemma
  (LP.parse (parse_t_at_most n p) input ==
    LP.parse (FLD.parse_fldata (LowParse.Spec.Combinators.nondep_then p parse_all_bytes) (U32.v n)) input)
= ()

let parse_nlist_eq
  (n: U32.t) (n_is_const: option nat { memoizes_n_as_const n_is_const n })
  (#wk: _) (#k: parser_kind true wk) (#t: Type) (p: parser k t) (input: LP.bytes)
: Lemma
  (LP.parse (parse_nlist n n_is_const p) input ==
    LP.parse (FLD.parse_fldata (LowParse.Spec.List.parse_list p) (U32.v n)) input)
= ()

(* [Seq.append v1' v2] is a suffix of [Seq.append v1 v2] whenever [v1'] is a
   suffix of [v1]. This is what lets us relate the state of the truncated
   stream, after validation, back to the state of the enclosing stream. *)
let seq_is_suffix_of_append
  (v1' v1 v2: Seq.seq LP.byte)
: Lemma
  (requires (v1' `I.seq_is_suffix_of` v1))
  (ensures (Seq.append v1' v2 `I.seq_is_suffix_of` Seq.append v1 v2))
= let large = Seq.append v1 v2 in
  let small = Seq.append v1' v2 in
  Seq.lemma_eq_elim
    (Seq.slice large (Seq.length large - Seq.length small) (Seq.length large))
    small

(* The contents of the enclosing stream are recovered by appending the leftover
   suffix to the contents of the truncated stream. This is the pure side
   condition of [I.untruncate]. *)
let seq_truncate_append
  (contents v v1 v2 contents1: Seq.seq LP.byte)
: Lemma
  (requires (
    v `I.seq_is_suffix_of` contents /\
    Seq.equal contents1 (Seq.append (Seq.slice contents 0 (Seq.length contents - Seq.length v)) v1) /\
    v == Seq.append v1 v2
  ))
  (ensures (contents == Seq.append contents1 v2))
= let k = Seq.length contents - Seq.length v in
  Seq.append_assoc (Seq.slice contents 0 k) v1 v2;
  Seq.lemma_eq_elim contents (Seq.append (Seq.slice contents 0 k) v);
  Seq.lemma_eq_elim contents (Seq.append contents1 v2)

(* The bytes remaining in the enclosing stream, after the truncated prefix has
   been fully consumed, are exactly [Seq.slice v_sl (U32.v n) (Seq.length v_sl)]. *)
let seq_append_empty_slice
  (v_sl v1 v2: Seq.seq LP.byte) (n: nat)
: Lemma
  (requires (
    n <= Seq.length v_sl /\
    Seq.equal v1 (Seq.slice v_sl 0 n) /\
    Seq.equal v2 (Seq.slice v_sl n (Seq.length v_sl))
  ))
  (ensures (Seq.equal (Seq.append Seq.empty v2) (Seq.slice v_sl n (Seq.length v_sl))))
= ()

(* [Seq.empty] is a suffix of any sequence. *)
let seq_empty_is_suffix_of
  (v: Seq.seq LP.byte)
: Lemma
  (Seq.empty #LP.byte `I.seq_is_suffix_of` v)
= Seq.lemma_eq_elim (Seq.slice v (Seq.length v) (Seq.length v)) (Seq.empty #LP.byte)

(* [I.seq_is_suffix_of] is transitive; see also [seq_is_suffix_of_refl]. *)
let seq_is_suffix_of_trans
  (v1 v2 v3: Seq.seq LP.byte)
: Lemma
  (requires (v1 `I.seq_is_suffix_of` v2 /\ v2 `I.seq_is_suffix_of` v3))
  (ensures (v1 `I.seq_is_suffix_of` v3))
= Seq.lemma_eq_elim
    (Seq.slice v3 (Seq.length v3 - Seq.length v1) (Seq.length v3))
    v1

(* Same as [seq_append_empty_slice], but for an arbitrary empty sequence. *)
let seq_append_nil_slice
  (v_sl v1 v2 vcur: Seq.seq LP.byte) (n: nat)
: Lemma
  (requires (
    n <= Seq.length v_sl /\
    Seq.equal v1 (Seq.slice v_sl 0 n) /\
    Seq.equal v2 (Seq.slice v_sl n (Seq.length v_sl)) /\
    Seq.length vcur == 0
  ))
  (ensures (Seq.equal (Seq.append vcur v2) (Seq.slice v_sl n (Seq.length v_sl))))
= ()

module LPL = LowParse.Spec.List

(* [LPL.parse_list] has the [ParserConsumesAll] subkind, so whenever it
   succeeds, it consumes the whole input. *)
let parse_list_consumes_all
  (#wk: _) (#k: parser_kind true wk) (#t: Type) (p: parser k t) (b: LP.bytes)
: Lemma
  (match LP.parse (LPL.parse_list p) b with
   | Some (_, consumed) -> (consumed <: nat) == Seq.length b
   | _ -> True)
= LP.parser_kind_prop_equiv (LPL.parse_list_kind k.LP.parser_kind_injective) (LPL.parse_list p)

(* The invariant of the loops of `validate_nlist` and `validate_list_up_to`
   with respect to their spec: the spec of the whole loop, started on [v1] with
   state [x0], is the spec of the rest of the loop, on [vcur] with state [x]. *)
let list_fold_reaches
  (#d: state_dict) (#wk: _) (#k: parser_kind true wk) (#t: Type) (p: parser k t)
  (s: S.vspec d) (o: PM.ptr) (contents v1: Seq.seq LP.byte) (x0: forevery_values d)
  (vcur: Seq.seq LP.byte) (x: forevery_values d)
: Tot prop
= S.vspec_list_fold p s o contents v1 x0 == S.vspec_list_fold p s o contents vcur x

let list_fold_step
  (ha: bool)
  (#d: state_dict) (#wk: _) (#k: parser_kind true wk) (#t: Type) (p: parser k t)
  (s: S.vspec d) (o: PM.ptr) (contents v1: Seq.seq LP.byte) (x0: forevery_values d)
  (vcur: Seq.seq LP.byte) (x: forevery_values d)
  (r: U8.t) (x': forevery_values d) (vcur': Seq.seq LP.byte)
: Lemma
  (requires (ha ==> (
    list_fold_reaches p s o contents v1 x0 vcur x /\
    Seq.length vcur > 0 /\
    S.vres_rel (s (vinput_read o contents vcur) x) r x' /\
    (r == validator_success ==> (
      Some? (LP.parse p vcur) /\
      vcur' == Seq.slice vcur (snd (Some?.v (LP.parse p vcur))) (Seq.length vcur)))
  )))
  (ensures (ha ==> (
    (r == validator_success ==> list_fold_reaches p s o contents v1 x0 vcur' x') /\
    (~ (r == validator_success) ==> ~ (S.VOk? (S.vspec_list_fold p s o contents v1 x0)))
  )))
= LP.parser_kind_prop_equiv k p

let list_fold_done
  (ha: bool)
  (#d: state_dict) (#wk: _) (#k: parser_kind true wk) (#t: Type) (p: parser k t)
  (s: S.vspec d) (o: PM.ptr) (contents v1: Seq.seq LP.byte) (x0: forevery_values d)
  (vcur: Seq.seq LP.byte) (x: forevery_values d) (r: U8.t)
: Lemma
  (requires (ha ==> (
    (r == validator_success ==> (list_fold_reaches p s o contents v1 x0 vcur x /\ Seq.length vcur == 0)) /\
    (~ (r == validator_success) ==> ~ (S.VOk? (S.vspec_list_fold p s o contents v1 x0)))
  )))
  (ensures (ha ==> S.vres_rel (S.vspec_list_fold p s o contents v1 x0) r x))
= ()

(* The input of the loop of `validate_nlist` is the truncated stream. *)
let vtruncate_eq
  (o: PM.ptr) (contents_sl v_sl contents1 v1 v2: Seq.seq LP.byte) (n: nat)
: Lemma
  (requires (
    v_sl `I.seq_is_suffix_of` contents_sl /\
    Seq.equal contents1 (Seq.append (Seq.slice contents_sl 0 (Seq.length contents_sl - Seq.length v_sl)) v1) /\
    v_sl == Seq.append v1 v2 /\
    Seq.length v1 == n
  ))
  (ensures (
    n <= Seq.length v_sl /\
    S.vtruncate (vinput_read o contents_sl v_sl) n == vinput_read o contents1 v1
  ))
= Seq.lemma_eq_elim v1 (Seq.slice v_sl 0 n);
  Seq.lemma_eq_elim contents1
    (S.vtruncate (vinput_read o contents_sl v_sl) n).S.contents

let vspec_nlist_eq
  (#d: state_dict) (ha: bool)
  (n: U32.t) (n_is_const: option nat { memoizes_n_as_const n_is_const n })
  (#wk: _) (#k: parser_kind true wk) (#t: Type) (p: parser k t)
  (s: S.vspec d) (o: PM.ptr) (contents_sl v_sl contents1 v1: Seq.seq LP.byte) (x0: forevery_values d)
: Lemma
  (requires (
    U32.v n <= Seq.length v_sl /\
    S.vtruncate (vinput_read o contents_sl v_sl) (U32.v n) == vinput_read o contents1 v1
  ))
  (ensures (
    ha ==>
    S.vspec_nlist ha n n_is_const p s (vinput_read o contents_sl v_sl) x0 ==
    S.vspec_list_fold p s o contents1 v1 x0
  ))
= ()

#push-options "--z3rlimit 32"

noextract inline_for_extraction
fn validate_nlist
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
       (n:U32.t)
       (n_is_const:option nat { memoizes_n_as_const n_is_const n})
       (#wk: _)
       (#k:parser_kind true wk)
       (#[@@@erasable] t:Type)
       (#[@@@erasable] p:parser k t)
       (#[@@@erasable] extra_state: _)
       (#ha:bool)
       (#use_error_handler:bool)
       (#[@@@erasable] s: S.vspec extra_state)
       (v:validate_with_action_read #base_t #len_t #pos_t p extra_state ha use_error_handler s)
: validate_with_action_read #base_t #len_t #pos_t (parse_nlist n n_is_const p) extra_state ha use_error_handler (S.vspec_nlist ha n n_is_const p s)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  parse_nlist_eq n n_is_const p v_sl;
  parse_fldata_eq (LPL.parse_list p) (U32.v n) v_sl;
  let nSz = SZ.uint32_to_sizet n;
  let hasBytes = I.has "" slBase slLen slPos nSz contents_sl v_sl;
  I.pts_to_is_suffix_of slBase slLen slPos contents_sl v_sl;
  if (not hasBytes) {
    validator_error_not_enough_data
  } else {
    let tr = I.truncate slBase slLen slPos nSz contents_sl v_sl;
    (* [truncate] returns only the component the backend actually changes;
       recover the other two from the original stream. The rewrites give the
       short names to Pulse's (syntactic) frame inference. *)
    let tb = inst.trunc_base slBase slLen slPos tr;
    let tl = inst.trunc_len slBase slLen slPos tr;
    let tp = inst.trunc_pos slBase slLen slPos tr;
    rewrite each (inst.trunc_base slBase slLen slPos tr) as tb;
    rewrite each (inst.trunc_len slBase slLen slPos tr) as tl;
    rewrite each (inst.trunc_pos slBase slLen slPos tr) as tp;
    with contents1 v1 v2. assert (
      I.pts_to tb tl tp contents1 v1 **
      I.is_prefix_of tb tl tp slBase slLen slPos contents_sl v2
    );
    seq_truncate_append contents_sl v_sl v1 v2 contents1;
    vtruncate_eq (I.origin #base_t #len_t #pos_t slBase) contents_sl v_sl contents1 v1 v2 (U32.v n);
    vspec_nlist_eq ha n n_is_const p s (I.origin #base_t #len_t #pos_t slBase) contents_sl v_sl contents1 v1 extra;
    parse_list_consumes_all p v1;
    seq_is_suffix_of_refl v1;
    LP.parser_kind_prop_equiv k p; // fstar2 only
    let mut res = validator_success;
    let mut stop = false;
    let mut pmeasure = Ghost.hide (Seq.length v1); // fstar2 only
    while (not !stop)
    invariant exists* vres vstop vcur v_ctxt' extra' vmeasure .
      pts_to res vres **
      pts_to stop vstop **
      pts_to pmeasure vmeasure **
      pts_to ctxt v_ctxt' **
      I.pts_to tb tl tp contents1 vcur **
      forevery_state extra_state extra' **
      pure (
        vcur `I.seq_is_suffix_of` v1 /\
        (vres == validator_error_action_failed ==> ha) /\
        (not ha ==> extra' == extra) /\
        (is_validation_error vres ==> None? (LP.parse (LPL.parse_list p) v1)) /\
        (vres =!= validator_success ==> vstop == true) /\
        (vres == validator_success ==>
          (Some? (LP.parse (LPL.parse_list p) v1) <==> Some? (LP.parse (LPL.parse_list p) vcur))) /\
        (vres == validator_success /\ vstop == true ==> Seq.length vcur == 0) /\
        (ha ==> (
          (vres == validator_success ==> list_fold_reaches p s (I.origin #base_t #len_t #pos_t slBase) contents1 v1 extra vcur extra') /\
          (~ (vres == validator_success) ==> ~ (S.VOk? (S.vspec_list_fold p s (I.origin #base_t #len_t #pos_t slBase) contents1 v1 extra))))) /\
        Ghost.reveal vmeasure == Seq.length vcur // fstar2 only
      )
      decreases %[(if !stop then 0 else 1); (Ghost.reveal (!pmeasure))] // fstar2 only
    {
      with vcur. assert (I.pts_to tb tl tp contents1 vcur);
      with extra'. assert (forevery_state extra_state extra');
      let hasMore = I.has "ListElement" tb tl tp 1sz contents1 vcur;
      if (not hasMore) {
        stop := true;
      } else {
        LPL.parse_list_eq' p vcur;
        let r = v ctxt errorHandlerFn tb tl tp extra' contents1 vcur;
        with vcur'. assert (I.pts_to tb tl tp contents1 vcur');
        with extra''. assert (forevery_state extra_state extra'');
        list_fold_step ha p s (I.origin #base_t #len_t #pos_t slBase) contents1 v1 extra vcur extra' r extra'' vcur';
        pmeasure := Ghost.hide (Seq.length vcur'); // fstar2 only
        seq_is_suffix_of_trans vcur' vcur v1;
        if (r = validator_success) {
          ()
        } else {
          res := r;
          stop := true;
        }
      }
    };
    let fres = !res;
    with vcur. assert (I.pts_to tb tl tp contents1 vcur);
    with extra'. assert (forevery_state extra_state extra');
    list_fold_done ha p s (I.origin #base_t #len_t #pos_t slBase) contents1 v1 extra vcur extra' fres;
    LPL.parse_list_eq p vcur;
    Seq.lemma_eq_elim v1 (Seq.slice v_sl 0 (U32.v n));
    seq_is_suffix_of_append vcur v1 v2;
    I.untruncate tb tl tp slBase slLen slPos contents1 vcur contents_sl v2;
    if (fres = validator_success) {
      seq_append_nil_slice v_sl v1 v2 vcur (U32.v n);
      fres
    } else {
      fres
    }
  }
}

noextract inline_for_extraction
fn validate_t_at_most
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
       (n:U32.t)
       (#nz: _)
       (#wk: _)
       (#k:parser_kind nz wk)
       (#[@@@erasable] t:Type)
       (#[@@@erasable] p:parser k t)
       (#[@@@erasable] extra_state: _)
       (#ha:_)
       (#use_error_handler:bool)
       (#[@@@erasable] s: S.vspec extra_state)
       (v:validate_with_action_read #base_t #len_t #pos_t p extra_state ha use_error_handler s)
  : validate_with_action_read #base_t #len_t #pos_t (parse_t_at_most n p) extra_state ha use_error_handler (S.vspec_t_at_most n s)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  parse_t_at_most_eq n p v_sl;
  parse_fldata_eq (LowParse.Spec.Combinators.nondep_then p parse_all_bytes) (U32.v n) v_sl;
  let nSz = SZ.uint32_to_sizet n;
  let hasBytes = I.has "" slBase slLen slPos nSz contents_sl v_sl;
  I.pts_to_is_suffix_of slBase slLen slPos contents_sl v_sl;
  if (not hasBytes) {
    validator_error_not_enough_data
  } else {
    LowParse.Spec.Combinators.nondep_then_eq p parse_all_bytes (Seq.slice v_sl 0 (U32.v n));
    let tr = I.truncate slBase slLen slPos nSz contents_sl v_sl;
    (* [truncate] returns only the component the backend actually changes;
       recover the other two from the original stream. The rewrites give the
       short names to Pulse's (syntactic) frame inference. *)
    let tb = inst.trunc_base slBase slLen slPos tr;
    let tl = inst.trunc_len slBase slLen slPos tr;
    let tp = inst.trunc_pos slBase slLen slPos tr;
    rewrite each (inst.trunc_base slBase slLen slPos tr) as tb;
    rewrite each (inst.trunc_len slBase slLen slPos tr) as tl;
    rewrite each (inst.trunc_pos slBase slLen slPos tr) as tp;
    with contents1 v1 v2. assert (
      I.pts_to tb tl tp contents1 v1 **
      I.is_prefix_of tb tl tp slBase slLen slPos contents_sl v2
    );
    seq_truncate_append contents_sl v_sl v1 v2 contents1;
    let res = v ctxt errorHandlerFn tb tl tp extra _ _;
    if (res = validator_success) {
      with v1'. assert (I.pts_to tb tl tp contents1 v1');
      I.empty tb tl tp contents1 v1';
      seq_empty_is_suffix_of v1;
      seq_is_suffix_of_append (Seq.empty #LP.byte) v1 v2;
      I.untruncate tb tl tp slBase slLen slPos contents1 (Seq.empty #LP.byte) contents_sl v2;
      seq_append_empty_slice v_sl v1 v2 (U32.v n);
      validator_success
    } else {
      with v1'. assert (I.pts_to tb tl tp contents1 v1');
      seq_is_suffix_of_append v1' v1 v2;
      I.untruncate tb tl tp slBase slLen slPos contents1 v1' contents_sl v2;
      res
    }
  }
}

noextract inline_for_extraction
fn validate_t_exact
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
       (n:U32.t)
       (#nz: _)
       (#wk: _)
       (#k:parser_kind nz wk)
       (#[@@@erasable] t:Type)
       (#[@@@erasable] p:parser k t)
       (#[@@@erasable] extra_state: _)
       (#ha:_)
       (#use_error_handler:bool)
       (#[@@@erasable] s: S.vspec extra_state)
       (v:validate_with_action_read #base_t #len_t #pos_t p extra_state ha use_error_handler s)
  : validate_with_action_read #base_t #len_t #pos_t (parse_t_exact n p) extra_state ha use_error_handler (S.vspec_t_exact n p s)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  parse_t_exact_eq n p v_sl;
  parse_fldata_eq p (U32.v n) v_sl;
  let nSz = SZ.uint32_to_sizet n;
  let hasBytes = I.has "" slBase slLen slPos nSz contents_sl v_sl;
  I.pts_to_is_suffix_of slBase slLen slPos contents_sl v_sl;
  if (not hasBytes) {
    validator_error_not_enough_data
  } else {
    let tr = I.truncate slBase slLen slPos nSz contents_sl v_sl;
    (* [truncate] returns only the component the backend actually changes;
       recover the other two from the original stream. The rewrites give the
       short names to Pulse's (syntactic) frame inference. *)
    let tb = inst.trunc_base slBase slLen slPos tr;
    let tl = inst.trunc_len slBase slLen slPos tr;
    let tp = inst.trunc_pos slBase slLen slPos tr;
    rewrite each (inst.trunc_base slBase slLen slPos tr) as tb;
    rewrite each (inst.trunc_len slBase slLen slPos tr) as tl;
    rewrite each (inst.trunc_pos slBase slLen slPos tr) as tp;
    with contents1 v1 v2. assert (
      I.pts_to tb tl tp contents1 v1 **
      I.is_prefix_of tb tl tp slBase slLen slPos contents_sl v2
    );
    seq_truncate_append contents_sl v_sl v1 v2 contents1;
    let res = v ctxt errorHandlerFn tb tl tp extra _ _;
    if (res = validator_success) {
      with v1'. assert (I.pts_to tb tl tp contents1 v1');
      let stillHasBytes = I.has "TrailingBytes" tb tl tp 1sz contents1 v1';
      seq_is_suffix_of_append v1' v1 v2;
      I.untruncate tb tl tp slBase slLen slPos contents1 v1' contents_sl v2;
      if (stillHasBytes) {
        validator_error_unexpected_padding
      } else {
        seq_append_empty_slice v_sl v1 v2 (U32.v n);
        validator_success
      }
    } else {
      with v1'. assert (I.pts_to tb tl tp contents1 v1');
      seq_is_suffix_of_append v1' v1 v2;
      I.untruncate tb tl tp slBase slLen slPos contents1 v1' contents_sl v2;
      res
    }
  }
}

#pop-options

inline_for_extraction noextract
fn read_filter
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
       (#nz:_)
       (#k: parser_kind nz WeakKindStrongPrefix)
       (#t: Type0)
       (#[@@@erasable] p: parser k t)
       (p32: leaf_reader #base_t #len_t #pos_t p)
       (f: (t -> bool))
    : leaf_reader #base_t #len_t #pos_t (parse_filter p f)
=
  (name: string)
  (slBase: base_t)
  (slLen: len_t)
  (slPos: pos_t)
  (contents_sl: Ghost.erased (Seq.seq U8.t))
  (v_sl: Ghost.erased (Seq.seq U8.t))
{
  LowParse.Spec.Combinators.parse_filter_eq p f v_sl;
  let res = p32 name slBase slLen slPos _ _;
  assert pure (f res == true);
  res
}

inline_for_extraction noextract
fn read_impos
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
    ()
    : leaf_reader #base_t #len_t #pos_t (parse_impos())
=
  (name: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (contents_sl: _)
  (v_sl: _)
{
  ()
}





noextract
inline_for_extraction
fn action_bind
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (name: string)
      (#extra_state: state_dict)
      (#use_error_handler:bool)
      (#a: Type)
      (#[@@@erasable] sf: S.action_spec extra_state a)
      (f:action #base_t #len_t #pos_t extra_state a use_error_handler sf)
      (#b:Type)
      (#[@@@erasable] sg: a -> S.action_spec extra_state b)
      (g: (x: a -> action #base_t #len_t #pos_t extra_state b use_error_handler (sg x)))
: action #base_t #len_t #pos_t extra_state b use_error_handler (S.aspec_bind sf sg)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (contents_sl: _)
  (v_sl: _)
  (start_pos: _)
  (extra: _)
{
  let [@@@rename_let ("" ^ camel_case name)] resf = f ctxt errorHandlerFn slBase slLen slPos _ _ start_pos _;
  g resf ctxt errorHandlerFn slBase slLen slPos _ _ start_pos _
}

noextract
inline_for_extraction
fn action_weaken
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (#d1: state_dict)
      (#use_error_handler:bool)
      (#a: Type)
      (#[@@@erasable] sf: S.action_spec d1 a)
      (f:action #base_t #len_t #pos_t d1 a use_error_handler sf)
      (d2: state_dict)
      (d2_extends: squash (state_dict_weaken_prop d1 d2))
: action #base_t #len_t #pos_t d2 a use_error_handler (S.aspec_weaken sf d2 d2_extends)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (contents_sl: _)
  (v_sl: _)
  (start_pos: _)
  (extra: _)
{
  let d3 = state_dict_weaken_sub d2 d1;
  with extra2 . rewrite (forevery_state d2 extra2) as (forevery_state (state_dict_prod d1 d3) extra2);
  forevery_state_dict_prod_unfold () _;
  let res = f ctxt errorHandlerFn slBase slLen slPos _ _ start_pos _;
  forevery_state_dict_prod_fold d1 d3 ();
  with extra2' . rewrite (forevery_state (state_dict_prod d1 d3) extra2') as (forevery_state d2 extra2');
  res
}

noextract
inline_for_extraction
fn vaction_weaken
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (#d1: state_dict)
      (#use_error_handler:bool)
      (#[@@@erasable] sf: S.vaction_spec d1)
      (f:vaction #base_t #len_t #pos_t d1 use_error_handler sf)
      (d2: state_dict)
      (d2_extends: squash (state_dict_weaken_prop d1 d2))
: vaction #base_t #len_t #pos_t d2 use_error_handler (S.vaspec_weaken sf d2 d2_extends)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (contents_sl: _)
  (v_sl: _)
  (start_pos: _)
  (extra: _)
{
  let d3 = state_dict_weaken_sub d2 d1;
  with extra2 . rewrite (forevery_state d2 extra2) as (forevery_state (state_dict_prod d1 d3) extra2);
  forevery_state_dict_prod_unfold () _;
  let res = f ctxt errorHandlerFn slBase slLen slPos _ _ start_pos _;
  forevery_state_dict_prod_fold d1 d3 ();
  with extra2' . rewrite (forevery_state (state_dict_prod d1 d3) extra2') as (forevery_state d2 extra2');
  res
}

noextract
inline_for_extraction
fn action_call
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (#d': state_dict)
      (#use_error_handler:bool)
      (#a: Type)
      (#[@@@erasable] sf: S.action_spec d' a)
      (act:action #base_t #len_t #pos_t d' a use_error_handler sf)
      (d: state_dict)
      (#[@@@erasable] f: Ghost.erased ((x: refine_bool_t string d.state_p) -> Tot (option (refine_bool_t string d'.state_p)))) // TODO: change to GTot once we switch to ghost bijections
      (#[@@@erasable] g: Ghost.erased (refine_bool_t string d'.state_p -> Tot (refine_bool_t string d.state_p)))
      ([@@@erasable] sq: squash (state_dict_rename_prop d d' f g))
: action #base_t #len_t #pos_t d a use_error_handler (S.aspec_call sf d f g sq)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (contents_sl: _)
  (v_sl: _)
  (start_pos: _)
  (extra: _)
{
  state_dict_rename_call d d' f g sq _;
  let res = act ctxt errorHandlerFn slBase slLen slPos _ _ start_pos _;
  state_dict_rename_return d d' f g sq _ _;
  res
}

noextract
inline_for_extraction
fn action_deref
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (name: Ghost.erased string)
      (#a:Type0) (x:ref a) (#use_error_handler: bool)
: action #base_t #len_t #pos_t (state_dict_singleton name (pts_to x #1.0R)) a use_error_handler (S.aspec_deref name (pts_to x #1.0R))
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (contents_sl: _)
  (v_sl: _)
  (start_pos: _)
  (extra: _)
{
  forevery_state_dict_singleton_unfold' _ _ _;
  let res = !x;
  forevery_state_dict_singleton_fold name (pts_to x #1.0R) _;
  S.singleton_value_eta name (pts_to x #1.0R) extra;
  res
}

noextract
inline_for_extraction
fn action_assignment
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (name: Ghost.erased string)
      (#a:Type) (x:ref a) (w: a) (#use_error_handler: bool)
: action #base_t #len_t #pos_t (state_dict_singleton name (pts_to x #1.0R)) unit use_error_handler (S.aspec_assignment name (pts_to x #1.0R) w)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (contents_sl: _)
  (v_sl: _)
  (start_pos: _)
  (extra: _)
{
  forevery_state_dict_singleton_unfold' _ _ _;
  x := w;
  forevery_state_dict_singleton_fold name (pts_to x #1.0R) _;
  ()
}

noextract
inline_for_extraction
fn action_deref_map
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t |}
  (#a #b: Type0)
  (decode: a -> Tot b)
  (name: Ghost.erased string)
  (x: ref a)
  (#use_error_handler: bool)
: action #base_t #len_t #pos_t (state_dict_singleton name (pts_to x #1.0R)) b use_error_handler (S.aspec_deref_map decode name (pts_to x #1.0R))
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (contents_sl: _)
  (v_sl: _)
  (start_pos: _)
  (extra: _)
{
  forevery_state_dict_singleton_unfold' _ _ _;
  let value = !x;
  forevery_state_dict_singleton_fold name (pts_to x #1.0R) _;
  S.singleton_value_eta name (pts_to x #1.0R) extra;
  decode value
}

(*
let external_action t l =
  unit -> Stack t (fun _ -> True) (fun h0 _ h1 -> B.modifies l h0 h1)

noextract
inline_for_extraction
let mk_external_action  #_ f #use_error_handler = fun _ _ _ _ _ _ -> f ()
  
let copy_buffer_inv (x:CP.copy_buffer_t)
: slice_inv
= CP.properties x;
  F.on HS.mem #prop (CP.inv x)
let copy_buffer_loc (x:CP.copy_buffer_t)
: eloc
= CP.loc_of x

inline_for_extraction
noextract
let probe_then_validate 
      (#nz:bool)
      (#maybe_zero_offset:bool)
      (#wk: _)
      (#k:parser_kind nz wk)
      (#t:Type)
      (#p:parser k t)
      (#inv:slice_inv)
      (#disj:_)
      (#l:eloc)
      (#ha #allow_reading:bool)
      (#ptr_t:Type0)
      (#use_error_handler:bool)
      (typename:string)
      (fieldname:string)
      (v:validate_with_action_read p inv disj l ha allow_reading use_error_handler)
      (src:ptr_t)
      (as_u64:ptr_t -> PA.pure_external_action U64.t)
      (nullable:bool)
      (dest:CP.copy_buffer_t)
      (init:PA.init_probe_dest_t)
      (prep_dest_sz:U64.t)
      (probe:PA.probe_m unit true maybe_zero_offset use_error_handler)
: action (conj_inv inv (copy_buffer_inv dest))
         (conj_disjointness disj (disjoint (copy_buffer_loc dest) l))
         (eloc_union l (copy_buffer_loc dest)) 
          true
           false
           bool
           use_error_handler
  = fun ctxt errorHandlerFn input input_length pos posf ->
      CP.properties dest;
      let h0 = HST.get () in
      let src64 = as_u64 src () in
      if nullable && src64 = 0uL
      then (
        //nullable pointers are accepted without probing, if they are null
        true
      )
      else (
        let b = PA.run_probe_m (PA.init_and_probe (typename ^ "." ^ fieldname) init probe) typename fieldname "probe" ctxt errorHandlerFn src64 prep_dest_sz dest in
        let h1 = HST.get () in
        modifies_address_liveness_insensitive_unused_in h0 h1;
        if b <> 0uL
        then (
          let result = v ctxt errorHandlerFn (CP.stream_of dest) (CP.stream_len dest) 0uL in
          not (LPE.is_error result)
        )
        else (
          (if use_error_handler
           then begin
             [@inline_let] let eh2 : error_handler = errorHandlerFn in
             eh2 typename fieldname
               LPE.(error_reason_of_result validator_error_probe_failed)
               LPE.(get_validator_error_kind validator_error_probe_failed)
               ctxt input pos
           end
           else error_handler_macro typename fieldname
             LPE.(error_reason_of_result validator_error_probe_failed)
             LPE.(get_validator_error_kind validator_error_probe_failed)
             ctxt input pos);
          false
        )
      )

#pop-options
*)

////////////////////////////////////////////////////////////////////////////////
// Group A combinators: actions
////////////////////////////////////////////////////////////////////////////////

noextract
inline_for_extraction
fn action_return
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
      (#a: Type)
      (x: a)
: action #base_t #len_t #pos_t extra_state a use_error_handler (S.aspec_return x)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (contents_sl: _)
  (v_sl: _)
  (start_pos: _)
  (extra: _)
{
  x
}

noextract
inline_for_extraction
fn action_return_true
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
: action #base_t #len_t #pos_t extra_state bool use_error_handler (S.aspec_return true)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (contents_sl: _)
  (v_sl: _)
  (start_pos: _)
  (extra: _)
{
  true
}

noextract
inline_for_extraction
fn action_abort
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
: action #base_t #len_t #pos_t extra_state bool use_error_handler (S.aspec_return false)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (contents_sl: _)
  (v_sl: _)
  (start_pos: _)
  (extra: _)
{
  false
}

noextract
inline_for_extraction
fn action_seq
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
      (#a: Type)
      (#[@@@erasable] sf: S.action_spec extra_state a)
      (f:action #base_t #len_t #pos_t extra_state a use_error_handler sf)
      (#b: Type)
      (#[@@@erasable] sg: S.action_spec extra_state b)
      (g:action #base_t #len_t #pos_t extra_state b use_error_handler sg)
: action #base_t #len_t #pos_t extra_state b use_error_handler (S.aspec_seq sf sg)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (contents_sl: _)
  (v_sl: _)
  (start_pos: _)
  (extra: _)
{
  let ignored = f ctxt errorHandlerFn slBase slLen slPos _ _ start_pos _;
  g ctxt errorHandlerFn slBase slLen slPos _ _ start_pos _
}

noextract
inline_for_extraction
fn action_ite
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
      (#a: Type)
      (guard: bool)
      (#[@@@erasable] st: squash (guard == true) -> S.action_spec extra_state a)
      (then_:(x_: squash (guard == true) -> action #base_t #len_t #pos_t extra_state a use_error_handler (st x_)))
      (#[@@@erasable] se: squash (guard == false) -> S.action_spec extra_state a)
      (else_:(x_: squash (guard == false) -> action #base_t #len_t #pos_t extra_state a use_error_handler (se x_)))
: action #base_t #len_t #pos_t extra_state a use_error_handler (S.aspec_ite guard st se)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (contents_sl: _)
  (v_sl: _)
  (start_pos: _)
  (extra: _)
{
  if (guard) {
    then_ () ctxt errorHandlerFn slBase slLen slPos _ _ start_pos _
  } else {
    else_ () ctxt errorHandlerFn slBase slLen slPos _ _ start_pos _
  }
}

////////////////////////////////////////////////////////////////////////////////
// Group A combinators: validators
////////////////////////////////////////////////////////////////////////////////

inline_for_extraction noextract
fn validate_with_comment_no_read
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (c: string)
      (#nz:bool)
      (#wk: _)
      (#k:parser_kind nz wk)
      (#[@@@erasable] t:Type)
      (#[@@@erasable] p:parser k t)
      (#[@@@erasable] extra_state: state_dict)
      (#has_action:bool)
      (#use_error_handler:bool)
      (#[@@@erasable] s: S.vspec extra_state)
      (v:validate_with_action_no_read #base_t #len_t #pos_t p extra_state has_action use_error_handler s)
: validate_with_action_no_read #base_t #len_t #pos_t p extra_state has_action use_error_handler (s)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (pos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
  (v_pos: _)
{
  Comment.comment c;
  v ctxt errorHandlerFn slBase slLen slPos pos extra contents_sl v_sl v_pos
}

inline_for_extraction noextract
fn validate_with_comment
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (c: string)
      (#nz:bool)
      (#wk: _)
      (#k:parser_kind nz wk)
      (#[@@@erasable] t:Type)
      (#[@@@erasable] p:parser k t)
      (#[@@@erasable] extra_state: state_dict)
      (#has_action:bool)
      (#use_error_handler:bool)
      (#[@@@erasable] s: S.vspec extra_state)
      (v:validate_with_action_read #base_t #len_t #pos_t p extra_state has_action use_error_handler s)
: validate_with_action_read #base_t #len_t #pos_t p extra_state has_action use_error_handler (s)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  Comment.comment c;
  v ctxt errorHandlerFn slBase slLen slPos extra contents_sl v_sl
}

inline_for_extraction noextract
fn validate_unit
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
: validate_with_action_read #base_t #len_t #pos_t parse_unit extra_state false use_error_handler (S.vspec_of_parser parse_unit)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  validator_success
}

inline_for_extraction noextract
fn validate_unit_refinement
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (f: unit -> bool)
      (cf: string)
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
: validate_with_action_read #base_t #len_t #pos_t (parse_filter parse_unit f) extra_state false use_error_handler (S.vspec_of_parser (parse_filter parse_unit f))
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  LowParse.Spec.Combinators.parse_filter_eq parse_unit f v_sl;
  Comment.comment cf;
  if (f ()) {
    validator_success
  } else {
    validator_error_constraint_failed
  }
}

#push-options "--z3rlimit 32"

inline_for_extraction noextract
fn validate_dep_pair
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (name1: string)
      (#nz1:_)
      (#k1:parser_kind nz1 WeakKindStrongPrefix)
      (#t1:Type)
      (#[@@@erasable] p1:parser k1 t1)
      (#[@@@erasable] extra_state: state_dict)
      (#has_action1:bool)
      (#use_error_handler:bool)
      (#[@@@erasable] s1: S.vspec extra_state)
      (v1:validate_with_action_no_read #base_t #len_t #pos_t p1 extra_state has_action1 use_error_handler s1)
      (r1: leaf_reader #base_t #len_t #pos_t p1)
      (#nz2:_)
      (#wk2: _)
      (#k2:parser_kind nz2 wk2)
      (#[@@@erasable] t2:t1 -> Type)
      (#[@@@erasable] p2:(x:t1 -> parser k2 (t2 x)))
      (#has_action2:bool)
      (#[@@@erasable] s2: t1 -> S.vspec extra_state)
      (v2:(x: t1 -> validate_with_action_read #base_t #len_t #pos_t (p2 x) extra_state has_action2 use_error_handler (s2 x)))
  : validate_with_action_read
      #base_t #len_t #pos_t
      (p1 `parse_dep_pair` p2)
      extra_state
      (has_action1 || has_action2)
      use_error_handler (S.vspec_dep_pair p1 s1 s2)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  LowParse.Spec.Combinators.parse_dtuple2_eq p1 p2 v_sl;
  let mut [@@@rename_let ("offsetIn" ^ pascal_case name1)] pos = inst.scan_zero;
  let [@@@rename_let ("resultAfter" ^ pascal_case name1)] resKey = v1 ctxt errorHandlerFn slBase slLen slPos pos _ _ _ _;
  if (resKey <> validator_success) {
    resKey
  } else {
    let [@@@rename_let ("" ^ camel_case name1)] valKey = r1 name1 slBase slLen slPos _ _;
    v2 valKey ctxt errorHandlerFn slBase slLen slPos _ _ _;
  }
}

inline_for_extraction noextract
fn validate_dep_pair_with_action
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
      (#nz1:_)
      (#k1:parser_kind nz1 WeakKindStrongPrefix)
      (#t1:Type)
      (#[@@@erasable] p1:parser k1 t1)
      (#[@@@erasable] extra_state: state_dict)
      (#has_action1:bool)
      (#use_error_handler:bool)
      (#[@@@erasable] s1: S.vspec extra_state)
      (v1:validate_with_action_no_read #base_t #len_t #pos_t p1 extra_state has_action1 use_error_handler s1)
      (r1: leaf_reader #base_t #len_t #pos_t p1)
      (#[@@@erasable] sa: t1 -> S.action_spec extra_state bool)
      (a:(x_: t1 -> action #base_t #len_t #pos_t extra_state bool use_error_handler (sa x_)))
      (#nz2:_)
      (#wk2: _)
      (#k2:parser_kind nz2 wk2)
      (#[@@@erasable] t2:t1 -> Type)
      (#[@@@erasable] p2:(x:t1 -> parser k2 (t2 x)))
      (#has_action2:bool)
      (#[@@@erasable] s2: t1 -> S.vspec extra_state)
      (v2:(x: t1 -> validate_with_action_read #base_t #len_t #pos_t (p2 x) extra_state has_action2 use_error_handler (s2 x)))
  : validate_with_action_read
      #base_t #len_t #pos_t
      (p1 `parse_dep_pair` p2)
      extra_state
      true
      use_error_handler (S.vspec_dep_pair_with_action p1 s1 sa s2)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  LowParse.Spec.Combinators.parse_dtuple2_eq p1 p2 v_sl;
  let field_start = I.get_position slBase slLen slPos contents_sl v_sl;
  let mut [@@@rename_let "scanOffset"] pos = inst.scan_zero;
  let resKey = v1 ctxt errorHandlerFn slBase slLen slPos pos _ _ _ _;
  if (resKey <> validator_success) {
    resKey
  } else {
    let valKey = r1 "" slBase slLen slPos _ _;
    let res_action = a valKey ctxt errorHandlerFn slBase slLen slPos _ _ (inst.position_to_u64 field_start) _;
    if (not res_action) {
      validator_error_action_failed
    } else {
      v2 valKey ctxt errorHandlerFn slBase slLen slPos _ _ _;
    }
  }
}

inline_for_extraction noextract
fn validate_dep_pair_with_refinement'
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (name1: string)
      (#nz1:_)
      (#k1:parser_kind nz1 WeakKindStrongPrefix)
      (#t1:Type)
      (#[@@@erasable] p1:parser k1 t1)
      (#[@@@erasable] extra_state: state_dict)
      (#has_action1:bool)
      (#use_error_handler:bool)
      (#[@@@erasable] s1: S.vspec extra_state)
      (v1:validate_with_action_no_read #base_t #len_t #pos_t p1 extra_state has_action1 use_error_handler s1)
      (r1: leaf_reader #base_t #len_t #pos_t p1)
      (f: t1 -> bool)
      (err: t1 -> constraint_error_code)
      (#nz2:_)
      (#wk2: _)
      (#k2:parser_kind nz2 wk2)
      (#[@@@erasable] t2:refine _ f -> Type)
      (#[@@@erasable] p2:(x:refine _ f -> parser k2 (t2 x)))
      (#has_action2:bool)
      (#[@@@erasable] s2: refine _ f -> S.vspec extra_state)
      (v2:(x: refine _ f -> validate_with_action_read #base_t #len_t #pos_t (p2 x) extra_state has_action2 use_error_handler (s2 x)))
  : validate_with_action_read
      #base_t #len_t #pos_t
      ((p1 `parse_filter` f) `parse_dep_pair` p2)
      extra_state
      (has_action1 || has_action2)
      use_error_handler (S.vspec_dep_pair_with_refinement_slow p1 s1 f None s2)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  LowParse.Spec.Combinators.parse_dtuple2_eq (parse_filter p1 f) p2 v_sl;
  LowParse.Spec.Combinators.parse_filter_eq p1 f v_sl;
  let mut [@@@rename_let ("offsetIn" ^ pascal_case name1)] pos = inst.scan_zero;
  let [@@@rename_let ("resultAfter" ^ pascal_case name1)] resKey = v1 ctxt errorHandlerFn slBase slLen slPos pos _ _ _ _;
  if (resKey <> validator_success) {
    resKey
  } else {
    let [@@@rename_let ("" ^ camel_case name1)] valKey = r1 name1 slBase slLen slPos _ _;
    let [@@@rename_let (camel_case name1 ^ "ConstraintIsOk")] ok = f valKey;
    if (not ok) {
      err valKey
    } else {
      v2 valKey ctxt errorHandlerFn slBase slLen slPos _ _ _;
    }
  }
}

(* As above: a total zero-consuming [p1] makes [v1] redundant. *)
inline_for_extraction noextract
fn validate_dep_pair_with_refinement_total_zero_parser'
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (name1: string)
      (#nz1:_)
      (#k1:parser_kind nz1 WeakKindStrongPrefix)
      (#t1:Type)
      (#[@@@erasable] p1:parser k1 t1)
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
      (r1: leaf_reader #base_t #len_t #pos_t p1)
      ([@@@erasable] u: squash (
        k1.LP.parser_kind_high == Some 0 /\
        k1.LP.parser_kind_metadata == Some LP.ParserKindMetadataTotal
      ))
      (f: t1 -> bool)
      (err: t1 -> constraint_error_code)
      (#nz2:_)
      (#wk2: _)
      (#k2:parser_kind nz2 wk2)
      (#[@@@erasable] t2:refine _ f -> Type)
      (#[@@@erasable] p2:(x:refine _ f -> parser k2 (t2 x)))
      (#has_action2:bool)
      (has_action1: bool)
      (#[@@@erasable] s2: refine _ f -> S.vspec extra_state)
      (v2:(x: refine _ f -> validate_with_action_read #base_t #len_t #pos_t (p2 x) extra_state has_action2 use_error_handler (s2 x)))
  : validate_with_action_read
      #base_t #len_t #pos_t
      ((p1 `parse_filter` f) `parse_dep_pair` p2)
      extra_state
      (has_action1 || has_action2)
      use_error_handler (S.vspec_dep_pair_with_refinement_total_zero p1 f None s2)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  LowParse.Spec.Combinators.parse_dtuple2_eq (parse_filter p1 f) p2 v_sl;
  LowParse.Spec.Combinators.parse_filter_eq p1 f v_sl;
  LP.parser_kind_prop_equiv k1 p1;
  Comment.comment (normalize_term ("Validating field " ^ name1));
  let [@@@rename_let ("" ^ camel_case name1)] valKey = r1 name1 slBase slLen slPos _ _;
  let [@@@rename_let (camel_case name1 ^ "ConstraintIsOk")] ok = f valKey;
  if (not ok) {
    err valKey
  } else {
    v2 valKey ctxt errorHandlerFn slBase slLen slPos _ _ _;
  }
}

(* As above, when [p1] is constant-size, total and action-free: check
   that enough bytes remain, then read the value directly, without running
   [v1] (which would need a scan offset). *)
inline_for_extraction noextract
fn validate_dep_pair_with_refinement_total_constant_size'
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
      (name1: string)
      (c1: option string)
      (#nz1:_)
      (#k1:parser_kind nz1 WeakKindStrongPrefix)
      (#t1:Type)
      (#[@@@erasable] p1:parser k1 t1)
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
      (#[@@@erasable] s1: S.vspec extra_state)
      (r1: leaf_reader #base_t #len_t #pos_t p1)
      (sz: SZ.t)
      ([@@@erasable] u: squash (
        k1.LP.parser_kind_high == Some k1.LP.parser_kind_low /\
        k1.LP.parser_kind_low == SZ.v sz /\
        k1.LP.parser_kind_metadata == Some LP.ParserKindMetadataTotal /\
        (forall (i: S.vinput) (x: forevery_values extra_state) .
          Seq.length i.S.rest <= Seq.length i.S.contents ==>
          s1 i x == S.vspec_of_parser p1 i x)
      ))
      (f: t1 -> bool)
      (err: t1 -> constraint_error_code)
      (#nz2:_)
      (#wk2: _)
      (#k2:parser_kind nz2 wk2)
      (#[@@@erasable] t2:refine _ f -> Type)
      (#[@@@erasable] p2:(x:refine _ f -> parser k2 (t2 x)))
      (#has_action2:bool)
      (has_action1: bool)
      (#[@@@erasable] s2: refine _ f -> S.vspec extra_state)
      (v2:(x: refine _ f -> validate_with_action_read #base_t #len_t #pos_t (p2 x) extra_state has_action2 use_error_handler (s2 x)))
  : validate_with_action_read
      #base_t #len_t #pos_t
      ((p1 `parse_filter` f) `parse_dep_pair` p2)
      extra_state
      (has_action1 || has_action2)
      use_error_handler (S.vspec_dep_pair_with_refinement_slow p1 s1 f None s2)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  LowParse.Spec.Combinators.parse_dtuple2_eq (parse_filter p1 f) p2 v_sl;
  LowParse.Spec.Combinators.parse_filter_eq p1 f v_sl;
  LP.parser_kind_prop_equiv k1 p1;
  I.pts_to_is_suffix_of slBase slLen slPos contents_sl v_sl;
  comment_opt c1;
  let [@@@rename_let ("hasBytesFor" ^ pascal_case name1)] hasBytes = I.has name1 slBase slLen slPos sz contents_sl v_sl;
  if (not hasBytes) {
    seq_is_suffix_of_refl (Ghost.reveal v_sl);
    validator_error_not_enough_data
  } else {
    let [@@@rename_let ("" ^ camel_case name1)] valKey = r1 name1 slBase slLen slPos _ _;
    let [@@@rename_let (camel_case name1 ^ "ConstraintIsOk")] ok = f valKey;
    if (not ok) {
      err valKey
    } else {
      v2 valKey ctxt errorHandlerFn slBase slLen slPos _ _ _;
    }
  }
}

inline_for_extraction noextract
let validate_dep_pair_with_refinement
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
      (p1_is_constant_size_without_actions: bool)
      (name1: string)
      (#nz1:_)
      (#k1:parser_kind nz1 WeakKindStrongPrefix)
      (#t1:Type)
      (#[@@@erasable] p1:parser k1 t1)
      (#[@@@erasable] extra_state: state_dict)
      (#has_action1:bool)
      (#use_error_handler:bool)
      (#[@@@erasable] s1: S.vspec extra_state)
      (v1:validate_with_action_no_read #base_t #len_t #pos_t p1 extra_state has_action1 use_error_handler s1)
      (r1: leaf_reader #base_t #len_t #pos_t p1)
      (c1: option string)
      ([@@@erasable] u1: squash (p1_is_constant_size_without_actions ==>
        (forall (i: S.vinput) (x: forevery_values extra_state) .
          Seq.length i.S.rest <= Seq.length i.S.contents ==>
          s1 i x == S.vspec_of_parser p1 i x)))
      (f: t1 -> bool)
      (err: t1 -> constraint_error_code)
      (#nz2:_)
      (#wk2: _)
      (#k2:parser_kind nz2 wk2)
      (#[@@@erasable] t2:refine _ f -> Type)
      (#[@@@erasable] p2:(x:refine _ f -> parser k2 (t2 x)))
      (#has_action2:bool)
      (#[@@@erasable] s2: refine _ f -> S.vspec extra_state)
      (v2:(x: refine _ f -> validate_with_action_read #base_t #len_t #pos_t (p2 x) extra_state has_action2 use_error_handler (s2 x)))
  : validate_with_action_read
      #base_t #len_t #pos_t
      ((p1 `parse_filter` f) `parse_dep_pair` p2)
      extra_state
      (has_action1 || has_action2)
      use_error_handler (S.vspec_dep_pair_with_refinement_gen p1_is_constant_size_without_actions p1 s1 f None s2)
= if
    (p1_is_constant_size_without_actions &&
     (k1.LP.parser_kind_high = Some 0) &&
     (k1.LP.parser_kind_metadata = Some LP.ParserKindMetadataTotal))
  then
    validate_dep_pair_with_refinement_total_zero_parser' name1 r1 () f err has_action1 v2
  else if
    (p1_is_constant_size_without_actions &&
     (k1.LP.parser_kind_high = Some k1.LP.parser_kind_low) &&
     (k1.LP.parser_kind_metadata = Some LP.ParserKindMetadataTotal) &&
     (k1.LP.parser_kind_low < 4294967296))
  then
    validate_dep_pair_with_refinement_total_constant_size' name1 c1 #_ #_ #_ #_ #_ #_ #s1 r1
      (SZ.uint32_to_sizet (FStar.UInt32.uint_to_t k1.LP.parser_kind_low)) () f err has_action1 v2
  else
    validate_dep_pair_with_refinement' name1 v1 r1 f err v2

(* As [validate_dep_pair_with_refinement_total_constant_size'], reading with
   [r1] from the given current position [p0]. *)
inline_for_extraction noextract
fn validate_dep_pair_with_refinement_total_constant_size_from
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
      (name1: string)
      (c1: option string)
      (#nz1:_)
      (#k1:parser_kind nz1 WeakKindStrongPrefix)
      (#t1:Type)
      (#[@@@erasable] p1:parser k1 t1)
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
      (#[@@@erasable] s1: S.vspec extra_state)
      (r1: P.reader p1)
      (sz: SZ.t)
      ([@@@erasable] u: squash (
        k1.LP.parser_kind_high == Some k1.LP.parser_kind_low /\
        k1.LP.parser_kind_low == SZ.v sz /\
        k1.LP.parser_kind_metadata == Some LP.ParserKindMetadataTotal /\
        (forall (i: S.vinput) (x: forevery_values extra_state) .
          Seq.length i.S.rest <= Seq.length i.S.contents ==>
          s1 i x == S.vspec_of_parser p1 i x)
      ))
      (f: t1 -> bool)
      (err: t1 -> constraint_error_code)
      (#nz2:_)
      (#wk2: _)
      (#k2:parser_kind nz2 wk2)
      (#[@@@erasable] t2:refine _ f -> Type)
      (#[@@@erasable] p2:(x:refine _ f -> parser k2 (t2 x)))
      (#has_action2:bool)
      (has_action1: bool)
      (#[@@@erasable] s2: refine _ f -> S.vspec extra_state)
      (v2:(x: refine _ f -> validate_with_action_read #base_t #len_t #pos_t (p2 x) extra_state has_action2 use_error_handler (s2 x)))
  : validate_with_action_read_from
      #base_t #len_t #pos_t
      ((p1 `parse_filter` f) `parse_dep_pair` p2)
      extra_state
      (has_action1 || has_action2)
      use_error_handler (S.vspec_dep_pair_with_refinement_slow p1 s1 f None s2)
=
  (p0: _)
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  LowParse.Spec.Combinators.parse_dtuple2_eq (parse_filter p1 f) p2 v_sl;
  LowParse.Spec.Combinators.parse_filter_eq p1 f v_sl;
  LP.parser_kind_prop_equiv k1 p1;
  I.pts_to_is_suffix_of slBase slLen slPos contents_sl v_sl;
  comment_opt c1;
  let [@@@rename_let ("hasBytesFor" ^ pascal_case name1)] hasBytes = I.has_from name1 slBase slLen slPos p0 sz contents_sl v_sl;
  if (not hasBytes) {
    seq_is_suffix_of_refl (Ghost.reveal v_sl);
    validator_error_not_enough_data
  } else {
    let [@@@rename_let ("" ^ camel_case name1)] valKey = I.read_from name1 t1 k1 p1 r1 slBase slLen slPos p0 sz contents_sl v_sl;
    let [@@@rename_let (camel_case name1 ^ "ConstraintIsOk")] ok = f valKey;
    if (not ok) {
      err valKey
    } else {
      v2 valKey ctxt errorHandlerFn slBase slLen slPos _ _ _;
    }
  }
}

inline_for_extraction noextract
let validate_dep_pair_with_refinement_with_error_handler
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
  (error_handler_macro: error_handler #base_t #len_t #pos_t)
      (typename: string)
      (fieldname: string)
      (p1_is_constant_size_without_actions: bool)
      (name1: string)
      (#nz1:_)
      (#k1:parser_kind nz1 WeakKindStrongPrefix)
      (#t1:Type)
      (#[@@@erasable] p1:parser k1 t1)
      (#[@@@erasable] extra_state: state_dict)
      (#has_action1:bool)
      (#use_error_handler:bool)
      (#[@@@erasable] s1: S.vspec extra_state)
      (v1:validate_with_action_no_read #base_t #len_t #pos_t p1 extra_state has_action1 use_error_handler s1)
      (r1: leaf_reader #base_t #len_t #pos_t p1)
      (rr1: option (P.reader p1))
      (c1: option string)
      ([@@@erasable] u1: squash (p1_is_constant_size_without_actions ==>
        (forall (i: S.vinput) (x: forevery_values extra_state) .
          Seq.length i.S.rest <= Seq.length i.S.contents ==>
          s1 i x == S.vspec_of_parser p1 i x)))
      (f: t1 -> bool)
      (err: t1 -> constraint_error_code)
      (#nz2:_)
      (#wk2: _)
      (#k2:parser_kind nz2 wk2)
      (#[@@@erasable] t2:refine _ f -> Type)
      (#[@@@erasable] p2:(x:refine _ f -> parser k2 (t2 x)))
      (#has_action2:bool)
      (#[@@@erasable] s2: refine _ f -> S.vspec extra_state)
      (v2:(x: refine _ f -> validate_with_action_read #base_t #len_t #pos_t (p2 x) extra_state has_action2 use_error_handler (s2 x)))
  : validate_with_action_read
      #base_t #len_t #pos_t
      ((p1 `parse_filter` f) `parse_dep_pair` p2)
      extra_state
      (has_action1 || has_action2)
      use_error_handler (S.vspec_dep_pair_with_refinement_gen p1_is_constant_size_without_actions p1 s1 f None s2)
= match rr1 with
  | Some rr1 ->
    if
      (p1_is_constant_size_without_actions &&
       (k1.LP.parser_kind_high = Some k1.LP.parser_kind_low) &&
       (k1.LP.parser_kind_low > 0) &&
       (k1.LP.parser_kind_metadata = Some LP.ParserKindMetadataTotal) &&
       (k1.LP.parser_kind_low < 4294967296))
    then
      validate_with_error_handler_from error_handler_macro typename fieldname
        (validate_dep_pair_with_refinement_total_constant_size_from name1 c1 #_ #_ #_ #_ #_ #_ #s1 rr1
          (SZ.uint32_to_sizet (FStar.UInt32.uint_to_t k1.LP.parser_kind_low)) () f err has_action1 v2)
    else
      validate_with_error_handler error_handler_macro typename fieldname
        (validate_dep_pair_with_refinement p1_is_constant_size_without_actions name1 v1 r1 c1 u1 f err v2)
  | None ->
    validate_with_error_handler error_handler_macro typename fieldname
      (validate_dep_pair_with_refinement p1_is_constant_size_without_actions name1 v1 r1 c1 u1 f err v2)

inline_for_extraction noextract
fn validate_with_dep_action
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
      (name: string)
      (#nz:_)
      (#k:parser_kind nz WeakKindStrongPrefix)
      (#t:Type)
      (#[@@@erasable] p:parser k t)
      (#[@@@erasable] extra_state: state_dict)
      (#has_action:bool)
      (#use_error_handler:bool)
      (#[@@@erasable] s: S.vspec extra_state)
      (v:validate_with_action_no_read #base_t #len_t #pos_t p extra_state has_action use_error_handler s)
      (r:leaf_reader #base_t #len_t #pos_t p)
      (#[@@@erasable] sa: t -> S.action_spec extra_state bool)
      (a:(x_: t -> action #base_t #len_t #pos_t extra_state bool use_error_handler (sa x_)))
  : validate_with_action_read #base_t #len_t #pos_t p extra_state true use_error_handler (S.vspec_with_dep_action p s sa)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  let [@@@rename_let ("fieldStart" ^ pascal_case name)] field_start = I.get_position slBase slLen slPos contents_sl v_sl;
  let mut [@@@rename_let ("offsetIn" ^ pascal_case name)] pos = inst.scan_zero;
  let [@@@rename_let ("resultAfter" ^ pascal_case name)] res = v ctxt errorHandlerFn slBase slLen slPos pos _ _ _ _;
  if (res = validator_success) {
    let [@@@rename_let ("" ^ camel_case name)] field_value = r name slBase slLen slPos _ _;
    let [@@@rename_let ("actionSuccess" ^ pascal_case name)] action_result = a field_value ctxt errorHandlerFn slBase slLen slPos _ _ (inst.position_to_u64 field_start) _;
    if (action_result) {
      validator_success
    } else {
      validator_error_action_failed
    }
  } else {
    res
  }
}

inline_for_extraction noextract
fn validate_with_dep_vaction
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
      (name: string)
      (#nz:_)
      (#k:parser_kind nz WeakKindStrongPrefix)
      (#t:Type)
      (#[@@@erasable] p:parser k t)
      (#[@@@erasable] extra_state: state_dict)
      (#has_action:bool)
      (#use_error_handler:bool)
      (#[@@@erasable] s: S.vspec extra_state)
      (v:validate_with_action_no_read #base_t #len_t #pos_t p extra_state has_action use_error_handler s)
      (r:leaf_reader #base_t #len_t #pos_t p)
      (#[@@@erasable] sa: t -> S.vaction_spec extra_state)
      (a:(x_: t -> vaction #base_t #len_t #pos_t extra_state use_error_handler (sa x_)))
  : validate_with_action_read #base_t #len_t #pos_t p extra_state true use_error_handler (S.vspec_with_dep_vaction p s sa)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  let [@@@rename_let ("fieldStart" ^ pascal_case name)] field_start = I.get_position slBase slLen slPos contents_sl v_sl;
  let mut [@@@rename_let ("offsetIn" ^ pascal_case name)] pos = inst.scan_zero;
  let [@@@rename_let ("resultAfter" ^ pascal_case name)] res = v ctxt errorHandlerFn slBase slLen slPos pos _ _ _ _;
  if (res = validator_success) {
    let [@@@rename_let ("" ^ camel_case name)] field_value = r name slBase slLen slPos _ _;
    let [@@@rename_let ("actionSuccess" ^ pascal_case name)] action_result = a field_value ctxt errorHandlerFn slBase slLen slPos _ _ (inst.position_to_u64 field_start) _;
    if (action_result) {
      validator_success
    } else {
      validator_error_action_failed
    }
  } else {
    res
  }
}

#pop-options

////////////////////////////////////////////////////////////////////////////////
// Group A combinators: leaf validators and readers
////////////////////////////////////////////////////////////////////////////////

module LPP = LowParse.PulseParse.Base

inline_for_extraction noextract
fn validate_total_constant_size_no_read
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
      (name: string)
      (#nz:bool)
      (#wk: _)
      (#k:parser_kind nz wk)
      (#[@@@erasable] t:Type0)
      ([@@@erasable] p:parser k t)
      (sz: SZ.t)
      ([@@@erasable] u: squash (
        k.LP.parser_kind_high == Some k.LP.parser_kind_low /\
        k.LP.parser_kind_low == SZ.v sz /\
        k.LP.parser_kind_metadata == Some LP.ParserKindMetadataTotal
      ))
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
: validate_with_action_no_read #base_t #len_t #pos_t p extra_state false use_error_handler (S.vspec_of_parser p)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (pos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
  (v_pos: _)
{
  LP.parser_kind_prop_equiv k p;
  let [@@@rename_let ("offsetBefore" ^ pascal_case name)] p0 = !pos;
  let [@@@rename_let ("hasBytesFor" ^ pascal_case name)] hasBytes = I.has_at name slBase slLen slPos p0 sz contents_sl v_sl;
  if (hasBytes) {
    pos := inst.scan_add p0 sz;
    validator_success
  } else {
    validator_error_not_enough_data
  }
}

inline_for_extraction noextract
fn lift_reader
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
      (#nz:bool)
      (#k:parser_kind nz WeakKindStrongPrefix)
      (#[@@@erasable] t:Type0)
      ([@@@erasable] p:parser k t)
      (r: P.reader p)
      (sz: SZ.t)
      ([@@@erasable] u: squash (
        k.LP.parser_kind_high == Some k.LP.parser_kind_low /\
        k.LP.parser_kind_low == SZ.v sz
      ))
: leaf_reader #base_t #len_t #pos_t p
=
  (name: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (contents_sl: _)
  (v_sl: _)
{
  LP.parser_kind_prop_equiv k p;
  I.read name t k p r slBase slLen slPos sz contents_sl v_sl
}

inline_for_extraction noextract
let validate____UINT8
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
  (name: string)
  (#[@@@erasable] extra_state: state_dict)
  (#use_error_handler:bool)
: validate_with_action_no_read #base_t #len_t #pos_t parse____UINT8 extra_state false use_error_handler (S.vspec_of_parser parse____UINT8)
= validate_with_comment_no_read
    "Checking that we have enough space for a UINT8, i.e., 1 byte"
    (validate_total_constant_size_no_read name parse____UINT8 1sz ())

inline_for_extraction noextract
let read____UINT8
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
: leaf_reader #base_t #len_t #pos_t parse____UINT8
= lift_reader parse____UINT8 P.read____UINT8 1sz ()

inline_for_extraction noextract
let validate____UINT8BE
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
  (name: string)
  (#[@@@erasable] extra_state: state_dict)
  (#use_error_handler:bool)
: validate_with_action_no_read #base_t #len_t #pos_t parse____UINT8BE extra_state false use_error_handler (S.vspec_of_parser parse____UINT8BE)
= validate_with_comment_no_read
    "Checking that we have enough space for a UINT8BE, i.e., 1 byte"
    (validate_total_constant_size_no_read name parse____UINT8BE 1sz ())

inline_for_extraction noextract
let read____UINT8BE
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
: leaf_reader #base_t #len_t #pos_t parse____UINT8BE
= lift_reader parse____UINT8BE P.read____UINT8BE 1sz ()

inline_for_extraction noextract
let validate____UINT16BE
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
  (name: string)
  (#[@@@erasable] extra_state: state_dict)
  (#use_error_handler:bool)
: validate_with_action_no_read #base_t #len_t #pos_t parse____UINT16BE extra_state false use_error_handler (S.vspec_of_parser parse____UINT16BE)
= validate_with_comment_no_read
    "Checking that we have enough space for a UINT16BE, i.e., 2 bytes"
    (validate_total_constant_size_no_read name parse____UINT16BE 2sz ())

inline_for_extraction noextract
let read____UINT16BE
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
: leaf_reader #base_t #len_t #pos_t parse____UINT16BE
= lift_reader parse____UINT16BE P.read____UINT16BE 2sz ()

inline_for_extraction noextract
let validate____UINT32BE
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
  (name: string)
  (#[@@@erasable] extra_state: state_dict)
  (#use_error_handler:bool)
: validate_with_action_no_read #base_t #len_t #pos_t parse____UINT32BE extra_state false use_error_handler (S.vspec_of_parser parse____UINT32BE)
= validate_with_comment_no_read
    "Checking that we have enough space for a UINT32BE, i.e., 4 bytes"
    (validate_total_constant_size_no_read name parse____UINT32BE 4sz ())

inline_for_extraction noextract
let read____UINT32BE
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
: leaf_reader #base_t #len_t #pos_t parse____UINT32BE
= lift_reader parse____UINT32BE P.read____UINT32BE 4sz ()

inline_for_extraction noextract
let validate____UINT64BE
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
  (name: string)
  (#[@@@erasable] extra_state: state_dict)
  (#use_error_handler:bool)
: validate_with_action_no_read #base_t #len_t #pos_t parse____UINT64BE extra_state false use_error_handler (S.vspec_of_parser parse____UINT64BE)
= validate_with_comment_no_read
    "Checking that we have enough space for a UINT64BE, i.e., 8 bytes"
    (validate_total_constant_size_no_read name parse____UINT64BE 8sz ())

inline_for_extraction noextract
let read____UINT64BE
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
: leaf_reader #base_t #len_t #pos_t parse____UINT64BE
= lift_reader parse____UINT64BE P.read____UINT64BE 8sz ()

inline_for_extraction noextract
let validate____UINT16
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
  (name: string)
  (#[@@@erasable] extra_state: state_dict)
  (#use_error_handler:bool)
: validate_with_action_no_read #base_t #len_t #pos_t parse____UINT16 extra_state false use_error_handler (S.vspec_of_parser parse____UINT16)
= validate_with_comment_no_read
    "Checking that we have enough space for a UINT16, i.e., 2 bytes"
    (validate_total_constant_size_no_read name parse____UINT16 2sz ())

inline_for_extraction noextract
let read____UINT16
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
: leaf_reader #base_t #len_t #pos_t parse____UINT16
= lift_reader parse____UINT16 P.read____UINT16 2sz ()

inline_for_extraction noextract
let validate____UINT32
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
  (name: string)
  (#[@@@erasable] extra_state: state_dict)
  (#use_error_handler:bool)
: validate_with_action_no_read #base_t #len_t #pos_t parse____UINT32 extra_state false use_error_handler (S.vspec_of_parser parse____UINT32)
= validate_with_comment_no_read
    "Checking that we have enough space for a UINT32, i.e., 4 bytes"
    (validate_total_constant_size_no_read name parse____UINT32 4sz ())

inline_for_extraction noextract
let read____UINT32
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
: leaf_reader #base_t #len_t #pos_t parse____UINT32
= lift_reader parse____UINT32 P.read____UINT32 4sz ()

inline_for_extraction noextract
let validate____UINT64
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
  (name: string)
  (#[@@@erasable] extra_state: state_dict)
  (#use_error_handler:bool)
: validate_with_action_no_read #base_t #len_t #pos_t parse____UINT64 extra_state false use_error_handler (S.vspec_of_parser parse____UINT64)
= validate_with_comment_no_read
    "Checking that we have enough space for a UINT64, i.e., 8 bytes"
    (validate_total_constant_size_no_read name parse____UINT64 8sz ())

inline_for_extraction noextract
let read____UINT64
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
: leaf_reader #base_t #len_t #pos_t parse____UINT64
= lift_reader parse____UINT64 P.read____UINT64 8sz ()

inline_for_extraction noextract
fn read_unit
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
: leaf_reader #base_t #len_t #pos_t (parse_ret ())
=
  (name: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (contents_sl: _)
  (v_sl: _)
{
  Seq.lemma_eq_elim (Seq.slice (Ghost.reveal v_sl) 0 (Seq.length v_sl)) (Ghost.reveal v_sl);
  ()
}

inline_for_extraction noextract
fn validate_all_bytes
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
  (#[@@@erasable] extra_state: state_dict)
  (#use_error_handler:bool)
: validate_with_action_read #base_t #len_t #pos_t parse_all_bytes extra_state false use_error_handler (S.vspec_of_parser parse_all_bytes)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  I.empty slBase slLen slPos contents_sl v_sl;
  seq_empty_is_suffix_of v_sl;
  Seq.lemma_eq_elim (Seq.slice (Ghost.reveal v_sl) (Seq.length v_sl) (Seq.length v_sl)) (Seq.empty #LP.byte);
  validator_success
}

////////////////////////////////////////////////////////////////////////////////
// Group B: turning a non-consuming (`no_read`) validator into a consuming one
////////////////////////////////////////////////////////////////////////////////

let seq_slice_is_suffix_of
  (v: Seq.seq LP.byte) (i: nat)
: Lemma
  (requires (i <= Seq.length v))
  (ensures (Seq.slice v i (Seq.length v) `I.seq_is_suffix_of` v))
= Seq.lemma_eq_elim
    (Seq.slice v (Seq.length v - (Seq.length v - i)) (Seq.length v))
    (Seq.slice v i (Seq.length v))

inline_for_extraction noextract
fn validate_drop
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
      (#nz:bool)
      (#wk: _)
      (#k:parser_kind nz wk)
      (#[@@@erasable] t:Type)
      (#[@@@erasable] p:parser k t)
      (#[@@@erasable] extra_state: state_dict)
      (#has_action:bool)
      (#use_error_handler:bool)
      (#[@@@erasable] s: S.vspec extra_state)
      (v:validate_with_action_no_read #base_t #len_t #pos_t p extra_state has_action use_error_handler s)
: validate_with_action_read #base_t #len_t #pos_t p extra_state has_action use_error_handler (s)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  let mut [@@@rename_let "scanOffset"] pos = inst.scan_zero;
  let res = v ctxt errorHandlerFn slBase slLen slPos pos extra contents_sl v_sl inst.scan_zero;
  if (res = validator_success) {
    let bytesConsumed = !pos;
    I.skip slBase slLen slPos bytesConsumed contents_sl v_sl;
    seq_slice_is_suffix_of v_sl (inst.scan_v bytesConsumed);
    validator_success
  } else {
    seq_is_suffix_of_refl (Ghost.reveal v_sl);
    res
  }
}

(* The consuming counterpart of [validate_total_constant_size_no_read]: check
   that [sz] bytes are available from the current position [p0] and skip
   them. Unlike [validate_drop (validate_total_constant_size_no_read ...)],
   it needs no scan offset, which saves its C locals. *)
inline_for_extraction noextract
fn validate_total_constant_size_from
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
      (name: string)
      (c: option string)
      (#nz:bool)
      (#wk: _)
      (#k:parser_kind nz wk)
      (#[@@@erasable] t:Type0)
      ([@@@erasable] p:parser k t)
      (sz: SZ.t)
      ([@@@erasable] u: squash (
        k.LP.parser_kind_high == Some k.LP.parser_kind_low /\
        k.LP.parser_kind_low == SZ.v sz /\
        k.LP.parser_kind_metadata == Some LP.ParserKindMetadataTotal
      ))
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
: validate_with_action_read_from #base_t #len_t #pos_t p extra_state false use_error_handler (S.vspec_of_parser p)
=
  (p0: _)
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  LP.parser_kind_prop_equiv k p;
  comment_opt c;
  let [@@@rename_let ("hasBytesFor" ^ pascal_case name)] hasBytes = I.has_from name slBase slLen slPos p0 sz contents_sl v_sl;
  if (hasBytes) {
    I.skip_from slBase slLen slPos p0 sz contents_sl v_sl;
    seq_slice_is_suffix_of v_sl (SZ.v sz);
    validator_success
  } else {
    seq_is_suffix_of_refl (Ghost.reveal v_sl);
    validator_error_not_enough_data
  }
}


(* "Length-only" fast path: when both fields are constant-size, total and
   action-free, fuse them into a single length check, erasing v1 and v2 (and any
   per-field error handlers they carried). Re-wrap the fused check with an error
   handler so that the failure of such a (sub-)struct -- including a
   constant-size suffix following a variable-size prefix -- is still reported.
   For nested constant-size structs the outer fast path discards the inner
   validators, so only the outermost wrapper survives. This mirrors the Low*
   prelude, and keeping the two in sync matters: it is what makes the field name
   and error position reported to the client identical across backends. *)
inline_for_extraction noextract
let validate_pair_total_constant_size
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
       (name: string)
       (#nz1:_)
       (#k1:parser_kind nz1 WeakKindStrongPrefix)
       (#[@@@erasable] t1:Type)
       (#[@@@erasable] p1:parser k1 t1)
       (#nz2:_)
       (#wk2: _)
       (#k2:parser_kind nz2 wk2)
       (#[@@@erasable] t2:Type)
       (#[@@@erasable] p2:parser k2 t2)
       ([@@@erasable] u: squash (
         k1.LP.parser_kind_high == Some k1.LP.parser_kind_low /\
         k1.LP.parser_kind_metadata == Some LP.ParserKindMetadataTotal /\
         k2.LP.parser_kind_high == Some k2.LP.parser_kind_low /\
         k2.LP.parser_kind_metadata == Some LP.ParserKindMetadataTotal /\
         k1.LP.parser_kind_low + k2.LP.parser_kind_low < 4294967296
       ))
       (#[@@@erasable] extra_state: state_dict)
       (#use_error_handler:bool)
: validate_with_action_read_from #base_t #len_t #pos_t
    (p1 `parse_pair` p2) extra_state false use_error_handler (S.vspec_of_parser (p1 `parse_pair` p2))
= validate_total_constant_size_from
    #base_t #len_t #pos_t
    name
    None
    (p1 `parse_pair` p2)
    (SZ.uint32_to_sizet (FStar.UInt32.uint_to_t (k1.LP.parser_kind_low + k2.LP.parser_kind_low)))
    ()
    #extra_state
    #use_error_handler

inline_for_extraction noextract
let validate_pair
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
  (error_handler_macro: error_handler #base_t #len_t #pos_t)
       (typename: string)
       (name1: string)
       (#nz1:_)
       (#k1:parser_kind nz1 WeakKindStrongPrefix)
       (#[@@@erasable] t1:Type)
       (#[@@@erasable] p1:parser k1 t1)
       (k1_const: bool)
       (#[@@@erasable] extra_state: state_dict)
       (#has_action1:bool)
       (#use_error_handler:bool)
       (#[@@@erasable] s1: S.vspec extra_state)
       (v1:validate_with_action_read #base_t #len_t #pos_t p1 extra_state has_action1 use_error_handler s1)
       (#nz2:_)
       (#wk2: _)
       (#k2:parser_kind nz2 wk2)
       (#[@@@erasable] t2:Type)
       (#[@@@erasable] p2:parser k2 t2)
       (k2_const: bool)
       (#has_action2:bool)
       (#[@@@erasable] s2: S.vspec extra_state)
       (v2:validate_with_action_read #base_t #len_t #pos_t p2 extra_state has_action2 use_error_handler s2)
  : validate_with_action_read
      #base_t #len_t #pos_t
      (p1 `parse_pair` p2)
      extra_state
      (has_action1 || has_action2)
      use_error_handler (S.vspec_pair p1 k1_const has_action1 s1 p2 k2_const has_action2 s2)
= if k1_const && k2_const &&
     (not has_action1) && (not has_action2) && // IMPORTANT: do not erase actions from v1, v2
     k1.LP.parser_kind_high = Some k1.LP.parser_kind_low &&
     k1.LP.parser_kind_metadata = Some LP.ParserKindMetadataTotal &&
     k2.LP.parser_kind_high = Some k2.LP.parser_kind_low &&
     k2.LP.parser_kind_metadata = Some LP.ParserKindMetadataTotal &&
     k1.LP.parser_kind_low + k2.LP.parser_kind_low < 4294967296
  then
    validate_with_error_handler_from error_handler_macro typename name1
      (validate_pair_total_constant_size #base_t #len_t #pos_t #inst #_extra name1 #nz1 #k1 #t1 #p1 #nz2 #wk2 #k2 #t2 #p2 () #extra_state #use_error_handler)
  else
    validate_pair_slow typename name1 k1_const v1 k2_const v2

inline_for_extraction noextract
let validate_total_constant_size_with_error_handler
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
  (error_handler_macro: error_handler #base_t #len_t #pos_t)
      (typename: string)
      (fieldname: string)
      (c: option string)
      (#nz:bool)
      (#wk: _)
      (#k:parser_kind nz wk)
      (#[@@@erasable] t:Type0)
      ([@@@erasable] p:parser k t)
      ([@@@erasable] u: squash (
        k.LP.parser_kind_high == Some k.LP.parser_kind_low /\
        k.LP.parser_kind_metadata == Some LP.ParserKindMetadataTotal /\
        k.LP.parser_kind_low < 4294967296
      ))
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
: validate_with_action_read #base_t #len_t #pos_t p extra_state false use_error_handler (S.vspec_of_parser p)
= validate_with_error_handler_from error_handler_macro typename fieldname
    (validate_total_constant_size_from fieldname c p
      (SZ.uint32_to_sizet (FStar.UInt32.uint_to_t k.LP.parser_kind_low)) ())

inline_for_extraction noextract
let validate_without_reading
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
      (#nz:bool)
      (#wk: _)
      (#k:parser_kind nz wk)
      (#[@@@erasable] t:Type)
      (#[@@@erasable] p:parser k t)
      (#[@@@erasable] extra_state: state_dict)
      (#has_action:bool)
      (#use_error_handler:bool)
      (#[@@@erasable] s: S.vspec extra_state)
      (v:validate_with_action_no_read #base_t #len_t #pos_t p extra_state has_action use_error_handler s)
: validate_with_action_read #base_t #len_t #pos_t p extra_state has_action use_error_handler (s)
= validate_drop v

////////////////////////////////////////////////////////////////////////////////
// Group C: field position actions
////////////////////////////////////////////////////////////////////////////////

noextract
inline_for_extraction
fn action_field_pos_64
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
: action #base_t #len_t #pos_t extra_state U64.t use_error_handler (S.aspec_field_pos_64)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (contents_sl: _)
  (v_sl: _)
  (start_pos: _)
  (extra: _)
{
  start_pos
}

noextract
inline_for_extraction
fn action_field_pos_32
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
: action #base_t #len_t #pos_t extra_state U32.t use_error_handler (S.aspec_field_pos_32)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (contents_sl: _)
  (v_sl: _)
  (start_pos: _)
  (extra: _)
{
  FStar.Int.Cast.uint64_to_uint32 start_pos
}

////////////////////////////////////////////////////////////////////////////////
// Group C: field pointer actions.
//
// In Low*, `action_field_ptr` is available only for the `buffer` backend and
// `action_field_ptr_after` only for the `extern` backend, and this is enforced
// by a global `backend_flag`. Here we do not want to depend on linking against
// a particular module, so instead each of these operations is passed in as an
// `option`, and the corresponding action takes a `squash (Some? ...)` witness.
// A backend that does not support an operation simply provides `None`.
////////////////////////////////////////////////////////////////////////////////

assume val peep_world_ (w: S.peep_tape) : slprop

let peep_world w = peep_world_ w

assume val prophesy_peep_world_ (_: unit)
: stt_ghost (Ghost.erased S.peep_tape) emp_inames emp (fun w -> peep_world w)

let prophesy_peep_world () = prophesy_peep_world_ ()

(* Not exported: only sound with a value that does not depend on the tape,
   which `resolve_peep_world` enforces by being non-ghost. *)
assume val resolve_peep_world_ (w: S.peep_tape) (o: option PM.ptr)
: stt_ghost unit emp_inames
    (peep_world w)
    (fun _ -> peep_world (S.peep_tail w) ** pure (S.peep_head w == o))

inline_for_extraction noextract
fn resolve_peep_world
  (ok: bool)
  (r: ref PM.ptr)
  (#v: Ghost.erased PM.ptr)
  (#w: Ghost.erased S.peep_tape)
requires pts_to r #1.0R v ** peep_world w
ensures pts_to r #1.0R v ** peep_world (S.peep_tail w) **
  pure (S.peep_head w == (if ok then Some (Ghost.reveal v) else None))
{
  resolve_peep_world_ w (if ok then Some (Ghost.reveal v) else None)
}

inline_for_extraction noextract
fn resolve_peep_world_ptr
  (ok: bool)
  (p: PM.ptr)
  (#w: Ghost.erased S.peep_tape)
requires peep_world w
ensures peep_world (S.peep_tail w) **
  pure (S.peep_head w == (if ok then Some p else None))
{
  resolve_peep_world_ w (if ok then Some p else None)
}

ghost
fn resolve_peep_world_none
  (#w: Ghost.erased S.peep_tape)
  (_: unit)
requires peep_world w
ensures peep_world (S.peep_tail w) ** pure (S.peep_head w == None)
{
  resolve_peep_world_ w None
}

noextract
inline_for_extraction
fn action_field_ptr
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (f: field_ptr_t base_t len_t pos_t)
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
: action #base_t #len_t #pos_t extra_state PM.ptr use_error_handler S.aspec_field_ptr
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (contents_sl: _)
  (v_sl: _)
  (start_pos: _)
  (extra: _)
{
  f slBase slLen slPos contents_sl v_sl start_pos
}

noextract
inline_for_extraction
fn action_field_ptr_after
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
      (f: field_ptr_after_t base_t len_t pos_t)
      (name: Ghost.erased string)
      (sz: U64.t)
      (write_to: ref PM.ptr)
      (sq: squash (forall x . ~ ((state_dict_singleton name (pts_to write_to #1.0R)).state_p x /\ peep_world_dict.state_p x)))
      (#use_error_handler:bool)
: action #base_t #len_t #pos_t
    (state_dict_prod (state_dict_singleton name (pts_to write_to #1.0R)) peep_world_dict)
    bool use_error_handler
    (S.aspec_field_ptr_after name (pts_to write_to #1.0R) peep_world sq)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (contents_sl: _)
  (v_sl: _)
  (start_pos: _)
  (extra: _)
{
  forevery_state_dict_prod_unfold
    #(state_dict_singleton name (pts_to write_to #1.0R))
    #peep_world_dict
    () _;
  forevery_state_dict_singleton_unfold' name (pts_to write_to #1.0R) _;
  forevery_state_dict_singleton_unfold' S.world_key peep_world _;
  with w . assert (pts_to write_to #1.0R w);
  with pw . assert (peep_world pw);
  let res = f _extra sz write_to slBase slLen slPos w pw contents_sl v_sl;
  forevery_state_dict_singleton_fold name (pts_to write_to #1.0R) (S.peep_result (S.peep_head pw) w);
  forevery_state_dict_singleton_fold S.world_key peep_world (S.peep_tail pw);
  forevery_state_dict_prod_fold
    (state_dict_singleton name (pts_to write_to #1.0R))
    peep_world_dict
    ();
  res
}

////////////////////////////////////////////////////////////////////////////////
// Lists that consume all the remaining input
////////////////////////////////////////////////////////////////////////////////

let seq_empty_eq_slice_end
  (v vcur: Seq.seq LP.byte)
: Lemma
  (ensures (Seq.length vcur == 0 ==> vcur == Seq.slice v (Seq.length v) (Seq.length v)))
= if Seq.length vcur = 0
  then Seq.lemma_eq_elim vcur (Seq.slice v (Seq.length v) (Seq.length v))

inline_for_extraction noextract
fn validate_list
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
      (#wk: _)
      (#k:parser_kind true wk)
      (#[@@@erasable] t:Type)
      (#[@@@erasable] p:parser k t)
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
      (#[@@@erasable] s: S.vspec extra_state)
      (v:validate_with_action_read #base_t #len_t #pos_t p extra_state false use_error_handler s)
: validate_with_action_read
    #base_t #len_t #pos_t #inst
    #false #WeakKindConsumesAll
    #(LPL.parse_list_kind k.LP.parser_kind_injective)
    (LPL.parse_list p) extra_state false use_error_handler (S.vspec_of_parser #extra_state #false #WeakKindConsumesAll #(LPL.parse_list_kind k.LP.parser_kind_injective) (LPL.parse_list p))
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  parse_list_consumes_all p v_sl;
  seq_is_suffix_of_refl (Ghost.reveal v_sl);
  LP.parser_kind_prop_equiv k p; // fstar2 only
  let mut res = validator_success;
  let mut stop = false;
  let mut pmeasure = Ghost.hide (Seq.length (Ghost.reveal v_sl)); // fstar2 only
  while (not !stop)
  invariant exists* vres vstop vcur v_ctxt' extra' vmeasure .
    pts_to res vres **
    pts_to stop vstop **
    pts_to pmeasure vmeasure **
    pts_to ctxt v_ctxt' **
    I.pts_to slBase slLen slPos contents_sl vcur **
    forevery_state extra_state extra' **
    pure (
      vcur `I.seq_is_suffix_of` v_sl /\
      ~ (vres == validator_error_action_failed) /\
      extra' == extra /\
      (is_validation_error vres ==> None? (LP.parse (LPL.parse_list p) v_sl)) /\
      (vres =!= validator_success ==> vstop == true) /\
      (vres == validator_success ==>
        (Some? (LP.parse (LPL.parse_list p) v_sl) <==> Some? (LP.parse (LPL.parse_list p) vcur))) /\
      (vres == validator_success /\ vstop == true ==> Seq.length vcur == 0) /\
      Ghost.reveal vmeasure == Seq.length vcur // fstar2 only
    )
    decreases %[(if !stop then 0 else 1); (Ghost.reveal (!pmeasure))] // fstar2 only
  {
    with vcur. assert (I.pts_to slBase slLen slPos contents_sl vcur);
    with extra'. assert (forevery_state extra_state extra');
    let hasMore = I.has "ListElement" slBase slLen slPos 1sz contents_sl vcur;
    if (not hasMore) {
      stop := true;
    } else {
      LPL.parse_list_eq' p vcur;
      let r = v ctxt errorHandlerFn slBase slLen slPos extra' contents_sl vcur;
      with vcur'. assert (I.pts_to slBase slLen slPos contents_sl vcur');
      pmeasure := Ghost.hide (Seq.length vcur'); // fstar2 only
      seq_is_suffix_of_trans vcur' vcur v_sl;
      if (r = validator_success) {
        ()
      } else {
        res := r;
        stop := true;
      }
    }
  };
  let fres = !res;
  with vcur. assert (I.pts_to slBase slLen slPos contents_sl vcur);
  LPL.parse_list_eq p vcur;
  seq_empty_eq_slice_end (Ghost.reveal v_sl) vcur;
  fres
}

inline_for_extraction noextract
let validate_all_zeros
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
  (#[@@@erasable] extra_state: state_dict)
  (#use_error_handler:bool)
: validate_with_action_read #base_t #len_t #pos_t parse_all_zeros extra_state false use_error_handler (S.vspec_of_parser parse_all_zeros)
= validate_list
    (validate_filter "parse_zeros" (validate____UINT8 "") read____UINT8 None () is_zero (fun _ -> validator_error_constraint_failed) "check if zero" "")

////////////////////////////////////////////////////////////////////////////////
// Lists up to a terminator (strings)
////////////////////////////////////////////////////////////////////////////////

module LUT = LowParse.Spec.ListUpTo

(* While the loop has not reached the terminator yet, the amount of input
   consumed so far is exactly [Seq.length v_sl - Seq.length vcur]. *)
let list_up_to_ongoing
  (#k: LP.parser_kind) (#t: Type) (q: LP.parser k t) (v_sl vcur: Seq.seq LP.byte)
: Tot prop
= (Some? (LP.parse q v_sl) <==> Some? (LP.parse q vcur)) /\
  (Some? (LP.parse q v_sl) ==>
    snd (Some?.v (LP.parse q v_sl)) ==
      (Seq.length v_sl - Seq.length vcur) + snd (Some?.v (LP.parse q vcur)))

let list_up_to_done
  (#k: LP.parser_kind) (#t: Type) (q: LP.parser k t) (v_sl vcur: Seq.seq LP.byte)
: Tot prop
= Some? (LP.parse q v_sl) /\
  snd (Some?.v (LP.parse q v_sl)) == Seq.length v_sl - Seq.length vcur

(* After a leaf reader consumed some input from [vcur], the remaining input
   [vcur'] is still a suffix of the original input [v_sl]. Stated separately to
   keep this reasoning out of the large VC of the loop body below. *)
let leaf_read_is_suffix_of
  (#k: LP.parser_kind) (#t: Type) (p: LP.parser k t) (v_sl vcur vcur': Seq.seq LP.byte)
: Lemma
  (requires (
    vcur `I.seq_is_suffix_of` v_sl /\
    begin match LP.parse p vcur with
    | None -> False
    | Some (_, len) -> vcur' == Seq.slice vcur len (Seq.length vcur)
    end
  ))
  (ensures (
    vcur' `I.seq_is_suffix_of` vcur /\
    vcur' `I.seq_is_suffix_of` v_sl /\
    Seq.length vcur' <= Seq.length vcur
  ))
= let Some (_, len) = LP.parse p vcur in
  seq_slice_is_suffix_of vcur len;
  seq_is_suffix_of_trans vcur' vcur v_sl

(* One successful iteration of the loop below: [x] was read from the front of
   [vcur], leaving [vcur']. *)
let list_up_to_step
  (#k: LP.parser_kind) (#t: Type)
  (cond: (t -> GTot bool))
  (p: LP.parser k t { k.LP.parser_kind_subkind <> Some LP.ParserConsumesAll })
  (prf: LUT.consumes_if_not_cond cond p)
  (v_sl vcur vcur': Seq.seq LP.byte)
  (x: t)
: Lemma
  (requires (
    vcur `I.seq_is_suffix_of` v_sl /\
    list_up_to_ongoing (LUT.parse_list_up_to cond p prf) v_sl vcur /\
    begin match LP.parse p vcur with
    | None -> False
    | Some (y, len) -> x == y /\ vcur' == Seq.slice vcur len (Seq.length vcur)
    end
  ))
  (ensures (
    if cond x
    then list_up_to_done (LUT.parse_list_up_to cond p prf) v_sl vcur'
    else list_up_to_ongoing (LUT.parse_list_up_to cond p prf) v_sl vcur'
  ))
= let q = LUT.parse_list_up_to cond p prf in
  LUT.parse_list_up_to_eq cond p prf vcur;
  let Some (_, len) = LP.parse p vcur in
  if cond x then ()
  else match LP.parse q vcur' with
  | None -> assert (None? (LP.parse q vcur))
  | Some ((y, z), consumed') ->
    assert (LP.parse q vcur == Some ((x :: y, z), len + consumed'))

(* The invariant of the loop of `validate_list_up_to` with respect to its spec,
   as in `list_fold_reaches`. *)
let string_fold_reaches
  (#d: state_dict) (#k: parser_kind true WeakKindStrongPrefix) (#t: eqtype) (p: parser k t)
  (terminator: t) (s: S.vspec d) (o: PM.ptr) (contents v1: Seq.seq LP.byte) (x0: forevery_values d)
  (vcur: Seq.seq LP.byte) (x: forevery_values d)
: Tot prop
= S.vspec_string_fold p terminator s o contents v1 x0 == S.vspec_string_fold p terminator s o contents vcur x

let string_fold_ended
  (#d: state_dict) (#k: parser_kind true WeakKindStrongPrefix) (#t: eqtype) (p: parser k t)
  (terminator: t) (s: S.vspec d) (o: PM.ptr) (contents v1: Seq.seq LP.byte) (x0: forevery_values d)
  (x: forevery_values d)
: Tot prop
= S.vspec_string_fold p terminator s o contents v1 x0 == S.VOk x

let string_fold_step
  (ha: bool)
  (#d: state_dict) (#k: parser_kind true WeakKindStrongPrefix) (#t: eqtype) (p: parser k t)
  (terminator: t) (s: S.vspec d) (o: PM.ptr) (contents v1: Seq.seq LP.byte) (x0: forevery_values d)
  (vcur: Seq.seq LP.byte) (x: forevery_values d)
  (r: U8.t) (x': forevery_values d) (vcur': Seq.seq LP.byte) (y: t)
: Lemma
  (requires (ha ==> (
    string_fold_reaches p terminator s o contents v1 x0 vcur x /\
    S.vres_rel (s (vinput_no_read o contents vcur 0) x) r x' /\
    (r == validator_success ==> (
      match LP.parse p vcur with
      | None -> False
      | Some (z, len) -> y == z /\ vcur' == Seq.slice vcur len (Seq.length vcur)))
  )))
  (ensures (ha ==> (
    (r == validator_success ==> (
      if y = terminator
      then string_fold_ended p terminator s o contents v1 x0 x'
      else string_fold_reaches p terminator s o contents v1 x0 vcur' x')) /\
    (~ (r == validator_success) ==> ~ (S.VOk? (S.vspec_string_fold p terminator s o contents v1 x0)))
  )))
= LP.parser_kind_prop_equiv k p;
  Seq.lemma_eq_elim (Seq.slice vcur 0 (Seq.length vcur)) vcur

let string_fold_done
  (#d: state_dict) (ha: bool)
  (#nzq: bool) (#wkq: _) (#kq: parser_kind nzq wkq) (#tq: Type) (q: parser kq tq)
  (#k: parser_kind true WeakKindStrongPrefix) (#t: eqtype) (p: parser k t)
  (terminator: t) (s: S.vspec d) (o: PM.ptr) (contents v1: Seq.seq LP.byte) (x0: forevery_values d)
  (x: forevery_values d) (r: U8.t)
: Lemma
  (requires (
    ha ==> (
    (r == validator_success ==> string_fold_ended p terminator s o contents v1 x0 x) /\
    (~ (r == validator_success) ==> ~ (S.VOk? (S.vspec_string_fold p terminator s o contents v1 x0))))
  ))
  (ensures (ha ==> S.vres_rel (S.vspec_string_gen ha q p terminator s (vinput_read o contents v1) x0) r x))
= ()

#push-options "--z3rlimit 64 --fuel 2 --ifuel 2"

inline_for_extraction noextract
fn validate_list_up_to
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (#k: parser_kind true WeakKindStrongPrefix)
      (#t: eqtype)
      (#[@@@erasable] p: parser k t)
      (#[@@@erasable] extra_state: state_dict)
      (#ha:bool)
      (#use_error_handler:bool)
      (#[@@@erasable] s: S.vspec extra_state)
      (v:validate_with_action_no_read #base_t #len_t #pos_t p extra_state ha use_error_handler s)
      (r: leaf_reader #base_t #len_t #pos_t p)
      (terminator: t)
      ([@@@erasable] prf: LUT.consumes_if_not_cond (cond_string_up_to terminator) p)
: validate_with_action_read
    #base_t #len_t #pos_t #inst
    #true #WeakKindStrongPrefix
    #(LUT.parse_list_up_to_kind k)
    (LUT.parse_list_up_to (cond_string_up_to terminator) p prf)
    extra_state ha use_error_handler (S.vspec_string_gen ha #true #WeakKindStrongPrefix #(LUT.parse_list_up_to_kind k) (LUT.parse_list_up_to (cond_string_up_to terminator) p prf) p terminator s)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  seq_is_suffix_of_refl (Ghost.reveal v_sl);
  LP.parser_kind_prop_equiv k p; // fstar2 only
  let mut res = validator_success;
  let mut stop = false;
  let mut [@@@rename_let "elementOffset"] pos = inst.scan_zero;
  let mut pmeasure = Ghost.hide (Seq.length (Ghost.reveal v_sl)); // fstar2 only
  while (not !stop)
  invariant exists* vres vstop vpos vcur v_ctxt' extra' vmeasure .
    pts_to res vres **
    pts_to stop vstop **
    pts_to pmeasure vmeasure **
    pts_to pos vpos **
    pts_to ctxt v_ctxt' **
    I.pts_to slBase slLen slPos contents_sl vcur **
    forevery_state extra_state extra' **
    pure (
      vcur `I.seq_is_suffix_of` v_sl /\
      (vres == validator_error_action_failed ==> ha) /\
      (not ha ==> extra' == extra) /\
      (is_validation_error vres ==>
        None? (LP.parse (LUT.parse_list_up_to (cond_string_up_to terminator) p prf) v_sl)) /\
      (vres =!= validator_success ==> vstop == true) /\
      (vres == validator_success ==>
        (if vstop
         then list_up_to_done (LUT.parse_list_up_to (cond_string_up_to terminator) p prf) v_sl vcur
         else list_up_to_ongoing (LUT.parse_list_up_to (cond_string_up_to terminator) p prf) v_sl vcur)) /\
      (ha ==> (
        (vres == validator_success /\ vstop == false ==> string_fold_reaches p terminator s (I.origin #base_t #len_t #pos_t slBase) contents_sl v_sl extra vcur extra') /\
        (vres == validator_success /\ vstop == true ==> string_fold_ended p terminator s (I.origin #base_t #len_t #pos_t slBase) contents_sl v_sl extra extra') /\
        (~ (vres == validator_success) ==> ~ (S.VOk? (S.vspec_string_fold p terminator s (I.origin #base_t #len_t #pos_t slBase) contents_sl v_sl extra))))) /\
      Ghost.reveal vmeasure == Seq.length vcur // fstar2 only
    )
    decreases %[(if !stop then 0 else 1); (Ghost.reveal (!pmeasure))] // fstar2 only
  {
    with vcur. assert (I.pts_to slBase slLen slPos contents_sl vcur);
    with extra'. assert (forevery_state extra_state extra');
    LUT.parse_list_up_to_eq (cond_string_up_to terminator) p prf vcur;
    pos := inst.scan_zero;
    let r0 = v ctxt errorHandlerFn slBase slLen slPos pos extra' contents_sl vcur inst.scan_zero;
    with extra''. assert (forevery_state extra_state extra'');
    if (r0 = validator_success) {
      let x = r "ListElement" slBase slLen slPos contents_sl vcur;
      with vcur'. assert (I.pts_to slBase slLen slPos contents_sl vcur');
      string_fold_step ha p terminator s (I.origin #base_t #len_t #pos_t slBase) contents_sl v_sl extra vcur extra' r0 extra'' vcur' x;
      pmeasure := Ghost.hide (Seq.length vcur'); // fstar2 only
      leaf_read_is_suffix_of p v_sl vcur vcur';
      list_up_to_step (cond_string_up_to terminator) p prf v_sl vcur vcur' x;
      if (x = terminator) {
        stop := true;
      } else {
        ()
      }
    } else {
      string_fold_step ha p terminator s (I.origin #base_t #len_t #pos_t slBase) contents_sl v_sl extra vcur extra' r0 extra'' vcur terminator;
      res := r0;
      stop := true;
    }
  };
  let fres = !res;
  with vcur. assert (I.pts_to slBase slLen slPos contents_sl vcur);
  with extra'. assert (forevery_state extra_state extra');
  string_fold_done ha #true #WeakKindStrongPrefix #(LUT.parse_list_up_to_kind k) (LUT.parse_list_up_to (cond_string_up_to terminator) p prf) p terminator s (I.origin #base_t #len_t #pos_t slBase) contents_sl v_sl extra extra' fres;
  Seq.lemma_eq_elim vcur (Seq.slice (Ghost.reveal v_sl) (Seq.length v_sl - Seq.length vcur) (Seq.length v_sl));
  fres
}

#pop-options

let string_prf
  (#k: parser_kind true WeakKindStrongPrefix)
  (#t: eqtype)
  (p: parser k t)
  (terminator: t)
: Tot (LUT.consumes_if_not_cond (cond_string_up_to terminator) p)
= LP.parser_kind_prop_equiv k p;
  (fun _ _ _ -> ())

let parse_string_eq
  (#k: parser_kind true WeakKindStrongPrefix)
  (#t: eqtype)
  (p: parser k t)
  (terminator: t)
  (v: Seq.seq LP.byte)
: Lemma
  (ensures (
    LP.parse (parse_string p terminator) v ==
    LP.parse (LUT.parse_list_up_to (cond_string_up_to terminator) p (string_prf p terminator)) v
  ))
= LP.parser_kind_prop_equiv k p

inline_for_extraction noextract
fn validate_string
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (#k: parser_kind true WeakKindStrongPrefix)
      (#t: eqtype)
      (#[@@@erasable] p: parser k t)
      (#[@@@erasable] extra_state: state_dict)
      (#ha:bool)
      (#use_error_handler:bool)
      (#[@@@erasable] s: S.vspec extra_state)
      (v:validate_with_action_no_read #base_t #len_t #pos_t p extra_state ha use_error_handler s)
      (r: leaf_reader #base_t #len_t #pos_t p)
      (terminator: t)
: validate_with_action_read #base_t #len_t #pos_t (parse_string p terminator) extra_state ha use_error_handler (S.vspec_string ha p terminator s)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  parse_string_eq p terminator v_sl;
  let v2 = validate_list_up_to v r terminator (string_prf p terminator);
  v2 ctxt errorHandlerFn slBase slLen slPos extra contents_sl v_sl
}

(* When the payload has a total constant size, the whole list has a total
   constant size too, so validating it amounts to checking that [n] bytes are
   available, instead of iterating over the elements. *)

inline_for_extraction noextract
let validate_nlist_total_constant_size_mod_ok
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
      (n:U32.t)
      (n_is_const:option nat { memoizes_n_as_const n_is_const n})
      (#wk: _)
      (#k:parser_kind true wk)
      (#[@@@erasable] t:Type0)
      ([@@@erasable] p:parser k t)
      ([@@@erasable] u: squash (
        k.LP.parser_kind_subkind == Some LP.ParserStrong /\
        k.LP.parser_kind_high == Some k.LP.parser_kind_low /\
        k.LP.parser_kind_metadata == Some LP.ParserKindMetadataTotal /\
        k.LP.parser_kind_low < 4294967296 /\
        U32.v n % k.LP.parser_kind_low == 0
      ))
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
: validate_with_action_no_read #base_t #len_t #pos_t (parse_nlist n n_is_const p) extra_state false use_error_handler (S.vspec_of_parser (parse_nlist n n_is_const p))
= [@inline_let] let _ = parse_nlist_total_fixed_size_kind_correct n n_is_const p in
  [@inline_let]
  let k' : parser_kind false WeakKindStrongPrefix =
    LP.total_constant_size_parser_kind (U32.v n)
  in
  [@inline_let]
  let p' : parser k' (nlist n t) =
    LP.strengthen k' (parse_nlist n n_is_const p)
  in
  validate_with_action_no_read_ext
    (S.vspec_of_parser (parse_nlist n n_is_const p))
    (validate_total_constant_size_no_read
    #base_t #len_t #pos_t
    ""
    p'
    (SZ.uint32_to_sizet n)
    ()
    #extra_state
    #use_error_handler)
    ()

(* The consuming counterpart of [validate_nlist_total_constant_size_mod_ok],
   used when the divisibility of [n] is known statically, given the current
   position. *)
inline_for_extraction noextract
let validate_nlist_total_constant_size_mod_ok_consume_from
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
      (n:U32.t)
      (n_is_const:option nat { memoizes_n_as_const n_is_const n})
      (#wk: _)
      (#k:parser_kind true wk)
      (#[@@@erasable] t:Type0)
      ([@@@erasable] p:parser k t)
      ([@@@erasable] u: squash (
        k.LP.parser_kind_subkind == Some LP.ParserStrong /\
        k.LP.parser_kind_high == Some k.LP.parser_kind_low /\
        k.LP.parser_kind_metadata == Some LP.ParserKindMetadataTotal /\
        k.LP.parser_kind_low < 4294967296 /\
        U32.v n % k.LP.parser_kind_low == 0
      ))
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
: validate_with_action_read_from #base_t #len_t #pos_t (parse_nlist n n_is_const p) extra_state false use_error_handler (S.vspec_of_parser (parse_nlist n n_is_const p))
= [@inline_let] let _ = parse_nlist_total_fixed_size_kind_correct n n_is_const p in
  [@inline_let]
  let k' : parser_kind false WeakKindStrongPrefix =
    LP.total_constant_size_parser_kind (U32.v n)
  in
  [@inline_let]
  let p' : parser k' (nlist n t) =
    LP.strengthen k' (parse_nlist n n_is_const p)
  in
  validate_with_action_read_from_ext
    (S.vspec_of_parser (parse_nlist n n_is_const p))
    (validate_total_constant_size_from
    #base_t #len_t #pos_t
    ""
    None
    p'
    (SZ.uint32_to_sizet n)
    ()
    #extra_state
    #use_error_handler)
    ()

(* If [n] is not a multiple of the (constant) size of the payload, then no
   list of payloads can span exactly [n] bytes, so the parser always fails. *)
let parse_nlist_size_not_multiple
      (n:U32.t)
      (n_is_const:option nat { memoizes_n_as_const n_is_const n})
      (#wk: _)
      (#k:parser_kind true wk)
      (#t:Type0)
      (p:parser k t)
      (sq: LP.bytes)
: Lemma
  (requires (
    k.LP.parser_kind_subkind == Some LP.ParserStrong /\
    k.LP.parser_kind_high == Some k.LP.parser_kind_low /\
    U32.v n % k.LP.parser_kind_low <> 0
  ))
  (ensures (None? (LP.parse (parse_nlist n n_is_const p) sq)))
= parse_nlist_eq n n_is_const p sq;
  parse_fldata_eq (LowParse.Spec.List.parse_list p) (U32.v n) sq;
  let f () : Lemma
    (requires (Some? (LP.parse (parse_nlist n n_is_const p) sq)))
    (ensures False)
  = let sq' = Seq.slice sq 0 (U32.v n) in
    LowParse.Spec.List.list_length_constant_size_parser_correct p sq';
    let Some (l, _) = LP.parse (parse_nlist n n_is_const p) sq in
    assert (U32.v n == FStar.List.Tot.length l `Prims.op_Star` k.LP.parser_kind_low);
    FStar.Math.Lemmas.cancel_mul_mod (FStar.List.Tot.length l) k.LP.parser_kind_low;
    assert (U32.v n % k.LP.parser_kind_low == 0)
  in
  Classical.move_requires f ()

inline_for_extraction noextract
fn validate_nlist_constant_size_mod_ko
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (n:U32.t)
      (n_is_const:option nat { memoizes_n_as_const n_is_const n})
      (#wk: _)
      (#k:parser_kind true wk)
      (#[@@@erasable] t:Type0)
      ([@@@erasable] p:parser k t)
      ([@@@erasable] u: squash (
        k.LP.parser_kind_subkind == Some LP.ParserStrong /\
        k.LP.parser_kind_high == Some k.LP.parser_kind_low /\
        U32.v n % k.LP.parser_kind_low <> 0
      ))
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
: validate_with_action_no_read #base_t #len_t #pos_t (parse_nlist n n_is_const p) extra_state false use_error_handler (S.vspec_of_parser (parse_nlist n n_is_const p))
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (pos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
  (v_pos: _)
{
  parse_nlist_size_not_multiple n n_is_const p (Seq.slice v_sl (inst.scan_v v_pos) (Seq.length v_sl));
  validator_error_list_size_not_multiple
}

(* [n] need not be a compile-time constant, so we may have to test its
   divisibility at run time. We eta-expand and swap [fn] and [if] so that the
   test happens once per validation, not once per element. *)
inline_for_extraction noextract
fn validate_nlist_total_constant_size'
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
      (n:U32.t)
      (n_is_const:option nat { memoizes_n_as_const n_is_const n})
      (#wk: _)
      (#k:parser_kind true wk)
      (#[@@@erasable] t:Type0)
      ([@@@erasable] p:parser k t)
      ([@@@erasable] u: squash (
        k.LP.parser_kind_subkind == Some LP.ParserStrong /\
        k.LP.parser_kind_high == Some k.LP.parser_kind_low /\
        k.LP.parser_kind_metadata == Some LP.ParserKindMetadataTotal /\
        k.LP.parser_kind_low < 4294967296
      ))
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
: validate_with_action_no_read #base_t #len_t #pos_t (parse_nlist n n_is_const p) extra_state false use_error_handler (S.vspec_of_parser (parse_nlist n n_is_const p))
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (pos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
  (v_pos: _)
{
  if (n `U32.rem` U32.uint_to_t k.LP.parser_kind_low = 0ul) {
    validate_nlist_total_constant_size_mod_ok n n_is_const p ()
      ctxt errorHandlerFn slBase slLen slPos pos extra contents_sl v_sl v_pos
  } else {
    validate_nlist_constant_size_mod_ko n n_is_const p ()
      ctxt errorHandlerFn slBase slLen slPos pos extra contents_sl v_sl v_pos
  }
}

(* Whenever the divisibility test can be settled at specialization time, we
   avoid emitting it altogether. *)
inline_for_extraction noextract
let validate_nlist_total_constant_size
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
      (n:U32.t)
      (n_is_const:option nat { memoizes_n_as_const n_is_const n})
      (#wk: _)
      (#k:parser_kind true wk)
      (#[@@@erasable] t:Type0)
      ([@@@erasable] p:parser k t)
      ([@@@erasable] u: squash (
        k.LP.parser_kind_subkind == Some LP.ParserStrong /\
        k.LP.parser_kind_high == Some k.LP.parser_kind_low /\
        k.LP.parser_kind_metadata == Some LP.ParserKindMetadataTotal /\
        k.LP.parser_kind_low < 4294967296
      ))
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
: validate_with_action_no_read #base_t #len_t #pos_t (parse_nlist n n_is_const p) extra_state false use_error_handler (S.vspec_of_parser (parse_nlist n n_is_const p))
= if
    (if k.LP.parser_kind_low = 1
     then true
     else match n_is_const with
          | Some n -> n % k.LP.parser_kind_low = 0
          | _ -> false)
  then
    validate_nlist_total_constant_size_mod_ok n n_is_const p ()
  else if
    (match n_is_const with
     | Some n -> n % k.LP.parser_kind_low <> 0
     | _ -> false)
  then
    validate_nlist_constant_size_mod_ko n n_is_const p ()
  else
    validate_nlist_total_constant_size' n n_is_const p ()

inline_for_extraction noextract
let validate_nlist_constant_size_without_actions
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
      (n:U32.t)
      (n_is_const:option nat { memoizes_n_as_const n_is_const n})
      (payload_is_constant_size: bool)
      (#wk: _)
      (#k:parser_kind true wk)
      (#[@@@erasable] t:Type)
      (#[@@@erasable] p:parser k t)
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
      (#[@@@erasable] s: S.vspec extra_state)
      (v:validate_with_action_read #base_t #len_t #pos_t p extra_state false use_error_handler s)
: validate_with_action_read #base_t #len_t #pos_t (parse_nlist n n_is_const p) extra_state false use_error_handler (S.vspec_nlist false n n_is_const p s)
= if payload_is_constant_size
  then begin
    if
      (k.LP.parser_kind_subkind = Some LP.ParserStrong &&
       k.LP.parser_kind_high = Some k.LP.parser_kind_low &&
       k.LP.parser_kind_metadata = Some LP.ParserKindMetadataTotal &&
       k.LP.parser_kind_low < 4294967296)
    then begin
      if
        (if k.LP.parser_kind_low = 1
         then true
         else match n_is_const with
              | Some n -> n % k.LP.parser_kind_low = 0
              | _ -> false)
      then
        validate_of_from "" (validate_nlist_total_constant_size_mod_ok_consume_from n n_is_const p ())
      else
        validate_drop (validate_nlist_total_constant_size n n_is_const p ())
    end
    else
      validate_nlist n n_is_const v
  end
  else
    validate_nlist n n_is_const v

inline_for_extraction noextract
let validate_nlist_constant_size_without_actions_with_error_handler
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
  (error_handler_macro: error_handler #base_t #len_t #pos_t)
      (typename: string)
      (fieldname: string)
      (n:U32.t)
      (n_is_const:option nat { memoizes_n_as_const n_is_const n})
      (payload_is_constant_size: bool)
      (#wk: _)
      (#k:parser_kind true wk)
      (#[@@@erasable] t:Type)
      (#[@@@erasable] p:parser k t)
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
      (#[@@@erasable] s: S.vspec extra_state)
      (v:validate_with_action_read #base_t #len_t #pos_t p extra_state false use_error_handler s)
: validate_with_action_read #base_t #len_t #pos_t (parse_nlist n n_is_const p) extra_state false use_error_handler (S.vspec_nlist false n n_is_const p s)
= if
    (payload_is_constant_size &&
     k.LP.parser_kind_subkind = Some LP.ParserStrong &&
     k.LP.parser_kind_high = Some k.LP.parser_kind_low &&
     k.LP.parser_kind_metadata = Some LP.ParserKindMetadataTotal &&
     k.LP.parser_kind_low < 4294967296 &&
     (if k.LP.parser_kind_low = 1
      then true
      else match n_is_const with
           | Some n -> n % k.LP.parser_kind_low = 0
           | _ -> false))
  then
    validate_with_error_handler_from error_handler_macro typename fieldname
      (validate_nlist_total_constant_size_mod_ok_consume_from n n_is_const p ())
  else
    validate_with_error_handler error_handler_macro typename fieldname
      (validate_nlist_constant_size_without_actions n n_is_const payload_is_constant_size v)

(* The probe world (see the interface) *)

assume val probe_world_ (w: S.probe_tape) : slprop

let probe_world w = probe_world_ w

assume val prophesy_probe_world_ (_: unit)
: stt_ghost (Ghost.erased S.probe_tape) emp_inames emp (fun w -> probe_world w)

let prophesy_probe_world () = prophesy_probe_world_ ()

(* Resolving the next outcome of the probe world. This is deliberately not
   exported: it is only sound if called at most once per outcome, with an
   outcome determined by the actual run of a probe. *)
assume val resolve_probe_world (w: S.probe_tape) (o: S.probe_outcome)
: stt_ghost unit emp_inames
    (probe_world w)
    (fun _ -> probe_world (S.ptape_tail w) ** pure (S.ptape_head w == o))

////////////////////////////////////////////////////////////////////////////////
// Generic external actions
////////////////////////////////////////////////////////////////////////////////

(* In Low*, an external action was indexed by the set of memory locations it may
   modify. Here it is indexed by the state dictionary entry it may modify, and
   by its functional spec (see `external_action_spec`.) *)

inline_for_extraction noextract
fn mk_external_action_spec
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (#vt: Type0)
      (#name: string)
      (#state: vt -> slprop)
      (#a: Type0)
      (#spec: vt -> Tot (a & vt))
      (f: external_action_spec name state a spec)
      (#use_error_handler: bool)
: action #base_t #len_t #pos_t (state_dict_singleton name state) a use_error_handler
    (S.aspec_extern name state spec)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (contents_sl: _)
  (v_sl: _)
  (start_pos: _)
  (extra: _)
{
  forevery_state_dict_singleton_unfold' name state _;
  with w . assert (state w);
  let res = f () #w;
  forevery_state_dict_singleton_fold name state (snd (spec w));
  res
}

////////////////////////////////////////////////////////////////////////////////
// field_ptr_after, with a user-provided setter instead of a reference
////////////////////////////////////////////////////////////////////////////////

inline_for_extraction noextract
fn action_field_ptr_after_with_setter
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
      (#vt: Type0)
      (#name: string)
      (#state: vt -> slprop)
      (#sp: PM.ptr -> vt -> Tot (unit & vt))
      (f: field_ptr_after_setter_t base_t len_t pos_t name state sp)
      (sz: U64.t)
      (write_to: (p: PM.ptr -> external_action_spec name state unit (sp p)))
      (sq: squash (forall x . ~ ((state_dict_singleton name state).state_p x /\ peep_world_dict.state_p x)))
      (#use_error_handler: bool)
: action #base_t #len_t #pos_t (state_dict_prod (state_dict_singleton name state) peep_world_dict) bool use_error_handler
    (S.aspec_field_ptr_after_with_setter name state sp peep_world sq)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (contents_sl: _)
  (v_sl: _)
  (start_pos: _)
  (extra: _)
{
  forevery_state_dict_prod_unfold #(state_dict_singleton name state) #peep_world_dict () _;
  forevery_state_dict_singleton_unfold' S.world_key peep_world _;
  forevery_state_dict_singleton_unfold' name state _;
  with pw . assert (peep_world pw);
  with w . assert (state w);
  let res = f _extra sz write_to slBase slLen slPos pw w contents_sl v_sl;
  forevery_state_dict_singleton_fold S.world_key peep_world (S.peep_tail pw);
  forevery_state_dict_singleton_fold name state (S.setter_peep_result sp (S.peep_head pw) w);
  forevery_state_dict_prod_fold (state_dict_singleton name state) peep_world_dict ();
  res
}

////////////////////////////////////////////////////////////////////////////////
// Probe, then validate the copy buffer
////////////////////////////////////////////////////////////////////////////////

(* In Low*, the copy buffer contributed its own invariant and memory location to
   the action. Here it contributes a state dictionary entry, keyed by a name
   chosen by the frontend: disjointness between the copy buffer and the rest of
   the state (and, in particular, between the copy buffers of nested probes) is
   then a matter of key distinctness. *)

#push-options "--z3rlimit 32"

noextract
let probe_validation_pre (d: state_dict) (ctxt: app_ctxt) (extra: forevery_values d) (w: S.probe_tape) =
  (exists* vc. pts_to ctxt vc) ** forevery_state d extra ** probe_world w

noextract
let probe_validation_post
  (d: state_dict) (ctxt: app_ctxt) (s: S.vspec d) (extra: forevery_values d)
  (w: S.probe_tape) (src: U64.t) (cd: Seq.seq U8.t) (res: U8.t)
= exists* vc extra'. pts_to ctxt vc ** forevery_state d extra' ** probe_world (S.ptape_tail w) **
    pure (
      (S.ptape_head w).S.p_src == src /\
      (S.ptape_head w).S.p_ok == true /\
      (S.ptape_head w).S.p_bytes == cd /\
      S.vres_rel (s (S.probe_vinput (S.ptape_head w)) extra) res extra'
    )

inline_for_extraction noextract
fn probe_then_validate
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#copy_buffer_t: Type0)
  {| cb_inst: CP.copy_buffer copy_buffer_t base_t len_t pos_t  |}
  (#boolean_t: Type0)
  {| boolean_inst: Bool.boolean_repr boolean_t |}
      (error_handler_macro: error_handler #base_t #len_t #pos_t)
      (typename: string)
      (fieldname: string)
      (#nz: bool)
      (#wk: _)
      (#k: parser_kind nz wk)
      (#[@@@erasable] t: Type0)
      (#[@@@erasable] p: parser k t)
      (#[@@@erasable] extra_state: state_dict)
      (#ha: bool)
      (#use_error_handler: bool)
      (#[@@@erasable] s: S.vspec extra_state)
      (v:validate_with_action_read #base_t #len_t #pos_t p extra_state ha use_error_handler s)
      (#ptr_t: Type0)
      (src: ptr_t)
      (as_u64: (ptr_t -> PA.pure_external_action U64.t))
      (nullable: bool)
      (dest_name: Ghost.erased string)
      (dest: copy_buffer_t)
      (init: PA.init_probe_dest_t #copy_buffer_t #base_t #len_t #pos_t #inst #cb_inst #boolean_t #boolean_inst)
      (prep_dest_sz: U64.t)
      (#mz: bool)
      (probe: PA.probe_m #_ #_ #_ #_ #inst #cb_inst #boolean_t #boolean_inst unit true mz use_error_handler)
      ([@@@erasable] sq: squash (forall x .
        ~ (extra_state.state_p x /\
           (copy_buffer_state_dict #_ #base_t #len_t #pos_t dest_name dest).state_p x)))
: vaction #base_t #len_t #pos_t
    (state_dict_prod extra_state (copy_buffer_state_dict #_ #base_t #len_t #pos_t dest_name dest))
    use_error_handler
    (S.vaspec_probe_then_validate s nullable dest_name (copy_buffer_state #_ #base_t #len_t #pos_t dest) sq)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (contents_sl: _)
  (v_sl: _)
  (start_pos: _)
  (extra: _)
{
  forevery_state_dict_prod_unfold
    #extra_state
    #(copy_buffer_state_dict #_ #base_t #len_t #pos_t dest_name dest)
    () _;
  forevery_state_dict_singleton_unfold' dest_name (copy_buffer_state #_ #base_t #len_t #pos_t dest) _;
  with w . assert (copy_buffer_state #_ #base_t #len_t #pos_t dest w);
  unfold (copy_buffer_state #_ #base_t #len_t #pos_t dest w);
  let src64 = as_u64 src ();
  if (nullable && src64 = 0uL) {
    // a null pointer is accepted without probing
    resolve_probe_world w ({ S.p_src = src64; S.p_ok = true; S.p_bytes = Seq.empty; S.p_origin = I.origin #base_t #len_t #pos_t slBase });
    fold (copy_buffer_state #_ #base_t #len_t #pos_t dest (S.ptape_tail w));
    forevery_state_dict_singleton_fold dest_name (copy_buffer_state #_ #base_t #len_t #pos_t dest) (S.ptape_tail w);
    forevery_state_dict_prod_fold
      extra_state
      (copy_buffer_state_dict #_ #base_t #len_t #pos_t dest_name dest)
      ();
    true
  } else {
    let m = PA.init_and_probe (typename ^ "." ^ fieldname) init probe;
    let b = PA.run_probe_m error_handler_macro m typename fieldname "probe" ctxt errorHandlerFn src64 prep_dest_sz dest;
    with cd vd . assert (CP.pts_to #_ #base_t #len_t #pos_t dest cd vd);
    if (b <> 0uL) {
      unfold (CP.pts_to #_ #base_t #len_t #pos_t dest cd vd);
      rewrite (cb_inst.storage dest cd vd) as (cb_inst.storage dest cd cd);
      with ex . assert (forevery_state extra_state ex);
      fn body (base: base_t) (len: len_t) (pos: pos_t)
      requires I.pts_to base len pos cd cd ** probe_validation_pre extra_state ctxt ex w
      returns res: U8.t
      ensures exists* vd'. I.pts_to base len pos cd vd' ** probe_validation_post extra_state ctxt s ex w src64 cd res
      {
        unfold (probe_validation_pre extra_state ctxt ex w);
        let res = v ctxt errorHandlerFn base len pos ex cd cd;
        resolve_probe_world w ({ S.p_src = src64; S.p_ok = true; S.p_bytes = Ghost.reveal cd; S.p_origin = I.origin #base_t #len_t #pos_t base });
        fold (probe_validation_post extra_state ctxt s ex w src64 cd res);
        res
      };
      fold (probe_validation_pre extra_state ctxt ex w);
      // Apply the class method directly so extraction eliminates the callback.
      let res = CP.with_view U8.t dest cd (probe_validation_pre extra_state ctxt ex w)
        (fun res _ -> probe_validation_post extra_state ctxt s ex w src64 cd res) body;
      with vd' . assert (cb_inst.storage dest cd vd');
      unfold (probe_validation_post extra_state ctxt s ex w src64 cd res);
      fold (CP.pts_to #_ #base_t #len_t #pos_t dest cd vd');
      fold (copy_buffer_state #_ #base_t #len_t #pos_t dest (S.ptape_tail w));
      forevery_state_dict_singleton_fold dest_name
        (copy_buffer_state #_ #base_t #len_t #pos_t dest)
        (S.ptape_tail w);
      forevery_state_dict_prod_fold
        extra_state
        (copy_buffer_state_dict #_ #base_t #len_t #pos_t dest_name dest)
        ();
      res = validator_success
    } else {
      resolve_probe_world w ({ S.p_src = src64; S.p_ok = false; S.p_bytes = Ghost.reveal cd; S.p_origin = I.origin #base_t #len_t #pos_t slBase });
      fold (copy_buffer_state #_ #base_t #len_t #pos_t dest (S.ptape_tail w));
      forevery_state_dict_singleton_fold dest_name
        (copy_buffer_state #_ #base_t #len_t #pos_t dest)
        (S.ptape_tail w);
      forevery_state_dict_prod_fold
        extra_state
        (copy_buffer_state_dict #_ #base_t #len_t #pos_t dest_name dest)
        ();
      (error_handler_arrow_of #base_t #len_t #pos_t #inst ((if use_error_handler then errorHandlerFn else error_handler_macro) <: error_handler #base_t #len_t #pos_t #inst))
        typename fieldname
        (error_reason_of_result validator_error_probe_failed)
        validator_error_probe_failed
        ctxt slBase slLen slPos start_pos;
      false
    }
  }
}

#pop-options

////////////////////////////////////////////////////////////////////////////////
// Non-consuming counterparts of the wrapper combinators, so that the
// interpreter can be polymorphic in the `allow_reading` index
////////////////////////////////////////////////////////////////////////////////

inline_for_extraction noextract
fn validate_impos_no_read
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
       (#[@@@erasable] extra_state: _)
       (#use_error_handler:bool)
       (_:unit)
: validate_with_action_no_read #base_t #len_t #pos_t (parse_impos ()) extra_state false use_error_handler (S.vspec_of_parser (parse_impos ()))
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (pos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
  (v_pos: _)
{
  validator_error_impossible
}

inline_for_extraction noextract
fn validate_eta_no_read
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (#nz:bool)
      (#wk: _)
      (#k:parser_kind nz wk)
      (#[@@@erasable] t:Type)
      (#[@@@erasable] p:parser k t)
      (#[@@@erasable] extra_state: state_dict)
      (#has_action:bool)
      (#use_error_handler:bool)
      (#[@@@erasable] s: S.vspec extra_state)
      (v:validate_with_action_no_read #base_t #len_t #pos_t p extra_state has_action use_error_handler s)
: validate_with_action_no_read #base_t #len_t #pos_t p extra_state has_action use_error_handler (s)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (pos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
  (v_pos: _)
{
  v ctxt errorHandlerFn slBase slLen slPos pos extra contents_sl v_sl v_pos
}

inline_for_extraction noextract
fn validate_with_error_handler_no_read
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (error_handler_macro: error_handler #base_t #len_t #pos_t)
      (typename: string)
      (fieldname: string)
      (#nz: _)
      (#wk: _)
      (#k1:parser_kind nz wk)
      (#[@@@erasable] t1: Type)
      (#[@@@erasable] p1:parser k1 t1)
      (#[@@@erasable] extra_state: state_dict)
      (#has_action: _)
      (#use_error_handler:bool)
      (#[@@@erasable] s1: S.vspec extra_state)
      (v1:validate_with_action_no_read #base_t #len_t #pos_t p1 extra_state has_action use_error_handler s1)
: validate_with_action_no_read #base_t #len_t #pos_t p1 extra_state has_action use_error_handler (s1)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (pos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
  (v_pos: _)
{
  // As in [validate_with_error_handler], sample the start of the field before
  // running its validator. Here the stream position [slPos] is not advanced
  // at all -- the non-consuming validators track their offset in the separate
  // [pos] reference, relative to the current stream position -- so the field
  // starts at [get_position sl + !pos].
  let [@@@rename_let ("streamPositionAt" ^ pascal_case fieldname)] view_start = I.get_position slBase slLen slPos contents_sl v_sl;
  let [@@@rename_let ("offsetOf" ^ pascal_case fieldname)] field_off = !pos;
  let [@@@rename_let ("resultAfter" ^ pascal_case fieldname)] res = v1 ctxt errorHandlerFn slBase slLen slPos pos extra contents_sl v_sl v_pos;
  // A non-terminal `if`, as in [validate_with_error_handler]. The start
  // position is computed in the call rather than bound, which would cost a
  // C local.
  if (res <> validator_success) {
    (error_handler_arrow_of #base_t #len_t #pos_t #inst ((if use_error_handler then errorHandlerFn else error_handler_macro) <: error_handler #base_t #len_t #pos_t #inst)) typename fieldname (error_reason_of_result res) res ctxt slBase slLen slPos
      (U64.add_mod (inst.position_to_u64 view_start) (inst.scan_to_u64 field_off));
  };
  res
}

(* As [validate_dep_pair name1 (validate_with_error_handler_no_read
   error_handler_macro typename fieldname v1) r1 v2], for a total
   constant-size first field read with [r1] from its start position, which is
   also the position given to the error handler. *)
inline_for_extraction noextract
fn validate_dep_pair_total_constant_size_with_error_handler
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
  (error_handler_macro: error_handler #base_t #len_t #pos_t)
      (typename: string)
      (fieldname: string)
      (name1: string)
      (c1: option string)
      (#nz1:_)
      (#k1:parser_kind nz1 WeakKindStrongPrefix)
      (#t1:Type)
      (#[@@@erasable] p1:parser k1 t1)
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
      (#[@@@erasable] s1: S.vspec extra_state)
      (r1: P.reader p1)
      (sz: SZ.t)
      ([@@@erasable] u: squash (
        k1.LP.parser_kind_high == Some k1.LP.parser_kind_low /\
        k1.LP.parser_kind_low == SZ.v sz /\
        k1.LP.parser_kind_metadata == Some LP.ParserKindMetadataTotal /\
        (forall (i: S.vinput) (x: forevery_values extra_state) .
          Seq.length i.S.rest <= Seq.length i.S.contents ==>
          s1 i x == S.vspec_of_parser p1 i x)
      ))
      (#nz2:_)
      (#wk2: _)
      (#k2:parser_kind nz2 wk2)
      (#[@@@erasable] t2:t1 -> Type)
      (#[@@@erasable] p2:(x:t1 -> parser k2 (t2 x)))
      (#has_action2:bool)
      (has_action1: bool)
      (#[@@@erasable] s2: t1 -> S.vspec extra_state)
      (v2:(x:t1 -> validate_with_action_read #base_t #len_t #pos_t (p2 x) extra_state has_action2 use_error_handler (s2 x)))
  : validate_with_action_read
      #base_t #len_t #pos_t
      (p1 `parse_dep_pair` p2)
      extra_state
      (has_action1 || has_action2)
      use_error_handler
      (S.vspec_dep_pair p1 s1 s2)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  LowParse.Spec.Combinators.parse_dtuple2_eq p1 p2 v_sl;
  LP.parser_kind_prop_equiv k1 p1;
  I.pts_to_is_suffix_of slBase slLen slPos contents_sl v_sl;
  comment_opt c1;
  let [@@@rename_let ("fieldStart" ^ pascal_case typename)] field_start =
    I.get_position slBase slLen slPos contents_sl v_sl;
  let [@@@rename_let ("hasBytesFor" ^ pascal_case name1)] hasBytes = I.has_from name1 slBase slLen slPos field_start sz contents_sl v_sl;
  if (not hasBytes) {
    seq_is_suffix_of_refl (Ghost.reveal v_sl);
    (error_handler_arrow_of #base_t #len_t #pos_t #inst ((if use_error_handler then errorHandlerFn else error_handler_macro) <: error_handler #base_t #len_t #pos_t #inst)) typename fieldname (error_reason_of_result validator_error_not_enough_data) validator_error_not_enough_data ctxt slBase slLen slPos (inst.position_to_u64 field_start);
    validator_error_not_enough_data
  } else {
    let [@@@rename_let ("" ^ camel_case name1)] valKey = I.read_from name1 t1 k1 p1 r1 slBase slLen slPos field_start sz contents_sl v_sl;
    v2 valKey ctxt errorHandlerFn slBase slLen slPos _ _ _;
  }
}

inline_for_extraction noextract
let validate_dep_pair_with_error_handler
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
  (error_handler_macro: error_handler #base_t #len_t #pos_t)
      (typename: string)
      (fieldname: string)
      (p1_is_constant_size_without_actions: bool)
      (name1: string)
      (#nz1:_)
      (#k1:parser_kind nz1 WeakKindStrongPrefix)
      (#t1:Type)
      (#[@@@erasable] p1:parser k1 t1)
      (#[@@@erasable] extra_state: state_dict)
      (#has_action1:bool)
      (#use_error_handler:bool)
      (#[@@@erasable] s1: S.vspec extra_state)
      (v1:validate_with_action_no_read #base_t #len_t #pos_t p1 extra_state has_action1 use_error_handler s1)
      (r1: leaf_reader #base_t #len_t #pos_t p1)
      (rr1: option (P.reader p1))
      (c1: option string)
      ([@@@erasable] u1: squash (p1_is_constant_size_without_actions ==>
        (forall (i: S.vinput) (x: forevery_values extra_state) .
          Seq.length i.S.rest <= Seq.length i.S.contents ==>
          s1 i x == S.vspec_of_parser p1 i x)))
      (#nz2:_)
      (#wk2: _)
      (#k2:parser_kind nz2 wk2)
      (#[@@@erasable] t2:t1 -> Type)
      (#[@@@erasable] p2:(x:t1 -> parser k2 (t2 x)))
      (#has_action2:bool)
      (#[@@@erasable] s2: t1 -> S.vspec extra_state)
      (v2:(x:t1 -> validate_with_action_read #base_t #len_t #pos_t (p2 x) extra_state has_action2 use_error_handler (s2 x)))
  : validate_with_action_read
      #base_t #len_t #pos_t
      (p1 `parse_dep_pair` p2)
      extra_state
      (has_action1 || has_action2)
      use_error_handler
      (S.vspec_dep_pair p1 s1 s2)
= match rr1 with
  | Some rr1 ->
    if
      (p1_is_constant_size_without_actions &&
       (k1.LP.parser_kind_high = Some k1.LP.parser_kind_low) &&
       (k1.LP.parser_kind_metadata = Some LP.ParserKindMetadataTotal) &&
       (k1.LP.parser_kind_low < 4294967296))
    then
      validate_dep_pair_total_constant_size_with_error_handler error_handler_macro typename fieldname name1 c1 #_ #_ #_ #_ #_ #_ #s1 rr1
        (SZ.uint32_to_sizet (FStar.UInt32.uint_to_t k1.LP.parser_kind_low)) () has_action1 v2
    else
      validate_dep_pair name1 (validate_with_error_handler_no_read error_handler_macro typename fieldname v1) r1 v2
  | None ->
    validate_dep_pair name1 (validate_with_error_handler_no_read error_handler_macro typename fieldname v1) r1 v2

(* As [validate_dep_pair_with_action], for a total constant-size first field
   read with [r1] from the given current position [p0], which is also the
   start position given to the action. *)
inline_for_extraction noextract
fn validate_dep_pair_with_action_total_constant_size_from
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
      (name1: string)
      (c1: option string)
      (#nz1:_)
      (#k1:parser_kind nz1 WeakKindStrongPrefix)
      (#t1:Type)
      (#[@@@erasable] p1:parser k1 t1)
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
      (#[@@@erasable] s1: S.vspec extra_state)
      (r1: P.reader p1)
      (sz: SZ.t)
      ([@@@erasable] u: squash (
        k1.LP.parser_kind_high == Some k1.LP.parser_kind_low /\
        k1.LP.parser_kind_low == SZ.v sz /\
        k1.LP.parser_kind_metadata == Some LP.ParserKindMetadataTotal /\
        (forall (i: S.vinput) (x: forevery_values extra_state) .
          Seq.length i.S.rest <= Seq.length i.S.contents ==>
          s1 i x == S.vspec_of_parser p1 i x)
      ))
      (#[@@@erasable] sa: t1 -> S.action_spec extra_state bool)
      (a:(x: t1 -> action #base_t #len_t #pos_t extra_state bool use_error_handler (sa x)))
      (#nz2:_)
      (#wk2: _)
      (#k2:parser_kind nz2 wk2)
      (#[@@@erasable] t2:t1 -> Type)
      (#[@@@erasable] p2:(x:t1 -> parser k2 (t2 x)))
      (#has_action2:bool)
      (#[@@@erasable] s2: t1 -> S.vspec extra_state)
      (v2:(x:t1 -> validate_with_action_read #base_t #len_t #pos_t (p2 x) extra_state has_action2 use_error_handler (s2 x)))
  : validate_with_action_read_from
      #base_t #len_t #pos_t
      (p1 `parse_dep_pair` p2)
      extra_state
      true
      use_error_handler
      (S.vspec_dep_pair_with_action p1 s1 sa s2)
=
  (p0: _)
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  LowParse.Spec.Combinators.parse_dtuple2_eq p1 p2 v_sl;
  LP.parser_kind_prop_equiv k1 p1;
  I.pts_to_is_suffix_of slBase slLen slPos contents_sl v_sl;
  comment_opt c1;
  let [@@@rename_let ("hasBytesFor" ^ pascal_case name1)] hasBytes = I.has_from name1 slBase slLen slPos p0 sz contents_sl v_sl;
  if (not hasBytes) {
    seq_is_suffix_of_refl (Ghost.reveal v_sl);
    validator_error_not_enough_data
  } else {
    let valKey = I.read_from name1 t1 k1 p1 r1 slBase slLen slPos p0 sz contents_sl v_sl;
    let res_action = a valKey ctxt errorHandlerFn slBase slLen slPos _ _ (inst.position_to_u64 p0) _;
    if (not res_action) {
      validator_error_action_failed
    } else {
      v2 valKey ctxt errorHandlerFn slBase slLen slPos _ _ _;
    }
  }
}

inline_for_extraction noextract
let validate_dep_pair_with_action_with_error_handler
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
  (error_handler_macro: error_handler #base_t #len_t #pos_t)
      (typename: string)
      (fieldname: string)
      (p1_is_constant_size_without_actions: bool)
      (name1: string)
      (#nz1:_)
      (#k1:parser_kind nz1 WeakKindStrongPrefix)
      (#t1:Type)
      (#[@@@erasable] p1:parser k1 t1)
      (#[@@@erasable] extra_state: state_dict)
      (#has_action1:bool)
      (#use_error_handler:bool)
      (#[@@@erasable] s1: S.vspec extra_state)
      (v1:validate_with_action_no_read #base_t #len_t #pos_t p1 extra_state has_action1 use_error_handler s1)
      (r1: leaf_reader #base_t #len_t #pos_t p1)
      (rr1: option (P.reader p1))
      (c1: option string)
      ([@@@erasable] u1: squash (p1_is_constant_size_without_actions ==>
        (forall (i: S.vinput) (x: forevery_values extra_state) .
          Seq.length i.S.rest <= Seq.length i.S.contents ==>
          s1 i x == S.vspec_of_parser p1 i x)))
      (#[@@@erasable] sa: t1 -> S.action_spec extra_state bool)
      (a:(x: t1 -> action #base_t #len_t #pos_t extra_state bool use_error_handler (sa x)))
      (#nz2:_)
      (#wk2: _)
      (#k2:parser_kind nz2 wk2)
      (#[@@@erasable] t2:t1 -> Type)
      (#[@@@erasable] p2:(x:t1 -> parser k2 (t2 x)))
      (#has_action2:bool)
      (#[@@@erasable] s2: t1 -> S.vspec extra_state)
      (v2:(x:t1 -> validate_with_action_read #base_t #len_t #pos_t (p2 x) extra_state has_action2 use_error_handler (s2 x)))
  : validate_with_action_read
      #base_t #len_t #pos_t
      (p1 `parse_dep_pair` p2)
      extra_state
      true
      use_error_handler
      (S.vspec_dep_pair_with_action p1 s1 sa s2)
= match rr1 with
  | Some rr1 ->
    if
      (p1_is_constant_size_without_actions &&
       (k1.LP.parser_kind_high = Some k1.LP.parser_kind_low) &&
       (k1.LP.parser_kind_metadata = Some LP.ParserKindMetadataTotal) &&
       (k1.LP.parser_kind_low < 4294967296))
    then
      validate_with_error_handler_from error_handler_macro typename fieldname
        (validate_dep_pair_with_action_total_constant_size_from name1 c1 #_ #_ #_ #_ #_ #_ #s1 rr1
          (SZ.uint32_to_sizet (FStar.UInt32.uint_to_t k1.LP.parser_kind_low)) () a v2)
    else
      validate_with_error_handler error_handler_macro typename fieldname
        (validate_dep_pair_with_action v1 r1 a v2)
  | None ->
    validate_with_error_handler error_handler_macro typename fieldname
      (validate_dep_pair_with_action v1 r1 a v2)

(* As [validate_with_dep_action name v r a], for a total constant-size field
   read with [r] from the given current position [p0], which is also the
   start position given to the action. *)
inline_for_extraction noextract
fn validate_with_dep_action_total_constant_size_from
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
      (name: string)
      (c: option string)
      (#nz:_)
      (#k:parser_kind nz WeakKindStrongPrefix)
      (#t:Type)
      (#[@@@erasable] p:parser k t)
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
      (#[@@@erasable] s: S.vspec extra_state)
      (r: P.reader p)
      (sz: SZ.t)
      ([@@@erasable] u: squash (
        k.LP.parser_kind_high == Some k.LP.parser_kind_low /\
        k.LP.parser_kind_low == SZ.v sz /\
        k.LP.parser_kind_metadata == Some LP.ParserKindMetadataTotal /\
        (forall (i: S.vinput) (x: forevery_values extra_state) .
          Seq.length i.S.rest <= Seq.length i.S.contents ==>
          s i x == S.vspec_of_parser p i x)
      ))
      (#[@@@erasable] sa: t -> S.action_spec extra_state bool)
      (a:(x: t -> action #base_t #len_t #pos_t extra_state bool use_error_handler (sa x)))
  : validate_with_action_read_from #base_t #len_t #pos_t p extra_state true use_error_handler (S.vspec_with_dep_action p s sa)
=
  (p0: _)
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  LP.parser_kind_prop_equiv k p;
  I.pts_to_is_suffix_of slBase slLen slPos contents_sl v_sl;
  comment_opt c;
  let [@@@rename_let ("hasBytesFor" ^ pascal_case name)] hasBytes = I.has_from name slBase slLen slPos p0 sz contents_sl v_sl;
  if (hasBytes) {
    let [@@@rename_let ("" ^ camel_case name)] field_value = I.read_from name t k p r slBase slLen slPos p0 sz contents_sl v_sl;
    let [@@@rename_let ("actionSuccess" ^ pascal_case name)] action_result = a field_value ctxt errorHandlerFn slBase slLen slPos _ _ (inst.position_to_u64 p0) _;
    if (action_result) {
      validator_success
    } else {
      validator_error_action_failed
    }
  } else {
    seq_is_suffix_of_refl (Ghost.reveal v_sl);
    validator_error_not_enough_data
  }
}

inline_for_extraction noextract
let validate_with_dep_action_with_error_handler
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
  (error_handler_macro: error_handler #base_t #len_t #pos_t)
      (typename: string)
      (fieldname: string)
      (p_is_constant_size_without_actions: bool)
      (name: string)
      (#nz:_)
      (#k:parser_kind nz WeakKindStrongPrefix)
      (#t:Type)
      (#[@@@erasable] p:parser k t)
      (#[@@@erasable] extra_state: state_dict)
      (#has_action:bool)
      (#use_error_handler:bool)
      (#[@@@erasable] s: S.vspec extra_state)
      (v:validate_with_action_no_read #base_t #len_t #pos_t p extra_state has_action use_error_handler s)
      (r: leaf_reader #base_t #len_t #pos_t p)
      (rr: option (P.reader p))
      (c: option string)
      ([@@@erasable] u: squash (p_is_constant_size_without_actions ==>
        (forall (i: S.vinput) (x: forevery_values extra_state) .
          Seq.length i.S.rest <= Seq.length i.S.contents ==>
          s i x == S.vspec_of_parser p i x)))
      (#[@@@erasable] sa: t -> S.action_spec extra_state bool)
      (a:(x: t -> action #base_t #len_t #pos_t extra_state bool use_error_handler (sa x)))
  : validate_with_action_read #base_t #len_t #pos_t p extra_state true use_error_handler (S.vspec_with_dep_action p s sa)
= match rr with
  | Some rr ->
    if
      (p_is_constant_size_without_actions &&
       (k.LP.parser_kind_high = Some k.LP.parser_kind_low) &&
       (k.LP.parser_kind_metadata = Some LP.ParserKindMetadataTotal) &&
       (k.LP.parser_kind_low < 4294967296))
    then
      validate_with_error_handler_from error_handler_macro typename fieldname
        (validate_with_dep_action_total_constant_size_from name c #_ #_ #_ #_ #_ #_ #s rr
          (SZ.uint32_to_sizet (FStar.UInt32.uint_to_t k.LP.parser_kind_low)) () a)
    else
      validate_with_error_handler error_handler_macro typename fieldname
        (validate_with_dep_action name v r a)
  | None ->
    validate_with_error_handler error_handler_macro typename fieldname
      (validate_with_dep_action name v r a)

(* As [validate_with_dep_vaction name v r a], for a total constant-size field
   read with [r] from the given current position [p0], which is also the
   start position given to the action. *)
inline_for_extraction noextract
fn validate_with_dep_vaction_total_constant_size_from
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
      (name: string)
      (c: option string)
      (#nz:_)
      (#k:parser_kind nz WeakKindStrongPrefix)
      (#t:Type)
      (#[@@@erasable] p:parser k t)
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
      (#[@@@erasable] s: S.vspec extra_state)
      (r: P.reader p)
      (sz: SZ.t)
      ([@@@erasable] u: squash (
        k.LP.parser_kind_high == Some k.LP.parser_kind_low /\
        k.LP.parser_kind_low == SZ.v sz /\
        k.LP.parser_kind_metadata == Some LP.ParserKindMetadataTotal /\
        (forall (i: S.vinput) (x: forevery_values extra_state) .
          Seq.length i.S.rest <= Seq.length i.S.contents ==>
          s i x == S.vspec_of_parser p i x)
      ))
      (#[@@@erasable] sa: t -> S.vaction_spec extra_state)
      (a:(x: t -> vaction #base_t #len_t #pos_t extra_state use_error_handler (sa x)))
  : validate_with_action_read_from #base_t #len_t #pos_t p extra_state true use_error_handler (S.vspec_with_dep_vaction p s sa)
=
  (p0: _)
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  LP.parser_kind_prop_equiv k p;
  I.pts_to_is_suffix_of slBase slLen slPos contents_sl v_sl;
  comment_opt c;
  let [@@@rename_let ("hasBytesFor" ^ pascal_case name)] hasBytes = I.has_from name slBase slLen slPos p0 sz contents_sl v_sl;
  if (hasBytes) {
    let [@@@rename_let ("" ^ camel_case name)] field_value = I.read_from name t k p r slBase slLen slPos p0 sz contents_sl v_sl;
    let [@@@rename_let ("actionSuccess" ^ pascal_case name)] action_result = a field_value ctxt errorHandlerFn slBase slLen slPos _ _ (inst.position_to_u64 p0) _;
    if (action_result) {
      validator_success
    } else {
      validator_error_action_failed
    }
  } else {
    seq_is_suffix_of_refl (Ghost.reveal v_sl);
    validator_error_not_enough_data
  }
}

inline_for_extraction noextract
let validate_with_dep_vaction_with_error_handler
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
  (error_handler_macro: error_handler #base_t #len_t #pos_t)
      (typename: string)
      (fieldname: string)
      (p_is_constant_size_without_actions: bool)
      (name: string)
      (#nz:_)
      (#k:parser_kind nz WeakKindStrongPrefix)
      (#t:Type)
      (#[@@@erasable] p:parser k t)
      (#[@@@erasable] extra_state: state_dict)
      (#has_action:bool)
      (#use_error_handler:bool)
      (#[@@@erasable] s: S.vspec extra_state)
      (v:validate_with_action_no_read #base_t #len_t #pos_t p extra_state has_action use_error_handler s)
      (r: leaf_reader #base_t #len_t #pos_t p)
      (rr: option (P.reader p))
      (c: option string)
      ([@@@erasable] u: squash (p_is_constant_size_without_actions ==>
        (forall (i: S.vinput) (x: forevery_values extra_state) .
          Seq.length i.S.rest <= Seq.length i.S.contents ==>
          s i x == S.vspec_of_parser p i x)))
      (#[@@@erasable] sa: t -> S.vaction_spec extra_state)
      (a:(x: t -> vaction #base_t #len_t #pos_t extra_state use_error_handler (sa x)))
  : validate_with_action_read #base_t #len_t #pos_t p extra_state true use_error_handler (S.vspec_with_dep_vaction p s sa)
= match rr with
  | Some rr ->
    if
      (p_is_constant_size_without_actions &&
       (k.LP.parser_kind_high = Some k.LP.parser_kind_low) &&
       (k.LP.parser_kind_metadata = Some LP.ParserKindMetadataTotal) &&
       (k.LP.parser_kind_low < 4294967296))
    then
      validate_with_error_handler_from error_handler_macro typename fieldname
        (validate_with_dep_vaction_total_constant_size_from name c #_ #_ #_ #_ #_ #_ #s rr
          (SZ.uint32_to_sizet (FStar.UInt32.uint_to_t k.LP.parser_kind_low)) () a)
    else
      validate_with_error_handler error_handler_macro typename fieldname
        (validate_with_dep_vaction name v r a)
  | None ->
    validate_with_error_handler error_handler_macro typename fieldname
      (validate_with_dep_vaction name v r a)

(* As [validate_filter_with_action name v r f err cr cf a], for a total
   constant-size field read with [r] from the given current position [p0],
   which is also the start position given to the action. *)
inline_for_extraction noextract
fn validate_filter_with_action_total_constant_size_from
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
      (name: string)
      (c: option string)
      (#nz:_)
      (#k:parser_kind nz WeakKindStrongPrefix)
      (#t:Type)
      (#[@@@erasable] p:parser k t)
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
      (#[@@@erasable] s: S.vspec extra_state)
      (r: P.reader p)
      (sz: SZ.t)
      ([@@@erasable] u: squash (
        k.LP.parser_kind_high == Some k.LP.parser_kind_low /\
        k.LP.parser_kind_low == SZ.v sz /\
        k.LP.parser_kind_metadata == Some LP.ParserKindMetadataTotal /\
        (forall (i: S.vinput) (x: forevery_values extra_state) .
          Seq.length i.S.rest <= Seq.length i.S.contents ==>
          s i x == S.vspec_of_parser p i x)
      ))
      (f:t -> bool)
      (err: t -> constraint_error_code)
      (cr:string)
      (cf:string)
      (#[@@@erasable] sa: t -> S.action_spec extra_state bool)
      (a:(x: t -> action #base_t #len_t #pos_t extra_state bool use_error_handler (sa x)))
  : validate_with_action_read_from #base_t #len_t #pos_t (p `parse_filter` f) extra_state true use_error_handler (S.vspec_filter p s f (Some sa))
=
  (p0: _)
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  LowParse.Spec.Combinators.parse_filter_eq p f v_sl;
  LP.parser_kind_prop_equiv k p;
  I.pts_to_is_suffix_of slBase slLen slPos contents_sl v_sl;
  comment_opt c;
  let [@@@rename_let ("hasBytesFor" ^ pascal_case name)] hasBytes = I.has_from name slBase slLen slPos p0 sz contents_sl v_sl;
  if (hasBytes) {
    Comment.comment cr;
    let [@@@rename_let ("" ^ camel_case name)] valKey = I.read_from name t k p r slBase slLen slPos p0 sz contents_sl v_sl;
    Comment.comment (normalize_term ("start: " ^ cf));
    let [@@@rename_let (camel_case name ^ "ConstraintIsOk")] ok = f valKey;
    Comment.comment (normalize_term ("end: " ^ cf));
    if (ok) {
      let [@@@rename_let ("actionSuccess" ^ pascal_case name)] res_action = a valKey ctxt errorHandlerFn slBase slLen slPos _ _ (inst.position_to_u64 p0) _;
      if (res_action) {
        validator_success
      } else {
        validator_error_action_failed
      }
    } else {
      err valKey
    }
  } else {
    seq_is_suffix_of_refl (Ghost.reveal v_sl);
    validator_error_not_enough_data
  }
}

inline_for_extraction noextract
let validate_filter_with_action_with_error_handler
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
  (error_handler_macro: error_handler #base_t #len_t #pos_t)
      (typename: string)
      (fieldname: string)
      (p_is_constant_size_without_actions: bool)
      (name: string)
      (#nz:_)
      (#k:parser_kind nz WeakKindStrongPrefix)
      (#t:Type)
      (#[@@@erasable] p:parser k t)
      (#[@@@erasable] extra_state: state_dict)
      (#has_action:bool)
      (#use_error_handler:bool)
      (#[@@@erasable] s: S.vspec extra_state)
      (v:validate_with_action_no_read #base_t #len_t #pos_t p extra_state has_action use_error_handler s)
      (r: leaf_reader #base_t #len_t #pos_t p)
      (rr: option (P.reader p))
      (c: option string)
      ([@@@erasable] u: squash (p_is_constant_size_without_actions ==>
        (forall (i: S.vinput) (x: forevery_values extra_state) .
          Seq.length i.S.rest <= Seq.length i.S.contents ==>
          s i x == S.vspec_of_parser p i x)))
      (f:t -> bool)
      (err: t -> constraint_error_code)
      (cr:string)
      (cf:string)
      (#[@@@erasable] sa: t -> S.action_spec extra_state bool)
      (a:(x: t -> action #base_t #len_t #pos_t extra_state bool use_error_handler (sa x)))
  : validate_with_action_read #base_t #len_t #pos_t (p `parse_filter` f) extra_state true use_error_handler (S.vspec_filter p s f (Some sa))
= match rr with
  | Some rr ->
    if
      (p_is_constant_size_without_actions &&
       (k.LP.parser_kind_high = Some k.LP.parser_kind_low) &&
       (k.LP.parser_kind_metadata = Some LP.ParserKindMetadataTotal) &&
       (k.LP.parser_kind_low < 4294967296))
    then
      validate_with_error_handler_from error_handler_macro typename fieldname
        (validate_filter_with_action_total_constant_size_from name c #_ #_ #_ #_ #_ #_ #s rr
          (SZ.uint32_to_sizet (FStar.UInt32.uint_to_t k.LP.parser_kind_low)) () f err cr cf a)
    else
      validate_with_error_handler error_handler_macro typename fieldname
        (validate_filter_with_action name v r f err cr cf a)
  | None ->
    validate_with_error_handler error_handler_macro typename fieldname
      (validate_filter_with_action name v r f err cr cf a)

(* As [validate_dep_pair_with_refinement_and_action false name1
   (validate_with_error_handler_no_read error_handler_macro typename fieldname
   v1) r1 f err a v2], for a total constant-size first field read with [r1]
   from its start position, which is also the position given to the error
   handler and to the action. *)
inline_for_extraction noextract
fn validate_dep_pair_with_refinement_and_action_total_constant_size_with_error_handler
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
  (error_handler_macro: error_handler #base_t #len_t #pos_t)
      (typename: string)
      (fieldname: string)
      (name1: string)
      (c1: option string)
      (#nz1:_)
      (#k1:parser_kind nz1 WeakKindStrongPrefix)
      (#t1:Type)
      (#[@@@erasable] p1:parser k1 t1)
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
      (#[@@@erasable] s1: S.vspec extra_state)
      (r1: P.reader p1)
      (sz: SZ.t)
      ([@@@erasable] u: squash (
        k1.LP.parser_kind_high == Some k1.LP.parser_kind_low /\
        k1.LP.parser_kind_low == SZ.v sz /\
        k1.LP.parser_kind_low > 0 /\
        k1.LP.parser_kind_metadata == Some LP.ParserKindMetadataTotal /\
        (forall (i: S.vinput) (x: forevery_values extra_state) .
          Seq.length i.S.rest <= Seq.length i.S.contents ==>
          s1 i x == S.vspec_of_parser p1 i x)
      ))
      (f: t1 -> bool)
      (err: t1 -> constraint_error_code)
      (#[@@@erasable] sa: t1 -> S.action_spec extra_state bool)
      (a:(x_: t1 -> action #base_t #len_t #pos_t extra_state bool use_error_handler (sa x_)))
      (#nz2:_)
      (#wk2: _)
      (#k2:parser_kind nz2 wk2)
      (#[@@@erasable] t2:refine _ f -> Type)
      (#[@@@erasable] p2:(x:refine _ f -> parser k2 (t2 x)))
      (#has_action2:bool)
      (#[@@@erasable] s2: refine _ f -> S.vspec extra_state)
      (v2:(x: refine _ f -> validate_with_action_read #base_t #len_t #pos_t (p2 x) extra_state has_action2 use_error_handler (s2 x)))
  : validate_with_action_read
      #base_t #len_t #pos_t
      ((p1 `parse_filter` f) `parse_dep_pair` p2)
      extra_state
      true
      use_error_handler (S.vspec_dep_pair_with_refinement_slow p1 s1 f (Some sa) s2)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
{
  LowParse.Spec.Combinators.parse_dtuple2_eq (parse_filter p1 f) p2 v_sl;
  LowParse.Spec.Combinators.parse_filter_eq p1 f v_sl;
  LP.parser_kind_prop_equiv k1 p1;
  I.pts_to_is_suffix_of slBase slLen slPos contents_sl v_sl;
  comment_opt c1;
  let [@@@rename_let ("fieldStart" ^ pascal_case name1)] field_start =
    I.get_position slBase slLen slPos contents_sl v_sl;
  let [@@@rename_let ("hasBytesFor" ^ pascal_case name1)] hasBytes = I.has_from name1 slBase slLen slPos field_start sz contents_sl v_sl;
  if (not hasBytes) {
    seq_is_suffix_of_refl (Ghost.reveal v_sl);
    (error_handler_arrow_of #base_t #len_t #pos_t #inst ((if use_error_handler then errorHandlerFn else error_handler_macro) <: error_handler #base_t #len_t #pos_t #inst)) typename fieldname (error_reason_of_result validator_error_not_enough_data) validator_error_not_enough_data ctxt slBase slLen slPos (inst.position_to_u64 field_start);
    validator_error_not_enough_data
  } else {
    let [@@@rename_let ("" ^ camel_case name1)] valKey = I.read_from name1 t1 k1 p1 r1 slBase slLen slPos field_start sz contents_sl v_sl;
    let [@@@rename_let (camel_case name1 ^ "ConstraintIsOk")] ok = f valKey;
    if (not ok) {
      err valKey
    } else {
      let [@@@rename_let ("actionSuccess" ^ pascal_case name1)] res_action = a valKey ctxt errorHandlerFn slBase slLen slPos _ _ (inst.position_to_u64 field_start) _;
      if (not res_action) {
        validator_error_action_failed
      } else {
        v2 valKey ctxt errorHandlerFn slBase slLen slPos _ _ _;
      }
    }
  }
}

inline_for_extraction noextract
let validate_dep_pair_with_refinement_and_action_with_error_handler
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
  (#[EverParse3d.Util.solve_from_ctx ()] _extra: inst.extra_t)
  (error_handler_macro: error_handler #base_t #len_t #pos_t)
      (typename: string)
      (fieldname: string)
      (p1_is_constant_size_without_actions: bool)
      (name1: string)
      (#nz1:_)
      (#k1:parser_kind nz1 WeakKindStrongPrefix)
      (#t1:Type)
      (#[@@@erasable] p1:parser k1 t1)
      (#[@@@erasable] extra_state: state_dict)
      (#has_action1:bool)
      (#use_error_handler:bool)
      (#[@@@erasable] s1: S.vspec extra_state)
      (v1:validate_with_action_no_read #base_t #len_t #pos_t p1 extra_state has_action1 use_error_handler s1)
      (r1: leaf_reader #base_t #len_t #pos_t p1)
      (rr1: option (P.reader p1))
      (c1: option string)
      ([@@@erasable] u1: squash (p1_is_constant_size_without_actions ==>
        (forall (i: S.vinput) (x: forevery_values extra_state) .
          Seq.length i.S.rest <= Seq.length i.S.contents ==>
          s1 i x == S.vspec_of_parser p1 i x)))
      (f: t1 -> bool)
      (err: t1 -> constraint_error_code)
      (#[@@@erasable] sa: t1 -> S.action_spec extra_state bool)
      (a:(x_: t1 -> action #base_t #len_t #pos_t extra_state bool use_error_handler (sa x_)))
      (#nz2:_)
      (#wk2: _)
      (#k2:parser_kind nz2 wk2)
      (#[@@@erasable] t2:refine _ f -> Type)
      (#[@@@erasable] p2:(x:refine _ f -> parser k2 (t2 x)))
      (#has_action2:bool)
      (#[@@@erasable] s2: refine _ f -> S.vspec extra_state)
      (v2:(x: refine _ f -> validate_with_action_read #base_t #len_t #pos_t (p2 x) extra_state has_action2 use_error_handler (s2 x)))
  : validate_with_action_read
      #base_t #len_t #pos_t
      ((p1 `parse_filter` f) `parse_dep_pair` p2)
      extra_state
      true
      use_error_handler (S.vspec_dep_pair_with_refinement_gen p1_is_constant_size_without_actions p1 s1 f (Some sa) s2)
= match rr1 with
  | Some rr1 ->
    if
      (p1_is_constant_size_without_actions &&
       (k1.LP.parser_kind_high = Some k1.LP.parser_kind_low) &&
       (k1.LP.parser_kind_low > 0) &&
       (k1.LP.parser_kind_metadata = Some LP.ParserKindMetadataTotal) &&
       (k1.LP.parser_kind_low < 4294967296))
    then
      validate_dep_pair_with_refinement_and_action_total_constant_size_with_error_handler error_handler_macro typename fieldname name1 c1 #_ #_ #_ #_ #_ #_ #s1 rr1
        (SZ.uint32_to_sizet (FStar.UInt32.uint_to_t k1.LP.parser_kind_low)) () f err a v2
    else
      validate_dep_pair_with_refinement_and_action p1_is_constant_size_without_actions name1
        (validate_with_error_handler_no_read error_handler_macro typename fieldname v1) r1 f err a v2
  | None ->
    validate_dep_pair_with_refinement_and_action p1_is_constant_size_without_actions name1
        (validate_with_error_handler_no_read error_handler_macro typename fieldname v1) r1 f err a v2

inline_for_extraction noextract
fn validate_unit_no_read
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
      (#[@@@erasable] extra_state: state_dict)
      (#use_error_handler:bool)
: validate_with_action_no_read #base_t #len_t #pos_t parse_unit extra_state false use_error_handler (S.vspec_of_parser parse_unit)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (pos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
  (v_pos: _)
{
  validator_success
}

#push-options "--z3rlimit 32"

noextract
inline_for_extraction
fn validate_weaken_no_read
  (#base_t #len_t #pos_t: Type0)
  {| inst: I.input_stream_inst base_t len_t pos_t  |}
       (name: string)
       (#nz:_)
       (#wk:_)
       (#k:parser_kind nz wk)
       (#t:Type)
       (#[@@@erasable] p:parser k t)
       (#[@@@erasable] d1: state_dict)
       (#has_action:_)
       (#use_error_handler:bool)
       (#[@@@erasable] s: S.vspec d1)
       (v:validate_with_action_no_read #base_t #len_t #pos_t p d1 has_action use_error_handler s)
      (d2: state_dict)
      (d2_extends: squash (state_dict_weaken_prop d1 d2))
: validate_with_action_no_read #base_t #len_t #pos_t p d2 has_action use_error_handler (S.vspec_weaken s d2 d2_extends)
=
  (ctxt: _)
  (errorHandlerFn: _)
  (slBase: _)
  (slLen: _)
  (slPos: _)
  (pos: _)
  (extra: _)
  (contents_sl: _)
  (v_sl: _)
  (v_pos: _)
{
  let d3 = state_dict_weaken_sub d2 d1;
  with extra2 . assert (forevery_state d2 extra2);
  rewrite (forevery_state d2 extra2) as (forevery_state (state_dict_prod d1 d3) extra2);
  forevery_state_dict_prod_unfold () _;
  with extra1 . assert (forevery_state d1 extra1);
  with extra3 . assert (forevery_state d3 extra3);
  forevery_values_ext d2 extra2 (mk_prod_value extra1 extra3 ());
  let res = v ctxt errorHandlerFn slBase slLen slPos pos _ _ _ _;
  forevery_state_dict_prod_fold d1 d3 ();
  with extra2' . rewrite (forevery_state (state_dict_prod d1 d3) extra2') as (forevery_state d2 extra2');
  res
}

#pop-options
