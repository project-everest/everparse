module EverParse3d.Smoke
#lang-pulse
(* A smoke test: check that the combinators exported by
   EverParse3d.Actions.Base can actually be applied by a client module, at the
   `buffer` backend instance. *)
open Pulse.Lib.Pervasives
open EverParse3d.Prelude
open EverParse3d.State
module A = EverParse3d.Actions.Base
module S = EverParse3d.Actions.Spec
module B = EverParse3d.InputStream.Buffer

inline_for_extraction noextract
let smoke_v
: A.validate_with_action_read
    #B.base_t #B.len_t #B.pos_t
    (parse____UINT8 `parse_pair` parse____UINT16)
    state_dict_empty
    false
    false
    _
= A.validate_pair B.error_handler_macro "smoke" "fst" true (A.validate_without_reading (A.validate____UINT8 "fst")) true (A.validate_without_reading (A.validate____UINT16 "snd"))

inline_for_extraction noextract
let smoke_r
: A.leaf_reader #B.base_t #B.len_t #B.pos_t parse____UINT32
= A.read____UINT32

(* The same, at the `extern` backend. The instance has to be given explicitly,
   since `extern` and `static` share the same base type. *)
module E = EverParse3d.InputStream.Extern

inline_for_extraction noextract
let smoke_extern
  (* The client context is now a real parameter of the extern backend, exactly
     as in Low*: a validator cannot be built without one. *)
  (_extra: E.extra_t)
: A.validate_with_action_read
    #E.base_t #E.len_t #E.pos_t #E.input_stream_extern
    (parse____UINT8 `parse_pair` parse____UINT16)
    state_dict_empty
    false
    false
    _
= A.validate_pair #_ #_ #_ #E.input_stream_extern E.error_handler_macro "smoke" "fst" true
    (A.validate_without_reading (A.validate____UINT8 "fst")) true
    (A.validate_without_reading (A.validate____UINT16 "snd"))

(* And at the `static` backend. *)
module St = EverParse3d.InputStream.Static

inline_for_extraction noextract
let smoke_static
  (_extra: E.extra_t)
: A.validate_with_action_read
    #St.base_t #St.len_t #St.pos_t #St.input_stream_static
    parse____UINT32
    state_dict_empty
    false
    false
    _
= A.validate_without_reading #_ #_ #_ #St.input_stream_static (A.validate____UINT32 "value")

(* Probe combinators, at the `buffer` backend. As above, this is here to make
   sure the definitions of EverParse3d.ProbeActions are really applicable by a
   client (and, in particular, that they are not hidden inside a comment). *)
module P = EverParse3d.ProbeActions
module Bool = EverParse3d.Boolean

inline_for_extraction noextract
let smoke_probe
  (#boolean_t: Type0)
  {| boolean_inst: Bool.boolean_repr boolean_t |}
  (f: P.probe_fn_incremental #B.copy_buffer_t #B.base_t #B.len_t #B.pos_t #B.input_stream_buffer #B.copy_buffer_buffer #boolean_t #boolean_inst)
  (init: P.init_probe_dest_t #B.copy_buffer_t #B.base_t #B.len_t #B.pos_t #B.input_stream_buffer #B.copy_buffer_buffer #boolean_t #boolean_inst)
: P.probe_m #B.copy_buffer_t #B.base_t #B.len_t #B.pos_t #B.input_stream_buffer #B.copy_buffer_buffer #boolean_t #boolean_inst unit false false false
= P.init_and_probe "smoke"
    init
    (P.seq_probe_m B.error_handler_macro "smoke" ()
      (P.probe_and_copy_init_sz B.error_handler_macro f)
      (P.probe_array B.error_handler_macro 8uL
        (P.seq_probe_m B.error_handler_macro "elem" ()
          (P.skip_read 4uL)
          (P.skip_write 4uL))))

inline_for_extraction noextract
fn smoke_run_probe
  (#boolean_t: Type0)
  {| boolean_inst: Bool.boolean_repr boolean_t |}
  (m: P.probe_m #B.copy_buffer_t #B.base_t #B.len_t #B.pos_t #B.input_stream_buffer #B.copy_buffer_buffer #boolean_t #boolean_inst unit false false false)
  (ctxt: EverParse3d.Actions.Common.app_ctxt)
  (src: FStar.UInt64.t)
  (sz: FStar.UInt64.t)
  (dest: B.copy_buffer_t)
  (#v_ctxt: Ghost.erased FStar.UInt8.t)
  (#contents_dest #v_dest: Ghost.erased (Seq.seq FStar.UInt8.t))
requires
    pts_to ctxt v_ctxt ** EverParse3d.CopyBuffer.pts_to #_ #B.base_t #B.len_t #B.pos_t dest contents_dest v_dest
returns b: FStar.UInt64.t
ensures
    (exists* v_ctxt' contents_dest' v_dest' .
      pts_to ctxt v_ctxt' **
      EverParse3d.CopyBuffer.pts_to #_ #B.base_t #B.len_t #B.pos_t dest contents_dest' v_dest' **
      pure (b <> 0uL ==> contents_dest' == v_dest')
    )
{
  P.run_probe_m B.error_handler_macro m "smoke" "smoke" "smoke" ctxt
    EverParse3d.Actions.Common.No_error_handler src sz dest
}

(* Generic external actions, field_ptr_after with a setter, and
   probe_then_validate, at the `buffer` backend. *)
module A = EverParse3d.Actions.Base

inline_for_extraction noextract
let smoke_external_action
  (#vt: Type0) (name: string) (state: vt -> slprop)
  (spec: vt -> Tot (unit & vt))
  (f: A.external_action_spec name state unit spec)
: A.action #B.base_t #B.len_t #B.pos_t (state_dict_singleton name state) unit false
    (EverParse3d.Actions.Spec.aspec_extern name state spec)
= A.mk_external_action_spec f

inline_for_extraction noextract
let smoke_field_ptr_after_with_setter
  (#vt: Type0) (name: string) (state: vt -> slprop)
  (sp: EverParse3d.PtrModel.ptr -> vt -> Tot (unit & vt))
  (f: option (A.field_ptr_after_setter_t B.base_t B.len_t B.pos_t name state sp))
  (sq: squash (Some? f))
  (sz: FStar.UInt64.t)
  (write_to: (p: EverParse3d.PtrModel.ptr -> A.external_action_spec name state unit (sp p)))
  (sq_disj: squash (forall x . ~ ((state_dict_singleton name state).state_p x /\ A.peep_world_dict.state_p x)))
: A.action #B.base_t #B.len_t #B.pos_t (state_dict_prod (state_dict_singleton name state) A.peep_world_dict) bool false _
= A.action_field_ptr_after_with_setter (Some?.v f) sz write_to sq_disj

inline_for_extraction noextract
let smoke_probe_then_validate
  (#boolean_t: Type0)
  {| boolean_inst: Bool.boolean_repr boolean_t |}
  (#nz: bool) (#wk: _) (#k: EverParse3d.Kinds.parser_kind nz wk)
  (#t: Type0) (#p: EverParse3d.Prelude.parser k t)
  (d: state_dict)
  (#s: S.vspec d)
  (v: A.validate_with_action_read #B.base_t #B.len_t #B.pos_t p d false false s)
  (#ptr_t: Type0)
  (src: ptr_t)
  (as_u64: (ptr_t -> P.pure_external_action FStar.UInt64.t))
  (dest: B.copy_buffer_t)
  (init: P.init_probe_dest_t #B.copy_buffer_t #B.base_t #B.len_t #B.pos_t #B.input_stream_buffer #B.copy_buffer_buffer #boolean_t #boolean_inst)
  (probe: P.probe_m #B.copy_buffer_t #B.base_t #B.len_t #B.pos_t #B.input_stream_buffer #B.copy_buffer_buffer #boolean_t #boolean_inst unit true false false)
  (sq: squash (forall x .
    ~ (d.state_p x /\ (A.copy_buffer_state_dict #_ #B.base_t #B.len_t #B.pos_t "smoke_cb" dest).state_p x)))
: A.vaction #B.base_t #B.len_t #B.pos_t
    (state_dict_prod d (A.copy_buffer_state_dict #_ #B.base_t #B.len_t #B.pos_t "smoke_cb" dest))
    false _
= A.probe_then_validate B.error_handler_macro "T" "f" v src as_u64 true "smoke_cb" dest init 0uL probe sq

(* The interpreter, at the `buffer` backend: build a small `typ` and run it
   through `as_validator`. This also guards against the whole tail of
   EverParse3d.Interpreter being accidentally commented out. *)
module It = EverParse3d.Interpreter

inline_for_extraction noextract
let smoke_typ (d: state_dict)
: It.typ B.base_t B.len_t B.pos_t B.input_stream_buffer d false
    (and_then_kind kind____UINT8 (kind_nlist kind____UINT16 (Some 3)))
    false false
= It.T_pair "smoke"
    true (It.T_denoted "u8" (It.DT_IType It.UInt8))
    true (It.T_nlist "l" 3ul (Some 3) true
           (It.T_with_comment "u16" (It.T_denoted "u16" (It.DT_IType It.UInt16)) "a comment"))

inline_for_extraction noextract
let smoke_as_validator (d: state_dict)
: A.validate_with_action_read #B.base_t #B.len_t #B.pos_t
    (It.as_parser (smoke_typ d)) d false false (It.as_vspec "SmokeTyp" (smoke_typ d))
= It.as_validator B.error_handler_macro "SmokeTyp" (smoke_typ d)
