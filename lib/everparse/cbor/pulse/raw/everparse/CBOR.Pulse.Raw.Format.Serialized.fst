module CBOR.Pulse.Raw.Format.Serialized
friend CBOR.Pulse.Raw.Format.Match
open CBOR.Pulse.Raw.Iterator.Base
include CBOR.Pulse.Raw.Match
open Pulse.Lib.Pervasives
open Pulse.Lib.Trade
module SZ = FStar.SizeT
module U64 = FStar.UInt64
#lang-pulse
open CBOR.Spec.Raw.Base
open CBOR.Pulse.Raw.Iterator
open CBOR.Pulse.Raw.EverParse.Iterator
open Pulse.Lib.Slice open Pulse.Lib.Pervasives open Pulse.Lib.Trade
open CBOR.Spec.Raw.EverParse
open CBOR.Pulse.Raw.EverParse.Format
open LowParse.Pulse.Combinators
open CBOR.Pulse.Raw.EverParse.Serialized.Base

module Trade = Pulse.Lib.Trade.Util

ghost
fn cbor_match_serialized_tagged_elim
  (c: cbor_serialized)
  (pm: perm)
  (r: raw_data_item { Tagged? r })
  requires
    cbor_match_serialized_tagged c pm r
  ensures exists* pm' .
    pts_to_serialized serialize_raw_data_item (to_slice c.cbor_serialized_payload) #pm' (Tagged?.v r) **
    trade
      (pts_to_serialized serialize_raw_data_item (to_slice c.cbor_serialized_payload) #pm' (Tagged?.v r))
      (cbor_match_serialized_tagged c pm r)
{
  unfold (cbor_match_serialized_tagged c pm r);
  unfold (cbor_match_serialized_payload_tagged (to_slice c.cbor_serialized_payload) (pm `perm_mul` c.cbor_serialized_perm) (Tagged?.v r));
  with pm' . assert (pts_to_serialized serialize_raw_data_item (to_slice c.cbor_serialized_payload) #pm' (Tagged?.v r));
  intro
    (Trade.trade
      (pts_to_serialized serialize_raw_data_item (to_slice c.cbor_serialized_payload) #pm' (Tagged?.v r))
      (cbor_match_serialized_tagged c pm r)
    )
    #emp
    fn _
  {
    fold (cbor_match_serialized_payload_tagged (to_slice c.cbor_serialized_payload) (pm `perm_mul` c.cbor_serialized_perm) (Tagged?.v r));
    fold (cbor_match_serialized_tagged c pm r);
  };
}

fn cbor_match_serialized_tagged_get_payload
  (c: cbor_serialized)
  (#pm: perm)
  (#r: Ghost.erased raw_data_item { Tagged? r })
  requires cbor_match_serialized_tagged c pm r
  returns res: cbor_raw
  ensures
    cbor_match 1.0R res (Tagged?.v r) **
    trade
      (cbor_match 1.0R res (Tagged?.v r))
      (cbor_match_serialized_tagged c pm r) **
    pure (~ (CBOR_Case_Array? res \/ CBOR_Case_Map? res \/ CBOR_Case_Tagged? res))
{
  cbor_match_serialized_tagged_elim c pm r;
  let res = cbor_read (to_slice c.cbor_serialized_payload);
  Trade.trans _ _ (cbor_match_serialized_tagged c pm r);
  res
}

module LP = LowParse.Pulse.VCList

ghost
fn cbor_match_serialized_array_elim
  (c: cbor_serialized)
  (pm: perm)
  (r: raw_data_item { Array? r })
  requires
    cbor_match_serialized_array c pm r
  ensures exists* pm' .
    pts_to_serialized (LP.serialize_nlist (U64.v (Array?.len r).value) serialize_raw_data_item) (to_slice c.cbor_serialized_payload) #pm' (Array?.v r) **
    trade
      (pts_to_serialized (LP.serialize_nlist (U64.v (Array?.len r).value) serialize_raw_data_item) (to_slice c.cbor_serialized_payload) #pm' (Array?.v r))
      (cbor_match_serialized_array c pm r) **
    pure (c.cbor_serialized_header == Array?.len r)
{
  unfold (cbor_match_serialized_array c pm r);
  unfold (cbor_match_serialized_payload_array (to_slice c.cbor_serialized_payload) (pm `perm_mul` c.cbor_serialized_perm) (Array?.v r));
  with pm' . assert (pts_to_serialized (LP.serialize_nlist (U64.v (Array?.len r).value)  serialize_raw_data_item) (to_slice c.cbor_serialized_payload) #pm' (Array?.v r));
  intro
    (Trade.trade
      (pts_to_serialized (LP.serialize_nlist (U64.v (Array?.len r).value)  serialize_raw_data_item) (to_slice c.cbor_serialized_payload) #pm' (Array?.v r))
      (cbor_match_serialized_array c pm r)
    )
    #emp
    fn _
  {
    fold (cbor_match_serialized_payload_array (to_slice c.cbor_serialized_payload) (pm `perm_mul` c.cbor_serialized_perm) (Array?.v r));
    fold (cbor_match_serialized_array c pm r);
  };
}

fn cbor_serialized_array_item
  (c: cbor_serialized)
  (i: U64.t)
  (#pm: perm)
  (#r: Ghost.erased raw_data_item { Array? r })
requires
    (cbor_match_serialized_array c pm r **
      pure (U64.v i < List.Tot.length (Array?.v r))
    )
returns res: cbor_raw
ensures exists* y .
      cbor_match 1.0R res y **
      trade
        (cbor_match 1.0R res y)
        (cbor_match_serialized_array c pm r) **
      pure (
        U64.v i < List.Tot.length (Array?.v r) /\
        List.Tot.index (Array?.v r) (U64.v i) == y
      )
{
  cbor_match_serialized_array_elim c pm r;
  with pm' . assert (pts_to_serialized (LowParse.Pulse.VCList.serialize_nlist (U64.v (Array?.len r).value) serialize_raw_data_item) (to_slice c.cbor_serialized_payload) #pm' (Array?.v r));
  LowParse.Pulse.Base.pts_to_serialized_length (LowParse.Pulse.VCList.serialize_nlist (U64.v (Array?.len r).value) serialize_raw_data_item) (to_slice c.cbor_serialized_payload);
  LowParse.Spec.VCList.parse_nlist_kind_low (U64.v (Array?.len r).value) parse_raw_data_item_kind;
  assert_norm (parse_raw_data_item_kind.parser_kind_low == 1);
  SZ.fits_lte (U64.v i) (SZ.v (len (to_slice c.cbor_serialized_payload)));
  let j : SZ.t = SZ.uint64_to_sizet i;
  let elt = LowParse.Pulse.VCList.nlist_nth _ (jump_raw_data_item ()) (U64.v (Array?.len r).value) (to_slice c.cbor_serialized_payload) j;
  Trade.trans _ _ (cbor_match_serialized_array c pm r);
  let res = cbor_read elt;
  Trade.trans _ _ (cbor_match_serialized_array c pm r);
  res
}

let cbor_serialized_array_iterator_match = cbor_raw_serialized_iterator_match serialize_raw_data_item


fn cbor_serialized_array_iterator_init
  (c: cbor_serialized)
  (#pm: perm)
  (#r: Ghost.erased raw_data_item { Array? r })
requires
    (cbor_match_serialized_array c pm r)
returns res: cbor_raw_serialized_iterator
ensures
    (exists* p .
      cbor_serialized_array_iterator_match p res (Array?.v r) **
      trade
        (cbor_serialized_array_iterator_match p res (Array?.v r))
        (cbor_match_serialized_array c pm r)
    )
{
  cbor_match_serialized_array_elim c pm r;
  with p . assert (
    (pts_to_serialized (LowParse.Spec.VCList.serialize_nlist (U64.v (Array?.len (Ghost.reveal r)).value)
          serialize_raw_data_item)
      (to_slice c.cbor_serialized_payload)
      #p
      (Array?.v (Ghost.reveal r)))
  );
  let res : cbor_raw_serialized_iterator = {
    s = c.cbor_serialized_payload;
    p = 1.0R;
    glen = Ghost.hide (U64.v (Array?.len r).value);
    len = c.cbor_serialized_header.value;
  };
  assert (pure (p *. res.p == p));
  Trade.rewrite_with_trade
    (pts_to_serialized (LowParse.Spec.VCList.serialize_nlist (U64.v (Array?.len (Ghost.reveal r)).value)
          serialize_raw_data_item)
      (to_slice c.cbor_serialized_payload)
      #p
      (Array?.v (Ghost.reveal r)))
    (pts_to_serialized (LowParse.Spec.VCList.serialize_nlist (Ghost.reveal res.glen)
          serialize_raw_data_item)
      (to_slice res.s)
      #p
      (Array?.v (Ghost.reveal r))      
  )
  ;
  Trade.trans _ _ (cbor_match_serialized_array c pm r);
  cbor_raw_serialized_iterator_fold serialize_raw_data_item p res (Array?.v r);
  LowParse.Pulse.VCList.trade_trans_nounify _ _ _ (cbor_match_serialized_array c pm r);
  fold (cbor_serialized_array_iterator_match p res (Array?.v r));
  with _pm' . rewrite
    trade (cbor_raw_serialized_iterator_match serialize_raw_data_item
          _pm'
          res
          (Array?.v r))
      (cbor_match_serialized_array c pm r)
    as trade (cbor_serialized_array_iterator_match _pm' res (Array?.v r))
      (cbor_match_serialized_array c pm r)
    ;
  res
}

let cbor_serialized_array_iterator_is_empty = cbor_raw_serialized_iterator_is_empty _

let cbor_serialized_array_iterator_length = cbor_raw_serialized_iterator_length _

inline_for_extraction
fn cbor_serialized_array_iterator_next_cont (_: unit)
: cbor_raw_serialized_iterator_next_cont #cbor_raw #raw_data_item #parse_raw_data_item_kind #parse_raw_data_item serialize_raw_data_item cbor_match
= (x: _) (#pm: _) (#v: _) {
  cbor_read x
}

let cbor_serialized_array_iterator_next _ = cbor_raw_serialized_iterator_next _ (jump_raw_data_item ()) cbor_match (cbor_serialized_array_iterator_next_cont ())

inline_for_extraction
fn cbor_serialized_array_iterator_next_cont_with_depth (n: Ghost.erased nat) (_: unit)
: cbor_raw_serialized_iterator_next_cont #cbor_raw #raw_data_item #parse_raw_data_item_kind #parse_raw_data_item serialize_raw_data_item (cbor_match_with_depth n)
= (x: _) (#pm: _) (#v: _) {
  let res = cbor_read x;
  cbor_match_with_depth_intro_noninline n 1.0R res v;
  Trade.trans _ _ (pts_to_serialized serialize_raw_data_item x #pm v);
  res
}

let cbor_serialized_array_iterator_next_with_depth (n: Ghost.erased nat) = cbor_raw_serialized_iterator_next _ (jump_raw_data_item ()) (cbor_match_with_depth n) (cbor_serialized_array_iterator_next_cont_with_depth n ())

let cbor_serialized_array_iterator_truncate = cbor_raw_serialized_iterator_truncate serialize_raw_data_item

let cbor_serialized_array_iterator_share = cbor_raw_serialized_iterator_share serialize_raw_data_item

let cbor_serialized_array_iterator_gather = cbor_raw_serialized_iterator_gather serialize_raw_data_item

let cbor_serialized_map_iterator_match = cbor_raw_serialized_iterator_match (serialize_nondep_then serialize_raw_data_item serialize_raw_data_item)

module LP = LowParse.Pulse.VCList

ghost
fn cbor_match_serialized_map_elim
  (c: cbor_serialized)
  (pm: perm)
  (r: raw_data_item { Map? r })
  requires
    cbor_match_serialized_map c pm r
  ensures exists* pm' .
    pts_to_serialized (LP.serialize_nlist (U64.v (Map?.len r).value) (serialize_nondep_then serialize_raw_data_item serialize_raw_data_item)) (to_slice c.cbor_serialized_payload) #pm' (Map?.v r) **
    trade
      (pts_to_serialized (LP.serialize_nlist (U64.v (Map?.len r).value) (serialize_nondep_then serialize_raw_data_item serialize_raw_data_item)) (to_slice c.cbor_serialized_payload) #pm' (Map?.v r))
      (cbor_match_serialized_map c pm r) **
    pure (c.cbor_serialized_header == Map?.len r)
{
  unfold (cbor_match_serialized_map c pm r);
  unfold (cbor_match_serialized_payload_map (to_slice c.cbor_serialized_payload) (pm `perm_mul` c.cbor_serialized_perm) (Map?.v r));
  with pm' . assert (pts_to_serialized (LP.serialize_nlist (U64.v (Map?.len r).value)  (serialize_nondep_then serialize_raw_data_item serialize_raw_data_item)) (to_slice c.cbor_serialized_payload) #pm' (Map?.v r));
  intro
    (Trade.trade
      (pts_to_serialized (LP.serialize_nlist (U64.v (Map?.len r).value)  (serialize_nondep_then serialize_raw_data_item serialize_raw_data_item)) (to_slice c.cbor_serialized_payload) #pm' (Map?.v r))
      (cbor_match_serialized_map c pm r)
    )
    #emp
    fn _
  {
    fold (cbor_match_serialized_payload_map (to_slice c.cbor_serialized_payload) (pm `perm_mul` c.cbor_serialized_perm) (Map?.v r));
    fold (cbor_match_serialized_map c pm r);
  };
}

fn cbor_serialized_map_iterator_init
  (c: cbor_serialized)
  (#pm: perm)
  (#r: Ghost.erased raw_data_item { Map? r })
requires
    (cbor_match_serialized_map c pm r)
returns res: cbor_raw_serialized_iterator
ensures
    (exists* p .
      cbor_serialized_map_iterator_match p res (Map?.v r) **
      trade
        (cbor_serialized_map_iterator_match p res (Map?.v r))
        (cbor_match_serialized_map c pm r)
    )
{
  cbor_match_serialized_map_elim c pm r;
  with p . assert (
    (pts_to_serialized (LowParse.Spec.VCList.serialize_nlist (U64.v (Map?.len (Ghost.reveal r)).value)
          (serialize_nondep_then serialize_raw_data_item serialize_raw_data_item))
      (to_slice c.cbor_serialized_payload)
      #p
      (Map?.v (Ghost.reveal r)))
  );
  let res : cbor_raw_serialized_iterator = {
    s = c.cbor_serialized_payload;
    p = 1.0R;
    glen = Ghost.hide (U64.v (Map?.len r).value);
    len = c.cbor_serialized_header.value;
  };
  Trade.rewrite_with_trade
    (pts_to_serialized (LowParse.Spec.VCList.serialize_nlist (U64.v (Map?.len (Ghost.reveal r)).value)
          (serialize_nondep_then serialize_raw_data_item serialize_raw_data_item))
      (to_slice c.cbor_serialized_payload)
      #p
      (Map?.v (Ghost.reveal r)))
    (pts_to_serialized (LowParse.Spec.VCList.serialize_nlist (Ghost.reveal res.glen)
          (serialize_nondep_then serialize_raw_data_item serialize_raw_data_item))
      (to_slice res.s)
      #p
      (Map?.v (Ghost.reveal r))      
  )
  ;
  Trade.trans _ _ (cbor_match_serialized_map c pm r);
  cbor_raw_serialized_iterator_fold (serialize_nondep_then serialize_raw_data_item serialize_raw_data_item) p res (Map?.v r);
  LowParse.Pulse.VCList.trade_trans_nounify _ _ _ (cbor_match_serialized_map c pm r);
  fold (cbor_serialized_map_iterator_match p res (Map?.v r));
  with _pm' . rewrite
    trade (cbor_raw_serialized_iterator_match (serialize_nondep_then serialize_raw_data_item
              serialize_raw_data_item)
          _pm'
          res
          (Map?.v r))
      (cbor_match_serialized_map c pm r)
    as trade (cbor_serialized_map_iterator_match _pm' res (Map?.v r))
      (cbor_match_serialized_map c pm r)
    ;
  res
}

let cbor_serialized_map_iterator_is_empty = cbor_raw_serialized_iterator_is_empty _

module LPC = LowParse.Pulse.Combinators

inline_for_extraction
fn cbor_serialized_map_iterator_next_cont (_: unit)
: cbor_raw_serialized_iterator_next_cont #cbor_map_entry #(raw_data_item & raw_data_item) #(and_then_kind parse_raw_data_item_kind parse_raw_data_item_kind) #(nondep_then parse_raw_data_item parse_raw_data_item) (serialize_nondep_then serialize_raw_data_item serialize_raw_data_item) cbor_match_map_entry
= (x: _) (#pm: _) (#v: _) {
  let s1, s2 = LPC.split_nondep_then
    serialize_raw_data_item
    (jump_raw_data_item ())
    serialize_raw_data_item
    x;
  unfold (LPC.split_nondep_then_post serialize_raw_data_item serialize_raw_data_item x pm v (s1, s2));
  unfold (LPC.split_nondep_then_post' serialize_raw_data_item serialize_raw_data_item x pm v s1 s2);
  with v1 . assert (pts_to_serialized serialize_raw_data_item s1 #pm v1);
  with v2 . assert (pts_to_serialized serialize_raw_data_item s2 #pm v2);
  let res1 = cbor_read s1;
  let res2 = cbor_read s2;
  Trade.prod _ (pts_to_serialized serialize_raw_data_item s1 #pm v1) _ (pts_to_serialized serialize_raw_data_item s2 #pm v2);
  Trade.trans _ _ (pts_to_serialized (serialize_nondep_then serialize_raw_data_item serialize_raw_data_item) x #pm v);
  let res : cbor_map_entry = {
    cbor_map_entry_key = res1;
    cbor_map_entry_value = res2;
  };
  Trade.rewrite_with_trade
    (cbor_match 1.0R res1 v1 ** cbor_match 1.0R res2 v2)
    (cbor_match_map_entry 1.0R res v);
  Trade.trans _ _ (pts_to_serialized (serialize_nondep_then serialize_raw_data_item serialize_raw_data_item) x #pm v);
  res
}

let cbor_serialized_map_iterator_next _ = cbor_raw_serialized_iterator_next _ (jump_nondep_then (jump_raw_data_item ()) (jump_raw_data_item ())) cbor_match_map_entry (cbor_serialized_map_iterator_next_cont ())

inline_for_extraction
fn cbor_serialized_map_iterator_next_cont_with_depth (n: Ghost.erased nat) (_: unit)
: cbor_raw_serialized_iterator_next_cont #cbor_map_entry #(raw_data_item & raw_data_item) #(and_then_kind parse_raw_data_item_kind parse_raw_data_item_kind) #(nondep_then parse_raw_data_item parse_raw_data_item) (serialize_nondep_then serialize_raw_data_item serialize_raw_data_item) (cbor_match_map_entry_with_depth n)
= (x: _) (#pm: _) (#v: _) {
  let s1, s2 = LPC.split_nondep_then
    serialize_raw_data_item
    (jump_raw_data_item ())
    serialize_raw_data_item
    x;
  unfold (LPC.split_nondep_then_post serialize_raw_data_item serialize_raw_data_item x pm v (s1, s2));
  unfold (LPC.split_nondep_then_post' serialize_raw_data_item serialize_raw_data_item x pm v s1 s2);
  with v1 . assert (pts_to_serialized serialize_raw_data_item s1 #pm v1);
  with v2 . assert (pts_to_serialized serialize_raw_data_item s2 #pm v2);
  let res1 = cbor_read s1;
  let res2 = cbor_read s2;
  cbor_match_with_depth_intro_noninline n 1.0R res1 v1;
  Trade.trans _ _ (pts_to_serialized serialize_raw_data_item s1 #pm v1);
  cbor_match_with_depth_intro_noninline n 1.0R res2 v2;
  Trade.trans _ _ (pts_to_serialized serialize_raw_data_item s2 #pm v2);
  Trade.prod _ (pts_to_serialized serialize_raw_data_item s1 #pm v1) _ (pts_to_serialized serialize_raw_data_item s2 #pm v2);
  Trade.trans _ _ (pts_to_serialized (serialize_nondep_then serialize_raw_data_item serialize_raw_data_item) x #pm v);
  let res : cbor_map_entry = {
    cbor_map_entry_key = res1;
    cbor_map_entry_value = res2;
  };
  Trade.rewrite_with_trade
    (cbor_match_with_depth n 1.0R res1 v1 ** cbor_match_with_depth n 1.0R res2 v2)
    (cbor_match_map_entry_with_depth n 1.0R res v);
  Trade.trans _ _ (pts_to_serialized (serialize_nondep_then serialize_raw_data_item serialize_raw_data_item) x #pm v);
  res
}

let cbor_serialized_map_iterator_next_with_depth (n: Ghost.erased nat) = cbor_raw_serialized_iterator_next _ (jump_nondep_then (jump_raw_data_item ()) (jump_raw_data_item ())) (cbor_match_map_entry_with_depth n) (cbor_serialized_map_iterator_next_cont_with_depth n ())

let cbor_serialized_map_iterator_share = cbor_raw_serialized_iterator_share (serialize_nondep_then serialize_raw_data_item serialize_raw_data_item)

let cbor_serialized_map_iterator_gather = cbor_raw_serialized_iterator_gather (serialize_nondep_then serialize_raw_data_item serialize_raw_data_item)
