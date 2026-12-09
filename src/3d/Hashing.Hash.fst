module Hashing.Hash
open Hashing.Op
open HashingOptions

type c_files = {
    wrapper_h: option string;
    wrapper_c: option string;
    h: string;
    c: string;
    assertions: option string;
  }

let hash f opt_c =
  let h = hash_init () in
  hash_string h Version.everparse_version;
  hash_string h Version.fstar_commit;
  // Hashes are specific to the selected API.
  begin match Options.Base.get_api () with
  | ApiPulse ->
    hash_string h (if Options.Base.get_windows_boolean ()
                   then "--api pulse --windows_boolean"
                   else "--api pulse")
  | ApiLowstar -> hash_string h "--api lowstar"
  end;
  hash_file h f;
  begin match opt_c with
  | None -> hash_bool h false
  | Some c ->
     hash_bool h true;
     hash_file_option h c.wrapper_h;
     hash_file_option h c.wrapper_c;
     hash_file h c.h;
     hash_file h c.c;
     begin match c.assertions with
     | None ->
        hash_bool h false
     | Some assertions ->
        hash_bool h true;
        hash_file h assertions
     end
  end;
  hash_finish h

let c_comment_intro = "EverParse checksum hash"

let hash_as_comment file =
  let h = hash file None in
  c_comment_intro ^ ":" ^ h

type check_inplace_hashes_t =
  | AllHashes of c_files
  | OneHash of string

(* this function implements `--check_hashes inplace` *)
let check_inplace_hashes_on f file_3d files_c =
  let h = hash file_3d None in
  match files_c with
  | OneHash c_file -> f h c_file
  | AllHashes files_c ->
    List.for_all (f h) (
      files_c.c ::
      files_c.h ::
      begin match files_c.wrapper_c with
      | None -> []
      | Some w -> [w]
      end @
      begin match files_c.wrapper_h with
      | None -> []
      | Some w -> [w]
      end @
      begin match files_c.assertions with
      | None -> []
      | Some assertions -> [assertions]
      end
    )

let check_inplace_hash
     f file_3d_file_c
  =
  let eqstr' () : FStar.All.ML (s: string { String.length s == 1 }) =
    assert_norm (String.length "=" == 1);
    "="
  in
  let eqstr = eqstr' () in
  match String.split [String.index eqstr 0] file_3d_file_c with
  | [file_3d; file_c] ->
     if check_inplace_hashes_on f file_3d (OneHash file_c)
     then begin
         FStar.IO.print_string (Printf.sprintf "EverParse check_inplace_hash succeeded on %s\n" file_3d)
       end else begin
         FStar.IO.print_string (Printf.sprintf "EverParse check_inplace_hash failed on %s\n" file_3d);
         FStar.All.exit 255
       end
  | _ -> FStar.All.failwith "check_inplace_hash: expected file.3d=file.h"

(* this function implements `--check_inplace_hash A.3d=A.c --check_inplace_hash B.3d=B.c` *)
let check_inplace_hashes f = List.iter (check_inplace_hash f)

let hashed_files
      (out_dir: string)
      (modul: string)
: FStar.All.ML _
  =
  {
    c = OS.concat out_dir (Printf.sprintf "%s.c" modul);
    h = OS.concat out_dir (Printf.sprintf "%s.h" modul);
    wrapper_c =
      begin
        let w = OS.concat out_dir (Printf.sprintf "%sWrapper.c" modul) in
        if OS.file_exists w
        then Some w
        else None
      end;
    wrapper_h =
      begin
        let w = OS.concat out_dir (Printf.sprintf "%sWrapper.h" modul) in
        if OS.file_exists w
        then Some w
        else None
      end;
    assertions =
      begin
        let assertions = OS.concat out_dir (Printf.sprintf "%sStaticAssertions.c" modul) in
        if OS.file_exists assertions
        then Some assertions
        else None
      end;
  }

let check_hash
  load_hash
  f opt_c f_json
=
  match load_hash f_json (opt_c = None) with
  | None ->
     FStar.IO.print_string (Printf.sprintf "No hashes found in %s for %s\n" f_json f);
     false
  | Some h0 ->
     let h = hash f opt_c in
     let res = (h0 = h) in
     if not res
     then FStar.IO.print_string (Printf.sprintf "%s hash check failed for %s from %s\nOriginal: %s\nComputed: %s\n" (if opt_c = None then "weak" else "strong") f f_json h0 h);
     res

let check_hashes
      check_inplace_hashes_f
      load_hash
      (ch: check_hashes_t)
      (out_dir: string)
      (file, modul)
  =
  let c = hashed_files out_dir modul in
  match ch with
  | InplaceHashes ->
     check_inplace_hashes_on check_inplace_hashes_f file (AllHashes c)
  | _ ->
     let json = OS.concat out_dir (Printf.sprintf "%s.json" modul) in
     if check_hash load_hash file None json
     then (
       if is_weak ch
       then true
       else (
         let c = hashed_files out_dir modul in
         check_hash load_hash file (Some c) json
     ))
     else false

let check_all_hashes
      check_inplace_hashes_f load_hash
      (ch: check_hashes_t)
      (out_dir: string)
      (files_and_modules: list (string & string))
    : FStar.All.ML unit
  = if List.for_all (check_hashes check_inplace_hashes_f load_hash ch out_dir) files_and_modules
    then FStar.IO.print_string "EverParse check_hashes succeeded!\n"
    else begin
        FStar.IO.print_string "EverParse check_hashes failed\n";
        FStar.All.exit 255
      end
