# Pulse variant of share/everparse/tests/3d/lowstar.
#
# Same .3d inputs, but generated against the Pulse combinator backend
# (lib/everparse/3d) with --api pulse, and verified with F*.
#
# --batch runs generation, F* verification, and Custard direct-C extraction.
# The generated C is then compiled with
# -Wall -Wextra -Werror through EverParse's own lib/everparse/3d/Makefile.basic,
# and the
# C++ driver test.cpp is linked against it and run.

ifeq (,$(EVERPARSE_HOME))
  EVERPARSE_HOME := $(realpath ../../../..)
endif
ifeq ($(OS),Windows_NT)
  EVERPARSE_HOME := $(shell cygpath -m "$(EVERPARSE_HOME)")
endif
export EVERPARSE_HOME

include $(EVERPARSE_HOME)/lib/everparse/fstar.Makefile
PYTHON ?= python3

3D=$(EVERPARSE_HOME)/bin/everparse-3d.exe $(if $(FSTAR_EXE),--fstar "$(FSTAR_EXE)") --api pulse $(if $(Z3_EXE),--z3_executable "$(Z3_EXE)")

CC ?= cc
CXX ?= c++
OUT_DIR=out.pulse
ELF_DIR=out.elf.pulse
CLEANUP_DIR=out.cleanup.pulse
INPLACE_DIR=out.inplace-hash.pulse
Z3TESTGEN_DIR=out.z3-testgen.pulse

exclude_modules :=
ifeq ($(OS),Windows_NT)
  # UlongToPtr is defined in Windows DLLs, conflicts with those examples
  exclude_modules := FineGrainedProbe FineGrainedProbeSpecialize \
    Specialize2 Specialize3 Specialize5 Specialize6
endif

positive_tests := $(filter-out $(wildcard FAIL*.3d) $(addsuffix .3d,$(exclude_modules)),$(wildcard *.3d))
negative_tests := $(wildcard FAIL*.3d)

# Tests whose generated code does not yet survive Custard C extraction under
# --api pulse. They still go through generation and F* verification, but not the C
# stages. (Currently empty: all tests extract.)
no_extract_tests :=

# Tests that exist only in this --api pulse corpus, not in share/everparse/tests/3d/lowstar.
# They are built by their own --batch run (pulse-only-test), not with
# $(batch_tests): 3d numbers anonymous fields with a counter shared by the whole
# batch, so adding a module to the batch renames fields (and thus the field
# names reported to error handlers) in the modules processed after it, and
# $(OUT_DIR) must stay comparable with lowstar/out.batch (see pulse-lowstar-diff).
# Issue382 is a Custard C extraction-time test (issue #382).
pulse_only_tests := Issue382.3d
PULSE_ONLY_DIR=out.pulse.only

batch_tests := $(filter-out $(no_extract_tests) $(pulse_only_tests),$(positive_tests))
verify_only_tests := $(filter $(no_extract_tests),$(positive_tests))

VERIFY_DIR=out.pulse.verify

# The exact set of files --cleanup is expected to leave behind. This is now
# literally the Low* set from share/everparse/tests/3d/lowstar: as there, the runtime is a shipped
# library (lib/everparse/3d/runtime/<backend>/EverParse.h), so --no_copy_everparse_h
# leaves no EverParse.h behind -- and there is no EverParse.c and no internal/
# directory either.
positive_tests_nosuffix := $(basename $(positive_tests))
modules_or_wrappers := $(positive_tests_nosuffix) $(addsuffix Wrapper,$(positive_tests_nosuffix))
modules_static_assertions := $(addsuffix StaticAssertions.c, TestFieldPtr Align)
modules_auto_static_assertions := $(addsuffix AutoStaticAssertions.c, $(filter-out $(exclude_modules),Align Specialize2 Specialize3 Specialize5 Specialize6 FineGrainedProbe FineGrainedProbeSpecialize))
module_extern_apis := $(addsuffix _ExternalAPI.h, $(filter-out $(exclude_modules),Specialize2 Specialize3 Specialize5 Specialize6 FineGrainedProbe FineGrainedProbeSpecialize))
# Modules with `output' types and :act entrypoints.
module_output_types := $(addprefix Issue382_, ExternalAPI.h ExternalTypedefs.h ExternalTypes.h OutputTypes.c OutputTypesDefs.h)
clean_out_files := \
	$(addsuffix .c,$(modules_or_wrappers)) \
	$(modules_static_assertions) \
	$(modules_auto_static_assertions) \
	$(addsuffix .h,$(modules_or_wrappers)) \
	$(module_extern_apis) \
	$(module_output_types)

# Two groups of comparable cost, mirroring corpus-test and subdirs-test in
# share/everparse/tests/3d/lowstar, so that CI can run them as separate jobs
# (the root 3d-pulse-corpus-test and 3d-pulse-subdirs-test).
all: pulse-corpus-test pulse-subdirs-test

pulse-corpus-test: pulse-test pulse-only-test pulse-test-negative pulse-cleanup-test pulse-inplace-hash-test \
	pulse-comments-test pulse-renamelet-test \
	elf-test \
	pulse-module-name-c-test \
	api-option-test native-c-test boolean-abi-test

pulse-subdirs-test: pulse-z3-testgen-test pulse-z3-testgen-probe-test \
	pulse-subdirs

.PHONY: pulse-corpus-test pulse-subdirs-test

api-option-test:
	$(PYTHON) api_option_test.py "$(EVERPARSE_HOME)/bin/everparse-3d.exe" "$(FSTAR_EXE)"

.PHONY: api-option-test

native-c-test:
	$(PYTHON) native_c_test.py "$(EVERPARSE_HOME)/bin/everparse-3d.exe" "$(FSTAR_EXE)" "$(MAKE)"

.PHONY: native-c-test

boolean-abi-test:
	$(PYTHON) boolean_abi_test.py "$(EVERPARSE_HOME)/bin/everparse-3d.exe" "$(FSTAR_EXE)"

.PHONY: boolean-abi-test

# Subdirectories with their own build. Only those already ported to --api pulse are
# listed; the rest were copied from share/everparse/tests/3d/lowstar and still drive the Low*
# backend, so building them here would prove nothing.
#
# extern, static and funptr are the only tests that select an --input_stream
# other than buffer, so they are what exercises those two backends, including
# field_ptr_after, end to end -- each builds a test program against a
# hand-written client stream and runs it. funptr additionally reaches every
# stream operation through a function pointer, so none of them is resolved at
# link time. modules covers multi-module input,
# output_types covers output types and their external actions, and the rest
# cover individual frontend options.
#
# probe and probe_error_handler_macro exercise probes end to end: a
# hand-written client that both copies into and repoints the copy buffer, plus
# z3 test-case generation on the same grammar.
#
# field_ptr checks at runtime that field_ptr, field_pos_64 and field_pos_32
# report the start offset of the annotated field.
#
# output_state_name is compile-only: it checks that a mutable output parameter
# named `output_state` does not collide with the Pulse backend's own generated
# output state, which used to make the generated F* fail to typecheck.
#
# field_pos_32_backend is generation-only: it pins which input-stream backends
# accept field_pos_32 (buffer only, as in Low*) and field_pos_64 (all of them).
#
# copy_buffer_backend pins that EVERPARSE_COPY_BUFFER_T itself is *not*
# input-stream-specific -- it must work on all three, as it does in Low* --
# while probing stays buffer-only. Its positive half is --batch, because the
# regression it guards against was only visible to F*.
#
# check_complete runs the --complete_wrappers `Complete' wrappers. The Pulse
# validators report how far they got through a `size_t *pos' out-parameter
# rather than in their result code, so the generated trailing-bytes check is
# not the Low* one, and only running it pins that it agrees.
#
# spec is proof-only: it verifies hand-written F* client theorems about the
# actions of generated validators (field_pos, field_ptr, :check, arrays,
# extern actions, output setters, probes, field_ptr_after) against the
# functional specification of actions, and checks with expect_failure that
# wrong claims are rejected.
pulse_subdirs := extern static modules output_types exttype save_hashes \
  use_error_handler_macro funptr ifdefs iter tcpip goto_return \
  probe field_ptr output_state_name field_pos_32_backend copy_buffer_backend \
  check_complete error_code c_style_options spec wrapper_error_code

# Mirrors the guard in share/everparse/tests/3d/lowstar/Makefile. The specialize_* tests do not
# build on Windows because of a UlongToPtr conflict, and
# probe_error_handler_macro runs a Z3TestGen-generated checker that includes
# <sys/mman.h>, which native Windows does not provide.
ifneq ($(OS),Windows_NT)
pulse_subdirs += specialize_test specialize_test2 \
  specialize_test_error_handler_macro specialize_tagged_union_array \
  probe_error_handler_macro
endif

.PHONY: pulse-subdirs $(pulse_subdirs)
pulse-subdirs: $(pulse_subdirs)

$(pulse_subdirs):
	+$(MAKE) -C $@

.PHONY: all pulse-test pulse-test-negative pulse-batch pulse-cc pulse-verify clean clean-files
.PHONY: pulse-cleanup-test pulse-inplace-hash-test elf-test pulse-z3-testgen-test pulse-z3-testgen-probe-test
.PHONY: pulse-comments-test pulse-renamelet-test

# Generation, F* verification and Custard extraction to C, in one go, then a
# second pass checking that regenerating the sources yields the same strong
# hashes as the ones just saved.
pulse-batch:
	mkdir -p $(OUT_DIR)
	$(3D) --odir $(OUT_DIR) --batch --save_hashes $(batch_tests)
	$(3D) --odir $(OUT_DIR) --batch --check_hashes strong $(batch_tests)

# Compile everything Custard produced, to check the generated C is well-formed
# and that the wrappers agree with the validators' ABI. We go through the
# lib/everparse/3d/Makefile.basic, so that the generated code is held to the
# same -Wall -Wextra -Werror standard as in share/everparse/tests/3d/lowstar. USER_TARGET=test has
# no recipe: it just forces every object to be built.
pulse-cc: pulse-batch
	+$(MAKE) -C $(OUT_DIR) -f $(EVERPARSE_HOME)/lib/everparse/3d/Makefile.basic USER_TARGET=test USER_CFLAGS='-Wno-ignored-qualifiers -I $(CURDIR)'
	$(CXX) -o test-cpp.pulse.exe -I $(OUT_DIR) test.cpp $(addprefix $(OUT_DIR)/, ArithmeticWrapper.o Arithmetic.o)
	./test-cpp.pulse.exe

# The remaining tests: generation plus F* verification only.
pulse-verify:
	test -n "$(strip $(verify_only_tests))" || exit 0 ; \
	mkdir -p $(VERIFY_DIR) && \
	$(3D) --odir $(VERIFY_DIR) --no_batch --no_copy_everparse_h $(verify_only_tests)
	test -n "$(strip $(verify_only_tests))" || exit 0 ; \
	set -e ; \
	for f in $(VERIFY_DIR)/*.fsti ; do \
	  echo "  [VERIFY] $$f" ; \
	  $(3D) --odir $(VERIFY_DIR) --__micro_step verify $$f ; \
	done ; \
	for f in $(VERIFY_DIR)/*.fst ; do \
	  echo "  [VERIFY] $$f" ; \
	  $(3D) --odir $(VERIFY_DIR) --__micro_step verify $$f ; \
	done

pulse-test: pulse-cc pulse-verify

# See pulse_only_tests above. Same stages as pulse-batch and pulse-cc.
pulse-only-test:
	mkdir -p $(PULSE_ONLY_DIR)
	$(3D) --odir $(PULSE_ONLY_DIR) --batch $(pulse_only_tests)
	+$(MAKE) -C $(PULSE_ONLY_DIR) -f $(EVERPARSE_HOME)/lib/everparse/3d/Makefile.basic USER_TARGET=test USER_CFLAGS='-Wno-ignored-qualifiers -I $(CURDIR)'

.PHONY: pulse-only-test

# Build and link the C++ ELF test driver against the --api pulse-generated ELF
# parser. As in share/everparse/tests/3d/lowstar, it is not run: it needs an ELF file to read.
elf-test: ELF.3d
	mkdir -p $(ELF_DIR)
	$(3D) --odir $(ELF_DIR) --batch ELF.3d
	$(CXX) -o $(ELF_DIR)/elf-test -I $(ELF_DIR) $(addprefix $(ELF_DIR)/, ELF.c ELFWrapper.c) TestELF.cpp

# --cleanup must leave behind exactly the C artifacts and nothing else: no .fst,
# .checked, .cui or Custard staging files.
pulse-cleanup-test:
	mkdir -p $(CLEANUP_DIR)
	env EVERPARSE_FSTAR_OPTIONS='$(EVERPARSE_FSTAR_OPTIONS) --admit_smt_queries true' $(3D) --odir $(CLEANUP_DIR) --batch --cleanup --skip_c_makefiles --no_copy_everparse_h $(positive_tests)
	test "$$(ls $(CLEANUP_DIR) | sort)" = "$$(for f in $(clean_out_files) ; do echo $$f ; done | sort)"

echo-clean-out-files:
	echo "$$(for f in $(clean_out_files) ; do echo $$f ; done | sort)"

echo-out-files:
	echo "$$(ls $(CLEANUP_DIR) | sort)"

.PHONY: echo-clean-out-files echo-out-files

# Compile-time comments must survive extraction. Under --api pulse they go through
# Pulse.Lib.Comment, which Custard renders as C comments; while
# Pulse had no comment support they were silently dropped, and nothing here
# noticed, because every other Comments.3d test only compares hashes of the .3d
# source. So check one comment of each kind that the combinator library emits,
# against the very strings the Low* backend produces for these same two inputs:
#
#   - "Validating field b"      -- validate_dep_pair_with_refinement_*, on the
#                                  key of a dependent pair whose parser is total
#                                  and consumes nothing;
#   - "Checking that we ..."    -- validate_with_comment_no_read, wrapping a
#                                  leaf validator;
#   - "reading field_value" and
#     "start:"/"end: checking constraint"
#                               -- validate_filter's cr and cf, around the leaf
#                                  read and the constraint test.
#
# T_with_comment (the .3d source comments themselves) is deliberately not
# checked: the interpreter carries those strings as runtime values, so Custard
# cannot turn them into literals, and Low* drops them too.
pulse-comments-test: pulse-batch
	grep -q '/\* Validating field b \*/' $(OUT_DIR)/Comments.c
	grep -q '/\* Checking that we have enough space for a UINT32, i.e., 4 bytes \*/' $(OUT_DIR)/Comments.c
	grep -q '/\* reading field_value \*/' $(OUT_DIR)/Demo.c
	grep -q '/\* start: checking constraint \*/' $(OUT_DIR)/Demo.c
	grep -q '/\* end: checking constraint \*/' $(OUT_DIR)/Demo.c

# The combinators in lib/everparse/3d/EverParse3d.Actions.Base.fst tag their
# local bindings with `rename_let`, so that the extracted C names temporaries
# after the 3D field they come from. The attribute is only resolved once the
# combinator has been inlined into the generated code, so this checks the whole
# chain (Pulse binder-attribute substitution and Custard C extraction).
#
# `positionAfter<Field>` in Low* is `resultAfter<Field>` here: a Pulse validator
# returns an error code and keeps the position in a reference.
pulse-renamelet-test: pulse-batch
	grep -q 'hasBytesForRequestId' $(OUT_DIR)/Demo.c
	grep -q 'majorConstraintIsOk' $(OUT_DIR)/Demo.c
	grep -q 'uint32_t major = ' $(OUT_DIR)/Demo.c
	grep -q 'hasBytesForXx' $(OUT_DIR)/TestActions1.c
	grep -q 'xxConstraintIsOk' $(OUT_DIR)/TestActions1.c

# The in-place hash is embedded in the generated header, so that a consumer can
# check a checked-in header against its .3d source without regenerating it.
pulse-inplace-hash-test:
	mkdir -p $(INPLACE_DIR)
	$(3D) --odir $(INPLACE_DIR) --batch Comments.3d
	$(3D) --odir $(INPLACE_DIR) --batch --check_hashes inplace Comments.3d
	$(3D) --check_inplace_hash Comments.3d=$(INPLACE_DIR)/Comments.h

# Z3-based test-case generation against the --api pulse backend. The SMT half is
# backend-independent -- it runs on the InterpreterTarget AST -- so this
# exercises the generated C harness: the Pulse validators return a uint8_t
# status and report the consumed length through a size_t* position, and their
# error handler takes the input as a (base, len, pos) triple. The harness is
# compiled with -Wall -Wextra -Werror and run, and every witness must get the
# verdict Z3 predicted.
pulse-z3-testgen-test: ELF.3d
	mkdir -p $(Z3TESTGEN_DIR)
	$(3D) --batch --odir $(Z3TESTGEN_DIR) ELFTestGen.3d --z3_test ELFTestGen._ELFTestGen --z3_witnesses 10 --z3_branch_depth 5

# Same, on a grammar with probes, in both harness modes: the default one, where
# the probe callback copies from a table of witness layers, and --z3_use_ptr,
# where it repoints the copy buffer at a real address patched into the witness
# bytes at run time. The latter is what needs EVERPARSE_COPY_BUFFER_T to be an
# opaque handle rather than a by-value struct; probe/src/Makefile drives it.
pulse-z3-testgen-probe-test: probe/src/Probe.3d
	+$(MAKE) -C probe/src

pulse-test-negative: $(addsuffix .negtest,$(negative_tests))

# A negative test must be rejected either by the 3d frontend or by F* on the
# generated code, exactly as `--batch` does for the Low* backend.
%.3d.negtest: %.3d
	mkdir -p out.fail.pulse
	! ( $(3D) --odir out.fail.pulse --no_batch $< && \
	    for f in out.fail.pulse/$*.fsti out.fail.pulse/$*.fst ; do \
	      $(3D) --odir out.fail.pulse --__micro_step verify $$f || exit 1 ; \
	    done ) >$@.out 2>$@.err

# A 3D module named C must extract successfully without colliding with
# compiler runtime definitions. Check it end to end through Custard.
# This cannot be expressed as an ordinary test in $(batch_tests), because the
# whole point is the module name.
.PHONY: pulse-module-name-c-test
pulse-module-name-c-test:
	rm -rf out.modname.pulse && mkdir -p out.modname.pulse
	printf 'entrypoint\ntypedef struct _P {\n  UINT8 x;\n} P;\n' > out.modname.pulse/C.3d
	$(3D) --odir out.modname.pulse --batch out.modname.pulse/C.3d
	test -f out.modname.pulse/C.c

clean-files:
	rm -rf $(OUT_DIR) $(PULSE_ONLY_DIR) $(VERIFY_DIR) $(ELF_DIR) $(CLEANUP_DIR) $(INPLACE_DIR) \
	  $(Z3TESTGEN_DIR) out.fail.pulse out.modname.pulse \
	  test-cpp.pulse.exe *.out *.err
	set -e ; for d in $(pulse_subdirs) ; do $(MAKE) -C $$d clean ; done

clean: clean-files
