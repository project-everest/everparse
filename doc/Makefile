# Minimal makefile for Sphinx documentation
#

all: html 3d

EVERPARSE_HOME?=$(realpath ..)
include $(EVERPARSE_HOME)/lib/everparse/fstar.Makefile

3D=$(EVERPARSE_HOME)/bin/everparse-3d.exe $(if $(FSTAR_EXE),--fstar "$(FSTAR_EXE)") $(if $(Z3_EXE),--z3_executable "$(Z3_EXE)") --complete_wrappers
3D_EXCLUDE=ConstColor.3d
3D_CONFIG=Arch.3d.config
3D_FILES_WITH_CONFIG=PointArch_32_64.3d
3D_FILES=$(filter-out $(3D_EXCLUDE) $(3D_FILES_WITH_CONFIG),$(wildcard *.3d))
3D_MODULES=$(basename $(3D_FILES) $(3D_FILES_WITH_CONFIG))
3D_MODULES_AND_WRAPPERS=$(3D_MODULES) $(addsuffix Wrapper,$(3D_MODULES))
# The modules for which 3d emits M_StaticAssertions.c. Only the first three
# are excluded from compilation (see 3D_NOT_COMPILED below).
3D_STATIC_ASSERTIONS_NOT_COMPILED=$(addsuffix StaticAssertions.c,AlignAuto Align Specialize1StandaloneAuto)
3D_STATIC_ASSERTIONS=$(3D_STATIC_ASSERTIONS_NOT_COMPILED) $(addsuffix StaticAssertions.c,GetFieldPtr Specialize1Auto)
# The modules declaring probes or extern functions also get M_ExternalAPI.h.
3D_EXTERNAL_API=$(addsuffix _ExternalAPI.h,Probe Specialize1 Specialize1Standalone SpecializeDep1)
3D_C_AND_H_FILES=$(filter-out BaseWrapper.c BaseWrapper.h,$(addsuffix .c,$(3D_MODULES_AND_WRAPPERS)) $(addsuffix .h,$(3D_MODULES_AND_WRAPPERS))) $(3D_STATIC_ASSERTIONS) $(3D_EXTERNAL_API)

# Files 3d emits itself, as opposed to the ones KaRaMeL extracts. KaRaMeL's
# Makefile.basic took ALL_C_FILES from the Makefile.include it generated
# alongside, which listed only its own output, so these were never compiled
# here. EverParse's Makefile.basic instead defaults ALL_C_FILES to
# $(wildcard *.c), so they have to be excluded explicitly to keep the compile
# set the same. This is not incidental for the static assertions: AlignBase.h
# and Align.3d deliberately disagree, and 3d-lang.rst documents
# `sizeof(TLV) == 10` as an assertion the reader is *expected* to see fail.
3D_NOT_COMPILED=$(3D_STATIC_ASSERTIONS_NOT_COMPILED) $(addsuffix Wrapper.c,$(3D_MODULES))
3D_DIFF=$(addsuffix .diff,$(3D_C_AND_H_FILES))
3D_OUT=$(addprefix out/,$(3D_C_AND_H_FILES))
3D_SNAPSHOT=$(addprefix 3d-snapshot/,$(3D_C_AND_H_FILES))
AUX_HEADERS=GetFieldPtrBase.h arch_flags.h
# The .c/.h files in out/ that are not 3d output for the examples, and so not
# part of the snapshot: the hand-written headers above, and the runtime
# headers 3d copies.
3D_NOT_SNAPSHOT=$(AUX_HEADERS) EverParse.h EverParseEndianness.h

# You can set these variables from the command line.
SPHINXOPTS    = -W
ifeq ($(OS),Windows_NT)
SPHINXBUILD   = .venv/Scripts/sphinx-build.exe
else
SPHINXBUILD   = .venv/bin/sphinx-build
endif
SPHINXPROJ    = EverParseDoc
SOURCEDIR     = .
BUILDDIR      = _build

ifeq ($(OS),Windows_NT)
python := .venv/Scripts/python.exe
else
python := .venv/bin/python3
endif

.venv:
	rm -rf $@ $@.tmp
	python3 -m venv $@.tmp
	mv $@.tmp $@
	if ! $(python) -m pip install "sphinx-rtd-theme>=3.0.0" ; then mv $@ $@.tmp ; exit 1 ; fi

# Put it first so that "make" without argument is like "make help".
help: .venv
	@$(SPHINXBUILD) -M help "$(SOURCEDIR)" "$(BUILDDIR)" $(SPHINXOPTS) $(O)

.PHONY: help Makefile test all 3d clean 3d-do-tests %.diff 3d-snapshot %.diff-nobuild

.PHONYH: 3d-test

3d-test: 3d html

html: Makefile .venv
	@$(SPHINXBUILD) -M $@ "$(SOURCEDIR)" "$(BUILDDIR)" $(SPHINXOPTS) $(O)

ifeq ($(EVERPARSE_CHECK_DIFF),1) # Set this variable to enable diffs
3d: $(3D_DIFF)
else
3d: 3d-do-tests
endif

3d-do-tests:
	mkdir -p out
	$(3D) --odir out --batch $(3D_FILES)
	$(3D) --odir out --batch $(3D_FILES_WITH_CONFIG) --config $(3D_CONFIG)
	cp $(AUX_HEADERS) out
	+$(MAKE) -C out -f $(EVERPARSE_HOME)/lib/everparse/3d/Makefile.basic BLACKLIST='$(3D_NOT_COMPILED)' USER_TARGET=test USER_CFLAGS='-Wno-ignored-qualifiers' test
	@# Every generated .c/.h file must be in the snapshot. (Listed by the
	@# shell: make expands the whole recipe before out/ is populated.)
	@missing= ; for f in $$(cd out && ls *.c *.h) ; do \
	  case " $(3D_C_AND_H_FILES) $(3D_NOT_SNAPSHOT) " in \
	    *" $$f "*) ;; \
	    *) missing="$$missing $$f" ;; \
	  esac ; done ; \
	if [ -n "$$missing" ] ; then \
	  echo "doc/Makefile: generated files missing from 3D_C_AND_H_FILES:$$missing" ; exit 1 ; \
	fi

# The empty recipe is required: without one, make does not re-stat these files
# after 3d-do-tests regenerates them, so the snapshot rule below compares the
# stale mtimes and leaves an existing 3d-snapshot/ out of date.
$(3D_OUT): out/%: 3d-do-tests ;

$(3D_SNAPSHOT): 3d-snapshot/%: out/%
	mkdir -p 3d-snapshot
	if diff -w -B $^ $@ ; then touch $@ ; else cp $^ $@ ; fi

3d-snapshot: $(3D_SNAPSHOT)

all-diffs: $(3D_DIFF)

%.diff: 3d-do-tests
	diff -w -B out/$(basename $@) 3d-snapshot/$(basename $@)

all-diffs-nobuild: $(addsuffix -nobuild, $(3D_DIFF))

%.diff-nobuild:
	diff -w -B out/$(basename $@) 3d-snapshot/$(basename $@)

%.accept:
	cp  out/$(basename $@) 3d-snapshot/$(basename $@)

accept-all: $(addsuffix .accept, $(subst .diff,,$(3D_DIFF)))

clean:
	rm -rf _build .venv __pycache__ out

.PHONY: accept-all all-diffs-nobuild
