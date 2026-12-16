deps:

.PHONY: deps

ifeq (,$(OS))
export OS := $(shell uname)
endif

ifeq ($(OS),Windows_NT)
  export CC:=x86_64-w64-mingw32-gcc
  export LD:=x86_64-w64-mingw32-ld
  export AR:=x86_64-w64-mingw32-ar
  export CXX:=x86_64-w64-mingw32-g++
endif

export EVERPARSE_OPT_PATH := $(realpath opt)
ifeq ($(OS),Windows_NT)
export EVERPARSE_OPT_PATH := $(shell cygpath -m $(EVERPARSE_OPT_PATH))
endif

include lib/everparse/z3-version.Makefile

ifeq (1,$(EVERPARSE_USE_MY_DEPS))
export EVERPARSE_USE_OPAMROOT:=1
export EVERPARSE_USE_FSTAR_EXE:=1
export EVERPARSE_USE_KRML_EXE:=1
endif

NEED_KRML :=
ifneq (1,$(EVERPARSE_USE_KRML_EXE))
ifeq ($(OS),Windows_NT)
export KRML_EXE := $(EVERPARSE_OPT_PATH)/FStar/karamel/out/bin/krml.exe
else
export KRML_EXE := $(EVERPARSE_OPT_PATH)/FStar/karamel/out/bin/krml
endif
NEED_KRML := $(EVERPARSE_OPT_PATH)/karamel.done
else
ifeq (,$(KRML_EXE))
$(error "Inconsistent setup: EVERPARSE_USE_KRML_EXE set but KRML_EXE not set")
endif
endif

NEED_FSTAR :=
ifneq (1,$(EVERPARSE_USE_FSTAR_EXE))
export FSTAR_EXE := $(EVERPARSE_OPT_PATH)/FStar/out/bin/fstar.exe
NEED_FSTAR := $(EVERPARSE_OPT_PATH)/FStar.done
z3_exe := $(shell $(FSTAR_EXE) --locate_z3 \$(EVERPARSE_Z3_VERSION) 2>/dev/null)
ifneq (0,$(.SHELLSTATUS))
z3_exe :=
endif
else
# F* already exists, so we assume its fstar-lib is already compiled
export EVERPARSE_USE_OPAMROOT:=1
ifeq (,$(FSTAR_EXE))
# rely on PATH
export FSTAR_EXE := fstar.exe
endif
endif

NEED_OPAM_DIR :=
NEED_OPAM :=
ifneq (1,$(EVERPARSE_USE_OPAMROOT))
NEED_OPAM_DIR := $(EVERPARSE_OPT_PATH)/opam/opam-init/init.sh
NEED_OPAM := $(EVERPARSE_OPT_PATH)/opam.done
endif
with_opam := eval "$$($(EVERPARSE_OPT_PATH)/opam-env.sh --shell)" &&

NEED_Z3 :=
ifeq (,$(z3_exe))
z3_exe := $(shell which z3-$(EVERPARSE_Z3_VERSION))
ifneq (0,$(.SHELLSTATUS))
z3_exe :=
endif
endif
ifeq (,$(z3_exe))
NEED_Z3 := $(EVERPARSE_OPT_PATH)/z3
ifeq ($(OS),Windows_NT)
z3_dir := $(shell cygpath -u $(NEED_Z3))
else
z3_dir := $(NEED_Z3)
endif
else
NEED_Z3 := 
z3_dir := $(dir $(z3_exe))
ifeq ($(OS),Windows_NT)
z3_dir := $(shell cygpath -u $(z3_dir))
endif
endif
NEED_Z3_TESTGEN := $(NEED_Z3)
ifeq (1,$(ADMIT))
NEED_Z3 :=
endif

$(EVERPARSE_OPT_PATH)/opam/opam-init/init.sh:
	+$(MAKE) -C $(EVERPARSE_OPT_PATH) opam

ifeq (,$(filter install clean distclean $(clean_rules),$(MAKECMDGOALS)))
opam-env.Makefile: $(NEED_OPAM_DIR) $(EVERPARSE_OPT_PATH)/opam-env.sh
	rm -rf $@.tmp
	$(EVERPARSE_OPT_PATH)/opam-env.sh > $@.tmp
	echo >> $@.tmp
	echo env: opam-env >> $@.tmp
	echo .PHONY: opam-env >> $@.tmp
	echo opam-env: >> $@.tmp
	echo "	\"$(EVERPARSE_OPT_PATH)\"/opam-env.sh --shell" >> $@.tmp
	mv $@.tmp $@
	touch $@

include opam-env.Makefile
else
-include opam-env.Makefile
endif

# Must come after opam-env.Makefile, which recomputes PATH via $(shell) from
# the process environment (GNU Make < 4.4 does not pass exported variables to
# $(shell)), so an earlier prepend would be lost. Avoid duplicating z3_dir
# across make restarts, since the restarted make inherits the exported PATH.
ifeq (,$(filter $(z3_dir),$(subst :, ,$(PATH))))
export PATH := $(z3_dir):$(PATH)
endif

# point to the Makefile because Z3 depends on the F* directory only but when I build F* the directory timestamp changes
ifneq (,$(wildcard $(EVERPARSE_OPT_PATH)/.prebuilt))

# The dependencies in opt/ are prebuilt and pruned (see .github/prune-deps.sh):
# the scaffolding that would be needed to rebuild them -- the F* bootstrap
# chain, the dune build trees, the clones, the opam package sources -- is gone.
# So the stamps below must be taken at face value, no matter how their mtimes
# compare: a rebuild could only fail. This cannot mask a stale image, because
# the image is keyed on the contents of opt/hashes.Makefile and the Dockerfile.
$(EVERPARSE_OPT_PATH)/FStar/Makefile $(EVERPARSE_OPT_PATH)/FStar/karamel/Makefile \
$(EVERPARSE_OPT_PATH)/opam.done $(EVERPARSE_OPT_PATH)/FStar.done \
$(EVERPARSE_OPT_PATH)/karamel.done $(EVERPARSE_OPT_PATH)/z3: ;

else

$(EVERPARSE_OPT_PATH)/FStar/Makefile: $(EVERPARSE_OPT_PATH)/hashes.Makefile
	+$(MAKE) -C $(EVERPARSE_OPT_PATH) FStar/Makefile

$(EVERPARSE_OPT_PATH)/FStar/karamel/Makefile: $(EVERPARSE_OPT_PATH)/FStar/Makefile
	+$(MAKE) -C $(EVERPARSE_OPT_PATH) FStar/karamel/Makefile

$(EVERPARSE_OPT_PATH)/opam.done: $(EVERPARSE_OPT_PATH)/opam/opam-init/init.sh $(EVERPARSE_OPT_PATH)/FStar/Makefile $(if $(NEED_KRML),$(EVERPARSE_OPT_PATH)/FStar/karamel/Makefile)
	+$(MAKE) -C $(EVERPARSE_OPT_PATH) opam.done

# On Windows, F* builds its (Cherry) fstar.exe with a native clang targeting
# MinGW-w64, such as MSYS2's CLANG64 clang (see
# opt/FStar/doc/ref/cherry.md, "Windows"), which must be given in
# CHERRY_CC. Such a clang does not understand Cygwin paths, so, for an F*
# source package (which carries the compiler's C in fstarc.c/), pass it the
# Cherry runtime include directory as a relative path (the source package
# runs mk/cherry-exe.mk from its root directory), instead of the /cygdrive/
# path that F*'s mk/cherry-exe.mk would compute. (Recursively expanded, so
# that the wildcard is evaluated once F* is there.)
FSTAR_CHERRY_FLAGS =
ifeq ($(OS),Windows_NT)
FSTAR_CHERRY_FLAGS = $(if $(wildcard $(EVERPARSE_OPT_PATH)/FStar/fstarc.c/),CHERRY_INC=ulib/c)
endif

$(EVERPARSE_OPT_PATH)/FStar.done: $(EVERPARSE_OPT_PATH)/FStar/Makefile $(NEED_OPAM)
	rm -f $@
# Source packages install KaRaMeL unconditionally; deps builds it separately.
	+$(with_opam) $(MAKE) -C $(EVERPARSE_OPT_PATH)/FStar -o install_karamel ADMIT=1 FSTAR_USE_KRML_EXE=1 KRML_EXE=$(KRML_EXE) $(FSTAR_CHERRY_FLAGS)
	touch $@

$(EVERPARSE_OPT_PATH)/z3: $(EVERPARSE_OPT_PATH)/FStar/Makefile
	rm -rf $@ $@.tmp
	mkdir -p $@.tmp
	$(dir $<)/.scripts/get_fstar_z3.sh $@.tmp
	rm -rf $@.tmp/z3-4.8.5
	mv $@.tmp $@
	touch $@

$(EVERPARSE_OPT_PATH)/karamel.done: $(EVERPARSE_OPT_PATH)/FStar/karamel/Makefile $(NEED_OPAM)
	rm -f $@
ifeq ($(OS),Windows_NT)
	rm -f "$(EVERPARSE_OPT_PATH)/FStar/karamel/out/bin/krml.exe"
endif
	+$(with_opam) env OTHERFLAGS='--admit_smt_queries true' $(MAKE) -C $(EVERPARSE_OPT_PATH)/FStar/karamel LOWSTAR=false
ifeq ($(OS),Windows_NT)
	mv "$(EVERPARSE_OPT_PATH)/FStar/karamel/out/bin/krml" "$(EVERPARSE_OPT_PATH)/FStar/karamel/out/bin/krml.exe"
endif
	touch $@

endif

env:
ifeq ($(OS),Windows_NT)
	@echo export CC=$(CC)
	@echo export LD=$(LD)
	@echo export AR=$(AR)
	@echo export CXX=$(CXX)
endif
	@echo export EVERPARSE_USE_OPAMROOT=$(EVERPARSE_USE_OPAMROOT)
	@echo export EVERPARSE_USE_FSTAR_EXE=$(EVERPARSE_USE_FSTAR_EXE)
	@echo export EVERPARSE_USE_KRML_EXE=$(EVERPARSE_USE_KRML_EXE)
	@echo export FSTAR_EXE=$(FSTAR_EXE)
	@echo export KRML_EXE=$(KRML_EXE)
ifeq (,$(NO_PULSE))
else
# src/package/package.sh reads this environment to decide whether to package
# the Pulse runtime. Without it, a 3D-only build (EVERPARSE_ONLY_3D=1) would
# take the Pulse branch and then dereference an empty PULSE_HOME.
	@echo export NO_PULSE=$(NO_PULSE)
endif
ifeq ($(OS),Windows_NT)
	@echo export EVERPARSE_HOME=$(shell cygpath -u $(CURDIR))
else
	@echo export EVERPARSE_HOME=$(CURDIR)
endif
	@echo export EVERPARSE_Z3_VERSION=$(EVERPARSE_Z3_VERSION)
	@echo export PATH=\"$(z3_dir):'$$PATH'\"

.PHONY: env

deps: $(NEED_OPAM) $(NEED_FSTAR) $(NEED_Z3) $(NEED_KRML)

.PHONY: deps

distclean: clean
	rm -rf opam-env.Makefile
	+$(MAKE) -C opt clean

clean:

.PHONY: clean distclean
