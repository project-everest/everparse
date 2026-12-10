PREFIX ?= /usr/local

LOWPARSE_SRC_DIR := lib/everparse/lowparse
LOWPARSE_FILES := $(wildcard $(addprefix $(LOWPARSE_SRC_DIR)/*.,fst fsti checked))

all: install-makefiles install-lowparse install-quackyducky

all: install-3d

# EverCBOR, EverCDDL and the ASN.1 library are not built at all when only 3d is requested, so
# there is nothing to install then. Mirrors the EVERPARSE_ONLY_3D guard on
# `package-subset` in the top-level Makefile.
ifneq (1,$(EVERPARSE_ONLY_3D))

all: install-cbor

all: install-cddl

all: install-asn1

endif

install-makefiles:
	install -d $(PREFIX)/lib/everparse
	install -m 644 $(filter-out %-exe.Makefile,$(wildcard lib/everparse/*.Makefile)) $(PREFIX)/lib/everparse

install-lowparse:
	install -d $(PREFIX)/lib/everparse/lowparse
	install -m 644 $(LOWPARSE_FILES) $(PREFIX)/lib/everparse/lowparse

install-quackyducky:
	install -d $(PREFIX)/bin
	install -m 755 bin/everparse-qd.exe $(PREFIX)/bin

# EverParseEndianness.h, noheader.txt,
# copyright.txt, .clang-format and Makefile.basic are the 3d runtime support
# proper: they are checked-in sources needed by every API and backend. The rest
# of lib/everparse/3d is the Pulse combinator library, which only exists when
# Pulse is enabled, hence install-3d-pulse below.
install-3d:
	install -d $(PREFIX)/lib/everparse/3d
	install -m 644 $(wildcard $(addprefix lib/everparse/3d/*.,txt h)) $(PREFIX)/lib/everparse/3d
	install -m 644 $(addprefix lib/everparse/3d/,Makefile.basic .clang-format cl-wrapper.cmd) $(PREFIX)/lib/everparse/3d
	install -d $(PREFIX)/bin
	install -m 755 bin/everparse-3d.exe $(PREFIX)/bin

ifeq (,$(NO_PULSE))
install-3d: install-3d-pulse
endif

# The Pulse 3d combinator library: sources and .checked files for the F*
# --include path and the pre-generated per-backend runtime headers and units,
# for each runtime flavor: runtime/ (--api pulse), runtime/windows_boolean/
# (--api pulse --windows_boolean) and runtime/lowstar/ (--api lowstar); see
# PROFILES in src/3d/runtime/header.Makefile.
install-3d-pulse:
	install -d $(PREFIX)/lib/everparse/3d
	install -m 644 $(wildcard $(addprefix lib/everparse/3d/*.,fst fsti checked)) $(PREFIX)/lib/everparse/3d
	for parent in "" windows_boolean/ lowstar/ ; do for backend in buffer extern static ; do \
	  source=lib/everparse/3d/runtime/$$parent$$backend ; \
	  destination=$(PREFIX)/$$source ; \
	  install -d $$destination && \
	  install -m 644 $$source/EverParse.h $$source/EverParse.cui $$destination || exit 1 ; \
	done ; done
	for parent in "" windows_boolean/ lowstar/ ; do for backend in extern static ; do install -m 644 lib/everparse/3d/runtime/$$parent$$backend/EverParseStreamPrimitives.h $(PREFIX)/lib/everparse/3d/runtime/$$parent$$backend ; done ; done

.PHONY: install-3d install-3d-pulse

# The public EverCBOR C headers. Headers only needed to compile the library
# (e.g. src/cbor/pulse/nondet/c/CBORNondetAlloc.h) stay with its sources.
CBOR_PUBLIC_HEADERS := CBORDet.h CBORDetType.h CBORNondet.h CBORNondetType.h CBORNondetHashRandom.h krmllib.h

install-cbor:
	install -d $(PREFIX)/include/everparse
	install -m 644 $(addprefix include/everparse/,$(CBOR_PUBLIC_HEADERS)) $(PREFIX)/include/everparse
	install -d $(PREFIX)/lib/everparse
	install -m 644 $(addprefix lib/everparse/,CBORDet.o CBORNondet.o) $(PREFIX)/lib/everparse
	install -d $(PREFIX)/lib/everparse/cbor/spec/raw/everparse
	install -m 644 $(wildcard $(addprefix lib/everparse/cbor/spec/*.,fst fsti checked)) $(PREFIX)/lib/everparse/cbor/spec
	install -m 644 $(wildcard $(addprefix lib/everparse/cbor/spec/raw/*.,fst fsti checked)) $(PREFIX)/lib/everparse/cbor/spec/raw
	install -m 644 $(wildcard $(addprefix lib/everparse/cbor/spec/raw/everparse/*.,fst fsti checked)) $(PREFIX)/lib/everparse/cbor/spec/raw/everparse

ifeq (,$(NO_PULSE))
install-cbor: install-cbor-pulse
endif

install-cbor-pulse:
	install -d $(PREFIX)/lib/everparse/cbor/pulse/raw/everparse
	install -m 644 $(wildcard $(addprefix lib/everparse/cbor/pulse/*.,fst fsti checked)) $(PREFIX)/lib/everparse/cbor/pulse
	install -m 644 $(wildcard $(addprefix lib/everparse/cbor/pulse/raw/*.,fst fsti checked)) $(PREFIX)/lib/everparse/cbor/pulse/raw
	install -m 644 $(wildcard $(addprefix lib/everparse/cbor/pulse/raw/everparse/*.,fst fsti checked)) $(PREFIX)/lib/everparse/cbor/pulse/raw/everparse
	install -d $(PREFIX)/lib/everparse/cbor/pulse/raw/slice-rust
	install -m 644 $(wildcard $(addprefix lib/everparse/cbor/pulse/raw/slice-rust/*.,fst fsti checked)) $(PREFIX)/lib/everparse/cbor/pulse/raw/slice-rust
	install -d $(PREFIX)/lib/everparse/cbor/pulse/raw/slice-c
	install -m 644 $(wildcard $(addprefix lib/everparse/cbor/pulse/raw/slice-c/*.,fst fsti checked)) $(PREFIX)/lib/everparse/cbor/pulse/raw/slice-c

.PHONY: install-cbor install-cbor-pulse

install-cddl:
	install -d $(PREFIX)/lib/everparse/cddl
	install -m 644 lib/everparse/cddl/noheader.txt $(PREFIX)/lib/everparse/cddl
	install -d $(PREFIX)/lib/everparse/cddl/spec
	install -m 644 $(wildcard $(addprefix lib/everparse/cddl/spec/*.,fst fsti checked cddl)) $(PREFIX)/lib/everparse/cddl/spec

# The CDDL tool and the Pulse part of the CDDL library are only built when
# Pulse is enabled (`cddl-tool` is empty under NO_PULSE.)
ifeq (,$(NO_PULSE))
install-cddl: install-cddl-pulse
endif

install-cddl-pulse:
	install -d $(PREFIX)/bin
	install -m 755 bin/everparse-cddl.exe $(PREFIX)/bin
	install -d $(PREFIX)/lib/everparse/cddl/pulse
	install -m 644 $(wildcard $(addprefix lib/everparse/cddl/pulse/*.,fst fsti checked)) $(PREFIX)/lib/everparse/cddl/pulse

.PHONY: install-cddl install-cddl-pulse

# The ASN.1 DER library, and its Pulse implementation and the everparse-asn1
# tool, which are only built when Pulse is enabled.
install-asn1:
	install -d $(PREFIX)/lib/everparse/asn1/spec
	install -m 644 $(wildcard $(addprefix lib/everparse/asn1/spec/*.,fst fsti checked)) $(PREFIX)/lib/everparse/asn1/spec

ifeq (,$(NO_PULSE))
install-asn1: install-asn1-pulse
endif

install-asn1-pulse:
	install -d $(PREFIX)/bin
	install -m 755 bin/everparse-asn1.exe $(PREFIX)/bin
	install -d $(PREFIX)/lib/everparse/asn1/pulse
	install -m 644 $(wildcard $(addprefix lib/everparse/asn1/pulse/*.,fst fsti checked)) $(PREFIX)/lib/everparse/asn1/pulse

.PHONY: install-asn1 install-asn1-pulse

.PHONY: all install-makefiles install-lowparse install-quackyducky
