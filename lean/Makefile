# Direct build against a prebuilt Mathlib, compiling only what changed.
#   make -j4 LEAN_PACKAGE_DIR=/path/to/.lake/packages
# Without a prebuilt Mathlib use `lake exe cache get && lake build`.
LEAN ?= $(shell command -v lean || echo $(HOME)/.elan/bin/lean)
OUT := .lake/direct
EMPTY :=
SPACE := $(EMPTY) $(EMPTY)
LIBS := $(subst $(SPACE),:,$(wildcard $(LEAN_PACKAGE_DIR)/*/.lake/build/lib/lean))
FLAGS := -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 $(if $(WERROR),-DwarningAsError=true)
MODULES := $(patsubst ErdosRogers/%.lean,%,$(wildcard ErdosRogers/*.lean))
o = $(patsubst %,$(OUT)/ErdosRogers/%.olean,$(1))

all: $(call o,$(MODULES))
$(OUT)/ErdosRogers/%.olean: ErdosRogers/%.lean
	@test -n "$(LEAN_PACKAGE_DIR)" || { echo "set LEAN_PACKAGE_DIR"; exit 1; }
	@mkdir -p $(OUT)/ErdosRogers
	@LEAN_PATH="$(OUT):$(LIBS)" "$(LEAN)" "+$$(cat lean-toolchain)" $(FLAGS) -o $@ $<
	@echo "built $*"

$(call o,Basic): $(call o,Statement)
$(call o,Labels): $(call o,Basic Counting)
$(call o,Random Tournament): $(call o,Counting)
$(call o,Construction Replace): $(call o,Basic)
$(call o,LargeSets): $(call o,Construction Counting)
$(call o,Upper): $(call o,Labels LargeSets Random Tournament)
$(call o,Hypergraphs): $(call o,Replace Upper)
$(call o,Graphs): $(call o,Hypergraphs)
$(call o,Main Sanity): $(call o,Graphs)
$(call o,Audit): $(call o,Main Sanity)
.PHONY: all
