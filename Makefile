.PHONY: verify verify-full paper lean
PYTHON ?= python3
PDFLATEX ?= pdflatex
export SOURCE_DATE_EPOCH = 1796904000
export FORCE_SOURCE_DATE = 1
export TZ = UTC
export OMP_NUM_THREADS = 1
export OPENBLAS_NUM_THREADS = 1
export VECLIB_MAXIMUM_THREADS = 1

# About 15 seconds on one core.
verify:
	@mkdir -p build
	@{ for s in 2 3 4 5 6 7; do $(PYTHON) evidence/verify.py identities $$s; done; \
	   $(PYTHON) evidence/verify.py full 2 3; $(PYTHON) evidence/verify.py full 3 7; \
	   $(PYTHON) evidence/verify.py full 2 11; $(PYTHON) evidence/verify.py full 2 19; \
	   $(PYTHON) evidence/verify.py full 3 23; \
	   $(PYTHON) evidence/verify.py spectral 4 47; $(PYTHON) evidence/verify.py spectral 5 31; \
	   $(PYTHON) evidence/verify.py control 3 7; $(PYTHON) evidence/figures.py build; } > build/verification.txt
	@cat build/verification.txt
	@diff -u evidence/expected.txt build/verification.txt
	@echo 'Verification transcript MATCH'
	@$(PYTHON) evidence/figures.py compare build paper
	@echo 'Figure images regenerated: MATCH'

# About two minutes on one core.
verify-full:
	@mkdir -p build
	@{ $(PYTHON) evidence/verify.py identities 8; $(PYTHON) evidence/verify.py spectral 3 7 3; \
	   $(PYTHON) evidence/verify.py shifts 6 191 3; $(PYTHON) evidence/verify.py shifts 7 127 2; } > build/verification-full.txt
	@cat build/verification-full.txt
	@diff -u evidence/expected-full.txt build/verification-full.txt
	@echo 'Full verification transcript MATCH'

paper:
	@mkdir -p build
	$(PDFLATEX) -halt-on-error -interaction=batchmode -output-directory=build paper/main.tex
	$(PDFLATEX) -halt-on-error -interaction=batchmode -output-directory=build paper/main.tex
	cp build/main.pdf paper/main.pdf

# Needs elan (Lean toolchain manager); downloads Mathlib build files on first use.
lean:
	cd lean && lake exe cache get && lake build PPSq && lake env lean PPSqAudit.lean
