export SOURCE_DATE_EPOCH = 1797897600
export FORCE_SOURCE_DATE = 1

.PHONY: pdf
pdf:
	mkdir -p build
	cd paper && latexmk -pdf -halt-on-error -interaction=nonstopmode -outdir=../build exponents.tex
	cp build/exponents.pdf paper/exponents.pdf
