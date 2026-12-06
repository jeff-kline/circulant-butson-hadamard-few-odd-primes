SHELL := /bin/sh
export SOURCE_DATE_EPOCH := 1796515200
export FORCE_SOURCE_DATE := 1

.PHONY: paper
paper:
	@mkdir -p build
	@cd paper && pdflatex -jobname=main -halt-on-error -interaction=batchmode -output-directory=../build '\pdftrailerid{}\input{main.tex}' >/dev/null
	@cd paper && pdflatex -jobname=main -halt-on-error -interaction=batchmode -output-directory=../build '\pdftrailerid{}\input{main.tex}' >/dev/null
	@! grep -E 'Warning:|Overfull|undefined references|undefined citations' build/main.log
	@cp build/main.pdf paper/main.pdf

PY ?= python3

.PHONY: verify
verify:
	@$(PY) -I code/verify.py
