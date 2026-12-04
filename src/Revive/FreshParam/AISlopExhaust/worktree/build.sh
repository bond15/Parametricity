#!/bin/sh
# Rocq 9.3 + Iris 4.5 in the opam switch rocq-9.1.
eval $(opam env --switch=rocq-9.1 --set-switch)
rocq makefile -f _CoqProject -o CoqMakefile
make -f CoqMakefile
