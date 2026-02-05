#!/usr/bin/env bash

target="_html/"
cp custom-agda.css "$target"
agda --html --highlight-occurrences --css=custom-agda.css --html-dir="$target" src/index.agda

