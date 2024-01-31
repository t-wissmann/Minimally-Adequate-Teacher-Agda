#!/usr/bin/env bash

mkdir -p html/
for i in *.agda ; do
    agda --html-dir=html/ --html "$i"
done
