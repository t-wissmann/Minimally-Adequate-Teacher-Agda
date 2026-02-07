# Formalized Run-Time Analysis of Active Learning - Coalgebraically in Agda

Dependencies:

* Agda 2.8
* Agda standard library 2.3

Installation instructions can be found on the Agda website:

    https://agda.readthedocs.io/en/latest/getting-started/installation.html

Alternative installation method: users of the nix package manager (available on
many distributions) can run
```
nix develop
```
to obtain a shell with Agda installed (may require `experimental-features =
nix-command flakes` in `~/.config/nix/nix.conf`).

## Compilation / Proof Verification
After having installed the dependencies, one can build the
formalized proofs via:
```
agda src/index.agda
```
To re-build the HTML-documentation, run:
```
mkdir -p _html
agda --html --html-dir="_html/" src/index.agda
```
