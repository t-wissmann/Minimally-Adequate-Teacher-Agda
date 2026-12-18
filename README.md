Minimally Adequate Teacher in Agda
==================================
A faithful Agda formalization of Angluin's minimally adequate teacher framework
used for active learning.

* A functor defines which kind of queries the learner can ask to the teacher. The theory is described [in this paper on arxiv](https://arxiv.org/abs/2602.16427).
* [HTML Documentation of the Agda Source](https://t-wissmann.github.io/Minimally-Adequate-Teacher-Agda/)

Installation and Dependencies
-----------------------------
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
