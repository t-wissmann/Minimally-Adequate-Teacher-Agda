# Submission - Agda Formalization

Dependencies:

* Agda 2.8
* Agda standard library 2.3

## Compilation:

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
