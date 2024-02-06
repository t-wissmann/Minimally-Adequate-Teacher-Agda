#!/usr/bin/env bash

mkdir -p html/
# hope that everything is (transitively) referenced by index.agda
for i in index.agda ; do
    agda --html-dir=html/ --html "$i"
done

cat <<EOF
    =====> file://`pwd`/html/index.html
EOF

if [[ "$1" = --install ]] ; then
    rsync -rva html/ uber:html/agda/alaac/
#    rsync -rva html/ thorsten_unchained@ssh.nyc1.nearlyfreespeech.net:/home/public/iau-l24/
    cat <<EOF

    ====>   https://thorsten-wissmann.de/agda/alaac/

EOF
#====>   https://unchained.nfshost.com/iau-l24/
fi
