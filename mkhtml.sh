#!/usr/bin/env bash

target="${1:-_html/}"
cp custom-agda.css "$target/"
agda --html --html-highlight=code --highlight-occurrences --css=custom-agda.css --html-dir="$target" src/index.agda

# Patch HTML files:
for filepath in "$target"/*.html ; do
    basename=${filepath##*/}
    modulepath=${basename%.html}
    modulename=${modulepath##*.}
    echo "Patching $filepath"
    codecontent=$(< "$filepath")
    title="${modulename} (${modulepath})"
    if [[ "$modulename" = index ]] ; then
        title="Formalized Run-Time Analysis of Active Learning - Coalgebraically in Agda"
    fi
    cat > "$filepath" <<EOF
<!DOCTYPE HTML>
 <html>
  <head>
   <meta charset="utf-8">
   <title>${title}</title>
   <link rel="stylesheet" href="custom-agda.css">
   <script type="text/javascript" src="highlight-hover.js">
   </script>
  </head>
  <body>
  <div class="toolbar">
    <a href="index.html"> ⟨ Index</a>
    | Module <span class="title">$modulepath</span>
    <!--
    | <a href="run-time-active-learning-agda.tar.gz">Download run-time-active-learning-agda.tar.gz</a>
    -->
  </div>
  <pre class="Agda">${codecontent}</pre></body></html>
EOF
done

sed 's,\(src\|href\)=",&html/,g' "$target"/index.html > 0-INDEX.html
