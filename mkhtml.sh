#!/usr/bin/env bash

target="${1:-_html/}"
cp custom-agda.css "$target"
agda --html --html-highlight=code --highlight-occurrences --css=custom-agda.css --html-dir="$target" src/index.agda

# Patch HTML files:
for filepath in "$target"/*.html ; do
    basename=${filepath##*/}
    modulepath=${basename%.html}
    modulename=${modulepath##*.}
    echo "Patching $filepath"
    codecontent=$(< "$filepath")
    cat > "$filepath" <<EOF
<!DOCTYPE HTML>
 <html>
  <head>
   <meta charset="utf-8">
   <title>${modulename} (${modulepath})</title>
   <link rel="stylesheet" href="custom-agda.css">
   <script type="text/javascript" src="highlight-hover.js">
   </script>
  </head>
  <body>
  <div class="toolbar">
    <a href="index.html"> ⟨ Index</a>
    | Module <span class="title">$modulepath</span>
  </div>
  <pre class="Agda">${codecontent}</pre></body></html>
EOF
done

