set -eu
export XDG_CACHE_HOME="$PWD/cache"
mkdir -p "$XDG_CACHE_HOME"
for run in 1 2
do
  xelatex -halt-on-error -interaction=nonstopmode c6-extension.tex >"build-$run.log" 2>&1
done
grep -E 'Overfull|^!|Output written|Warning' build-2.log || true
