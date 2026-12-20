set -eu
for file in check.py check_identities.py assignment.py filling.py
do
    printf '\n%s\n' "$file"
    python3 "$file"
done
