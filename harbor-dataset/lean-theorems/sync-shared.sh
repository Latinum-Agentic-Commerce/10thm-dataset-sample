#!/bin/bash
# Sync shared files to all task directories
# Run this after modifying shared/test.sh or pythagorean-theorem/environment/

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TEMPLATE_ENV="$SCRIPT_DIR/pythagorean-theorem/environment"
SHARED_TEST="$SCRIPT_DIR/shared/test.sh"

for task_dir in "$SCRIPT_DIR"/*/; do
    task_name=$(basename "$task_dir")

    # Skip shared folder and hidden directories
    if [[ "$task_name" == "shared" || "$task_name" == .* ]]; then
        continue
    fi

    # Copy environment folder if it exists in template
    if [[ -d "$TEMPLATE_ENV" && -d "$task_dir/environment" ]]; then
        echo "Syncing environment to $task_name"
        cp -r "$TEMPLATE_ENV/"* "$task_dir/environment/"
    fi

    # Copy test.sh if tests directory exists
    if [[ -f "$SHARED_TEST" && -d "$task_dir/tests" ]]; then
        echo "Syncing test.sh to $task_name"
        cp "$SHARED_TEST" "$task_dir/tests/"
    fi
done

echo "Done!"
