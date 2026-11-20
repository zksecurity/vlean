COV=""
for s in coverage-final coverage-benchmark-2/init coverage-benchmark-2/init-raised coverage-benchmark-2/init-raised-sample step5-final-sample step9/final-sample600 step9/raised200-0 step9/raised200-1 step9/raised200-2 step9/raised200-3 step9/raised200-4 step9/final-init step9/raised200-5 step9/raised200-6 step9/raised200-7; do COV="$COV --coverage target/$s/units.ndjson"; done
