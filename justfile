conversion-matrix:
	cargo +nightly -Z unstable-options doc --output-format json
	jq -crf conversion-matrix.jq target/doc/xias.json >conversion-matrix.md
