def pairs:
	[.index[].inner.impl | select(.trait.path | type == "string" and . != "Xias") | {
		trait: .trait.path,
		from: .for.primitive,
		to: .trait.args.angle_bracketed.args[0].type.primitive,
	}];

def primitives:
	[.[] | (.from, .to)] | unique | sort_by(
		if .[:1] == "f" then [2, .[1:] | tonumber]
		else [
			1,
			(.[1:] | [tonumber?]),
			.[:1]
		] end
	);

def find_traits($from; $to):
	map(select(.from == $from and .to == $to) | "`\(.trait)`") | if length == 0 then "*N/A*" else join(", ") end;

pairs as $pairs
	| ($pairs | primitives) as $primitives
	| (
		"<!-- This table is generated via [conversion-matrix.jq]. Do not edit directly. -->",
		"<!-- Regenerate via `just conversion-matrix` instead. -->",
		"| | \($primitives | map("from \(.)") | join(" | ")) |",
		"| :--: | \($primitives | map(":--:") | join(" | ")) |",
		($primitives[] as $to | (
			"| to \($to) | \($primitives | map(. as $from | $pairs | find_traits($from; $to)) | join(" | ")) |"
		))
	)
