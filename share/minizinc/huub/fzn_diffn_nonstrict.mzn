predicate huub_diffn_nonstrict_int(
	array [int] of var int: x,
	array [int] of var int: y,
	array [int] of var int: dx,
	array [int] of var int: dy,
);

predicate fzn_diffn_nonstrict(
	array [int] of var int: x,
	array [int] of var int: y,
	array [int] of var int: dx,
	array [int] of var int: dy,
) = huub_diffn_nonstrict_int(x, y, dx, dy);

predicate huub_diffn_nonstrict_int_imp(
	array [int] of var int: x,
	array [int] of var int: y,
	array [int] of var int: dx,
	array [int] of var int: dy,
	var bool: b,
);

predicate fzn_diffn_nonstrict_imp(
	array [int] of var int: x,
	array [int] of var int: y,
	array [int] of var int: dx,
	array [int] of var int: dy,
	var bool: b,
) = huub_diffn_nonstrict_int_imp(x, y, dx, dy, b);
