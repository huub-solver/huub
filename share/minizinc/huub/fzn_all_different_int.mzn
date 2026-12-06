predicate huub_all_different_int(array[int] of var int: x);
predicate fzn_all_different_int(array[int] of var int: x) =
	huub_all_different_int(x);

predicate huub_all_different_int_imp(array[int] of var int: x, var bool: b);
predicate fzn_all_different_int_imp(array[int] of var int: x, var bool: b) =
	huub_all_different_int_imp(x, b);
