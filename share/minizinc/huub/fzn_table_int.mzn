predicate fzn_table_int(array[int] of var int: x, array[int, int] of int: t) =
	huub_table_int(x, array1d(t));

predicate huub_table_int(array[int] of var int: x, array[int] of int: t);

predicate fzn_table_int_imp(array[int] of var int: x, array[int, int] of int: t, var bool: b) =
	huub_table_int_imp(x, array1d(t), b);

predicate huub_table_int_imp(array[int] of var int: x, array[int] of int: t, var bool: b);
