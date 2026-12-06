predicate huub_seq_precede_chain_int(array[int] of var int: x);
predicate fzn_seq_precede_chain_int(array[int] of var int: x) =
	huub_seq_precede_chain_int(x);

predicate huub_seq_precede_chain_int_imp(array[int] of var int: x, var bool: b);
predicate fzn_seq_precede_chain_int_imp(array[int] of var int: x, var bool: b) =
	huub_seq_precede_chain_int_imp(x, b);
