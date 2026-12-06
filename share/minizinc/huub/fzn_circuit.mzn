predicate huub_circuit(array [int] of var int: x, int: offset);

predicate fzn_circuit(array [int] of var int: x) =
  if length(x) = 0 then true
  else huub_circuit(x, min(index_set(x))) endif;

predicate huub_circuit_imp(array [int] of var int: x, int: offset, var bool: b);

predicate fzn_circuit_imp(array [int] of var int: x, var bool: b) =
  if length(x) = 0 then true
  else huub_circuit_imp(x, min(index_set(x)), b) endif;
