predicate huub_subcircuit(array [int] of var int: x, int: offset);

predicate fzn_subcircuit(array [int] of var int: x) =
  if length(x) = 0 then true
  else huub_subcircuit(x, min(index_set(x))) endif;

predicate huub_subcircuit_imp(array [int] of var int: x, int: offset, var bool: b);

predicate fzn_subcircuit_imp(array [int] of var int: x, var bool: b) =
  if length(x) = 0 then true
  else huub_subcircuit_imp(x, min(index_set(x)), b) endif;
