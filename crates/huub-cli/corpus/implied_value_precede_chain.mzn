include "globals.mzn";

% A half-reified `value_precede_chain` with values that are not the sequence
% `1..n`, which reaches `huub_value_precede_chain_int_imp`.
array [1..3] of var 1..4: x;
var bool: b;

constraint b -> value_precede_chain([3, 1, 4], x);

solve satisfy;
