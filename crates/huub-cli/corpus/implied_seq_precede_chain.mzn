include "globals.mzn";

% A half-reified `seq_precede_chain`, which reaches
% `huub_seq_precede_chain_int_imp`.
array [1..3] of var 0..3: x;
var bool: b;

constraint b -> seq_precede_chain(x);

solve satisfy;
