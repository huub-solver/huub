include "globals.mzn";

% A half-reified `all_different`, which reaches `huub_all_different_int_imp`.
array [1..3] of var 1..3: x;
var bool: b;

constraint b -> all_different(x);

solve satisfy;
