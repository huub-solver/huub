include "globals.mzn";

% A half-reified `table`, which reaches `huub_table_int_imp`.
array [1..2] of var 0..2: x;
var bool: b;

constraint b -> table(x, [| 0, 1 | 1, 2 | 2, 2 |]);

solve satisfy;
