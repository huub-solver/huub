include "globals.mzn";

% A half-reified 0-based `subcircuit`, which reaches `huub_subcircuit_imp`.
array [0..2] of var 0..2: x;
var bool: b;

constraint b -> subcircuit(x);

solve satisfy;
