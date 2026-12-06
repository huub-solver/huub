include "globals.mzn";

% A half-reified 1-based `circuit`, which reaches `huub_circuit_imp`.
array [1..3] of var 1..3: x;
var bool: b;

constraint b -> circuit(x);

solve satisfy;
