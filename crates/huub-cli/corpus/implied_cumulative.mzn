include "globals.mzn";

% A half-reified `cumulative` with a decision duration, which reaches
% `huub_cumulative_imp`.
array [1..3] of var 0..2: s;
var 0..2: d;
var bool: b;

constraint b -> cumulative(s, [2, d, 1], [1, 1, 2], 2);

solve satisfy;
