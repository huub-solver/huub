include "globals.mzn";

% A half-reified `disjunctive_strict` with fixed durations, which reaches
% `huub_disjunctive_strict_imp`, and one with a decision duration, which is
% decomposed under the implication.
array [1..3] of var 0..3: s;
var 0..1: d;
var bool: b;
var bool: c;

constraint b -> disjunctive_strict(s, [2, 1, 1]);
constraint c -> disjunctive_strict([s[1], s[2]], [1, d]);

solve satisfy;
