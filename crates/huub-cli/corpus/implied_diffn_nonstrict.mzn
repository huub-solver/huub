include "globals.mzn";

% A half-reified `diffn_nonstrict`, which reaches `huub_diffn_nonstrict_int_imp`. The
% second box can have a zero width inside the first box, which only the
% non-strict version allows.
var 0..2: p;
var 0..2: q;
var 0..1: w;
var bool: b;

constraint b -> diffn_nonstrict([0, p], [0, q], [2, w], [2, 1]);

solve satisfy;
