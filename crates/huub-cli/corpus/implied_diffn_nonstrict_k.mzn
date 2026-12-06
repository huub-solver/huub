include "globals.mzn";

% A half-reified `diffn_nonstrict_k`, which reaches `huub_diffn_nonstrict_k_int_imp`. The
% second box can have a zero width inside the first box, which only the
% non-strict version allows.
var 0..2: p;
var 0..2: q;
var 0..1: w;
var bool: b;

constraint b -> diffn_nonstrict_k([| 0, 0 | p, q |], [| 2, 2 | w, 1 |]);

solve satisfy;
