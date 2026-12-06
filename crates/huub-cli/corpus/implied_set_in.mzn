% A half-reified set membership, which reaches `set_in_imp`.
var 0..4: x;
var bool: b;

constraint b -> x in {0, 2, 3};

solve satisfy;
