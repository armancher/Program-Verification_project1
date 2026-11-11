method impossible() {
    // @CheckError
    assert exists x: Int :: x > x
}

method unsafe() {
    // Safety remains conservative: every quantified denominator must be safe,
    // even though some witnesses could make the expression defined and true.
    // @CheckError
    assert exists x: Int :: 10 / x == 0
}

method shadowed_guard(x: Int)
    requires x != 0
{
    // The outer guard must not be captured by the inner quantifier.
    // @CheckError
    assert x != 0 ==> (exists x: Int :: 1 / x == 1 / x)
}
