// An outer guard must not become bound by an inner quantifier of the same name.
method guarded_forall(x: Int)
    requires x != 0
{
    // @CheckError
    assert x != 0 ==> (forall x: Int :: 1 / x == 1 / x)
}

method conditional_forall(x: Int)
    requires x != 0
{
    // @CheckError
    assert x != 0 ? (forall x: Int :: 1 / x == 1 / x) : true
}

method conditional_else_forall(x: Int)
    requires x != 0
{
    // @CheckError
    assert x == 0 ? true : (forall x: Int :: 1 / x == 1 / x)
}

// Contract safety uses direct obligations rather than executable IVL assertions.
method guarded_postcondition(x: Int)
    requires x != 0
    // @CheckError
    ensures x != 0 ==> (forall x: Int :: 1 / x == 1 / x)
{
    assert true
}
