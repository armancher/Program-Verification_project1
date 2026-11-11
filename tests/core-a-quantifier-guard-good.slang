method inactive_outer_guard(x: Int)
    requires x == 0
{
    // The quantified expression is not evaluated on this path.
    assert x != 0 ==> (forall x: Int :: 1 / x == 1 / x);
    assert x != 0 ? (forall x: Int :: 1 / x == 1 / x) : true
}

method safe_internal_guard(x: Int)
    requires x != 0
{
    // This guard belongs inside the quantifier and excludes its zero value.
    assert x != 0 ==> (forall x: Int :: x != 0 ==> 1 / x == 1 / x);
    assert x != 0 ? (forall x: Int :: x != 0 ==> 1 / x == 1 / x) : true;
    // Every nested binder gets its own guard scope.
    assert x != 0 ==> (forall x: Int :: x != 0 ==>
        (forall x: Int :: x != 0 ==> 1 / x == 1 / x))
}
