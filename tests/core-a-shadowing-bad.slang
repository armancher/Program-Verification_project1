method branch_does_not_overwrite_outer() {
    var x: Int := 42;
    match { true => var x: Int := 0 };
    // @CheckError
    assert x == 0
}

method wrong_return(): Int
    // @CheckError
    ensures result == 0
{
    var x: Int := 42;
    match { true => var x: Int := 0 };
    return x
}

method outer_assignment_is_not_rolled_back() {
    var x: Int := 42;
    match { true => x := 0 };
    // @CheckError
    assert x == 42
}

method local_remains_free_under_a_different_binder() {
    var x: Int := 42;
    // @CheckError
    assert forall y: Int :: x == 0
}
