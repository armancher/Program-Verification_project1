method local_scopes() {
    var x: Int := 42;
    match { true =>
        // The initializer reads the outer x; subsequent uses read the new x.
        var x: Int := x + 1;
        assert x == 43;
        match { true => var x: Bool := true; assert x };
        assert x == 43
    };
    assert x == 42;
    // An assignment without a new declaration still changes the outer x.
    match { true => x := 7 };
    assert x == 7
}

method quantified_names() {
    var x: Int := 42;
    assert forall x: Int :: x == x;
    assert forall y: Int :: x == 42;
    assert forall x: Int :: (forall x: Int :: x == x);
    assert x == 42
}

method return_outer(): Int
    ensures result == 42
{
    var x: Int := 42;
    match { true => var x: Int := 0 };
    return x
}

method parameter_shadow(x: Int): Int
    ensures result == x + 1
{
    // The specification still refers to the input parameter.
    var x: Int := x + 1;
    return x
}
