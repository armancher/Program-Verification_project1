function identity(value: Int): Int { value }

method copy(value: Int): Int
    ensures result == value
{
    return value
}

method local_call_arguments_and_target() {
    var x: Int := 42;
    match { true =>
        var x: Int := identity(x);
        assert x == 42;
        x := copy(x + 1);
        assert x == 43
    };
    assert x == 42
}
