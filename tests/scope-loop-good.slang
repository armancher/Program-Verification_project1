method shadow_before_break() {
    var x: Int := 42;
    loop invariant x == 42
    { true => var x: Int := 0; assert x == 0; break };
    assert x == 42
}

method shadow_before_continue() {
    var x: Int := 42;
    var i: Int := 0;
    loop invariant x == 42
         invariant 0 <= i && i <= 2
         decreases 2 - i
    { i < 2 =>
        var x: Int := 0;
        assert x == 0;
        i := i + 1;
        continue
    };
    assert x == 42;
    assert i == 2
}
