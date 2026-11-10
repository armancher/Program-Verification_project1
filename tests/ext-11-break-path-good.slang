method break_path() {
    var x: Int := 0;
    loop invariant x >= 0
    { true =>
        x := 5;
        break;
        assert false;
        x := 99
    };
    // The actual break path retains x = 5, beyond the invariant's precision.
    assert x == 5
}

method unreachable_break() {
    var x: Int := 0;
    loop invariant x == 0
    { true =>
        match { x != 0 => break };
        continue
    };
    // No invented exit for the syntactically present but unreachable break.
    assert false
}
