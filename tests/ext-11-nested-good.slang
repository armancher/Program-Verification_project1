method nearest_loop() {
    var i: Int := 0;
    loop invariant 0 <= i && i <= 2
         invariant !broke
         decreases 2 - i
    { i < 2 =>
        var j: Int := 0;
        loop invariant j >= 0
             invariant broke ==> j == 7
        { true => j := 7; break };
        assert j == 7;
        assert !broke;
        i := i + 1;
        continue;
        assert false
    };
    assert i == 2
}

method loop_inside_for() {
    for k in 0..2 {
        loop { true => break };
        assert k >= 0
    }
}
