method wrong_exit() {
    var x: Int := 0;
    loop invariant x >= 0
    { true => x := 5; break };
    // @CheckError
    assert x == 6
}
