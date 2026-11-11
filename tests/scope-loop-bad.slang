method loop_local_does_not_overwrite_outer() {
    var x: Int := 42;
    loop { true => var x: Int := 0; break };
    // @CheckError
    assert x == 0
}
