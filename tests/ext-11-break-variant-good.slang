method exit_without_decrease() {
    var n: Int := 1;
    loop invariant n == 1
         decreases n
    { true => break };
    assert n == 1
}
