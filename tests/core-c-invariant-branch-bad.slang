method invariant_branch(step: Int) {
    var i: Int := 0;
    loop
        // @CheckError
        invariant i >= 0
    {
        step == 0 =>
            i := i + 1,
        step == 1 =>
            i := i - 1
    }
}