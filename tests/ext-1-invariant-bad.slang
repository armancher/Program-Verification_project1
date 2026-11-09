method bad_invariant() {
    var acc: Int := 0;
    for i in 0..3
        // @CheckError
        invariant acc == 0
    {
        acc := acc + i
    }
}