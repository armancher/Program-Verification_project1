method exit_invariant() {
    var x: Int := 0;
    for i in 0..1
        // @CheckError
        invariant x == 0
    {
        x := 1
    }
}