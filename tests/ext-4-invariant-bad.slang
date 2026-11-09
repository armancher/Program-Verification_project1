method bad_invariant(n: Int) {
    var c: Int := 0;
    for i in 0..n
        // @CheckError
        invariant c == 0
    {
        c := c + 1
    }
}