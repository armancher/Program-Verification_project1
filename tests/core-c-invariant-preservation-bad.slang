method invariant_preservation(n: Int) {
    var i: Int := 0;
    loop
        // @CheckError
        invariant i == 0
    {
        i < n =>
            i := i + 1
    }
}