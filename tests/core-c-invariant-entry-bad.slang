method invariant_entry(n: Int) {
    var i: Int := 0;
    loop
        // @CheckError
        invariant i >= 10
    {
        i < n =>
            i := i + 1
    }
}