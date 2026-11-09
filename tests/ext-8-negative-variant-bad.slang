method negative_variant(n: Int) {
    var i: Int := 0;
    loop
        // @CheckError
        decreases n - i
    {
        true =>
            i := i + 1
    }
}