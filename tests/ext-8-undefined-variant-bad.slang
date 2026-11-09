method undefined_variant(n: Int) {
    var d: Int := 1;
    var k: Int := 5;
    loop
        // @CheckError
        decreases (n / d) - (n / d) + k
    {
        d != 0 && k > 0 =>
            d := 0;
            k := k - 1
    }
}