method no_decrease(n: Int) {
    var i: Int := 0;
    loop
        // @CheckError
        decreases n - i
    {
        i < n =>
            i := i - 1
    }
}