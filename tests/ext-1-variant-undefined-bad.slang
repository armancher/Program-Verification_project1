method undefined_for_variant() {
    var d: Int := 0;
    for i in 0..2
        // @CheckError
        decreases 1 / d
    {
        assert true
    }
}