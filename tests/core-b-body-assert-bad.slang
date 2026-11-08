method body_assert(n: Int)
    requires n >= 0
{
    var i: Int := 0;
    loop
        invariant i >= 0
    {
        i < n =>
            // @CheckError
            assert i > 0;
            i := i + 1
    }
}