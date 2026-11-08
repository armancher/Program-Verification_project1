method entry_fails(n: Int)
    requires n >= 0
{
    var i: Int := 5;
    loop
        // @CheckError
        invariant i == 0
    {
        i < n => i := i + 1
    }
}