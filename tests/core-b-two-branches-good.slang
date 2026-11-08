method two_branches(n: Int)
    requires n >= 0
{
    var i: Int := 0;
    loop
        invariant i >= 0
        invariant i <= n
    {
        i < n && i % 2 == 0 => i := i + 1,
        i < n => i := i + 1
    }
}