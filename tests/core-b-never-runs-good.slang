method never_runs(n: Int)
    requires n < 0
{
    var i: Int := 0;
    loop
        invariant i == 0
    {
        i < n => i := i + 1
    };
    assert i == 0
}