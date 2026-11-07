method count_up(n: Int): Int
    requires n >= 0
    ensures result == n
{
    var i: Int := 0;
    loop
        invariant i >= 0
        invariant i <= n
    {
        i < n => i := i + 1
    };
    return i
}