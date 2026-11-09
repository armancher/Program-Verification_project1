method count_up(n: Int): Int
    requires n >= 0
    ensures result == n
{
    var c: Int := 0;
    for i in 0..n
        invariant c == i
    {
        c := c + 1
    };
    return c
}