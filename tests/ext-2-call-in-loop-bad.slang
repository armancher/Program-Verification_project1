method bump(x: Int): Int
    ensures result == x + 1
{
    return x + 1
}

method unsound(n: Int): Int
    requires n >= 2
    // @CheckError
    ensures result == 0
{
    var c: Int := 0;
    for i in 0..n {
        c := bump(c)
    };
    return c
}