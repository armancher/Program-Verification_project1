method not_always_positive(x: Int): Int
    requires x >= 0
    // @CheckError
    ensures result > 0
{
    return x
}
