function descend(n: Int): Int
    requires n >= 0
    ensures true
{
    // @CheckError
    descend(n - 1)
}
