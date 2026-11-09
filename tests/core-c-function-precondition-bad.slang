function reciprocal(x: Int): Int
    requires x != 0
{
    100 / x
}

method client(): Int {
    // @CheckError
    return reciprocal(0)
}