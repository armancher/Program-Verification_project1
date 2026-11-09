method postcondition(x: Int): Int
    // @CheckError
    ensures result > x
{
    return x
}