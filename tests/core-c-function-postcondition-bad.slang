function always_positive(x: Int): Int
    // @CheckError
    ensures result > 0
{
    x
}