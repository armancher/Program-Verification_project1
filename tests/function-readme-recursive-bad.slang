function fac(n: Int): Int
    requires n >= 0
    // @CheckError
    ensures result > 0
{
    n == 0 ? 0 : n * fac(n + 1)
}
