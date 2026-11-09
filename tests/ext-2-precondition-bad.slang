method positive(n: Int): Int
    requires n > 0
    ensures result == n
{
    return n
}

method client(): Int {
    var r: Int;
    // @CheckError
    r := positive(0);
    return r
}