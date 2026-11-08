function unsafe_requirement(x: Int): Int
    // @CheckError
    requires 10 / x > 0
{
    x
}

method client() {
    assert true
}
