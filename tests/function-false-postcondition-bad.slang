function bad(): Int
    // @CheckError
    ensures false
{
    0
}

method client() {
    assert true
}
