function zero(): Int
    // @CheckError
    ensures result > 0
{
    0
}

method client() {
    // @CheckError
    assert zero() > 0
}
