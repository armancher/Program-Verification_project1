function unsafe(x: Int): Int
    // @CheckError
    ensures 10 / x > result

method client() {
    assert true
}
