function nonzero_product(x: Int): Int
    requires x != 0
    ensures result * x != 0
{
    1
}

method client() {
    // @CheckError
    assert nonzero_product(0) == 0
}
