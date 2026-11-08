function reciprocal(x: Int): Int
    requires x != 0
    ensures result == 10 / x
{
    10 / x
}

method client() {
    assert reciprocal(2) == 5
}
