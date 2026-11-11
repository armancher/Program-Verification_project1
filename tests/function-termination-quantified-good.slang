function all_smaller(n: Int): Bool
    requires n >= 0
    ensures result
{
    n == 0 ? true : (forall k: Int :: (0 <= k && k < n) ==> all_smaller(k))
}

method client() {
    assert all_smaller(2)
}
