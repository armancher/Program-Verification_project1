// The recursive candidate result would make the body safety condition
// contradictory if it were allowed to justify the recursive call itself.
function descend(n: Int): Int
    requires n >= 0
    // @CheckError
    ensures result > 0
{
    // @CheckError
    n == 0 ? 0 : descend(n - 2)
}

method client() {
    // @CheckError
    assert descend(0) > 0
}
