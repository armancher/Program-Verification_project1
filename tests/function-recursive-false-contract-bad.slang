// A terminating recursive body must still prove its base case. Its candidate
// recursive contract must not become a contradictory global assumption.
function descend(n: Int): Int
    requires n >= 0
    // @CheckError
    ensures false
{
    n == 0 ? 0 : descend(n - 1)
}

method client() {
    // A failed function publishes no contract or definition.
    // @CheckError
    assert false
}
