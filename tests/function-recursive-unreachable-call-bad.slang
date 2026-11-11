// Merely containing a recursive call does not make its contract available
// outside that call's evaluation path.
function unreachable(n: Int): Int
    requires n >= 0
    // @CheckError
    ensures false
{
    true ? 0 : unreachable(n)
}

method client() {
    // @CheckError
    assert false
}
