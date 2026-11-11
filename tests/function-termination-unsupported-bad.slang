// This function terminates, but needs |n| rather than a supported difference.
// Rejection means termination was not proved, not that divergence was proved.
// @CheckError
function toward_zero(n: Int): Int {
    n == 0 ? 0 : (n > 0 ? toward_zero(n - 1) : toward_zero(n + 1))
}

method client() {
    // No definition is published after an unsupported termination proof.
    // @CheckError
    assert toward_zero(0) == 0
}
