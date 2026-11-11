// Reject the whole cycle before either contradictory equation is published.
// @CheckError
function first(): Bool {
    !second()
}

// @CheckError
function second(): Bool {
    first()
}

method client() {
    // @CheckError
    assert false
}
