// Early returns must be rejected, not silently replaced by no-ops.
method wrong_result(): Int
    ensures result == 1
{
    // @CheckError
    return 0;
    return 1
}

method void_return() {
    // @CheckError
    return;
    assert false
}

// Analysis continues for independent methods after an unsupported method.
method client() {
    // @CheckError
    assert false
}
