domain Unsafe {
    function value(x: Int): Int

    // @CheckError
    axiom forall x: Int :: value(x) == 10 / x
}

method client() {
    assert true
}
