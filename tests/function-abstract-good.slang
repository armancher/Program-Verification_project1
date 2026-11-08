function positive(x: Int): Int
    ensures result > 0

method client() {
    assert positive(10) > 0
}
