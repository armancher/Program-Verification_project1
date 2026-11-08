function increment(x: Int): Int {
    x + 1
}

method client() {
    assert increment(2) == 3
}
