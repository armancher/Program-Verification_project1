function down(n: Int): Int
    requires n >= 5
    ensures result >= 0
{
    n == 5 ? 0 : 1 + down(n - 1)
}

function negative_limit(n: Int): Int
    requires n >= -5
    ensures result >= 0
{
    n == -5 ? 0 : 1 + negative_limit(n - 1)
}

method client() {
    assert down(5) == 0;
    assert down(7) >= 0;
    assert negative_limit(-5) == 0;
    assert negative_limit(2) >= 0
}
