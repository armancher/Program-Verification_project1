function positive_identity(x: Int): Int
    requires x > 0
    ensures result == x
{
    x
}

function predecessor(n: Int): Int
    requires n >= 0
{
    // @CheckError
    positive_identity(n - 1)
}

method client() {
    assert true
}
