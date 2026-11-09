method ping(n: Int)
    requires n >= 0
{
    match {
        n > 0 =>
            pong(n - 1),
        true =>
            assert true
    }
}

method pong(n: Int)
    requires n >= 0
{
    match {
        n > 0 =>
            ping(n - 1),
        true =>
            assert true
    }
}