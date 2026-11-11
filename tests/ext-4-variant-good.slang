method counts_down(n: Int)
    requires n >= 0
{
    for i in 0..n
        decreases n - i
    {
        assert i < n
    }
}