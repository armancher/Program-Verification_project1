method free_bounds(n: Int)
    requires n > 0
{
    for i in 0..n {
        assert 0 <= i;
        assert i < n
    }
}