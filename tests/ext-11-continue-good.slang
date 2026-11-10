method count(n: Int)
    requires n >= 0
{
    var i: Int := 0;
    loop invariant 0 <= i && i <= n
         decreases n - i
    { i < n =>
        i := i + 1;
        continue;
        assert false;
        i := n + 1
    };
    assert i == n
}
