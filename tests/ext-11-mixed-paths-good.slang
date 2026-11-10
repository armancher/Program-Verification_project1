method mixed(n: Int)
    requires n >= 0
{
    var i: Int := 0;
    loop invariant 0 <= i && i <= n
         decreases n - i
    { i < n =>
        i := i + 1;
        match {
            i == 2 => break,
            i % 2 == 0 => continue
        };
        assert i % 2 != 0
    };
    assert i == n || i == 2
}
