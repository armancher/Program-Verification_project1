method index_scopes() {
    var i: Int := 3;
    for i in 0..1 { assert i == 0 };
    assert i == 3;
    // The bounds use the outer i; the invariant and body use the new index.
    for i in i..(i + 1)
        invariant i >= 3
    {
        assert i == 3;
        var i: Int := i + 10;
        assert i == 13
    };
    assert i == 3;
    for i in 1..2 {
        for i in 0..1 { assert i == 0 };
        assert i == 1
    };
    assert i == 3
}
