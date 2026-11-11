method index_does_not_overwrite_outer() {
    var i: Int := 42;
    for i in 0..1 { assert i == 0 };
    // @CheckError
    assert i == 0
}
