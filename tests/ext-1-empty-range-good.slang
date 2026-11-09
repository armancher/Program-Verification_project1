method empty_range() {
    var acc: Int := 7;
    for i in 5..5 {
        acc := acc + i
    };
    assert acc == 7
}