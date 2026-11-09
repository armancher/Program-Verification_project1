method nested() {
    var acc: Int := 0;
    for i in 0..3 {
        for j in 0..3 {
            acc := acc + 1
        }
    };
    assert acc == 9
}