// Professor's example, with an invariant and a final return for Core A.
method client(): Int {
    var i: Int := 0;
    loop
        invariant 0 <= i && i <= 15
        invariant !broke ==> i < 15
        invariant broke ==> i == 15
        decreases 15 - i
    { true =>
        i := i + 1;
        match { i == 15 => break }
    };
    assert i == 15;
    return i
}
