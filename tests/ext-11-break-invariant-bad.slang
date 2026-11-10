method wrong_break_invariant() {
    var x: Int := 0;
    loop
        // @CheckError
        invariant broke ==> x == 5
    { true => x := 4; break }
}

method undefined_break_invariant() {
    var x: Int := 1;
    loop
        // @CheckError
        invariant broke ==> 1 / x > 0
    { true => x := 0; break }
}
