method wrong_continue_invariant() {
    var x: Int := 0;
    loop
        // @CheckError
        invariant x == 0
    { true => x := 1; continue; x := 0 }
}
