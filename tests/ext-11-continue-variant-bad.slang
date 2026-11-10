method continue_without_decrease() {
    var n: Int := 1;
    loop invariant n == 1
        // @CheckError
        decreases n
    { true => continue; n := n - 1 }
}
