method branch_return(): Int {
    match {
        false =>
            // @CheckError
            return 0,
        true =>
            // @CheckError
            return 1
    }
}

method loop_return(): Int {
    loop {
        true =>
            // @CheckError
            return 0
    };
    return 1
}

method for_return(): Int {
    for i in 0..1 {
        // @CheckError
        return 0
    };
    return 1
}
