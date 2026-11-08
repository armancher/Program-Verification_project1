domain Token {
    function token(value: Int): Token
}

method client(value: Int) {
    var first: Token := token(value);
    var second: Token := token(value);

    assert first == second
}
