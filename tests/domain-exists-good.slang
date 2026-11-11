domain Token {
    function selected(t: Token): Bool
    axiom exists t: Token :: selected(t)
}

method client() {
    assert exists t: Token :: selected(t)
}
