domain Pair {
    function pair(x: Int, y: Int): Pair
    function fst(value: Pair): Int
    function snd(value: Pair): Int

    axiom forall x: Int :: forall y: Int :: fst(pair(x, y)) == x
    axiom forall x: Int :: forall y: Int :: snd(pair(x, y)) == y
}

method client(x: Int, y: Int) {
    var xy: Pair := pair(x, y);

    assert fst(xy) == x;
    assert snd(xy) == y
}
