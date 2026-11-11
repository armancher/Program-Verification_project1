method client(n: Int) {
    assert exists x: Int :: x == 0;
    assert exists x: Int :: x == n;
    assert forall x: Int :: exists y: Int :: y > x;
    assert !(exists x: Int :: x < x);
    assert exists x: Int :: x != 0 ==> 10 / x == 10 / x
}
