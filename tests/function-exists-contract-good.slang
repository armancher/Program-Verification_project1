// Existentials occur in a precondition, its public safety lemma, and both
// concrete and abstract published postconditions.
function identity(n: Int): Int
    requires exists x: Int :: x != 0 ==> 10 / x == 10 / x
    ensures exists x: Int :: x == result
{
    n
}

function abstract_value(): Int
    ensures exists x: Int :: x == result

method client() {
    assert identity(3) == 3;
    assert exists x: Int :: x == abstract_value()
}
