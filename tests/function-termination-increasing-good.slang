function up(n: Int): Int
    requires n <= 10
    ensures result >= 0
{
    n == 10 ? 0 : 1 + up(n + 1)
}

function count(i: Int, end: Int): Int
    requires i <= end
    ensures result >= 0
{
    i == end ? 0 : 1 + count(i + 1, end)
}

// Both parameters change: the complete next measure must be substituted.
function moving(i: Int, end: Int): Int
    requires i <= end
    ensures result >= 0
{
    i == end ? 0 : 1 + moving(i + 2, end + 1)
}

method client() {
    assert up(10) == 0;
    assert up(-3) >= 0;
    assert count(-3, 4) >= 0;
    assert moving(0, 3) >= 0
}
