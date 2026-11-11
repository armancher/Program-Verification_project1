// A legal self-call cannot establish an inconsistent contract by itself.
// @CheckError
function stagnant(n: Int): Int
    requires n >= 0
    ensures false
{
    stagnant(n)
}

// A decreasing argument without a lower bound is not sufficient.
// @CheckError
function unbounded(n: Int): Int {
    n == 0 ? 0 : unbounded(n - 1)
}

// Incrementing both arguments keeps their difference unchanged.
// @CheckError
function drifting(i: Int, end: Int): Int
    requires i <= end
{
    i == end ? 0 : drifting(i + 1, end + 1)
}

// Each branch decreases a different parameter; no single candidate works.
// @CheckError
function bounce(a: Int, b: Int): Int
    requires a >= 0 && b >= 0
{
    a > 0 ? bounce(a - 1, b + 1) : (b > 0 ? bounce(a + 1, b - 1) : 0)
}

// No integer parameter is available to rank this inconsistent equation.
// @CheckError
function paradox(): Bool {
    !paradox()
}

// The bound n must not capture the current invocation's ranking parameter.
// n - 1 is smaller than the bound n, but not necessarily than the entry n.
// @CheckError
function shadowed(n: Int): Bool
    requires n >= 0
{
    n == 0 ? true : (forall n: Int :: n >= 1 ==> shadowed(n - 1))
}

method client() {
    // Rejected functions publish no definition or contract.
    // @CheckError
    assert false
}
