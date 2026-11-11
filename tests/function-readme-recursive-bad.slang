// This README body is now rejected at the termination gate, before using its
// recursive postcondition hypothesis. The terminating false-contract test
// separately checks that an incorrect base case is rejected as a postcondition.
// @CheckError
function fac(n: Int): Int
    requires n >= 0
    ensures result > 0
{
    n == 0 ? 0 : n * fac(n + 1)
}
