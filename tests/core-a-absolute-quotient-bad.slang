method strictly_positive_quotient(x: Int, y: Int): Int
    requires y != 0
    // @CheckError
    ensures result > 0
{
    var quotient: Int := x / y;
    var absolute: Int;
    match {
        quotient >= 0 => absolute := quotient,
        quotient < 0 => absolute := -quotient
    };
    return absolute
}
