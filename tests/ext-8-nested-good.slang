method nested(n: Int)
    requires n >= 0
{
    var i: Int := 0;
    loop
        invariant i >= 0
        decreases n - i
    {
        i < n =>
            var j: Int := 0;
            loop
                invariant j >= 0
                decreases n - j
            {
                j < n =>
                    j := j + 1
            };
            i := i + 1
    }
}