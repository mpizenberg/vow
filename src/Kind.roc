# Types of the constants that can appear in a script.

Kind := [KInt, KBytes, KStr, KUnit, KBool, KData, KValue, KList(Kind), KPair(Kind, Kind)].{
    is_eq : Kind, Kind -> Bool
    is_eq = |a, b| match (a, b) {
        (KList(x), KList(y)) => Kind.is_eq(x, y)
        (KPair(x, y), KPair(z, w)) => Kind.is_eq(x, z) and Kind.is_eq(y, w)
        (KInt, KInt) | (KBytes, KBytes) | (KStr, KStr) | (KUnit, KUnit) | (KBool, KBool) | (KData, KData) | (KValue, KValue) => Bool.True
        _ => Bool.False
    }
}
