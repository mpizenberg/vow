Hex :: [].{
    encode : List(U8) -> Str
    encode = |bytes| {
        digit = |n| if n < 10 { '0' + n } else { 'a' + (n - 10) }
        var $out = List.with_capacity(bytes.len() * 2)
        for b in bytes {
            $out = $out.append(digit(b // 16)).append(digit(b % 16))
        }
        Str.from_utf8_lossy($out)
    }

    decode : Str -> Try(List(U8), [BadHex])
    decode = |text| {
        chars = text.to_utf8()
        if chars.len() % 2 == 1 {
            return Err(BadHex)
        }
        var $out = List.with_capacity(chars.len() // 2)
        var $high = 0
        var $i = 0
        for c in chars {
            n = nibble(c)?
            if $i % 2 == 0 {
                $high = n * 16
            } else {
                $out = $out.append($high + n)
            }
            $i = $i + 1
        }
        Ok($out)
    }
}

nibble : U8 -> Try(U8, [BadHex])
nibble = |c| {
    if c >= '0' and c <= '9' {
        Ok(c - '0')
    } else if c >= 'a' and c <= 'f' {
        Ok(c - 'a' + 10)
    } else if c >= 'A' and c <= 'F' {
        Ok(c - 'A' + 10)
    } else {
        Err(BadHex)
    }
}

expect Hex.decode("00ff1A") == Ok([0, 255, 26])
expect Hex.encode([0, 255, 26]) == "00ff1a"
expect Hex.decode("0") == Err(BadHex)
