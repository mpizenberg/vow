//! What Roc needs from its surroundings: memory, and a way to pass text in and out.
const std = @import("std");
const memory = std.heap.wasm_allocator;

extern "env" fn roc_panic(text: [*]const u8, len: usize) void;
extern "env" fn debug(text: [*]const u8, len: usize) void;

pub const panic = std.debug.no_panic;

/// Roc doesn't say how long what it frees is, so the 16 bytes before each block hold its whole size.
const header = 16;
const alignment: std.mem.Alignment = .@"16";

fn whole(at: [*]u8) []u8 {
    const start = at - header;
    const size: *const usize = @ptrCast(@alignCast(start));
    return start[0..size.*];
}

export fn roc_alloc(len: usize, _: usize) [*]u8 {
    const start = memory.rawAlloc(len + header, alignment, 0) orelse @trap();
    const size: *usize = @ptrCast(@alignCast(start));
    size.* = len + header;
    return start + header;
}

export fn roc_dealloc(at: [*]u8, _: usize) void {
    memory.rawFree(whole(at), alignment, 0);
}

export fn roc_realloc(at: [*]u8, len: usize, _: usize) [*]u8 {
    const new = roc_alloc(len, header);
    const old = whole(at)[header..];
    const kept = @min(len, old.len);
    @memcpy(new[0..kept], old[0..kept]);
    roc_dealloc(at, header);
    return new;
}

export fn roc_dbg(text: [*]const u8, len: usize) void {
    debug(text, len);
}

export fn roc_expect_failed(text: [*]const u8, len: usize) void {
    debug(text, len);
}

export fn roc_crashed(text: [*]const u8, len: usize) noreturn {
    roc_panic(text, len);
    @trap();
}

/// A `Str` of Roc. A short one is stored in the struct itself, and its last byte is 128 more than its length.
const Str = extern struct {
    bytes: [*]const u8,
    capacity: usize,
    len: usize,

    fn slice(self: *const Str) []const u8 {
        const inside: *const [12]u8 = @ptrCast(self);
        return if (inside[11] >= 128) inside[0 .. inside[11] - 128] else self.bytes[0..self.len];
    }
};

extern fn roc_main(text: Str) callconv(.c) Str;

var given: [*]u8 = undefined;
var answer: Str = undefined;

/// Where to write `len` bytes of input. The count of zero before them means that Roc never frees them.
export fn input(len: usize) [*]u8 {
    given = roc_alloc(len + header, header) + header;
    @memset((given - 4)[0..4], 0);
    return given;
}

export fn run(len: usize) [*]const u8 {
    answer = roc_main(.{ .bytes = given, .capacity = len << 1, .len = len });
    return answer.slice().ptr;
}

export fn output_len() usize {
    return answer.slice().len;
}
