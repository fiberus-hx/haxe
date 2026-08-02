package haxe.atomic;

private final class Data {
	public var value:Int;

	public function new(value:Int) {
		this.value = value;
	}
}

abstract AtomicInt(Data) {
	public inline function new(value:Int) {
		this = new Data(value);
	}

	// NOTE: `this` must be spliced as the receiver with `->value` inside the raw
	// string. Splicing `this.value` directly hoists the field READ into a scalar
	// temp when the receiver is non-trivial (e.g. an array element), so the `&`
	// in the raw code takes the address of a stack copy and updates are lost.

	public inline function add(b:Int):Int {
		return untyped __fiberus__("fib_atomic_int_add(&fib_null_check(", this, ")->value,", b, ")");
	}

	public inline function sub(b:Int):Int {
		return untyped __fiberus__("fib_atomic_int_sub(&fib_null_check(", this, ")->value,", b, ")");
	}

	public inline function and(b:Int):Int {
		return untyped __fiberus__("fib_atomic_int_and(&fib_null_check(", this, ")->value,", b, ")");
	}

	public inline function or(b:Int):Int {
		return untyped __fiberus__("fib_atomic_int_or(&fib_null_check(", this, ")->value,", b, ")");
	}

	public inline function xor(b:Int):Int {
		return untyped __fiberus__("fib_atomic_int_xor(&fib_null_check(", this, ")->value,", b, ")");
	}

	public inline function compareExchange(expected:Int, replacement:Int):Int {
		return untyped __fiberus__("fib_atomic_int_compare_exchange(&fib_null_check(", this, ")->value,", expected, ",", replacement, ")");
	}

	public inline function exchange(value:Int):Int {
		return untyped __fiberus__("fib_atomic_int_exchange(&fib_null_check(", this, ")->value,", value, ")");
	}

	public inline function load():Int {
		return untyped __fiberus__("fib_atomic_int_load(&fib_null_check(", this, ")->value)");
	}

	public inline function store(value:Int):Int {
		return untyped __fiberus__("fib_atomic_int_store(&fib_null_check(", this, ")->value,", value, ")");
	}
}
