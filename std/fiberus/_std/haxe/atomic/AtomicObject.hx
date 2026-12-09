package haxe.atomic;

private class ObjectRef {}

private final class ObjectData {
	public var ptr:ObjectRef;

	public function new() {
		this.ptr = null;
	}
}

abstract AtomicObject<T:{}>(ObjectData) {
	public inline function new(value:T) {
		var d = new ObjectData();
		var v:T = value;
		untyped __fiberus__("fib_atomic_ptr_store_gc((FibObject*)", d, ",(void**)&", d, "->ptr,(void*)", v, ")");
		this = d;
	}

	public inline function compareExchange(expected:T, replacement:T):T {
		var d = this;
		var e:T = expected;
		var r:T = replacement;
		return untyped __fiberus__("(void*)fib_atomic_obj_compare_exchange_gc((FibObject*)fib_null_check(", d, "),(void**)&fib_null_check(", d, ")->ptr,(void*)", e, ",(void*)", r, ")");
	}

	public inline function exchange(value:T):T {
		var d = this;
		var v:T = value;
		return untyped __fiberus__("(void*)fib_atomic_ptr_exchange_gc((FibObject*)fib_null_check(", d, "),(void**)&fib_null_check(", d, ")->ptr,(void*)", v, ")");
	}

	public inline function load():T {
		return untyped __fiberus__("(void*)fib_atomic_ptr_load((void**)&fib_null_check(", this, ")->ptr)");
	}

	public inline function store(value:T):T {
		var d = this;
		var v:T = value;
		return untyped __fiberus__("(void*)fib_atomic_ptr_store_gc((FibObject*)fib_null_check(", d, "),(void**)&fib_null_check(", d, ")->ptr,(void*)", v, ")");
	}
}
