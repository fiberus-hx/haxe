/*
 * Fiberus - Fiber Runtime for Haxe
 * NativeArray.hx - memcpy fast paths for specialized (contiguous, unboxed)
 * arrays — the cpp.NativeArray.blit analog.
 *
 * Bounds-checked in Haxe; the raw copies run under the GC lock, so the
 * buffers cannot move mid-copy. Array<Float32> is backed by FibFloat32Array
 * (contiguous float storage), haxe.io.Bytes by FibBytesData.
 */

package fiberus;

import haxe.io.Bytes;
import haxe.io.Error;

@:access(haxe.io.Bytes)
class NativeArray {
	/** Copy len elements between Float32 arrays. Overlap-safe (memmove). */
	public static function blitFloat32(dst:Array<Float32>, dstPos:Int, src:Array<Float32>, srcPos:Int, len:Int):Void {
		if (dstPos < 0 || srcPos < 0 || len < 0 || dstPos + len > dst.length || srcPos + len > src.length)
			throw Error.OutsideBounds;
		untyped __fiberus__("memmove(fib_null_check(", dst, ")->data + ", dstPos, ", fib_null_check(", src, ")->data + ", srcPos, ", (size_t)", len, " * sizeof(float))");
	}

	/** Reinterpreting copy: count f32 elements into Bytes at a byte offset. */
	public static function blitFloat32ToBytes(dst:Bytes, dstBytePos:Int, src:Array<Float32>, srcPos:Int, count:Int):Void {
		if (dstBytePos < 0 || srcPos < 0 || count < 0 || dstBytePos + count * 4 > dst.length || srcPos + count > src.length)
			throw Error.OutsideBounds;
		untyped __fiberus__("memcpy(fib_bytes_data(", dst.b, ") + ", dstBytePos, ", fib_null_check(", src, ")->data + ", srcPos, ", (size_t)", count, " * sizeof(float))");
	}

	/** Reinterpreting copy: count f32 elements out of Bytes at a byte offset. */
	public static function blitBytesToFloat32(dst:Array<Float32>, dstPos:Int, src:Bytes, srcBytePos:Int, count:Int):Void {
		if (dstPos < 0 || srcBytePos < 0 || count < 0 || dstPos + count > dst.length || srcBytePos + count * 4 > src.length)
			throw Error.OutsideBounds;
		untyped __fiberus__("memcpy(fib_null_check(", dst, ")->data + ", dstPos, ", fib_bytes_data(", src.b, ") + ", srcBytePos, ", (size_t)", count, " * sizeof(float))");
	}
}
