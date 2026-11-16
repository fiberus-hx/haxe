/*
 * Fiberus - Fiber Runtime for Haxe
 * Semaphore.hx - counting semaphore for fibers
 */

package sys.thread;

@:coreApi
class Semaphore {
	var lock:Lock;

	public function new(value:Int):Void {
		lock = new Lock();
		for (_ in 0...value)
			lock.release();
	}

	public function acquire():Void {
		lock.wait();
	}

	public function tryAcquire(?timeout:Float):Bool {
		return lock.wait(timeout == null ? 0 : timeout);
	}

	public function release():Void {
		lock.release();
	}
}
