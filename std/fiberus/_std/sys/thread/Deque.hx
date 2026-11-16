/*
 * Fiberus - Fiber Runtime for Haxe
 * Deque.hx - double-ended queue between fibers
 */

package sys.thread;

@:coreApi
class Deque<T> {
	var items:Array<T>;
	var mutex:Mutex;
	var available:Lock; // one release for each item

	public function new():Void {
		items = [];
		mutex = new Mutex();
		available = new Lock();
	}

	public function add(i:T):Void {
		mutex.acquire();
		items.push(i);
		mutex.release();
		available.release();
	}

	public function push(i:T):Void {
		mutex.acquire();
		items.unshift(i);
		mutex.release();
		available.release();
	}

	public function pop(block:Bool):Null<T> {
		if (!available.wait(block ? null : 0))
			return null;
		mutex.acquire();
		var i = items.shift();
		mutex.release();
		return i;
	}
}
