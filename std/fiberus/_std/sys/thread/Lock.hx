/*
 * Fiberus - Fiber Runtime for Haxe
 * Lock.hx - counting lock for fibers
 */

package sys.thread;

import fiberus.Counter;
import fiberus.Fiber;

/**
	A waiter parks its fiber on a Counter; `release` (or the timeout fiber)
	takes it out of the queue and wakes it. Nothing here blocks a carrier.
**/
@:coreApi
class Lock {
	var count:Int;
	var mutex:Mutex;
	var waiters:Array<LockWaiter>;

	public function new():Void {
		count = 0;
		mutex = new Mutex();
		waiters = [];
	}

	public function wait(?timeout:Float):Bool {
		mutex.acquire();
		if (count > 0) {
			count--;
			mutex.release();
			return true;
		}
		if (timeout != null && timeout <= 0) {
			mutex.release();
			return false;
		}
		var w = new LockWaiter();
		waiters.push(w);
		mutex.release();
		// haxe.EventLoop waits 1e9 seconds when it has no timed event: that is
		// "until released", and needs no timeout fiber.
		if (timeout != null && timeout < 1e9)
			expireAfter(w, timeout);
		w.signal.wait(0);
		return w.granted;
	}

	public function release():Void {
		mutex.acquire();
		if (waiters.length == 0) {
			count++;
			mutex.release();
			return;
		}
		var w = waiters.shift();
		mutex.release();
		w.granted = true;
		w.signal.decrement();
	}

	// A fiber that wakes the waiter when its time is up. It sleeps in short
	// steps, so it ends soon after an earlier release. The sleep suspends the
	// fiber only in a build with -D iouring; without it the sleep stops the
	// carrier, as Sys.sleep does there.
	function expireAfter(w:LockWaiter, timeout:Float):Void {
		var deadline = haxe.Timer.stamp() + timeout;
		Fiber.spawn(function(_) {
			while (!w.granted) {
				var left = deadline - haxe.Timer.stamp();
				if (left <= 0)
					break;
				fiberus.io.Timer.sleepSeconds(left < 0.01 ? left : 0.01);
			}
			mutex.acquire();
			var waiting = waiters.remove(w);
			mutex.release();
			if (waiting)
				w.signal.decrement();
		});
	}
}

private class LockWaiter {
	public var signal:Counter;
	public var granted:Bool;

	public function new() {
		signal = Counter.create(1);
		granted = false;
	}
}
