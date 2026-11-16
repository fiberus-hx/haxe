/*
 * Fiberus - Fiber Runtime for Haxe
 * Condition.hx - condition variable for fibers
 */

package sys.thread;

@:coreApi
class Condition {
	var mutex:Mutex;
	var queueMutex:Mutex;
	var waiters:Array<Lock>;

	public function new():Void {
		mutex = new Mutex();
		queueMutex = new Mutex();
		waiters = [];
	}

	public function acquire():Void {
		mutex.acquire();
	}

	public function tryAcquire():Bool {
		return mutex.tryAcquire();
	}

	public function release():Void {
		mutex.release();
	}

	public function wait():Void {
		// In the queue before the mutex is free: a signal between the release
		// and the wait is counted by the Lock and not lost.
		var w = new Lock();
		queueMutex.acquire();
		waiters.push(w);
		queueMutex.release();
		mutex.release();
		w.wait();
		mutex.acquire();
	}

	public function signal():Void {
		queueMutex.acquire();
		var w = waiters.shift();
		queueMutex.release();
		if (w != null)
			w.release();
	}

	public function broadcast():Void {
		queueMutex.acquire();
		var all = waiters;
		waiters = [];
		queueMutex.release();
		for (w in all)
			w.release();
	}
}
