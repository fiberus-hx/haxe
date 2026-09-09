/*
 * Fiberus - Fiber Runtime for Haxe
 * Mutex.hx - Recursive fiber-level mutex.
 *
 * The previous no-op ("fibers don't preempt each other, mutual exclusion is
 * implicit") was wrong on two counts: fibers on different carrier threads
 * (Fiber.createWorkers) run in true parallel, and a fiber that yields or awaits
 * I/O inside a critical section must keep other fibers out until it releases.
 *
 * Design (same queue mechanics as fiberdb's WriteLock): a CAS'd lock word, a
 * spinlocked FIFO of fiberus.Counter signals for contended acquirers, and direct
 * lock handoff on release. A contended acquire PARKS the fiber on its Counter,
 * so the carrier keeps running other fibers — no OS thread blocks. From the main
 * fiber (no user fiber) Counter.wait spin-yields instead.
 *
 * Recursive per the Haxe contract: the owner may re-acquire and must release as
 * many times. Owner identity is the runtime fiber handle (Fiber_current(): the
 * per-carrier main fiber outside a user fiber), stable across yields and
 * carrier migration.
 */

package sys.thread;

import fiberus.Fiber;
import fiberus.Counter;
import haxe.atomic.AtomicInt;

@:coreApi
class Mutex {
	var state:AtomicInt; // 0 = free, 1 = held
	var owner:haxe.Int64; // fiber handle of the holder, 0 while free / in handoff
	var depth:Int; // recursive acquire count of the holder
	var queueLock:AtomicInt;
	var waitQueue:Array<Counter>;

	public function new():Void {
		state = new AtomicInt(0);
		owner = haxe.Int64.ofInt(0);
		depth = 0;
		queueLock = new AtomicInt(0);
		waitQueue = [];
	}

	static inline function self():haxe.Int64 {
		return untyped __fiberus__("(int64_t)(uintptr_t)Fiber_current()");
	}

	public function acquire():Void {
		var me = self();
		if (state.load() == 1 && owner == me) {
			depth++;
			return;
		}
		if (state.compareExchange(0, 1) != 0) {
			var signal = Counter.create(1);
			// Re-check under the queue lock: release() mutates state under it too,
			// which closes the lost-wakeup window (release sees an empty queue and
			// frees the lock right before we push our signal).
			spinLock();
			if (state.compareExchange(0, 1) != 0) {
				waitQueue.push(signal);
				spinUnlock();
				signal.wait(0); // parked until release() hands the lock over
			} else {
				spinUnlock();
			}
			signal.done();
		}
		owner = me;
		depth = 1;
	}

	public function tryAcquire():Bool {
		var me = self();
		if (state.load() == 1 && owner == me) {
			depth++;
			return true;
		}
		if (state.compareExchange(0, 1) != 0)
			return false;
		owner = me;
		depth = 1;
		return true;
	}

	public function release():Void {
		if (--depth > 0)
			return;
		owner = haxe.Int64.ofInt(0);
		spinLock();
		if (waitQueue.length > 0) {
			var next = waitQueue.shift();
			spinUnlock();
			next.decrement(); // lock stays held (state 1); ownership passes to the woken fiber
			return;
		}
		state.store(0);
		spinUnlock();
	}

	function spinLock():Void {
		if (queueLock.compareExchange(0, 1) == 0)
			return;
		var spins = 0;
		while (queueLock.compareExchange(0, 1) != 0) {
			if ((++spins & 0x7) == 0)
				Fiber.yield(); // let the (microsecond) queue-lock holder run
		}
	}

	inline function spinUnlock():Void {
		queueLock.store(0);
	}
}
