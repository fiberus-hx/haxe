/*
 * Fiberus - Fiber Runtime for Haxe
 * Thread.hx - sys.thread.Thread on fibers
 *
 * A Haxe thread is a fiber: Thread.create spawns one on the least-loaded
 * carrier, and the scheduler can move it between carriers. The first
 * Thread.create starts the worker carriers (one for each CPU, -D
 * multithreaded builds) when the program did not call Fiber.createWorkers,
 * so threads run in parallel as on other targets. A thread's identity is
 * the fiber id, not the carrier, so Thread.current() is stable when the
 * fiber moves. The synchronisation classes (Mutex, Lock, Semaphore,
 * Condition, Deque) park the fiber and never block a carrier.
 *
 * A fiber that Thread.create did not make (Fiber.spawn) has no Thread of its
 * own: Thread.current() gives it one native Thread per carrier.
 * sys.thread.Tls is storage per carrier, not per Thread.
 */

package sys.thread;

import fiberus.Fiber;

class Thread {
	static var threads:Array<Thread>;
	static var mutex:Mutex;
	static var mainThread:Thread;
	static var carrierThread:Tls<Thread>;
	static var workersChecked:Bool = false;

	var fiberId:haxe.Int64; // -1 until the fiber runs
	var messages:Deque<Dynamic>;

	public var events(default, null):Null<haxe.EventLoop>;
	public var isBlocking:Bool = true;
	public var name(default, set):Null<String>;
	public var isNative(default, null):Bool;

	function new() {
		fiberId = -1;
	}

	function set_name(n) {
		name = n;
		return n;
	}

	public function toString() {
		return "Thread#" + (name ?? Std.string(fiberId));
	}

	public function sendMessage(msg:Dynamic) {
		if (messages == null) {
			mutex.acquire();
			if (messages == null)
				messages = new Deque();
			mutex.release();
		}
		messages.add(msg);
	}

	public function disposeNative() {}

	function dispose() {
		mutex.acquire();
		threads.remove(this);
		mutex.release();
		events.dispose();
	}

	public static function readMessage(blocking:Bool):Null<Dynamic> {
		var t = current();
		if (t.messages == null) {
			mutex.acquire();
			if (t.messages == null)
				t.messages = new Deque();
			mutex.release();
		}
		return t.messages.pop(blocking);
	}

	public static function current():Thread {
		var id = Fiber.currentId();
		if (id == Fiber.mainId())
			return mainThread;
		mutex.acquire();
		for (t in threads)
			if (t.fiberId == id) {
				mutex.release();
				return t;
			}
		mutex.release();
		var t = carrierThread.value;
		if (t == null) {
			t = new Thread();
			t.isNative = true;
			carrierThread.value = t;
		}
		return t;
	}

	public static inline function main() {
		return mainThread;
	}

	public static function create(?name:String, job:() -> Void, ?onAbort):Thread {
		if (!workersChecked) {
			workersChecked = true;
			if (Fiber.getWorkerCount() == 0) {
				var cpus:Int = untyped __fiberus__("(int)sysconf(_SC_NPROCESSORS_ONLN)");
				if (cpus > 1)
					Fiber.createWorkers(cpus - 1); // a no-op without -D multithreaded
			}
		}
		var t = new Thread();
		t.events = new haxe.EventLoop();
		t.events.thread = t;
		if (name != null)
			t.name = name;
		if (onAbort != null)
			t.onAbort = onAbort;
		mutex.acquire();
		threads.push(t);
		mutex.release();
		Fiber.spawnAny(function(_) {
			mutex.acquire();
			t.fiberId = Fiber.currentId();
			mutex.release();
			var exception = null;
			try {
				job();
				t.events.loop();
			} catch (e) {
				exception = e;
			}
			t.dispose();
			if (exception != null)
				t.onAbort(exception);
			@:privateAccess main().events.wakeup();
		});
		return t;
	}

	public static function getAll() {
		mutex.acquire();
		var tl = threads.copy();
		mutex.release();
		return tl;
	}

	public dynamic function onAbort(e:haxe.Exception) {
		var name = this.name;
		if (name == null) name = "" else name = " " + name;
		Sys.println("THREAD" + name + " ABORTED : " + e.message + haxe.CallStack.toString(e.stack));
	}

	static function hasBlocking() {
		var me = current();
		mutex.acquire();
		for (t in threads)
			if (t != me && t.isBlocking) {
				mutex.release();
				return true;
			}
		mutex.release();
		return false;
	}

	static function __init__() {
		mutex = new Mutex();
		carrierThread = new Tls();
		mainThread = new Thread(); // its identity is Fiber.mainId(), see current()
		mainThread.name = "Main";
		mainThread.events = haxe.EventLoop.main;
		mainThread.events.thread = mainThread;
		threads = [mainThread];
	}
}
