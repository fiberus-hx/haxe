/*
 * Fiberus Signal - termination signals for a server process
 */
package fiberus;

import fiberus.io.FD;
import fiberus.io.OpenFlags;

/**
 * Lets a fiber wait for SIGTERM or SIGINT, so that a server can stop in order
 * (finish the work in hand, close its files) and not be cut off.
 */
class Signal {
	public static inline var SIGINT:Int = 2;
	public static inline var SIGTERM:Int = 15;

	/**
	 * Suspends the current fiber until the process gets SIGTERM or SIGINT.
	 *
	 * The first call replaces the default action (the process ends) for both
	 * signals. Each is caught once: after one SIGTERM, the next SIGTERM ends the
	 * process as usual — so a stop that hangs can still be ended.
	 *
	 * @return The signal number (Signal.SIGTERM or Signal.SIGINT)
	 */
	public static function wait():Int {
		var fd:Int = untyped __fiberus__("fib_signal_wait_fd()");
		if (fd < 0)
			throw "Signal.wait: cannot set up the signal handlers";
		var b = haxe.io.Bytes.alloc(1);
		while (true) {
			FD.poll(fd, OpenFlags.POLLIN, -1);
			// The descriptor is non-blocking: if another fiber took the byte, wait again.
			if (FD.read(fd, b, 0, 1) == 1)
				return b.get(0);
		}
	}
}
