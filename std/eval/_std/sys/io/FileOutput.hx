/*
 * Copyright (C)2005-2019 Haxe Foundation
 *
 * Permission is hereby granted, free of charge, to any person obtaining a
 * copy of this software and associated documentation files (the "Software"),
 * to deal in the Software without restriction, including without limitation
 * the rights to use, copy, modify, merge, publish, distribute, sublicense,
 * and/or sell copies of the Software, and to permit persons to whom the
 * Software is furnished to do so, subject to the following conditions:
 *
 * The above copyright notice and this permission notice shall be included in
 * all copies or substantial portions of the Software.
 *
 * THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
 * IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
 * FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
 * AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
 * LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING
 * FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
 * DEALINGS IN THE SOFTWARE.
 */

package sys.io;

// This class is not extern because externs overriding non-externs messes with DCE
@:coreApi
class FileOutput extends haxe.io.Output {
	extern public override function close():Void;

	extern public override function flush():Void;

	extern public function seek(p:Int, pos:FileSeek):Void;

	extern public function tell():Int;

	// 64-bit variants (fiberus core extension) — the macro interpreter has
	// no >2GB use case, delegate with the honest overflow throw
	public function seek64(p:haxe.Int64, pos:FileSeek):Void {
		seek(haxe.Int64.toInt(p), pos);
	}

	public function tell64():haxe.Int64 {
		return haxe.Int64.ofInt(tell());
	}

	extern public override function writeByte(c:Int):Void;

	extern public override function writeBytes(bytes:haxe.io.Bytes, pos:Int, len:Int):Int;
}
