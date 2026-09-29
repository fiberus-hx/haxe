package sys;

import fiberus.io.FD;
import fiberus.io.OpenFlags;

/**
 * File system operations.
 * Most operations are synchronous but fast. File I/O operations use io_uring.
 */
@:coreApi
class FileSystem {
    /**
     * Check if path exists (file or directory).
     */
    public static function exists(path:String):Bool {
        var fd = FD.open(path, OpenFlags.O_RDONLY, 0);
        if (fd < 0) return false;
        FD.close(fd);
        return true;
    }
    
    /**
     * Rename/move file or directory.
     */
    public static function rename(path:String, newPath:String):Void {
        var ret:Int = untyped __fiberus__("rename(fib_string_data(", path, "), fib_string_data(", newPath, "))");
        if (ret != 0) {
            throw haxe.io.Error.Custom("Failed to rename: " + path);
        }
    }
    
    /**
     * Get file statistics (follows symlinks, like the other targets). One fstat on an opened
     * path; the fields come back as 11 doubles in one buffer (an inline C expression yields one
     * value), times in ms with the nanosecond part kept.
     */
    public static function stat(path:String):FileStat {
        var fd = FD.open(path, OpenFlags.O_RDONLY, 0);
        if (fd < 0)
            throw haxe.io.Error.Custom("stat: cannot open " + path + " (errno " + (-fd) + ")");
        var raw:haxe.io.BytesData = untyped __fiberus__("({ struct stat st; FibBytesData* out = NULL; if (fib_io_fstat(", fd, ", &st) == 0) { double v[11] = { (double)st.st_gid, (double)st.st_uid, (double)st.st_atim.tv_sec * 1000.0 + st.st_atim.tv_nsec / 1e6, (double)st.st_mtim.tv_sec * 1000.0 + st.st_mtim.tv_nsec / 1e6, (double)st.st_ctim.tv_sec * 1000.0 + st.st_ctim.tv_nsec / 1e6, (double)st.st_size, (double)st.st_dev, (double)st.st_ino, (double)st.st_nlink, (double)st.st_rdev, (double)st.st_mode }; out = fib_bytes_from_data((const uint8_t*)v, sizeof v); } out; })");
        FD.close(fd);
        if (raw == null)
            throw haxe.io.Error.Custom("stat: fstat failed for " + path);
        var b = haxe.io.Bytes.ofData(raw);
        return {
            gid: Std.int(b.getDouble(0)),
            uid: Std.int(b.getDouble(8)),
            atime: Date.fromTime(b.getDouble(16)),
            mtime: Date.fromTime(b.getDouble(24)),
            ctime: Date.fromTime(b.getDouble(32)),
            size: Std.int(b.getDouble(40)),
            dev: Std.int(b.getDouble(48)),
            ino: Std.int(b.getDouble(56)),
            nlink: Std.int(b.getDouble(64)),
            rdev: Std.int(b.getDouble(72)),
            mode: Std.int(b.getDouble(80)),
        };
    }
    
    /**
     * Get absolute path.
     */
    public static function fullPath(relPath:String):String {
        var result:String = untyped __fiberus__("({ char* p = realpath(fib_string_data(", relPath, "), NULL); p ? fib_string_new(p) : NULL; })");
        if (result == null) {
            throw haxe.io.Error.Custom("Cannot resolve path: " + relPath);
        }
        return result;
    }
    
    /**
     * Get absolute path. Purely lexical: does not touch the file system,
     * so it works for paths that do not exist (standard Haxe semantics).
     */
    public static function absolutePath(relPath:String):String {
        if (haxe.io.Path.isAbsolute(relPath))
            return relPath;
        return haxe.io.Path.join([Sys.getCwd(), relPath]);
    }
    
    /**
     * Check if path is a directory.
     */
    public static function isDirectory(path:String):Bool {
        // Use stat syscall directly instead of relying on stat() method
        var fd = FD.open(path, OpenFlags.O_RDONLY, 0);
        if (fd < 0) return false;
        var mode:Int = untyped __fiberus__("({ struct stat st; fib_io_fstat(", fd, ", &st); (int)st.st_mode; })");
        FD.close(fd);
        return (mode & 0x4000) != 0;  // S_IFDIR
    }
    
    /**
     * Create a directory. Recursive per the Haxe std contract: missing parents
     * are created and an already existing directory is not an error (same
     * walk as the hl/cpp std implementations).
     */
    public static function createDirectory(path:String):Void {
        var path = haxe.io.Path.addTrailingSlash(path);
        var _p = null;
        var parts = [];
        while (path != (_p = haxe.io.Path.directory(path))) {
            parts.unshift(path);
            path = _p;
        }
        for (part in parts) {
            if (exists(part)) continue;
            var ret:Int = untyped __fiberus__("mkdir(fib_string_data(", part, "), 0755)");
            if (ret != 0) {
                throw haxe.io.Error.Custom("Failed to create directory: " + part);
            }
        }
    }
    
    /**
     * Delete a file.
     */
    public static function deleteFile(path:String):Void {
        var ret:Int = untyped __fiberus__("unlink(fib_string_data(", path, "))");
        if (ret != 0) {
            throw haxe.io.Error.Custom("Failed to delete file: " + path);
        }
    }
    
    /**
     * Delete a directory (must be empty).
     */
    public static function deleteDirectory(path:String):Void {
        var ret:Int = untyped __fiberus__("rmdir(fib_string_data(", path, "))");
        if (ret != 0) {
            throw haxe.io.Error.Custom("Failed to delete directory: " + path);
        }
    }
    
    /**
     * List directory contents.
     */
    public static function readDirectory(path:String):Array<String> {
        var result:Array<String> = [];
        // Note: dirent.h is included via gc/gc.h
        untyped __fiberus__("{ DIR* d = opendir(fib_string_data(", path, ")); if (d) { struct dirent* e; while ((e = readdir(d)) != NULL) { if (strcmp(e->d_name, \".\") != 0 && strcmp(e->d_name, \"..\") != 0) { fib_array_push(", result, ", fib_dynamic_string(fib_string_new(e->d_name))); } } closedir(d); } }");
        return result;
    }
}
