// Command line program for the interpreter extracted to C#; the counterpart
// of ../../bin/main.ml, with the same options and output.
#nullable disable
using System;
using System.IO;
using System.Text;
using System.Threading;
using Obj3;
using static Obj3.Core;
using Read = Obj3.Sum<string, Obj3.Prod<string, Obj3.List<char>>>;

static class Program
{
    const string Usage = "usage: obj3 [--prelude PATH] [--trace] [--cert] FILE.obj ...";
    static Stream stdout;

    sealed class Fatal(string message) : Exception(message);

    // A file is looked for relative to the including file, as written, then
    // with the extension .obj.
    static Read ReadFile(string including, string path)
    {
        path = Host.ToUtf8(path); including = Host.ToUtf8(including);
        string p0 = Path.IsPathRooted(path) ? path : OcamlConcat(OcamlDirname(including), path);
        foreach (string p in new[] { p0, Path.ChangeExtension(p0, null) + ".obj", p0 + ".obj" })
        {
            if (!File.Exists(p)) continue;
            try
            {
                string text = Encoding.Latin1.GetString(File.ReadAllBytes(p));
                return new Inr<string, Prod<string, List<char>>>(new(Host.FromUtf8(p), Rt.CharsOfStr(text)));
            }
            catch (IOException e) { return new Inl<string, Prod<string, List<char>>>(Host.FromUtf8(e.Message)); }
        }
        return new Inl<string, Prod<string, List<char>>>(
            Host.FromUtf8("no such file or directory (error code: 2)\n  file: " + p0 + ".obj"));
    }
    static string OcamlDirname(string p) { int i = p.LastIndexOf('/'); return i < 0 ? "." : i == 0 ? "/" : p[..i]; }
    static string OcamlConcat(string dir, string p) => dir.EndsWith('/') ? dir + p : dir + "/" + p;

    static readonly Func<string, string, Read> read = ReadFile;

    static IOState Print(IOState io)
    {
        var r = take_output(io);
        if (r.Fst is Cons<string>)
        {
            for (var l = r.Fst; l is Cons<string> c; l = c.Tail) stdout.Write(Encoding.Latin1.GetBytes(c.Head + "\n"));
            stdout.Flush();
        }
        return r.Snd;
    }

    static (TopState, IOState) Ok(TRes<Unit> r) => r switch
    {
        TOk<Unit> ok => (ok.S, ok.Io),
        TErr<Unit> e => throw new Fatal(Host.ToUtf8(e.E)),
        _ => throw new InvalidOperationException(),
    };

    static (TopState, IOState) RunFile((TopState, IOState) s, string path)
    {
        s = Ok(start_file(read, Host.FromUtf8(path), s.Item1, s.Item2));
        while (true)
        {
            s.Item2 = Print(s.Item2);
            if (finished(s.Item1)) return s;
            s = Ok(run_command(read, s.Item1, s.Item2));
        }
    }

    static int Run(string[] args)
    {
        string prelude = "../source/obj3/prelude/obj3sp.obj";
        bool trace = false, cert = false;
        var files = new System.Collections.Generic.List<string>();
        for (int i = 0; i < args.Length; i++)
        {
            if (args[i] == "--prelude" && i + 1 < args.Length) prelude = args[++i];
            else if (args[i] == "--trace") trace = true;
            else if (args[i] == "--cert") cert = true;
            else if (args[i].StartsWith('-')) { Console.Error.WriteLine(Usage); return 2; }
            else files.Add(args[i]);
        }
        try
        {
            var s = RunFile((Host.InitialState(), init_io), prelude);
            s.Item1 = after_prelude(s.Item1, trace, cert);
            stdout.Write("OBJ> \n"u8);
            stdout.Flush();
            foreach (string f in files) s = RunFile(s, f);
            return 0;
        }
        catch (Fatal e) { stdout.Flush(); Console.Error.WriteLine("obj3: " + e.Message); return 1; }
    }

    static int Main(string[] args)
    {
        // Lists and terms are walked recursively, so give the interpreter a deep stack.
        int code = 0;
        stdout = Console.OpenStandardOutput();
        var t = new Thread(() => code = Run(args), 1 << 30);
        t.Start(); t.Join();
        return code;
    }
}
