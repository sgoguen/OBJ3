// The interpreter for the web editor; the counterpart of ../../web/browser.ml.
// One synchronous command per call: the first character of the request says
// what to do, and an answer that starts with "!" is an error.
#nullable disable
using System;
using System.Collections.Generic;
using System.Runtime.InteropServices.JavaScript;
using System.Runtime.Versioning;
using System.Text;
using Obj3;
using static Obj3.Core;
using Chars = Obj3.List<char>;
using Read = Obj3.Sum<string, Obj3.Prod<string, Obj3.List<char>>>;

[SupportedOSPlatform("browser")]
public static partial class Browser
{
    static readonly Dictionary<string, string> files = new();
    static (TopState S, IOState Io) initial, current;
    static int size;

    static string Resolve(string from, string name)
    {
        int cut = from.LastIndexOf('/');
        var path = new System.Collections.Generic.List<string>();
        foreach (string part in ((cut < 0 ? "" : from[..cut]) + "/" + name).Split('/'))
            if (part == "..") { if (path.Count > 0) path.RemoveAt(path.Count - 1); }
            else if (part != "" && part != ".") path.Add(part);
        return string.Join('/', path);
    }

    static Read Found(string name, string text) => new Inr<string, Prod<string, Chars>>(new(name, Rt.CharsOfStr(text)));

    static readonly Func<string, string, Read> read = (from, name) =>
    {
        string path = Resolve(from, name);
        int dot = path.LastIndexOf('.');
        string key = dot > path.LastIndexOf('/') + 1 ? path[..dot] : path;
        return files.TryGetValue(key, out string text) ? Found(key, text)
            : new Inl<string, Prod<string, Chars>>("File unavailable: " + path);
    };

    static (TopState, IOState) Ok(TRes<Unit> r) => r switch
    {
        TOk<Unit> ok => (ok.S, ok.Io),
        TErr<Unit> e => throw new Exception(Host.ToUtf8(e.E)),
        _ => throw new InvalidOperationException(),
    };

    static (TopState, IOState) Load(string name, string text, (TopState S, IOState Io) s) =>
        Ok(start_file((_, _) => Found(name, text), name, s.S, s.Io));

    static void Init(string prelude)
    {
        Rt.RecordMax = 256;
        var s = Load("prelude", prelude, (Host.InitialState(), init_io));
        while (!finished(s.Item1)) s = Ok(run_command(read, s.Item1, s.Item2));
        initial = current = (after_prelude(s.Item1, true, true), take_output(s.Item2).Snd);
    }

    // Where a token starts, from what follows it.
    static long Start(Token t) => size - Rt.Length(t.TAfter) - t.TText.Length;

    static string Next()
    {
        if (current.S.SInput.InToks is not Cons<Token> first) return "";
        long start = Start(first.Head);
        var s = current;
        // An included file, and the reduction that a command announces, belong to the command.
        do s = Ok(run_command(read, s.S, s.Io));
        while (s.S.SStack is Cons<Input> { Tail: Cons<Input> } || s.S.SPending is Some<Pending>);
        var output = take_output(s.Io);
        current = (s.S, output.Snd);
        long stop = s.S.SInput.InToks is Cons<Token> next ? Start(next.Head) : size;
        return $"{start}\n{stop}\n{first.Head.TText}\n{Rt.StrConcat("\n", output.Fst)}";
    }

    static string Answer(string request)
    {
        string body = request[1..];
        int cut = body.IndexOf('\n');
        switch (request[0])
        {
            case 'I': Init(body); return "";
            case 'F': files[body[..cut]] = body[(cut + 1)..]; return "";
            case 'R':
                string name = body[..cut], text = body[(cut + 1)..];
                size = text.Length; files[name] = text; current = Load(name, text, initial);
                return "";
            case 'S': return Next();
            default: throw new Exception("Unknown browser command");
        }
    }

    [JSExport]
    public static string Dispatch(string request)
    {
        try { return Host.ToUtf8(Answer(Host.FromUtf8(request))); }
        catch (Exception e) { return "!" + e.Message; }
    }

    public static void Main() { }
}
