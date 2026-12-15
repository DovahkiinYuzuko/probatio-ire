import codecs
import sys
import z3


def iter_chars_unbuffered(binary_stream):
    decoder = codecs.getincrementaldecoder("utf-8")(errors="replace")
    while True:
        chunk = binary_stream.read1(4096) if hasattr(binary_stream, "read1") else binary_stream.read(4096)
        if not chunk:
            tail = decoder.decode(b"", final=True)
            for ch in tail:
                yield ch
            break
        text = decoder.decode(chunk, final=False)
        for ch in text:
            yield ch


def read_sexps(chars):
    buf = []
    depth = 0
    in_str = False
    in_sym = False
    in_comment = False
    pending_quote = False

    def handle_char(ch):
        nonlocal depth, in_str, in_sym, in_comment, pending_quote
        if pending_quote:
            pending_quote = False
            if ch == '"':
                buf.append(ch)
                return None
            in_str = False
            if depth == 0:
                cmd = "".join(buf).strip()
                buf.clear()
                # Re-process ch outside string below
                res = [cmd] if cmd else []
                sub = handle_char(ch)
                if sub:
                    res.extend(sub)
                return res

        if in_comment:
            if ch == "\n":
                in_comment = False
            return None

        if in_str:
            buf.append(ch)
            if ch == '"':
                pending_quote = True
            return None

        if in_sym:
            buf.append(ch)
            if ch == "|":
                in_sym = False
                if depth == 0:
                    cmd = "".join(buf).strip()
                    buf.clear()
                    if cmd:
                        return [cmd]
            return None

        if ch == ";":
            if depth > 0:
                buf.append(ch)
            in_comment = True
            return None

        if ch == '"':
            buf.append(ch)
            in_str = True
            return None

        if ch == "|":
            buf.append(ch)
            in_sym = True
            return None

        if ch == "(":
            buf.append(ch)
            depth += 1
            return None

        if ch == ")":
            buf.append(ch)
            if depth > 0:
                depth -= 1
                if depth == 0:
                    cmd = "".join(buf).strip()
                    buf.clear()
                    if cmd:
                        return [cmd]
            return None

        if ch in " \t\r\n":
            if depth > 0:
                buf.append(ch)
            elif buf:
                cmd = "".join(buf).strip()
                buf.clear()
                if cmd:
                    return [cmd]
            return None

        buf.append(ch)
        return None

    for ch in chars:
        out = handle_char(ch)
        if out:
            for item in out:
                yield item

    rest = "".join(buf).strip()
    if rest:
        yield rest


def eval_stream(ctx, chars):
    for cmd in read_sexps(chars):
        if cmd.strip() == "(exit)":
            return 0
        try:
            out = z3.Z3_eval_smtlib2_string(ctx.ref(), cmd)
            if out:
                sys.stdout.write(out)
                if not out.endswith("\n"):
                    sys.stdout.write("\n")
                sys.stdout.flush()
        except z3.Z3Exception as ex:
            msg = str(ex).replace('"', '""').replace("\r", " ").replace("\n", " ")
            sys.stdout.write(f'(error "{msg}")\n')
            sys.stdout.flush()
    return 0


def main():
    args = sys.argv[1:]
    if any(a in ("--version", "-version") for a in args):
        print(f"Z3 version {z3.get_version_string()}")
        return 0

    ctx = z3.Context()

    file_arg = None
    in_mode = False
    for a in args:
        if a == "-in":
            in_mode = True
        elif not a.startswith("-") and file_arg is None:
            file_arg = a

    if file_arg is not None and not in_mode:
        with open(file_arg, "rb") as f:
            return eval_stream(ctx, iter_chars_unbuffered(f))

    return eval_stream(ctx, iter_chars_unbuffered(sys.stdin.buffer))


if __name__ == "__main__":
    sys.exit(main())
