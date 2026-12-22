import codecs
import re
import sys
import z3

_SPECIAL_RE = re.compile(r'[()"|;\s]')
_WS_RE = re.compile(r'\s+')


def iter_chunks_unbuffered(binary_stream):
    decoder = codecs.getincrementaldecoder("utf-8")(errors="replace")
    read_fn = binary_stream.read1 if hasattr(binary_stream, "read1") else binary_stream.read
    while True:
        chunk = read_fn(65536)
        if not chunk:
            tail = decoder.decode(b"", final=True)
            if tail:
                yield tail
            break
        text = decoder.decode(chunk, final=False)
        if text:
            yield text


def read_sexps(chunks):
    buf = []
    depth = 0
    in_str = False
    in_sym = False
    in_comment = False
    pending_quote = False

    def flush_cmd():
        if not buf:
            return None
        cmd = "".join(buf).strip()
        buf.clear()
        return cmd if cmd else None

    for text in chunks:
        pos = 0
        n = len(text)
        while pos < n:
            if pending_quote:
                pending_quote = False
                if text[pos] == '"':
                    buf.append('"')
                    pos += 1
                    continue
                in_str = False
                if depth == 0:
                    cmd = flush_cmd()
                    if cmd:
                        yield cmd
                continue

            if in_comment:
                nl = text.find("\n", pos)
                if nl < 0:
                    pos = n
                else:
                    in_comment = False
                    pos = nl + 1
                continue

            if in_str:
                q = text.find('"', pos)
                if q < 0:
                    buf.append(text[pos:])
                    pos = n
                else:
                    buf.append(text[pos : q + 1])
                    pending_quote = True
                    pos = q + 1
                continue

            if in_sym:
                bar = text.find("|", pos)
                if bar < 0:
                    buf.append(text[pos:])
                    pos = n
                else:
                    buf.append(text[pos : bar + 1])
                    in_sym = False
                    pos = bar + 1
                    if depth == 0:
                        cmd = flush_cmd()
                        if cmd:
                            yield cmd
                continue

            m = _SPECIAL_RE.search(text, pos)
            if m is None:
                buf.append(text[pos:])
                pos = n
                break

            start = m.start()
            if start > pos:
                buf.append(text[pos:start])
            ch = text[start]
            pos = start + 1

            if ch == "(":
                buf.append("(")
                depth += 1
            elif ch == ")":
                buf.append(")")
                if depth > 0:
                    depth -= 1
                    if depth == 0:
                        cmd = flush_cmd()
                        if cmd:
                            yield cmd
            elif ch == ";":
                if depth > 0:
                    buf.append(";")
                in_comment = True
            elif ch == '"':
                buf.append('"')
                in_str = True
            elif ch == "|":
                buf.append("|")
                in_sym = True
            else:
                # Whitespace
                ws_m = _WS_RE.match(text, start)
                end = ws_m.end() if ws_m else pos
                if depth > 0:
                    buf.append(text[start:end])
                elif buf:
                    cmd = flush_cmd()
                    if cmd:
                        yield cmd
                pos = end

    cmd = flush_cmd()
    if cmd:
        yield cmd


def eval_stream(ctx, chunks):
    for cmd in read_sexps(chunks):
        stripped = cmd.strip()
        if stripped == "(exit)":
            return 0
        if stripped == "(reset)":
            ctx = z3.Context()
            continue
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
            return eval_stream(ctx, iter_chunks_unbuffered(f))

    return eval_stream(ctx, iter_chunks_unbuffered(sys.stdin.buffer))


if __name__ == "__main__":
    sys.exit(main())
