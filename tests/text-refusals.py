#!/usr/bin/env python3
"""Why raw C files are refused on the way to the expanded Asm, as a table.

usage: text-refusals.py STAGES OUT FILE.c|DIR...

STAGES is tests/integration/TextStages.lean compiled with tests/lean-native.sh.
It names the first check that refuses a file and, for the comparison with the
elaborator, the declaration at which the source semantics, the typed semantics
or the comparison stops. This script runs it on every file with the headers of
the system, asks CompCert's own `ccomp` whether the file is CompCert C at all,
and sorts the refusals into classes by the text of that declaration. The
classes are a reading aid: the checks decide, not the patterns below.

OUT gets one line per file (stage, reason, class), so that a table can be
checked and a class listed. Files that were classified before are not run
again unless REDO=1. A file is tried with the options of its first line
(`// FLAGS:`), else without options, and with -fstruct-passing if `ccomp`
needs it. Environment: CCOMP, RUNTIME, JOBS (4), LIMIT (seconds per file, 300).
"""
import concurrent.futures, os, re, resource, subprocess, sys, tempfile

ccomp = os.environ.get('CCOMP', '../ccomp')
runtime = os.environ.get('RUNTIME', '../runtime')
limit = int(os.environ.get('LIMIT', '300'))


def stack():
    resource.setrlimit(resource.RLIMIT_STACK, (resource.RLIM_INFINITY, resource.RLIM_INFINITY))


def compiles(path, flags):
    """Whether ccomp translates the file to assembly, and its first error."""
    with tempfile.TemporaryDirectory() as d:
        r = subprocess.run([ccomp, '-stdlib', runtime, '-std=c11', '-S', '-o', d + '/a.s'] + flags + [path],
                           capture_output=True, text=True, errors='replace')
    errors = [l for l in r.stderr.splitlines() if 'error' in l.lower()]
    return r.returncode == 0, (errors[0] if errors else r.stderr.strip()[:200])


def item(path, kind, line):
    """The text of the top-level declaration or definition at a line."""
    try:
        lines = open(path, errors='replace').read().splitlines()
    except OSError:
        return ''
    # The type of a function is often on the line before its name.
    first = max(0, line - 2)
    while first > 0 and lines[first].strip() and not lines[first - 1].rstrip().endswith((';', '}', '*/')) \
            and not lines[first - 1].lstrip().startswith('#') and lines[first - 1].strip():
        first -= 1
    text = '\n'.join(lines[first:])
    skip = len('\n'.join(lines[first:line - 1]))
    depth = 0
    for j in range(skip, len(text)):
        c = text[j]
        depth += (c in '{(') - (c in '})')
        if depth <= 0 and (c == ';' or c == '}' and kind == 'fun'):
            return text[:j + 1]
    return text


def named(path, name):
    """The lines that mention a global of the elaborated program."""
    word = re.compile(r'\b%s\b' % re.escape(name))
    return '\n'.join(l for l in open(path, errors='replace').read().splitlines() if word.search(l))


# Classes of declarations that the source semantics leaves out. `outside` marks
# those to which CompCert C gives no behaviour, or not a single one.
SOURCE = [
    (r'\.\.\.\s*\)\s*\{|\bva_(start|arg|list|end|copy)\b|__builtin_va_', 'definition of a function with variable arguments', True),
    (r'\bmain\s*\([^)]*\b(argc|argv|ac|av)\b|\bmain\s*\(\s*(int|void\s*\*)\s+\w+', '`main` with parameters', True),
    (r'\bvolatile\b|__volatile', 'volatile object with static storage', False),
    (r'vector_size', 'vector type (attribute `vector_size`)', True),
    (r'\bpacked\b|__packed__', 'packed structure', False),
    (r'\blong\s+double\b|\b\d[\d.]*[lL]\b(?<=\.\d[lL])|_Complex|__complex__', '`long double` or `_Complex`', True),
    (r'\bL"|\bL\'|\bwchar_t\b', 'wide character or string', False),
    (r'__mode__|\bmode\s*\(', 'attribute `mode`', True),
    (r'__builtin_(memcpy|memset|memcmp|strcpy|strlen|strcmp|abort|exit|printf|constant_p|expect|prefetch|alloca|classify_type|return_address|frame_address|unreachable|trap)\b', 'builtin function of GCC', True),
    (r'__builtin_', 'other builtin function', False),
    (r'\balloca\b', '`alloca`', True),
    (r'\basm\b|__asm__', '`asm`', True),
    (r'__attribute__|__attribute\b', 'other attribute', False),
    (r'\binline\b|__inline', '`inline` function', False),
    (r'\[\s*0\s*\]|\[\s*\]', 'array of size zero or without a size', False),
    (r'\bgoto\s*\*|&&\s*\w+\s*[;,})]', 'computed `goto`', True),
    (r':\s*\d+\s*[;,]', 'bit-field', False),
    (r'\bstruct\b|\bunion\b', 'other, with structures or unions', False),
]


def classify(path, stage, flags):
    """(class, in CompCert C) of a refusal."""
    m = re.match(r'typing \[(\w+) ?(.*)\]', stage)
    if stage == 'typing' or m:
        side, rest = (m.group(1), m.group(2)) if m else ('', '')
        words = rest.split()
        if side in ('source', 'typed') and len(words) >= 2:
            kind = words[0]
            where, _, line = words[-1].rpartition(':')
            if side == 'source' and line.isdigit():
                if os.path.basename(where) != os.path.basename(path):
                    return 'typing, source: a declaration of a header (%s)' % os.path.basename(where), True
                text = item(path, kind, int(line))
            else:
                text = named(path, words[1])
            for pattern, label, outside in SOURCE:
                if re.search(pattern, text):
                    return 'typing, %s: %s' % (side, label), not outside
            return 'typing, %s: other' % side, True
        if side == 'check':
            text = open(path, errors='replace').read()
            for pattern, label in [(r'__builtin_memcpy_aligned', '`__builtin_memcpy_aligned`'),
                                   (r'\bvolatile\b', 'volatile object'), (r'__builtin_', 'builtin function')]:
                if re.search(pattern, text):
                    return 'typing, comparison: ' + label, True
            return 'typing, comparison: other', True
        return 'typing: ' + (rest or side or 'other'), True
    if stage.startswith('code of'):
        return 'code: an instruction without a semantics in Asm (builtin functions)', True
    if stage == 'conversion':
        text = open(path, errors='replace').read()
        if re.search(r'\bmain\s*\(\s*(int|void\s*\*)?\s*\w+\s*,|\bmain\s*\([^)]*\bargc\b|\bmain\s*\(\s*\w+\s*,\s*\w+\s*\)', text):
            return 'conversion: `main` with parameters', False
        return 'conversion: other', True
    return stage, True


def one(stages, path):
    source = open(path, errors='replace').read()
    first = source.split('\n', 1)[0]
    own = first[len('// FLAGS:'):].split() if first.startswith('// FLAGS:') else None
    tried = [own] if own is not None else [[], ['-fstruct-passing']]
    flags, error = None, ''
    for f in tried:
        ok, e = compiles(path, f)
        if ok:
            flags = f
            break
        error = error or e
    if flags is None:
        return path, 'ccomp', error, 'not CompCert C: ' + reject(error), False
    env = dict(os.environ, SYSTEM_HEADERS='1', CCOMP_INCLUDE=runtime + '/include')
    if own is None and flags:
        env['TEXT_FLAGS'] = ' '.join(flags)
    try:
        r = subprocess.run([stages, path], capture_output=True, text=True, errors='replace', env=env,
                           timeout=limit, preexec_fn=stack)
        out = r.stdout.strip().split('\n')[-1]
        stage = out.split(' ', 1)[1] if ' ' in out else 'no result (exit %d)' % r.returncode
    except subprocess.TimeoutExpired:
        stage = 'no result within %d s' % limit
    opt = ' '.join(flags)
    if stage.startswith('accepted'):
        return path, opt, stage, stage, True
    label, inside = classify(path, stage, flags)
    return path, opt, stage, label, inside


def reject(error):
    """The class of an error of ccomp."""
    e = error.lower()
    for pattern, label in [
            (r"long double", '`long double`'), (r'_complex|complex', '`_Complex`'),
            (r'asm|inline assembly', '`asm`'), (r'nested function|function definition is not allowed', 'nested function'),
            (r'variable.length|vla|variable length', 'variable-length array'),
            (r'__builtin_|builtin', 'builtin function of GCC'), (r'alloca', '`alloca`'),
            (r'label.*address|&&|computed goto|indirect goto', 'computed `goto`'),
            (r'__int128|int128', '`__int128`'),
            (r'struct.*(passed|returned|return)|-fstruct-passing|structs? or unions?', 'structure passed or returned'),
            (r'packed', 'packed structure'), (r'unprototyped|prototype', 'call without a prototype'),
            (r'variable.argument|vararg|\.\.\.', 'variable arguments'),
            (r'bit-?field', 'bit-field'), (r'typeof|__typeof', '`typeof`'),
            (r'statement expression|braced-group', 'statement expression'),
            (r'case range|\.\.\.', 'case range'), (r'attribute', 'attribute'),
            (r'syntax error|parse error', 'syntax (an extension of GNU C)'),
            (r'undeclared|not declared|unbound|redefinition|incompatible|conflicting|invalid|illegal', 'rejected by the type checker'),
            (r'unsupported', 'unsupported feature')]:
        if re.search(pattern, e):
            return label
    return 'other error'


def main():
    stages, out = sys.argv[1], sys.argv[2]
    files = []
    for a in sys.argv[3:]:
        files += sorted(os.path.join(a, f) for f in os.listdir(a) if f.endswith('.c')) if os.path.isdir(a) else [a]
    done = {}
    if os.path.exists(out) and not os.environ.get('REDO'):
        for line in open(out):
            parts = line.rstrip('\n').split('\t')
            if len(parts) == 5:
                done[parts[0]] = parts
    todo = [f for f in files if f not in done]
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('JOBS', '4'))) as pool:
        for path, opt, stage, label, inside in pool.map(lambda f: one(stages, f), todo):
            done[path] = [path, opt, stage, label, 'in' if inside else 'out']
    with open(out, 'w') as f:
        for path in sorted(done):
            f.write('\t'.join(done[path]) + '\n')
    rows = [done[f] for f in files]
    accepted = [r for r in rows if r[3].startswith('accepted')]
    foreign = [r for r in rows if r[1] == 'ccomp']
    print('%d files: %d accepted up to the expanded Asm, %d that `ccomp` does not compile, %d refused by the checks'
          % (len(rows), len(accepted), len(foreign), len(rows) - len(accepted) - len(foreign)))
    for title, chosen in [('Accepted', accepted), ('Not compiled by `ccomp`', foreign),
                          ('Refused by a check', [r for r in rows if r not in accepted and r not in foreign])]:
        counts = {}
        for r in chosen:
            counts.setdefault(r[3], []).append(os.path.basename(r[0])[:-2])
        print('\n| %s | Files | Examples |\n| --- | --- | --- |' % title)
        for label, names in sorted(counts.items(), key=lambda kv: (-len(kv[1]), kv[0])):
            print('| %s | %d | %s |' % (label, len(names), ' '.join(names[:4])))


if __name__ == '__main__':
    main()
