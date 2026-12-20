"""Reproduce selected parts of the Erdos 307 notes. Requires Python 3.9+."""
import argparse
import os
from pathlib import Path
import re
from shutil import copytree, which
from subprocess import run, PIPE
import sys
from tempfile import TemporaryDirectory

if not __debug__ or sys.version_info < (3,9):
    raise SystemExit("Use Python 3.9+ without -O.")
root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("part", choices=["quick", "small", "five", "level61", "all"], nargs="?", default="quick")
part = parser.parse_args().part
cxx = os.environ.get("CXX","c++")
if not which(cxx):
    cxx = "c++"
gmp = os.environ.get("GMP_PREFIX","")
if not gmp:
    for location in ("/opt/homebrew","/usr/local"):
        if (Path(location)/"include"/"gmpxx.h").is_file():
            gmp = location
            break

def compile_cpp(src, use_gmp=False):
    flags = ["-O3","-std=c++17"]
    if use_gmp and gmp:
        flags.extend(["-I"+gmp+"/include","-L"+gmp+"/lib"])
    libs = ["-lgmpxx","-lgmp"] if use_gmp else []
    run([cxx,*flags,src+".cpp","-o",src,*libs],cwd=work,check=True)

def normalized(text):
    lines = re.sub(r" seconds=[0-9.eE+-]+| \| [0-9.]+s\b","",text).splitlines()
    return [line.rstrip() for line in lines]

def match(log, results):
    expected = (work/(log+".log")).read_text(encoding="utf8")
    if normalized(expected)!=normalized(results):
        raise RuntimeError(log + ": output differs from the reference log. Check the counts.")
    print("OK   "+log, flush=True)

def command(*cmd):
    print("Run ", *cmd[1:] if cmd[0]==sys.executable else cmd, flush=True)
    return run(cmd,cwd=work,check=True,text=True,stdout=PIPE).stdout

def python_check(name,*args):
    match(name,command(sys.executable,name+".py",*args))

def fixed(size,qs):
    lines = []
    for q in qs:
        result = command("./five/fixplus",str(q),str(q+1),"200000",str(size))
        lines.append(result.splitlines()[-1])
    match("five/fix"+str(size),"\n".join(lines))

with TemporaryDirectory(prefix="erdos307_") as temp:
    work = Path(temp)/"scripts"
    copytree(root/"scripts",work)
    if part in ("quick","all"):
        python_check("gap_search","--self-test")
        python_check("bounds")
        python_check("size59")
    if part in ("small","all"):
        python_check("small_sides")
    if part in ("five","all"):
        for name in ("n56_sieve","n56_check","fixplus","high57"):
            compile_cpp("five/"+name, name in ("fixplus","high57"))
        python_check("five/short")
        match("five/n56",command(sys.executable,"five/n56_verify.py"))
        python_check("five/n56_check")
        python_check("five63")
        fixed(56,(5,7,11,13))
        fixed(58,(5,7))
        rows = [command("./five/high57",q,n) for q in ("5","7") for n in ("57","58")]
        match("five/high57","".join(rows))
    if part in ("level61","all"):
        compile_cpp("level61",True)
        rows = [command("./level61","4",str(i)) for i in range(4)]
        match("level61","".join(rows))
print("All requested checks matched.")
