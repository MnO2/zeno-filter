import subprocess,sys
exe=sys.argv[1]
def run(*args):
    try:
        subprocess.run([exe,*args],timeout=10,check=True)
    except subprocess.TimeoutExpired:
        raise SystemExit(f"reference timeout {args}")
if len(sys.argv)==2:
    run("forced")
else:
    try:
        run(*sys.argv[2:])
    except subprocess.CalledProcessError as e:
        print(f"reference stopped (exit {e.returncode}). 2=insert, 3=false negative, 4=grow, 5=arguments",file=sys.stderr)
        sys.exit(e.returncode)
