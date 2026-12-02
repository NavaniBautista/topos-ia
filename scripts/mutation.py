#!/usr/bin/env python3
"""Mutation tests: break a key definition, check that the library no longer builds, restore it.

Slow (one build per mutant). Not run by build.sh; run it by hand: `python3 scripts/mutation.py`.
"""
import os
import subprocess
import sys

os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
env = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin:') + os.environ['PATH'])
M=[
 ("Decided := True",'ToposIA/Logic.lean',"def Decided (y : X G) (P : Set Ω) : Prop := Graded.mixed (obs f w ε y) P = ∅","def Decided (y : X G) (P : Set Ω) : Prop := True"),
 ("Inner := False (no layer equations)",'ToposIA/Functioning.lean',"def Inner (y : X G) (b : G.V) : Prop := ¬ Input b ∧ ∀ b', G.adj b' b → lpt b' ≤ y","def Inner (y : X G) (b : G.V) : Prop := False"),
 ("states := ⊤",'ToposIA/Data.lean',"noncomputable def states (y : X G) : Setoid Ω := Setoid.ker (obs f w ε y)","noncomputable def states (y : X G) : Setoid Ω := ⊤"),
 ("Hs := 0",'ToposIA/VigneauxSite.lean',"noncomputable def Hs (p : Ω → ℝ) (r : Setoid Ω) : ℝ := Entropy.H p (Quotient.mk r)","noncomputable def Hs (p : Ω → ℝ) (r : Setoid Ω) : ℝ := 0"),
 ("Cov at star := maximal sieve only",'ToposIA/Site.lean',"  | .star a h, S => ∀ x (e : G.adj x a), S (homOfLE (tine_le h e))","  | .star a h, S => S = ⊤"),
 ("mixing := 0",'ToposIA/Learning.lean',"noncomputable def mixing (y : X G) (P : Set Ω) (c : St f w ε y) : ℝ :=","noncomputable def mixing (y : X G) (P : Set Ω) (c : St f w ε y) : ℝ := 0\nnoncomputable def mixing_old (y : X G) (P : Set Ω) (c : St f w ε y) : ℝ :="),
 ("tang edge to its layer removed",'ToposIA/Site.lean',"  | .tang a _, .orig b => a = b","  | .tang a _, .orig b => False"),
]
for name,path,old,new in M:
    s=open(path).read()
    if old not in s: print("SKIP (pattern)",name); continue
    open(path,'w').write(s.replace(old,new,1))
    r=subprocess.run(['lake','build'],capture_output=True,text=True,env=env,timeout=3000)
    out=r.stdout+r.stderr
    errs=[l for l in out.splitlines() if l.startswith('error: ToposIA')]
    files=sorted({l.split(':')[1] for l in errs})
    print(f"{'KILLED' if r.returncode else 'SURVIVED'} | {name} | {len(errs)} errors in {files}")
    open(path, 'w').write(s)  # restore the saved original (never touches git)

