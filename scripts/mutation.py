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
 ("Decided := True",'ToposIA/Logic.lean',"def Decided (y : X G) (P : Set Ω) : Prop := Graded.mixed (obs N y) P = ∅","def Decided (y : X G) (P : Set Ω) : Prop := True"),
 ("Inner := False (no layer equations)",'ToposIA/Functioning.lean',"def Inner (y : X G) (b : G.V) : Prop := ¬ Input b ∧ ∀ b', G.adj b' b → lpt b' ≤ y","def Inner (y : X G) (b : G.V) : Prop := False"),
 ("states := ⊤",'ToposIA/Data.lean',"noncomputable def states (y : X G) : Setoid Ω := Setoid.ker (obs N y)","noncomputable def states (y : X G) : Setoid Ω := ⊤"),
 ("Hs := 0",'ToposIA/VigneauxSite.lean',"noncomputable def Hs (p : Ω → ℝ) (r : Setoid Ω) : ℝ := Entropy.H p (Quotient.mk r)","noncomputable def Hs (p : Ω → ℝ) (r : Setoid Ω) : ℝ := 0"),
 ("Cov at star := maximal sieve only",'ToposIA/Site.lean',"  | .star a h, S => ∀ x (e : G.adj x a), S (homOfLE (tine_le h e))","  | .star a h, S => S = ⊤"),
 ("mixing := 0",'ToposIA/Learning.lean',"noncomputable def mixing (y : X G) (P : Set Ω) (c : St N y) : ℝ :=","noncomputable def mixing (y : X G) (P : Set Ω) (c : St N y) : ℝ := 0\nnoncomputable def mixing_old (y : X G) (P : Set Ω) (c : St N y) : ℝ :="),
 ("tang edge to its layer removed",'ToposIA/Site.lean',"  | .tang a _, .orig b => a = b","  | .tang a _, .orig b => False"),
 # --- R5 (V6): 38 more mutants: order, lattice ops, quantifiers, fork edges, constants, examples ---
 ("Conv: 1 < card → 0 < card",'ToposIA/Site.lean',"def Conv (a : G.V) : Prop := 1 < (Finset.univ.filter","def Conv (a : G.V) : Prop := 0 < (Finset.univ.filter"),
 ("Tip without convergence",'ToposIA/Site.lean',"def Tip (a : G.V) : Prop := ∃ b, G.adj a b ∧ Conv b","def Tip (a : G.V) : Prop := ∃ b, G.adj a b"),
 ("Input: edges reversed",'ToposIA/Site.lean',"def Input (a : G.V) : Prop := ∀ x, ¬ G.adj x a","def Input (a : G.V) : Prop := ∀ x, ¬ G.adj a x"),
 ("Output: edges reversed",'ToposIA/Site.lean',"def Output (a : G.V) : Prop := ∀ y, ¬ G.adj a y","def Output (a : G.V) : Prop := ∀ y, ¬ G.adj y a"),
 ("fork keeps edges into convergent layers",'ToposIA/Site.lean',"  | .orig x, .orig y => G.adj x y ∧ ¬ Conv y","  | .orig x, .orig y => G.adj x y"),
 ("tine reversed",'ToposIA/Site.lean',"  | .star a _, .orig x => G.adj x a","  | .star a _, .orig x => G.adj a x"),
 ("tang→star edge removed",'ToposIA/Site.lean',"  | .tang a _, .star b _ => a = b","  | .tang a _, .star b _ => False"),
 ("order of C inverted (≤ ↦ ≥)",'ToposIA/Site.lean',"  le u v := Fork.Reach v u\n  le_refl _ := .refl\n  le_trans _ _ _ h₁ h₂ := h₂.trans h₁\n  le_antisymm _ _ h₁ h₂ := acyclic h₂ h₁","  le u v := Fork.Reach u v\n  le_refl _ := .refl\n  le_trans _ _ _ h₁ h₂ := h₁.trans h₂\n  le_antisymm _ _ h₁ h₂ := acyclic h₁ h₂"),
 ("Inner without ¬ Input",'ToposIA/Functioning.lean',"def Inner (y : X G) (b : G.V) : Prop := ¬ Input b ∧ ∀ b', G.adj b' b → lpt b' ≤ y","def Inner (y : X G) (b : G.V) : Prop := True ∧ ∀ b', G.adj b' b → lpt b' ≤ y"),
 ("GlobalEq also at inputs",'ToposIA/Functioning.lean',"def GlobalEq (ξ : ∀ b, E b) : Prop := ∀ b, ¬ Input b → ξ b =","def GlobalEq (ξ : ∀ b, E b) : Prop := ∀ b, True → ξ b ="),
 ("states := ⊥",'ToposIA/Data.lean',"noncomputable def states (y : X G) : Setoid Ω := Setoid.ker (obs N y)","noncomputable def states (y : X G) : Setoid Ω := ⊥"),
 ("mixed: ∩ → ∪",'ToposIA/Graded.lean',"def mixed (P' : Set X') : Set X := f '' P' ∩ f '' P'ᶜ","def mixed (P' : Set X') : Set X := f '' P' ∪ f '' P'ᶜ"),
 ("truth: 1 − δ/μ → 1 + δ/μ",'ToposIA/Graded.lean',"noncomputable def truth (P' : Set X') : ℝ := 1 - defect f w P' / mass w","noncomputable def truth (P' : Set X') : ℝ := 1 + defect f w P' / mass w"),
 ("Decided: = ∅ → nonempty",'ToposIA/Logic.lean',"def Decided (y : X G) (P : Set Ω) : Prop := Graded.mixed (obs N y) P = ∅","def Decided (y : X G) (P : Set Ω) : Prop := (Graded.mixed (obs N y) P).Nonempty"),
 ("undecided := decided",'ToposIA/Logic.lean',"  carrier := {y | ¬ Decided N y P}","  carrier := {y | Decided N y P}"),
 ("double negation: ∀ minimal → ∃ point",'ToposIA/DoubleNeg.lean',"  carrier := {x | ∀ m ≤ x, (hm : IsMin m) → (⟨m, hm⟩ : {m : α // IsMin m}) ∈ S}","  carrier := {x | ∀ m ≥ x, (hm : IsMin m) → (⟨m, hm⟩ : {m : α // IsMin m}) ∈ S}"),
 ("mass: X ω = x → X ω ≠ x",'ToposIA/Entropy.lean',"def mass (p : Ω → ℝ) (X : Ω → α) (x : α) : ℝ := ∑ ω with X ω = x, p ω","def mass (p : Ω → ℝ) (X : Ω → α) (x : α) : ℝ := ∑ ω with X ω ≠ x, p ω"),
 ("H := ∑ mass (no −t log t)",'ToposIA/Entropy.lean',"noncomputable def H (p : Ω → ℝ) (X : Ω → α) : ℝ := ∑ x, negMulLog (mass p X x)","noncomputable def H (p : Ω → ℝ) (X : Ω → α) : ℝ := ∑ x, mass p X x"),
 ("cond not normalized",'ToposIA/Entropy.lean',"  fun ω => if X ω = x then p ω / mass p X x else 0","  fun ω => if X ω = x then p ω else 0"),
 ("avg without the weights",'ToposIA/Entropy.lean',"  ∑ x, mass p X x * f (cond p X x)","  ∑ x, f (cond p X x)"),
 ("IsLaw: total mass 2",'ToposIA/VigneauxSite.lean',"  sum_one : ∑ ω, p ω = 1","  sum_one : ∑ ω, p ω = 2"),
 ("Hs := −H",'ToposIA/VigneauxSite.lean',"noncomputable def Hs (p : Ω → ℝ) (r : Setoid Ω) : ℝ := Entropy.H p (Quotient.mk r)","noncomputable def Hs (p : Ω → ℝ) (r : Setoid Ω) : ℝ := -Entropy.H p (Quotient.mk r)"),
 ("act := f p (no conditioning)",'ToposIA/VigneauxSite.lean',"  Entropy.avg p (Quotient.mk r) f\n","  f p\n"),
 ("condEnt arguments swapped",'ToposIA/Information.lean',"noncomputable def condEnt (p : Ω → ℝ) (L r : Setoid Ω) : ℝ := act p r fun q => Hs q L","noncomputable def condEnt (p : Ω → ℝ) (L r : Setoid Ω) : ℝ := act p L fun q => Hs q r"),
 ("mutualInfo: − → +",'ToposIA/Information.lean',"noncomputable def mutualInfo (p : Ω → ℝ) (r L : Setoid Ω) : ℝ := Hs p L - condEnt p L r","noncomputable def mutualInfo (p : Ω → ℝ) (r L : Setoid Ω) : ℝ := Hs p L + condEnt p L r"),
 ("labelOf := ⊤",'ToposIA/Bridge.lean',"def labelOf (P : Set Ω) : Setoid Ω := Setoid.ker (· ∈ P)","def labelOf (P : Set Ω) : Setoid Ω := ⊤"),
 ("capP without 1/p",'ToposIA/QLL.lean',"noncomputable def capP (p a b : ℝ) : ℝ := log (exp (p * a) + exp (p * b)) / p","noncomputable def capP (p a b : ℝ) : ℝ := log (exp (p * a) + exp (p * b))"),
 ("semInf: ∧ = min",'ToposIA/QLL.lean',"  | .and φ ψ => max (semInf y φ) (semInf y ψ)","  | .and φ ψ => min (semInf y φ) (semInf y ψ)"),
 ("semB: atom true iff ≥ 0",'ToposIA/QLL.lean',"  | .atom i => y i ≤ 0","  | .atom i => 0 ≤ y i"),
 ("size: ∧ not counted",'ToposIA/QLL.lean',"  | .and φ ψ => φ.size + ψ.size + 1","  | .and φ ψ => φ.size + ψ.size"),
 ("atoms: no shift (degenerate QLL boundary)",'ToposIA/Learning.lean',"  fun i => mixing N y P ((stateEquiv N y).symm i) - 1 / 2","  fun i => mixing N y P ((stateEquiv N y).symm i)"),
 ("softAtoms: no shift",'ToposIA/Learning.lean',"(∑ ω, if ω ∈ P then 0 else k ω c) - 1 / 2","(∑ ω, if ω ∈ P then 0 else k ω c)"),
 ("andAll: first atom duplicated",'ToposIA/QLL.lean',"  | m + 1, _ => andList 0 ((List.finRange m).map Fin.succ)","  | m + 1, _ => andList 0 (List.finRange (m + 1))"),
 ("decidedAlgebra: carrier = undecided",'ToposIA/Logic.lean',"  carrier := {P | Decided N y P}","  carrier := {P | ¬ Decided N y P}"),
 ("softAtoms: product → sum",'ToposIA/Learning.lean',"  (∑ ω, if ω ∈ P then k ω c else 0) * (∑ ω, if ω ∈ P then 0 else k ω c)","  (∑ ω, if ω ∈ P then k ω c else 0) + (∑ ω, if ω ∈ P then 0 else k ω c)"),
 ("softAssign: no softmax",'ToposIA/Trainable.lean',"  fun θ ω c => exp (score c ω θ) / ∑ c', exp (score c' ω θ)","  fun θ ω c => score c ω θ"),
 ("invariance: no action",'ToposIA/Invariance.lean',"  carrier := {S | ∀ (k : K') x, x ∈ S → φ k • x ∈ S}","  carrier := {S | ∀ (k : K') x, x ∈ S → x ∈ S}"),
 ("linear layer ignores the input",'ToposIA/Invariance.lean',"def layer (W : β → α → R) (v : α → R) : β → R := fun y => ∑ x, W y x * v x","def layer (W : β → α → R) (v : α → R) : β → R := fun y => ∑ x, W y x"),
 ("C–L closed: ∃ D → ∀ D",'ToposIA/Generation.lean',"  ∀ ⦃Y : C⦄ (f : Y ⟶ X), (∃ D ∈ 𝒥 Y, D ≤ T.pullback f) → T f","  ∀ ⦃Y : C⦄ (f : Y ⟶ X), (∀ D ∈ 𝒥 Y, D ≤ T.pullback f) → T f"),
 ("J0 without the fork sieves",'ToposIA/NetGeneration.lean',"  | .star a h => {S | S = ⊤ ∨ S = forkSieve a h}","  | .star a h => {S | S = ⊤}"),
 ("XorNet: xor → and",'ToposIA/Examples/XorNet.lean',"  if h : b = 2 then xor (ins ⟨0, h ▸ by decide⟩) (ins ⟨1, h ▸ by decide⟩)","  if h : b = 2 then (ins ⟨0, h ▸ by decide⟩ && ins ⟨1, h ▸ by decide⟩)"),
 ("XorNet: P about the noise",'ToposIA/Examples/XorNet.lean',"def P : Set (Bool × Bool) := {ω | ω.1 = true}","def P : Set (Bool × Bool) := {ω | ω.2 = true}"),
 ("XorNet: copy edge from the noise",'ToposIA/Examples/XorNet.lean',"abbrev xn : Γ := ofEdges 4 [(0, 2), (1, 2), (0, 3)] (by decide)","abbrev xn : Γ := ofEdges 4 [(0, 2), (1, 2), (1, 3)] (by decide)"),
 ("XorNet: law 1/2 per sample",'ToposIA/Examples/XorNet.lean',"noncomputable def unif : Bool × Bool → ℝ := fun _ => 1 / 4","noncomputable def unif : Bool × Bool → ℝ := fun _ => 1 / 2"),
 ("TipNet: ∧ → ∨",'ToposIA/Examples/TipNet.lean',"ins ⟨0, h2 ▸ by decide⟩ && ins ⟨1, h2 ▸ by decide⟩","ins ⟨0, h2 ▸ by decide⟩ || ins ⟨1, h2 ▸ by decide⟩"),
 ("TipNet: tip 2 carries false",'ToposIA/Examples/TipNet.lean',"  ⟨fun _ => true, fun b hin => by","  ⟨fun _ => false, fun b hin => by"),
 # --- F3 (BB with data): one mutant per new definition of ToposIA/SemanticFunctioning.lean ---
 ("CBH.cond: ¬Q ∪ T → Q ∪ T",'ToposIA/SemanticFunctioning.lean',"def cond (T Q : Set Ω) : Set Ω := Qᶜ ∪ T","def cond (T Q : Set Ω) : Set Ω := Q ∪ T"),
 ("CBH.dd: + ψ T' → − ψ T'",'ToposIA/SemanticFunctioning.lean',"ψ (cond T Q) - ψ T - ψ (cond T' Q) + ψ T'","ψ (cond T Q) - ψ T - ψ (cond T' Q) - ψ T'"),
 ("StrictConcave: 0 < dd → 0 ≤ dd",'ToposIA/SemanticFunctioning.lean',"T' ⊆ Pᶜ → 0 < dd ψ Q T T'","T' ⊆ Pᶜ → 0 ≤ dd ψ Q T T'"),
 ("CBH.m: indicator dropped",'ToposIA/SemanticFunctioning.lean',"noncomputable def m (p : Ω → ℝ) (T : Set Ω) : ℝ := ∑ ω, T.indicator p ω","noncomputable def m (p : Ω → ℝ) (T : Set Ω) : ℝ := ∑ ω, p ω"),
 ("content: measure of T, not of ¬T",'ToposIA/SemanticFunctioning.lean',"noncomputable def content (p : Ω → ℝ) (T : Set Ω) : ℝ := m p Tᶜ","noncomputable def content (p : Ω → ℝ) (T : Set Ω) : ℝ := m p T"),
 ("state := univ",'ToposIA/SemanticFunctioning.lean',"def state (y : X G) (ω : Ω) : Set Ω := obs N y ⁻¹' {obs N y ω}","def state (y : X G) (ω : Ω) : Set Ω := Set.univ"),
 ("theory: without ω ∈ P",'ToposIA/SemanticFunctioning.lean',"def theory (y : X G) (ω : Ω) : Set (Set Ω) := {P | Decided N y P ∧ ω ∈ P}","def theory (y : X G) (ω : Ω) : Set (Set Ω) := {P | Decided N y P}"),
 ("predicts: state ⊆ P only",'ToposIA/SemanticFunctioning.lean',"def predicts (y : X G) (ω : Ω) (P : Set Ω) : Prop := state N y ω ⊆ P ∨ state N y ω ⊆ Pᶜ","def predicts (y : X G) (ω : Ω) (P : Set Ω) : Prop := state N y ω ⊆ P"),
 ("crudeInfo without the weights",'ToposIA/SemanticFunctioning.lean',"  ∑ ω, μ ω * ((D.filter (predicts N y ω)).card / D.card)","  ∑ ω, ((D.filter (predicts N y ω)).card / D.card)"),
 ("sat := P",'ToposIA/SemanticFunctioning.lean',"def sat (x : X G) (P : Set Ω) : Set Ω := obs N x ⁻¹' (obs N x '' P)","def sat (x : X G) (P : Set Ω) : Set Ω := P"),
]
killed = total = 0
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
    killed += bool(r.returncode); total += 1
# rebuild the restored sources: the last mutant's compiled files must not outlive it
subprocess.run(['lake', 'build'], capture_output=True, text=True, env=env, timeout=3000)
print(f"V6: {killed}/{total} mutants killed ({100 * killed // max(total, 1)} %)")

