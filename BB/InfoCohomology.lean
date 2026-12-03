/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import BB.Semantic
import BB.Propagation

/-!
# Belfiore–Bennequin §3.5: the information cohomology is acyclic (Props 3.4–3.6)

At `λ = (U, ξ, P)` the monoid `A_P = {Q | P ≤ Q}` (under `∧`) acts on functions of theories by
conditioning, `(Q.φ)(S) = φ(Q ⇒ S)`. The cochains are the inhomogeneous bar cochains (3.28). The key
fact is that `P` is **absorbing** in `A_P`: `Q ∧ P = P`.

* **Prop 3.5–3.6** (`acyclic`): for any monoid `M` with a right-absorbing element `z` (`q z = z`),
  acting on an abelian group `V`, every `(n+1)`-cocycle is a coboundary. The primitive is the
  paper's (3.37), `ψ(q₁…qₙ) = (-1)^{n+1} φ(q₁…qₙ, z)`. So `Extⁿ = 0` for `n ≥ 1`. `A_P` with `z = P`
  is an instance (`absorbing`).
* **Prop 3.4** (`prop_3_4`): a 0-cocycle, i.e. a function `φ` on the theories excluding `P` that is
  invariant under conditioning, is constant: `φ S = φ(¬P)`.
* **Prop 3.8** (`prop_3_8`) and **Shannon's equation (3.138)** (`shannon`): for a monotone
  zero-cochain `F` of spaces, modelled as sets with `↣ = ⊆` and `\` the set difference,
  `H_Q(S) = F(S|Q) \ F(S)` satisfies the non-Abelian Shannon equation with equality, not just `∼`.
* **Erratum (3.30)**: the paper argues with "`S | ⊤ = ⊤`", but `S | ⊤ = S` (`eq_3_30_false`). The
  conclusion is right, by conditioning with `Q = P` instead: `P ⇒ S = ¬P` for every `S` excluding
  `P` (`himp_eq_compl`). The constant value is `φ(¬P)`, not `φ(⊤)`.
-/

namespace InfoCohomology

open Finset

variable {M V : Type*} [Monoid M] [AddCommGroup V] [DistribMulAction M V]

/-- Inhomogeneous `n`-cochains. -/
abbrev Cochain (M V : Type*) (n : ℕ) := (Fin n → M) → V

/-- The bar differential (3.28):
`dφ(q₀…qₙ) = q₀.φ(q₁…qₙ) + Σᵢ (-1)^{i+1} φ(…qᵢqᵢ₊₁…) + (-1)^{n+1} φ(q₀…qₙ₋₁)`. -/
def d {n : ℕ} (φ : Cochain M V n) : Cochain M V (n + 1) := fun q =>
  q 0 • φ (Fin.tail q) + ∑ i : Fin n,
      ((-1 : ℤ) ^ ((i : ℕ) + 1)) • φ (Fin.contractNth i.castSucc (· * ·) q)
    + ((-1 : ℤ) ^ (n + 1)) • φ (Fin.init q)

/-- The contracting homotopy (3.37): `(sφ)(q) = (-1)^{n+1} φ(q, z)`. -/
def s (z : M) {n : ℕ} (φ : Cochain M V (n + 1)) : Cochain M V n := fun q =>
  ((-1 : ℤ) ^ (n + 1)) • φ (Fin.snoc q z)

omit [Monoid M] in
lemma tail_snoc {n : ℕ} (q : Fin (n + 1) → M) (z : M) :
    Fin.tail (Fin.snoc q z : Fin (n + 2) → M) = Fin.snoc (Fin.tail q) z := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp only [Fin.tail, Fin.succ_last, Fin.snoc_last]
  · simp only [Fin.tail, Fin.succ_castSucc, Fin.snoc_castSucc]

lemma contract_snoc {n : ℕ} (q : Fin (n + 1) → M) (z : M) (j : Fin n) :
    Fin.contractNth j.castSucc.castSucc (· * ·) (Fin.snoc q z : Fin (n + 2) → M) =
      Fin.snoc (Fin.contractNth j.castSucc (· * ·) q) z := by
  funext k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · rw [Fin.snoc_last, Fin.contractNth_apply_of_gt _ _ _ _ (by simp), Fin.succ_last,
      Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    rcases lt_trichotomy (k : ℕ) j with h | h | h
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using h),
        Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using h), Fin.snoc_castSucc]
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simpa using h),
        Fin.contractNth_apply_of_eq _ _ _ _ (by simpa using h), Fin.snoc_castSucc,
        Fin.succ_castSucc, Fin.snoc_castSucc]
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using h),
        Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using h), Fin.succ_castSucc,
        Fin.snoc_castSucc]

lemma contract_last_snoc {n : ℕ} (q : Fin (n + 1) → M) {z : M} (hz : ∀ m, m * z = z) :
    Fin.contractNth (Fin.last n).castSucc (· * ·) (Fin.snoc q z : Fin (n + 2) → M) =
      Fin.snoc (Fin.init q) z := by
  funext k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp), Fin.snoc_last, Fin.snoc_castSucc,
      Fin.succ_last, Fin.snoc_last, hz]
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp), Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl

/-- The coboundary is additive. -/
lemma d_sub {n : ℕ} (φ ψ : Cochain M V n) : d (φ - ψ) = d φ - d ψ := by
  funext q
  simp only [d, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
  abel

/-- **Remark p. 61**: two primitives of the same cocycle differ by a `0`-cocycle (more generally, by
a cocycle): `dψ = φ = dψ'` gives `d(ψ - ψ') = 0`. -/
theorem remark_p61 {n : ℕ} {φ : Cochain M V (n + 1)} {ψ ψ' : Cochain M V n} (h : d ψ = φ)
    (h' : d ψ' = φ) : d (ψ - ψ') = 0 := by
  rw [d_sub, h, h', sub_self]

/-- **Props 3.5–3.6**: with a right-absorbing `z`, every `(n+1)`-cocycle `φ` is the coboundary of
`sφ`. -/
theorem acyclic {z : M} (hz : ∀ m, m * z = z) {n : ℕ} (φ : Cochain M V (n + 1)) (hφ : d φ = 0) :
    d (s z φ) = φ := by
  funext q
  have h := congrFun hφ (Fin.snoc q z)
  simp only [d, Pi.zero_apply] at h
  rw [Fin.sum_univ_castSucc] at h
  simp only [contract_snoc, contract_last_snoc q hz, tail_snoc, Fin.init_snoc,
    Fin.val_castSucc, Fin.val_last] at h
  have h0 : (Fin.snoc q z : Fin (n + 2) → M) 0 = q 0 := Fin.snoc_castSucc (i := 0) ..
  rw [h0] at h
  have key := eq_neg_of_add_eq_zero_left h
  rw [show ((-1 : ℤ) ^ (n + 1 + 1)) = -(-1) ^ (n + 1) by ring, neg_smul, neg_neg] at key
  simp only [d, s]
  rw [smul_comm (q 0) ((-1 : ℤ) ^ (n + 1))]
  simp_rw [smul_comm ((-1 : ℤ) ^ (_ + 1)) ((-1 : ℤ) ^ (n + 1))]
  rw [← Finset.smul_sum, ← smul_add, ← smul_add, add_assoc, key, smul_smul, ← mul_pow,
    neg_one_mul, neg_neg, one_pow, one_smul]

/-- **Critical remark (local).** In every finite commutative monoid of idempotents (a finite
`∧`-semilattice, such as any finite monoid of conditioning propositions), the product of all
elements is absorbing. This concerns **one** monoid; for the global cohomology over a site see
`global_acyclic`. -/
theorem exists_absorbing {N : Type*} [CommMonoid N] [Finite N] (hidem : ∀ m : N, m * m = m) :
    ∃ z : N, ∀ m, m * z = z := by
  have := Fintype.ofFinite N
  exact ⟨∏ x, x, fun m => by
    classical
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m), ← mul_assoc, hidem]⟩

/-- Hence the cohomology of **a single** finite conditioning monoid vanishes in positive degree,
whatever the module. This is a local statement. Globally, over a site, the contraction is natural
only when the absorbing elements are transported along the arrows (`global_acyclic`). That holds in
BB's model of §3.4 (`prop_3_6_global`), where Props 3.5–3.6 therefore carry no information beyond
`H⁰`. It fails in Vigneaux's site of observables (inclusions `S_Y ↪ S_X`), where Shannon entropy is
a nonzero class of `H¹`. -/
theorem acyclic_of_finite {N W : Type*} [CommMonoid N] [Finite N] [AddCommGroup W]
    [DistribMulAction N W] (hidem : ∀ m : N, m * m = m) {n : ℕ} (φ : Cochain N W (n + 1))
    (hφ : d φ = 0) : ∃ ψ, d ψ = φ := by
  obtain ⟨z, hz⟩ := exists_absorbing hidem
  exact ⟨s z φ, acyclic hz φ hφ⟩

omit [DistribMulAction M V] in
/-- Auxiliary, **pull-back form**: along a monoid map `f` sending the absorbing `z` to `z'` and an
additive `g` *from the target coefficients to the source ones*, the primitive `s` commutes with
pulling cochains back. The paper's naturality goes the other way for coefficients ((3.29), (3.32)):
see `s_natural_push` and `prop_3_6_global` below, which give the global form as stated. -/
theorem s_natural {M' V' : Type*} [Monoid M'] [AddCommGroup V']
    (f : M →* M') (g : V' →+ V) {z : M} {z' : M'} (hf : f z = z') {n : ℕ}
    (φ : Cochain M' V' (n + 1)) :
    s z (fun q => g (φ (f ∘ q))) = fun q => g (s z' φ (f ∘ q)) := by
  funext q
  simp only [s, map_zsmul, Fin.comp_snoc, hf]

/-! ## Natural families of cochains over a quiver (the global complex)

The paper's cochains are natural transformations `B'_★ → Φ` over the whole category `~A'_strict`
(pp. 60–61, checked on the rendered pages). Along an arrow `λ → λ'`, monoid elements move by
`f = π_★` and coefficients by a map `h`. (3.29) reads `φ_{λ'}(S') = φ_λ(π^★S')` and (3.32) reads
`φ^{π_★R}_{λ'}(S') = φ^R_λ(π^★S')`. Here the index is any quiver; naturality only involves single
arrows. -/

section Global

variable {ι : Type*} [Quiver ι] {Mi : ι → Type*} [∀ i, Monoid (Mi i)] {Vi : ι → Type*}
  [∀ i, AddCommGroup (Vi i)] [∀ i, DistribMulAction (Mi i) (Vi i)]

/-- A family of cochains is natural along `(f, h)`: `φ_j(f ∘ q) = h(φ_i(q))` for each arrow `i ⟶ j`.
-/
def Natural (f : ∀ {i j : ι}, (i ⟶ j) → Mi i →* Mi j) (h : ∀ {i j : ι}, (i ⟶ j) → Vi i →+ Vi j)
    {n : ℕ} (φ : ∀ i, Cochain (Mi i) (Vi i) n) : Prop :=
  ∀ ⦃i j : ι⦄ (e : i ⟶ j) (q : Fin n → Mi i), φ j (f e ∘ q) = h e (φ i q)

omit [Monoid M] in
lemma contractNth_comp {N N' : Type*} [Monoid N] [Monoid N'] (f : N →* N') {n : ℕ}
    (j : Fin (n + 1)) (q : Fin (n + 1) → N) :
    Fin.contractNth j (· * ·) (f ∘ q) = f ∘ Fin.contractNth j (· * ·) q := by
  funext k
  simp only [Fin.contractNth, Function.comp_apply]
  split_ifs <;> simp [map_mul]

/-- The coboundary preserves natural families, provided `h` is equivariant: `h(m.v) = f(m).h(v)`.
So the natural families form a subcomplex (for the paper this compatibility is Thm 3.1). -/
theorem d_natural (f : ∀ {i j : ι}, (i ⟶ j) → Mi i →* Mi j)
    (h : ∀ {i j : ι}, (i ⟶ j) → Vi i →+ Vi j)
    (hh : ∀ ⦃i j : ι⦄ (e : i ⟶ j) (m : Mi i) (v : Vi i), h e (m • v) = f e m • h e v)
    {n : ℕ} {φ : ∀ i, Cochain (Mi i) (Vi i) n} (hφ : Natural f h φ) :
    Natural f h (fun i => d (φ i)) := by
  intro i j e q
  have ht : Fin.tail (f e ∘ q) = f e ∘ Fin.tail q := rfl
  have hi : Fin.init (f e ∘ q) = f e ∘ Fin.init q := rfl
  simp only [d, map_add, map_sum, map_zsmul, hh, Function.comp_apply, ht, hi, contractNth_comp,
    hφ e]

omit [∀ i, DistribMulAction (Mi i) (Vi i)] in
/-- The contraction (3.37) preserves natural families when the absorbing elements are transported.
-/
theorem s_natural_push (f : ∀ {i j : ι}, (i ⟶ j) → Mi i →* Mi j)
    (h : ∀ {i j : ι}, (i ⟶ j) → Vi i →+ Vi j) {z : ∀ i, Mi i}
    (hf : ∀ ⦃i j : ι⦄ (e : i ⟶ j), f e (z i) = z j) {n : ℕ}
    {φ : ∀ i, Cochain (Mi i) (Vi i) (n + 1)} (hφ : Natural f h φ) :
    Natural f h (fun i => s (z i) (φ i)) := by
  intro i j e q
  simp only [s, map_zsmul]
  rw [← hf e, ← Fin.comp_snoc, hφ e]

/-- **Global acyclicity.** A natural family of `(n+1)`-cocycles is the coboundary of a natural
family of `n`-cochains, namely `ψ_λ = s_{z_λ} φ_λ` (3.37). -/
theorem global_acyclic (f : ∀ {i j : ι}, (i ⟶ j) → Mi i →* Mi j)
    (h : ∀ {i j : ι}, (i ⟶ j) → Vi i →+ Vi j) {z : ∀ i, Mi i}
    (hz : ∀ i (m : Mi i), m * z i = z i) (hf : ∀ ⦃i j : ι⦄ (e : i ⟶ j), f e (z i) = z j) {n : ℕ}
    {φ : ∀ i, Cochain (Mi i) (Vi i) (n + 1)} (hnat : Natural f h φ) (hφ : ∀ i, d (φ i) = 0) :
    ∃ ψ : ∀ i, Cochain (Mi i) (Vi i) n, Natural f h ψ ∧ ∀ i, d (ψ i) = φ i :=
  ⟨fun i => s (z i) (φ i), s_natural_push f h hf hnat, fun i => acyclic (hz i) (φ i) (hφ i)⟩

end Global

/-- A `0`-cochain is a cocycle iff its value is invariant: `d ψ = 0 ↔ ∀ m, m.ψ = ψ`. -/
lemma d_zero_iff (ψ : Cochain M V 0) :
    d ψ = 0 ↔ ∀ m : M, m • ψ Fin.elim0 = ψ Fin.elim0 := by
  have key : ∀ q : Fin 1 → M, d ψ q = q 0 • ψ Fin.elim0 - ψ Fin.elim0 := fun q => by
    simp only [d]
    rw [Subsingleton.elim (Fin.tail q) Fin.elim0, Subsingleton.elim (Fin.init q) Fin.elim0]
    simp [sub_eq_add_neg]
  constructor
  · intro h m
    have := congrFun h (fun _ => m)
    rw [key, Pi.zero_apply, sub_eq_zero] at this
    exact this
  · intro h
    funext q
    rw [key, h, sub_self, Pi.zero_apply]

/-! ## The paper's instance: `A_P` acting on functions of theories excluding `P` -/

section Paper

open Semantic

variable {Ω : Type*} [HeytingAlgebra Ω]

/-- The monoid `A_P = {Q | P ≤ Q}` under `∧`. -/
def AP (P : Ω) : Type _ := {Q : Ω // P ≤ Q}

instance (P : Ω) : Monoid (AP P) where
  mul a b := ⟨a.1 ⊓ b.1, le_inf a.2 b.2⟩
  one := ⟨⊤, le_top⟩
  mul_assoc a b c := Subtype.ext (inf_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (top_inf_eq a.1)
  mul_one a := Subtype.ext (inf_top_eq a.1)

/-- `P` is absorbing in `A_P`: `Q ∧ P = P`. -/
theorem absorbing (P : Ω) (Q : AP P) : Q * ⟨P, le_rfl⟩ = ⟨P, le_rfl⟩ :=
  Subtype.ext (inf_eq_right.2 Q.2)

/-- `Θ_P`: the theories excluding `P`. -/
def Θ (P : Ω) : Type _ := {S : Ω // S ⊓ P = ⊥}

/-- The module `Φ_P` of functions of theories excluding `P`, with `(Q.φ)(S) = φ(Q ⇒ S)`. -/
instance (P : Ω) (K : Type*) [AddCommGroup K] : DistribMulAction (AP P) (Θ P → K) where
  smul Q φ S := φ ⟨cond S.1 Q.1, prop_3_2 Q.2 S.2⟩
  one_smul φ := funext fun S => congrArg φ (Subtype.ext (top_himp (a := S.1)))
  mul_smul Q Q' φ := funext fun S => congrArg φ (Subtype.ext (by
    change cond S.1 (Q.1 ⊓ Q'.1) = cond (cond S.1 Q.1) Q'.1
    exact ((prop_3_1 P).2.2.2 _ _ _).symm))
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

/-- **Prop 3.6** (and 3.5 for `n = 0`): `Extⁿ⁺¹_{A_P}(K, Φ_P) = 0`. Every cocycle of degree `n + 1`
is a coboundary. -/
theorem prop_3_6 (P : Ω) (K : Type*) [AddCommGroup K] {n : ℕ}
    (φ : Cochain (AP P) (Θ P → K) (n + 1)) (hφ : d φ = 0) : ∃ ψ, d ψ = φ :=
  ⟨s ⟨P, le_rfl⟩ φ, acyclic (absorbing P) φ hφ⟩

/-- Conditioning a theory excluding `P` by `P` gives `¬P`. -/
theorem himp_eq_compl {P S : Ω} (h : S ⊓ P = ⊥) : P ⇨ S = Pᶜ :=
  le_antisymm
    (le_compl_iff_disjoint_right.2
        (disjoint_iff.2 (le_bot_iff.1 (h ▸ le_inf himp_inf_le inf_le_right))))
    (le_himp_iff.2 (by rw [compl_inf_self]; exact bot_le))

/-- **Prop 3.4**: a 0-cocycle of `Φ_P` (a function invariant under conditioning) is constant, equal
to its value on `¬P`. -/
theorem prop_3_4 (P : Ω) {K : Type*} [AddCommGroup K] (φ : Θ P → K)
    (hφ : ∀ Q : AP P, Q • φ = φ) (S : Θ P) : φ S = φ ⟨Pᶜ, compl_inf_self P⟩ := by
  rw [← congrFun (hφ ⟨P, le_rfl⟩) S]
  exact congrArg φ (Subtype.ext (himp_eq_compl S.2))

/-- **Erratum (3.30)**: the paper writes "`S | ⊤ = ⊤`". In fact `S | ⊤ = S`, so conditioning by `⊤`
gives no information. -/
theorem eq_3_30_false : ¬ ∀ S : Bool, cond S ⊤ = ⊤ := by decide

/-! ## Shannon's equation (Prop 3.8, (3.137)–(3.138)), in the model of spaces as sets -/

/-- `H_Q(S) = F(S|Q) \ F(S)` (3.139), for a zero-cochain `F` of spaces (here sets). -/
def H {X : Type*} (F : Ω → Set X) (Q S : Ω) : Set X := F (cond S Q) \ F S

lemma le_cond_self (S Q : Ω) : S ≤ cond S Q := le_himp

lemma cond_anti (S : Ω) {Q Q' : Ω} (h : Q ≤ Q') : cond S Q' ≤ cond S Q := himp_le_himp_right h

/-- **Prop 3.8**: for `F` monotone (the cofibrations `F ↣ Q.F`), `H` satisfies (3.134):
`H_{Q⊗Q'} \ H_{Q⊗Q} = Q.H_{Q'} \ [H_{Q⊗Q} \ H_Q]`, with equality. -/
theorem prop_3_8 {X : Type*} (F : Ω → Set X) (hF : Monotone F) (Q Q' S : Ω) :
    H F (Q ⊓ Q') S \ H F (Q ⊓ Q) S = H F Q' (cond S Q) \ (H F (Q ⊓ Q) S \ H F Q S) := by
  have h1 := hF (le_cond_self S Q)
  have h2 := hF (cond_anti S (inf_le_left : Q ⊓ Q' ≤ Q))
  have e : cond (cond S Q) Q' = cond S (Q ⊓ Q') := (prop_3_1 Q).2.2.2 _ _ _
  ext x
  simp only [H, Set.mem_sdiff, e, inf_idem]
  constructor
  · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨a, fun h => c ⟨h, b⟩⟩, fun ⟨⟨h, _⟩, h'⟩ => h' ⟨h, b⟩⟩
  · rintro ⟨⟨a, b⟩, -⟩; exact ⟨⟨a, fun h => b (h1 h)⟩, fun ⟨h, _⟩ => b h⟩

/-- **Shannon's equation (3.138)**, using `Q ⊗ Q = Q`: `H_{Q⊗Q'}(S) \ H_Q(S) = H_{Q'}(S|Q)`. -/
theorem shannon {X : Type*} (F : Ω → Set X) (hF : Monotone F) (Q Q' S : Ω) :
    H F (Q ⊓ Q') S \ H F Q S = H F Q' (cond S Q) := by
  have h1 := hF (le_cond_self S Q)
  have e : cond (cond S Q) Q' = cond S (Q ⊓ Q') := (prop_3_1 Q).2.2.2 _ _ _
  ext x
  simp only [H, Set.mem_sdiff, e]
  constructor
  · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, fun h => c ⟨h, b⟩⟩
  · rintro ⟨a, b⟩; exact ⟨⟨a, fun h => b (h1 h)⟩, fun ⟨h, _⟩ => b h⟩

/-- **Lemma 3.6** (3.132), in the model of Prop 3.8 (`H` of the form (3.139)):
`Q.H_Q = H_{Q⊗Q} \ H_Q`. Both sides are empty, because `Q ⊗ Q = Q` in a Heyting algebra. -/
theorem lemma_3_6 {X : Type*} (F : Ω → Set X) (Q S : Ω) :
    H F Q (cond S Q) = H F (Q ⊓ Q) S \ H F Q S := by
  have e : cond (cond S Q) Q = cond S Q := by rw [(prop_3_1 Q).2.2.2, inf_idem]
  simp [H, e]

/-- **Prop 3.7** (3.134), in the same model: the non-Abelian Shannon equation for `H = F(−|Q) \ F`.
This is the paper's Prop 3.8 applied to Prop 3.7's equation; for a general homogeneous cocycle `Φ`
the paper does not define `∼`. -/
theorem prop_3_7 {X : Type*} (F : Ω → Set X) (hF : Monotone F) (Q Q' S : Ω) :
    H F (Q ⊓ Q') S \ H F (Q ⊓ Q) S = H F Q' (cond S Q) \ (H F (Q ⊓ Q) S \ H F Q S) :=
  prop_3_8 F hF Q Q' S

/-- Mutual information (p. 86): `I₂(Q; Q') = H_Q \ Q'.H_Q`, where `Q'.H_Q(S) = H_Q(S|Q')`. -/
def I2 {X : Type*} (F : Ω → Set X) (Q Q' S : Ω) : Set X := H F Q S \ H F Q (cond S Q')

/-- **Unnumbered proposition after Prop 3.8** (3.141), in the model of Prop 3.8: mutual information
is symmetric and equals the intersection, `I₂(Q; Q') = I₂(Q'; Q) = H_Q ∩ H_{Q'}`. The paper's extra
assumptions `H_{Q⊗Q} ∼ H_Q` hold automatically here, because `Q ⊗ Q = Q`. -/
theorem prop_3_141 {X : Type*} (F : Ω → Set X) (hF : Monotone F) (Q Q' S : Ω) :
    I2 F Q Q' S = H F Q S ∩ H F Q' S ∧ I2 F Q' Q S = H F Q S ∩ H F Q' S := by
  have key : ∀ A B : Ω, I2 F A B S = H F A S ∩ H F B S := fun A B => by
    have e : cond (cond S B) A = cond S (B ⊓ A) := (prop_3_1 A).2.2.2 _ _ _
    have h1 := hF (cond_anti S (inf_le_right : B ⊓ A ≤ A))
    ext x
    simp only [I2, H, Set.mem_sdiff, Set.mem_inter_iff, e]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      exact ⟨⟨a, b⟩, by_contra fun hB => c ⟨h1 a, hB⟩, b⟩
    · rintro ⟨⟨a, b⟩, c, -⟩
      exact ⟨⟨a, b⟩, fun ⟨_, hB⟩ => hB c⟩
  exact ⟨key Q Q', (key Q' Q).trans (Set.inter_comm _ _)⟩

/-- **The property of the remark on p. 86 fails for the `H` of (3.139).** Right after the restricted
concavity condition, the paper says "the more precise the theory `S` is, the bigger `H_Q(S)` is,
i.e. `S ≤ S'` implies `H_Q(S') ↣ H_Q(S)`". For `H_Q = F(−|Q) \ F` with `F` monotone (the paper's own
construction, Prop 3.8) this fails: on the chain `0 < 1 < 2` with `F(t) = {u | u ≤ t}`, `Q = S' = 1`
and `S = 0`, `H_Q(S') = {2}` but `H_Q(S) = ∅`. So the property is an extra requirement, not
automatic. -/
theorem remark_p86_false :
    ∃ F : Fin 3 → Set (Fin 3), Monotone F ∧
      ∃ Q S S' : Fin 3, S ≤ S' ∧ ¬ H F Q S' ⊆ H F Q S := by
  refine ⟨Set.Iic, fun _ _ h => Set.Iic_subset_Iic.2 h, 1, 0, 1, by decide, fun h => ?_⟩
  have h1 : ((1 : Fin 3) ⇨ 1) = 2 := by decide
  have h0 : ((1 : Fin 3) ⇨ 0) = 0 := by decide
  have hmem : (2 : Fin 3) ∈ H Set.Iic (1 : Fin 3) 1 := by
    simp only [H, Semantic.cond, h1, Set.mem_sdiff, Set.mem_Iic]
    decide
  have := h hmem
  simp only [H, Semantic.cond, h0, Set.mem_sdiff, Set.mem_Iic] at this
  exact absurd this (by decide)

end Paper

/-! ## The paper's global form over `~A'_strict` (Props 3.4–3.6 as stated, pp. 60–61)

Objects `λ = (U, ξ, P)` carry the logic `Ω_λ` and the proposition `P_λ`. An arrow `λ → λ'` carries
`π^★ : Ω_{λ'} → Ω_λ` and `π_★ : Ω_λ → Ω_{λ'}` with the hypotheses under which the paper works in
§3.4: `π^★ ⊣ π_★` (2.24), the strong hypothesis `π^★π_★ = Id` (2.30), `π^★` preserving `⇒`, and
strictness `P_{λ'} = π_★P_λ`. Monoid elements move by `π_★`, functions of theories by `φ ↦ φ ∘ π^★`
((3.29), (3.32)). -/

section PaperGlobal

open Semantic

/-- The hypotheses of §3.4 on a quiver of logics (the arrows of `~A'_strict`). -/
structure Strict {ι : Type*} [Quiver ι] {Ωi : ι → Type*} [∀ i, HeytingAlgebra (Ωi i)]
    (P : ∀ i, Ωi i) (l : ∀ {i j : ι}, (i ⟶ j) → Ωi j → Ωi i)
    (u : ∀ {i j : ι}, (i ⟶ j) → Ωi i → Ωi j) : Prop where
  gc : ∀ ⦃i j : ι⦄ (e : i ⟶ j), GaloisConnection (l e) (u e)
  sec : ∀ ⦃i j : ι⦄ (e : i ⟶ j) (T : Ωi i), l e (u e T) = T
  himp : ∀ ⦃i j : ι⦄ (e : i ⟶ j) (x y : Ωi j), l e (x ⇨ y) = l e x ⇨ l e y
  strict : ∀ ⦃i j : ι⦄ (e : i ⟶ j), u e (P i) = P j

variable {ι : Type*} [Quiver ι] {Ωi : ι → Type*} [∀ i, HeytingAlgebra (Ωi i)] {P : ∀ i, Ωi i}
  {l : ∀ {i j : ι}, (i ⟶ j) → Ωi j → Ωi i} {u : ∀ {i j : ι}, (i ⟶ j) → Ωi i → Ωi j}

/-- `π_★ : A_P →* A_{P'}` (Lemma 3.3): a monoid map, because `π_★` preserves `∧` and `⊤`. -/
def fA (H : Strict P l u) {i j : ι} (e : i ⟶ j) : AP (P i) →* AP (P j) where
  toFun Q := ⟨u e Q.1, by rw [← H.strict e]; exact (H.gc e).monotone_u Q.2⟩
  map_one' := Subtype.ext (H.gc e).u_top
  map_mul' _ _ := Subtype.ext (H.gc e).u_inf

/-- `π^★ : Θ_{P'} → Θ_P`: a theory excluding `P'` is sent to a theory excluding `P = π^★P'`. -/
def lΘ (H : Strict P l u) {i j : ι} (e : i ⟶ j) (T : Θ (P j)) : Θ (P i) :=
  ⟨l e T.1, by
    have hP : l e (P j) = P i := by rw [← H.strict e, H.sec e]
    have h1 : T.1 ≤ P j ⇨ ⊥ := le_himp_iff.2 (le_of_eq T.2)
    have h2 : l e T.1 ≤ l e (P j) ⇨ ⊥ := by
      have := (H.gc e).monotone_l h1
      rwa [H.himp e, (H.gc e).l_bot] at this
    rw [← hP]
    exact le_bot_iff.1 (le_himp_iff.1 h2)⟩

/-- The transport of coefficients `φ ↦ φ ∘ π^★` ((3.29)). -/
def hΦ (H : Strict P l u) (K : Type*) [AddCommGroup K] {i j : ι} (e : i ⟶ j) :
    (Θ (P i) → K) →+ (Θ (P j) → K) where
  toFun φ := φ ∘ lΘ H e
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **Thm 3.1 is the module compatibility** of the transport: `h(Q.φ) = π_★Q . h(φ)`. -/
theorem hΦ_smul (H : Strict P l u) (K : Type*) [AddCommGroup K] {i j : ι} (e : i ⟶ j)
    (Q : AP (P i)) (φ : Θ (P i) → K) : hΦ H K e (Q • φ) = fA H e Q • hΦ H K e φ := by
  funext T
  exact congrArg φ (Subtype.ext (Propagation.lemma_3_4 (H.sec e) (H.himp e) Q.1 T.1).symm)

/-- The natural cochains form a subcomplex: the coboundary of a natural family is natural. -/
theorem natural_d (H : Strict P l u) (K : Type*) [AddCommGroup K] {n : ℕ}
    {φ : ∀ i, Cochain (AP (P i)) (Θ (P i) → K) n}
    (hφ : Natural (fun e => fA H e) (fun e => hΦ H K e) φ) :
    Natural (fun e => fA H e) (fun e => hΦ H K e) (fun i => d (φ i)) :=
  d_natural (Mi := fun i => AP (P i)) (Vi := fun i => Θ (P i) → K) _ _
    (fun _ _ e Q φ => hΦ_smul H K e Q φ) hφ

/-- **Props 3.5–3.6 over the whole `~A'_strict`**, as stated (`Extⁿ_{A'}(K, Φ) = 0`, `n ≥ 1`): every
natural `(n+1)`-cocycle is the coboundary of a natural `n`-cochain, the paper's (3.37). -/
theorem prop_3_6_global (H : Strict P l u) (K : Type*) [AddCommGroup K] {n : ℕ}
    {φ : ∀ i, Cochain (AP (P i)) (Θ (P i) → K) (n + 1)}
    (hnat : Natural (fun e => fA H e) (fun e => hΦ H K e) φ) (hφ : ∀ i, d (φ i) = 0) :
    ∃ ψ : ∀ i, Cochain (AP (P i)) (Θ (P i) → K) n,
      Natural (fun e => fA H e) (fun e => hΦ H K e) ψ ∧ ∀ i, d (ψ i) = φ i :=
  global_acyclic (Mi := fun i => AP (P i)) (Vi := fun i => Θ (P i) → K) _ _
    (z := fun i => ⟨P i, le_rfl⟩) (fun i => absorbing (P i))
    (fun _ _ e => Subtype.ext (H.strict e)) hnat hφ

/-- The theory `¬P`, which excludes `P`. -/
def negP {Ω : Type*} [HeytingAlgebra Ω] (P : Ω) : Θ P := ⟨Pᶜ, compl_inf_self P⟩

/-- Natural `0`-cocycles: the elements of `Ext⁰_{A'}(K, Φ)`. -/
abbrev Cocycle0 (H : Strict P l u) (K : Type*) [AddCommGroup K] : Type _ :=
  {φ : ∀ i, Cochain (AP (P i)) (Θ (P i) → K) 0 //
    Natural (fun e => fA H e) (fun e => hΦ H K e) φ ∧ ∀ i, d (φ i) = 0}

lemma Cocycle0.const (H : Strict P l u) {K : Type*} [AddCommGroup K] (φ : Cocycle0 H K) (i : ι)
    (S : Θ (P i)) : φ.1 i Fin.elim0 S = φ.1 i Fin.elim0 (negP (P i)) :=
  prop_3_4 (P i) _ ((d_zero_iff _).1 (φ.2.2 i)) S

lemma Cocycle0.edge (H : Strict P l u) {K : Type*} [AddCommGroup K] (φ : Cocycle0 H K)
    {i j : ι} (e : i ⟶ j) :
    φ.1 j Fin.elim0 (negP (P j)) = φ.1 i Fin.elim0 (negP (P i)) := by
  have hn := congrFun (φ.2.1 e Fin.elim0) (negP (P j))
  rw [Subsingleton.elim (fA H e ∘ Fin.elim0) Fin.elim0] at hn
  rw [hn]
  exact Cocycle0.const H φ i _

lemma Cocycle0.path (H : Strict P l u) {K : Type*} [AddCommGroup K] (φ : Cocycle0 H K) {a b : ι}
    (p : @Quiver.Path (Quiver.Symmetrify ι) _ a b) :
    φ.1 a Fin.elim0 (negP (P a)) = φ.1 b Fin.elim0 (negP (P b)) := by
  induction p with
  | nil => rfl
  | cons _ e ih =>
    rw [ih]
    rcases e with e | e
    · exact (Cocycle0.edge H φ e).symm
    · exact Cocycle0.edge H φ e

/-- **Prop 3.4 over `~A'_strict`** ((3.31), p. 60): `Ext⁰_{A'}(K, Φ) = H⁰(~A'_strict; K) = K^{π₀}`.
The natural `0`-cocycles correspond exactly to the functions on the weakly connected components: on
each logic the cocycle is the constant `φ(¬P)`, and the constants agree along every arrow. -/
@[nolint defsWithUnderscore]
def prop_3_4_global (H : Strict P l u) (K : Type*) [AddCommGroup K] :
    Cocycle0 H K ≃ (Quiver.WeaklyConnectedComponent ι → K) where
  toFun φ := Quotient.lift (s := Quiver.zigzagSetoid ι) (fun i => φ.1 i Fin.elim0 (negP (P i)))
    (fun _ _ ⟨p⟩ => Cocycle0.path H φ p)
  invFun c := ⟨fun i _ _ => c (Quiver.WeaklyConnectedComponent.mk i),
    by
      intro i j e q
      funext _
      change c _ = c _
      exact congrArg c ((Quiver.WeaklyConnectedComponent.eq j i).2 ⟨(Quiver.Hom.toNeg e).toPath⟩),
    fun i => (d_zero_iff _).2 fun _ => rfl⟩
  left_inv φ := Subtype.ext (funext fun i => funext fun q => funext fun S => by
    rw [Subsingleton.elim q Fin.elim0]
    exact (Cocycle0.const H φ i S).symm)
  right_inv c := funext fun x => Quotient.inductionOn (s := Quiver.zigzagSetoid ι) x fun _ => rfl

end PaperGlobal

end InfoCohomology
