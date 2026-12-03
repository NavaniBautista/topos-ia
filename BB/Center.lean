/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import BB.Braid

/-!
# Belfiore–Bennequin §4.4: the centre of `B₃` and the kernels of `B₃ → PSL₂(ℤ), SL₂(ℤ)`

The paper (p. 106) says that `c = (σ₁σ₂)³` generates the centre of `B₃`, that the quotient by
`a² = c` is `PSL₂(ℤ)` and the quotient by `a⁴ = c²` is `SL₂(ℤ)`. This file proves all three.

The proof avoids topology and normal forms. Mathlib's **ping-pong lemma** is
`Monoid.CoprodI.lift_injective_of_ping_pong`. `B₃` acts on the upper half-plane `ℍ` through `toSL`:
`a = σ₁σ₂σ₁` acts as `s z = -1/z`, and `b = σ₁σ₂` acts as `u z = 1/(1 - z)`. `s` swaps the
half-planes `Re < 0` and `Re > 0`, and `u, u²` send `Re < 0` into `Re > 0`. So `ℤ/2 * ℤ/3 → Perm ℍ`
is injective. `B₃ → ℤ/2 * ℤ/3` (`σ₁ ↦ b⁻¹a`, `σ₂ ↦ a⁻¹b²`) has kernel `⟨c⟩`, and therefore so does
the action (`ker_ρ`). A central element maps to a central matrix, `±1`, which acts trivially.

* `ker_ρ`: `B₃` acts trivially on `ℍ` exactly on `⟨c⟩`.
* **`center_eq`**: `Z(B₃) = ⟨c⟩`.
* **`quotientC`**: `B₃/⟨c⟩ ≃ ℤ/2 * ℤ/3` (the modular group `PSL₂(ℤ)`). This is the corrected form
  of the paper's `B₃/C`; see `Braid.erratum`.
* **`ker_toSL`, `quotientCSq`**: `ker (B₃ → SL₂(ℤ)) = ⟨c²⟩ = ⟨a⁴⟩`, so `B₃/⟨a⁴⟩ ≃ SL₂(ℤ)`.
-/

open MatrixGroups UpperHalfPlane Monoid Pointwise

noncomputable section

namespace Braid

/-! ## Cyclic groups `ℤ/n` -/

/-- The map `ℤ/n → G`, `1 ↦ y`, for `yⁿ = 1`. -/
def cyc {G : Type*} [Group G] (n : ℕ) (y : G) (hy : y ^ n = 1) : Multiplicative (ZMod n) →* G :=
  AddMonoidHom.toMultiplicativeLeft (ZMod.lift n ⟨zmultiplesHom _ (Additive.ofMul y), by
    simp only [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, hy]; rfl⟩)

lemma cyc_nat {G : Type*} [Group G] {n : ℕ} {y : G} (hy : y ^ n = 1) (k : ℕ) :
    cyc n y hy (.ofAdd k) = y ^ k := by
  rw [show (k : ZMod n) = ((k : ℤ) : ZMod n) by simp]
  change Additive.toMul (ZMod.lift n ⟨zmultiplesHom (Additive G) (Additive.ofMul y), _⟩
    ((k : ℤ) : ZMod n)) = _
  rw [ZMod.lift_coe]; simp [← ofMul_pow]

lemma cyc_gen {n : ℕ} [NeZero n] (h : Multiplicative (ZMod n)) :
    h = Multiplicative.ofAdd (1 : ZMod n) ^ h.toAdd.val := by
  rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]; rfl

lemma cyc_ext {n : ℕ} [NeZero n] {G : Type*} [Group G] {φ ψ : Multiplicative (ZMod n) →* G}
    (h : φ (.ofAdd 1) = ψ (.ofAdd 1)) : φ = ψ :=
  MonoidHom.ext fun x => by rw [cyc_gen x, map_pow, map_pow, h]

/-! ## The free product `ℤ/2 * ℤ/3` and the map `B₃ → ℤ/2 * ℤ/3` -/

/-- `H 0 = ℤ/2`, `H 1 = ℤ/3`. -/
abbrev H (i : Fin 2) : Type := Multiplicative (ZMod (i.val + 2))

instance (i : Fin 2) : NeZero (i.val + 2) := ⟨by omega⟩

/-- `ℤ/2 * ℤ/3`. -/
abbrev M := CoprodI H

/-- The generator `x` of `ℤ/2`. -/
def x : M := CoprodI.of (i := 0) (.ofAdd 1)
/-- The generator `y` of `ℤ/3`. -/
def y : M := CoprodI.of (i := 1) (.ofAdd 1)

lemma x_sq : x ^ 2 = 1 := by
  rw [x, ← map_pow, show (Multiplicative.ofAdd 1 : H 0) ^ 2 = 1 by decide, map_one]
lemma y_cube : y ^ 3 = 1 := by
  rw [y, ← map_pow, show (Multiplicative.ofAdd 1 : H 1) ^ 3 = 1 by decide, map_one]

/-- `σ₁ ↦ y⁻¹x`, `σ₂ ↦ x⁻¹y²`. -/
def κ : B3 →* M := lift (y⁻¹ * x) (x⁻¹ * y ^ 2) (by
  have h1 : y⁻¹ * x * (x⁻¹ * y ^ 2) * (y⁻¹ * x) = x := by group
  have h2 : x⁻¹ * y ^ 2 * (y⁻¹ * x) * (x⁻¹ * y ^ 2) = x⁻¹ * y ^ 3 := by group
  rw [h1, h2, y_cube, ← x_sq]; group)

lemma κ_Δ : κ Δ = x := by simp [κ, Δ]; group
lemma κ_b : κ (σ₁ * σ₂) = y := by simp [κ]; group

/-- A map out of `ℤ/2 * ℤ/3`: an element of order dividing 2 and one of order dividing 3. -/
def liftM {G : Type*} [Group G] (g : Fin 2 → G) (hg : ∀ i, g i ^ (i.val + 2) = 1) : M →* G :=
  CoprodI.lift fun i => cyc _ (g i) (hg i)

@[simp] lemma liftM_x {G : Type*} [Group G] (g : Fin 2 → G) (hg) : liftM g hg x = g 0 := by
  simpa [liftM, x] using cyc_nat (hg 0) 1
@[simp] lemma liftM_y {G : Type*} [Group G] (g : Fin 2 → G) (hg) : liftM g hg y = g 1 := by
  simpa [liftM, y] using cyc_nat (hg 1) 1

lemma M_ext {G : Type*} [Group G] {φ ψ : M →* G} (hx : φ x = ψ x) (hy : φ y = ψ y) : φ = ψ :=
  CoprodI.ext_hom _ _ fun i => cyc_ext (by fin_cases i; exacts [hx, hy])

/-! ## The action of `B₃` on `ℍ` and ping-pong -/

/-- `B₃` acts on `ℍ` through `SL₂(ℤ)`. -/
def ρ : B3 →* Equiv.Perm ℍ := (MulAction.toPermHom SL(2, ℤ) ℍ).comp toSL

lemma ρ_c : ρ c = 1 := by
  rw [ρ, MonoidHom.comp_apply, toSL_c]
  refine Equiv.ext fun z => ?_
  exact (ModularGroup.SL_neg_smul 1 z).trans (one_smul _ _)

lemma ρ_Δ_sq : ρ Δ ^ 2 = 1 := by rw [← map_pow, sq, ← c_eq, ρ_c]
lemma ρ_b_cube : ρ (σ₁ * σ₂) ^ 3 = 1 := by rw [← map_pow, ← c, ρ_c]

/-- `ℤ/2 * ℤ/3 → Perm ℍ`, `x ↦ s = ρ a`, `y ↦ u = ρ b`. -/
def θ : M →* Equiv.Perm ℍ :=
  liftM ![ρ Δ, ρ (σ₁ * σ₂)] fun i => by fin_cases i; exacts [ρ_Δ_sq, ρ_b_cube]

lemma θ_κ : θ.comp κ = ρ := hom_ext
  (by simp [θ, κ, Δ, Matrix.cons_val_fin_one]; group)
  (by simp [θ, κ, Δ, Matrix.cons_val_fin_one, sq]; group)

/-- The Möbius formula for the action. -/
lemma ρ_apply (g : B3) (z : ℍ) : ((ρ g z : ℍ) : ℂ) =
    (((toSL g) 0 0 : ℂ) * z + ((toSL g) 0 1 : ℂ)) /
    (((toSL g) 1 0 : ℂ) * z + ((toSL g) 1 1 : ℂ)) := by
  rw [ρ, MonoidHom.comp_apply, MulAction.toPermHom_apply, MulAction.toPerm_apply,
    coe_specialLinearGroup_apply]
  simp

lemma toSL_Δ : (toSL Δ : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; -1, 0] := by
  simp [toSL, Δ, coe_U]
lemma toSL_b : (toSL (σ₁ * σ₂) : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; -1, 1] := by
  simp [toSL, coe_U]
lemma toSL_b_sq : (toSL ((σ₁ * σ₂) ^ 2) : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, 1; -1, 0] := by
  rw [map_pow, sq, Matrix.SpecialLinearGroup.coe_mul, toSL_b]; simp

lemma re_ρ (g : B3) (z : ℍ) : (ρ g z).re = ((((toSL g) 0 0 : ℂ) * z + ((toSL g) 0 1 : ℂ)) /
    (((toSL g) 1 0 : ℂ) * z + ((toSL g) 1 1 : ℂ))).re := by
  rw [← coe_re, ρ_apply]

lemma s_re (z : ℍ) : (ρ Δ z).re = -(z.re / Complex.normSq z) := by
  rw [re_ρ, toSL_Δ]; simp

lemma u_re (z : ℍ) : (ρ (σ₁ * σ₂) z).re = (1 - z.re) / Complex.normSq (1 - z) := by
  rw [re_ρ, toSL_b]; simp [neg_add_eq_sub]

lemma u_sq_re (z : ℍ) : (ρ ((σ₁ * σ₂) ^ 2) z).re = 1 - z.re / Complex.normSq z := by
  have hN : Complex.normSq z ≠ 0 := (Complex.normSq_pos.2 (ne_zero z)).ne'
  rw [re_ρ, toSL_b_sq]; simp [Complex.div_re]
  field_simp
  rw [Complex.normSq_apply, coe_re, coe_im]; ring

/-- The ping-pong sets: `X 0 = {Re < 0}`, `X 1 = {Re > 0}`. -/
def X : Fin 2 → Set ℍ := ![{z | z.re < 0}, {z | 0 < z.re}]

lemma normSq_pos' (z : ℍ) : 0 < Complex.normSq z := Complex.normSq_pos.2 (ne_zero z)

lemma normSq_one_sub_pos (z : ℍ) : 0 < Complex.normSq (1 - z) :=
  Complex.normSq_pos.2 fun h => by
    have := congrArg Complex.im h; simp only [Complex.sub_im, Complex.one_im, coe_im, zero_sub,
      Complex.zero_im, neg_eq_zero] at this
    exact (im_pos z).ne' this

/-- **Ping-pong**: `ℤ/2 * ℤ/3` acts faithfully on `ℍ`. -/
theorem θ_injective : Function.Injective θ := by
  refine CoprodI.lift_injective_of_ping_pong _ (Or.inr ⟨1, ?_⟩) X ?_ ?_ ?_
  · rw [Cardinal.mk_fintype]; norm_num [H]
  · intro i; fin_cases i
    · exact ⟨UpperHalfPlane.mk (-1 + Complex.I) (by simp), by simp [X]⟩
    · exact ⟨UpperHalfPlane.mk (1 + Complex.I) (by simp), by simp [X]⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      exact Set.disjoint_left.2 fun z h1 h2 => by simp [X] at h1 h2; linarith
  · intro i j hij h hh
    rw [Set.smul_set_subset_iff]
    intro z hz
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, ne_eq,
        one_ne_zero, not_false_eq_true, not_true_eq_false, zero_ne_one] at hij
    · obtain rfl : h = .ofAdd 1 := by revert h; decide
      change 0 < z.re at hz; change (_ • z).re < 0
      rw [show cyc _ _ _ (Multiplicative.ofAdd 1) = ρ Δ by simpa using cyc_nat (n := 2) ρ_Δ_sq 1,
        Equiv.Perm.smul_def, s_re]
      exact neg_neg_of_pos (div_pos hz (normSq_pos' z))
    · change z.re < 0 at hz; change 0 < (_ • z).re
      obtain rfl | rfl : h = .ofAdd 1 ∨ h = .ofAdd 2 := by revert h; decide
      · rw [show cyc _ _ _ (Multiplicative.ofAdd 1) = ρ (σ₁ * σ₂) by
          simpa using cyc_nat (n := 3) ρ_b_cube 1, Equiv.Perm.smul_def, u_re]
        exact div_pos (by linarith) (normSq_one_sub_pos z)
      · rw [show cyc _ _ _ (Multiplicative.ofAdd 2) = ρ ((σ₁ * σ₂) ^ 2) by
          simpa [map_pow] using cyc_nat (n := 3) ρ_b_cube 2, Equiv.Perm.smul_def, u_sq_re]
        have : z.re / Complex.normSq z < 0 := div_neg_of_neg_of_pos hz (normSq_pos' z)
        linarith

/-! ## The kernel of the action -/

lemma mk_Δ_sq : ((Δ : B3 ⧸ Subgroup.zpowers c)) ^ 2 = 1 := by
  rw [← QuotientGroup.mk_pow, sq, ← c_eq, QuotientGroup.eq_one_iff]; exact Subgroup.mem_zpowers c
lemma mk_b_cube : ((σ₁ * σ₂ : B3) : B3 ⧸ Subgroup.zpowers c) ^ 3 = 1 := by
  rw [← QuotientGroup.mk_pow, ← c, QuotientGroup.eq_one_iff]; exact Subgroup.mem_zpowers c

/-- `ℤ/2 * ℤ/3 → B₃/⟨c⟩`, `x ↦ a`, `y ↦ b`. -/
def toQ : M →* B3 ⧸ Subgroup.zpowers c :=
  liftM ![(Δ : B3 ⧸ Subgroup.zpowers c), ((σ₁ * σ₂ : B3) : B3 ⧸ Subgroup.zpowers c)]
    fun i => by fin_cases i; exacts [mk_Δ_sq, mk_b_cube]

lemma toQ_κ : toQ.comp κ = QuotientGroup.mk' _ := hom_ext
  (by simp [toQ, κ, Δ, Matrix.cons_val_fin_one, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul];
      congr 1; group)
  (by simp [toQ, κ, Δ, Matrix.cons_val_fin_one, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
      sq]; congr 1; group)

/-- `B₃` acts trivially on `ℍ` exactly on `⟨c⟩`. -/
theorem ker_ρ : ρ.ker = Subgroup.zpowers c := by
  ext g
  refine ⟨fun hg => ?_, fun ⟨k, hk⟩ => by simp [← hk, ρ_c]⟩
  have h : κ g = 1 := θ_injective (by
    rw [← MonoidHom.comp_apply, θ_κ, map_one]; exact hg)
  have := congrArg toQ h
  rwa [← MonoidHom.comp_apply, toQ_κ, map_one, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff] at this

/-! ## The centre -/

/-- A matrix of `SL₂(ℤ)` commuting with `T` and `S` is `±1`. -/
lemma eq_one_or_neg_one {A : SL(2, ℤ)} (hT : A * ModularGroup.T = ModularGroup.T * A)
    (hS : A * ModularGroup.S = ModularGroup.S * A) : A = 1 ∨ A = -1 := by
  have e : ∀ i j, ((A * ModularGroup.T : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i j =
      ((ModularGroup.T * A : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i j := by rw [hT]; simp
  have f : ∀ i j, ((A * ModularGroup.S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i j =
      ((ModularGroup.S * A : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i j := by rw [hS]; simp
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact A.det_coe
  simp only [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T, ModularGroup.coe_S,
    Matrix.mul_apply, Fin.sum_univ_two] at e f
  have e00 := e 0 0; have e01 := e 0 1; have f00 := f 0 0
  simp at e00 e01 f00
  have h10 : A 1 0 = 0 := by linarith
  have h01 : A 0 1 = 0 := by linarith
  have h11 : A 1 1 = A 0 0 := by linarith
  rw [h10, h01, h11, mul_zero, sub_zero] at hdet
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with h | h
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h, h01, h10, h11]
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp [h, h01, h10, h11]

lemma ρ_of_toSL {g : B3} (h : toSL g = 1 ∨ toSL g = -1) : ρ g = 1 := by
  rcases h with h | h
  · rw [ρ, MonoidHom.comp_apply, h, map_one]
  · have : ρ g = ρ c := by simp only [ρ, MonoidHom.comp_apply, h, toSL_c]
    rw [this, ρ_c]

/-- **The centre of `B₃` is `⟨c⟩`, `c = (σ₁σ₂)³ = a²`** (BB p. 106). -/
theorem center_eq : Subgroup.center B3 = Subgroup.zpowers c := by
  refine le_antisymm (fun g hg => ?_) ((Subgroup.zpowers_le).2 (Subgroup.mem_center_iff.2 fun h =>
    (c_central h).symm))
  rw [← ker_ρ]
  have comm : ∀ A, toSL g * toSL A = toSL A * toSL g := fun A => by
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hg]
  obtain ⟨gS, hgS⟩ := toSL_surjective ModularGroup.S
  refine ρ_of_toSL (eq_one_or_neg_one ?_ ?_)
  · have := comm σ₁; simpa [toSL] using this
  · rw [← hgS]; exact comm gS

/-! ## The quotients: `B₃/⟨a²⟩ ≅ ℤ/2 * ℤ/3` and `B₃/⟨a⁴⟩ ≅ SL₂(ℤ)` -/

lemma c_mem_ker_κ : Subgroup.zpowers c ≤ κ.ker :=
  (Subgroup.zpowers_le).2 (by rw [MonoidHom.mem_ker, c_eq, map_mul, κ_Δ, ← sq, x_sq])

/-- **`B₃/⟨c⟩ ≅ ℤ/2 * ℤ/3`** (the modular group `PSL₂(ℤ)`): the corrected form of the paper's
`B₃/C`. -/
def quotientC : B3 ⧸ Subgroup.zpowers c ≃* M :=
  MonoidHom.toMulEquiv (QuotientGroup.lift _ κ c_mem_ker_κ) toQ
    (QuotientGroup.monoidHom_ext _ (by
      rw [MonoidHom.comp_assoc, show (QuotientGroup.lift _ κ c_mem_ker_κ).comp (QuotientGroup.mk' _)
        = κ from rfl, toQ_κ]; rfl))
    (M_ext (by simp [toQ, κ_Δ]) (by
      simp only [toQ, QuotientGroup.mk_mul, MonoidHom.coe_comp, Function.comp_apply, liftM_y,
        Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul, QuotientGroup.lift_mk,
        MonoidHom.id_apply]
      rw [← map_mul, κ_b]))

lemma toSL_c_sq : toSL (c ^ 2) = 1 := by rw [map_pow, toSL_c, neg_one_sq]

lemma neg_one_ne_one : (-1 : SL(2, ℤ)) ≠ 1 := fun h => by
  have := congrArg (fun A : SL(2, ℤ) => (A : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h
  simp at this

/-- **`ker (B₃ → SL₂(ℤ)) = ⟨c²⟩ = ⟨a⁴⟩`**. -/
theorem ker_toSL : toSL.ker = Subgroup.zpowers (c ^ 2) := by
  ext g
  refine ⟨fun hg => ?_, fun ⟨k, hk⟩ => by simp [← hk, toSL_c_sq]⟩
  obtain ⟨k, rfl⟩ : g ∈ Subgroup.zpowers c := ker_ρ ▸ ρ_of_toSL (.inl hg)
  rw [MonoidHom.mem_ker] at hg
  simp only at hg ⊢
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
  · exact ⟨m, by simp only; rw [← zpow_natCast, ← zpow_mul]; rfl⟩
  · rw [zpow_add, zpow_mul, zpow_one, map_mul, map_zpow, zpow_ofNat, toSL_c_sq, one_zpow, one_mul,
      toSL_c] at hg
    exact absurd hg neg_one_ne_one

instance : (Subgroup.zpowers (c ^ 2)).Normal := ker_toSL ▸ toSL.normal_ker

/-- **`B₃/⟨a⁴⟩ ≅ SL₂(ℤ)`** (BB p. 106). -/
def quotientCSq : B3 ⧸ Subgroup.zpowers (c ^ 2) ≃* SL(2, ℤ) :=
  (QuotientGroup.quotientMulEquivOfEq ker_toSL.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ toSL_surjective)

end Braid

end
