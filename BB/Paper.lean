/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import ToposIA
import BB.Braid
import BB.CatManifold
import BB.Center
import BB.Chains
import BB.Classifier
import BB.Cusp
import BB.Fibrations
import BB.Flow
import BB.FourmanScott
import BB.Glue
import BB.GroupoidDiag
import BB.GroupoidDiagPi
import BB.GroupoidId
import BB.GroupoidML
import BB.GroupoidModel
import BB.GroupoidNetML
import BB.GroupoidPi
import BB.GroupoidReedySplit
import BB.GroupoidSplit
import BB.GroupoidSplitML
import BB.GroupoidSplitPi
import BB.Induction
import BB.InfoCohomology
import BB.Lewis
import BB.LewisDNN
import BB.LewisFinite
import BB.LewisTree
import BB.Linear
import BB.Lurie
import BB.OmegaSet
import BB.Propagation
import BB.Reedy
import BB.ReedyModel
import BB.Semantic
import BB.Sheafification
import BB.Spectrum
import BB.Stability
import BB.StackLogic

/-!
# Belfiore–Bennequin, by the numbering of the paper

Every formalized result of Belfiore and Bennequin, *Topos and Stacks of Deep Neural Networks*
(arXiv:2106.14587v3), under a name that follows the paper: `BB.lemma_2_4`, `BB.thm_2_2`,
`BB.prop_C_2_false`. Each name is an alias of the declaration that proves it, in `ToposIA` (chapter
1, the case of groups, the model of data) or in `BB/` (the rest). Names ending in _false are
errata: they prove the negation of a statement of the paper as written. `docs/MAPA_BB.md` says, part
by part, how faithful each one is. The entries that are data (an equivalence, a construction) keep
the numbering of the paper too, hence their `nolint defsWithUnderscore`.
-/

namespace BB
/-- §1.3: "a new oriented graph Γ̄, also without oriented cycles". -/
alias acyclic := Γ.acyclic
/-- Prop 1.1 (iii): restriction from sheaves on (C, J) to presheaves on C_X is an equivalence. -/
alias prop_1_1_iii := Γ.prop_1_1_iii
/-- Corollary of Prop 1.1: C∼ ≃ presheaves on C_X. -/
alias cor_1_1 := Γ.cor_1
/-- Prop 1.2: presheaves on C_X ≃ sheaves on X for the Alexandrov topology. -/
alias prop_1_2 := Γ.prop_1_2
/-- Corollary of Prop 1.2: C∼ ≃ Sh(X). -/
alias cor_1_2 := Γ.cor_2
/-- Thm 1.2: maximal points are inputs or tangs. -/
alias thm_1_2_max := Γ.isMax_cases
/-- Thm 1.2: minimal points are outputs or tips. -/
alias thm_1_2_min := Γ.isMin_cases
/-- Thm 1.2 (converse): tangs are maximal. -/
alias thm_1_2_tang := Γ.tang_isMax
/-- Thm 1.2 (converse): outputs are minimal. -/
alias thm_1_2_output := Γ.output_isMin
/-- Thm 1.2 (converse): inputs that are not tips are maximal. -/
alias thm_1_2_input := Γ.input_isMax
/-- Remark after Thm 1.2: "the only possible divergences happen at tips". -/
alias remark_divergence := Γ.divergence
/-- Prop 1.1 (i) fails for the free-category reading of C (residual block). -/
alias prop_1_1_i_free_false := Γ.not_thin
/-- Erratum, Thm 1.2: "tips and tangs are joined by an irreducible arrow". -/
alias thm_1_2_irreducible_false := Γ.not_irreducible
/-- Erratum, Thm 1.2: "trees joined in the minimal points". -/
alias thm_1_2_joined_false := Γ.not_joined_minimal
/-- §1.2–1.3: given the input activities, `X^w` has a unique section ("a singleton"). -/
alias sec_1_3_unique_section := Γ.section_existsUnique
/-- Erratum, §1.3: "`X_{A★}` is the product of the `X_{a'}`" contradicts the poset reading of `C`.
-/
alias sec_1_3_product_false := Γ.res_product_false
/-- Erratum, §1.3: "the sheafification of `C` replaces `C` in `A★` by `Cⁿ`" (residual block,
`C = Bool`). -/
alias sec_1_3_sheafification_false := Γ.res_sheafification_false
/-- §2.1: the topos of a group is Boolean — invariant subsets form a Boolean algebra … -/
@[nolint defsWithUnderscore]
alias sec_2_1_boolean := Invariance.invariantSets
/-- … whose atoms are the orbits. -/
alias sec_2_1_atoms := Invariance.isAtom_iff
/-- Lemma 2.1: restriction along `G' → G` (Boolean morphism) … -/
alias lemma_2_1 := Invariance.invariantSets_le
/-- … commuting with `∃_h` … -/
alias lemma_2_1_exists := Invariance.image_mem
/-- … and `∀_h`. -/
alias lemma_2_1_forall := Invariance.forallImage_mem
/-- **Thm 2.1** (p. 31), fibration part, at every object of a fibre: `τ'_α` is a morphism of Heyting
algebras (feedback), `λ_α ⊣ τ'_α` (2.24) and `λ_α ∘ τ'_α = Id` (2.30). -/
alias thm_2_1 := StackLogic.thm_2_1
/-- **Thm 2.1**, groupoid part (feed-forward): `λ_α` preserves `⇒` and `τ'_α ∘ λ_α = Id` (so `λ_α`
is injective). That `λ_α` is moreover onto (hence an isomorphism) holds because sieves in a groupoid
are only `⊥` and `⊤`; that last step is not part of this statement. -/
alias thm_2_1_groupoid := StackLogic.thm_2_1_groupoid
/-- **Thm 2.1** for a whole stack, arrow by arrow. -/
alias thm_2_1_stack := StackLogic.thm_2_1_stack
/-- Lemma 2.4 / (2.24) on the classifiers: `λ_α ⊣ τ'_α` (sieves), for any functor. -/
alias lemma_2_4_sieves := StackLogic.lemma_2_4_sieves
/-- (2.30) on the classifiers: `λ_α ∘ τ'_α = Id` along a prefibration. -/
alias eq_2_30 := StackLogic.pushforward_pullback
/-- (2.30) for global propositions needs `F_α` surjective on objects (p. 30). -/
alias eq_2_30_global := StackLogic.pushDown_preimage
/-- Scope of Thm 2.1: for global propositions, `λ_α` need not preserve `∧`, even for groupoids. -/
alias thm_2_1_feedforward_global_false := StackLogic.feedforward_global_inf_false
/-- Thm 2.1 needs the fibration hypothesis: without it `τ'_α` can fail to preserve `⇒`. -/
alias thm_2_1_needs_fibration := StackLogic.feedback_needs_fibration
/-- **Definition 2.1 derived**: every stack in groupoids satisfies the strong standard hypothesis of
§3. -/
alias def_2_1_groupoid := StackLogic.strong_standard_groupoid
/-- Thm 3.1 on the classifiers of every stack in groupoids, with no extra hypothesis. -/
alias thm_3_1_groupoid := StackLogic.thm_3_1_groupoid
/-- Thm 2.1 (groups): for a surjective `G' → G`, restriction is an isomorphism of logics. -/
alias thm_2_1_groups := Invariance.invariantSets_eq_of_surjective
/-- Lemma 2.2: subobjects of `X'` ≅ subobjects of the induced `G ×_{G'} X'` (order iso). -/
alias lemma_2_2 := Invariance.lemma_2_2
/-- §2.1: a layer is equivariant iff its weights are invariant … -/
alias sec_2_1_equivariant := Invariance.layer_equivariant_iff
/-- … the free parameters of an equivariant layer = orbits of `G` on `Y × X` … -/
alias sec_2_1_parameters := Invariance.finrank_invWeights
/-- … and translation-equivariant layers are convolutions (CNNs). -/
alias sec_2_1_convolution := Invariance.translation_invariant_iff_conv
/-- Lemma 2.5: fibrant objects on `1 → 0` (Shadoks) = surjections with non-empty source. -/
alias lemma_2_5 := Lurie.lemma_2_5
/-- Lemma 2.6: confluence — `(f₁, f₂)` surjective (and `F₀ ≠ ∅`, omitted in the paper). -/
alias lemma_2_6 := Lurie.lemma_2_6
/-- Lemma 2.7: divergence — `f₁`, `f₂` surjective (and `F₀ ≠ ∅`, omitted in the paper). -/
alias lemma_2_7 := Lurie.lemma_2_7
/-- Prop 3.1: conditioning `T | Q = (Q ⇒ T)` is an action of the monoid `{Q ≥ P}`. -/
alias prop_3_1 := Semantic.prop_3_1
/-- Prop 3.2: conditioning by `Q ≥ P` preserves the theories excluding `P`. -/
alias prop_3_2 := Semantic.prop_3_2
/-- Prop C.1: a connected groupoid is equivalent to its group. -/
alias prop_C_1 := Invariance.propC1
/-- Lemma 2.8: a canonical trivial fibration of `Cat` (surjective on objects, full, faithful) is a
fibration. -/
alias lemma_2_8 := Fibrations.lemma_2_8
/-- Prop B.1, Example I: the Shadoks poset `{β < α}` is `Spec` of any DVR (two points, generic ⤳
closed). -/
alias prop_B_1_shadoks := Spectrum.shadoks
/-- Prop B.1, Example I: `Spec k[[x]]`. -/
alias prop_B_1_powerSeries := Spectrum.shadoks_powerSeries
/-- Prop B.1: `Spec(R × S) ≃o Spec R ⊕ Spec S`, so realizable posets are closed under disjoint
unions. -/
@[nolint defsWithUnderscore]
alias prop_B_1_prod := Spectrum.specProd
/-- Prop B.1: realizable posets (prime spectra) are closed under disjoint unions … -/
alias prop_B_1_sum := Spectrum.Realizable.sum
/-- … contain a single layer … -/
alias prop_B_1_point := Spectrum.realizable_unit
/-- … and the Shadoks `0 < 1`. -/
alias prop_B_1_shadoks_realizable := Spectrum.realizable_shadoks
/-- Prop B.1, gluing along a generic point (Examples II–III, eq. (38)):
`Spec(V ×_k D) ≃o (Spec V ∖ 𝔪) ⊕ₗ Spec D`. -/
@[nolint defsWithUnderscore]
alias prop_B_1_gluing := Lewis.dm
/-- Prop B.1, joining maximal points: `Spec(A ×_k B) ≃o WithTop ((Spec A ∖ 𝔪) ⊕ (Spec B ∖ 𝔪))`. -/
@[nolint defsWithUnderscore]
alias prop_B_1_join := Lewis.wedge
/-- Prop B.1, Example III (eqs. (40)–(41)): every finite chain is the spectrum of a domain. -/
alias prop_B_1_chain := Lewis.chain
/-- Prop B.1: the confluence `{β₁, β₂ < α}` is `Spec(ℚ[[x]] ×_ℚ ℚ[[y]])`. -/
@[nolint defsWithUnderscore]
alias prop_B_1_confluence := Lewis.confluence
/-- Prop B.1 (Lewis), joining several maximal points:
`Spec(k ×_k ∏ Rᵢ) ≃o WithTop (Σᵢ Spec Rᵢ ∖ 𝔪ᵢ)`. -/
@[nolint defsWithUnderscore]
alias prop_B_1_join_n := Lewis.wedgeN
/-- Prop B.1: posets realized by local rings over `k((x))` stay realized over `k` after adding a
top. -/
alias prop_B_1_add_top := Lewis.LocalOver.addTop
/-- **Prop B.1 for trees** (p. 125, "a tree … corresponds to a local ring"): every finite rooted
tree, root on top, is the spectrum of a local ring with any prescribed residue field. -/
alias prop_B_1_tree := Lewis.tree_localOver
/-- Prop B.1 for forests: the disjoint union of two rooted trees is a prime spectrum (any finite
poset: `prop_B_1`). -/
alias prop_B_1_forest := Lewis.realizable_forest
/-- **Prop B.1, the general gluing** (p. 126, "fiber product … over a product of fields"; Fontana,
Lewis): `Spec(A ×_{k^r} B)` is `Spec A` with its closed points `𝔪ⱼ` replaced by the points `𝔫ⱼ` of
`Spec B`: `Q ≤ q ⟺ ∃ j, Q ⊆ 𝔪ⱼ ∧ 𝔫ⱼ ⊆ q`. -/
@[nolint defsWithUnderscore]
alias prop_B_1_glue := Lewis.glue
/-- **Prop B.1 for a residual block**: the fork poset of a residual block (one layer below the two
maximal layers) is a prime spectrum, by two gluings over fields on a semilocal fan. -/
alias prop_B_1_resblock := Lewis.realizable_resblock
/-- **Prop B.1 for an inception module**: its fork poset is a prime spectrum (gluing along two
points). -/
alias prop_B_1_inception := Lewis.realizable_inception
/-- **Prop B.1** (pp. 125–126; Lewis 1973, Hochster 1969): every finite poset, in particular the
poset of any DNN (Thm 1.2), is the prime spectrum of a commutative ring. Built by adding minimal
elements one at a time, each step a fibre product over a product of fields with a semilocal fan. -/
alias prop_B_1 := Lewis.realizable_finite
/-- **Prop B.1, topological form as stated** (p. 126): the sober (Alexandrov) space of a finite
poset, in particular of a DNN, is homeomorphic to the Zariski spectrum of a commutative ring. -/
alias prop_B_1_top := Lewis.prop_B_1_top
/-- **Lemma 2.3 in full**: along a fibration, `F^★_α` preserves `⇒` on the subobjects of every
presheaf (open). -/
alias lemma_2_3_formulas := StackLogic.subPullback_himp
/-- Lemma 2.3: along a fibration, `p^*` on subterminal objects preserves `⇒` (open). -/
alias lemma_2_3 := Fibrations.lemma_2_3
/-- Lemma 2.3: Frobenius reciprocity for a fibration. -/
alias lemma_2_3_frobenius := Fibrations.frobenius_sieves
/-- Lemma 2.3: the fibration hypothesis is needed. -/
alias lemma_2_3_needs_fibration := Fibrations.lemma_2_3_needs_fibration
/-- Prop 2.2: open (Frobenius) ⟺ `f^*` preserves `⇒` (Joyal–Tierney). -/
alias prop_2_2_open_iff := Fibrations.open_iff_frobenius
/-- Prop 2.2 (i): an open `f^*` commutes with `∧`, `⇒`, `¬`. -/
alias prop_2_2 := Fibrations.prop_2_2
/-- Prop 2.3: left fibrations are fibrations in the fibres. -/
alias prop_2_3 := Fibrations.prop_2_3
/-- Prop 2.3 (dual): right cofibrations are cofibrations in the fibres. -/
alias prop_2_3_dual := Fibrations.prop_2_3_dual
/-- Thm 2.3 (Σ part): Grothendieck fibrations compose, so `Σ_f` preserves geometric fibrations. -/
alias thm_2_3_sigma := Fibrations.isFibered_comp
/-- Thm 2.3 (Π part): a fibration lifts factorizations (Giraud–Conduché condition, existence). -/
alias thm_2_3_pi_lift := Fibrations.lift_factorization
/-- Thm 2.3 (Π part): the lifts of a factorization form a connected category (Conduché functor). -/
alias thm_2_3_pi_connected := Fibrations.lift_factorization_connected
/-- Thm 2.3, groupoid model: between groupoids the fibrations are the isofibrations (= Mathlib's
prefibrations). -/
alias thm_2_3_isofibration := GroupoidModel.isIsofibration_iff_isPreFibered
/-- Thm 2.3, `Σ`, groupoid model: isofibrations compose. -/
alias thm_2_3_sigma_grpd := GroupoidModel.IsIsofibration.comp
/-- Thm 2.3, substitution: the pullback of an isofibration is an isofibration. -/
alias thm_2_3_substitution := GroupoidModel.IsIsofibration.pullback
/-- Thm 2.3, substitution: the strict pullback of groupoids is a pullback (uniqueness of the lift).
-/
alias thm_2_3_pullback := GroupoidModel.pbLift_unique
/-- Thm 2.3, identity types (p. 42): `Id_A ∘ r = Δ` for the path groupoid. -/
alias thm_2_3_id_refl := GroupoidModel.endpoints_refl
/-- Thm 2.3, identity types: the endpoints `A^{0↔1} ⥤ A × A` form an isofibration (a type). -/
alias thm_2_3_id_type := GroupoidModel.endpoints_isIsofibration
/-- Thm 2.3, identity types: reflexivity is injective on objects (a cofibration)… -/
alias thm_2_3_id_cofibration := GroupoidModel.refl_injective
/-- … and an equivalence of groupoids (so a trivial cofibration). -/
@[nolint defsWithUnderscore]
alias thm_2_3_id_equiv := GroupoidModel.reflEquiv
/-- Thm 2.3, Arndt–Kapulkin condition (1) for groupoids: trivial cofibrations are stable under
pullback along fibrations. -/
alias thm_2_3_ak1 := GroupoidModel.trivialCofibration_pullback
/-- Thm 2.3, `Π` over the empty context, β-rule: evaluating an abstraction gives the original
functor. -/
alias thm_2_3_pi_beta := GroupoidModel.ev_lam
/-- Thm 2.3, `Π` over the empty context, η-rule: every functor into the sections is an abstraction.
-/
alias thm_2_3_pi_eta := GroupoidModel.lam_ev
/-- Thm 2.3, `Π` over a context: for an isofibration `p`, the dependent product `Π_p q` is a
groupoid (objects: sections over the fibres; morphisms: natural families indexed by all the lifts).
-/
@[nolint defsWithUnderscore]
noncomputable alias thm_2_3_pi_ctx_groupoid := GroupoidModel.instGroupoidPiObj
/-- Thm 2.3, `Π` over a context, the key lemma: the composite does not depend on the factorization.
-/
alias thm_2_3_pi_ctx_fac := GroupoidModel.PiHom.fac_indep
/-- Thm 2.3, `Π` over a context, β-rule (by `rfl`): evaluating an abstraction gives back the
functor. -/
alias thm_2_3_pi_ctx_beta := GroupoidModel.piEv_lam
/-- Thm 2.3, `Π` over a context, η-rule: every functor into `Π_p q` over `B` is an abstraction. With
the β-rule: functors `Z ⥤ Π_p q` over `B` ↔ functors `Z ×_B E ⥤ X` over `E`, the adjunction
`p^★ ⊣ Π_p` (second condition of Arndt–Kapulkin). -/
alias thm_2_3_pi_ctx_eta := GroupoidModel.piLam_ev
/-- Thm 2.3, `Π` over a context, uniqueness: with the β-rule, evaluation is a universal arrow from
the pullback `p^★` to `q`, i.e. `Π_p q` is the value of the right adjoint of `p^★`. -/
alias thm_2_3_pi_ctx_unique := GroupoidModel.piLam_unique
/-- Thm 2.3, `Π` preserves types: if `q` is an isofibration, so is `Π_p q ⥤ B` (transport of
sections along the chosen lifts of `p` and `q`). -/
alias thm_2_3_pi_ctx_type := GroupoidModel.piProj_isIsofibration
/-- Thm 2.3, identity types in context: `Id ∘ r = Δ` for the vertical paths of a type `p : E ⥤ B`,
over `E ×_B E` (by `rfl`). -/
alias thm_2_3_id_ctx_refl := GroupoidModel.vendpoints_vrefl
/-- Thm 2.3, identity types in context: the endpoints `VPath p ⥤ E ×_B E` form an isofibration. -/
alias thm_2_3_id_ctx_type := GroupoidModel.vendpoints_isIsofibration
/-- Thm 2.3, identity types in context: `r` is injective on objects (a cofibration). -/
alias thm_2_3_id_ctx_cofibration := GroupoidModel.vrefl_injective
/-- Thm 2.3, identity types in context: `r` is an equivalence (a trivial cofibration). -/
@[nolint defsWithUnderscore]
noncomputable alias thm_2_3_id_ctx_equiv := GroupoidModel.vreflEquiv
/-- Thm 2.3, the eliminator `J`: for a type `q` over the vertical paths and a term `d` over the
reflexivity paths, `J(d)` is a section of `q`. -/
alias thm_2_3_J := GroupoidModel.vJ_section
/-- Thm 2.3, the computation rule of `J`, strictly: `J(d)(refl e) = d(e)`. -/
alias thm_2_3_J_comp := GroupoidModel.vrefl_vJ
/-- **Thm 2.3 for groupoids, over a point, assembled**: the small groupoids carry the Martin-Löf
structure of Arndt–Kapulkin (types = isofibrations; `Σ`, substitution, condition (1), `Π` with β/η
and preservation of types, identity types with `J`). The lift to the poset of the network is
`thm_2_3_net`. -/
alias thm_2_3_grpd := GroupoidModel.grpdML
/-- Thm 2.3 over the network poset (M6, part 1), `Σ`: over a preorder, types (levelwise
isofibrations of presheaves of groupoids) compose. -/
alias thm_2_3_net_sigma := GroupoidModel.IsDType.comp
/-- Thm 2.3 over the network poset, substitution: the levelwise strict pullback of a type is a type.
-/
alias thm_2_3_net_subst := GroupoidModel.IsDType.pullback
/-- Thm 2.3 over the network poset: the levelwise strict pullback is the pullback of diagrams
(uniqueness; existence is `pbDiagLift`, with both projections by `rfl`). -/
alias thm_2_3_net_pullback := GroupoidModel.pbDiagLift_unique
/-- Thm 2.3 over the network poset, identity types: natural reflexivity followed by the endpoints is
the diagonal (`Id ∘ r = Δ` between diagrams). -/
alias thm_2_3_net_id_refl := GroupoidModel.vreflDiag_vendpointsDiag
/-- Thm 2.3 over the network poset: the identity type (diagram of vertical paths) is a type. -/
alias thm_2_3_net_id_type := GroupoidModel.vendpointsDiag_isDType
/-- Thm 2.3 over the network poset: reflexivity is levelwise a trivial cofibration. -/
alias thm_2_3_net_id_triv := GroupoidModel.vrefl_trivial
/-- Thm 2.3 over the network poset, `Π` (M6 part 2): `(Π_p q)(x)`, the compatible families of
sections over the fibres at every `y ≤ x`, is a groupoid. -/
@[nolint defsWithUnderscore]
noncomputable alias thm_2_3_net_pi_groupoid := GroupoidModel.instGroupoidDPiObj
/-- Thm 2.3 over the network poset, `Π`, β-rule: evaluating an abstraction gives back the functor.
-/
alias thm_2_3_net_pi_beta := GroupoidModel.dpiEv_lam
/-- Thm 2.3 over the network poset, `Π`, η-rule: every map into `Π_p q` is an abstraction. -/
alias thm_2_3_net_pi_eta := GroupoidModel.dpiLam_ev
/-- Thm 2.3 over the network poset, `Π`, uniqueness: with β, evaluation is a universal arrow from
the pullback `p^★` to `q` in diagrams of groupoids over the poset: `Π_p q` is the right adjoint of
`p^★`. -/
alias thm_2_3_net_pi_unique := GroupoidModel.dpiLam_unique
/-- Thm 2.3, `J` from any normal cleavage: a section of a type over the vertical paths. -/
alias thm_2_3_J_cleavage := GroupoidModel.vJC_section
/-- Thm 2.3, computation rule of `J` from any normal cleavage, strictly: `J(d) ∘ r = d`. -/
alias thm_2_3_J_cleavage_comp := GroupoidModel.vrefl_vJC
/-- Thm 2.3 over the network poset, `J` (M6 part 3): for a split type over the identity type, a
natural section of it. -/
alias thm_2_3_net_J := GroupoidModel.dvJ_section
/-- Thm 2.3 over the network poset, computation rule of `J`, strictly: `J(d) ∘ r = d`. -/
alias thm_2_3_net_J_comp := GroupoidModel.vreflDiag_dvJ
/-- Thm 2.3 over the network poset, `Π` preserves types (M6 part 3): for split `p` and `q`, the
transport of families of sections along the cleavages makes `Π_p q ⟶ B` split, hence a type. -/
alias thm_2_3_net_pi_type := GroupoidModel.dpiProj_isDType
/-- **Thm 2.3 over the poset of a network** (model: diagrams of groupoids, types = split types): the
Martin-Löf structure of Arndt–Kapulkin — identities, `Σ`, substitution, condition (1), `Π` (a type
again, with β/η/universality), identity types (a type, `r` a trivial cofibration) and `J` with
strict computation. Limits: diagrams of groupoids instead of `Cat^C` (between groupoids the
geometric fibrations are the isofibrations); types are split (levelwise normal cleavages commuting
with restriction), which on a well-founded poset include all Reedy fibrations
(`thm_2_3_net_reedy_split`); the syntax and its interpretation [AK11, Thm 26] are not formalized. -/
alias thm_2_3_net := GroupoidModel.netML
/-- Thm 2.3 over the network: on a well-founded poset, every Reedy fibration of diagrams of
groupoids (levelwise isofibration whose matching maps lift, `IsDReedy`) is split, by well-founded
recursion. -/
@[nolint defsWithUnderscore]
noncomputable alias thm_2_3_net_reedy_split := GroupoidModel.reedySplit
/-- Thm 2.3 over the network: the lifts chosen for a Reedy type restrict to the lifts chosen below.
-/
alias thm_2_3_net_reedy_compat := GroupoidModel.reedy_compat
/-- Thm 2.3 over the network: `Π` of Reedy types is a type. -/
alias thm_2_3_net_reedy_pi := GroupoidModel.reedy_pi_type
/-- Thm 2.3 over the network: `J` for Reedy types, with strict computation rule. -/
alias thm_2_3_net_reedy_J := GroupoidModel.reedy_J
/-- Thm 2.2 (`M = Set`): on a finite poset, fibrant ⟺ every matching map `F(x) → lim_{y<x} F(y)` is
onto. -/
alias thm_2_2 := Reedy.thm_2_2
/-- Erratum, Prop 2.1: (2.12) for the trivial stack over `0 → 1` (constant `{⊤,⊥}`) is not the
classifier. -/
alias prop_2_1_false := Classifier.prop_2_1_false'
/-- Prop 2.1, corrected: the classifier of `(∇F)^∧` is the presheaf of sieves of the total category.
This is Mathlib's `Presheaf.classifier` applied to the total category; the content of the entry is
the identification. -/
@[nolint defsWithUnderscore]
alias prop_2_1_corrected := Classifier.prop_2_1_corrected
/-- Thm 2.2 on the Shadoks `0 < 1`: exactly the condition of Lemma 2.5. -/
alias thm_2_2_shadoks := Reedy.thm_2_2_shadoks
/-- Thm 2.2, local form on tree-like (DNN) posets: fibrant ⟺ `F(x) → ∏_{lower covers} F(c)` onto. -/
alias thm_2_2_tree := Reedy.thm_2_2_tree
/-- Corollary of Thm 2.2 (p. 40), **any model category `M`**, DNN (tree-like) poset: `F` fibrant in
the injective structure ⟺ every `F(x) → ∏_{lower covers} F(c)` is a fibration (multi-fibration). -/
alias thm_2_2_cor := ReedyModel.thm_2_2_cor
/-- Thm 2.2, Reedy form for any model category: fibrant ⟺ every matching map `F(x) → lim_{y<x} F(y)`
is a fibration. -/
alias thm_2_2_matching := ReedyModel.fibrant_iff_matching
/-- Thm 2.2, Reedy form for any class `J` containing identities (cone form, the paper's induction).
-/
alias thm_2_2_reedy := ReedyModel.reedy
/-- Erratum, Thm 2.2 (relative, ⇒): `id_∅` is a fibration but `∅` violates the paper's local
conditions. -/
alias thm_2_2_relative_necessity_false := Reedy.thm_2_2_relative_necessity_false
/-- Erratum, Thm 2.2 (relative, ⇐): `F` fibrant and every `φ_x` onto, yet `φ` is not a fibration. -/
alias thm_2_2_relative_sufficiency_false := Reedy.thm_2_2_relative_sufficiency_false
/-- App. A: Ω-sets (18)–(24) for a complete Heyting algebra `Ω` form a category; this entry is the
associativity of composition (identities: `OmegaSet.Hom.id_comp`, `OmegaSet.Hom.comp_id`). -/
alias app_A_category := OmegaSet.Hom.assoc
/-- Prop A.1: a morphism of Ω-sets gives by composition a natural transformation `X_Ω → Y_Ω`. -/
alias prop_A_1 := OmegaSet.propA1
/-- Prop A.2 (first half): `X_Ω` is a sheaf for the canonical topology of `Ω` (covers by joins). -/
alias prop_A_2_sheaf := OmegaSet.presheaf_isSheaf
/-- Prop A.2: sections of `X_Ω` over `U` are the open coverings (28) of `U`. -/
@[nolint defsWithUnderscore]
alias prop_A_2_sections := OmegaSet.secEquiv
/-- **Prop A.2** (Fourman–Scott): `X ↦ X_Ω` is an equivalence of categories `Set_Ω ≃ Sh(Ω)`. -/
alias prop_A_2 := OmegaSet.propA2
/-- Erratum, Prop C.2 (reading `E = E_G`): `ℤ/2-Set ≄ Set`, so `E` is not `Sh(Ω_K, J_K)`. -/
alias prop_C_2_false := Invariance.propC2_false
/-- Lemma D.1: the Heyting implication on chains. -/
alias lemma_D_1 := Chains.lemma_D1
/-- Lemma D.2: `ψ_δ` is strictly increasing. -/
alias lemma_D_2 := Chains.lemma_D2
/-- Erratum, Prop D.1: `ψ_δ` is not concave. -/
alias prop_D_1_false := Chains.propD1_false
/-- Lemma 1.1, eq. (1.10): backpropagation is a sum over paths of products of Jacobians. -/
alias lemma_1_1 := Γ.lemma_1_1
/-- Eq. (1.3): `dF = F★ dξₙ`. -/
alias eq_1_3 := Γ.backprop
/-- Thm 1.1 (reading: frozen singleton): the backpropagation step is a natural endomorphism of `W`.
-/
alias thm_1_1 := Γ.thm_1_1
/-- Thm 1.1: locality — the frozen Jacobian along a path from `a` reads only the weights downstream
of `a`. -/
alias thm_1_1_locality := Γ.jacξ_congr
/-- Thm 1.1: at the true functioning, the frozen gradient is the derivative of Lemma 1.1. -/
alias thm_1_1_gradient := Γ.dF_eq
/-- §4.4: one or three real roots, three iff `4u³ + 27v² < 0`, two on the discriminant. -/
alias cusp_roots := Cusp.ncard_roots
/-- §4.4: "for u > 0 … it is monotonic" (exactly `u ≥ 0`). -/
alias cusp_monotone := Cusp.strictMono_iff
/-- §4.4: "for u = 0 the critical points collide". -/
alias cusp_critical := Cusp.ncard_crit
/-- §4.4: "for u < 0 a unique stable minimum and a unique saddle point": a local minimum at
`√(-u/3)` and a local maximum at `-√(-u/3)`; uniqueness is `cusp_critical` (exactly two critical
points). -/
alias cusp_bistable := Cusp.bistable
/-- §4.4: "the set of inversions has a finite number of solutions, less than 3^m". -/
alias cusp_inversions := Cusp.inversions
/-- … and `3^m` is attained. -/
alias cusp_inversions_sharp := Cusp.inversions_sharp
/-- Thm 4.1, (4.27) for cubic deformations: every cubic deformation of `z³` is in the cusp family
(Tschirnhaus). -/
alias thm_4_1_unfolding := Cusp.thm_4_1_unfolding
/-- Thm 4.1: each neuron is stable where `u` keeps its sign (critical structure locally constant).
-/
alias thm_4_1_stable := Cusp.thm_4_1_stable
/-- Thm 4.1 (context): the one-variable function `z³ + uz` at `u = 0` is degenerate (not Morse); its
unfolding is the stable cusp family (`thm_4_1_unfolding`). The paper's claim that the *layer* map is
not stable is not formalized. -/
alias thm_4_1_unstable := Cusp.thm_4_1_unstable
/-- Thm 4.1 (Whitney, p. 104): the cusp map has folds along `u = -3z²` and a single cusp at the
origin. -/
alias thm_4_1_whitney := Cusp.whitney_cusp
/-- §4.4: `B₃ = ⟨σ₁, σ₂ | σ₁σ₂σ₁ = σ₂σ₁σ₂⟩`. -/
alias braid_relation := Braid.braid
/-- §4.4: `c = (σ₁σ₂)³` is central. -/
alias braid_center := Braid.c_central
/-- §4.4: `c ≠ 1`. -/
alias braid_center_ne_one := Braid.c_ne_one
/-- §4.4 (corrected): `B₃ ≅ ⟨a, b | a² = b³⟩`, `a = σ₁σ₂σ₁`, `b = σ₁σ₂`. -/
@[nolint defsWithUnderscore]
alias braid_ab := Braid.b3Equiv
/-- Erratum, §4.4: "`B₃/C` is generated by `a, b` with `a² = b³`". -/
alias braid_quotient_false := Braid.erratum
/-- §4.4: the quotient `𝔖₃`. -/
alias braid_S3 := Braid.toPerm_surjective
/-- §4.4: the quotient `SL₂(ℤ)` (`c ↦ -1`). -/
alias braid_SL2 := Braid.toSL_surjective
/-- §4.4: "`c` generates the centre of `B₃`": `Z(B₃) = ⟨c⟩` (ping-pong on `ℍ`). -/
alias braid_center_eq := Braid.center_eq
/-- §4.4: "the quotient by `a²` is `PSL₂(ℤ)`": `B₃/⟨c⟩ ≅ ℤ/2 * ℤ/3`. -/
@[nolint defsWithUnderscore]
alias braid_PSL2 := Braid.quotientC
/-- §4.4: `ker (B₃ → SL₂(ℤ)) = ⟨a⁴⟩`. -/
alias braid_ker_SL2 := Braid.ker_toSL
/-- §4.4: "the quotient by `a⁴` is `SL₂(ℤ)`". -/
@[nolint defsWithUnderscore]
alias braid_quotient_SL2 := Braid.quotientCSq
/-- Prop E.3: `A ↦ A ⊸ P` is a tensorial negation — (63) as an adjunction (`¬ ⊣ ¬ᵒᵖ` in the paper's
notation). -/
@[nolint defsWithUnderscore]
alias prop_E_3 := Linear.negAdj
/-- Prop E.3: the tensorial axiom (64). -/
@[nolint defsWithUnderscore]
alias prop_E_3_tensorial := Linear.tensorial
/-- Prop E.3: the pole `¬1 ≅ P`. -/
@[nolint defsWithUnderscore]
alias prop_E_3_pole := Linear.pole
/-- Lemma E.1: the strength `¬¬A ⊗ B → ¬¬(A ⊗ B)`. -/
alias lemma_E_1 := Linear.strength
/-- Lemma E.1: the costrength. -/
@[nolint defsWithUnderscore]
alias lemma_E_1_co := Linear.costrength
/-- Lemma E.2: conditioning by `Q` (with `R → R ⊗ Q`) preserves "excludes `R`". -/
alias lemma_E_2 := Linear.lemma_E_2
/-- Erratum, App. E: "`Hom(¬A, B) ≃ Hom(¬B, A)`" fails for `¬ = (− ⊸ 2)` in `Set`. -/
alias app_E_bijection_false := Linear.erratum_E
/-- Erratum, App. E (p. 135), as stated: the adjunction `¬ᵒᵖ ⊣ ¬` does not exist for `− ⊸ 2` on
`Set`. -/
alias app_E_adjunction_false := Linear.erratum_E_adj
/-- Prop E.1: propositions implied by `!Γ` contain `1` and are closed under `⊗`. -/
alias prop_E_1 := Linear.prop_E_1
/-- App. E: `!Γ → Q` gives the action of conditioning by `Q` on theories excluding `!Γ`. -/
@[nolint defsWithUnderscore]
alias prop_E_1_action := Linear.exclusionAction
/-- Prop E.2 (remark): in `Set`, `η_{¬1}` is not an isomorphism for `¬ = − ⊸ 2`. -/
alias prop_E_2_set := Linear.prop_E_2_set
/-- **Prop E.2** in `Set` (Hasegawa's criterion): `¬ = (− → P)` is monoidal iff every `η_{¬A}` is
bijective. -/
alias prop_E_2 := Linear.SetModel.prop_E_2
/-- **Corollary after Prop E.2**: `¬` induces an equivalence `𝒜_η ≌ 𝒜_ηᵒᵖ` (any closed symmetric
monoidal `𝒜`). -/
alias cor_prop_E_2 := Linear.cor_prop_E_2
/-- Lemma 2.4 + (2.30): `λ ⊣ τ'` and `λ ∘ τ' = Id` (surjective `F_α`). -/
alias lemma_2_4 := Propagation.lemma_2_4
/-- Lemma 3.1: `A_{U,ξ,P}` is a presheaf over `~A` for `π^★`. -/
alias lemma_3_1 := Propagation.lemma_3_1
/-- Lemma 3.2 / Prop 3.3: theories excluding `P` form a presheaf over `~A` for `π^★`. -/
alias lemma_3_2 := Propagation.lemma_3_2
/-- Corollary after Lemma 3.2 (p. 52): with (2.30), `Θ` with `π^★` is also a presheaf over `~A′`. -/
alias cor_lemma_3_2 := Propagation.cor_lemma_3_2
/-- Lemma 3.1 over `~A′` (p. 52, under (2.30)), since `~A′ ⊆ ~A` (p. 51). -/
alias lemma_3_1_A' := Propagation.lemma_3_1_A'
/-- Lemma 3.3: copresheaves over `~A'_strict` for `π_★` (needs `π_★⊥ = ⊥`). -/
alias lemma_3_3 := Propagation.lemma_3_3
/-- Lemma 3.3: the hypothesis `π_★⊥ = ⊥` is not implied by the strong standard hypothesis alone. -/
alias lemma_3_3_needs_bot := Propagation.lemma_3_3_needs_bot
/-- Thm 3.1 (p. 55): cosheaf of modules — `φ(π^★(π_★Q ⇒ T')) = φ(Q ⇒ π^★T')`. -/
alias thm_3_1 := Propagation.thm_3_1
/-- (3.16): `(π^★Q').T = π^★[Q'.π_★T]`. -/
alias eq_3_16 := Propagation.eq_3_16
/-- Thm 3.1's identity also holds in the model of Lemma 2.4 (image/preimage), where `λ` is not
Heyting. -/
alias thm_3_1_model := Propagation.thm_3_1_model
/-- Gap: Lemma 3.2 / Prop 3.3 fails in the model of Lemma 2.4 (needs `λ¬ = ¬λ`). -/
alias lemma_3_2_model_false := Propagation.lemma_3_2_model_false
/-- Gap: (3.16) fails in the model of Lemma 2.4 (needs `λ` to preserve `⇒`). -/
alias eq_3_16_model_false := Propagation.eq_3_16_model_false
/-- Lemma 3.2 in the model of Lemma 2.4, crisp criterion: it holds for `P'` iff no state is mixed,
iff `P'` is saturated. -/
alias lemma_3_2_iff_no_mixing := Graded.neg_step_iff
/-- Lemma 3.2, graded (App. A with `Ω = [0,1]`): the defect (mass of samples in mixed states)
vanishes iff Lemma 3.2 holds. -/
alias lemma_3_2_graded := Graded.defect_eq_zero_iff
/-- Lemma 3.2, graded: the truth value `1 − δ/μ` lies in `[0,1]` and equals `1` iff Lemma 3.2 holds.
-/
alias lemma_3_2_graded_truth := Graded.truth_eq_one_iff
/-- Lemma 3.2, graded: `δ(¬P) = δ(P)`. -/
alias lemma_3_2_graded_compl := Graded.defect_compl
/-- Lemma 3.2, graded: subadditivity `δ(P ∪ Q) ≤ δ(P) + δ(Q)`. -/
alias lemma_3_2_graded_union := Graded.defect_union_le
/-- Lemma 3.2, graded, data processing: coarsening the states can only increase the defect. -/
alias lemma_3_2_graded_coarsen := Graded.defect_le_comp
/-- §3 derived, not assumed: for group fibrations (Lemma 2.2) every hypothesis of §3 holds. -/
alias sec_3_standard_groups := Propagation.standard_groups
/-- Thm 3.1 for equivariant layers, with no extra hypothesis. -/
alias thm_3_1_groups := Propagation.thm_3_1_groups
/-- Prop 3.4: a 0-cocycle (function of theories invariant by conditioning) is constant `= φ(¬P)`. -/
alias prop_3_4 := InfoCohomology.prop_3_4
/-- Props 3.5–3.6 in one fibre: the bar complex (3.28) of `A = {Q ≥ P}` with values in `Φ` is
acyclic in degrees `n ≥ 1` (contracting homotopy (3.37), `P` absorbing). That this complex computes
`Extⁿ_A(K, Φ)` is standard (bar resolution) and not formalized. -/
alias prop_3_6 := InfoCohomology.prop_3_6
/-- Props 3.5–3.6, general form: monoid cohomology with a right-absorbing element is acyclic. -/
alias prop_3_6_general := InfoCohomology.acyclic
/-- Erratum (3.30): "`S|⊤ = ⊤`" — in fact `S|⊤ = S`. -/
alias eq_3_30_false := InfoCohomology.eq_3_30_false
/-- Critical remark on §3.5 (local): a single finite conditioning monoid is acyclic (it has an
absorbing element). Globally this needs the absorbing elements to be transported
(`prop_3_6_global`). -/
alias sec_3_5_acyclic_automatic := InfoCohomology.acyclic_of_finite
/-- Lemma 3.4 (3.52): naturality of the monoidal action, `π^★[π_★π^★P₀ ⇒ T'] = π^★P₀ ⇒ π^★T'`. -/
alias lemma_3_4 := Propagation.lemma_3_4
/-- Lemma 3.5 (p. 72): naturality of the operations under `π^★π_★ = Id` — the identity
`(π^★Y).T = π^★[Y.π_★T]`. -/
alias lemma_3_5 := Propagation.eq_3_16
/-- Lemma 3.6 (3.132), model of (3.139): `Q.H_Q = H_{Q⊗Q} \ H_Q`. -/
alias lemma_3_6 := InfoCohomology.lemma_3_6
/-- Prop 3.7 (3.134), model of (3.139): the non-Abelian Shannon equation. In this model it is the
same statement as `prop_3_8`. -/
alias prop_3_7 := InfoCohomology.prop_3_7
/-- Props 3.5–3.6: the contraction (3.37) preserves natural families ((3.29), (3.32)). -/
alias prop_3_6_natural := InfoCohomology.s_natural_push
/-- Props 3.5–3.6: natural cochains over `~A'_strict` form a subcomplex; Thm 3.1 is the
compatibility. -/
alias prop_3_6_subcomplex := InfoCohomology.natural_d
/-- **Props 3.5–3.6 as stated**: natural bar cocycles of degree `n ≥ 1` over the whole `~A'_strict`
are natural coboundaries, i.e. `Extⁿ_{A'}(K, Φ) = 0` computed by the bar complex (that it computes
Ext is not formalized). -/
alias prop_3_6_global := InfoCohomology.prop_3_6_global
/-- **Prop 3.4 as stated** (3.31): `Ext⁰_{A'}(K, Φ) = H⁰(~A'_strict; K) = K^{π₀}`. -/
@[nolint defsWithUnderscore]
alias prop_3_4_global := InfoCohomology.prop_3_4_global
/-- Prop 3.8: `H_Q = F(−|Q) \ F` satisfies the non-Abelian Shannon equation (3.134) (same statement
as `prop_3_7` in the model (3.139)). -/
alias prop_3_8 := InfoCohomology.prop_3_8
/-- Unnumbered proposition after Prop 3.8 (3.141): mutual information
`I₂(Q;Q') = I₂(Q';Q) = H_Q ∩ H_{Q'}`. -/
alias prop_3_141 := InfoCohomology.prop_3_141
/-- The remark on p. 86 (`S ≤ S'` ⇒ `H_Q(S') ↣ H_Q(S)`) fails in the model of Prop 3.8. -/
alias remark_p86_false := InfoCohomology.remark_p86_false
/-- Remark p. 61: two primitives of the same cocycle differ by a cocycle. -/
alias remark_p61 := InfoCohomology.remark_p61
/-- Remark p. 55: theories implying `P` form a cosheaf over `~A'_strict` for `π_★`. -/
alias remark_p55 := Propagation.remark_p55
/-- Remark p. 64: `(π')^★ = π^★ρ^★` along a chain (pushforward of sieves composes). -/
alias remark_p64 := StackLogic.remark_p64
/-- (3.138): Shannon's equation `H_{Q⊗Q'}(S) \ H_Q(S) = H_{Q'}(S|Q)`. -/
alias shannon := InfoCohomology.shannon
/-- §3.1 (p. 45), cat's manifolds: sections of the extension `X^w₊` to `C₊` (layers `B★`, `B`,
`ω_b`, `ω_1`) are exactly the sections of `X^w` whose output satisfies `P_out`. -/
@[nolint defsWithUnderscore]
alias sec_3_1_cat_manifold := Γ.extEquiv
/-- §3.1: with prescribed inputs, `X^w₊` has at most one section ("sections singletons"). -/
alias sec_3_1_singleton := Γ.ext_subsingleton
/-- §3.1: `X^w₊` has a section iff the unique functioning affirms `P` at the output. -/
alias sec_3_1_nonempty_iff := Γ.ext_nonempty_iff
end BB
