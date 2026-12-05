module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornel Pintea, "Convex and quasiconvex
   truncations of nonconvex functions", arXiv:2603.03516 (v1), https://arxiv.org/abs/2603.03516v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2603_03516.Truncations
import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Gradient Injectivity on Strict Convexity-Level Superlevel Sets and Valence Bounds

This module formalizes Section 4 and the general results of Section 5 of Cornel Pintea,
"Convex and quasiconvex truncations of nonconvex functions" (`arXiv:2603.03516v1`),
under standard Lean axioms.

Starting from the Gale--Nikaidô injectivity criterion for differentiable maps with strictly
positive definite Fréchet derivatives on convex subsets of a real inner product space, we prove
that every `C²` function `f` on a real Hilbert space is strictly convex and has injective gradient
on every convex subset of `hessPosSet f`, and in particular globally when `hessPosSet f = Set.univ`.

Using Rockafellar's maximal monotonicity theorem for convex lower semicontinuous subdifferentials
and the convexity of relational inverse fibers of maximally monotone operators, we establish the
main overlevel injectivity theorem (`injOn_gradient_setOf_scl_lt` and
`injOn_gradient_setOf_lt_of_scl_eq_coe`): for any `C²` truncated convex function `f` on a real
Hilbert space satisfying `{x | scl f < (f x : EReal)} ⊆ hessPosSet f`, the gradient `∇ f` is
injective on `{x | scl f < (f x : EReal)}`. Our formulation strictly generalizes Theorem 4.1 of
`arXiv:2603.03516v1` to arbitrary real Hilbert spaces without requiring `scl f` to be attained in
`Set.range f` or to be a regular value of `f`.

We then formalize the consequences when `scl f = hMax f`, failure of gradient injectivity on
`hessPosSet f` in the presence of multiple critical points, monotonicity of `∇ f` on
`{x | scl f ≤ (f x : EReal)}` and its variational inequality against points strictly below
`scl f`, Neumann's map valence `valence` in `ℕ∞`, critical-set lower bounds for gradient valence,
the conditional Section 5 upper bounds on `valence (hessPosSet f) (∇ f)` and
`(hessPosSet f ∩ criticalSet f).encard` in terms of the connected components of
`hessRemainder f = hessPosSet f \ {x | scl f < (f x : EReal)}`, and the Morse local-minimum and
discreteness properties of `criticalSet f ∩ hessPosSet f` in finite dimensions. Finally, we verify
joint hypothesis satisfiability on smooth nonconvex radial quartic benchmarks.

## Main declarations

* `Papers.arxiv_2603_03516.injOn_of_convex_of_fderiv_inner_pos`,
  `Papers.arxiv_2603_03516.strictConvexOn_of_convex_subset_hessPosSet`,
  `Papers.arxiv_2603_03516.injOn_gradient_of_convex_subset_hessPosSet`,
  `Papers.arxiv_2603_03516.strictConvexOn_and_injective_gradient_of_hessPosSet_eq_univ`.
* `Papers.arxiv_2603_03516.isClosed_and_convex_of_isMaximalMonotone`,
  `Papers.arxiv_2603_03516.convex_opInv_of_isMaximalMonotone`,
  `Papers.arxiv_2603_03516.convex_opInv_realSubdifferential`,
  `Papers.arxiv_2603_03516.isMaximalMonotone_realSubdifferential`.
* `Papers.arxiv_2603_03516.injOn_gradient_setOf_lt_of_scl_eq_coe`,
  `Papers.arxiv_2603_03516.injOn_gradient_setOf_scl_lt`,
  `Papers.arxiv_2603_03516.setOf_scl_lt_subset_hessPosSet_of_scl_eq_hMax`,
  `Papers.arxiv_2603_03516.not_injOn_gradient_hessPosSet_of_two_criticalPoints`.
* `Papers.arxiv_2603_03516.gradient_mem_realSubdifferential_truncationAt_scl`,
  `Papers.arxiv_2603_03516.monotoneOn_gradient_setOf_scl_le`,
  `Papers.arxiv_2603_03516.inner_gradient_sub_nonneg_of_lt_scl_le`.
* `Papers.arxiv_2603_03516.valence`,
  `Papers.arxiv_2603_03516.encard_inter_criticalSet_le_valence_gradient`,
  `Papers.arxiv_2603_03516.encard_criticalSet_le_valence_gradient`,
  `Papers.arxiv_2603_03516.not_injective_gradient_of_one_lt_encard_criticalSet`.
* `Papers.arxiv_2603_03516.hessRemainder`,
  `Papers.arxiv_2603_03516.valence_gradient_hessPosSet_le_add_one_of_injOn_components`,
  `Papers.arxiv_2603_03516.subsingleton_criticalSet_in_component_of_injOn`,
  `Papers.arxiv_2603_03516.encard_criticalSet_hessPosSet_le_card_components`,
  `Papers.arxiv_2603_03516.IsStrictLocalMin`,
  `Papers.arxiv_2603_03516.isStrictLocalMin_and_isolated_of_mem_criticalSet_inter_hessPosSet`,
  `Papers.arxiv_2603_03516.discreteTopology_criticalSet_inter_hessPosSet`.
* `Papers.arxiv_2603_03516.radialQuartic`,
  `Papers.arxiv_2603_03516.radialQuartic_nonvacuity_hilbert`,
  `Papers.arxiv_2603_03516.radialQuartic_nonvacuity_plane`,
  `Papers.arxiv_2603_03516.radialQuartic_nonvacuity_line`.

## Source correspondence

* Section 4, Gale--Nikaidô criterion (`eq31.01.2026.1`): `injOn_of_convex_of_fderiv_inner_pos`,
  `strictConvexOn_of_convex_subset_hessPosSet`, `injOn_gradient_of_convex_subset_hessPosSet`.
* Section 4, Remark 4.1: `strictConvexOn_and_injective_gradient_of_hessPosSet_eq_univ`.
* Section 4, Theorem 4.1 (`Th15.01.2026.1`, `eq17.01.2026.1`):
  `isClosed_and_convex_of_isMaximalMonotone`, `convex_opInv_of_isMaximalMonotone`,
  `convex_opInv_realSubdifferential`, `isMaximalMonotone_realSubdifferential`,
  `segment_inter_sublevel_nonempty_of_gradient_eq`, `injOn_gradient_setOf_lt_of_scl_eq_coe`,
  `injOn_gradient_setOf_scl_lt`.
* Section 4, Remark 4.2: `setOf_scl_lt_subset_hessPosSet_of_scl_eq_hMax`,
  `injOn_gradient_setOf_scl_lt_of_scl_eq_hMax`,
  `mem_hessPosSet_and_criticalSet_of_isLocalMin_of_isNondegenerateCriticalPoint`,
  `not_injOn_gradient_hessPosSet_of_two_criticalPoints`.
* Section 4, Remark 4.3: `gradient_mem_realSubdifferential_truncationAt_scl`,
  `monotoneOn_gradient_setOf_scl_le`, `inner_gradient_sub_nonneg_of_lt_scl_le`.
* Section 4, Remark 4.4 (`Rem15.01.2026.1`): `valence`, `valence_def`, `valence_empty`,
  `encard_inter_preimage_le_valence`, `valence_le_one_iff_injOn`, `valence_mono`,
  `encard_inter_criticalSet_le_valence_gradient`, `encard_criticalSet_le_valence_gradient`,
  `not_injective_gradient_of_one_lt_encard_criticalSet`.
* Section 5, conditional valence bounds (`eq15.01.2026.2`): `hessRemainder`,
  `valence_le_card_connectedComponents_of_injOn`,
  `valence_gradient_hessPosSet_le_add_one_of_injOn_components`,
  `subsingleton_criticalSet_in_component_of_injOn`,
  `encard_criticalSet_hessPosSet_le_card_components`,
  `disjoint_setOf_scl_lt_criticalSet_of_nuMax_le_scl`.
* Section 5, Remark 5.1: `hasNondegenerateCriticalPointsOn_hessPosSet`,
  `isStrictLocalMin_and_isolated_of_mem_criticalSet_inter_hessPosSet`,
  `discreteTopology_criticalSet_inter_hessPosSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_03516

open Filter InnerProductSpace Set Topology
open scoped Gradient

/-! ### Gale--Nikaidô injectivity and strict convexity on `hessPosSet` -/

section GaleNikaido

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hasDerivAt_affineSegment (x y : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 - s) • x + s • y) (y - x) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • x) ((0 - 1 : ℝ) • x) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x
  have h2 : HasDerivAt (fun s : ℝ ↦ s • y) ((1 : ℝ) • y) t :=
    (hasDerivAt_id t).smul_const y
  exact (h1.add h2).congr_deriv (by simp [sub_eq_neg_add])

private lemma affineSegment_mem_of_convex {D : Set E} (hD : Convex ℝ D) {x y : E}
    (hx : x ∈ D) (hy : y ∈ D) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) • x + t • y ∈ D :=
  hD hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

/-- **Gale--Nikaidô injectivity criterion** on convex subsets of a real inner product space:
if `D` is convex, `F : E → E` is differentiable at every point of `D`, and
`0 < ⟪fderiv ℝ F x v, v⟫_ℝ` for all `x ∈ D` and nonzero `v : E`, then `F` is injective on `D`. -/
theorem injOn_of_convex_of_fderiv_inner_pos {D : Set E} {F : E → E}
    (hD : Convex ℝ D) (hdiff : ∀ x ∈ D, DifferentiableAt ℝ F x)
    (hpos : ∀ x ∈ D, ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ F x v, v⟫_ℝ) :
    Set.InjOn F D := by
  intro x hx y hy hFxy
  by_contra hne
  let v : E := y - x
  have hv : v ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  let φ : ℝ → ℝ := fun t ↦ ⟪v, F (γ t)⟫_ℝ
  let φ' : ℝ → ℝ := fun t ↦ ⟪fderiv ℝ F (γ t) v, v⟫_ℝ
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hγt : γ t ∈ D := affineSegment_mem_of_convex hD hx hy ht
    have hcomp : HasDerivAt (fun s ↦ F (γ s)) (fderiv ℝ F (γ t) v) t :=
      (hdiff (γ t) hγt).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_affineSegment x y t)
    have hinner := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t hcomp
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm v, φ'] using hinner
  have hcont : ContinuousOn φ (Set.Icc 0 1) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one hcont
    fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht)
  have hc_pos : 0 < φ' c := hpos (γ c)
    (affineSegment_mem_of_convex hD hx hy (Set.Ioo_subset_Icc_self hc)) v hv
  have hφ_eq : φ 1 - φ 0 = 0 := by
    simp [φ, γ, hFxy]
  rw [hφ_eq, zero_div] at hslope
  exact hc_pos.ne' hslope

end GaleNikaido

section HilbertGaleNikaido

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If `f : E → ℝ` is `C²` on a real Hilbert space and `C ⊆ hessPosSet f` is convex, then `f` is
strictly convex on `C`. -/
theorem strictConvexOn_of_convex_subset_hessPosSet {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {C : Set E} (hC : Convex ℝ C) (hsub : C ⊆ hessPosSet f) :
    StrictConvexOn ℝ C f := by
  refine ⟨hC, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  let v : E := y - x
  have hv : v ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  let ψ : ℝ → ℝ := fun t ↦ f (γ t)
  let ψ' : ℝ → ℝ := fun t ↦ ⟪v, ∇ f (γ t)⟫_ℝ
  let ψ'' : ℝ → ℝ := fun t ↦ ⟪TauCeti.hessianOperator f (γ t) v, v⟫_ℝ
  have hψ : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦ by
    have hdf := hasGradientAt_iff_hasFDerivAt.1
      (((hf.contDiffAt (x := γ t)).differentiableAt (by norm_num)).hasGradientAt)
    have hcomp := hdf.comp_hasDerivAt t (hasDerivAt_affineSegment x y t)
    simpa only [Function.comp_def, toDual_apply_apply, real_inner_comm, ψ, ψ'] using hcomp
  have hψ' : ∀ t : ℝ, HasDerivAt ψ' (ψ'' t) t := fun t ↦ by
    have hgrad := (hf.contDiffAt (x := γ t)).hasDerivAt_gradient_comp
      (hasDerivAt_affineSegment x y t)
    have hinner := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t hgrad
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm v, ψ', ψ''] using hinner
  have hb1 : b < 1 := by linarith
  have ha_eq : a = 1 - b := by linarith
  obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope ψ ψ' hb
    (fun t _ ↦ (hψ t).continuousAt.continuousWithinAt) (fun t _ ↦ hψ t)
  obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope ψ ψ' hb1
    (fun t _ ↦ (hψ t).continuousAt.continuousWithinAt) (fun t _ ↦ hψ t)
  have hc₁₂ : c₁ < c₂ := hc₁.2.trans hc₂.1
  obtain ⟨s, hs, hss⟩ := exists_hasDerivAt_eq_slope ψ' ψ'' hc₁₂
    (fun t _ ↦ (hψ' t).continuousAt.continuousWithinAt) (fun t _ ↦ hψ' t)
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(hc₁.1.trans hs.1).le, (hs.2.trans hc₂.2).le⟩
  have hpos_s : 0 < ψ'' s :=
    (mem_hessPosSet_iff.1 (hsub (affineSegment_mem_of_convex hC hx hy hs_mem))) v hv
  have hlt_deriv : ψ' c₁ < ψ' c₂ := by
    have hdiv : 0 < (ψ' c₂ - ψ' c₁) / (c₂ - c₁) := hss ▸ hpos_s
    linarith [(div_pos_iff_of_pos_right (sub_pos.2 hc₁₂)).1 hdiv]
  rw [hs₁, hs₂, sub_zero, ← ha_eq, div_lt_div_iff₀ hb ha] at hlt_deriv
  have hγ0 : ψ 0 = f x := by simp [ψ, γ]
  have hγ1 : ψ 1 = f y := by simp [ψ, γ]
  have hγb : ψ b = f (a • x + b • y) := by simp [ψ, γ, ha_eq]
  rw [hγ0, hγ1, hγb] at hlt_deriv
  have hlin : (a + b) * f (a • x + b • y) < a * f x + b * f y := by nlinarith
  rwa [hab, one_mul] at hlin

/-- If `f : E → ℝ` is `C²` on a real Hilbert space and `C ⊆ hessPosSet f` is convex, then `∇ f` is
injective on `C`. -/
theorem injOn_gradient_of_convex_subset_hessPosSet {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {C : Set E} (hC : Convex ℝ C) (hsub : C ⊆ hessPosSet f) :
    Set.InjOn (∇ f) C := by
  refine injOn_of_convex_of_fderiv_inner_pos hC
    (fun x _ ↦ (hf.contDiffAt (x := x)).hasFDerivAt_gradient.differentiableAt) fun x hx v hv ↦ ?_
  rw [TauCeti.fderiv_gradient]
  exact (mem_hessPosSet_iff.1 (hsub hx)) v hv

/-- If `f : E → ℝ` is `C²` on a real Hilbert space and `hessPosSet f = Set.univ`, then `f` is
strictly convex on `Set.univ` and `∇ f` is globally injective. -/
theorem strictConvexOn_and_injective_gradient_of_hessPosSet_eq_univ {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hH : hessPosSet f = Set.univ) :
    StrictConvexOn ℝ Set.univ f ∧ Function.Injective (∇ f) :=
  ⟨strictConvexOn_of_convex_subset_hessPosSet hf convex_univ hH.symm.subset,
    Set.injOn_univ.1 (injOn_gradient_of_convex_subset_hessPosSet hf convex_univ hH.symm.subset)⟩

end HilbertGaleNikaido

/-! ### Maximal monotonicity of `realSubdifferential` and closed convex fibers -/

section MaximalMonotoneSubdifferential

section InnerProductFibers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every point image `A x` of a maximally monotone operator `A` on a real inner product space is
closed and convex. -/
theorem isClosed_and_convex_of_isMaximalMonotone {A : E → Set E}
    (hA : MonotoneOperator.IsMaximalMonotone A) (x : E) :
    IsClosed (A x) ∧ Convex ℝ (A x) := by
  have hEq : A x = ⋂ (y : E) (v ∈ A y), {u : E | 0 ≤ ⟪x - y, u - v⟫_ℝ} := by
    ext u
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun hu y v hv ↦ hA.isSetMonotone hu hv, fun h ↦ hA.mem_of_monotone h⟩
  rw [hEq]
  refine ⟨isClosed_iInter fun y ↦ isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const
        (continuous_const.inner (continuous_id.sub continuous_const)),
    convex_iInter fun y ↦ convex_iInter fun v ↦ convex_iInter fun _ ↦ ?_⟩
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hu₁ hu₂ ⊢
  have hcomb : (a • u₁ + b • u₂) - v = a • (u₁ - v) + b • (u₂ - v) := by
    calc (a • u₁ + b • u₂) - v = (a • u₁ + b • u₂) - (a + b) • v := by rw [hab, one_smul]
      _ = a • (u₁ - v) + b • (u₂ - v) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_nonneg (mul_nonneg ha hu₁) (mul_nonneg hb hu₂)

/-- Every relational inverse fiber `MonotoneOperator.opInv A u = {x | u ∈ A x}` of a maximally
monotone operator `A` on a real inner product space is closed and convex. -/
theorem convex_opInv_of_isMaximalMonotone {A : E → Set E}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u : E) :
    IsClosed (MonotoneOperator.opInv A u) ∧ Convex ℝ (MonotoneOperator.opInv A u) :=
  isClosed_and_convex_of_isMaximalMonotone hA.opInv u

/-- For any convex function `g : E → ℝ` on a real inner product space, every inverse subdifferential
fiber `MonotoneOperator.opInv (realSubdifferential g) u = {x | u ∈ realSubdifferential g x}` is
convex. -/
theorem convex_opInv_realSubdifferential {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) (u : E) :
    Convex ℝ (MonotoneOperator.opInv (realSubdifferential g) u) := by
  have hepi : Convex ℝ {p : E × ℝ | (g p.1 : EReal) ≤ (p.2 : EReal)} := by
    simpa [EReal.coe_le_coe_iff] using hg.convex_epigraph
  rw [MonotoneOperator.opInv_def]
  simpa only [realSubdifferential_def] using
    TauCeti.convex_setOf_mem_subdifferential (innerₗ E) hepi u

end InnerProductFibers

section HilbertRockafellar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Rockafellar's maximal monotonicity theorem** for real-valued potentials on a real Hilbert
space: if `g : E → ℝ` is convex on `Set.univ` and lower semicontinuous, then `realSubdifferential g`
is maximally monotone. -/
theorem isMaximalMonotone_realSubdifferential {g : E → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_lsc : LowerSemicontinuous g) :
    MonotoneOperator.IsMaximalMonotone (realSubdifferential g) := by
  let φ : E → EReal := fun z ↦ (g z : EReal)
  have hprop : VariationalAnalysis.IsProperPotential φ :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hepi : Convex ℝ {q : E × ℝ | φ q.1 ≤ (q.2 : EReal)} := by
    simpa [φ, EReal.coe_le_coe_iff] using hg_conv.convex_epigraph
  have hlsc : LowerSemicontinuous φ := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    induction y with
    | bot =>
      have hemp : φ ⁻¹' Set.Iic ⊥ = ∅ := by
        ext z; simp [φ]
      rw [hemp]; exact isClosed_empty
    | coe r =>
      have hEq : φ ⁻¹' Set.Iic (r : EReal) = g ⁻¹' Set.Iic r := by
        ext z; simp [φ, EReal.coe_le_coe_iff]
      rw [hEq]; exact hg_lsc.isClosed_preimage r
    | top =>
      have huniv : φ ⁻¹' Set.Iic ⊤ = Set.univ := by
        ext z; simp [φ]
      rw [huniv]; exact isClosed_univ
  rw [funext (realSubdifferential_def g)]
  exact MonotoneOperator.isMaximalMonotone_subdifferential hprop hepi hlsc

end HilbertRockafellar

end MaximalMonotoneSubdifferential

/-! ### Gradient injectivity on `{x | scl f < f x}` -/

section OverlevelGradientInjectivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If `f : E → ℝ` is `C²` with `{x | c < f x} ⊆ hessPosSet f` and two distinct points
`x₁, x₂ : E` satisfy `∇ f x₁ = ∇ f x₂`, then the closed segment between `x₁` and `x₂`
meets the sublevel set `{x | f x ≤ c}`. -/
theorem segment_inter_sublevel_nonempty_of_gradient_eq {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {c : ℝ} (hH : {x : E | c < f x} ⊆ hessPosSet f) {x₁ x₂ : E}
    (hne : x₁ ≠ x₂) (hgrad : ∇ f x₁ = ∇ f x₂) :
    (segment ℝ x₁ x₂ ∩ {x : E | f x ≤ c}).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hseg_sub : segment ℝ x₁ x₂ ⊆ {x : E | c < f x} := fun z hz ↦ by
    by_contra hnot
    have hle : f z ≤ c := not_lt.1 hnot
    exact Set.eq_empty_iff_forall_notMem.1 hemp z ⟨hz, hle⟩
  have hinj := injOn_gradient_of_convex_subset_hessPosSet hf (convex_segment x₁ x₂)
    (hseg_sub.trans hH)
  exact hne (hinj (left_mem_segment ℝ x₁ x₂) (right_mem_segment ℝ x₁ x₂) hgrad)

/-- If `f : E → ℝ` is `C²` on a real Hilbert space, `scl f = (c : EReal)`, and
`{x | c < f x} ⊆ hessPosSet f`, then `∇ f` is injective on `{x | c < f x}`. -/
theorem injOn_gradient_setOf_lt_of_scl_eq_coe {f : E → ℝ} (hf : ContDiff ℝ 2 f) {c : ℝ}
    (hc : scl f = (c : EReal)) (hH : {x : E | c < f x} ⊆ hessPosSet f) :
    Set.InjOn (∇ f) {x : E | c < f x} := by
  let U : Set E := {x : E | c < f x}
  have hU_open : IsOpen U := isOpen_lt continuous_const hf.continuous
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have htrunc_conv : ConvexOn ℝ Set.univ (truncation c f) :=
    convexOn_truncation_of_scl_eq_coe hf.continuous.lowerSemicontinuous hc
  have htrunc_lsc : LowerSemicontinuous (truncation c f) := by
    rw [truncation_def]
    exact (continuous_const.max hf.continuous).lowerSemicontinuous
  have hmax : MonotoneOperator.IsMaximalMonotone (realSubdifferential (truncation c f)) :=
    isMaximalMonotone_realSubdifferential htrunc_conv htrunc_lsc
  intro x₁ hx₁ x₂ hx₂ hgrad
  by_contra hne
  let u : E := ∇ f x₁
  have hx₁_inv : x₁ ∈ MonotoneOperator.opInv (realSubdifferential (truncation c f)) u := by
    rw [MonotoneOperator.mem_opInv_iff, subdifferential_truncation_of_lt hf1 hc hx₁]
    exact rfl
  have hx₂_inv : x₂ ∈ MonotoneOperator.opInv (realSubdifferential (truncation c f)) u := by
    rw [MonotoneOperator.mem_opInv_iff, subdifferential_truncation_of_lt hf1 hc hx₂,
      Set.mem_singleton_iff]
    exact hgrad
  have hconv_inv : Convex ℝ (MonotoneOperator.opInv (realSubdifferential (truncation c f)) u) :=
    (convex_opInv_of_isMaximalMonotone hmax u).2
  obtain ⟨r, hr_pos, hball_sub⟩ := Metric.isOpen_iff.1 hU_open x₁ hx₁
  have hnorm_pos : 0 < ‖x₂ - x₁‖ := norm_sub_pos_iff.2 (Ne.symm hne)
  let s : ℝ := min (1 / 2) (r / (2 * ‖x₂ - x₁‖))
  have hs_pos : 0 < s := lt_min (by norm_num) (by positivity)
  have hs_le_one : s ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let z : E := (1 - s) • x₁ + s • x₂
  have hz_inv : z ∈ MonotoneOperator.opInv (realSubdifferential (truncation c f)) u :=
    hconv_inv hx₁_inv hx₂_inv (sub_nonneg.2 hs_le_one) hs_pos.le (sub_add_cancel 1 s)
  have hz_sub : z - x₁ = s • (x₂ - x₁) := by
    dsimp [z]; rw [sub_smul, one_smul, smul_sub]; abel
  have hz_ball : z ∈ Metric.ball x₁ r := by
    rw [Metric.mem_ball, dist_eq_norm, hz_sub, norm_smul, Real.norm_of_nonneg hs_pos.le]
    have hs_bound : s * ‖x₂ - x₁‖ ≤ (r / (2 * ‖x₂ - x₁‖)) * ‖x₂ - x₁‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm_pos.le
    have hcancel : (r / (2 * ‖x₂ - x₁‖)) * ‖x₂ - x₁‖ = r / 2 := by
      field_simp [hnorm_pos.ne']
    linarith
  have hz_U : c < f z := hball_sub hz_ball
  have hz_grad : ∇ f z = u := by
    have hmem : u ∈ realSubdifferential (truncation c f) z :=
      MonotoneOperator.mem_opInv_iff.1 hz_inv
    rw [subdifferential_truncation_of_lt hf1 hc hz_U, Set.mem_singleton_iff] at hmem
    exact hmem.symm
  have hinj_ball : Set.InjOn (∇ f) (Metric.ball x₁ r) :=
    injOn_gradient_of_convex_subset_hessPosSet hf (convex_ball x₁ r) (hball_sub.trans hH)
  have hzx₁ : z = x₁ := hinj_ball hz_ball (Metric.mem_ball_self hr_pos) hz_grad
  have hzero : s • (x₂ - x₁) = 0 := by rw [← hz_sub, hzx₁, sub_self]
  exact (smul_ne_zero hs_pos.ne' (sub_ne_zero.2 (Ne.symm hne))) hzero

/-- If `f : E → ℝ` is a `C²` truncated convex function on a real Hilbert space such that
`{x | scl f < (f x : EReal)} ⊆ hessPosSet f`, then `∇ f` is injective on
`{x | scl f < (f x : EReal)}`. -/
theorem injOn_gradient_setOf_scl_lt {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (htc : IsTruncatedConvex f) (hH : {x : E | scl f < (f x : EReal)} ⊆ hessPosSet f) :
    Set.InjOn (∇ f) {x : E | scl f < (f x : EReal)} := by
  have htop : scl f ≠ ⊤ := (isTruncatedConvex_iff_scl_lt_top.1 htc).ne
  rcases eq_or_ne (scl f) ⊥ with hbot | hbot
  · have huniv : {x : E | scl f < (f x : EReal)} = Set.univ := by
      ext x; simp [hbot, EReal.bot_lt_coe]
    rw [huniv] at hH ⊢
    exact injOn_gradient_of_convex_subset_hessPosSet hf convex_univ hH
  · lift scl f to ℝ using ⟨htop, hbot⟩ with c hc
    have hEq : {x : E | ((c : ℝ) : EReal) < (f x : EReal)} = {x : E | c < f x} := by
      ext x; simp [EReal.coe_lt_coe_iff]
    rw [hEq] at hH ⊢
    exact injOn_gradient_setOf_lt_of_scl_eq_coe hf hc.symm hH

end OverlevelGradientInjectivity

/-! ### Consequences for `scl f = hMax f`, multiple critical points, and gradient monotonicity -/

section RemarksFourTwoAndFourThree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- When `scl f = hMax f`, the strict `scl f` superlevel set coincides with
`{x | hMax f < (f x : EReal)}` and is contained in `hessPosSet f`. -/
theorem setOf_scl_lt_subset_hessPosSet_of_scl_eq_hMax {f : E → ℝ} (hEq : scl f = hMax f) :
    {x : E | scl f < (f x : EReal)} = {x : E | hMax f < (f x : EReal)} ∧
      {x : E | scl f < (f x : EReal)} ⊆ hessPosSet f := by
  rw [hEq]
  exact ⟨rfl, setOf_hMax_lt_subset_hessPosSet f⟩

/-- If `f` is `C²`, truncated convex, and `scl f = hMax f`, then `∇ f` is injective on
`{x | scl f < (f x : EReal)}`. -/
theorem injOn_gradient_setOf_scl_lt_of_scl_eq_hMax {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (htc : IsTruncatedConvex f) (hEq : scl f = hMax f) :
    Set.InjOn (∇ f) {x : E | scl f < (f x : EReal)} :=
  injOn_gradient_setOf_scl_lt hf htc (setOf_scl_lt_subset_hessPosSet_of_scl_eq_hMax hEq).2

/-- Every nondegenerate local minimum of a `C²` function `f` on a real Hilbert space belongs to
`hessPosSet f ∩ criticalSet f`. -/
theorem mem_hessPosSet_and_criticalSet_of_isLocalMin_of_isNondegenerateCriticalPoint {f : E → ℝ}
    {x : E} (hmin : IsLocalMin f x) (hnd : TauCeti.IsNondegenerateCriticalPoint f x) :
    x ∈ hessPosSet f ∩ criticalSet f := by
  let H : E →L[ℝ] E := TauCeti.hessianOperator f x
  have hsymm : ∀ u w : E, ⟪H u, w⟫_ℝ = ⟪u, H w⟫_ℝ := fun u w ↦
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hnd.contDiffAt.isSelfAdjoint_hessianOperator
      u w
  have hnonneg : ∀ w : E, 0 ≤ ⟪H w, w⟫_ℝ := fun w ↦ by
    let γw : ℝ → E := fun t ↦ x + t • w
    have hγw : ∀ t : ℝ, HasDerivAt γw w t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s • w) ((1 : ℝ) • w) t := (hasDerivAt_id t).smul_const w
      have h2 : HasDerivAt (fun s : ℝ ↦ x + s • w) (0 + (1 : ℝ) • w) t :=
        (hasDerivAt_const t x).add h1
      exact h2.congr_deriv (by simp)
    have h0w : γw 0 = x := by simp [γw]
    have hcont : Continuous γw := continuous_const.add (continuous_id.smul continuous_const)
    have hlim : Tendsto γw (𝓝 0) (𝓝 x) := h0w ▸ hcont.continuousAt.tendsto
    have hmin_w : ∀ᶠ t : ℝ in 𝓝 0, f x ≤ f (γw t) := hlim.eventually hmin
    have hdiff_w : ∀ᶠ t : ℝ in 𝓝 0, DifferentiableAt ℝ f (γw t) := by
      have hc2 : ∀ᶠ y : E in 𝓝 x, ContDiffAt ℝ 2 f y := hnd.contDiffAt.eventually (by simp)
      filter_upwards [hlim.eventually hc2] with t (ht : ContDiffAt ℝ 2 f (γw t))
      exact ht.differentiableAt (by norm_num)
    have h2w : HasDerivAt (fun t : ℝ ↦ ⟪w, ∇ f (γw t)⟫_ℝ) ⟪H w, w⟫_ℝ 0 := by
      have hgrad := (h0w ▸ hnd.contDiffAt).hasDerivAt_gradient_comp (hγw 0)
      have hinner := (innerSL ℝ w).hasFDerivAt.comp_hasDerivAt 0 hgrad
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm w, h0w, H] using hinner
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 (hmin_w.and hdiff_w)
    let tn : ℕ → ℝ := fun n ↦ min (δ / 2) (1 / (n + 1 : ℝ))
    have htn_pos : ∀ n : ℕ, 0 < tn n := fun n ↦ lt_min (by linarith) (by positivity)
    have htn_lt : ∀ n : ℕ, tn n < δ := fun n ↦ (min_le_left _ _).trans_lt (by linarith)
    have hex_c : ∀ n : ℕ, ∃ c ∈ Set.Ioo (0 : ℝ) (tn n), 0 ≤ ⟪w, ∇ f (γw c)⟫_ℝ := fun n ↦ by
      have hd_s : ∀ s ∈ Set.Icc (0 : ℝ) (tn n),
          HasDerivAt (f ∘ γw) ⟪w, ∇ f (γw s)⟫_ℝ s := fun s hs ↦ by
        have hs_dist : dist s 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; exact hs.2.trans_lt (htn_lt n)
        have hdf := hasGradientAt_iff_hasFDerivAt.1 (hδ hs_dist).2.hasGradientAt
        simpa only [Function.comp_def, toDual_apply_apply, real_inner_comm] using
          hdf.comp_hasDerivAt s (hγw s)
      obtain ⟨c, hc, hsc⟩ := exists_hasDerivAt_eq_slope (f ∘ γw) (fun s ↦ ⟪w, ∇ f (γw s)⟫_ℝ)
        (htn_pos n) (fun s hs ↦ (hd_s s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ hd_s s (Set.Ioo_subset_Icc_self hs))
      have htn_dist : dist (tn n) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (htn_pos n).le]; exact htn_lt n
      have hnum : 0 ≤ (f ∘ γw) (tn n) - (f ∘ γw) 0 := by
        simpa [Function.comp_apply, h0w] using sub_nonneg.2 (hδ htn_dist).1
      exact ⟨c, hc, hsc.symm ▸ div_nonneg hnum (by linarith [htn_pos n])⟩
    choose cn hcn_mem hcn_nn using hex_c
    have hcn_tendsto : Tendsto cn atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨squeeze_zero (fun n ↦ (hcn_mem n).1.le)
        (fun n ↦ (hcn_mem n).2.le.trans (min_le_right _ _))
        tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n ↦ (hcn_mem n).1⟩
    have hslope_lim := h2w.tendsto_slope_zero_right.comp hcn_tendsto
    refine ge_of_tendsto' hslope_lim fun n ↦ ?_
    simp only [Function.comp_apply, zero_add, h0w, hnd.gradient_eq_zero, inner_zero_right,
      sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 (hcn_mem n).1.le) (hcn_nn n)
  refine ⟨mem_hessPosSet_iff.2 fun v hv ↦ lt_of_le_of_ne (hnonneg v) fun hzero ↦ hv ?_,
    mem_criticalSet_iff.2 hnd.gradient_eq_zero⟩
  have hHv_zero : H v = 0 := by
    by_contra hHv_ne
    have hHv_pos : 0 < ‖H v‖ ^ 2 := pow_pos (norm_pos_iff.2 hHv_ne) 2
    let t : ℝ := -(⟪H (H v), H v⟫_ℝ + 1) / (2 * ‖H v‖ ^ 2)
    have hquad := hnonneg (H v + t • v)
    have hexp : ⟪H (H v + t • v), H v + t • v⟫_ℝ =
        ⟪H (H v), H v⟫_ℝ + 2 * t * ‖H v‖ ^ 2 + t ^ 2 * ⟪H v, v⟫_ℝ := by
      have h1 : ⟪H (H v), v⟫_ℝ = ‖H v‖ ^ 2 := by
        rw [hsymm (H v) v, real_inner_self_eq_norm_sq]
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
        h1, real_inner_self_eq_norm_sq]
      ring
    rw [hexp, ← hzero, mul_zero, add_zero] at hquad
    have hcancel : 2 * t * ‖H v‖ ^ 2 = -(⟪H (H v), H v⟫_ℝ + 1) := by
      dsimp [t]; field_simp [hHv_pos.ne']
    linarith
  exact hnd.isInvertible_hessianOperator.injective (hHv_zero.trans (map_zero H).symm)

/-- If `hessPosSet f` contains two distinct critical points of `f`, then `∇ f` is not injective on
`hessPosSet f`. -/
theorem not_injOn_gradient_hessPosSet_of_two_criticalPoints {f : E → ℝ} {x₁ x₂ : E}
    (hx₁ : x₁ ∈ hessPosSet f ∩ criticalSet f) (hx₂ : x₂ ∈ hessPosSet f ∩ criticalSet f)
    (hne : x₁ ≠ x₂) : ¬ Set.InjOn (∇ f) (hessPosSet f) :=
  fun hinj ↦ hne (hinj hx₁.1 hx₂.1
    ((mem_criticalSet_iff.1 hx₁.2).trans (mem_criticalSet_iff.1 hx₂.2).symm))

/-- For a `C¹` truncated convex function `f` on a real Hilbert space and any point `x` with
`scl f ≤ (f x : EReal)`, the gradient `∇ f x` belongs to
`realSubdifferential (truncationAt (scl f) f) x`. -/
theorem gradient_mem_realSubdifferential_truncationAt_scl {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (htc : IsTruncatedConvex f) {x : E} (hx : scl f ≤ (f x : EReal)) :
    ∇ f x ∈ realSubdifferential (truncationAt (scl f) f) x := by
  have htop : scl f ≠ ⊤ := (isTruncatedConvex_iff_scl_lt_top.1 htc).ne
  rcases eq_or_ne (scl f) ⊥ with hbot | hbot
  · rw [hbot, truncationAt_bot]
    have hconv : ConvexOn ℝ Set.univ f := by
      simpa [hbot] using convexOn_truncationAt_scl htc hf.continuous.lowerSemicontinuous
    have hepi : Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} := by
      simpa [EReal.coe_le_coe_iff] using hconv.convex_epigraph
    have hdiff : DifferentiableAt ℝ (fun z : E ↦ (f z : EReal).toReal) x := by
      simpa only [EReal.toReal_coe] using (hf.contDiffAt (x := x)).differentiableAt one_ne_zero
    simpa only [realSubdifferential_def, EReal.toReal_coe] using
      TauCeti.gradient_toReal_mem_subdifferential (f := fun z : E ↦ (f z : EReal))
        hepi (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _) hdiff
  · lift scl f to ℝ using ⟨htop, hbot⟩ with c hc
    rw [truncationAt_coe]
    have hcx : c ≤ f x := EReal.coe_le_coe_iff.1 hx
    rcases hcx.lt_or_eq with hlt | heq
    · rw [subdifferential_truncation_of_lt hf hc.symm hlt]
      exact Set.mem_singleton _
    · rw [subdifferential_truncation_of_eq hf hc.symm heq.symm]
      exact ⟨1, ⟨zero_le_one, le_rfl⟩, one_smul ℝ _⟩

/-- For a `C¹` truncated convex function `f` on a real Hilbert space, `∇ f` is monotone on the
non-strict superlevel set `{x | scl f ≤ (f x : EReal)}`. -/
theorem monotoneOn_gradient_setOf_scl_le {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (htc : IsTruncatedConvex f) ⦃x y : E⦄ (hx : scl f ≤ (f x : EReal))
    (hy : scl f ≤ (f y : EReal)) :
    0 ≤ ⟪∇ f x - ∇ f y, x - y⟫_ℝ := by
  have hx_sub := gradient_mem_realSubdifferential_truncationAt_scl hf htc hx
  have hy_sub := gradient_mem_realSubdifferential_truncationAt_scl hf htc hy
  rw [realSubdifferential_def] at hx_sub hy_sub
  rw [real_inner_comm]
  exact MonotoneOperator.isSetMonotone_subdifferential _ hx_sub hy_sub

/-- For a `C¹` truncated convex function `f` on a real Hilbert space, if `scl f ≤ (f x : EReal)`
and `(f y : EReal) < scl f`, then `0 ≤ ⟪∇ f x, x - y⟫_ℝ`. -/
theorem inner_gradient_sub_nonneg_of_lt_scl_le {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (htc : IsTruncatedConvex f) {x y : E} (hx : scl f ≤ (f x : EReal))
    (hy : (f y : EReal) < scl f) :
    0 ≤ ⟪∇ f x, x - y⟫_ℝ := by
  have htop : scl f ≠ ⊤ := (isTruncatedConvex_iff_scl_lt_top.1 htc).ne
  have hbot : scl f ≠ ⊥ := ne_bot_of_gt hy
  have hx_sub := gradient_mem_realSubdifferential_truncationAt_scl hf htc hx
  lift scl f to ℝ using ⟨htop, hbot⟩ with c hc
  rw [truncationAt_coe] at hx_sub
  have hy_lt : f y < c := EReal.coe_lt_coe_iff.1 hy
  have hy_sub : (0 : E) ∈ realSubdifferential (truncation c f) y := by
    rw [subdifferential_truncation_of_gt hf.continuous.continuousAt hy_lt]
    exact Set.mem_singleton 0
  rw [realSubdifferential_def] at hx_sub hy_sub
  have hmono := MonotoneOperator.isSetMonotone_subdifferential _ hx_sub hy_sub
  simpa [sub_zero, real_inner_comm] using hmono

end RemarksFourTwoAndFourThree

/-! ### Map valence, critical-set lower bounds, and Section 5 component bounds -/

section ValenceBasic

variable {α β : Type*}

/-- The valence $\mathrm{Val}_D(F) = \sup_{y \in \beta} \mathrm{card}(D \cap F^{-1}(\{y\}))$ in
`ℕ∞` of a map `F : α → β` restricted to `D : Set α`. -/
noncomputable def valence (D : Set α) (F : α → β) : ℕ∞ :=
  ⨆ y : β, (D ∩ F ⁻¹' {y}).encard

theorem valence_def (D : Set α) (F : α → β) :
    valence D F = ⨆ y : β, (D ∩ F ⁻¹' {y}).encard := (rfl)

@[simp, grind =]
theorem valence_empty (F : α → β) : valence (∅ : Set α) F = 0 := by
  simp [valence_def]

theorem encard_inter_preimage_le_valence (D : Set α) (F : α → β) (y : β) :
    (D ∩ F ⁻¹' {y}).encard ≤ valence D F :=
  le_iSup (fun b : β ↦ (D ∩ F ⁻¹' {b}).encard) y

@[simp, grind =]
theorem valence_le_iff {D : Set α} {F : α → β} {n : ℕ∞} :
    valence D F ≤ n ↔ ∀ y : β, (D ∩ F ⁻¹' {y}).encard ≤ n :=
  iSup_le_iff

theorem valence_mono {D₁ D₂ : Set α} (h : D₁ ⊆ D₂) (F : α → β) :
    valence D₁ F ≤ valence D₂ F :=
  iSup_mono fun _ ↦ Set.encard_le_encard (Set.inter_subset_inter_left _ h)

/-- `valence D F ≤ 1` if and only if `F` is injective on `D`. -/
theorem valence_le_one_iff_injOn {D : Set α} {F : α → β} :
    valence D F ≤ 1 ↔ Set.InjOn F D := by
  rw [valence_le_iff]
  refine ⟨fun h x₁ hx₁ x₂ hx₂ hF ↦ ?_, fun hinj y ↦ ?_⟩
  · have hsub := Set.encard_le_one_iff_subsingleton.1 (h (F x₁))
    exact hsub ⟨hx₁, rfl⟩ ⟨hx₂, hF.symm⟩
  · rw [Set.encard_le_one_iff_subsingleton]
    exact fun x₁ hx₁ x₂ hx₂ ↦ hinj hx₁.1 hx₂.1 (hx₁.2.trans hx₂.2.symm)

/-- Global valence is at most `1` if and only if `F` is injective. -/
theorem valence_univ_le_one_iff_injective {F : α → β} :
    valence Set.univ F ≤ 1 ↔ Function.Injective F := by
  rw [valence_le_one_iff_injOn, Set.injOn_univ]

/-- Subadditivity of map valence over binary set unions. -/
theorem valence_union_le (D₁ D₂ : Set α) (F : α → β) :
    valence (D₁ ∪ D₂) F ≤ valence D₁ F + valence D₂ F := by
  rw [valence_le_iff]
  intro y
  rw [Set.union_inter_distrib_right]
  exact (Set.encard_union_le _ _).trans
    (add_le_add (encard_inter_preimage_le_valence D₁ F y)
      (encard_inter_preimage_le_valence D₂ F y))

/-- If `F` is injective on each connected component of the subspace `↥S`, then `valence S F` is
bounded above by the number of connected components `ENat.card (ConnectedComponents ↥S)`. -/
theorem valence_le_card_connectedComponents_of_injOn [TopologicalSpace α] {S : Set α} {F : α → β}
    (hcomp : ∀ c : ConnectedComponents ↥S,
      Set.InjOn (fun z : ↥S ↦ F z.1) (ConnectedComponents.mk ⁻¹' {c})) :
    valence S F ≤ ENat.card (ConnectedComponents ↥S) := by
  rw [valence_le_iff]
  intro y
  rw [← ENat.card_coe_set_eq]
  refine ENat.card_le_card_of_injective
    (f := fun z : ↥(S ∩ F ⁻¹' {y}) ↦ ConnectedComponents.mk (⟨z.1, z.2.1⟩ : ↥S)) ?_
  intro z₁ z₂ heq
  let c : ConnectedComponents ↥S := ConnectedComponents.mk (⟨z₁.1, z₁.2.1⟩ : ↥S)
  have hz₁ : (⟨z₁.1, z₁.2.1⟩ : ↥S) ∈ ConnectedComponents.mk ⁻¹' {c} := rfl
  have hz₂ : (⟨z₂.1, z₂.2.1⟩ : ↥S) ∈ ConnectedComponents.mk ⁻¹' {c} := heq.symm
  have hF : F z₁.1 = F z₂.1 := z₁.2.2.trans z₂.2.2.symm
  have hsub_eq := hcomp c hz₁ hz₂ hF
  have hval : (⟨z₁.1, z₁.2.1⟩ : ↥S).1 = (⟨z₂.1, z₂.2.1⟩ : ↥S).1 := congrArg Subtype.val hsub_eq
  exact Subtype.ext hval

end ValenceBasic

section GradientValenceAndComponents

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On any subset `D ⊆ E`, the cardinality of `D ∩ criticalSet f` is bounded above by the valence
`valence D (∇ f)`. -/
theorem encard_inter_criticalSet_le_valence_gradient (D : Set E) (f : E → ℝ) :
    (D ∩ criticalSet f).encard ≤ valence D (∇ f) := by
  rw [criticalSet_def]
  exact encard_inter_preimage_le_valence D (∇ f) 0

/-- The cardinality of `criticalSet f` is bounded above by the global valence of `∇ f`. -/
theorem encard_criticalSet_le_valence_gradient (f : E → ℝ) :
    (criticalSet f).encard ≤ valence Set.univ (∇ f) := by
  simpa using encard_inter_criticalSet_le_valence_gradient Set.univ f

/-- If `D ∩ criticalSet f` has cardinality strictly greater than `1`, then `∇ f` is not injective
on `D`. -/
theorem not_injOn_gradient_of_one_lt_encard_inter_criticalSet {D : Set E} {f : E → ℝ}
    (hcard : 1 < (D ∩ criticalSet f).encard) : ¬ Set.InjOn (∇ f) D := by
  rw [← valence_le_one_iff_injOn, not_le]
  exact hcard.trans_le (encard_inter_criticalSet_le_valence_gradient D f)

/-- If `criticalSet f` has cardinality strictly greater than `1`, then `∇ f` is not globally
injective. -/
theorem not_injective_gradient_of_one_lt_encard_criticalSet {f : E → ℝ}
    (hcard : 1 < (criticalSet f).encard) : ¬ Function.Injective (∇ f) := by
  rw [← valence_univ_le_one_iff_injective, not_le]
  exact hcard.trans_le (encard_criticalSet_le_valence_gradient f)

/-- The remainder region `hessPosSet f \ {x | scl f < (f x : EReal)}` of `hessPosSet f` outside
the strict `scl f` superlevel set. -/
def hessRemainder (f : E → ℝ) : Set E :=
  hessPosSet f \ {x : E | scl f < (f x : EReal)}

theorem hessRemainder_def (f : E → ℝ) :
    hessRemainder f = hessPosSet f \ {x : E | scl f < (f x : EReal)} := (rfl)

@[simp, grind =]
theorem mem_hessRemainder_iff {f : E → ℝ} {x : E} :
    x ∈ hessRemainder f ↔ x ∈ hessPosSet f ∧ ¬ scl f < (f x : EReal) := Iff.rfl

/-- Each connected component of a subspace `↥S` on which `∇ f` is injective contains at most one
critical point of `f`. -/
theorem subsingleton_criticalSet_in_component_of_injOn {S : Set E} {f : E → ℝ}
    {c : ConnectedComponents ↥S}
    (hinj : Set.InjOn (fun z : ↥S ↦ ∇ f z.1) (ConnectedComponents.mk ⁻¹' {c})) :
    {z : ↥S | z ∈ ConnectedComponents.mk ⁻¹' {c} ∧ z.1 ∈ criticalSet f}.Subsingleton :=
  fun _ hz₁ _ hz₂ ↦
    hinj hz₁.1 hz₂.1 ((mem_criticalSet_iff.1 hz₁.2).trans (mem_criticalSet_iff.1 hz₂.2).symm)

/-- Under the hypotheses of `injOn_gradient_setOf_scl_lt`, if `∇ f` is injective on each connected
component of `↥(hessRemainder f)`, then `(hessPosSet f ∩ criticalSet f).encard` is bounded above by
`valence (hessPosSet f) (∇ f)`, which in turn is at most
`ENat.card (ConnectedComponents ↥(hessRemainder f)) + 1`. -/
theorem valence_gradient_hessPosSet_le_add_one_of_injOn_components {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (htc : IsTruncatedConvex f)
    (hH : {x : E | scl f < (f x : EReal)} ⊆ hessPosSet f)
    (hcomp : ∀ c : ConnectedComponents ↥(hessRemainder f),
      Set.InjOn (fun z : ↥(hessRemainder f) ↦ ∇ f z.1) (ConnectedComponents.mk ⁻¹' {c})) :
    (hessPosSet f ∩ criticalSet f).encard ≤ valence (hessPosSet f) (∇ f) ∧
      valence (hessPosSet f) (∇ f) ≤
        ENat.card (ConnectedComponents ↥(hessRemainder f)) + 1 := by
  refine ⟨encard_inter_criticalSet_le_valence_gradient (hessPosSet f) f, ?_⟩
  have hdecomp : hessPosSet f = hessRemainder f ∪ {x : E | scl f < (f x : EReal)} :=
    (Set.sdiff_union_of_subset hH).symm
  calc valence (hessPosSet f) (∇ f)
      = valence (hessRemainder f ∪ {x : E | scl f < (f x : EReal)}) (∇ f) := by rw [hdecomp]
    _ ≤ valence (hessRemainder f) (∇ f) + valence {x : E | scl f < (f x : EReal)} (∇ f) :=
        valence_union_le _ _ _
    _ ≤ ENat.card (ConnectedComponents ↥(hessRemainder f)) + 1 :=
        add_le_add (valence_le_card_connectedComponents_of_injOn hcomp)
          (valence_le_one_iff_injOn.2 (injOn_gradient_setOf_scl_lt hf htc hH))

/-- Whenever `nuMax f ≤ scl f`, the strict superlevel set `{x | scl f < (f x : EReal)}` is disjoint
from `criticalSet f`. -/
theorem disjoint_setOf_scl_lt_criticalSet_of_nuMax_le_scl {f : E → ℝ} (hnu : nuMax f ≤ scl f) :
    Disjoint {x : E | scl f < (f x : EReal)} (criticalSet f) :=
  Set.disjoint_left.2 fun _ hx hcrit ↦ hx.not_ge ((coe_le_nuMax_of_mem_criticalSet hcrit).trans hnu)

/-- If `{x | scl f < (f x : EReal)}` is disjoint from `criticalSet f` and `∇ f` is injective on
each connected component of `↥(hessRemainder f)`, then `(hessPosSet f ∩ criticalSet f).encard` is
at most `ENat.card (ConnectedComponents ↥(hessRemainder f))`. -/
theorem encard_criticalSet_hessPosSet_le_card_components {f : E → ℝ}
    (hdisj : Disjoint {x : E | scl f < (f x : EReal)} (criticalSet f))
    (hcomp : ∀ c : ConnectedComponents ↥(hessRemainder f),
      Set.InjOn (fun z : ↥(hessRemainder f) ↦ ∇ f z.1) (ConnectedComponents.mk ⁻¹' {c})) :
    (hessPosSet f ∩ criticalSet f).encard ≤
      ENat.card (ConnectedComponents ↥(hessRemainder f)) := by
  have hEq : hessPosSet f ∩ criticalSet f = hessRemainder f ∩ criticalSet f := by
    ext x
    simp only [Set.mem_inter_iff, mem_hessRemainder_iff]
    exact ⟨fun ⟨hxH, hxc⟩ ↦ ⟨⟨hxH, Set.disjoint_right.1 hdisj hxc⟩, hxc⟩,
      fun ⟨⟨hxH, _⟩, hxc⟩ ↦ ⟨hxH, hxc⟩⟩
  rw [hEq]
  exact (encard_inter_criticalSet_le_valence_gradient (hessRemainder f) f).trans
    (valence_le_card_connectedComponents_of_injOn hcomp)

end GradientValenceAndComponents

/-! ### Finite-dimensional Morse local minima and discreteness on `hessPosSet` -/

section StrictLocalMinDefs

/-- `f` has a strict local minimum at `x` when `f x < f y` for all `y ≠ x` in a neighborhood of
`x`. -/
def IsStrictLocalMin {α β : Type*} [TopologicalSpace α] [LT β] (f : α → β) (x : α) : Prop :=
  ∀ᶠ y in 𝓝[≠] x, f x < f y

theorem isStrictLocalMin_def {α β : Type*} [TopologicalSpace α] [LT β] (f : α → β) (x : α) :
    IsStrictLocalMin f x ↔ ∀ᶠ y in 𝓝[≠] x, f x < f y := Iff.rfl

@[simp, grind =]
theorem isStrictLocalMin_iff {α β : Type*} [TopologicalSpace α] [LT β] {f : α → β} {x : α} :
    IsStrictLocalMin f x ↔ ∀ᶠ y in 𝓝 x, y ≠ x → f x < f y :=
  eventually_nhdsWithin_iff

/-- Every strict local minimum is a local minimum (`IsLocalMin`). -/
theorem IsStrictLocalMin.isLocalMin {α β : Type*} [TopologicalSpace α] [Preorder β]
    {f : α → β} {x : α} (h : IsStrictLocalMin f x) : IsLocalMin f x := by
  filter_upwards [isStrictLocalMin_iff.1 h] with y hy
  exact (eq_or_ne y x).elim (fun hyeq ↦ by rw [hyeq]) fun hyne ↦ (hy hyne).le

end StrictLocalMinDefs

section FiniteDimensionalMorse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real Hilbert space, every `C²` function `f` has nondegenerate critical
points throughout `hessPosSet f`. -/
theorem hasNondegenerateCriticalPointsOn_hessPosSet {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    TauCeti.HasNondegenerateCriticalPointsOn f (hessPosSet f) := by
  rw [TauCeti.hasNondegenerateCriticalPointsOn_iff]
  intro x hx hcrit
  rw [TauCeti.isNondegenerateCriticalPoint_iff_separatingLeft]
  refine ⟨hf.contDiffAt, hcrit, fun v hv ↦ ?_⟩
  by_contra hv0
  have hpos := (mem_hessPosSet_iff.1 hx) v hv0
  rw [TauCeti.inner_hessianOperator_left] at hpos
  exact hpos.ne' (hv v)

/-- On a finite-dimensional real Hilbert space, every critical point
`x ∈ criticalSet f ∩ hessPosSet f` of a `C²` function `f` is a strict local minimum and an isolated
critical point inside an open ball contained in `hessPosSet f`. -/
theorem isStrictLocalMin_and_isolated_of_mem_criticalSet_inter_hessPosSet {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) {x : E} (hx : x ∈ criticalSet f ∩ hessPosSet f) :
    IsStrictLocalMin f x ∧
      ∃ δ > 0, Metric.ball x δ ⊆ hessPosSet f ∧ Metric.ball x δ ∩ criticalSet f = {x} := by
  have hx_crit : ∇ f x = 0 := mem_criticalSet_iff.1 hx.1
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.1 (isOpen_hessPosSet hf) x hx.2
  have hinj_ball : Set.InjOn (∇ f) (Metric.ball x δ) :=
    injOn_gradient_of_convex_subset_hessPosSet hf (convex_ball x δ) hball_sub
  have hiso : Metric.ball x δ ∩ criticalSet f = {x} := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, mem_criticalSet_iff]
    refine ⟨fun ⟨hy_ball, hy_crit⟩ ↦
      hinj_ball hy_ball (Metric.mem_ball_self hδ_pos) (hy_crit.trans hx_crit.symm),
      fun hyx ↦ by subst hyx; exact ⟨Metric.mem_ball_self hδ_pos, hx_crit⟩⟩
  have hstrict_ball : ∀ y ∈ Metric.ball x δ, y ≠ x → f x < f y := fun y hy_ball hyx ↦ by
    let v : E := y - x
    have hv : v ≠ 0 := sub_ne_zero.2 hyx
    let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
    let ψ : ℝ → ℝ := fun t ↦ f (γ t)
    let ψ' : ℝ → ℝ := fun t ↦ ⟪v, ∇ f (γ t)⟫_ℝ
    let ψ'' : ℝ → ℝ := fun t ↦ ⟪TauCeti.hessianOperator f (γ t) v, v⟫_ℝ
    have hψ : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦ by
      have hdf := hasGradientAt_iff_hasFDerivAt.1
        (((hf.contDiffAt (x := γ t)).differentiableAt (by norm_num)).hasGradientAt)
      have hcomp := hdf.comp_hasDerivAt t (hasDerivAt_affineSegment x y t)
      simpa only [Function.comp_def, toDual_apply_apply, real_inner_comm, ψ, ψ'] using hcomp
    have hψ' : ∀ t : ℝ, HasDerivAt ψ' (ψ'' t) t := fun t ↦ by
      have hgrad := (hf.contDiffAt (x := γ t)).hasDerivAt_gradient_comp
        (hasDerivAt_affineSegment x y t)
      have hinner := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t hgrad
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm v, ψ', ψ''] using hinner
    obtain ⟨c, hc, hsc⟩ := exists_hasDerivAt_eq_slope ψ ψ' zero_lt_one
      (fun t _ ↦ (hψ t).continuousAt.continuousWithinAt) (fun t _ ↦ hψ t)
    obtain ⟨s, hs, hss⟩ := exists_hasDerivAt_eq_slope ψ' ψ'' hc.1
      (fun t _ ↦ (hψ' t).continuousAt.continuousWithinAt) (fun t _ ↦ hψ' t)
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, (hs.2.trans hc.2).le⟩
    have hγs_ball : γ s ∈ Metric.ball x δ :=
      affineSegment_mem_of_convex (convex_ball x δ) (Metric.mem_ball_self hδ_pos) hy_ball hs_Icc
    have hpos_s : 0 < ψ'' s := (mem_hessPosSet_iff.1 (hball_sub hγs_ball)) v hv
    have hψ'0 : ψ' 0 = 0 := by
      have h0 : γ 0 = x := by simp [γ]
      rw [show ψ' 0 = ⟪v, ∇ f (γ 0)⟫_ℝ from rfl, h0, hx_crit, inner_zero_right]
    have hψ'c_pos : 0 < ψ' c := by
      have hdiv : 0 < (ψ' c - ψ' 0) / (c - 0) := hss ▸ hpos_s
      rw [hψ'0, sub_zero, sub_zero] at hdiv
      exact (div_pos_iff_of_pos_right hc.1).1 hdiv
    have hdiff_pos : 0 < ψ 1 - ψ 0 := by
      rw [hsc, sub_zero, div_one] at hψ'c_pos
      exact hψ'c_pos
    have hγ0 : ψ 0 = f x := by simp [ψ, γ]
    have hγ1 : ψ 1 = f y := by simp [ψ, γ]
    linarith
  have hlocal : IsStrictLocalMin f x := by
    rw [isStrictLocalMin_def]
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ_pos), self_mem_nhdsWithin]
      with y hy_ball hy_ne
    exact hstrict_ball y hy_ball hy_ne
  exact ⟨hlocal, δ, hδ_pos, hball_sub, hiso⟩

/-- On a finite-dimensional real Hilbert space, `criticalSet f ∩ hessPosSet f` carries the discrete
subspace topology for every `C²` function `f`. -/
theorem discreteTopology_criticalSet_inter_hessPosSet {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    DiscreteTopology ↥(criticalSet f ∩ hessPosSet f) := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨x, hx⟩
  obtain ⟨-, δ, hδ_pos, -, hiso⟩ :=
    isStrictLocalMin_and_isolated_of_mem_criticalSet_inter_hessPosSet hf hx
  have hEq : ((↑) : ↥(criticalSet f ∩ hessPosSet f) → E) ⁻¹' Metric.ball x δ = {⟨x, hx⟩} := by
    ext ⟨y, hy⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq]
    refine ⟨fun hy_ball ↦ ?_, fun hyx ↦ by subst hyx; exact Metric.mem_ball_self hδ_pos⟩
    have hy_mem : y ∈ Metric.ball x δ ∩ criticalSet f := ⟨hy_ball, hy.1⟩
    rwa [hiso, Set.mem_singleton_iff] at hy_mem
  rw [← hEq]
  exact Metric.isOpen_ball.preimage continuous_subtype_val

end FiniteDimensionalMorse

/-! ### Non-vacuity benchmark: smooth nonconvex radial quartic -/

section NonVacuityBenchmark

/-- The smooth radial quartic `radialQuartic x = ‖x‖ ^ 4 - 2 * ‖x‖ ^ 2` on a seminormed group. -/
noncomputable def radialQuartic {E : Type*} [SeminormedAddCommGroup E] (x : E) : ℝ :=
  ‖x‖ ^ 4 - 2 * ‖x‖ ^ 2

theorem radialQuartic_def {E : Type*} [SeminormedAddCommGroup E] :
    radialQuartic = fun x : E ↦ ‖x‖ ^ 4 - 2 * ‖x‖ ^ 2 := (rfl)

@[simp, grind =]
theorem radialQuartic_apply {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    radialQuartic x = ‖x‖ ^ 4 - 2 * ‖x‖ ^ 2 := (rfl)

section NormedBenchmark

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma contDiff_radialQuartic : ContDiff ℝ 2 (radialQuartic (E := E)) := by
  have hn2 : ContDiff ℝ 2 (fun x : E ↦ ‖x‖ ^ 2) := ContDiff.norm_sq (𝕜 := ℝ) contDiff_id
  have hfun : radialQuartic (E := E) = fun x ↦ (‖x‖ ^ 2) ^ 2 - 2 * ‖x‖ ^ 2 := by
    ext x; simp [radialQuartic_apply]; ring
  rw [hfun]
  exact (hn2.pow 2).sub (contDiff_const.mul hn2)

private lemma convexOn_truncation_radialQuartic_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    ConvexOn ℝ Set.univ (truncation r (radialQuartic (E := E))) := by
  have hn2 : ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
      (norm_add_le _ _).trans (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])
    have hp := (Even.convexOn_pow (𝕜 := ℝ) (n := 2) (by decide)).2 (Set.mem_univ ‖x‖)
      (Set.mem_univ ‖y‖) ha hb hab
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (by simpa [smul_eq_mul] using hp)
  let u : E → ℝ := fun x ↦ max 1 (‖x‖ ^ 2) - 1
  have hu_conv : ConvexOn ℝ Set.univ u :=
    ((convexOn_const 1 convex_univ).sup hn2).add_const (-1)
  have hu_nn : ∀ x : E, 0 ≤ u x := fun x ↦ sub_nonneg.2 (le_max_left 1 (‖x‖ ^ 2))
  have hsq_conv : ConvexOn ℝ Set.univ (fun x : E ↦ (u x) ^ 2 - 1) := by
    refine ConvexOn.add_const ?_ (-1)
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hux := hu_conv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    have hnn : 0 ≤ u (a • x + b • y) := hu_nn _
    have hp := (Even.convexOn_pow (𝕜 := ℝ) (n := 2) (by decide)).2 (Set.mem_univ (u x))
      (Set.mem_univ (u y)) ha hb hab
    exact (pow_le_pow_left₀ hnn hux 2).trans (by simpa [smul_eq_mul] using hp)
  refine ((convexOn_const r convex_univ).sup hsq_conv).congr fun x _ ↦ ?_
  rw [Pi.sup_apply, truncation_apply, radialQuartic_apply]
  dsimp [u]
  rcases le_or_gt (‖x‖ ^ 2) 1 with hle | hgt
  · have hq_le : ‖x‖ ^ 4 - 2 * ‖x‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg (‖x‖ ^ 2 - 1)]
    rw [max_eq_left hle, sub_self, sq, zero_mul, zero_sub,
      max_eq_left (by linarith : (-1 : ℝ) ≤ r), max_eq_left (hq_le.trans hr)]
  · rw [max_eq_right hgt.le]
    congr 1
    ring

end NormedBenchmark

section HilbertBenchmark

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma hasGradientAt_radialQuartic (x : E) :
    HasGradientAt (radialQuartic (E := E)) ((4 * (‖x‖ ^ 2 - 1)) • x) x := by
  let ψ : ℝ → ℝ := fun t ↦ t ^ 2 - 2 * t
  let n2 : E → ℝ := fun y ↦ ‖y‖ ^ 2
  have hn2 : HasGradientAt n2 ((2 : ℝ) • x) x := by
    simpa [n2] using TauCeti.hasGradientAt_norm_sq_sub (0 : E) x
  have hψ : HasDerivAt ψ (2 * n2 x - 2) (n2 x) :=
    ((hasDerivAt_pow 2 (n2 x)).sub ((hasDerivAt_id (n2 x)).const_mul 2)).congr_deriv (by ring)
  have hcomp := hψ.comp_hasGradientAt hn2
  have hfun : ψ ∘ n2 = radialQuartic (E := E) := by
    ext y; simp [ψ, n2, radialQuartic_apply]; ring
  have hvec : (2 * n2 x - 2) • ((2 : ℝ) • x) = (4 * (‖x‖ ^ 2 - 1)) • x := by
    simp [n2, smul_smul]; ring_nf
  rwa [hfun, hvec] at hcomp

private lemma gradient_radialQuartic (x : E) :
    ∇ (radialQuartic (E := E)) x = (4 * (‖x‖ ^ 2 - 1)) • x :=
  (hasGradientAt_radialQuartic x).gradient

private lemma inner_hessianOperator_radialQuartic (x v : E) :
    ⟪TauCeti.hessianOperator (radialQuartic (E := E)) x v, v⟫_ℝ =
      8 * ⟪x, v⟫_ℝ ^ 2 + 4 * (‖x‖ ^ 2 - 1) * ‖v‖ ^ 2 := by
  have hn2 : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    have h1 := hasGradientAt_iff_hasFDerivAt.1
      (by simpa using TauCeti.hasGradientAt_norm_sq_sub (0 : E) x)
    refine h1.congr_fderiv ?_
    ext w; simp [toDual_apply_apply, innerSL_apply_apply]
  have hcoef : HasFDerivAt (fun y : E ↦ 4 * (‖y‖ ^ 2 - 1)) ((8 : ℝ) • innerSL ℝ x) x := by
    refine ((hn2.sub_const 1).const_mul 4).congr_fderiv ?_
    ext w; simp [innerSL_apply_apply]; ring
  let L : E →L[ℝ] E :=
    (4 * (‖x‖ ^ 2 - 1)) • ContinuousLinearMap.id ℝ E + ((8 : ℝ) • innerSL ℝ x).smulRight x
  have hgrad_fderiv : HasFDerivAt (fun y : E ↦ (4 * (‖y‖ ^ 2 - 1)) • y) L x :=
    hcoef.smul (hasFDerivAt_id x)
  have hfun : (fun y : E ↦ (4 * (‖y‖ ^ 2 - 1)) • y) = ∇ (radialQuartic (E := E)) :=
    (funext gradient_radialQuartic).symm
  rw [hfun] at hgrad_fderiv
  have hH_eq : TauCeti.hessianOperator (radialQuartic (E := E)) x = L :=
    (contDiff_radialQuartic.contDiffAt (x := x)).hasFDerivAt_gradient.unique hgrad_fderiv
  rw [hH_eq]
  simp only [L, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

/-- Joint non-vacuity verification on any nontrivial real Hilbert space `E`: `radialQuartic` is
`C²`, non-quasiconvex, and truncated convex with `infVal = -1`, `sql = scl = 0`,
`{x | scl < f x} ⊆ hessPosSet`, injective gradient on `{x | 0 < radialQuartic x}`, and non-injective
global gradient (`1 < (criticalSet radialQuartic).encard`). -/
theorem radialQuartic_nonvacuity_hilbert [Nontrivial E] :
    ContDiff ℝ 2 (radialQuartic (E := E)) ∧
      ¬ QuasiconvexOn ℝ Set.univ (radialQuartic (E := E)) ∧
      IsTruncatedConvex (radialQuartic (E := E)) ∧
      infVal (radialQuartic (E := E)) = -1 ∧
      sql (radialQuartic (E := E)) = 0 ∧
      scl (radialQuartic (E := E)) = 0 ∧
      {x : E | scl (radialQuartic (E := E)) < (radialQuartic x : EReal)} ⊆
        hessPosSet (radialQuartic (E := E)) ∧
      Set.InjOn (∇ (radialQuartic (E := E)))
        {x : E | scl (radialQuartic (E := E)) < (radialQuartic x : EReal)} ∧
      1 < (criticalSet (radialQuartic (E := E))).encard ∧
      ¬ Function.Injective (∇ (radialQuartic (E := E))) := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.2 hv₀
  let e : E := (‖v₀‖⁻¹ : ℝ) • v₀
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv₀_pos.le), inv_mul_cancel₀ hv₀_pos.ne']
  have he_sq : ‖e‖ ^ 2 = 1 := by rw [he_norm, one_pow]
  have hinf : infVal (radialQuartic (E := E)) = -1 := by
    refine le_antisymm ?_ ?_
    · have hval : radialQuartic e = -1 := by
        rw [radialQuartic_apply, show ‖e‖ ^ 4 = (‖e‖ ^ 2) ^ 2 by ring, he_sq]; norm_num
      exact (infVal_le_coe _ e).trans_eq (by rw [hval]; rfl)
    · rw [le_infVal_iff]; intro x
      change ((-1 : ℝ) : EReal) ≤ (radialQuartic x : EReal)
      apply EReal.coe_le_coe_iff.2
      rw [radialQuartic_apply]
      nlinarith [sq_nonneg (‖x‖ ^ 2 - 1)]
  have hinf_le : infVal (radialQuartic (E := E)) ≤ (0 : EReal) := by
    rw [hinf]
    exact EReal.coe_le_coe_iff.2 (by norm_num : (-1 : ℝ) ≤ 0)
  have htc : IsTruncatedConvex (radialQuartic (E := E)) := by
    rw [isTruncatedConvex_def]
    exact ⟨0, hinf_le, fun r hr ↦ convexOn_truncation_radialQuartic_of_nonneg hr⟩
  have hscl_le : scl (radialQuartic (E := E)) ≤ 0 :=
    scl_le_of_convexOn hinf_le fun r hr ↦ convexOn_truncation_radialQuartic_of_nonneg hr
  have hnot_sub : ∀ r : ℝ, -1 ≤ r → r < 0 →
      ¬ Convex ℝ {x : E | radialQuartic x ≤ r} := fun r hr_lo hr_hi hconv ↦ by
    have he_mem : e ∈ {x : E | radialQuartic x ≤ r} := by
      change ‖e‖ ^ 4 - 2 * ‖e‖ ^ 2 ≤ r
      rw [show ‖e‖ ^ 4 = (‖e‖ ^ 2) ^ 2 by ring, he_sq]; linarith
    have hne_mem : -e ∈ {x : E | radialQuartic x ≤ r} := by
      change ‖-e‖ ^ 4 - 2 * ‖-e‖ ^ 2 ≤ r
      rw [norm_neg, show ‖e‖ ^ 4 = (‖e‖ ^ 2) ^ 2 by ring, he_sq]; linarith
    have hmid := hconv he_mem hne_mem (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    have hzero : (1 / 2 : ℝ) • e + (1 / 2 : ℝ) • (-e) = 0 := by rw [smul_neg, add_neg_cancel]
    rw [hzero] at hmid
    change radialQuartic (0 : E) ≤ r at hmid
    simp [radialQuartic_apply] at hmid
    linarith
  have hnot_qc : ¬ QuasiconvexOn ℝ Set.univ (radialQuartic (E := E)) := fun hqc ↦
    hnot_sub (-1 / 2) (by norm_num) (by norm_num) (by simpa using hqc (-1 / 2))
  have hsql_ge : (0 : EReal) ≤ sql (radialQuartic (E := E)) := by
    by_contra! hlt
    obtain ⟨q, hq_gt, hq_lt⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    let r : ℝ := max q (-1 / 2)
    have hr_lt : r < 0 := max_lt (EReal.coe_lt_coe_iff.1 hq_lt) (by norm_num)
    have hr_ge : -1 ≤ r := (by norm_num : (-1 : ℝ) ≤ -1 / 2).trans (le_max_right q (-1 / 2))
    exact hnot_sub r hr_ge hr_lt <|
      convex_sublevel_of_sql_lt (hq_gt.trans_le (EReal.coe_le_coe_iff.2 (le_max_left _ _)))
  have hsql_eq : sql (radialQuartic (E := E)) = 0 :=
    le_antisymm ((sql_le_scl _).trans hscl_le) hsql_ge
  have hscl_eq : scl (radialQuartic (E := E)) = 0 :=
    le_antisymm hscl_le (hsql_ge.trans (sql_le_scl _))
  have hH_sub : {x : E | scl (radialQuartic (E := E)) < (radialQuartic x : EReal)} ⊆
      hessPosSet (radialQuartic (E := E)) := by
    intro x hx
    rw [mem_hessPosSet_iff]
    intro v hv
    rw [Set.mem_ofPred_eq, hscl_eq] at hx
    have hfx_pos : 0 < radialQuartic x := EReal.coe_pos.1 hx
    have hnorm_gt : 2 < ‖x‖ ^ 2 := by
      by_contra! hle
      have hnonpos : ‖x‖ ^ 4 - 2 * ‖x‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖x‖]
      linarith [radialQuartic_apply x]
    rw [inner_hessianOperator_radialQuartic]
    have hv_pos : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
    nlinarith [sq_nonneg ⟪x, v⟫_ℝ]
  have hcrit_card : 1 < (criticalSet (radialQuartic (E := E))).encard := by
    rw [Set.one_lt_encard_iff]
    refine ⟨0, e, ?_, ?_, fun h0e ↦ by rw [← h0e, norm_zero] at he_norm; norm_num at he_norm⟩
    · simp [mem_criticalSet_iff, gradient_radialQuartic]
    · simp [mem_criticalSet_iff, gradient_radialQuartic, he_sq]
  exact ⟨contDiff_radialQuartic, hnot_qc, htc, hinf, hsql_eq, hscl_eq, hH_sub,
    injOn_gradient_setOf_scl_lt contDiff_radialQuartic htc hH_sub, hcrit_card,
    not_injective_gradient_of_one_lt_encard_criticalSet hcrit_card⟩

end HilbertBenchmark

/-- Plane benchmark on `EuclideanSpace ℝ (Fin 2)`: `radialQuartic` satisfies
`hessPosSet radialQuartic = {x | 1 < ‖x‖ ^ 2}` and `scl radialQuartic = hMax radialQuartic = 0`,
illustrating the exact equality case `scl f = hMax f` with bounded `Hess⁺` complement. -/
theorem radialQuartic_nonvacuity_plane :
    let f := radialQuartic (E := EuclideanSpace ℝ (Fin 2))
    hessPosSet f = {x | 1 < ‖x‖ ^ 2} ∧
      Bornology.IsBounded (Set.univ \ hessPosSet f) ∧
      scl f = 0 ∧ hMax f = 0 ∧ scl f = hMax f := by
  intro f
  have hbase := radialQuartic_nonvacuity_hilbert (E := EuclideanSpace ℝ (Fin 2))
  have hH_eq : hessPosSet f = {x : EuclideanSpace ℝ (Fin 2) | 1 < ‖x‖ ^ 2} := by
    ext x
    simp only [mem_hessPosSet_iff, Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ ?_, fun hgt v hv ↦ ?_⟩
    · by_contra! hle
      rcases eq_or_ne x 0 with rfl | hx0
      · let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
        have he₀_ne : e₀ ≠ 0 := by
          intro h; have := congrArg (fun z ↦ z 0) h; simp [e₀] at this
        have hpos := hx e₀ he₀_ne
        rw [inner_hessianOperator_radialQuartic] at hpos
        have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
        simp [he₀_norm] at hpos
        linarith
      · let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(x 1), x 0]
        have hw_sq : ‖w‖ ^ 2 = ‖x‖ ^ 2 := by
          simp [w, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          ring
        have hw_ne : w ≠ 0 := by
          intro h0
          have hx_sq0 : ‖x‖ ^ 2 = 0 := by rw [← hw_sq, h0, norm_zero, zero_pow two_ne_zero]
          exact hx0 (norm_eq_zero.1 (sq_eq_zero_iff.1 hx_sq0))
        have hxw : ⟪x, w⟫_ℝ = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
          change (-(x.ofLp 1)) * x.ofLp 0 + x.ofLp 0 * x.ofLp 1 = 0
          ring
        have hpos := hx w hw_ne
        rw [inner_hessianOperator_radialQuartic, hxw] at hpos
        nlinarith [norm_pos_iff.2 hw_ne]
    · rw [inner_hessianOperator_radialQuartic]
      have hv_pos : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
      nlinarith [sq_nonneg ⟪x, v⟫_ℝ]
  have hbdd : Bornology.IsBounded (Set.univ \ hessPosSet f) := by
    rw [hH_eq, Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x ⟨_, hx⟩ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle : ‖x‖ ^ 2 ≤ 1 := not_lt.1 hx
    nlinarith [norm_nonneg x]
  have hhMax : hMax f = 0 := by
    refine le_antisymm ?_ ?_
    · rw [hMax_def]; refine sSup_le ?_
      rintro _ ⟨x, ⟨_, hx⟩, rfl⟩
      rw [hH_eq] at hx
      have hle : ‖x‖ ^ 2 ≤ 1 := not_lt.1 hx
      apply EReal.coe_le_coe_iff.2
      change ‖x‖ ^ 4 - 2 * ‖x‖ ^ 2 ≤ 0
      nlinarith [sq_nonneg ‖x‖]
    · have h0_not : (0 : EuclideanSpace ℝ (Fin 2)) ∉ hessPosSet f := by
        rw [hH_eq]; simp
      simpa [f, radialQuartic_apply] using coe_le_hMax_of_notMem_hessPosSet h0_not
  exact ⟨hH_eq, hbdd, hbase.2.2.2.2.2.1, hhMax, hbase.2.2.2.2.2.1.trans hhMax.symm⟩

/-- One-dimensional Morse double-well benchmark on `EuclideanSpace ℝ (Fin 1)`: `radialQuartic` has
two distinct strict local minima `±EuclideanSpace.single 0 1` inside
`criticalSet radialQuartic ∩ hessPosSet radialQuartic`, witnessing failure of gradient injectivity
on `hessPosSet`. -/
theorem radialQuartic_nonvacuity_line :
    let f := radialQuartic (E := EuclideanSpace ℝ (Fin 1))
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    e₀ ≠ -e₀ ∧
      e₀ ∈ criticalSet f ∩ hessPosSet f ∧
      -e₀ ∈ criticalSet f ∩ hessPosSet f ∧
      IsStrictLocalMin f e₀ ∧
      IsStrictLocalMin f (-e₀) ∧
      ¬ Set.InjOn (∇ f) (hessPosSet f) := by
  intro f e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_sq : ‖e₀‖ ^ 2 = 1 := by rw [he₀_norm, one_pow]
  have hne : e₀ ≠ -e₀ := by
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h
    simp [e₀] at h0
    linarith
  have hmem_pos : ∀ s : ℝ, s ^ 2 = 1 → s • e₀ ∈ criticalSet f ∩ hessPosSet f := fun s hs ↦ by
    have hnsq : ‖s • e₀‖ ^ 2 = 1 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, he₀_sq, hs, mul_one]
    refine ⟨?_, mem_hessPosSet_iff.2 fun v hv ↦ ?_⟩
    · simp [f, mem_criticalSet_iff, gradient_radialQuartic, hnsq]
    · rw [inner_hessianOperator_radialQuartic, hnsq]
      have hv_pos : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
      have hinner_sq : ⟪s • e₀, v⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
        rw [real_inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul, mul_pow, hs,
          one_mul, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      rw [hinner_sq]
      linarith
  have hp : e₀ ∈ criticalSet f ∩ hessPosSet f := by
    simpa using hmem_pos 1 (by norm_num)
  have hm : -e₀ ∈ criticalSet f ∩ hessPosSet f := by
    simpa using hmem_pos (-1) (by norm_num)
  exact ⟨hne, hp, hm,
    (isStrictLocalMin_and_isolated_of_mem_criticalSet_inter_hessPosSet contDiff_radialQuartic hp).1,
    (isStrictLocalMin_and_isolated_of_mem_criticalSet_inter_hessPosSet contDiff_radialQuartic hm).1,
    not_injOn_gradient_hessPosSet_of_two_criticalPoints ⟨hp.2, hp.1⟩ ⟨hm.2, hm.1⟩ hne⟩

end NonVacuityBenchmark

end Papers.arxiv_2603_03516
