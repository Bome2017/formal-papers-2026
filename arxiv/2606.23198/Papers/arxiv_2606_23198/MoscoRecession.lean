module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Berthier, Loucas Pillaud-Vivien,
   "Incremental Learning in Mirror Flows", arXiv:2606.23198, https://arxiv.org/abs/2606.23198.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23198.ConvexPrelims
public import Papers.arxiv_2606_23198.SubgradientFlow

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Mosco Convergence of Rescaled Mirror-Flow Potentials

This module formalizes under standard Lean axioms the variational convergence analysis of the
rescaled dual potentials governing the singular-initialization limit of mirror flows with convex
quadratic losses. Starting from filter Mosco-convergence stability lemmas (eventual filter
congruence, eventual Mosco–Fenchel bicontinuity along `𝓝[>] 0`, and invariance under continuous
linear perturbations), we establish Mosco stability under joint linear precomposition by `M^{1/2}`
and convergent translation inside the affine hull of the effective domain, followed by the joint
Mosco convergence of the conjugate rescaled potential `(h^ε)^*(M^{1/2} u + w̄_0^ε)` to the support
function `σ_C(M^{1/2} u + w̄_0)` and of the full reduced mirror-flow subgradient potentials.

All results are proved first on any finite-dimensional real inner product space `E`, and then
specialized explicitly to `EuclideanSpace ℝ (Fin d)` with positive semidefinite matrices
`Matrix (Fin d) (Fin d) ℝ`.

## Main declarations

* `Papers.arxiv_2606_23198.TendstoMoscoFilter.congr_eventually`,
  `Papers.arxiv_2606_23198.TendstoMoscoNhdsGT.congr_eventually`,
  `Papers.arxiv_2606_23198.tendstoMoscoNhdsGT_fenchelConj_iff_of_eventually`,
  `Papers.arxiv_2606_23198.TendstoMoscoFilter.sub_inner_const`,
  `Papers.arxiv_2606_23198.TendstoMoscoNhdsGT.sub_inner_const`: eventual filter congruence,
  eventual `Γ₀` Mosco–Fenchel bicontinuity as `ε → 0⁺`, and linear perturbation stability for
  filter Mosco convergence.
* `Papers.arxiv_2606_23198.supportFun_zero_of_nonempty`,
  `Papers.arxiv_2606_23198.zero_mem_effDom_supportFun`,
  `Papers.arxiv_2606_23198.zero_mem_affineSpan_effDom_supportFun`,
  `Papers.arxiv_2606_23198.coe_affineSpan_effDom_supportFun_eq_direction`,
  `Papers.arxiv_2606_23198.zero_mem_affineSpan_of_eventually_sub_mem`,
  `Papers.arxiv_2606_23198.eventually_sub_mem_direction_of_eventually_sub_mem_affineSpan`:
  affine-hull and direction-subspace identities for support functions and convergent translations
  in finite dimension.
* `Papers.arxiv_2606_23198.isGammaZero_comp_psdSqrt_add`,
  `Papers.arxiv_2606_23198.eventually_isGammaZero_comp_psdSqrt_add`,
  `Papers.arxiv_2606_23198.tendstoMoscoNhdsGT_comp_psdSqrt_add_of_direction`,
  `Papers.arxiv_2606_23198.tendstoMoscoNhdsGT_comp_psdSqrt_add`,
  `Papers.arxiv_2606_23198.tendstoMoscoNhdsGT_comp_sqrt_add_matrix`: Mosco convergence of
  `u ↦ g(M^{1/2} u + w̄_0^ε)` to `u ↦ g(M^{1/2} u + w̄_0)` under relative-interior qualification
  and affine-hull alignment.
* `Papers.arxiv_2606_23198.hScaled`,
  `Papers.arxiv_2606_23198.tendstoMoscoNhdsGT_fenchelConj_scaled_comp_psdSqrt_add`,
  `Papers.arxiv_2606_23198.tendstoMoscoNhdsGT_mirrorReducedPotential`,
  `Papers.arxiv_2606_23198.tendstoMoscoNhdsGT_mirrorReducedPotential_of_mem_inter`,
  `Papers.arxiv_2606_23198.tendstoMoscoNhdsGT_fenchelConj_scaled_sub_inner`,
  `Papers.arxiv_2606_23198.tendstoMoscoNhdsGT_fenchelConj_scaled_comp_sqrt_add_matrix`,
  `Papers.arxiv_2606_23198.tendstoMoscoNhdsGT_mirrorReducedPotential_matrix`,
  `Papers.arxiv_2606_23198.tendstoMoscoNhdsGT_fenchelConj_scaled_sub_inner_matrix`: Mosco
  convergence of `(h^ε)^*(M^{1/2} u + w̄_0^ε)` to `σ_C(M^{1/2} u + w̄_0)` and of the reduced
  mirror-flow subgradient potentials `φ^ε` to `φ`.

## Source correspondence

Read against `mirror-flows.tex` (`arXiv:2606.23198`):

* `\label{lem:mosco_recessions}` (Section 5.3.2, Lemma 5.9, lines 800–815): `hScaled`,
  `tendstoMoscoNhdsGT_mirrorReducedPotential`,
  `tendstoMoscoNhdsGT_mirrorReducedPotential_of_mem_inter`,
  `tendstoMoscoNhdsGT_fenchelConj_scaled_sub_inner`,
  `tendstoMoscoNhdsGT_mirrorReducedPotential_matrix`, and
  `tendstoMoscoNhdsGT_fenchelConj_scaled_sub_inner_matrix`.
* `\label{sec:proof-mosco_recessions}`, `\label{lem:mosco_recessions_rec}` (Appendix A, Lemma A.3,
  lines 907–943): `tendstoMoscoNhdsGT_comp_psdSqrt_add_of_direction`,
  `tendstoMoscoNhdsGT_comp_psdSqrt_add`, and `tendstoMoscoNhdsGT_comp_sqrt_add_matrix`.
* `\label{sec:proof-mosco_recessions}` (Appendix A, Lemma A.4, lines 947–1043):
  `fenchelConj_comp_psdSqrt_add`, `fenchelConj_comp_psdSqrt_add_attained`,
  `tendstoMoscoNhdsGT_fenchelConj_scaled_comp_psdSqrt_add`, and
  `tendstoMoscoNhdsGT_fenchelConj_scaled_comp_sqrt_add_matrix`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function Metric Set Topology
open scoped InnerProductSpace MatrixOrder Pointwise

namespace Papers.arxiv_2606_23198

/-! ### Eventual filter congruence, Mosco–Fenchel bicontinuity, and linear perturbations -/

section FilterPerturbations

/-- Eventual equality of indexed functionals along a filter `l` preserves `TendstoMoscoFilter`. -/
theorem TendstoMoscoFilter.congr_eventually {E : Type*} [TopologicalSpace E] {ι : Type*}
    {l : Filter ι} {F₁ F₂ : ι → E → EReal} {f : E → EReal} (h : ∀ᶠ i in l, F₁ i = F₂ i) :
    TendstoMoscoFilter l F₁ f ↔ TendstoMoscoFilter l F₂ f := by
  rw [tendstoMoscoFilter_iff, tendstoMoscoFilter_iff]
  refine and_congr (forall_congr' fun u ↦ forall_congr' fun u_seq ↦ imp_congr_right fun _ ↦ ?_)
    (forall_congr' fun u ↦ exists_congr fun u_seq ↦ and_congr_right fun _ ↦ ?_)
  · rw [liminf_congr (h.mono fun i hi ↦ congrFun hi (u_seq i))]
  · rw [limsup_congr (h.mono fun i hi ↦ congrFun hi (u_seq i))]

/-- Eventual equality along `𝓝[>] (0 : ℝ)` preserves `TendstoMoscoNhdsGT`. -/
theorem TendstoMoscoNhdsGT.congr_eventually {E : Type*} [TopologicalSpace E]
    {F₁ F₂ : ℝ → E → EReal} {f : E → EReal} (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F₁ ε = F₂ ε) :
    TendstoMoscoNhdsGT F₁ f ↔ TendstoMoscoNhdsGT F₂ f :=
  TendstoMoscoFilter.congr_eventually h

/-- Adding an `ι`-independent continuous real-valued functional `g : E → ℝ` preserves filter Mosco
convergence along any filter `l`. -/
theorem TendstoMoscoFilter.add_continuous_coe {E : Type*} [TopologicalSpace E] {ι : Type*}
    {l : Filter ι} {F : ι → E → EReal} {f : E → EReal} (hM : TendstoMoscoFilter l F f)
    {g : E → ℝ} (hg : Continuous g) :
    TendstoMoscoFilter l (fun i u ↦ F i u + (g u : EReal)) (fun u ↦ f u + (g u : EReal)) := by
  rw [tendstoMoscoFilter_iff] at hM ⊢
  rcases eq_or_ne l ⊥ with rfl | hne
  · exact ⟨fun _ _ _ ↦ by simp, fun u ↦ ⟨fun _ ↦ u, tendsto_bot, by simp⟩⟩
  have _ : l.NeBot := ⟨hne⟩
  refine ⟨fun u u_seq hu_lim ↦ ?_, fun u ↦ ?_⟩
  · have hg_lim : Tendsto (fun i ↦ (g (u_seq i) : EReal)) l (𝓝 (g u : EReal)) :=
      EReal.tendsto_coe.2 ((hg.tendsto u).comp hu_lim)
    calc f u + (g u : EReal)
        ≤ liminf (fun i ↦ F i (u_seq i)) l + liminf (fun i ↦ (g (u_seq i) : EReal)) l :=
          add_le_add (hM.1 u u_seq hu_lim) hg_lim.liminf_eq.symm.le
      _ ≤ liminf (fun i ↦ F i (u_seq i) + (g (u_seq i) : EReal)) l := EReal.le_liminf_add
  · obtain ⟨u_seq, hu_lim, hu_sup⟩ := hM.2 u
    have hg_lim : Tendsto (fun i ↦ (g (u_seq i) : EReal)) l (𝓝 (g u : EReal)) :=
      EReal.tendsto_coe.2 ((hg.tendsto u).comp hu_lim)
    refine ⟨u_seq, hu_lim, ?_⟩
    have h_not_top : limsup (fun i ↦ (g (u_seq i) : EReal)) l ≠ ⊤ := by
      rw [hg_lim.limsup_eq]; exact EReal.coe_ne_top _
    have h_not_bot : limsup (fun i ↦ (g (u_seq i) : EReal)) l ≠ ⊥ := by
      rw [hg_lim.limsup_eq]; exact EReal.coe_ne_bot _
    calc limsup (fun i ↦ F i (u_seq i) + (g (u_seq i) : EReal)) l
        ≤ limsup (fun i ↦ F i (u_seq i)) l + limsup (fun i ↦ (g (u_seq i) : EReal)) l :=
          EReal.limsup_add_le (.inr h_not_top) (.inr h_not_bot)
      _ ≤ f u + (g u : EReal) := add_le_add hu_sup hg_lim.limsup_eq.le

/-- Subtracting an `ι`-independent continuous real-valued functional `g : E → ℝ` preserves filter
Mosco convergence along any filter `l`. -/
theorem TendstoMoscoFilter.sub_continuous_coe {E : Type*} [TopologicalSpace E] {ι : Type*}
    {l : Filter ι} {F : ι → E → EReal} {f : E → EReal} (hM : TendstoMoscoFilter l F f)
    {g : E → ℝ} (hg : Continuous g) :
    TendstoMoscoFilter l (fun i u ↦ F i u - (g u : EReal)) (fun u ↦ f u - (g u : EReal)) := by
  simpa only [Pi.neg_apply, EReal.coe_neg, ← sub_eq_add_neg] using hM.add_continuous_coe hg.neg

/-- Adding an `ι`-independent continuous linear term `u ↦ (⟪v, u⟫_ℝ : EReal)` preserves
`TendstoMoscoFilter`. -/
theorem TendstoMoscoFilter.add_inner_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} {l : Filter ι} {F : ι → E → EReal} {f : E → EReal}
    (hM : TendstoMoscoFilter l F f) (v : E) :
    TendstoMoscoFilter l (fun i u ↦ F i u + (⟪v, u⟫_ℝ : EReal))
      (fun u ↦ f u + (⟪v, u⟫_ℝ : EReal)) :=
  hM.add_continuous_coe (continuous_const.inner continuous_id)

/-- Subtracting an `ι`-independent continuous linear term `u ↦ (⟪v, u⟫_ℝ : EReal)` preserves
`TendstoMoscoFilter`. -/
theorem TendstoMoscoFilter.sub_inner_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} {l : Filter ι} {F : ι → E → EReal} {f : E → EReal}
    (hM : TendstoMoscoFilter l F f) (v : E) :
    TendstoMoscoFilter l (fun i u ↦ F i u - (⟪v, u⟫_ℝ : EReal))
      (fun u ↦ f u - (⟪v, u⟫_ℝ : EReal)) :=
  hM.sub_continuous_coe (continuous_const.inner continuous_id)

/-- Equivalence of `TendstoMoscoFilter` before and after subtracting `u ↦ (⟪v, u⟫_ℝ : EReal)`. -/
theorem tendstoMoscoFilter_sub_inner_const_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} {l : Filter ι} {F : ι → E → EReal} {f : E → EReal}
    (v : E) :
    TendstoMoscoFilter l (fun i u ↦ F i u - (⟪v, u⟫_ℝ : EReal))
      (fun u ↦ f u - (⟪v, u⟫_ℝ : EReal)) ↔ TendstoMoscoFilter l F f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.sub_inner_const v⟩
  have hcancel (z : EReal) (r : ℝ) : z - (r : EReal) + (r : EReal) = z := by
    induction z with | bot => simp | coe s => (norm_cast; ring) | top => simp
  simpa only [hcancel] using h.add_inner_const v

/-- Adding an `ε`-independent continuous linear term `u ↦ (⟪v, u⟫_ℝ : EReal)` preserves
`TendstoMoscoNhdsGT`. -/
theorem TendstoMoscoNhdsGT.add_inner_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : ℝ → E → EReal} {f : E → EReal}
    (hM : TendstoMoscoNhdsGT F f) (v : E) :
    TendstoMoscoNhdsGT (fun ε u ↦ F ε u + (⟪v, u⟫_ℝ : EReal))
      (fun u ↦ f u + (⟪v, u⟫_ℝ : EReal)) :=
  TendstoMoscoFilter.add_inner_const hM v

/-- Subtracting an `ε`-independent continuous linear term `u ↦ (⟪v, u⟫_ℝ : EReal)` preserves
`TendstoMoscoNhdsGT`. -/
theorem TendstoMoscoNhdsGT.sub_inner_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : ℝ → E → EReal} {f : E → EReal}
    (hM : TendstoMoscoNhdsGT F f) (v : E) :
    TendstoMoscoNhdsGT (fun ε u ↦ F ε u - (⟪v, u⟫_ℝ : EReal))
      (fun u ↦ f u - (⟪v, u⟫_ℝ : EReal)) :=
  TendstoMoscoFilter.sub_inner_const hM v

/-- Equivalence of `TendstoMoscoNhdsGT` before and after subtracting `u ↦ (⟪v, u⟫_ℝ : EReal)`. -/
theorem tendstoMoscoNhdsGT_sub_inner_const_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : ℝ → E → EReal} {f : E → EReal} (v : E) :
    TendstoMoscoNhdsGT (fun ε u ↦ F ε u - (⟪v, u⟫_ℝ : EReal))
      (fun u ↦ f u - (⟪v, u⟫_ℝ : EReal)) ↔ TendstoMoscoNhdsGT F f :=
  tendstoMoscoFilter_sub_inner_const_iff v

/-- **Eventual `Γ₀` Mosco–Fenchel bicontinuity along `𝓝[>] (0 : ℝ)`.** On a finite-dimensional
real inner product space `E`, if `f ∈ Γ₀(E)` and `F ε ∈ Γ₀(E)` eventually as `ε → 0⁺`, then
`F ε` Mosco-converges to `f` as `ε → 0⁺` if and only if `fenchelConj (F ε)` Mosco-converges to
`fenchelConj f` as `ε → 0⁺`. -/
theorem tendstoMoscoNhdsGT_fenchelConj_iff_of_eventually {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : ℝ → E → EReal} {f : E → EReal}
    (hF : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsGammaZero (F ε)) (hf : IsGammaZero f) :
    TendstoMoscoNhdsGT F f ↔
      TendstoMoscoNhdsGT (fun ε ↦ fenchelConj (F ε)) (fenchelConj f) := by
  classical
  let F' : ℝ → E → EReal := fun ε ↦ if IsGammaZero (F ε) then F ε else f
  have hF'_gamma : ∀ ε : ℝ, IsGammaZero (F' ε) := fun ε ↦ by
    dsimp only [F']; split_ifs with hε
    · exact hε
    · exact hf
  have hF_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε = F' ε :=
    hF.mono fun ε hε ↦ by dsimp only [F']; exact (ite_eq_left_iff.2 fun h ↦ absurd hε h).symm
  have hFc_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), fenchelConj (F ε) = fenchelConj (F' ε) :=
    hF_eq.mono fun ε hε ↦ congrArg fenchelConj hε
  rw [TendstoMoscoNhdsGT.congr_eventually hF_eq, TendstoMoscoNhdsGT.congr_eventually hFc_eq]
  simp_rw [fenchelConj_def]
  exact tendstoMoscoNhdsGT_fenchelConjugate_iff
    (fun ε _ ↦ (hF'_gamma ε).isProper) hf.isProper
    (fun ε _ ↦ (hF'_gamma ε).convex_epigraph) hf.convex_epigraph
    (fun ε _ ↦ (hF'_gamma ε).lowerSemicontinuous) hf.lowerSemicontinuous

/-- Euclidean-space specialization (`ℝ^d = EuclideanSpace ℝ (Fin d)`) of
`tendstoMoscoNhdsGT_fenchelConj_iff_of_eventually`. -/
theorem tendstoMoscoNhdsGT_fenchelConj_iff_of_eventually_euclidean {d : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin d) → EReal} {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hF : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsGammaZero (F ε)) (hf : IsGammaZero f) :
    TendstoMoscoNhdsGT F f ↔
      TendstoMoscoNhdsGT (fun ε ↦ fenchelConj (F ε)) (fenchelConj f) :=
  tendstoMoscoNhdsGT_fenchelConj_iff_of_eventually hF hf

end FilterPerturbations

/-! ### Affine span, direction subspace, and support-function domain helpers -/

section AffineSpanHelpers

private lemma coe_affineSubspace_eq_direction_of_zero_mem {E : Type*} [AddCommGroup E]
    [Module ℝ E] {A : AffineSubspace ℝ E} (h0 : (0 : E) ∈ (A : Set E)) :
    (A : Set E) = (A.direction : Set E) := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · simpa using AffineSubspace.vsub_mem_direction hx h0
  · simpa using AffineSubspace.vadd_mem_of_mem_direction hx h0

private lemma eventually_mem_intrinsicInterior_of_mem {E : Type*} [TopologicalSpace E]
    [AddCommGroup E] [Module ℝ E] {C : Set E} {c : E} (hc : c ∈ intrinsicInterior ℝ C) :
    ∀ᶠ x in 𝓝 c, x ∈ affineSpan ℝ C → x ∈ intrinsicInterior ℝ C := by
  obtain ⟨y, hy, rfl⟩ := hc
  obtain ⟨u, hu, hus⟩ := (mem_nhds_subtype _ _ _).1 (isOpen_interior.mem_nhds hy)
  exact Filter.mem_of_superset hu fun x hx hxA ↦ ⟨⟨x, hxA⟩, hus (a := ⟨x, hxA⟩) hx, rfl⟩

/-- At `0`, the support function of any nonempty subset `C ⊆ E` evaluates to `0`. -/
theorem supportFun_zero_of_nonempty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} (hC : C.Nonempty) : supportFun C 0 = 0 := by
  rw [supportFun_apply]
  obtain ⟨x₀, hx₀⟩ := hC
  refine le_antisymm (iSup₂_le fun x _ ↦ by simp) ?_
  simpa using le_biSup (fun x ↦ (⟪(0 : E), x⟫_ℝ : EReal)) hx₀

/-- For any nonempty subset `C ⊆ E`, `(0 : E)` belongs to `effDom (supportFun C)`. -/
theorem zero_mem_effDom_supportFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} (hC : C.Nonempty) : (0 : E) ∈ effDom (supportFun C) := by
  rw [mem_effDom_iff, supportFun_zero_of_nonempty hC]
  exact EReal.coe_ne_top 0

/-- For any nonempty subset `C ⊆ E`, `(0 : E)` belongs to `affineSpan ℝ (effDom (supportFun C))`. -/
theorem zero_mem_affineSpan_effDom_supportFun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} (hC : C.Nonempty) :
    (0 : E) ∈ (affineSpan ℝ (effDom (supportFun C)) : Set E) :=
  subset_affineSpan ℝ (effDom (supportFun C)) (zero_mem_effDom_supportFun hC)

/-- Since `0 ∈ effDom (supportFun C)` for nonempty `C ⊆ E`, the affine hull of
`effDom (supportFun C)` coincides as a set with its direction submodule. -/
theorem coe_affineSpan_effDom_supportFun_eq_direction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} (hC : C.Nonempty) :
    ((affineSpan ℝ (effDom (supportFun C)) : AffineSubspace ℝ E) : Set E) =
      ((affineSpan ℝ (effDom (supportFun C))).direction : Set E) :=
  coe_affineSubspace_eq_direction_of_zero_mem (zero_mem_affineSpan_effDom_supportFun hC)

/-- On a finite-dimensional real normed space `E`, every affine subspace is closed; hence if
`w₀_fam → w₀` as `ε → 0⁺` and `w₀_fam ε - w₀ ∈ affineSpan ℝ S` eventually, then
`0 ∈ affineSpan ℝ S`. -/
theorem zero_mem_affineSpan_of_eventually_sub_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} {w₀_fam : ℝ → E} {w₀ : E}
    (hw_lim : Tendsto w₀_fam (𝓝[>] (0 : ℝ)) (𝓝 w₀))
    (haff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), w₀_fam ε - w₀ ∈ (affineSpan ℝ S : Set E)) :
    (0 : E) ∈ (affineSpan ℝ S : Set E) := by
  have hsub_zero : Tendsto (fun ε ↦ w₀_fam ε - w₀) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [sub_self] using hw_lim.sub_const w₀
  exact (affineSpan ℝ S).isClosed_of_finiteDimensional.mem_of_tendsto hsub_zero haff

/-- On a finite-dimensional real normed space `E`, if `w₀_fam → w₀` as `ε → 0⁺` and
`w₀_fam ε - w₀ ∈ affineSpan ℝ S` eventually, then `affineSpan ℝ S` contains `0` and coincides with
`(affineSpan ℝ S).direction`, so `w₀_fam ε -ᵥ w₀ ∈ (affineSpan ℝ S).direction` eventually. -/
theorem eventually_sub_mem_direction_of_eventually_sub_mem_affineSpan {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E}
    {w₀_fam : ℝ → E} {w₀ : E} (hw_lim : Tendsto w₀_fam (𝓝[>] (0 : ℝ)) (𝓝 w₀))
    (haff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), w₀_fam ε - w₀ ∈ (affineSpan ℝ S : Set E)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), w₀_fam ε -ᵥ w₀ ∈ (affineSpan ℝ S).direction := by
  have h0 := zero_mem_affineSpan_of_eventually_sub_mem hw_lim haff
  have heq := coe_affineSubspace_eq_direction_of_zero_mem h0
  exact haff.mono fun ε hε ↦ by
    rw [vsub_eq_sub, ← SetLike.mem_coe, ← heq]
    exact hε

end AffineSpanHelpers

/-! ### Mosco stability under linear precomposition and convergent translation -/

section MoscoRecessionAux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Openness of `intrinsicInterior ℝ S + K` along convergent perturbations in the direction of
`affineSpan ℝ S`: if `w₀ ∈ intrinsicInterior ℝ S + K`, `w₀_fam → w₀` along `l`, and
`w₀_fam i -ᵥ w₀ ∈ (affineSpan ℝ S).direction` eventually, then
`w₀_fam i ∈ intrinsicInterior ℝ S + K` eventually. -/
theorem eventually_mem_intrinsicInterior_add_of_direction {ι : Type*} {l : Filter ι}
    [NormedSpace ℝ E] {S K : Set E} {w₀_fam : ι → E} {w₀ : E}
    (hw_lim : Tendsto w₀_fam l (𝓝 w₀)) (hw₀ : w₀ ∈ intrinsicInterior ℝ S + K)
    (hdir : ∀ᶠ i in l, w₀_fam i -ᵥ w₀ ∈ (affineSpan ℝ S).direction) :
    ∀ᶠ i in l, w₀_fam i ∈ intrinsicInterior ℝ S + K := by
  obtain ⟨u₀, hu₀, v, hv, huv⟩ := Set.mem_add.1 hw₀
  have hu₀_aff : u₀ ∈ affineSpan ℝ S := by
    obtain ⟨y, -, rfl⟩ := hu₀; exact y.2
  have hpert_lim : Tendsto (fun i ↦ u₀ + (w₀_fam i - w₀)) l (𝓝 u₀) := by
    simpa only [sub_self, add_zero] using tendsto_const_nhds.add (hw_lim.sub_const w₀)
  have hpert_ri : ∀ᶠ i in l, u₀ + (w₀_fam i - w₀) ∈ intrinsicInterior ℝ S := by
    filter_upwards [hpert_lim.eventually (eventually_mem_intrinsicInterior_of_mem hu₀), hdir]
      with i hri hdi
    refine hri ?_
    rw [vsub_eq_sub] at hdi
    simpa only [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hdi hu₀_aff
  refine hpert_ri.mono fun i hri ↦ Set.mem_add.2 ⟨u₀ + (w₀_fam i - w₀), hri, v, hv, ?_⟩
  rw [← huv]; abel

/-- For `g ∈ Γ₀(E)`, `IsSymmPSD M`, and `a ∈ intrinsicInterior ℝ (effDom g) + LinearMap.range M`,
the precomposed functional `u ↦ g (psdSqrt M u + a)` belongs to `Γ₀(E)`. -/
theorem isGammaZero_comp_psdSqrt_add {g : E → EReal} (hg : IsGammaZero g) {M : E →ₗ[ℝ] E}
    (hM : IsSymmPSD M) {a : E}
    (ha : a ∈ intrinsicInterior ℝ (effDom g) + (LinearMap.range M : Set E)) :
    IsGammaZero (fun u : E ↦ g (psdSqrt M u + a)) := by
  have ha' : a ∈ intrinsicInterior ℝ (effDom g) + (LinearMap.range (psdSqrt M) : Set E) := by
    rwa [range_psdSqrt hM]
  simpa only [add_comm a] using isGammaZero_translate_comp_linear hg (psdSqrt M) ha'

/-- Eventually along `𝓝[>] (0 : ℝ)`, `u ↦ g (psdSqrt M u + w₀_fam ε)` belongs to `Γ₀(E)` when
`w₀_fam → w₀ ∈ intrinsicInterior ℝ (effDom g) + LinearMap.range M` with
`w₀_fam ε -ᵥ w₀ ∈ (affineSpan ℝ (effDom g)).direction` eventually. -/
theorem eventually_isGammaZero_comp_psdSqrt_add_of_direction {g : E → EReal} (hg : IsGammaZero g)
    {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) {w₀_fam : ℝ → E} {w₀ : E}
    (hw_lim : Tendsto w₀_fam (𝓝[>] (0 : ℝ)) (𝓝 w₀))
    (hw₀ : w₀ ∈ intrinsicInterior ℝ (effDom g) + (LinearMap.range M : Set E))
    (hdir : ∀ᶠ ε in 𝓝[>] (0 : ℝ), w₀_fam ε -ᵥ w₀ ∈ (affineSpan ℝ (effDom g)).direction) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsGammaZero (fun u : E ↦ g (psdSqrt M u + w₀_fam ε)) :=
  (eventually_mem_intrinsicInterior_add_of_direction hw_lim hw₀ hdir).mono fun _ hε ↦
    isGammaZero_comp_psdSqrt_add hg hM hε

/-- Eventually along `𝓝[>] (0 : ℝ)`, `u ↦ g (psdSqrt M u + w₀_fam ε)` belongs to `Γ₀(E)` when
`w₀_fam → w₀ ∈ intrinsicInterior ℝ (effDom g) + LinearMap.range M` with
`w₀_fam ε - w₀ ∈ affineSpan ℝ (effDom g)` eventually. -/
theorem eventually_isGammaZero_comp_psdSqrt_add {g : E → EReal} (hg : IsGammaZero g)
    {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) {w₀_fam : ℝ → E} {w₀ : E}
    (hw_lim : Tendsto w₀_fam (𝓝[>] (0 : ℝ)) (𝓝 w₀))
    (hw₀ : w₀ ∈ intrinsicInterior ℝ (effDom g) + (LinearMap.range M : Set E))
    (haff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), w₀_fam ε - w₀ ∈ (affineSpan ℝ (effDom g) : Set E)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsGammaZero (fun u : E ↦ g (psdSqrt M u + w₀_fam ε)) :=
  eventually_isGammaZero_comp_psdSqrt_add_of_direction hg hM hw_lim hw₀
    (eventually_sub_mem_direction_of_eventually_sub_mem_affineSpan hw_lim haff)

/-- **Mosco convergence of `u ↦ g(M^{1/2} u + w̄_0^ε)` (direction-subspace formulation).** Let
`g ∈ Γ₀(E)` and `IsSymmPSD M` on a finite-dimensional real inner product space `E`. If
`w₀_fam → w₀` as `ε → 0⁺`, `w₀ ∈ intrinsicInterior ℝ (effDom g) + LinearMap.range M`, and
`w₀_fam ε -ᵥ w₀ ∈ (affineSpan ℝ (effDom g)).direction` eventually as `ε → 0⁺`, then
`fun ε u ↦ g (psdSqrt M u + w₀_fam ε)` Mosco-converges to `fun u ↦ g (psdSqrt M u + w₀)` as
`ε → 0⁺`. -/
theorem tendstoMoscoNhdsGT_comp_psdSqrt_add_of_direction {g : E → EReal} (hg : IsGammaZero g)
    {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) {w₀_fam : ℝ → E} {w₀ : E}
    (hw_lim : Tendsto w₀_fam (𝓝[>] (0 : ℝ)) (𝓝 w₀))
    (hw₀ : w₀ ∈ intrinsicInterior ℝ (effDom g) + (LinearMap.range M : Set E))
    (hdir : ∀ᶠ ε in 𝓝[>] (0 : ℝ), w₀_fam ε -ᵥ w₀ ∈ (affineSpan ℝ (effDom g)).direction) :
    TendstoMoscoNhdsGT (fun ε u ↦ g (psdSqrt M u + w₀_fam ε))
      (fun u ↦ g (psdSqrt M u + w₀)) := by
  have hsqrt_cont : Continuous (psdSqrt M) := (psdSqrt M).continuous_of_finiteDimensional
  refine tendstoMoscoFilter_iff.2 ⟨fun z z_fam hz_lim ↦ ?_, fun z ↦ ?_⟩
  · have hy_lim : Tendsto (fun ε ↦ psdSqrt M (z_fam ε) + w₀_fam ε) (𝓝[>] (0 : ℝ))
        (𝓝 (psdSqrt M z + w₀)) :=
      ((hsqrt_cont.tendsto z).comp hz_lim).add hw_lim
    rw [le_liminf_iff]
    intro r hr
    exact hy_lim.eventually (hg.lowerSemicontinuous (psdSqrt M z + w₀) r hr)
  · set u : E := psdSqrt M z + w₀
    rcases eq_or_ne (g u) ⊤ with hu_top | hu_top
    · exact ⟨fun _ ↦ z, tendsto_const_nhds, hu_top ▸ le_top⟩
    have hu_dom : u ∈ effDom g := mem_effDom_iff.2 hu_top
    obtain ⟨u_bar, hu_bar, v, hv, huv⟩ := Set.mem_add.1 hw₀
    have hv_neg : -v ∈ LinearMap.range (psdSqrt M) := by
      rw [range_psdSqrt hM]; exact (LinearMap.range M).neg_mem hv
    obtain ⟨z_bar, hz_bar⟩ := LinearMap.mem_range.1 hv_neg
    have hbar_eq : psdSqrt M z_bar + w₀ = u_bar := by
      rw [hz_bar, ← huv]; abel
    have hu_bar_aff : u_bar ∈ affineSpan ℝ (effDom g) := by
      obtain ⟨y, -, rfl⟩ := hu_bar; exact y.2
    let t : ℝ → ℝ := fun ε ↦ Real.sqrt ‖w₀_fam ε - w₀‖ + ε
    have hnorm_lim : Tendsto (fun ε ↦ ‖w₀_fam ε - w₀‖) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 hw_lim
    have hsqrt_norm_lim : Tendsto (fun ε ↦ Real.sqrt ‖w₀_fam ε - w₀‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hnorm_lim
    have ht_lim : Tendsto t (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [t, id_eq, add_zero] using
        hsqrt_norm_lim.add (tendsto_id.mono_left nhdsWithin_le_nhds)
    let q : ℝ → E := fun ε ↦ (t ε)⁻¹ • (w₀_fam ε - w₀)
    have hq_lim : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 <|
        squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsqrt_norm_lim
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have ht_pos : 0 < t ε := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hε
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht_pos.le), inv_mul_eq_div,
        div_le_iff₀ ht_pos]
      dsimp only [t]
      rw [mul_add, Real.mul_self_sqrt (norm_nonneg _)]
      exact le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) hε.le)
    let u_tilde : ℝ → E := fun ε ↦ u_bar + q ε
    have hu_tilde_lim : Tendsto u_tilde (𝓝[>] (0 : ℝ)) (𝓝 u_bar) := by
      simpa only [u_tilde, add_zero] using tendsto_const_nhds.add hq_lim
    have hu_tilde_ri : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u_tilde ε ∈ intrinsicInterior ℝ (effDom g) := by
      filter_upwards [hu_tilde_lim.eventually (eventually_mem_intrinsicInterior_of_mem hu_bar),
        hdir] with ε hri hdε
      refine hri ?_
      rw [vsub_eq_sub] at hdε
      have hq_dir : q ε ∈ (affineSpan ℝ (effDom g)).direction := Submodule.smul_mem _ _ hdε
      simpa only [u_tilde, vadd_eq_add, add_comm] using
        AffineSubspace.vadd_mem_of_mem_direction hq_dir hu_bar_aff
    have hg_tilde_lim : Tendsto (fun ε ↦ (g (u_tilde ε)).toReal) (𝓝[>] (0 : ℝ))
        (𝓝 (g u_bar).toReal) :=
      (hg.continuousOn_toReal_intrinsicInterior u_bar hu_bar).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hu_tilde_lim, hu_tilde_ri⟩)
    let z_fam : ℝ → E := fun ε ↦ (1 - t ε) • z + t ε • z_bar
    have hz_fam_lim : Tendsto z_fam (𝓝[>] (0 : ℝ)) (𝓝 z) := by
      have h1 : Tendsto (fun ε ↦ (1 - t ε) • z) (𝓝[>] (0 : ℝ)) (𝓝 ((1 - (0 : ℝ)) • z)) :=
        (tendsto_const_nhds.sub ht_lim).smul_const z
      have h2 : Tendsto (fun ε ↦ t ε • z_bar) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) • z_bar)) :=
        ht_lim.smul_const z_bar
      simpa only [z_fam, sub_zero, one_smul, zero_smul, add_zero] using h1.add h2
    refine ⟨z_fam, hz_fam_lim, ?_⟩
    have hrhs_real : Tendsto (fun ε ↦ (1 - t ε) * (g u).toReal + t ε * (g (u_tilde ε)).toReal)
        (𝓝[>] (0 : ℝ)) (𝓝 (g u).toReal) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub ht_lim).mul_const (g u).toReal
      have h2 := ht_lim.mul hg_tilde_lim
      simpa only [sub_zero, one_mul, zero_mul, add_zero] using h1.add h2
    have hrhs_ereal : Tendsto
        (fun ε ↦ (((1 - t ε) * (g u).toReal + t ε * (g (u_tilde ε)).toReal : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) (𝓝 (g u)) := by
      simpa only [EReal.coe_toReal hu_top (hg.ne_bot u)] using EReal.tendsto_coe.2 hrhs_real
    refine (limsup_le_limsup ?_).trans_eq hrhs_ereal.limsup_eq
    filter_upwards [self_mem_nhdsWithin, ht_lim.eventually (Iio_mem_nhds zero_lt_one),
      hu_tilde_ri] with ε (hε : 0 < ε) (ht_lt1 : t ε < 1) htilde_ri
    have ht_pos : 0 < t ε := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hε
    have ha_nn : 0 ≤ 1 - t ε := sub_nonneg.2 ht_lt1.le
    have hab : (1 - t ε) + t ε = 1 := sub_add_cancel 1 (t ε)
    have htilde_dom : u_tilde ε ∈ effDom g := intrinsicInterior_subset htilde_ri
    have hcomb_eq : psdSqrt M (z_fam ε) + w₀_fam ε = (1 - t ε) • u + t ε • u_tilde ε := by
      dsimp only [z_fam, u, u_tilde, q]
      rw [map_add, map_smul, map_smul, ← hbar_eq, smul_add, smul_add, smul_inv_smul₀ ht_pos.ne']
      module
    have hcomb_dom : (1 - t ε) • u + t ε • u_tilde ε ∈ effDom g :=
      hg.convex_effDom hu_dom htilde_dom ha_nn ht_pos.le hab
    have hconv_le := hg.convexOn_toReal.2 hu_dom htilde_dom ha_nn ht_pos.le hab
    rw [hcomb_eq, ← EReal.coe_toReal (mem_effDom_iff.1 hcomb_dom) (hg.ne_bot _),
      EReal.coe_le_coe_iff]
    exact hconv_le

/-- **Mosco convergence of `u ↦ g(M^{1/2} u + w̄_0^ε)` (affine-hull formulation).** Let
`g ∈ Γ₀(E)` and `IsSymmPSD M` on a finite-dimensional real inner product space `E`. If
`w₀_fam → w₀` as `ε → 0⁺`, `w₀ ∈ intrinsicInterior ℝ (effDom g) + LinearMap.range M`, and
`w₀_fam ε - w₀ ∈ affineSpan ℝ (effDom g)` eventually as `ε → 0⁺`, then
`fun ε u ↦ g (psdSqrt M u + w₀_fam ε)` Mosco-converges to `fun u ↦ g (psdSqrt M u + w₀)` as
`ε → 0⁺`. -/
theorem tendstoMoscoNhdsGT_comp_psdSqrt_add {g : E → EReal} (hg : IsGammaZero g)
    {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) {w₀_fam : ℝ → E} {w₀ : E}
    (hw_lim : Tendsto w₀_fam (𝓝[>] (0 : ℝ)) (𝓝 w₀))
    (hw₀ : w₀ ∈ intrinsicInterior ℝ (effDom g) + (LinearMap.range M : Set E))
    (haff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), w₀_fam ε - w₀ ∈ (affineSpan ℝ (effDom g) : Set E)) :
    TendstoMoscoNhdsGT (fun ε u ↦ g (psdSqrt M u + w₀_fam ε))
      (fun u ↦ g (psdSqrt M u + w₀)) :=
  tendstoMoscoNhdsGT_comp_psdSqrt_add_of_direction hg hM hw_lim hw₀
    (eventually_sub_mem_direction_of_eventually_sub_mem_affineSpan hw_lim haff)

end MoscoRecessionAux

/-! ### Rescaled mirror-potential conjugates and Mosco convergence of reduced potentials -/

section RescaledMirrorMosco

/-- Rescaled mirror potential `h^ε(x) = (1 / μ^ε) h(x)` associated with scaling factor
`μ_fam : ℝ → ℝ` and base potential `h : E → EReal`. -/
noncomputable def hScaled {E : Type*} (μ_fam : ℝ → ℝ) (h : E → EReal) (ε : ℝ) (x : E) : EReal :=
  ((1 / μ_fam ε : ℝ) : EReal) * h x

/-- Defining formula of `hScaled`. -/
theorem hScaled_def {E : Type*} (μ_fam : ℝ → ℝ) (h : E → EReal) (ε : ℝ) (x : E) :
    hScaled μ_fam h ε x = ((1 / μ_fam ε : ℝ) : EReal) * h x := (rfl)

/-- Pointwise evaluation of `hScaled`. -/
@[simp, grind =]
theorem hScaled_apply {E : Type*} (μ_fam : ℝ → ℝ) (h : E → EReal) (ε : ℝ) (x : E) :
    hScaled μ_fam h ε x = ((1 / μ_fam ε : ℝ) : EReal) * h x := (rfl)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Whenever `0 < μ_fam ε` and `h ∈ Γ₀(E)`, `hScaled μ_fam h ε` belongs to `Γ₀(E)`. -/
theorem isGammaZero_hScaled {μ_fam : ℝ → ℝ} {h : E → EReal} (hh : IsGammaZero h) {ε : ℝ}
    (hμ_pos : 0 < μ_fam ε) : IsGammaZero (hScaled μ_fam h ε) :=
  isGammaZero_coe_mul (one_div_pos.2 hμ_pos) hh

omit [FiniteDimensional ℝ E] in
/-- When `0 < μ_fam ε` and `effDom (fenchelConj h) = Set.univ`, the conjugate of
`hScaled μ_fam h ε` also has full effective domain `Set.univ`. -/
theorem effDom_fenchelConj_hScaled_eq_univ {μ_fam : ℝ → ℝ} {h : E → EReal}
    (hdom_conj : effDom (fenchelConj h) = Set.univ) {ε : ℝ} (hμ_pos : 0 < μ_fam ε) :
    effDom (fenchelConj (hScaled μ_fam h ε)) = Set.univ := by
  have hc : 0 < 1 / μ_fam ε := one_div_pos.2 hμ_pos
  have hsc : hScaled μ_fam h ε = fun x ↦ ((1 / μ_fam ε : ℝ) : EReal) * h x :=
    funext (hScaled_def μ_fam h ε)
  ext w
  simp only [mem_effDom_iff, mem_univ, iff_true]
  rw [hsc, fenchelConj_coe_mul hc]
  have hw_dom : fenchelConj h ((1 / μ_fam ε)⁻¹ • w) ≠ ⊤ := by
    rw [← mem_effDom_iff, hdom_conj]; trivial
  intro htop
  induction hfz : fenchelConj h ((1 / μ_fam ε)⁻¹ • w) with
  | bot => rw [hfz, EReal.coe_mul_bot_of_pos hc] at htop; exact bot_ne_top htop
  | coe s => rw [hfz, ← EReal.coe_mul] at htop; exact EReal.coe_ne_top _ htop
  | top => exact hw_dom hfz

private lemma zero_mem_intrinsicInterior_translateFun_neg {g : E → EReal} (hg : IsGammaZero g)
    (L : E →ₗ[ℝ] E) {a : E}
    (ha : a ∈ intrinsicInterior ℝ (effDom g) + (LinearMap.range L : Set E)) :
    (0 : E) ∈ intrinsicInterior ℝ (effDom (translateFun (-a) g) + (LinearMap.range L : Set E)) := by
  rw [intrinsicInterior_add (isGammaZero_translateFun (-a) hg).convex_effDom
    (LinearMap.range L).convex, effDom_translateFun, intrinsicInterior_vadd,
    intrinsicInterior_submodule]
  obtain ⟨w, hw, z, hz, hwz⟩ := Set.mem_add.1 ha
  exact Set.mem_add.2 ⟨-a + w, ⟨w, hw, rfl⟩, z, hz, by rw [← hwz]; abel⟩

/-- Fenchel conjugate of `u ↦ g (psdSqrt M u + a)` for `g ∈ Γ₀(E)`, `IsSymmPSD M`, and
`a ∈ intrinsicInterior ℝ (effDom g) + LinearMap.range M`:
`fenchelConj (fun u ↦ g (psdSqrt M u + a)) z` equals
`⨅ (y : E) (_ : psdSqrt M y = z), (fenchelConj g y - ⟪a, y⟫_ℝ)`. -/
theorem fenchelConj_comp_psdSqrt_add {g : E → EReal} (hg : IsGammaZero g) {M : E →ₗ[ℝ] E}
    (hM : IsSymmPSD M) {a : E}
    (ha : a ∈ intrinsicInterior ℝ (effDom g) + (LinearMap.range M : Set E)) (z : E) :
    fenchelConj (fun u : E ↦ g (psdSqrt M u + a)) z =
      ⨅ (y : E) (_ : psdSqrt M y = z), (fenchelConj g y - (⟪a, y⟫_ℝ : EReal)) := by
  have ha' : a ∈ intrinsicInterior ℝ (effDom g) + (LinearMap.range (psdSqrt M) : Set E) := by
    rwa [range_psdSqrt hM]
  have h0 := zero_mem_intrinsicInterior_translateFun_neg hg (psdSqrt M) ha'
  have hfn : (fun u : E ↦ g (psdSqrt M u + a)) = translateFun (-a) g ∘ psdSqrt M := by
    ext u; simp [sub_neg_eq_add]
  rw [hfn, fenchelConj_comp_linear (isGammaZero_translateFun (-a) hg) (psdSqrt M) h0 z,
    (isSymmPSD_psdSqrt hM).adjoint_eq]
  refine iInf_congr fun y ↦ iInf_congr fun _ ↦ ?_
  rw [fenchelConj_translateFun (-a) g y, inner_neg_right, real_inner_comm y a, EReal.coe_neg,
    ← sub_eq_add_neg]

/-- Attainment for the Fenchel conjugate of `u ↦ g (psdSqrt M u + a)` on its effective domain. -/
theorem fenchelConj_comp_psdSqrt_add_attained {g : E → EReal} (hg : IsGammaZero g) {M : E →ₗ[ℝ] E}
    (hM : IsSymmPSD M) {a : E}
    (ha : a ∈ intrinsicInterior ℝ (effDom g) + (LinearMap.range M : Set E)) {z : E}
    (hz : z ∈ effDom (fenchelConj (fun u : E ↦ g (psdSqrt M u + a)))) :
    ∃ y : E, psdSqrt M y = z ∧
      fenchelConj (fun u : E ↦ g (psdSqrt M u + a)) z =
        fenchelConj g y - (⟪a, y⟫_ℝ : EReal) := by
  have ha' : a ∈ intrinsicInterior ℝ (effDom g) + (LinearMap.range (psdSqrt M) : Set E) := by
    rwa [range_psdSqrt hM]
  have h0 := zero_mem_intrinsicInterior_translateFun_neg hg (psdSqrt M) ha'
  have hfn : (fun u : E ↦ g (psdSqrt M u + a)) = translateFun (-a) g ∘ psdSqrt M := by
    ext u; simp [sub_neg_eq_add]
  rw [hfn] at hz ⊢
  obtain ⟨y, hy_adj, hy_eq⟩ :=
    fenchelConj_comp_linear_attained (isGammaZero_translateFun (-a) hg) (psdSqrt M) h0 hz
  rw [(isSymmPSD_psdSqrt hM).adjoint_eq] at hy_adj
  refine ⟨y, hy_adj, ?_⟩
  rw [hy_eq, fenchelConj_translateFun (-a) g y, inner_neg_right, real_inner_comm y a,
    EReal.coe_neg, ← sub_eq_add_neg]

/-- **Mosco convergence of `(h^ε)^*(M^{1/2} u + w̄_0^ε)` to `σ_{dom h}(M^{1/2} u + w̄_0)`.** Let
`h ∈ Γ₀(E)` have closed effective domain `C = effDom h` and `effDom (fenchelConj h) = Set.univ`,
let `IsSymmPSD M`, let `μ_fam : ℝ → ℝ` tend to `+∞` as `ε → 0⁺`, and let `w₀_fam → w₀` as `ε → 0⁺`
with `w₀ ∈ intrinsicInterior ℝ (effDom (supportFun (effDom h))) + LinearMap.range M` and
`w₀_fam ε - w₀ ∈ affineSpan ℝ (effDom (supportFun (effDom h)))` eventually. Then
`fun ε u ↦ fenchelConj (hScaled μ_fam h ε) (psdSqrt M u + w₀_fam ε)` Mosco-converges to
`fun u ↦ supportFun (effDom h) (psdSqrt M u + w₀)` as `ε → 0⁺`. -/
theorem tendstoMoscoNhdsGT_fenchelConj_scaled_comp_psdSqrt_add {h : E → EReal}
    (hh : IsGammaZero h) (hC_closed : IsClosed (effDom h))
    (hdom_conj : effDom (fenchelConj h) = Set.univ) {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M)
    {μ_fam : ℝ → ℝ} (hμ : Tendsto μ_fam (𝓝[>] (0 : ℝ)) atTop)
    {w₀_fam : ℝ → E} {w₀ : E} (hw_lim : Tendsto w₀_fam (𝓝[>] (0 : ℝ)) (𝓝 w₀))
    (hw₀ : w₀ ∈ intrinsicInterior ℝ (effDom (supportFun (effDom h))) + (LinearMap.range M : Set E))
    (haff : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      w₀_fam ε - w₀ ∈ (affineSpan ℝ (effDom (supportFun (effDom h))) : Set E)) :
    TendstoMoscoNhdsGT
      (fun ε u ↦ fenchelConj (hScaled μ_fam h ε) (psdSqrt M u + w₀_fam ε))
      (fun u ↦ supportFun (effDom h) (psdSqrt M u + w₀)) := by
  set C : Set E := effDom h
  have hσ_gamma : IsGammaZero (supportFun C) :=
    isGammaZero_supportFun hh.effDom_nonempty hh.convex_effDom hC_closed
  have hσ_conj : fenchelConj (supportFun C) = indicatorFun C :=
    fenchelConj_supportFun hh.effDom_nonempty hh.convex_effDom hC_closed
  let Ψ_eps : ℝ → E → EReal := fun ε u ↦ fenchelConj (hScaled μ_fam h ε) (psdSqrt M u + w₀_fam ε)
  let Ψ_bar : ℝ → E → EReal := fun ε u ↦ supportFun C (psdSqrt M u + w₀_fam ε)
  let Ψ : E → EReal := fun u ↦ supportFun C (psdSqrt M u + w₀)
  have hΨ_gamma : IsGammaZero Ψ := isGammaZero_comp_psdSqrt_add hσ_gamma hM hw₀
  have hdir := eventually_sub_mem_direction_of_eventually_sub_mem_affineSpan hw_lim haff
  have hw_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      w₀_fam ε ∈ intrinsicInterior ℝ (effDom (supportFun C)) + (LinearMap.range M : Set E) :=
    eventually_mem_intrinsicInterior_add_of_direction hw_lim hw₀ hdir
  have hΨbar_gamma : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsGammaZero (Ψ_bar ε) :=
    hw_ev.mono fun _ hε ↦ isGammaZero_comp_psdSqrt_add hσ_gamma hM hε
  have hμ_pos_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < μ_fam ε := hμ.eventually_gt_atTop 0
  have hw_univ : ∀ {ε : ℝ}, 0 < μ_fam ε →
      w₀_fam ε ∈ intrinsicInterior ℝ (effDom (fenchelConj (hScaled μ_fam h ε))) +
        (LinearMap.range M : Set E) := fun {ε} hμε ↦ by
    rw [effDom_fenchelConj_hScaled_eq_univ hdom_conj hμε, TauCeti.intrinsicInterior_univ]
    exact Set.mem_add.2 ⟨w₀_fam ε, mem_univ _, 0, (LinearMap.range M).zero_mem, add_zero _⟩
  have hΨeps_gamma : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsGammaZero (Ψ_eps ε) :=
    hμ_pos_ev.mono fun ε hμε ↦
      isGammaZero_comp_psdSqrt_add (isGammaZero_hScaled hh hμε).fenchelConj hM (hw_univ hμε)
  have hΨbar_mosco : TendstoMoscoNhdsGT Ψ_bar Ψ :=
    tendstoMoscoNhdsGT_comp_psdSqrt_add hσ_gamma hM hw_lim hw₀ haff
  have hΨbar_conj_mosco : TendstoMoscoNhdsGT (fun ε ↦ fenchelConj (Ψ_bar ε)) (fenchelConj Ψ) :=
    (tendstoMoscoNhdsGT_fenchelConj_iff_of_eventually hΨbar_gamma hΨ_gamma).1 hΨbar_mosco
  refine (tendstoMoscoNhdsGT_fenchelConj_iff_of_eventually hΨeps_gamma hΨ_gamma).2
    (tendstoMoscoFilter_iff.2 ⟨?_, ?_⟩)
  · -- `liminf` inequality for `(Ψ^ε)^*`
    intro z z_fam hz_lim
    have h0_top : fenchelConj h 0 ≠ ⊤ := by rw [← mem_effDom_iff, hdom_conj]; trivial
    have h0_bot : fenchelConj h 0 ≠ ⊥ := hh.fenchelConj_ne_bot 0
    set c₀ : ℝ := (fenchelConj h 0).toReal
    have hc₀_coe : fenchelConj h 0 = (c₀ : EReal) := (EReal.coe_toReal h0_top h0_bot).symm
    have hh_lower : ∀ y : E, ((-c₀ : ℝ) : EReal) ≤ h y := fun y ↦ by
      have hfy := sub_le_fenchelConj h y 0
      rw [inner_zero_left, hc₀_coe] at hfy
      induction hhy : h y with
      | bot => exact (hh.ne_bot y hhy).elim
      | coe s => rw [hhy] at hfy; norm_cast at hfy ⊢; linarith
      | top => exact le_top
    let r_fam : ℝ → ℝ := fun ε ↦ -((1 / μ_fam ε) * c₀)
    have hinv_lim : Tendsto (fun ε ↦ 1 / μ_fam ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hμ
    have hr_lim : Tendsto (fun ε ↦ (r_fam ε : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : EReal)) := by
      have hr_real : Tendsto r_fam (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [r_fam, zero_mul, neg_zero] using (hinv_lim.mul_const c₀).neg
      simpa only [EReal.coe_zero] using EReal.tendsto_coe.2 hr_real
    have hev_lower : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (r_fam ε : EReal) + fenchelConj (Ψ_bar ε) (z_fam ε) ≤
          fenchelConj (Ψ_eps ε) (z_fam ε) := by
      filter_upwards [hμ_pos_ev, hw_ev] with ε hμε hwε
      have hfeps := fenchelConj_comp_psdSqrt_add
        (isGammaZero_hScaled hh hμε).fenchelConj hM (hw_univ hμε) (z_fam ε)
      rw [(isGammaZero_hScaled hh hμε).fenchelConj_fenchelConj] at hfeps
      have hfbar := fenchelConj_comp_psdSqrt_add hσ_gamma hM hwε (z_fam ε)
      rw [hσ_conj] at hfbar
      change _ ≤ fenchelConj (Ψ_eps ε) (z_fam ε)
      rw [hfeps, hfbar]
      refine le_iInf₂ fun y hy ↦ (add_le_add le_rfl (iInf₂_le y hy)).trans ?_
      by_cases hyC : y ∈ C
      · have hy_top : h y ≠ ⊤ := mem_effDom_iff.1 hyC
        have hy_bot : h y ≠ ⊥ := hh.ne_bot y
        have hc₀_le : -c₀ ≤ (h y).toReal :=
          EReal.coe_le_coe_iff.1 ((hh_lower y).trans_eq (EReal.coe_toReal hy_top hy_bot).symm)
        have hmul_le : r_fam ε ≤ (1 / μ_fam ε) * (h y).toReal := by
          dsimp only [r_fam]
          linarith [mul_le_mul_of_nonneg_left hc₀_le (one_div_pos.2 hμε).le]
        rw [indicatorFun_of_mem hyC, hScaled_apply, ← EReal.coe_toReal hy_top hy_bot,
          ← EReal.coe_mul]
        norm_cast
        linarith
      · have hy_top : h y = ⊤ := not_ne_iff.1 (mem_effDom_iff.not.1 hyC)
        rw [hScaled_apply, hy_top, EReal.coe_mul_top_of_pos (one_div_pos.2 hμε),
          EReal.top_sub_coe]
        exact le_top
    calc fenchelConj Ψ z
        = (0 : EReal) + fenchelConj Ψ z := (zero_add _).symm
      _ ≤ liminf (fun ε ↦ (r_fam ε : EReal)) (𝓝[>] (0 : ℝ)) +
            liminf (fun ε ↦ fenchelConj (Ψ_bar ε) (z_fam ε)) (𝓝[>] (0 : ℝ)) :=
          add_le_add hr_lim.liminf_eq.symm.le
            ((tendstoMoscoFilter_iff.1 hΨbar_conj_mosco).1 z z_fam hz_lim)
      _ ≤ liminf (fun ε ↦ (r_fam ε : EReal) + fenchelConj (Ψ_bar ε) (z_fam ε)) (𝓝[>] (0 : ℝ)) :=
          EReal.le_liminf_add
      _ ≤ liminf (fun ε ↦ fenchelConj (Ψ_eps ε) (z_fam ε)) (𝓝[>] (0 : ℝ)) :=
          liminf_le_liminf hev_lower
  · -- `limsup` inequality for `(Ψ^ε)^*`
    intro z
    rcases eq_or_ne (fenchelConj Ψ z) ⊤ with hz_top | hz_top
    · exact ⟨fun _ ↦ z, tendsto_const_nhds, hz_top ▸ le_top⟩
    obtain ⟨y_star, hy_star_eq, hΨ_star⟩ :=
      fenchelConj_comp_psdSqrt_add_attained hσ_gamma hM hw₀ (mem_effDom_iff.2 hz_top)
    rw [hσ_conj] at hΨ_star
    have hy_star_mem : y_star ∈ C := by
      by_contra hy_out
      rw [indicatorFun_of_notMem hy_out, EReal.top_sub_coe] at hΨ_star
      exact hz_top hΨ_star
    rw [indicatorFun_of_mem hy_star_mem, zero_sub, ← EReal.coe_neg] at hΨ_star
    refine ⟨fun _ ↦ z, tendsto_const_nhds, ?_⟩
    have hinv_lim : Tendsto (fun ε ↦ 1 / μ_fam ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hμ
    have hupper_real : Tendsto
        (fun ε ↦ (1 / μ_fam ε) * (h y_star).toReal - ⟪w₀_fam ε, y_star⟫_ℝ)
        (𝓝[>] (0 : ℝ)) (𝓝 (-⟪w₀, y_star⟫_ℝ)) := by
      have h1 := hinv_lim.mul_const (h y_star).toReal
      have h2 : Tendsto (fun ε ↦ ⟪w₀_fam ε, y_star⟫_ℝ) (𝓝[>] (0 : ℝ)) (𝓝 ⟪w₀, y_star⟫_ℝ) :=
        hw_lim.inner tendsto_const_nhds
      simpa only [zero_mul, zero_sub] using h1.sub h2
    have hupper_ereal : Tendsto
        (fun ε ↦ (((1 / μ_fam ε) * (h y_star).toReal - ⟪w₀_fam ε, y_star⟫_ℝ : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) (𝓝 (fenchelConj Ψ z)) := by
      rw [hΨ_star]; exact EReal.tendsto_coe.2 hupper_real
    refine (limsup_le_limsup ?_).trans_eq hupper_ereal.limsup_eq
    filter_upwards [hμ_pos_ev] with ε hμε
    have hfeps := fenchelConj_comp_psdSqrt_add
      (isGammaZero_hScaled hh hμε).fenchelConj hM (hw_univ hμε) z
    rw [(isGammaZero_hScaled hh hμε).fenchelConj_fenchelConj] at hfeps
    change fenchelConj (Ψ_eps ε) z ≤ _
    rw [hfeps]
    refine (iInf₂_le y_star hy_star_eq).trans (le_of_eq ?_)
    conv_lhs =>
      rw [hScaled_apply, ← EReal.coe_toReal (mem_effDom_iff.1 hy_star_mem) (hh.ne_bot y_star),
        ← EReal.coe_mul, ← EReal.coe_sub]

/-- Wrapper around `tendstoMoscoNhdsGT_fenchelConj_scaled_comp_psdSqrt_add` accepting the combined
limiting initialization condition
`w₀ ∈ subdiffDom (supportFun (effDom h)) ∩ (ri (dom σ_{dom h}) + range M)`. -/
theorem tendstoMoscoNhdsGT_fenchelConj_scaled_comp_psdSqrt_add_of_mem_inter {h : E → EReal}
    (hh : IsGammaZero h) (hC_closed : IsClosed (effDom h))
    (hdom_conj : effDom (fenchelConj h) = Set.univ) {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M)
    {μ_fam : ℝ → ℝ} (hμ : Tendsto μ_fam (𝓝[>] (0 : ℝ)) atTop)
    {w₀_fam : ℝ → E} {w₀ : E} (hw_lim : Tendsto w₀_fam (𝓝[>] (0 : ℝ)) (𝓝 w₀))
    (hw₀ : w₀ ∈ subdiffDom (supportFun (effDom h)) ∩
      (intrinsicInterior ℝ (effDom (supportFun (effDom h))) + (LinearMap.range M : Set E)))
    (haff : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      w₀_fam ε - w₀ ∈ (affineSpan ℝ (effDom (supportFun (effDom h))) : Set E)) :
    TendstoMoscoNhdsGT
      (fun ε u ↦ fenchelConj (hScaled μ_fam h ε) (psdSqrt M u + w₀_fam ε))
      (fun u ↦ supportFun (effDom h) (psdSqrt M u + w₀)) :=
  tendstoMoscoNhdsGT_fenchelConj_scaled_comp_psdSqrt_add hh hC_closed hdom_conj hM hμ
    hw_lim hw₀.2 haff

/-- **Mosco convergence of the reduced mirror-flow subgradient potentials.** Under `h ∈ Γ₀(E)` with
closed effective domain `effDom h` and `effDom (fenchelConj h) = Set.univ`, `IsSymmPSD M`,
`μ_fam → +∞` as `ε → 0⁺`, `w₀_fam → w₀` as `ε → 0⁺`,
`w₀ ∈ intrinsicInterior ℝ (effDom (supportFun (effDom h))) + LinearMap.range M`, and
`w₀_fam ε - w₀ ∈ affineSpan ℝ (effDom (supportFun (effDom h)))` eventually, the rescaled reduced
potential `mirrorReducedPotential (hScaled μ_fam h ε) M q (w₀_fam ε)` Mosco-converges to the
limiting indicator-potential `mirrorReducedPotential (indicatorFun (effDom h)) M q w₀` as
`ε → 0⁺`. -/
theorem tendstoMoscoNhdsGT_mirrorReducedPotential {h : E → EReal}
    (hh : IsGammaZero h) (hC_closed : IsClosed (effDom h))
    (hdom_conj : effDom (fenchelConj h) = Set.univ) {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) (q : E)
    {μ_fam : ℝ → ℝ} (hμ : Tendsto μ_fam (𝓝[>] (0 : ℝ)) atTop)
    {w₀_fam : ℝ → E} {w₀ : E} (hw_lim : Tendsto w₀_fam (𝓝[>] (0 : ℝ)) (𝓝 w₀))
    (hw₀ : w₀ ∈ intrinsicInterior ℝ (effDom (supportFun (effDom h))) + (LinearMap.range M : Set E))
    (haff : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      w₀_fam ε - w₀ ∈ (affineSpan ℝ (effDom (supportFun (effDom h))) : Set E)) :
    TendstoMoscoNhdsGT
      (fun ε ↦ mirrorReducedPotential (hScaled μ_fam h ε) M q (w₀_fam ε))
      (mirrorReducedPotential (indicatorFun (effDom h)) M q w₀) := by
  have hmain := tendstoMoscoNhdsGT_fenchelConj_scaled_comp_psdSqrt_add hh hC_closed hdom_conj hM
    hμ hw_lim hw₀ haff
  have h1 : (fun ε ↦ mirrorReducedPotential (hScaled μ_fam h ε) M q (w₀_fam ε)) =
      fun ε u ↦ fenchelConj (hScaled μ_fam h ε) (psdSqrt M u + w₀_fam ε) -
        (⟪psdPinverseSqrt M q, u⟫_ℝ : EReal) := by
    ext ε u; simp [mirrorReducedPotential_apply, add_comm]
  have h2 : mirrorReducedPotential (indicatorFun (effDom h)) M q w₀ =
      fun u ↦ supportFun (effDom h) (psdSqrt M u + w₀) -
        (⟪psdPinverseSqrt M q, u⟫_ℝ : EReal) := by
    ext u; simp [mirrorReducedPotential_apply, add_comm]
  rw [h1, h2]
  exact hmain.sub_inner_const (psdPinverseSqrt M q)

/-- Wrapper around `tendstoMoscoNhdsGT_mirrorReducedPotential` accepting the combined limiting
initialization condition
`w₀ ∈ subdiffDom (supportFun (effDom h)) ∩ (ri (dom σ_{dom h}) + range M)`. -/
theorem tendstoMoscoNhdsGT_mirrorReducedPotential_of_mem_inter {h : E → EReal}
    (hh : IsGammaZero h) (hC_closed : IsClosed (effDom h))
    (hdom_conj : effDom (fenchelConj h) = Set.univ) {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) (q : E)
    {μ_fam : ℝ → ℝ} (hμ : Tendsto μ_fam (𝓝[>] (0 : ℝ)) atTop)
    {w₀_fam : ℝ → E} {w₀ : E} (hw_lim : Tendsto w₀_fam (𝓝[>] (0 : ℝ)) (𝓝 w₀))
    (hw₀ : w₀ ∈ subdiffDom (supportFun (effDom h)) ∩
      (intrinsicInterior ℝ (effDom (supportFun (effDom h))) + (LinearMap.range M : Set E)))
    (haff : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      w₀_fam ε - w₀ ∈ (affineSpan ℝ (effDom (supportFun (effDom h))) : Set E)) :
    TendstoMoscoNhdsGT
      (fun ε ↦ mirrorReducedPotential (hScaled μ_fam h ε) M q (w₀_fam ε))
      (mirrorReducedPotential (indicatorFun (effDom h)) M q w₀) :=
  tendstoMoscoNhdsGT_mirrorReducedPotential hh hC_closed hdom_conj hM q hμ hw_lim hw₀.2 haff

/-- Unfolded formulation of `tendstoMoscoNhdsGT_mirrorReducedPotential` written directly in terms
of `(h^ε)^*(w̄_0^ε + M^{1/2} u) - ⟪(M†)^{1/2} q, u⟫` and
`σ_{dom h}(M^{1/2} u + w̄_0) - ⟪(M†)^{1/2} q, u⟫`. -/
theorem tendstoMoscoNhdsGT_fenchelConj_scaled_sub_inner {h : E → EReal}
    (hh : IsGammaZero h) (hC_closed : IsClosed (effDom h))
    (hdom_conj : effDom (fenchelConj h) = Set.univ) {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) (q : E)
    {μ_fam : ℝ → ℝ} (hμ : Tendsto μ_fam (𝓝[>] (0 : ℝ)) atTop)
    {w₀_fam : ℝ → E} {w₀ : E} (hw_lim : Tendsto w₀_fam (𝓝[>] (0 : ℝ)) (𝓝 w₀))
    (hw₀ : w₀ ∈ intrinsicInterior ℝ (effDom (supportFun (effDom h))) + (LinearMap.range M : Set E))
    (haff : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      w₀_fam ε - w₀ ∈ (affineSpan ℝ (effDom (supportFun (effDom h))) : Set E)) :
    TendstoMoscoNhdsGT
      (fun ε u ↦ fenchelConj (hScaled μ_fam h ε) (w₀_fam ε + psdSqrt M u) -
        (⟪psdPinverseSqrt M q, u⟫_ℝ : EReal))
      (fun u ↦ supportFun (effDom h) (psdSqrt M u + w₀) -
        (⟪psdPinverseSqrt M q, u⟫_ℝ : EReal)) := by
  have hmain := tendstoMoscoNhdsGT_fenchelConj_scaled_comp_psdSqrt_add hh hC_closed hdom_conj hM
    hμ hw_lim hw₀ haff
  simpa only [add_comm (w₀_fam _)] using hmain.sub_inner_const (psdPinverseSqrt M q)

end RescaledMirrorMosco

/-! ### Explicit specializations to `EuclideanSpace ℝ (Fin d)` and `Matrix (Fin d) (Fin d) ℝ` -/

section EuclideanMatrixSpecializations

variable {d : ℕ}

/-- Matrix specialization on `EuclideanSpace ℝ (Fin d)` of `tendstoMoscoNhdsGT_comp_psdSqrt_add`
for positive semidefinite `M : Matrix (Fin d) (Fin d) ℝ`, written with `(CFC.sqrt M)`. -/
theorem tendstoMoscoNhdsGT_comp_sqrt_add_matrix {g : EuclideanSpace ℝ (Fin d) → EReal}
    (hg : IsGammaZero g) {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    {w₀_fam : ℝ → EuclideanSpace ℝ (Fin d)} {w₀ : EuclideanSpace ℝ (Fin d)}
    (hw_lim : Tendsto w₀_fam (𝓝[>] (0 : ℝ)) (𝓝 w₀))
    (hw₀ : w₀ ∈ intrinsicInterior ℝ (effDom g) + (LinearMap.range M.toEuclideanLin : Set _))
    (haff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), w₀_fam ε - w₀ ∈ (affineSpan ℝ (effDom g) : Set _)) :
    TendstoMoscoNhdsGT (fun ε u ↦ g ((CFC.sqrt M).toEuclideanLin u + w₀_fam ε))
      (fun u ↦ g ((CFC.sqrt M).toEuclideanLin u + w₀)) := by
  have h := tendstoMoscoNhdsGT_comp_psdSqrt_add hg (isSymmPSD_toEuclideanLin hM) hw_lim hw₀ haff
  rwa [psdSqrt_toEuclideanLin hM] at h

/-- Matrix specialization on `EuclideanSpace ℝ (Fin d)` of
`tendstoMoscoNhdsGT_fenchelConj_scaled_comp_psdSqrt_add` for positive semidefinite
`M : Matrix (Fin d) (Fin d) ℝ`. -/
theorem tendstoMoscoNhdsGT_fenchelConj_scaled_comp_sqrt_add_matrix
    {h : EuclideanSpace ℝ (Fin d) → EReal}
    (hh : IsGammaZero h) (hC_closed : IsClosed (effDom h))
    (hdom_conj : effDom (fenchelConj h) = Set.univ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    {μ_fam : ℝ → ℝ} (hμ : Tendsto μ_fam (𝓝[>] (0 : ℝ)) atTop)
    {w₀_fam : ℝ → EuclideanSpace ℝ (Fin d)} {w₀ : EuclideanSpace ℝ (Fin d)}
    (hw_lim : Tendsto w₀_fam (𝓝[>] (0 : ℝ)) (𝓝 w₀))
    (hw₀ : w₀ ∈ intrinsicInterior ℝ (effDom (supportFun (effDom h))) +
      (LinearMap.range M.toEuclideanLin : Set _))
    (haff : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      w₀_fam ε - w₀ ∈ (affineSpan ℝ (effDom (supportFun (effDom h))) : Set _)) :
    TendstoMoscoNhdsGT
      (fun ε u ↦ fenchelConj (hScaled μ_fam h ε) ((CFC.sqrt M).toEuclideanLin u + w₀_fam ε))
      (fun u ↦ supportFun (effDom h) ((CFC.sqrt M).toEuclideanLin u + w₀)) := by
  have hres := tendstoMoscoNhdsGT_fenchelConj_scaled_comp_psdSqrt_add hh hC_closed hdom_conj
    (isSymmPSD_toEuclideanLin hM) hμ hw_lim hw₀ haff
  rwa [psdSqrt_toEuclideanLin hM] at hres

/-- Matrix specialization on `EuclideanSpace ℝ (Fin d)` of
`tendstoMoscoNhdsGT_mirrorReducedPotential` for positive semidefinite
`M : Matrix (Fin d) (Fin d) ℝ`. -/
theorem tendstoMoscoNhdsGT_mirrorReducedPotential_matrix {h : EuclideanSpace ℝ (Fin d) → EReal}
    (hh : IsGammaZero h) (hC_closed : IsClosed (effDom h))
    (hdom_conj : effDom (fenchelConj h) = Set.univ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) (q : EuclideanSpace ℝ (Fin d))
    {μ_fam : ℝ → ℝ} (hμ : Tendsto μ_fam (𝓝[>] (0 : ℝ)) atTop)
    {w₀_fam : ℝ → EuclideanSpace ℝ (Fin d)} {w₀ : EuclideanSpace ℝ (Fin d)}
    (hw_lim : Tendsto w₀_fam (𝓝[>] (0 : ℝ)) (𝓝 w₀))
    (hw₀ : w₀ ∈ intrinsicInterior ℝ (effDom (supportFun (effDom h))) +
      (LinearMap.range M.toEuclideanLin : Set _))
    (haff : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      w₀_fam ε - w₀ ∈ (affineSpan ℝ (effDom (supportFun (effDom h))) : Set _)) :
    TendstoMoscoNhdsGT
      (fun ε ↦ mirrorReducedPotential (hScaled μ_fam h ε) M.toEuclideanLin q (w₀_fam ε))
      (mirrorReducedPotential (indicatorFun (effDom h)) M.toEuclideanLin q w₀) :=
  tendstoMoscoNhdsGT_mirrorReducedPotential hh hC_closed hdom_conj
    (isSymmPSD_toEuclideanLin hM) q hμ hw_lim hw₀ haff

/-- Unfolded matrix specialization on `EuclideanSpace ℝ (Fin d)` of
`tendstoMoscoNhdsGT_fenchelConj_scaled_sub_inner`, written explicitly with `CFC.sqrt M` and
`CFC.sqrt M.covariancePseudoInverse`. -/
theorem tendstoMoscoNhdsGT_fenchelConj_scaled_sub_inner_matrix
    {h : EuclideanSpace ℝ (Fin d) → EReal}
    (hh : IsGammaZero h) (hC_closed : IsClosed (effDom h))
    (hdom_conj : effDom (fenchelConj h) = Set.univ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) (q : EuclideanSpace ℝ (Fin d))
    {μ_fam : ℝ → ℝ} (hμ : Tendsto μ_fam (𝓝[>] (0 : ℝ)) atTop)
    {w₀_fam : ℝ → EuclideanSpace ℝ (Fin d)} {w₀ : EuclideanSpace ℝ (Fin d)}
    (hw_lim : Tendsto w₀_fam (𝓝[>] (0 : ℝ)) (𝓝 w₀))
    (hw₀ : w₀ ∈ intrinsicInterior ℝ (effDom (supportFun (effDom h))) +
      (LinearMap.range M.toEuclideanLin : Set _))
    (haff : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      w₀_fam ε - w₀ ∈ (affineSpan ℝ (effDom (supportFun (effDom h))) : Set _)) :
    TendstoMoscoNhdsGT
      (fun ε u ↦ fenchelConj (hScaled μ_fam h ε) (w₀_fam ε + (CFC.sqrt M).toEuclideanLin u) -
        (⟪(CFC.sqrt M.covariancePseudoInverse).toEuclideanLin q, u⟫_ℝ : EReal))
      (fun u ↦ supportFun (effDom h) ((CFC.sqrt M).toEuclideanLin u + w₀) -
        (⟪(CFC.sqrt M.covariancePseudoInverse).toEuclideanLin q, u⟫_ℝ : EReal)) := by
  have hres := tendstoMoscoNhdsGT_fenchelConj_scaled_sub_inner hh hC_closed hdom_conj
    (isSymmPSD_toEuclideanLin hM) q hμ hw_lim hw₀ haff
  rwa [psdSqrt_toEuclideanLin hM, psdPinverseSqrt_toEuclideanLin hM] at hres

end EuclideanMatrixSpecializations

end Papers.arxiv_2606_23198

end

end
