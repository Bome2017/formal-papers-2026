module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Will Asness, Brendan Keith, Boyan Lazarov,
   Anton Malandii, Stan Uryasev, "Exponential Adaptive Smoothing and Importance Sampling for
   Optimization of the Conditional Value-at-Risk", arXiv:2606.11515,
   https://arxiv.org/abs/2606.11515. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.FirstOrder.BregmanMirror.Legendre
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
public import Papers.arxiv_2606_11515.Defs

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Bregman Divergences and the Bregman Proximal Point Method

This module formalizes Sections 2.1–2.2 and Appendix A of Will Asness, Brendan Keith,
Boyan Lazarov, Anton Malandii, and Stan Uryasev, *"Exponential Adaptive Smoothing and Importance
Sampling for Optimization of the Conditional Value-at-Risk"* (`arXiv:2606.11515`), reusing
canonical `PaperLib` carriers (`Optimization.erealBregmanDiv`, `Optimization.legendreProx`,
`VariationalAnalysis.InGamma0`, `VariationalAnalysis.IsLegendre`,
`VariationalAnalysis.IsSupercoercive`, `bregmanDivergence`, and
`strongConvexOn_iff_tangent_le_of_hasFDerivWithinAt`).

## Main declarations

- Legendre bridge: `isPaperLegendre_effDom_eq`, `isPaperLegendre_inGamma0`,
  `isPaperLegendre_subdifferential_empty_of_notMem_interior`, `isPaperLegendre_isLegendre`.
- General, separable, and Euclidean Bregman divergences: `bregmanDivEReal_eq_inner`,
  `bregmanDivEReal_toReal_eq_inner`, `bregmanDivEReal_nonneg`, `bregmanDivEReal_self`,
  `bregmanDivEReal_eq_zero_iff`, `bregmanDivEReal_three_point`, `erealBregmanDiv_sep`,
  `bregmanDivSep_half_sub_one_sq_eq_sum`, `bregmanDivSep_half_sub_one_sq`,
  `erealBregmanDiv_halfNormSq_eq`, `bregmanDivEReal_halfNormSq_eq`.
- Bregman proximal point convergence: `bregman_prox_step_descent`,
  `bregman_prox_variational_ineq`, `bregman_prox_variational_ineq_of_legendreProx`,
  `bregman_prox_one_step_fejer`, `bregmanConvergence`, `bregmanConvergence_of_legendreProx`.
- Geometric step sizes: `convergesRLinearly_of_geom_steps`, `bregmanConvergence_geomSteps`.
- Interior iterates, Fejér monotonicity, asymptotic regularity, strong-convexity iterate
  convergence, and simplex mass redistribution: `legendreProx_mem_inter_interior`,
  `bregman_div_fejer_descent`, `bregman_div_fejer_antitone`,
  `bregman_div_strict_decrease_of_ne_next`, `bregman_div_strict_decrease_of_not_isMinOn`,
  `bregman_div_step_summable`, `bregman_div_asymptotic_regular`,
  `bregman_div_ge_of_strongConvexOn`, `bregman_prox_iterates_tendsto_of_strongConvex`,
  `simplex_mass_redistribution_l1_and_l2`.

## Source correspondence

- `Sections/2_Algorithm_new.tex`:
  - `\label{sub:Bregman_divergences}`,
    `\label{eq:MoreauDivergence}`.
  - `\label{sub:Bregman_P_P}`, `\label{rem:natural-psi-simplex}`.
- `main.tex`:
  - `\label{app:thm_bregman_convergence}` (Appendix A).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_11515

open Filter Metric PaperLib Set Topology
open scoped InnerProductSpace

/-! ### Private Helpers -/

private lemma isPaperLegendre_ne_bot {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → EReal} (hψ : IsPaperLegendre P ψ)
    (q : EuclideanSpace ℝ (Fin n)) : ψ q ≠ ⊥ := by
  have h := isPaperLegendre_def P ψ ▸ hψ
  by_cases hq : q ∈ P
  · exact (h.2.2.2.2.2.1 q hq).1
  · rw [h.2.2.2.2.1 q hq]; exact top_ne_bot

private lemma isPaperLegendre_differentiableAt {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → EReal} (hψ : IsPaperLegendre P ψ)
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ interior P) :
    DifferentiableAt ℝ (fun z ↦ (ψ z).toReal) q := by
  have hc1 := (isPaperLegendre_def P ψ ▸ hψ).2.2.2.2.2.2.2.1
  exact (hc1.differentiableOn one_ne_zero q hq).differentiableAt (isOpen_interior.mem_nhds hq)

private lemma coe_mul_add_inv_coe_mul_coe {γ : ℝ} (hγ : 0 < γ) {a : EReal} (ha : a ≠ ⊥)
    (b : ℝ) :
    (γ : EReal) * (a + ((γ⁻¹ : ℝ) : EReal) * (b : EReal)) = (γ : EReal) * a + (b : EReal) := by
  induction a with
  | bot => exact absurd rfl ha
  | top =>
    rw [← EReal.coe_mul, EReal.top_add_coe, EReal.coe_mul_top_of_pos hγ, EReal.top_add_coe]
  | coe r =>
    rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_eq_coe_iff]
    field_simp [hγ.ne']

private lemma inGamma0_erealIndicator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} (hne : Q.Nonempty) (hclosed : IsClosed Q) (hconv : Convex ℝ Q) :
    VariationalAnalysis.InGamma0 (Optimization.erealIndicator Q) := by
  classical
  rw [VariationalAnalysis.inGamma0_iff, VariationalAnalysis.isProperPotential_iff]
  refine ⟨⟨Optimization.erealIndicator_ne_bot Q, ?_⟩, ?_, ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨x₀, by rw [Optimization.erealIndicator_of_mem hx₀]; exact EReal.zero_ne_top⟩
  · refine lowerSemicontinuous_iff_isClosed_preimage.mpr fun a ↦ ?_
    induction a with
    | top =>
      convert isClosed_univ using 1
      ext x; simp
    | bot =>
      convert isClosed_empty using 1
      ext x
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      exact not_le_of_gt (bot_lt_iff_ne_bot.mpr (Optimization.erealIndicator_ne_bot Q x))
    | coe r =>
      by_cases hr : 0 ≤ r
      · convert hclosed using 1
        ext x
        simp only [mem_preimage, mem_Iic]
        by_cases hx : x ∈ Q
        · simp only [Optimization.erealIndicator_of_mem hx, hx, iff_true]
          exact_mod_cast hr
        · simp only [Optimization.erealIndicator_of_notMem hx, hx, iff_false, top_le_iff]
          exact EReal.coe_ne_top r
      · convert isClosed_empty using 1
        ext x
        simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
        by_cases hx : x ∈ Q
        · rw [Optimization.erealIndicator_of_mem hx]
          exact fun h ↦ hr (by exact_mod_cast h)
        · rw [Optimization.erealIndicator_of_notMem hx, top_le_iff]
          exact EReal.coe_ne_top r
  · have heq : {p : E × ℝ | Optimization.erealIndicator Q p.1 ≤ (p.2 : EReal)} =
        {p : E × ℝ | (if p.1 ∈ Q then ((0 : ℝ) : EReal) else ⊤) ≤ (p.2 : EReal)} := by
      ext ⟨x, t⟩
      by_cases hx : x ∈ Q
      · simp [hx]
      · simp [hx]
    rw [heq]
    exact TauCeti.convexOn_iff_convex_epigraph_ite.mp (convexOn_const (0 : ℝ) hconv)

/-! ### Legendre Bridge -/

/-- The effective domain of a Legendre function in the sense of `IsPaperLegendre` coincides
with `P`, and its interior coincides with `interior P`. -/
theorem isPaperLegendre_effDom_eq {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → EReal} (hψ : IsPaperLegendre P ψ) :
    {q | ψ q ≠ ⊤} = P ∧ interior {q | ψ q ≠ ⊤} = interior P := by
  have h := isPaperLegendre_def P ψ ▸ hψ
  have hdom : {q | ψ q ≠ ⊤} = P := by
    ext q
    simp only [mem_ofPred_eq]
    by_cases hq : q ∈ P
    · exact iff_of_true (h.2.2.2.2.2.1 q hq).2 hq
    · exact iff_of_false (not_not.mpr (h.2.2.2.2.1 q hq)) hq
  exact ⟨hdom, congrArg interior hdom⟩

/-- Every Legendre function satisfying `IsPaperLegendre P ψ` belongs to
`VariationalAnalysis.InGamma0`. -/
theorem isPaperLegendre_inGamma0 {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → EReal} (hψ : IsPaperLegendre P ψ) :
    VariationalAnalysis.InGamma0 ψ := by
  have h := isPaperLegendre_def P ψ ▸ hψ
  have hP_closed : IsClosed P := h.1
  have hP_int : (interior P).Nonempty := h.2.2.1
  have hψ_epi : Convex ℝ {z : EuclideanSpace ℝ (Fin n) × ℝ | ψ z.1 ≤ (z.2 : EReal)} := h.2.2.2.1
  have hψ_out : ∀ q, q ∉ P → ψ q = ⊤ := h.2.2.2.2.1
  have hψ_fin : ∀ q ∈ P, ψ q ≠ ⊥ ∧ ψ q ≠ ⊤ := h.2.2.2.2.2.1
  have hψ_cont : ContinuousOn (fun q ↦ (ψ q).toReal) P := h.2.2.2.2.2.2.1
  rw [VariationalAnalysis.inGamma0_iff, VariationalAnalysis.isProperPotential_iff]
  refine ⟨⟨isPaperLegendre_ne_bot hψ, ?_⟩, ?_, hψ_epi⟩
  · obtain ⟨q₀, hq₀⟩ := hP_int
    exact ⟨q₀, (hψ_fin q₀ (interior_subset hq₀)).2⟩
  · refine lowerSemicontinuous_iff_isClosed_preimage.mpr fun a ↦ ?_
    induction a with
    | top =>
      convert isClosed_univ using 1
      ext q; simp
    | bot =>
      convert isClosed_empty using 1
      ext q
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      exact not_le_of_gt (bot_lt_iff_ne_bot.mpr (isPaperLegendre_ne_bot hψ q))
    | coe r =>
      have heq : ψ ⁻¹' Iic (r : EReal) = P ∩ (fun q ↦ (ψ q).toReal) ⁻¹' Iic r := by
        ext q
        simp only [mem_preimage, mem_Iic, mem_inter_iff]
        constructor
        · intro hle
          have hq_top : ψ q ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top r) hle
          have hqP : q ∈ P := by
            by_contra hnot
            exact hq_top (hψ_out q hnot)
          refine ⟨hqP, ?_⟩
          rw [← EReal.coe_toReal hq_top (isPaperLegendre_ne_bot hψ q), EReal.coe_le_coe_iff] at hle
          exact hle
        · rintro ⟨hqP, hle⟩
          rw [← EReal.coe_toReal (hψ_fin q hqP).2 (hψ_fin q hqP).1, EReal.coe_le_coe_iff]
          exact hle
      rw [heq]
      exact hψ_cont.preimage_isClosed_of_isClosed hP_closed isClosed_Iic

/-- Outside `interior P`, the subdifferential of a Legendre function satisfying
`IsPaperLegendre P ψ` is empty. -/
theorem isPaperLegendre_subdifferential_empty_of_notMem_interior {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} {ψ : EuclideanSpace ℝ (Fin n) → EReal}
    (hψ : IsPaperLegendre P ψ) {q : EuclideanSpace ℝ (Fin n)} (hq : q ∉ interior P) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) ψ q = ∅ := by
  have h := isPaperLegendre_def P ψ ▸ hψ
  have hP_closed : IsClosed P := h.1
  have hP_conv : Convex ℝ P := h.2.1
  have hP_int : (interior P).Nonempty := h.2.2.1
  have hψ_epi : Convex ℝ {z : EuclideanSpace ℝ (Fin n) × ℝ | ψ z.1 ≤ (z.2 : EReal)} := h.2.2.2.1
  have hψ_out : ∀ z, z ∉ P → ψ z = ⊤ := h.2.2.2.2.1
  have hψ_bdry := h.2.2.2.2.2.2.2.2.1
  refine eq_empty_of_forall_notMem fun g hg ↦ ?_
  have hq_top : ψ q ≠ ⊤ :=
    TauCeti.ne_top_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) hg
  have hqP : q ∈ P := by
    by_contra hnot
    exact hq_top (hψ_out q hnot)
  have hq_fr : q ∈ frontier P := by
    rw [frontier, hP_closed.closure_eq]
    exact ⟨hqP, hq⟩
  obtain ⟨r, hr⟩ := hP_int
  have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ⟪r - q, g⟫_ℝ ≤ ⟪gradient (fun z ↦ (ψ z).toReal) (q + t • (r - q)), r - q⟫_ℝ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hxt_int : q + t • (r - q) ∈ interior P :=
      hP_conv.add_smul_sub_mem_interior hqP hr ⟨ht.1, ht.2.le⟩
    have hdiff := isPaperLegendre_differentiableAt hψ hxt_int
    have hxt_top : ψ (q + t • (r - q)) ≠ ⊤ :=
      show q + t • (r - q) ∈ {z | ψ z ≠ ⊤} from
        (isPaperLegendre_effDom_eq hψ).1.symm ▸ interior_subset hxt_int
    have hgrad_mem := TauCeti.gradient_toReal_mem_subdifferential hψ_epi
      (isPaperLegendre_ne_bot hψ) hxt_top hdiff
    have hmono := TauCeti.apply_le_apply_of_mem_subdifferential
      (innerₗ (EuclideanSpace ℝ (Fin n))) hg hgrad_mem
    simp only [innerₗ_apply_apply] at hmono
    rw [show q + t • (r - q) - q = t • (r - q) by abel, real_inner_smul_left,
      real_inner_smul_left] at hmono
    have hle := le_of_mul_le_mul_left hmono ht.1
    exact hle.trans_eq (real_inner_comm _ (r - q))
  have hlt_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ⟪gradient (fun z ↦ (ψ z).toReal) (q + t • (r - q)), r - q⟫_ℝ < ⟪r - q, g⟫_ℝ :=
    ((tendsto_atBot.mp (hψ_bdry q hq_fr r hr)) (⟪r - q, g⟫_ℝ - 1)).mono fun _ ht ↦ by linarith
  obtain ⟨t, ht1, ht2⟩ := (hle_ev.and hlt_ev).exists
  exact not_lt_of_ge ht1 ht2

/-- Every Legendre function satisfying `IsPaperLegendre P ψ` is Legendre in the sense of
`VariationalAnalysis.IsLegendre`. -/
theorem isPaperLegendre_isLegendre {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → EReal} (hψ : IsPaperLegendre P ψ) :
    VariationalAnalysis.IsLegendre ψ := by
  have h := isPaperLegendre_def P ψ ▸ hψ
  have hP_int : (interior P).Nonempty := h.2.2.1
  have hψ_strict : StrictConvexOn ℝ (interior P) (fun q ↦ (ψ q).toReal) := h.2.2.2.2.2.2.2.2.2
  have hGamma0 := isPaperLegendre_inGamma0 hψ
  have hEff := isPaperLegendre_effDom_eq hψ
  have hES : VariationalAnalysis.IsEssentiallySmooth ψ := by
    rw [VariationalAnalysis.isEssentiallySmooth_iff, hEff.2]
    refine ⟨hP_int, fun x g₁ hg₁ g₂ hg₂ ↦ ?_⟩
    by_cases hx : x ∈ interior P
    · have hdom_nhds : ∀ᶠ z in 𝓝 x, ψ z ≠ ⊤ := by
        filter_upwards [isOpen_interior.mem_nhds hx] with z hz
        exact show z ∈ {w | ψ w ≠ ⊤} from hEff.1.symm ▸ interior_subset hz
      have hdiff := isPaperLegendre_differentiableAt hψ hx
      have e1 := TauCeti.gradient_toReal_eq_of_mem_subdifferential hg₁ hdom_nhds hdiff
      have e2 := TauCeti.gradient_toReal_eq_of_mem_subdifferential hg₂ hdom_nhds hdiff
      exact e1.symm.trans e2
    · rw [isPaperLegendre_subdifferential_empty_of_notMem_interior hψ hx] at hg₁
      exact hg₁.elim
  have hESC : VariationalAnalysis.IsEssentiallyStrictlyConvex ψ := by
    rw [hGamma0.isEssentiallyStrictlyConvex_iff_isSetStrictlyMonotone_subdifferential,
      hGamma0.isSetStrictlyMonotone_subdifferential_iff_forall_strictConvexOn]
    intro s hs_conv hs_sub
    have hs_int : s ⊆ interior P := by
      intro x hx
      by_contra hnot
      have hmem := hs_sub hx
      rw [MonotoneOperator.mem_effectiveDomain_iff,
        isPaperLegendre_subdifferential_empty_of_notMem_interior hψ hnot] at hmem
      exact Set.not_nonempty_empty hmem
    exact ⟨hs_conv, fun x hx y hy hxy a b ha hb hab ↦
      hψ_strict.2 (hs_int hx) (hs_int hy) hxy ha hb hab⟩
  exact VariationalAnalysis.isLegendre_iff.mpr ⟨hES, hESC⟩

/-! ### General, Separable, and Euclidean Bregman Divergences -/

/-- Inner-product representation of `bregmanDivEReal P ψ p q` for `p ∈ P` and `q ∈ interior P`. -/
theorem bregmanDivEReal_eq_inner {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → EReal} (hψ : IsPaperLegendre P ψ)
    {p q : EuclideanSpace ℝ (Fin n)} (hp : p ∈ P) (hq : q ∈ interior P) :
    bregmanDivEReal P ψ p q =
      ψ p - ψ q - ((⟪gradient (fun z ↦ (ψ z).toReal) q, p - q⟫_ℝ : ℝ) : EReal) := by
  have h := isPaperLegendre_def P ψ ▸ hψ
  have hψ_fin := h.2.2.2.2.2.1
  have hdiff := isPaperLegendre_differentiableAt hψ hq
  rw [bregmanDivEReal_of_mem hp hq, Optimization.erealBregmanDiv_eq_inner hdiff p,
    ← EReal.coe_toReal (hψ_fin p hp).2 (hψ_fin p hp).1,
    ← EReal.coe_toReal (hψ_fin q (interior_subset hq)).2 (hψ_fin q (interior_subset hq)).1]
  simp only [EReal.toReal_coe, ← EReal.coe_sub]

/-- Real-valued inner-product representation of `(bregmanDivEReal P ψ p q).toReal` for
`p ∈ P` and `q ∈ interior P`. -/
theorem bregmanDivEReal_toReal_eq_inner {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → EReal} (hψ : IsPaperLegendre P ψ)
    {p q : EuclideanSpace ℝ (Fin n)} (hp : p ∈ P) (hq : q ∈ interior P) :
    (bregmanDivEReal P ψ p q).toReal =
      (ψ p).toReal - (ψ q).toReal - ⟪gradient (fun z ↦ (ψ z).toReal) q, p - q⟫_ℝ := by
  rw [bregmanDivEReal_of_mem hp hq, EReal.toReal_coe,
    Optimization.erealBregmanDiv_eq_inner (isPaperLegendre_differentiableAt hψ hq) p]

/-- Extended-real Bregman divergence `bregmanDivEReal P ψ p q` is everywhere nonnegative. -/
theorem bregmanDivEReal_nonneg {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → EReal} (hψ : IsPaperLegendre P ψ)
    (p q : EuclideanSpace ℝ (Fin n)) :
    0 ≤ bregmanDivEReal P ψ p q := by
  by_cases hmem : p ∈ P ∧ q ∈ interior P
  · rw [bregmanDivEReal_of_mem hmem.1 hmem.2, EReal.coe_nonneg]
    have hEff := isPaperLegendre_effDom_eq hψ
    exact Optimization.erealBregmanDiv_nonneg_of_isLegendre (isPaperLegendre_inGamma0 hψ)
      (isPaperLegendre_isLegendre hψ) (hEff.1.symm ▸ hmem.1) (hEff.2.symm ▸ hmem.2)
  · rw [bregmanDivEReal_of_notMem hmem]
    exact le_top

/-- Nonnegativity of `(bregmanDivEReal P ψ p q).toReal`. -/
theorem bregmanDivEReal_toReal_nonneg {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → EReal} (hψ : IsPaperLegendre P ψ)
    (p q : EuclideanSpace ℝ (Fin n)) :
    0 ≤ (bregmanDivEReal P ψ p q).toReal :=
  EReal.toReal_nonneg (bregmanDivEReal_nonneg hψ p q)

/-- Diagonal vanishing of `bregmanDivEReal` on `interior P`. -/
@[simp]
theorem bregmanDivEReal_self {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → EReal} {q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ interior P) :
    bregmanDivEReal P ψ q q = 0 := by
  rw [bregmanDivEReal_of_mem (interior_subset hq) hq, Optimization.erealBregmanDiv_self,
    EReal.coe_zero]

/-- Definiteness of `bregmanDivEReal`: for `q ∈ interior P`, `bregmanDivEReal P ψ p q = 0` iff
`p = q`. -/
theorem bregmanDivEReal_eq_zero_iff {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → EReal} (hψ : IsPaperLegendre P ψ)
    {p q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ interior P) :
    bregmanDivEReal P ψ p q = 0 ↔ p = q := by
  refine ⟨fun hzero ↦ ?_, fun heq ↦ by rw [heq, bregmanDivEReal_self hq]⟩
  by_cases hp : p ∈ P
  · rw [bregmanDivEReal_of_mem hp hq, EReal.coe_eq_zero] at hzero
    have hEff := isPaperLegendre_effDom_eq hψ
    exact (Optimization.erealBregmanDiv_eq_zero_iff_of_isLegendre (isPaperLegendre_inGamma0 hψ)
      (isPaperLegendre_isLegendre hψ) (hEff.1.symm ▸ hp) (hEff.2.symm ▸ hq)).mp hzero
  · rw [bregmanDivEReal_of_notMem (fun h ↦ hp h.1)] at hzero
    exact absurd hzero EReal.zero_ne_top.symm

/-- Definiteness of `(bregmanDivEReal P ψ p q).toReal` for `p ∈ P` and `q ∈ interior P`. -/
theorem bregmanDivEReal_toReal_eq_zero_iff {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → EReal} (hψ : IsPaperLegendre P ψ)
    {p q : EuclideanSpace ℝ (Fin n)} (hp : p ∈ P) (hq : q ∈ interior P) :
    (bregmanDivEReal P ψ p q).toReal = 0 ↔ p = q := by
  rw [bregmanDivEReal_of_mem hp hq, EReal.toReal_coe]
  have hEff := isPaperLegendre_effDom_eq hψ
  exact Optimization.erealBregmanDiv_eq_zero_iff_of_isLegendre (isPaperLegendre_inGamma0 hψ)
    (isPaperLegendre_isLegendre hψ) (hEff.1.symm ▸ hp) (hEff.2.symm ▸ hq)

/-- Three-point identity for `bregmanDivEReal` at `s ∈ P` and `q, r ∈ interior P`. -/
theorem bregmanDivEReal_three_point {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → EReal} (hψ : IsPaperLegendre P ψ)
    {s q r : EuclideanSpace ℝ (Fin n)} (hs : s ∈ P) (hq : q ∈ interior P) (hr : r ∈ interior P) :
    bregmanDivEReal P ψ s q + bregmanDivEReal P ψ q r =
      bregmanDivEReal P ψ s r +
        ((⟪gradient (fun z ↦ (ψ z).toReal) r - gradient (fun z ↦ (ψ z).toReal) q,
          s - q⟫_ℝ : ℝ) : EReal) := by
  rw [bregmanDivEReal_of_mem hs hq, bregmanDivEReal_of_mem (interior_subset hq) hr,
    bregmanDivEReal_of_mem hs hr, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  have h3 := Optimization.erealBregmanDiv_three_point
    (isPaperLegendre_differentiableAt hψ hq) (isPaperLegendre_differentiableAt hψ hr) s
  rw [show gradient (fun z ↦ (ψ z).toReal) r - gradient (fun z ↦ (ψ z).toReal) q =
      -(gradient (fun z ↦ (ψ z).toReal) q - gradient (fun z ↦ (ψ z).toReal) r) by abel,
    inner_neg_left]
  linarith

/-- Real-valued three-point identity for `(bregmanDivEReal P ψ _ _).toReal` at `s ∈ P` and
`q, r ∈ interior P`. -/
theorem bregmanDivEReal_toReal_three_point {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → EReal} (hψ : IsPaperLegendre P ψ)
    {s q r : EuclideanSpace ℝ (Fin n)} (hs : s ∈ P) (hq : q ∈ interior P) (hr : r ∈ interior P) :
    (bregmanDivEReal P ψ s q).toReal + (bregmanDivEReal P ψ q r).toReal =
      (bregmanDivEReal P ψ s r).toReal +
        ⟪gradient (fun z ↦ (ψ z).toReal) r - gradient (fun z ↦ (ψ z).toReal) q, s - q⟫_ℝ := by
  have h := bregmanDivEReal_three_point hψ hs hq hr
  rw [bregmanDivEReal_of_mem hs hq, bregmanDivEReal_of_mem (interior_subset hq) hr,
    bregmanDivEReal_of_mem hs hr, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h
  rw [bregmanDivEReal_of_mem hs hq, bregmanDivEReal_of_mem (interior_subset hq) hr,
    bregmanDivEReal_of_mem hs hr, EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe]
  exact h

/-- Local separable Bregman divergence identity: if `ψ` agrees with `∑ i, ψi i (z i)` at `p`
and on a neighborhood of `q`, and each `ψi i` is differentiable at `q i`, then
`Optimization.erealBregmanDiv ψ p q = bregmanDivSep ψi p q`. -/
theorem erealBregmanDiv_sep_of_eventually {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → EReal}
    {ψi : Fin n → ℝ → ℝ} {p q : EuclideanSpace ℝ (Fin n)}
    (hp : ψ p = ((∑ i : Fin n, ψi i (p i) : ℝ) : EReal))
    (hq_ev : ∀ᶠ z in 𝓝 q, ψ z = ((∑ i : Fin n, ψi i (z i) : ℝ) : EReal))
    (hderiv : ∀ i : Fin n, DifferentiableAt ℝ (ψi i) (q i)) :
    Optimization.erealBregmanDiv ψ p q = bregmanDivSep ψi p q := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ∑ i : Fin n, ψi i (z i)
  let L : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap
  have hL : ∀ i v, L i v = v i := fun _ _ ↦ rfl
  have hg_fderiv : HasFDerivAt g (∑ i : Fin n, deriv (ψi i) (q i) • L i) q := by
    have hcomp : ∀ i : Fin n,
        HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ψi i (z i))
          (deriv (ψi i) (q i) • L i) q := fun i ↦ by
      have hc := (hderiv i).hasDerivAt.comp_hasFDerivAt q (L i).hasFDerivAt
      simpa only [Function.comp_def, hL, smul_eq_mul] using hc
    simpa only [g] using HasFDerivAt.fun_sum fun i _ ↦ hcomp i
  let vgrad : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ deriv (ψi i) (q i))
  have hg_grad : HasGradientAt g vgrad q := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hg_fderiv using 1
    ext w
    simp only [InnerProductSpace.toDual_apply_apply, sum_apply, smul_apply, smul_eq_mul, hL,
      PiLp.inner_apply, vgrad, Real.inner_apply]
  have htoReal_ev : (fun z ↦ (ψ z).toReal) =ᶠ[𝓝 q] g := by
    filter_upwards [hq_ev] with z hz
    rw [hz, EReal.toReal_coe]
  have hgrad_ψ : HasGradientAt (fun z ↦ (ψ z).toReal) vgrad q :=
    hg_grad.congr_of_eventuallyEq htoReal_ev
  rw [Optimization.erealBregmanDiv_eq_inner hgrad_ψ.differentiableAt p, hgrad_ψ.gradient,
    hp, hq_ev.self_of_nhds, EReal.toReal_coe, EReal.toReal_coe, bregmanDivSep_def]
  have hinner : ⟪vgrad, p - q⟫_ℝ = ∑ i : Fin n, deriv (ψi i) (q i) * (p i - q i) := by
    simp only [PiLp.inner_apply, vgrad, PiLp.sub_apply, Real.inner_apply]
  rw [hinner, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]

/-- Separable Bregman divergence identity: when `ψ q = (∑ i, ψi i (q i) : EReal)` everywhere
and each `ψi i` is differentiable at `q i`, `Optimization.erealBregmanDiv ψ p q` equals
`bregmanDivSep ψi p q`. -/
theorem erealBregmanDiv_sep {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → EReal}
    {ψi : Fin n → ℝ → ℝ} (hψ : ∀ z, ψ z = ((∑ i : Fin n, ψi i (z i) : ℝ) : EReal))
    {p q : EuclideanSpace ℝ (Fin n)} (hderiv : ∀ i : Fin n, DifferentiableAt ℝ (ψi i) (q i)) :
    Optimization.erealBregmanDiv ψ p q = bregmanDivSep ψi p q :=
  erealBregmanDiv_sep_of_eventually (hψ p) (Eventually.of_forall hψ) hderiv

/-- Sum-of-squares form of `bregmanDivSep` for the shifted quadratic generator
`ψi _ x = (1 / 2 : ℝ) * (x - 1) ^ 2`. -/
theorem bregmanDivSep_half_sub_one_sq_eq_sum {n : ℕ} (p q : EuclideanSpace ℝ (Fin n)) :
    bregmanDivSep (fun _ x ↦ (1 / 2 : ℝ) * (x - 1) ^ 2) p q =
      (1 / 2 : ℝ) * ∑ i : Fin n, (p i - q i) ^ 2 := by
  rw [bregmanDivSep_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - 1) ^ 2) (q i - 1) (q i) := by
    have hsub : HasDerivAt (fun x : ℝ ↦ x - 1) 1 (q i) := (hasDerivAt_id (q i)).sub_const 1
    have hmul := (hsub.pow 2).const_mul (1 / 2 : ℝ)
    convert hmul using 1
    norm_num
    ring
  rw [hd.deriv]
  ring

/-- Euclidean squared-norm form of `bregmanDivSep` for `ψi _ x = (1 / 2 : ℝ) * (x - 1) ^ 2`. -/
theorem bregmanDivSep_half_sub_one_sq {n : ℕ} (p q : EuclideanSpace ℝ (Fin n)) :
    bregmanDivSep (fun _ x ↦ (1 / 2 : ℝ) * (x - 1) ^ 2) p q = (1 / 2 : ℝ) * ‖p - q‖ ^ 2 := by
  rw [bregmanDivSep_half_sub_one_sq_eq_sum, EuclideanSpace.norm_sq_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Specialization of `Optimization.erealBregmanDiv` to `VariationalAnalysis.halfNormSq` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem erealBregmanDiv_halfNormSq_eq {n : ℕ} (p q : EuclideanSpace ℝ (Fin n)) :
    Optimization.erealBregmanDiv
        (VariationalAnalysis.halfNormSq : EuclideanSpace ℝ (Fin n) → EReal) p q =
      (1 / 2 : ℝ) * ‖p - q‖ ^ 2 :=
  Optimization.erealBregmanDiv_halfNormSq p q

/-- Specialization of `bregmanDivEReal Set.univ` to `VariationalAnalysis.halfNormSq` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem bregmanDivEReal_halfNormSq_eq {n : ℕ} (p q : EuclideanSpace ℝ (Fin n)) :
    bregmanDivEReal Set.univ
        (VariationalAnalysis.halfNormSq : EuclideanSpace ℝ (Fin n) → EReal) p q =
      (((1 / 2 : ℝ) * ‖p - q‖ ^ 2 : ℝ) : EReal) := by
  rw [bregmanDivEReal_of_mem (mem_univ p) (by rw [interior_univ]; exact mem_univ q),
    erealBregmanDiv_halfNormSq_eq]

/-! ### Bregman Proximal Point Convergence -/

/-- Step 1 of the Bregman proximal point convergence proof: any minimizer `qNext ∈ Q` of
`z ↦ (γ : EReal) * φ z + bregmanDivEReal P ψ z qCur` over `Q` satisfies `φ qNext ≤ φ qCur`
whenever `qCur ∈ Q ∩ interior P` and `0 < γ`. -/
theorem bregman_prox_step_descent {n : ℕ} {P Q : Set (EuclideanSpace ℝ (Fin n))}
    {ψ φ : EuclideanSpace ℝ (Fin n) → EReal} (hψ : IsPaperLegendre P ψ)
    {γ : ℝ} (hγ : 0 < γ) {qCur qNext : EuclideanSpace ℝ (Fin n)}
    (hqCur_Q : qCur ∈ Q) (hqCur_int : qCur ∈ interior P)
    (hmin : IsMinOn (fun z ↦ (γ : EReal) * φ z + bregmanDivEReal P ψ z qCur) Q qNext) :
    φ qNext ≤ φ qCur := by
  rcases eq_or_ne (φ qNext) ⊥ with hbot | hnbot
  · rw [hbot]; exact bot_le
  rcases eq_or_ne (φ qCur) ⊤ with htop | _
  · rw [htop]; exact le_top
  have hle_min := isMinOn_iff.mp hmin qCur hqCur_Q
  rw [bregmanDivEReal_self hqCur_int, add_zero] at hle_min
  have hmul_nbot : (γ : EReal) * φ qNext ≠ ⊥ := by
    cases hqN : φ qNext with
    | bot => exact absurd hqN hnbot
    | top => rw [EReal.coe_mul_top_of_pos hγ]; exact top_ne_bot
    | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
  have hdiv_nonneg : 0 ≤ bregmanDivEReal P ψ qNext qCur :=
    bregmanDivEReal_nonneg hψ qNext qCur
  have hstep : (γ : EReal) * φ qNext ≤ (γ : EReal) * φ qCur := by
    calc (γ : EReal) * φ qNext
        = (γ : EReal) * φ qNext + 0 := (add_zero _).symm
      _ ≤ (γ : EReal) * φ qNext + bregmanDivEReal P ψ qNext qCur :=
          add_le_add_right hdiv_nonneg _
      _ ≤ (γ : EReal) * φ qCur := hle_min
  exact (EReal.coe_mul_le_coe_mul_iff hγ _ _).mp hstep

/-- Step 2 of the Bregman proximal point convergence proof (first-order variational inequality
for the proximal subproblem): for convex `Q ⊆ P`, convex `φ`, `qCur ∈ interior P`, and
`qNext ∈ Q ∩ interior P` minimizing `z ↦ (γ : EReal) * φ z + bregmanDivEReal P ψ z qCur` on `Q`,
every `s ∈ Q` with `φ s ≠ ⊤` satisfies
`⟪∇ψ(qCur) - ∇ψ(qNext), s - qNext⟫_ℝ ≤ γ * (φ(s) - φ(qNext))`. -/
theorem bregman_prox_variational_ineq {n : ℕ} {P Q : Set (EuclideanSpace ℝ (Fin n))}
    {ψ φ : EuclideanSpace ℝ (Fin n) → EReal} (hψ : IsPaperLegendre P ψ)
    (hQ_sub : Q ⊆ P) (hQ_conv : Convex ℝ Q)
    (hφ_conv : Convex ℝ {z : EuclideanSpace ℝ (Fin n) × ℝ | φ z.1 ≤ (z.2 : EReal)})
    (hφ_bot : ∀ z, φ z ≠ ⊥) {γ : ℝ} (hγ : 0 < γ)
    {qCur qNext : EuclideanSpace ℝ (Fin n)} (hqCur : qCur ∈ interior P)
    (hqNext_Q : qNext ∈ Q) (hqNext_int : qNext ∈ interior P)
    (hmin : IsMinOn (fun z ↦ (γ : EReal) * φ z + bregmanDivEReal P ψ z qCur) Q qNext)
    (hqNext_top : φ qNext ≠ ⊤) {s : EuclideanSpace ℝ (Fin n)} (hs_Q : s ∈ Q)
    (hs_top : φ s ≠ ⊤) :
    ⟪gradient (fun z ↦ (ψ z).toReal) qCur - gradient (fun z ↦ (ψ z).toReal) qNext,
        s - qNext⟫_ℝ ≤
      γ * ((φ s).toReal - (φ qNext).toReal) := by
  let g : ℝ → ℝ := fun t ↦ Optimization.erealBregmanDiv ψ (qNext + t • (s - qNext)) qCur
  have hgrad_D : HasGradientAt (fun z ↦ Optimization.erealBregmanDiv ψ z qCur)
      (gradient (fun z ↦ (ψ z).toReal) qNext - gradient (fun z ↦ (ψ z).toReal) qCur) qNext := by
    have hEff := isPaperLegendre_effDom_eq hψ
    exact Optimization.hasGradientAt_erealBregmanDiv_left (isPaperLegendre_inGamma0 hψ)
      (isPaperLegendre_isLegendre hψ) (hEff.2.symm ▸ hqNext_int) (hEff.2.symm ▸ hqCur)
  have hg_deriv : HasDerivAt g
      ⟪gradient (fun z ↦ (ψ z).toReal) qNext - gradient (fun z ↦ (ψ z).toReal) qCur,
        s - qNext⟫_ℝ 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ qNext + t • (s - qNext)) (s - qNext) (0 : ℝ) := by
      have hsmul : HasDerivAt (fun t : ℝ ↦ t • (s - qNext)) ((1 : ℝ) • (s - qNext)) (0 : ℝ) :=
        (hasDerivAt_id (0 : ℝ)).smul_const (s - qNext)
      rw [one_smul] at hsmul
      exact hsmul.const_add qNext
    have hgrad_D0 : HasFDerivAt (fun z ↦ Optimization.erealBregmanDiv ψ z qCur)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (gradient (fun z ↦ (ψ z).toReal) qNext - gradient (fun z ↦ (ψ z).toReal) qCur))
        (qNext + (0 : ℝ) • (s - qNext)) := by
      simpa only [zero_smul, add_zero] using hgrad_D.hasFDerivAt
    have hcomp := hgrad_D0.comp_hasDerivAt (0 : ℝ) hline
    simpa only [g, Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
  have hslope_lim : Tendsto (fun t : ℝ ↦ (g t - g 0) / t) (𝓝[>] 0)
      (𝓝 ⟪gradient (fun z ↦ (ψ z).toReal) qNext - gradient (fun z ↦ (ψ z).toReal) qCur,
        s - qNext⟫_ℝ) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hg_deriv).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) (t := {0}ᶜ) fun _ hx ↦ ne_of_gt hx)
    rw [slope_fun_def_field] at h
    simpa only [sub_zero] using h
  have hbound_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      -(γ * ((φ s).toReal - (φ qNext).toReal)) ≤ (g t - g 0) / t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    let zt := qNext + t • (s - qNext)
    have hzt_eq : zt = (1 - t) • qNext + t • s := by
      simp only [zt, sub_smul, one_smul, smul_sub]
      abel
    have hzt_Q : zt ∈ Q := by
      rw [hzt_eq]
      exact hQ_conv hqNext_Q hs_Q (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hzt_P : zt ∈ P := hQ_sub hzt_Q
    have hφ_zt := TauCeti.le_coe_of_convex_epigraph hφ_conv hqNext_top hs_top
      (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [← hzt_eq] at hφ_zt
    have hmin_zt := isMinOn_iff.mp hmin zt hzt_Q
    have hcomb : (γ : EReal) * φ qNext + bregmanDivEReal P ψ qNext qCur ≤
        (γ : EReal) * (((1 - t) * (φ qNext).toReal + t * (φ s).toReal : ℝ) : EReal) +
          bregmanDivEReal P ψ zt qCur :=
      hmin_zt.trans (add_le_add_left ((EReal.coe_mul_le_coe_mul_iff hγ _ _).mpr hφ_zt) _)
    rw [bregmanDivEReal_of_mem (interior_subset hqNext_int) hqCur,
      bregmanDivEReal_of_mem hzt_P hqCur,
      ← EReal.coe_toReal hqNext_top (hφ_bot qNext), EReal.toReal_coe,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hcomb
    have hdiff : -(γ * t * ((φ s).toReal - (φ qNext).toReal)) ≤ g t - g 0 := by
      have hg0 : g 0 = Optimization.erealBregmanDiv ψ qNext qCur := by
        simp only [g, zero_smul, add_zero]
      have hgt : g t = Optimization.erealBregmanDiv ψ zt qCur := rfl
      rw [hg0, hgt]
      linarith
    rw [le_div_iff₀ ht.1]
    linarith
  have hlim_le : -(γ * ((φ s).toReal - (φ qNext).toReal)) ≤
      ⟪gradient (fun z ↦ (ψ z).toReal) qNext - gradient (fun z ↦ (ψ z).toReal) qCur,
        s - qNext⟫_ℝ :=
    ge_of_tendsto hslope_lim hbound_ev
  rw [show gradient (fun z ↦ (ψ z).toReal) qCur - gradient (fun z ↦ (ψ z).toReal) qNext =
      -(gradient (fun z ↦ (ψ z).toReal) qNext - gradient (fun z ↦ (ψ z).toReal) qCur) by abel,
    inner_neg_left]
  linarith

private lemma legendreProx_setup {n : ℕ} {P Q : Set (EuclideanSpace ℝ (Fin n))}
    {ψ φ : EuclideanSpace ℝ (Fin n) → EReal} (hψ : IsPaperLegendre P ψ)
    (hQ_closed : IsClosed Q) (hQ_conv : Convex ℝ Q) (hφ : VariationalAnalysis.InGamma0 φ)
    (hdom : ({z | φ z ≠ ⊤} ∩ Q ∩ interior P).Nonempty) :
    VariationalAnalysis.InGamma0 (φ + Optimization.erealIndicator Q) ∧
      ({x | (φ + Optimization.erealIndicator Q) x ≠ ⊤} ∩
        interior {z | ψ z ≠ ⊤}).Nonempty := by
  have hEff := isPaperLegendre_effDom_eq hψ
  obtain ⟨z₀, ⟨hz₀_φ, hz₀_Q⟩, hz₀_int⟩ := hdom
  have hInd := inGamma0_erealIndicator ⟨z₀, hz₀_Q⟩ hQ_closed hQ_conv
  have hφQ : VariationalAnalysis.InGamma0 (φ + Optimization.erealIndicator Q) :=
    hφ.add_of_exists_ne_top hInd
      ⟨z₀, hz₀_φ, by rw [Optimization.erealIndicator_of_mem hz₀_Q]; exact EReal.zero_ne_top⟩
  refine ⟨hφQ, z₀, ?_, hEff.2.symm ▸ hz₀_int⟩
  simp only [mem_ofPred_eq, Pi.add_apply, Optimization.erealIndicator_of_mem hz₀_Q, add_zero]
  exact hz₀_φ

/-- Instantiation of `bregman_prox_variational_ineq` via `Optimization.subdiff_mem_of_legendreProx`
when `ψ` is supercoercive and `qNext = Optimization.legendreProx ψ (φ + erealIndicator Q) γ qCur`.
-/
theorem bregman_prox_variational_ineq_of_legendreProx {n : ℕ}
    {P Q : Set (EuclideanSpace ℝ (Fin n))} {ψ φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hψ : IsPaperLegendre P ψ) (hsup : VariationalAnalysis.IsSupercoercive ψ)
    (hQ_closed : IsClosed Q) (hQ_conv : Convex ℝ Q)
    (hφ : VariationalAnalysis.InGamma0 φ)
    (hdom : ({z | φ z ≠ ⊤} ∩ Q ∩ interior P).Nonempty)
    {γ : ℝ} (hγ : 0 < γ) {qCur : EuclideanSpace ℝ (Fin n)} (hqCur : qCur ∈ interior P)
    {s : EuclideanSpace ℝ (Fin n)} (hs_Q : s ∈ Q) (hs_top : φ s ≠ ⊤) :
    let qNext := Optimization.legendreProx ψ (φ + Optimization.erealIndicator Q) γ qCur
    ⟪gradient (fun z ↦ (ψ z).toReal) qCur - gradient (fun z ↦ (ψ z).toReal) qNext,
        s - qNext⟫_ℝ ≤
      γ * ((φ s).toReal - (φ qNext).toReal) := by
  intro qNext
  have hEff := isPaperLegendre_effDom_eq hψ
  obtain ⟨hφQ, hdom'⟩ := legendreProx_setup hψ hQ_closed hQ_conv hφ hdom
  have hsub : γ⁻¹ • (gradient (fun z ↦ (ψ z).toReal) qCur -
      gradient (fun z ↦ (ψ z).toReal) qNext) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (φ + Optimization.erealIndicator Q) qNext :=
    Optimization.subdiff_mem_of_legendreProx (isPaperLegendre_inGamma0 hψ)
      (isPaperLegendre_isLegendre hψ) hsup hφQ hdom' (hEff.2.symm ▸ hqCur) hγ
  have hqNext_dom : qNext ∈ {x | (φ + Optimization.erealIndicator Q) x ≠ ⊤} :=
    Optimization.legendreProx_mem_effDom (isPaperLegendre_inGamma0 hψ)
      (isPaperLegendre_isLegendre hψ) hsup hφQ hdom' (hEff.2.symm ▸ hqCur) hγ
  simp only [mem_ofPred_eq, Pi.add_apply] at hqNext_dom
  have hqNext_Q : qNext ∈ Q := by
    by_contra hnot
    apply hqNext_dom
    rw [Optimization.erealIndicator_of_notMem hnot,
      EReal.add_top_of_ne_bot (hφ.ne_bot qNext)]
  have hs_sum_top : (φ + Optimization.erealIndicator Q) s ≠ ⊤ := by
    simp only [Pi.add_apply, Optimization.erealIndicator_of_mem hs_Q, add_zero]
    exact hs_top
  have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
    (innerₗ (EuclideanSpace ℝ (Fin n))) hsub hs_sum_top
  simp only [Pi.add_apply, Optimization.erealIndicator_of_mem hqNext_Q,
    Optimization.erealIndicator_of_mem hs_Q, add_zero, innerₗ_apply_apply,
    real_inner_smul_right] at hle
  rw [real_inner_comm] at hle
  have hmul := mul_le_mul_of_nonneg_left hle hγ.le
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul] at hmul
  linarith

/-- One-step Fejér descent inequality for a Bregman proximal step:
`D_ψ(s, qNext) + D_ψ(qNext, qCur) ≤ D_ψ(s, qCur) + γ * (φ(s) - φ(qNext))` for `s ∈ Q` with
`φ s ≠ ⊤`. -/
theorem bregman_prox_one_step_fejer {n : ℕ} {P Q : Set (EuclideanSpace ℝ (Fin n))}
    {ψ φ : EuclideanSpace ℝ (Fin n) → EReal} (hψ : IsPaperLegendre P ψ)
    (hQ_sub : Q ⊆ P) (hQ_conv : Convex ℝ Q) (hφ : VariationalAnalysis.InGamma0 φ)
    {γ : ℝ} (hγ : 0 < γ) {qCur qNext : EuclideanSpace ℝ (Fin n)}
    (hqCur : qCur ∈ interior P) (hqNext_Q : qNext ∈ Q) (hqNext_int : qNext ∈ interior P)
    (hmin : IsMinOn (fun z ↦ (γ : EReal) * φ z + bregmanDivEReal P ψ z qCur) Q qNext)
    {s : EuclideanSpace ℝ (Fin n)} (hs_Q : s ∈ Q) (hs_top : φ s ≠ ⊤) :
    (bregmanDivEReal P ψ s qNext).toReal + (bregmanDivEReal P ψ qNext qCur).toReal ≤
      (bregmanDivEReal P ψ s qCur).toReal + γ * ((φ s).toReal - (φ qNext).toReal) := by
  have hqNext_top : φ qNext ≠ ⊤ := by
    intro htop
    have hle := isMinOn_iff.mp hmin s hs_Q
    rw [htop, EReal.coe_mul_top_of_pos hγ,
      EReal.top_add_of_ne_bot (ne_bot_of_gt
        ((EReal.bot_lt_coe 0).trans_le (bregmanDivEReal_nonneg hψ qNext qCur))),
      top_le_iff] at hle
    have hdiv_top : bregmanDivEReal P ψ s qCur ≠ ⊤ := by
      rw [bregmanDivEReal_of_mem (hQ_sub hs_Q) hqCur]; exact EReal.coe_ne_top _
    have hmul_top : (γ : EReal) * φ s ≠ ⊤ := by
      rw [← EReal.coe_toReal hs_top (hφ.ne_bot s), ← EReal.coe_mul]; exact EReal.coe_ne_top _
    exact EReal.add_ne_top hmul_top hdiv_top hle
  have hvi := bregman_prox_variational_ineq hψ hQ_sub hQ_conv hφ.convex_epigraph hφ.ne_bot hγ
    hqCur hqNext_Q hqNext_int hmin hqNext_top hs_Q hs_top
  have h3 := bregmanDivEReal_toReal_three_point hψ (hQ_sub hs_Q) hqNext_int hqCur
  linarith

private lemma bregman_prox_iterates_finite {n : ℕ} {P Q : Set (EuclideanSpace ℝ (Fin n))}
    {ψ φ : EuclideanSpace ℝ (Fin n) → EReal} (hψ : IsPaperLegendre P ψ)
    (hQ_sub : Q ⊆ P) (hφ : VariationalAnalysis.InGamma0 φ)
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) {q : ℕ → EuclideanSpace ℝ (Fin n)}
    (hq0 : q 0 ∈ interior P)
    (hq : ∀ k, q (k + 1) ∈ Q ∩ interior P ∧
      IsMinOn (fun z ↦ (γ k : EReal) * φ z + bregmanDivEReal P ψ z (q k)) Q (q (k + 1)))
    {qStar : EuclideanSpace ℝ (Fin n)} (hqStar_Q : qStar ∈ Q) (hqStar_top : φ qStar ≠ ⊤)
    (k : ℕ) : φ (q (k + 1)) ≠ ⊤ := by
  have hqk_int : q k ∈ interior P := by
    cases k with
    | zero => exact hq0
    | succ m => exact (hq m).1.2
  intro htop
  have hle := isMinOn_iff.mp (hq k).2 qStar hqStar_Q
  rw [htop, EReal.coe_mul_top_of_pos (hγ k),
    EReal.top_add_of_ne_bot (ne_bot_of_gt
      ((EReal.bot_lt_coe 0).trans_le (bregmanDivEReal_nonneg hψ (q (k + 1)) (q k)))),
    top_le_iff] at hle
  have hdiv_top : bregmanDivEReal P ψ qStar (q k) ≠ ⊤ := by
    rw [bregmanDivEReal_of_mem (hQ_sub hqStar_Q) hqk_int]; exact EReal.coe_ne_top _
  have hmul_top : (γ k : EReal) * φ qStar ≠ ⊤ := by
    rw [← EReal.coe_toReal hqStar_top (hφ.ne_bot qStar), ← EReal.coe_mul]
    exact EReal.coe_ne_top _
  exact EReal.add_ne_top hmul_top hdiv_top hle

private lemma bregman_prox_iterates_antitone_succ {n : ℕ} {P Q : Set (EuclideanSpace ℝ (Fin n))}
    {ψ φ : EuclideanSpace ℝ (Fin n) → EReal} (hψ : IsPaperLegendre P ψ)
    (hQ_sub : Q ⊆ P) (hφ : VariationalAnalysis.InGamma0 φ)
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) {q : ℕ → EuclideanSpace ℝ (Fin n)}
    (hq0 : q 0 ∈ interior P)
    (hq : ∀ k, q (k + 1) ∈ Q ∩ interior P ∧
      IsMinOn (fun z ↦ (γ k : EReal) * φ z + bregmanDivEReal P ψ z (q k)) Q (q (k + 1)))
    {qStar : EuclideanSpace ℝ (Fin n)} (hqStar_Q : qStar ∈ Q) (hqStar_top : φ qStar ≠ ⊤) :
    Antitone (fun k ↦ (φ (q (k + 1))).toReal) := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  have hdesc := bregman_prox_step_descent hψ (hγ (m + 1)) (hq m).1.1 (hq m).1.2 (hq (m + 1)).2
  exact EReal.toReal_le_toReal hdesc (hφ.ne_bot _)
    (bregman_prox_iterates_finite hψ hQ_sub hφ hγ hq0 hq hqStar_Q hqStar_top m)

/-- Non-asymptotic $O(1 / \sum_{i=0}^{k-1} \gamma_i)$ objective-value convergence bound for
the Bregman proximal point method (holding for any comparison point `qStar ∈ Q` with
`φ qStar ≠ ⊤`, and in particular any minimizer of `φ` on `Q`). -/
theorem bregmanConvergence {n : ℕ} {P Q : Set (EuclideanSpace ℝ (Fin n))}
    {ψ φ : EuclideanSpace ℝ (Fin n) → EReal} (hψ : IsPaperLegendre P ψ)
    (hQ_sub : Q ⊆ P) (hQ_conv : Convex ℝ Q) (hφ : VariationalAnalysis.InGamma0 φ)
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) {q : ℕ → EuclideanSpace ℝ (Fin n)}
    (hq0 : q 0 ∈ interior P)
    (hq : ∀ k, q (k + 1) ∈ Q ∩ interior P ∧
      IsMinOn (fun z ↦ (γ k : EReal) * φ z + bregmanDivEReal P ψ z (q k)) Q (q (k + 1)))
    {qStar : EuclideanSpace ℝ (Fin n)} (hqStar_Q : qStar ∈ Q) (hqStar_top : φ qStar ≠ ⊤) :
    ∀ k ≥ 1,
      (φ (q k)).toReal - (φ qStar).toReal ≤
        (bregmanDivEReal P ψ qStar (q 0)).toReal / ∑ i ∈ Finset.range k, γ i := by
  intro k hk1
  have hanti := bregman_prox_iterates_antitone_succ hψ hQ_sub hφ hγ hq0 hq hqStar_Q hqStar_top
  have hstep_ineq : ∀ j ∈ Finset.range k,
      (bregmanDivEReal P ψ qStar (q (j + 1))).toReal -
        (bregmanDivEReal P ψ qStar (q j)).toReal ≤
        γ j * ((φ qStar).toReal - (φ (q k)).toReal) := by
    intro j hj
    have hqj_int : q j ∈ interior P := by
      cases j with
      | zero => exact hq0
      | succ m => exact (hq m).1.2
    have hfejer := bregman_prox_one_step_fejer hψ hQ_sub hQ_conv hφ (hγ j) hqj_int
      (hq j).1.1 (hq j).1.2 (hq j).2 hqStar_Q hqStar_top
    have hdiv_nn : 0 ≤ (bregmanDivEReal P ψ (q (j + 1)) (q j)).toReal :=
      bregmanDivEReal_toReal_nonneg hψ (q (j + 1)) (q j)
    have hj_le : k - 1 ≥ j := by
      rw [Finset.mem_range] at hj
      omega
    have hφ_mono : (φ (q k)).toReal ≤ (φ (q (j + 1))).toReal := by
      have hk_eq : k = (k - 1) + 1 := by omega
      rw [hk_eq]
      exact hanti hj_le
    have hmul : γ j * ((φ qStar).toReal - (φ (q (j + 1))).toReal) ≤
        γ j * ((φ qStar).toReal - (φ (q k)).toReal) :=
      mul_le_mul_of_nonneg_left (by linarith) (hγ j).le
    linarith
  have hsum := Finset.sum_le_sum hstep_ineq
  rw [Finset.sum_range_sub (fun j ↦ (bregmanDivEReal P ψ qStar (q j)).toReal) k,
    ← Finset.sum_mul] at hsum
  have hDk_nn : 0 ≤ (bregmanDivEReal P ψ qStar (q k)).toReal :=
    bregmanDivEReal_toReal_nonneg hψ qStar (q k)
  have hsum_pos : 0 < ∑ i ∈ Finset.range k, γ i :=
    Finset.sum_pos (fun i _ ↦ hγ i) ⟨0, Finset.mem_range.mpr hk1⟩
  rw [le_div_iff₀ hsum_pos]
  nlinarith

/-- Interior-iterate property (Property 2) for `Optimization.legendreProx` restricted to `Q`:
when `Q ⊆ P` is closed convex and intersects `{z | φ z ≠ ⊤} ∩ interior P`, the Bregman
proximal update `Optimization.legendreProx ψ (φ + Optimization.erealIndicator Q) γ qCur`
belongs to `Q ∩ interior P`. -/
theorem legendreProx_mem_inter_interior {n : ℕ} {P Q : Set (EuclideanSpace ℝ (Fin n))}
    {ψ φ : EuclideanSpace ℝ (Fin n) → EReal} (hψ : IsPaperLegendre P ψ)
    (hsup : VariationalAnalysis.IsSupercoercive ψ)
    (hQ_closed : IsClosed Q) (hQ_conv : Convex ℝ Q)
    (hφ : VariationalAnalysis.InGamma0 φ)
    (hdom : ({z | φ z ≠ ⊤} ∩ Q ∩ interior P).Nonempty)
    {γ : ℝ} (hγ : 0 < γ) {qCur : EuclideanSpace ℝ (Fin n)} (hqCur : qCur ∈ interior P) :
    Optimization.legendreProx ψ (φ + Optimization.erealIndicator Q) γ qCur ∈ Q ∩ interior P := by
  have hEff := isPaperLegendre_effDom_eq hψ
  obtain ⟨hφQ, hdom'⟩ := legendreProx_setup hψ hQ_closed hQ_conv hφ hdom
  have hmem_dom := Optimization.legendreProx_mem_effDom (isPaperLegendre_inGamma0 hψ)
    (isPaperLegendre_isLegendre hψ) hsup hφQ hdom' (hEff.2.symm ▸ hqCur) hγ
  have hmem_int := Optimization.legendreProx_mem_interior (isPaperLegendre_inGamma0 hψ)
    (isPaperLegendre_isLegendre hψ) hsup hφQ hdom' (hEff.2.symm ▸ hqCur) hγ
  simp only [mem_ofPred_eq, Pi.add_apply] at hmem_dom
  have hmem_Q : Optimization.legendreProx ψ (φ + Optimization.erealIndicator Q) γ qCur ∈ Q := by
    by_contra hnot
    apply hmem_dom
    rw [Optimization.erealIndicator_of_notMem hnot,
      EReal.add_top_of_ne_bot (hφ.ne_bot _)]
  exact ⟨hmem_Q, hEff.2 ▸ hmem_int⟩

/-- Instantiation of `bregmanConvergence` (together with Property 2 interiority of all iterates)
for the canonical Bregman proximal operator `Optimization.legendreProx`. -/
theorem bregmanConvergence_of_legendreProx {n : ℕ} {P Q : Set (EuclideanSpace ℝ (Fin n))}
    {ψ φ : EuclideanSpace ℝ (Fin n) → EReal} (hψ : IsPaperLegendre P ψ)
    (hsup : VariationalAnalysis.IsSupercoercive ψ)
    (hQ_sub : Q ⊆ P) (hQ_closed : IsClosed Q) (hQ_conv : Convex ℝ Q)
    (hφ : VariationalAnalysis.InGamma0 φ)
    (hdom : ({z | φ z ≠ ⊤} ∩ Q ∩ interior P).Nonempty)
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) {q : ℕ → EuclideanSpace ℝ (Fin n)}
    (hq0 : q 0 ∈ interior P)
    (hq_step : ∀ k,
      q (k + 1) = Optimization.legendreProx ψ (φ + Optimization.erealIndicator Q) (γ k) (q k))
    {qStar : EuclideanSpace ℝ (Fin n)} (hqStar_Q : qStar ∈ Q) (hqStar_top : φ qStar ≠ ⊤) :
    (∀ k, q (k + 1) ∈ Q ∩ interior P) ∧
      ∀ k ≥ 1,
        (φ (q k)).toReal - (φ qStar).toReal ≤
          (bregmanDivEReal P ψ qStar (q 0)).toReal / ∑ i ∈ Finset.range k, γ i := by
  have hEff := isPaperLegendre_effDom_eq hψ
  obtain ⟨hφQ, hdom'⟩ := legendreProx_setup hψ hQ_closed hQ_conv hφ hdom
  have hq_all_int : ∀ k, q k ∈ interior P := by
    intro k
    induction k with
    | zero => exact hq0
    | succ m hm =>
      rw [hq_step m]
      exact (legendreProx_mem_inter_interior hψ hsup hQ_closed hQ_conv hφ hdom (hγ m) hm).2
  have hq_min : ∀ k, q (k + 1) ∈ Q ∩ interior P ∧
      IsMinOn (fun z ↦ (γ k : EReal) * φ z + bregmanDivEReal P ψ z (q k)) Q (q (k + 1)) := by
    intro k
    have hmem := hq_step k ▸
      legendreProx_mem_inter_interior hψ hsup hQ_closed hQ_conv hφ hdom (hγ k) (hq_all_int k)
    refine ⟨hmem, isMinOn_iff.mpr fun z hz ↦ ?_⟩
    have hmin_prox := isMinOn_iff.mp (Optimization.isMinOn_legendreProx
      (isPaperLegendre_inGamma0 hψ) (isPaperLegendre_isLegendre hψ) hsup hφQ hdom'
      (hEff.2.symm ▸ hq_all_int k) (hγ k)) z (hEff.1.symm ▸ hQ_sub hz)
    rw [← hq_step k] at hmin_prox
    have hmul := (EReal.coe_mul_le_coe_mul_iff (hγ k) _ _).mpr hmin_prox
    rw [Pi.add_apply, Pi.add_apply, Optimization.erealIndicator_of_mem hmem.1,
      Optimization.erealIndicator_of_mem hz, add_zero, add_zero,
      coe_mul_add_inv_coe_mul_coe (hγ k) (hφ.ne_bot _),
      coe_mul_add_inv_coe_mul_coe (hγ k) (hφ.ne_bot _)] at hmul
    rw [bregmanDivEReal_of_mem (hQ_sub hmem.1) (hq_all_int k),
      bregmanDivEReal_of_mem (hQ_sub hz) (hq_all_int k)]
    exact hmul
  exact ⟨fun k ↦ (hq_min k).1,
    bregmanConvergence hψ hQ_sub hQ_conv hφ hγ hq0 hq_min hqStar_Q hqStar_top⟩

/-! ### Geometric Step Sizes and R-Linear Convergence -/

/-- Any sequence `f k` satisfying `fStar ≤ f k` and `f k - fStar ≤ D0 / ∑ i < k, γ i` for
`k ≥ 1` with geometrically growing step sizes `γ (k + 1) = c * γ_base ^ k` (`c > 0`,
`γ_base > 1`, `γ 0 > 0`) and `D0 ≥ 0` converges R-linearly to `fStar` with rate `1 / γ_base`. -/
theorem convergesRLinearly_of_geom_steps {f : ℕ → ℝ} {fStar : ℝ} {γ : ℕ → ℝ}
    {c γ_base D0 : ℝ} (hc : 0 < c) (hγ_base : 1 < γ_base) (hγ0 : 0 < γ 0)
    (hγ_geom : ∀ k, γ (k + 1) = c * γ_base ^ k)
    (hf_lower : ∀ k ≥ 1, fStar ≤ f k)
    (hf_bound : ∀ k ≥ 1, f k - fStar ≤ D0 / ∑ i ∈ Finset.range k, γ i) :
    ConvergesRLinearly f fStar (1 / γ_base) := by
  rw [convergesRLinearly_def]
  let M : ℝ := max D0 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right D0 1)
  let S : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range k, γ i
  have hγ_pos : ∀ k, 0 < γ k := fun k ↦ by
    cases k with
    | zero => exact hγ0
    | succ m =>
      rw [hγ_geom m]
      exact mul_pos hc (pow_pos (zero_lt_one.trans hγ_base) m)
  have hS_pos : ∀ k ≥ 1, 0 < S k := fun k hk1 ↦
    Finset.sum_pos (fun i _ ↦ hγ_pos i) ⟨0, Finset.mem_range.mpr hk1⟩
  let ε : ℕ → ℝ := fun k ↦ if k = 0 then max |f 0 - fStar| 1 else M / S k
  refine ⟨ε, fun k ↦ ?_, ?_⟩
  · cases k with
    | zero =>
      simp only [ε, ↓reduceIte, Real.norm_eq_abs]
      exact le_max_left _ _
    | succ m =>
      simp only [ε, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Real.norm_eq_abs]
      have hge : 0 ≤ f (m + 1) - fStar := sub_nonneg.mpr (hf_lower (m + 1) (Nat.succ_pos m))
      rw [abs_of_nonneg hge]
      exact (hf_bound (m + 1) (Nat.succ_pos m)).trans
        (div_le_div_of_nonneg_right (le_max_left D0 1) (hS_pos (m + 1) (Nat.succ_pos m)).le)
  · rw [convergesQLinearly_def, convergesWithOrderRate_def]
    have hr_pos : 0 < 1 / γ_base := one_div_pos.mpr (zero_lt_one.trans hγ_base)
    have hr_lt : 1 / γ_base < 1 := (div_lt_one (zero_lt_one.trans hγ_base)).mpr hγ_base
    refine ⟨⟨hr_pos, hr_lt⟩, le_rfl, hr_pos.le, ?_⟩
    have hS_geom : ∀ m : ℕ,
        S (m + 1) = γ 0 + c * ((γ_base ^ m - 1) / (γ_base - 1)) := fun m ↦ by
      dsimp only [S]
      rw [Finset.sum_range_succ']
      have hsum : ∑ i ∈ Finset.range m, γ (i + 1) =
          c * ((γ_base ^ m - 1) / (γ_base - 1)) := by
        simp_rw [hγ_geom, ← Finset.mul_sum, geom_sum_eq hγ_base.ne']
      rw [hsum, add_comm]
    have hpow_tendsto : Tendsto (fun m : ℕ ↦ γ_base ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hγ_base
    have hinv_pow : Tendsto (fun m : ℕ ↦ (γ_base ^ m)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hpow_tendsto
    have hinv_pow1 : Tendsto (fun m : ℕ ↦ (γ_base ^ (m + 1))⁻¹) atTop (𝓝 0) :=
      hinv_pow.comp (tendsto_add_atTop_nat 1)
    have hc_den : γ_base - 1 ≠ 0 := (sub_pos.mpr hγ_base).ne'
    have hnum_lim : Tendsto (fun m : ℕ ↦ S (m + 1) / γ_base ^ (m + 1)) atTop
        (𝓝 (c / (γ_base * (γ_base - 1)))) := by
      have heq : (fun m : ℕ ↦ S (m + 1) / γ_base ^ (m + 1)) = fun m : ℕ ↦
          (γ 0 - c / (γ_base - 1)) * (γ_base ^ (m + 1))⁻¹ + c / (γ_base * (γ_base - 1)) := by
        funext m
        rw [hS_geom m]
        have hpow_ne : γ_base ^ m ≠ 0 := pow_ne_zero m (zero_lt_one.trans hγ_base).ne'
        rw [pow_succ]
        field_simp [hc_den, hpow_ne, (zero_lt_one.trans hγ_base).ne']
        ring
      rw [heq]
      simpa using ((tendsto_const_nhds.mul hinv_pow1).add tendsto_const_nhds)
    have hden_lim : Tendsto (fun m : ℕ ↦ S (m + 2) / γ_base ^ (m + 1)) atTop
        (𝓝 (c / (γ_base - 1))) := by
      have heq : (fun m : ℕ ↦ S (m + 2) / γ_base ^ (m + 1)) = fun m : ℕ ↦
          (γ 0 - c / (γ_base - 1)) * (γ_base ^ (m + 1))⁻¹ + c / (γ_base - 1) := by
        funext m
        rw [hS_geom (m + 1)]
        have hpow_ne : γ_base ^ (m + 1) ≠ 0 :=
          pow_ne_zero (m + 1) (zero_lt_one.trans hγ_base).ne'
        field_simp [hc_den, hpow_ne]
        ring
      rw [heq]
      simpa using ((tendsto_const_nhds.mul hinv_pow1).add tendsto_const_nhds)
    have hdiv_lim : Tendsto (fun m : ℕ ↦
        (S (m + 1) / γ_base ^ (m + 1)) / (S (m + 2) / γ_base ^ (m + 1))) atTop
        (𝓝 (1 / γ_base)) := by
      have hne0 : c / (γ_base - 1) ≠ 0 := div_ne_zero hc.ne' hc_den
      have hlim := hnum_lim.div hden_lim hne0
      have hval : (c / (γ_base * (γ_base - 1))) / (c / (γ_base - 1)) = 1 / γ_base := by
        field_simp [hc.ne', hc_den, (zero_lt_one.trans hγ_base).ne']
      rwa [hval] at hlim
    rw [← tendsto_add_atTop_iff_nat 1]
    refine hdiv_lim.congr fun m ↦ ?_
    have hε1 : 0 < ε (m + 1) := by
      simp only [ε, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact div_pos hM_pos (hS_pos (m + 1) (Nat.succ_pos m))
    have hε2 : 0 < ε (m + 2) := by
      simp only [ε, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
      exact div_pos hM_pos (hS_pos (m + 2) (Nat.succ_pos (m + 1)))
    rw [sub_zero, sub_zero, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hε1, abs_of_pos hε2]
    simp only [ε, Nat.add_eq_zero_iff, one_ne_zero, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
    have hS1_ne : S (m + 1) ≠ 0 := (hS_pos (m + 1) (Nat.succ_pos m)).ne'
    have hS2_ne : S (m + 2) ≠ 0 := (hS_pos (m + 2) (Nat.succ_pos (m + 1))).ne'
    have hpow_ne : γ_base ^ (m + 1) ≠ 0 :=
      pow_ne_zero (m + 1) (zero_lt_one.trans hγ_base).ne'
    field_simp [hM_pos.ne', hS1_ne, hS2_ne, hpow_ne]

/-- R-linear convergence of objective values `(φ (q k)).toReal` to `(φ qStar).toReal` with rate
`1 / γ_base` when the step sizes grow geometrically (`γ (k + 1) = c * γ_base ^ k` for `c > 0`,
`1 < γ_base`, and arbitrary `γ 0 > 0`). -/
theorem bregmanConvergence_geomSteps {n : ℕ} {P Q : Set (EuclideanSpace ℝ (Fin n))}
    {ψ φ : EuclideanSpace ℝ (Fin n) → EReal} (hψ : IsPaperLegendre P ψ)
    (hQ_sub : Q ⊆ P) (hQ_conv : Convex ℝ Q) (hφ : VariationalAnalysis.InGamma0 φ)
    {γ : ℕ → ℝ} {c γ_base : ℝ} (hc : 0 < c) (hγ_base : 1 < γ_base)
    (hγ0 : 0 < γ 0) (hγ_geom : ∀ k, γ (k + 1) = c * γ_base ^ k)
    {q : ℕ → EuclideanSpace ℝ (Fin n)} (hq0 : q 0 ∈ interior P)
    (hq : ∀ k, q (k + 1) ∈ Q ∩ interior P ∧
      IsMinOn (fun z ↦ (γ k : EReal) * φ z + bregmanDivEReal P ψ z (q k)) Q (q (k + 1)))
    {qStar : EuclideanSpace ℝ (Fin n)} (hqStar_Q : qStar ∈ Q)
    (hqStar_min : IsMinOn φ Q qStar) (hqStar_top : φ qStar ≠ ⊤) :
    ConvergesRLinearly (fun k ↦ (φ (q k)).toReal) (φ qStar).toReal (1 / γ_base) := by
  have hγ : ∀ k, 0 < γ k := fun k ↦ by
    cases k with
    | zero => exact hγ0
    | succ m =>
      rw [hγ_geom m]
      exact mul_pos hc (pow_pos (zero_lt_one.trans hγ_base) m)
  refine convergesRLinearly_of_geom_steps hc hγ_base hγ0 hγ_geom (fun k hk1 ↦ ?_)
    (bregmanConvergence hψ hQ_sub hQ_conv hφ hγ hq0 hq hqStar_Q hqStar_top)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk1)
  exact EReal.toReal_le_toReal (hqStar_min (hq m).1.1) (hφ.ne_bot qStar)
    (bregman_prox_iterates_finite hψ hQ_sub hφ hγ hq0 hq hqStar_Q hqStar_top m)

/-! ### Fejér Monotonicity, Asymptotic Regularity, Strong Convexity, and Simplex Geometry -/

/-- One-step Fejér descent against any constrained minimizer `qStar` of `φ` on `Q`:
`D_ψ(qStar, q(k+1)) + D_ψ(q(k+1), q k) ≤ D_ψ(qStar, q k)`. -/
theorem bregman_div_fejer_descent {n : ℕ} {P Q : Set (EuclideanSpace ℝ (Fin n))}
    {ψ φ : EuclideanSpace ℝ (Fin n) → EReal} (hψ : IsPaperLegendre P ψ)
    (hQ_sub : Q ⊆ P) (hQ_conv : Convex ℝ Q) (hφ : VariationalAnalysis.InGamma0 φ)
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) {q : ℕ → EuclideanSpace ℝ (Fin n)}
    (hq0 : q 0 ∈ interior P)
    (hq : ∀ k, q (k + 1) ∈ Q ∩ interior P ∧
      IsMinOn (fun z ↦ (γ k : EReal) * φ z + bregmanDivEReal P ψ z (q k)) Q (q (k + 1)))
    {qStar : EuclideanSpace ℝ (Fin n)} (hqStar_Q : qStar ∈ Q)
    (hqStar_min : IsMinOn φ Q qStar) (hqStar_top : φ qStar ≠ ⊤) (k : ℕ) :
    (bregmanDivEReal P ψ qStar (q (k + 1))).toReal +
        (bregmanDivEReal P ψ (q (k + 1)) (q k)).toReal ≤
      (bregmanDivEReal P ψ qStar (q k)).toReal := by
  have hqk_int : q k ∈ interior P := by
    cases k with
    | zero => exact hq0
    | succ m => exact (hq m).1.2
  have hfejer := bregman_prox_one_step_fejer hψ hQ_sub hQ_conv hφ (hγ k) hqk_int
    (hq k).1.1 (hq k).1.2 (hq k).2 hqStar_Q hqStar_top
  have hmin_le : (φ qStar).toReal ≤ (φ (q (k + 1))).toReal :=
    EReal.toReal_le_toReal (hqStar_min (hq k).1.1) (hφ.ne_bot qStar)
      (bregman_prox_iterates_finite hψ hQ_sub hφ hγ hq0 hq hqStar_Q hqStar_top k)
  nlinarith [hγ k]

/-- Fejér monotonicity (Property 3): `k ↦ (bregmanDivEReal P ψ qStar (q k)).toReal` is
nonincreasing along the Bregman proximal iterates. -/
theorem bregman_div_fejer_antitone {n : ℕ} {P Q : Set (EuclideanSpace ℝ (Fin n))}
    {ψ φ : EuclideanSpace ℝ (Fin n) → EReal} (hψ : IsPaperLegendre P ψ)
    (hQ_sub : Q ⊆ P) (hQ_conv : Convex ℝ Q) (hφ : VariationalAnalysis.InGamma0 φ)
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) {q : ℕ → EuclideanSpace ℝ (Fin n)}
    (hq0 : q 0 ∈ interior P)
    (hq : ∀ k, q (k + 1) ∈ Q ∩ interior P ∧
      IsMinOn (fun z ↦ (γ k : EReal) * φ z + bregmanDivEReal P ψ z (q k)) Q (q (k + 1)))
    {qStar : EuclideanSpace ℝ (Fin n)} (hqStar_Q : qStar ∈ Q)
    (hqStar_min : IsMinOn φ Q qStar) (hqStar_top : φ qStar ≠ ⊤) :
    Antitone (fun k ↦ (bregmanDivEReal P ψ qStar (q k)).toReal) :=
  antitone_nat_of_succ_le fun k ↦ by
    have hdesc := bregman_div_fejer_descent hψ hQ_sub hQ_conv hφ hγ hq0 hq
      hqStar_Q hqStar_min hqStar_top k
    have hnn := bregmanDivEReal_toReal_nonneg hψ (q (k + 1)) (q k)
    linarith

/-- Strict decrease of `D_ψ(qStar, q k)` whenever `q (k + 1) ≠ q k`. -/
theorem bregman_div_strict_decrease_of_ne_next {n : ℕ} {P Q : Set (EuclideanSpace ℝ (Fin n))}
    {ψ φ : EuclideanSpace ℝ (Fin n) → EReal} (hψ : IsPaperLegendre P ψ)
    (hQ_sub : Q ⊆ P) (hQ_conv : Convex ℝ Q) (hφ : VariationalAnalysis.InGamma0 φ)
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) {q : ℕ → EuclideanSpace ℝ (Fin n)}
    (hq0 : q 0 ∈ interior P)
    (hq : ∀ k, q (k + 1) ∈ Q ∩ interior P ∧
      IsMinOn (fun z ↦ (γ k : EReal) * φ z + bregmanDivEReal P ψ z (q k)) Q (q (k + 1)))
    {qStar : EuclideanSpace ℝ (Fin n)} (hqStar_Q : qStar ∈ Q)
    (hqStar_min : IsMinOn φ Q qStar) (hqStar_top : φ qStar ≠ ⊤) {k : ℕ}
    (hne : q (k + 1) ≠ q k) :
    (bregmanDivEReal P ψ qStar (q (k + 1))).toReal < (bregmanDivEReal P ψ qStar (q k)).toReal := by
  have hqk_int : q k ∈ interior P := by
    cases k with
    | zero => exact hq0
    | succ m => exact (hq m).1.2
  have hpos : 0 < (bregmanDivEReal P ψ (q (k + 1)) (q k)).toReal := by
    refine lt_of_le_of_ne (bregmanDivEReal_toReal_nonneg hψ (q (k + 1)) (q k)) fun h0 ↦ hne ?_
    exact (bregmanDivEReal_toReal_eq_zero_iff hψ (hQ_sub (hq k).1.1) hqk_int).mp h0.symm
  have hdesc := bregman_div_fejer_descent hψ hQ_sub hQ_conv hφ hγ hq0 hq
    hqStar_Q hqStar_min hqStar_top k
  linarith

/-- Strict decrease of `D_ψ(qStar, q k)` whenever `q k` is not already a constrained minimizer
of `φ` on `Q`. -/
theorem bregman_div_strict_decrease_of_not_isMinOn {n : ℕ} {P Q : Set (EuclideanSpace ℝ (Fin n))}
    {ψ φ : EuclideanSpace ℝ (Fin n) → EReal} (hψ : IsPaperLegendre P ψ)
    (hQ_sub : Q ⊆ P) (hQ_conv : Convex ℝ Q) (hφ : VariationalAnalysis.InGamma0 φ)
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) {q : ℕ → EuclideanSpace ℝ (Fin n)}
    (hq0 : q 0 ∈ interior P)
    (hq : ∀ k, q (k + 1) ∈ Q ∩ interior P ∧
      IsMinOn (fun z ↦ (γ k : EReal) * φ z + bregmanDivEReal P ψ z (q k)) Q (q (k + 1)))
    {qStar : EuclideanSpace ℝ (Fin n)} (hqStar_Q : qStar ∈ Q)
    (hqStar_min : IsMinOn φ Q qStar) (hqStar_top : φ qStar ≠ ⊤) {k : ℕ}
    (hnot : ¬ IsMinOn φ Q (q k)) :
    (bregmanDivEReal P ψ qStar (q (k + 1))).toReal < (bregmanDivEReal P ψ qStar (q k)).toReal := by
  refine bregman_div_strict_decrease_of_ne_next hψ hQ_sub hQ_conv hφ hγ hq0 hq
    hqStar_Q hqStar_min hqStar_top fun heq ↦ hnot (isMinOn_iff.mpr fun s hs ↦ ?_)
  have hqk_int : q k ∈ interior P := by
    cases k with
    | zero => exact hq0
    | succ m => exact (hq m).1.2
  have hqnext_top := bregman_prox_iterates_finite hψ hQ_sub hφ hγ hq0 hq hqStar_Q hqStar_top k
  rcases eq_or_ne (φ s) ⊤ with hs_top | hs_ntop
  · rw [hs_top]; exact le_top
  · have hvi := bregman_prox_variational_ineq hψ hQ_sub hQ_conv hφ.convex_epigraph hφ.ne_bot
      (hγ k) hqk_int (hq k).1.1 (hq k).1.2 (hq k).2 hqnext_top hs hs_ntop
    rw [heq, sub_self, inner_zero_left] at hvi
    have hle_toReal : (φ (q k)).toReal ≤ (φ s).toReal := by
      have hsub : 0 ≤ (φ s).toReal - (φ (q k)).toReal :=
        nonneg_of_mul_nonneg_right hvi (hγ k)
      linarith
    rw [← EReal.coe_toReal (heq ▸ hqnext_top) (hφ.ne_bot (q k)),
      ← EReal.coe_toReal hs_ntop (hφ.ne_bot s), EReal.coe_le_coe_iff]
    exact hle_toReal

/-- Summability of the step divergences `k ↦ (bregmanDivEReal P ψ (q (k + 1)) (q k)).toReal`
along the Bregman proximal point sequence. -/
theorem bregman_div_step_summable {n : ℕ} {P Q : Set (EuclideanSpace ℝ (Fin n))}
    {ψ φ : EuclideanSpace ℝ (Fin n) → EReal} (hψ : IsPaperLegendre P ψ)
    (hQ_sub : Q ⊆ P) (hQ_conv : Convex ℝ Q) (hφ : VariationalAnalysis.InGamma0 φ)
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) {q : ℕ → EuclideanSpace ℝ (Fin n)}
    (hq0 : q 0 ∈ interior P)
    (hq : ∀ k, q (k + 1) ∈ Q ∩ interior P ∧
      IsMinOn (fun z ↦ (γ k : EReal) * φ z + bregmanDivEReal P ψ z (q k)) Q (q (k + 1)))
    {qStar : EuclideanSpace ℝ (Fin n)} (hqStar_Q : qStar ∈ Q)
    (hqStar_min : IsMinOn φ Q qStar) (hqStar_top : φ qStar ≠ ⊤) :
    Summable (fun k ↦ (bregmanDivEReal P ψ (q (k + 1)) (q k)).toReal) := by
  refine summable_of_sum_range_le (c := (bregmanDivEReal P ψ qStar (q 0)).toReal)
    (fun k ↦ bregmanDivEReal_toReal_nonneg hψ (q (k + 1)) (q k)) fun N ↦ ?_
  have hstep : ∀ k ∈ Finset.range N,
      (bregmanDivEReal P ψ (q (k + 1)) (q k)).toReal ≤
        (bregmanDivEReal P ψ qStar (q k)).toReal -
          (bregmanDivEReal P ψ qStar (q (k + 1))).toReal := fun k _ ↦ by
    have hdesc := bregman_div_fejer_descent hψ hQ_sub hQ_conv hφ hγ hq0 hq
      hqStar_Q hqStar_min hqStar_top k
    linarith
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_range_sub' (fun k ↦ (bregmanDivEReal P ψ qStar (q k)).toReal) N] at hsum
  linarith [bregmanDivEReal_toReal_nonneg hψ qStar (q N)]

/-- Asymptotic regularity (Property 3): the step Bregman divergences vanish as `k → ∞`. -/
theorem bregman_div_asymptotic_regular {n : ℕ} {P Q : Set (EuclideanSpace ℝ (Fin n))}
    {ψ φ : EuclideanSpace ℝ (Fin n) → EReal} (hψ : IsPaperLegendre P ψ)
    (hQ_sub : Q ⊆ P) (hQ_conv : Convex ℝ Q) (hφ : VariationalAnalysis.InGamma0 φ)
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) {q : ℕ → EuclideanSpace ℝ (Fin n)}
    (hq0 : q 0 ∈ interior P)
    (hq : ∀ k, q (k + 1) ∈ Q ∩ interior P ∧
      IsMinOn (fun z ↦ (γ k : EReal) * φ z + bregmanDivEReal P ψ z (q k)) Q (q (k + 1)))
    {qStar : EuclideanSpace ℝ (Fin n)} (hqStar_Q : qStar ∈ Q)
    (hqStar_min : IsMinOn φ Q qStar) (hqStar_top : φ qStar ≠ ⊤) :
    Tendsto (fun k ↦ (bregmanDivEReal P ψ (q (k + 1)) (q k)).toReal) atTop (𝓝 0) :=
  (bregman_div_step_summable hψ hQ_sub hQ_conv hφ hγ hq0 hq hqStar_Q hqStar_min
    hqStar_top).tendsto_atTop_zero

/-- Strong-convexity quadratic lower bound on the Bregman divergence: if
`StrongConvexOn P m (fun z ↦ (ψ z).toReal)`, then
`m / 2 * ‖q - r‖ ^ 2 ≤ (bregmanDivEReal P ψ q r).toReal` for all `q ∈ P` and `r ∈ interior P`. -/
theorem bregman_div_ge_of_strongConvexOn {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → EReal} (hψ : IsPaperLegendre P ψ) {m : ℝ}
    (hstrong : StrongConvexOn P m (fun z ↦ (ψ z).toReal))
    {q r : EuclideanSpace ℝ (Fin n)} (hq : q ∈ P) (hr : r ∈ interior P) :
    m / 2 * ‖q - r‖ ^ 2 ≤ (bregmanDivEReal P ψ q r).toReal := by
  have h := isPaperLegendre_def P ψ ▸ hψ
  have hP_conv : Convex ℝ P := h.2.1
  have hψ_cont : ContinuousOn (fun z ↦ (ψ z).toReal) P := h.2.2.2.2.2.2.1
  have hstrong_int : StrongConvexOn (interior P) m (fun z ↦ (ψ z).toReal) :=
    ⟨hP_conv.interior, fun _ hx _ hy _ _ ha hb hab ↦
      hstrong.2 (interior_subset hx) (interior_subset hy) ha hb hab⟩
  have htan := (strongConvexOn_iff_tangent_le_of_hasFDerivWithinAt hP_conv.interior
    (fun x hx ↦ (isPaperLegendre_differentiableAt hψ hx).hasGradientAt.hasFDerivAt.hasFDerivWithinAt
      )).mp hstrong_int
  have hlim_div : Tendsto (fun t : ℝ ↦ (bregmanDivEReal P ψ (q + t • (r - q)) r).toReal)
      (𝓝[>] 0) (𝓝 (bregmanDivEReal P ψ q r).toReal) := by
    have hline_tend : Tendsto (fun t : ℝ ↦ q + t • (r - q)) (𝓝[>] 0) (𝓝 q) := by
      have h0 : Tendsto (fun t : ℝ ↦ q + t • (r - q)) (𝓝 (0 : ℝ)) (𝓝 q) := by
        have hsmul : Tendsto (fun t : ℝ ↦ t • (r - q)) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) • (r - q))) :=
          tendsto_id.smul_const (r - q)
        simpa only [zero_smul, add_zero] using (tendsto_const_nhds (x := q)).add hsmul
      exact h0.mono_left nhdsWithin_le_nhds
    have hmem_P : ∀ᶠ t : ℝ in 𝓝[>] 0, q + t • (r - q) ∈ P := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact interior_subset (hP_conv.add_smul_sub_mem_interior hq hr ⟨ht.1, ht.2.le⟩)
    have hψ_tend : Tendsto (fun t : ℝ ↦ (ψ (q + t • (r - q))).toReal)
        (𝓝[>] 0) (𝓝 (ψ q).toReal) :=
      (hψ_cont q hq).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hline_tend hmem_P)
    have hdiv_tend : Tendsto
        (fun t : ℝ ↦ (ψ (q + t • (r - q))).toReal - (ψ r).toReal -
          ⟪gradient (fun z ↦ (ψ z).toReal) r, q + t • (r - q) - r⟫_ℝ)
        (𝓝[>] 0)
        (𝓝 ((ψ q).toReal - (ψ r).toReal - ⟪gradient (fun z ↦ (ψ z).toReal) r, q - r⟫_ℝ)) :=
      (hψ_tend.sub tendsto_const_nhds).sub
        (tendsto_const_nhds.inner (hline_tend.sub tendsto_const_nhds))
    rw [bregmanDivEReal_toReal_eq_inner hψ hq hr]
    refine hdiv_tend.congr' ?_
    filter_upwards [hmem_P] with t ht
    exact (bregmanDivEReal_toReal_eq_inner hψ ht hr).symm
  have hlim_rhs : Tendsto (fun t : ℝ ↦ m / 2 * ‖q + t • (r - q) - r‖ ^ 2)
      (𝓝[>] 0) (𝓝 (m / 2 * ‖q - r‖ ^ 2)) := by
    have hline_tend : Tendsto (fun t : ℝ ↦ q + t • (r - q) - r) (𝓝 (0 : ℝ)) (𝓝 (q - r)) := by
      have hsmul : Tendsto (fun t : ℝ ↦ t • (r - q)) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) • (r - q))) :=
        tendsto_id.smul_const (r - q)
      have hadd := ((tendsto_const_nhds (x := q)).add hsmul).sub
        (tendsto_const_nhds (x := r))
      simpa only [zero_smul, add_zero] using hadd
    have h0 : Tendsto (fun t : ℝ ↦ m / 2 * ‖q + t • (r - q) - r‖ ^ 2)
        (𝓝 (0 : ℝ)) (𝓝 (m / 2 * ‖q - r‖ ^ 2)) :=
      tendsto_const_nhds.mul ((hline_tend.norm).pow 2)
    exact h0.mono_left nhdsWithin_le_nhds
  have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      m / 2 * ‖q + t • (r - q) - r‖ ^ 2 ≤
        (bregmanDivEReal P ψ (q + t • (r - q)) r).toReal := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hqt_int : q + t • (r - q) ∈ interior P :=
      hP_conv.add_smul_sub_mem_interior hq hr ⟨ht.1, ht.2.le⟩
    have h1 := htan (q + t • (r - q)) hqt_int r hr
    simp only [InnerProductSpace.toDual_apply_apply] at h1
    rw [bregmanDivEReal_toReal_eq_inner hψ (interior_subset hqt_int) hr]
    linarith
  exact le_of_tendsto_of_tendsto hlim_rhs hlim_div hle_ev

/-- Strong-convexity iterate convergence (Property 3): if `m > 0`,
`StrongConvexOn P m (fun z ↦ (ψ z).toReal)`, and a constrained minimizer `qInf` satisfies
`D_ψ(qInf, q (sub j)) → 0` along a sequence of indices `sub`, then `‖q k - qInf‖ → 0`
(and `q k → qInf`). -/
theorem bregman_prox_iterates_tendsto_of_strongConvex {n : ℕ}
    {P Q : Set (EuclideanSpace ℝ (Fin n))} {ψ φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hψ : IsPaperLegendre P ψ) (hQ_sub : Q ⊆ P) (hQ_conv : Convex ℝ Q)
    (hφ : VariationalAnalysis.InGamma0 φ) {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k)
    {q : ℕ → EuclideanSpace ℝ (Fin n)} (hq0 : q 0 ∈ interior P)
    (hq : ∀ k, q (k + 1) ∈ Q ∩ interior P ∧
      IsMinOn (fun z ↦ (γ k : EReal) * φ z + bregmanDivEReal P ψ z (q k)) Q (q (k + 1)))
    {m : ℝ} (hm : 0 < m) (hstrong : StrongConvexOn P m (fun z ↦ (ψ z).toReal))
    {qInf : EuclideanSpace ℝ (Fin n)} (hqInf_Q : qInf ∈ Q)
    (hqInf_min : IsMinOn φ Q qInf) (hqInf_top : φ qInf ≠ ⊤)
    {sub : ℕ → ℕ}
    (hcluster : Tendsto (fun j ↦ (bregmanDivEReal P ψ qInf (q (sub j))).toReal) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖q k - qInf‖) atTop (𝓝 0) ∧ Tendsto q atTop (𝓝 qInf) := by
  have hanti := bregman_div_fejer_antitone hψ hQ_sub hQ_conv hφ hγ hq0 hq
    hqInf_Q hqInf_min hqInf_top
  have hD_lim : Tendsto (fun k ↦ (bregmanDivEReal P ψ qInf (q k)).toReal) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hcluster ε hε
    refine ⟨sub J, fun k hk ↦ ?_⟩
    have hJk := hJ J le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (bregmanDivEReal_toReal_nonneg hψ qInf (q (sub J)))]
      at hJk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (bregmanDivEReal_toReal_nonneg hψ qInf (q k))]
    exact (hanti hk).trans_lt hJk
  have hnorm_sq : Tendsto (fun k ↦ ‖q k - qInf‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hD_lim.const_mul (2 / m)) (fun _ ↦ sq_nonneg _) fun k ↦ ?_
    have hqk_int : q k ∈ interior P := by
      cases k with
      | zero => exact hq0
      | succ l => exact (hq l).1.2
    have hlb := bregman_div_ge_of_strongConvexOn hψ hstrong (hQ_sub hqInf_Q) hqk_int
    rw [norm_sub_rev] at hlb
    have hm_ne : m ≠ 0 := hm.ne'
    calc ‖q k - qInf‖ ^ 2 = (2 / m) * (m / 2 * ‖q k - qInf‖ ^ 2) := by field_simp [hm_ne]
      _ ≤ (2 / m) * (bregmanDivEReal P ψ qInf (q k)).toReal :=
          mul_le_mul_of_nonneg_left hlb (by positivity)
  have hnorm : Tendsto (fun k ↦ ‖q k - qInf‖) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun k ↦ Real.sqrt (‖q k - qInf‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.continuousAt.tendsto).comp hnorm_sq
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  exact ⟨hnorm, tendsto_iff_norm_sub_tendsto_zero.mpr hnorm⟩

/-- Exact $\ell_1$ and $\ell_2$ norms of mass redistribution on the probability simplex: moving
`α = k / n` of uniform probability mass off `S` (`S.card = k`, `0 < k < n`) gives
`(1 / 2) * ‖q - r‖₁ = α` and `‖q - r‖₂ = √(α / ((1 - α) * n))`. -/
theorem simplex_mass_redistribution_l1_and_l2 {n k : ℕ} (S : Finset (Fin n))
    (hS : S.card = k) (hk0 : 0 < k) (hkn : k < n) :
    let α : ℝ := (k : ℝ) / (n : ℝ)
    let q : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ) / (n : ℝ))
    let r : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun i ↦ if i ∈ S then 0 else 1 / ((1 - α) * (n : ℝ)))
    (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧
    (∀ i, 0 ≤ r i) ∧ (∑ i, r i = 1) ∧
    (1 / 2 : ℝ) * l1Norm (q - r) = α ∧
    ‖q - r‖ = Real.sqrt (α / ((1 - α) * (n : ℝ))) := by
  intro α q r
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_trans hk0 hkn)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
    linarith
  have h1α_eq : 1 - α = ((n : ℝ) - (k : ℝ)) / (n : ℝ) := by
    dsimp only [α]
    field_simp [hn_pos.ne']
  have h1α_pos : 0 < 1 - α := by
    rw [h1α_eq]
    exact div_pos hnk_pos hn_pos
  have h1α_n_eq : (1 - α) * (n : ℝ) = (n : ℝ) - (k : ℝ) := by
    rw [h1α_eq, div_mul_cancel₀ _ hn_pos.ne']
  have hSc_card : (Sᶜ : Finset (Fin n)).card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, hS]
  have hSc_cast : ((Sᶜ : Finset (Fin n)).card : ℝ) = (n : ℝ) - (k : ℝ) := by
    rw [hSc_card, Nat.cast_sub hkn.le]
  have hq_nn : ∀ i, 0 ≤ q i := fun _ ↦ by dsimp only [q]; positivity
  have hq_sum : ∑ i, q i = 1 := by
    simp only [q, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hr_nn : ∀ i, 0 ≤ r i := fun i ↦ by
    dsimp only [r]
    split_ifs <;> positivity
  have hr_sum : ∑ i, r i = 1 := by
    calc ∑ i, r i
        = ∑ i ∈ S, r i + ∑ i ∈ Sᶜ, r i := (Finset.sum_add_sum_compl S _).symm
      _ = ∑ i ∈ S, (0 : ℝ) + ∑ i ∈ Sᶜ, (1 / ((1 - α) * (n : ℝ))) := by
          congr 1
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            simp [r, hi]
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Finset.mem_compl] at hi
            simp [r, hi]
      _ = ((Sᶜ : Finset (Fin n)).card : ℝ) * (1 / ((1 - α) * (n : ℝ))) := by
          simp [nsmul_eq_mul]
      _ = 1 := by
          rw [hSc_cast, h1α_n_eq]
          field_simp [hnk_pos.ne']
  have hl1 : (1 / 2 : ℝ) * l1Norm (q - r) = α := by
    rw [l1Norm_apply, ← Finset.sum_add_sum_compl S (fun i ↦ |(q - r) i|)]
    have hS_sum : ∑ i ∈ S, |(q - r) i| = α := by
      have : ∀ i ∈ S, |(q - r) i| = 1 / (n : ℝ) := fun i hi ↦ by
        simp only [PiLp.sub_apply, q, r, hi, ↓reduceIte, sub_zero]
        exact abs_of_pos (one_div_pos.mpr hn_pos)
      rw [Finset.sum_congr rfl this, Finset.sum_const, hS, nsmul_eq_mul]
      dsimp only [α]; ring
    have hSc_sum : ∑ i ∈ Sᶜ, |(q - r) i| = α := by
      have hsub_pos : ∀ i ∈ Sᶜ, 0 ≤ 1 / ((1 - α) * (n : ℝ)) - 1 / (n : ℝ) := fun _ _ ↦ by
        rw [sub_nonneg, one_div_le_one_div hn_pos (mul_pos h1α_pos hn_pos), h1α_n_eq]
        linarith
      have : ∀ i ∈ Sᶜ, |(q - r) i| = α / ((1 - α) * (n : ℝ)) := fun i hi ↦ by
        rw [Finset.mem_compl] at hi
        simp only [PiLp.sub_apply, q, r, hi, ↓reduceIte]
        rw [abs_sub_comm, abs_of_nonneg (hsub_pos i (Finset.mem_compl.mpr hi))]
        field_simp [h1α_pos.ne', hn_pos.ne']
        ring
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hSc_cast, ← h1α_n_eq]
      field_simp [h1α_pos.ne', hn_pos.ne']
    rw [hS_sum, hSc_sum]
    ring
  have hl2 : ‖q - r‖ = Real.sqrt (α / ((1 - α) * (n : ℝ))) := by
    have hsq : ‖q - r‖ ^ 2 = α / ((1 - α) * (n : ℝ)) := by
      rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_sum_compl S]
      have hS_sq : ∑ i ∈ S, ‖(q - r) i‖ ^ 2 = α / (n : ℝ) := by
        have : ∀ i ∈ S, ‖(q - r) i‖ ^ 2 = (1 / (n : ℝ)) ^ 2 := fun i hi ↦ by
          simp only [PiLp.sub_apply, q, r, hi, ↓reduceIte, sub_zero, Real.norm_eq_abs, sq_abs]
        rw [Finset.sum_congr rfl this, Finset.sum_const, hS, nsmul_eq_mul]
        dsimp only [α]
        field_simp [hn_pos.ne']
      have hSc_sq : ∑ i ∈ Sᶜ, ‖(q - r) i‖ ^ 2 = α ^ 2 / ((1 - α) * (n : ℝ)) := by
        have : ∀ i ∈ Sᶜ, ‖(q - r) i‖ ^ 2 = (α / ((1 - α) * (n : ℝ))) ^ 2 := fun i hi ↦ by
          rw [Finset.mem_compl] at hi
          simp only [PiLp.sub_apply, q, r, hi, ↓reduceIte, Real.norm_eq_abs, sq_abs]
          have hterm : 1 / (n : ℝ) - 1 / ((1 - α) * (n : ℝ)) = -(α / ((1 - α) * (n : ℝ))) := by
            field_simp [h1α_pos.ne', hn_pos.ne']
            ring
          rw [hterm, neg_sq]
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hSc_cast, ← h1α_n_eq]
        field_simp [h1α_pos.ne', hn_pos.ne']
      rw [hS_sq, hSc_sq]
      field_simp [h1α_pos.ne', hn_pos.ne']
      ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  exact ⟨hq_nn, hq_sum, hr_nn, hr_sum, hl1, hl2⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `bregmanConvergence`,
`bregmanConvergence_of_legendreProx`, and `bregmanConvergence_geomSteps` on `n = 2`,
`P = Q = Set.univ`, `ψ = φ = VariationalAnalysis.halfNormSq`, geometrically growing step sizes
`γ k = 2 ^ k`, non-stationary starting iterate `q 0 = !₂[1, 0] ≠ 0`, exact Bregman proximal
sequence `q (k + 1) = (1 / (1 + γ k)) • q k`, and unique minimizer `qStar = 0`. -/
theorem bregmanConvergence_nonvacuous :
    ∃ (P Q : Set (EuclideanSpace ℝ (Fin 2))) (ψ φ : EuclideanSpace ℝ (Fin 2) → EReal)
      (γ : ℕ → ℝ) (c γ_base : ℝ) (q : ℕ → EuclideanSpace ℝ (Fin 2))
      (qStar : EuclideanSpace ℝ (Fin 2)),
      IsPaperLegendre P ψ ∧
      VariationalAnalysis.IsSupercoercive ψ ∧
      Q ⊆ P ∧ IsClosed Q ∧ Convex ℝ Q ∧
      VariationalAnalysis.InGamma0 φ ∧
      ({z | φ z ≠ ⊤} ∩ Q ∩ interior P).Nonempty ∧
      0 < c ∧ 1 < γ_base ∧ 0 < γ 0 ∧ (∀ k, γ (k + 1) = c * γ_base ^ k) ∧
      q 0 ∈ interior P ∧ q 0 ≠ qStar ∧
      (∀ k, q (k + 1) ∈ Q ∩ interior P ∧
        IsMinOn (fun z ↦ (γ k : EReal) * φ z + bregmanDivEReal P ψ z (q k)) Q (q (k + 1)) ∧
        q (k + 1) =
          Optimization.legendreProx ψ (φ + Optimization.erealIndicator Q) (γ k) (q k)) ∧
      qStar ∈ Q ∧ IsMinOn φ Q qStar ∧ φ qStar ≠ ⊤ := by
  let P : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
  let ψ : EuclideanSpace ℝ (Fin 2) → EReal := VariationalAnalysis.halfNormSq
  let γ : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k
  let q0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let q : ℕ → EuclideanSpace ℝ (Fin 2) :=
    Nat.rec q0 (fun k qk ↦ ((1 + γ k)⁻¹ : ℝ) • qk)
  let qStar : EuclideanSpace ℝ (Fin 2) := 0
  have hγ_pos : ∀ k, 0 < γ k := fun k ↦ by positivity
  have hhalf_coe : ∀ z : EuclideanSpace ℝ (Fin 2), ψ z = (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal) :=
    fun z ↦ by dsimp only [ψ]; rw [VariationalAnalysis.halfNormSq_apply]; norm_num
  have htoReal : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (ψ z).toReal) =
      fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := funext fun z ↦ by rw [hhalf_coe, EReal.toReal_coe]
  have hstrict : StrictConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin 2) ↦ (ψ z).toReal) := by
    rw [htoReal]
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hdiff : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
    have hpar : ‖a • x + b • y‖ ^ 2 + a * b * ‖x - y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      have ha1 : a * (1 - a) = a * b := by nlinarith
      have hb1 : b * (1 - b) = a * b := by nlinarith
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
        Real.norm_of_nonneg hb.le, real_inner_smul_left, real_inner_smul_right]
      nlinarith
    simp only [smul_eq_mul]
    nlinarith [mul_pos (mul_pos ha hb) hdiff]
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ (ψ z).toReal) := by
    rw [htoReal]; fun_prop
  have hdiff1 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ (ψ z).toReal) := by
    rw [htoReal]; exact contDiff_const.mul (contDiff_norm_sq ℝ)
  have hepi : Convex ℝ {z : EuclideanSpace ℝ (Fin 2) × ℝ | ψ z.1 ≤ (z.2 : EReal)} := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, hhalf_coe, EReal.coe_le_coe_iff] at hz₁ hz₂ ⊢
    have hcv := hstrict.convexOn.2 (Set.mem_univ z₁.1) (Set.mem_univ z₂.1) ha hb hab
    rw [htoReal] at hcv; simp only [smul_eq_mul] at hcv
    change (1 / 2 : ℝ) * ‖a • z₁.1 + b • z₂.1‖ ^ 2 ≤ a * z₁.2 + b * z₂.2
    nlinarith
  have hψ : IsPaperLegendre P ψ := by
    rw [isPaperLegendre_def]
    refine ⟨isClosed_univ, convex_univ, by simp [P], hepi,
      fun _ hz ↦ (hz (Set.mem_univ _)).elim,
      fun z _ ↦ by rw [hhalf_coe]; exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩,
      hcont.continuousOn, hdiff1.contDiffOn,
      fun _ hfr ↦ by simp [P, frontier_univ] at hfr, by simpa [P] using hstrict⟩
  have hsup : VariationalAnalysis.IsSupercoercive ψ := fun M ↦
    ⟨max 0 (2 * M), fun z hz ↦ by
      rw [hhalf_coe, EReal.coe_le_coe_iff]
      have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
      have hzM : 2 * M ≤ ‖z‖ := (le_max_right _ _).trans hz
      nlinarith⟩
  have hφ : VariationalAnalysis.InGamma0 ψ := isPaperLegendre_inGamma0 hψ
  have hstep_min : ∀ k (z : EuclideanSpace ℝ (Fin 2)),
      (γ k : EReal) * ψ (q (k + 1)) + bregmanDivEReal P ψ (q (k + 1)) (q k) ≤
        (γ k : EReal) * ψ z + bregmanDivEReal P ψ z (q k) ∧
      ((γ k : EReal) * ψ z + bregmanDivEReal P ψ z (q k) ≤
        (γ k : EReal) * ψ (q (k + 1)) + bregmanDivEReal P ψ (q (k + 1)) (q k) →
          z = q (k + 1)) := by
    intro k z
    have h1g : 0 < 1 + γ k := by linarith [hγ_pos k]
    have hq_next : q (k + 1) = ((1 + γ k)⁻¹ : ℝ) • q k := rfl
    have heval : ∀ w : EuclideanSpace ℝ (Fin 2),
        (γ k : EReal) * ψ w + bregmanDivEReal P ψ w (q k) =
          (((1 + γ k) / 2 * ‖w - q (k + 1)‖ ^ 2 +
            γ k / (2 * (1 + γ k)) * ‖q k‖ ^ 2 : ℝ) : EReal) := fun w ↦ by
      rw [bregmanDivEReal_halfNormSq_eq, hhalf_coe, ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_eq_coe_iff, hq_next, norm_sub_sq_real, norm_sub_sq_real, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr h1g.le), real_inner_smul_right]
      field_simp [h1g.ne']; ring
    rw [heval (q (k + 1)), heval z, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add,
      EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    refine ⟨by nlinarith [sq_nonneg ‖z - q (k + 1)‖], fun hle ↦ ?_⟩
    have hsq0 : ‖z - q (k + 1)‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖z - q (k + 1)‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  have hEff := isPaperLegendre_effDom_eq hψ
  have hdom : ({z | ψ z ≠ ⊤} ∩ P ∩ interior P).Nonempty :=
    ⟨0, ⟨by dsimp only [Set.mem_ofPred_eq]; rw [hhalf_coe]; exact EReal.coe_ne_top _,
      Set.mem_univ _⟩, by simp [P]⟩
  obtain ⟨hφP, hdom'⟩ := legendreProx_setup hψ isClosed_univ convex_univ hφ hdom
  have hq_eq_prox : ∀ k,
      q (k + 1) = Optimization.legendreProx ψ (ψ + Optimization.erealIndicator P) (γ k) (q k) := by
    intro k
    let p_next := Optimization.legendreProx ψ (ψ + Optimization.erealIndicator P) (γ k) (q k)
    have hqk_int : q k ∈ interior P := by simp [P]
    have hmin_p := isMinOn_iff.mp (Optimization.isMinOn_legendreProx hφ
      (isPaperLegendre_isLegendre hψ) hsup hφP hdom' (hEff.2.symm ▸ hqk_int) (hγ_pos k))
      (q (k + 1)) (hEff.1.symm ▸ Set.mem_univ _)
    have hmul := (EReal.coe_mul_le_coe_mul_iff (hγ_pos k) _ _).mpr hmin_p
    rw [Pi.add_apply, Pi.add_apply, Optimization.erealIndicator_of_mem (Set.mem_univ _),
      Optimization.erealIndicator_of_mem (Set.mem_univ _), add_zero, add_zero,
      coe_mul_add_inv_coe_mul_coe (hγ_pos k) (hφ.ne_bot _),
      coe_mul_add_inv_coe_mul_coe (hγ_pos k) (hφ.ne_bot _),
      ← bregmanDivEReal_of_mem (Set.mem_univ _) hqk_int,
      ← bregmanDivEReal_of_mem (Set.mem_univ _) hqk_int] at hmul
    exact ((hstep_min k p_next).2 hmul).symm
  have hq0_ne : q 0 ≠ qStar := by
    intro h
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    norm_num [q, q0, qStar] at h0
  refine ⟨P, P, ψ, ψ, γ, 2, 2, q, qStar, hψ, hsup, subset_rfl, isClosed_univ, convex_univ, hφ,
    hdom, by norm_num, by norm_num, by norm_num [γ], fun k ↦ by simp [γ, pow_succ'],
    by simp [P], hq0_ne, fun k ↦ ⟨⟨Set.mem_univ _, by simp [P]⟩,
      fun z _ ↦ (hstep_min k z).1, hq_eq_prox k⟩, Set.mem_univ _, ?_,
    by rw [hhalf_coe]; exact EReal.coe_ne_top _⟩
  intro z _
  dsimp only [Set.mem_ofPred_eq, qStar]
  rw [hhalf_coe, hhalf_coe, EReal.coe_le_coe_iff, norm_zero, zero_pow two_ne_zero, mul_zero]
  positivity

end Papers.arxiv_2606_11515

end
