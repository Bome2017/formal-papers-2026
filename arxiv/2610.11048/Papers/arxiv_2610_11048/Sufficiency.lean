module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Qi Zhang, "Revisiting Positive Exponent
   power weighted Stein-Weiss inequalities in $L^1$", arXiv:2610.11048,
   https://arxiv.org/abs/2610.11048. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_11048.Cocanceling
public import Papers.arxiv_2610_11048.KernelApprox
public import Papers.arxiv_2610_11048.Prelims

import PaperLib.Analysis.MvPolynomial.Hobson
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Sufficiency of Moment and Polyharmonic Moment Conditions

This module proves the sufficiency direction of the power-weighted $L^1$ Stein--Weiss inequalities
for Riesz potentials $\mathcal{I}_\lambda$ when $a \notin \mathbb{N}$:

1. **Radial-ratio null pullbacks and joint measurability**
   (`MeasureTheory.ae_prod_div_norm_mem_null`, `MeasureTheory.ae_div_norm_of_ae`,
   `MeasureTheory.ae_prod_div_norm_of_ae`,
   `MeasureTheory.aestronglyMeasurable_comp_div_norm_prod`,
   `MeasureTheory.aestronglyMeasurable_comp_div_norm`):
   pullback of Lebesgue null sets and `a.e.` properties on `ℝ` to `ℝ^n × ℝ^n` and to `ℝ^n`
   under `(x, y) ↦ ‖y‖ / ‖x‖`.
2. **Technical reduction**:
   `MeasureTheory.technicalReductionH` and `MeasureTheory.technical_reduction` reduce bounding the
   weighted $L^q$ norm of convolution against a `C^{⌊a⌋+1}` positively `(λ - n)`-homogeneous
   kernel `G` to bounding the truncated Taylor-polynomial integral `H(x, y)`.
3. **Difference term and sufficiency**:
   `MeasureTheory.powerWeightedLpNorm_cutoff_sub_full_le` bounds `J - \tilde{J}`,
   `MeasureTheory.suff_generic` proves sufficiency under `VanishingMomentCond`,
   and `MeasureTheory.suff_prop` proves sufficiency for even integer `λ = 2k` under
   `PolyharmonicMomentCond` via `MeasureTheory.polyharmonicMomentCond_iff_momentPoly` and
   `MvPolynomial.diffFunOp_mul_normSq_pow_norm_rpow_eq_zero`.

## Main declarations

* `Papers.arxiv_2610_11048.ae_prod_div_norm_mem_null`,
  `Papers.arxiv_2610_11048.ae_div_norm_of_ae`,
  `Papers.arxiv_2610_11048.ae_prod_div_norm_of_ae`,
  `Papers.arxiv_2610_11048.aestronglyMeasurable_comp_div_norm_prod`,
  `Papers.arxiv_2610_11048.aestronglyMeasurable_comp_div_norm`
* `Papers.arxiv_2610_11048.technicalReductionH`,
  `Papers.arxiv_2610_11048.technicalReductionH_def`,
  `Papers.arxiv_2610_11048.technical_reduction`
* `Papers.arxiv_2610_11048.powerWeightedLpNorm_cutoff_sub_full_le`,
  `Papers.arxiv_2610_11048.suff_generic`, `Papers.arxiv_2610_11048.suff_prop`

## Source correspondence

* Source: `Nececessity_paper_v9.2.tex` (`arXiv:2610.11048`, Wen Qi Zhang):
  * `\label{technical_reduction}`: `Papers.arxiv_2610_11048.technicalReductionH`,
    `Papers.arxiv_2610_11048.technical_reduction`.
  * `\label{newSW}` (generic sufficiency): `Papers.arxiv_2610_11048.suff_generic`.
  * `\label{suff_prop}`, `\label{newSW_even}` (polyharmonic sufficiency):
    `Papers.arxiv_2610_11048.powerWeightedLpNorm_cutoff_sub_full_le`,
    `Papers.arxiv_2610_11048.suff_prop`.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory TauCeti
open scoped ContDiff ENNReal Topology

namespace Papers.arxiv_2610_11048

/-! ### Section 1: Null Pullbacks and Measurability Under Radial Ratios -/

section RadialRatioNull

/-- Null subsets of `ℝ` pull back to product-null subsets of `ℝ^n × ℝ^n` under
`(x, y) ↦ ‖y‖ / ‖x‖` whenever `0 < n`. -/
theorem ae_prod_div_norm_mem_null {n : ℕ} (hn : 0 < n) {N : Set ℝ} (hN : volume N = 0) :
    (volume.prod volume)
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | ‖p.2‖ / ‖p.1‖ ∈ N} = 0 := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨T, hNT, hTm, hT0⟩ := exists_measurable_superset_of_null hN
  let E := EuclideanSpace ℝ (Fin n)
  let S : Set (E × E) := {p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ ‖p.2‖ / ‖p.1‖ ∈ T}
  have hSm : MeasurableSet S :=
    ((measurableSet_singleton (0 : E)).compl.preimage measurable_fst).inter
      (((measurableSet_singleton (0 : E)).compl.preimage measurable_snd).inter
        (hTm.preimage (measurable_snd.norm.div measurable_fst.norm)))
  have hS_swap : (volume.prod volume) S = (volume.prod volume) (Prod.swap ⁻¹' S) :=
    ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).measure_preimage
      hSm.nullMeasurableSet).symm
  have hS0 : (volume.prod volume) S = 0 := by
    rw [hS_swap, Measure.measure_prod_null (hSm.preimage measurable_swap)]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with y hy
    have hsub : Prod.mk y ⁻¹' (Prod.swap ⁻¹' S) ⊆ {x : E | x ≠ 0 ∧ ‖y‖ / ‖x‖ ∈ T} :=
      fun _ hx ↦ ⟨hx.1, hx.2.2⟩
    exact measure_mono_null hsub (ae_div_norm_mem_null hn hT0 (norm_pos_iff.mpr hy))
  have hnull1 : (volume.prod volume) (({0} : Set E) ×ˢ (Set.univ : Set E)) = 0 := by
    rw [Measure.prod_prod, measure_singleton, zero_mul]
  have hnull2 : (volume.prod volume) ((Set.univ : Set E) ×ˢ ({0} : Set E)) = 0 := by
    rw [Measure.prod_prod, measure_singleton, mul_zero]
  refine measure_mono_null ?_ (measure_union_null (measure_union_null hS0 hnull1) hnull2)
  intro p hp
  by_cases hp1 : p.1 = 0
  · exact Or.inl (Or.inr ⟨hp1, Set.mem_univ p.2⟩)
  · by_cases hp2 : p.2 = 0
    · exact Or.inr ⟨Set.mem_univ p.1, hp2⟩
    · exact Or.inl (Or.inl ⟨hp1, hp2, hNT hp⟩)

/-- Any `a.e.` property on `ℝ` pulls back to an `a.e.` property on `x : ℝ^n` under `x ↦ ‖y‖ / ‖x‖`
for each fixed `y ≠ 0`, when `0 < n`. -/
theorem ae_div_norm_of_ae {n : ℕ} (hn : 0 < n) {P : ℝ → Prop} (hP : ∀ᵐ t ∂volume, P t)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, P (‖y‖ / ‖x‖) := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [ae_iff] at hP ⊢
  have hsub : {x : EuclideanSpace ℝ (Fin n) | ¬ P (‖y‖ / ‖x‖)} ⊆
      ({0} : Set (EuclideanSpace ℝ (Fin n))) ∪ {x | x ≠ 0 ∧ ‖y‖ / ‖x‖ ∈ {t | ¬ P t}} := by
    intro x hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · exact Or.inr ⟨hx0, hx⟩
  exact measure_mono_null hsub (measure_union_null
    (measure_singleton (μ := volume) (0 : EuclideanSpace ℝ (Fin n)))
    (ae_div_norm_mem_null hn hP (norm_pos_iff.mpr hy)))

/-- Any `a.e.` property on `ℝ` pulls back to an `a.e.` property on `ℝ^n × ℝ^n` under
`(x, y) ↦ ‖y‖ / ‖x‖` when `0 < n`. -/
theorem ae_prod_div_norm_of_ae {n : ℕ} (hn : 0 < n) {P : ℝ → Prop} (hP : ∀ᵐ t ∂volume, P t) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ∂(volume.prod volume),
      P (‖p.2‖ / ‖p.1‖) :=
  ae_iff.mpr (ae_prod_div_norm_mem_null hn (ae_iff.mp hP))

/-- Composition of an `a.e.` strongly measurable map `rho : ℝ → ℝ` with `(x, y) ↦ ‖y‖ / ‖x‖`
is jointly `a.e.` strongly measurable on `ℝ^n × ℝ^n` when `0 < n`. -/
theorem aestronglyMeasurable_comp_div_norm_prod {n : ℕ} (hn : 0 < n) {rho : ℝ → ℝ}
    (hrho : AEStronglyMeasurable rho volume) :
    AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ rho (‖p.2‖ / ‖p.1‖))
      (volume.prod volume) := by
  have hmk : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      hrho.mk rho (‖p.2‖ / ‖p.1‖)) :=
    hrho.stronglyMeasurable_mk.measurable.comp (measurable_snd.norm.div measurable_fst.norm)
  exact hmk.aestronglyMeasurable.congr (ae_prod_div_norm_of_ae hn hrho.ae_eq_mk.symm)

/-- For each fixed `y ≠ 0`, `x ↦ rho (‖y‖ / ‖x‖)` is `a.e.` strongly measurable on `ℝ^n`
whenever `rho` is `a.e.` strongly measurable on `ℝ` and `0 < n`. -/
theorem aestronglyMeasurable_comp_div_norm {n : ℕ} (hn : 0 < n) {rho : ℝ → ℝ}
    (hrho : AEStronglyMeasurable rho volume) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ rho (‖y‖ / ‖x‖)) volume := by
  have hmk : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ hrho.mk rho (‖y‖ / ‖x‖)) :=
    hrho.stronglyMeasurable_mk.measurable.comp (measurable_const.div measurable_norm)
  exact hmk.aestronglyMeasurable.congr (ae_div_norm_of_ae hn hrho.ae_eq_mk.symm hy)

end RadialRatioNull

/-! ### Section 2: Technical Reduction -/

section TechnicalReduction

/-- The truncated Taylor-polynomial kernel
`H(x, y) = rho (‖y‖ / ‖x‖) * ∑_{|α| ≤ m} ((-y)^α / α!) ∂^α G(x)`. -/
noncomputable def technicalReductionH (n m : ℕ) (rho : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  rho (‖y‖ / ‖x‖) * ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
    ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * ∏ i, (-y i) ^ α i) *
      MvPolynomial.partialDerivFun α G x

/-- Definitional expansion of `technicalReductionH`. -/
theorem technicalReductionH_def (n m : ℕ) (rho : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    technicalReductionH n m rho G x y =
      rho (‖y‖ / ‖x‖) * ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
        ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * ∏ i, (-y i) ^ α i) *
          MvPolynomial.partialDerivFun α G x := rfl

private lemma measurable_partialDerivFun_of_contDiffOn_compl_zero {n d : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ} (hG : ContDiffOn ℝ (d : ℕ∞ω) G {0}ᶜ)
    {α : Fin n →₀ ℕ} (hα : ∑ i, α i ≤ d) :
    Measurable (MvPolynomial.partialDerivFun α G) := by
  have hcont : ContinuousOn (MvPolynomial.partialDerivFun α G) {0}ᶜ :=
    (hG.partialDerivFun (m := 0) isOpen_compl_singleton α (by
      simpa using (show ((∑ i, α i : ℕ) : ℕ∞ω) ≤ (d : ℕ∞ω) from by
        exact_mod_cast hα))).continuousOn
  exact hcont.measurable_of_countable_compl (by simp)

private lemma measurable_taylorSum_prod {n m : ℕ} {G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hG : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) G {0}ᶜ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
        ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * ∏ i, (-p.2 i) ^ α i) *
          MvPolynomial.partialDerivFun α G p.1) := by
  refine Finset.measurable_sum _ fun α hα ↦ ?_
  have hα_le : ∑ i, α i ≤ m + 1 :=
    (MvPolynomial.mem_multiIndexDegLEFinset.mp hα).trans (Nat.le_succ m)
  have hy : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (MvPolynomial.multiFactorial α : ℝ)⁻¹ * ∏ i, (-p.2 i) ^ α i) :=
    continuous_const.mul (continuous_finsetProd _ fun i _ ↦
      ((EuclideanSpace.proj i).continuous.comp continuous_snd).neg.pow (α i))
  exact hy.measurable.mul
    ((measurable_partialDerivFun_of_contDiffOn_compl_zero hG hα_le).comp measurable_fst)

private lemma abs_prod_neg_pow_le {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (α : Fin n →₀ ℕ) :
    |∏ i : Fin n, (-y i) ^ α i| ≤ ‖y‖ ^ (∑ i : Fin n, α i) := by
  calc |∏ i : Fin n, (-y i) ^ α i|
      = ∏ i : Fin n, |y i| ^ α i := by
        rw [Finset.abs_prod]
        exact Finset.prod_congr rfl fun i _ ↦ by rw [abs_pow, abs_neg]
    _ ≤ ∏ i : Fin n, ‖y‖ ^ α i := by
        gcongr with i _
        exact Real.norm_eq_abs (y i) ▸ PiLp.norm_apply_le y i
    _ = ‖y‖ ^ (∑ i : Fin n, α i) := Finset.prod_pow_eq_pow_sum _ _ _

private lemma enorm_rpow_mul_enorm_rpow_of_pos {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : 0 < ‖x‖) (p q : ℝ) :
    ‖x‖ₑ ^ p * ‖x‖ₑ ^ q = ‖x‖ₑ ^ (p + q) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hx, ENNReal.ofReal_rpow_of_pos hx,
    ENNReal.ofReal_rpow_of_pos hx, ← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _),
    ← Real.rpow_add hx]

private lemma enorm_rpow_of_abs_le_const_mul_rpow {q : ℝ} (hq0 : 0 < q) {g c r p : ℝ}
    (hc : 0 ≤ c) (hr : 0 ≤ r) (hg : |g| ≤ c * r ^ p) :
    ‖g‖ₑ ^ q ≤ ENNReal.ofReal (c ^ q * r ^ (q * p)) := by
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
  refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) hg hq0.le)).trans_eq ?_
  rw [Real.mul_rpow hc (Real.rpow_nonneg hr _), ← Real.rpow_mul hr, mul_comm p q]

private lemma ofReal_mul_rpow_mul_eq {c₁ c₂ p₁ p₂ p₃ r : ℝ} (hc₁ : 0 ≤ c₁)
    (hr : 0 < r) (hexp : p₁ + p₂ = p₃) :
    ENNReal.ofReal (c₁ * r ^ p₁) * ENNReal.ofReal (c₂ * r ^ p₂) =
      ENNReal.ofReal (c₁ * c₂ * r ^ p₃) := by
  rw [← ENNReal.ofReal_mul (mul_nonneg hc₁ (Real.rpow_nonneg hr.le _))]
  congr 1
  calc c₁ * r ^ p₁ * (c₂ * r ^ p₂) = c₁ * c₂ * (r ^ p₁ * r ^ p₂) := by ring
    _ = c₁ * c₂ * r ^ p₃ := by rw [← Real.rpow_add hr, hexp]

private lemma lintegral_enorm_rpow_mul_enorm_eq_ofReal {n : ℕ} {a : ℝ} (ha : -(n : ℝ) < a)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : IsSmoothCompactSupp f) :
    ∫⁻ y : EuclideanSpace ℝ (Fin n), ‖y‖ₑ ^ a * ‖f y‖ₑ =
      ENNReal.ofReal (∫ y : EuclideanSpace ℝ (Fin n), ‖y‖ ^ a * ‖f y‖) := by
  have h := powerWeightedLpNorm_one_eq_ofReal_integral ha hf
  rwa [powerWeightedLpNorm_def, Measure.restrict_univ, inv_one, ENNReal.rpow_one,
    lintegral_congr (fun y ↦ by rw [ENNReal.rpow_one])] at h

private lemma powerWeightedLpNorm_le_add_of_measurableSet {n : ℕ} {q : ℝ} (hq1 : 1 ≤ q)
    (b : ℝ) {E : Type*} [NormedAddCommGroup E] (g : EuclideanSpace ℝ (Fin n) → E)
    {S T : Set (EuclideanSpace ℝ (Fin n))} (hT : MeasurableSet T) :
    powerWeightedLpNorm q b g S ≤
      powerWeightedLpNorm q b g (S ∩ T) + powerWeightedLpNorm q b g (S \ T) := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  rw [powerWeightedLpNorm_def, powerWeightedLpNorm_def, powerWeightedLpNorm_def,
    ← lintegral_add_compl (fun x ↦ ‖x‖ₑ ^ b * ‖g x‖ₑ ^ q) hT,
    Measure.restrict_restrict hT, Measure.restrict_restrict hT.compl, Set.sdiff_eq,
    Set.inter_comm T S, Set.inter_comm Tᶜ S]
  exact ENNReal.rpow_add_le_add_rpow _ _ (inv_nonneg.mpr hq0.le) (inv_le_one_of_one_le₀ hq1)

private lemma powerWeightedLpNorm_le_of_lintegral_le_ofReal_mul_rpow {n : ℕ} {q : ℝ}
    (hq0 : 0 < q) (b Cq a : ℝ) (hCq : 0 ≤ Cq) {y : EuclideanSpace ℝ (Fin n)} (hy : 0 < ‖y‖)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hlint : ∫⁻ x in S, ‖x‖ₑ ^ b * ‖g x‖ₑ ^ q ≤ ENNReal.ofReal (Cq * ‖y‖ ^ (q * a))) :
    powerWeightedLpNorm q b g S ≤ ENNReal.ofReal (Cq ^ q⁻¹) * ‖y‖ₑ ^ a := by
  rw [powerWeightedLpNorm_def]
  refine (ENNReal.rpow_le_rpow hlint (inv_nonneg.mpr hq0.le)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hCq (Real.rpow_nonneg hy.le _))
      (inv_nonneg.mpr hq0.le),
    Real.mul_rpow hCq (Real.rpow_nonneg hy.le _), ← Real.rpow_mul hy.le,
    mul_right_comm q a q⁻¹, mul_inv_cancel₀ hq0.ne', one_mul,
    ENNReal.ofReal_mul (Real.rpow_nonneg hCq _), ← ENNReal.ofReal_rpow_of_pos hy, ofReal_norm]

private lemma norm_rpow_le_max_on_annulus {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {r₁ r₂ b : ℝ}
    (hr₁ : 0 < r₁) (hx1 : r₁ ≤ ‖x‖) (hx2 : ‖x‖ ≤ r₂) :
    ‖x‖ ^ b ≤ max (r₁ ^ b) (r₂ ^ b) := by
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hr₁ hx1
  rcases le_total 0 b with hb | hb
  · exact (Real.rpow_le_rpow hx_pos.le hx2 hb).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos hr₁ hx1 hb).trans (le_max_left _ _)

private lemma powerWeightedLpNorm_integral_kernel_le {n : ℕ} (hn : 0 < n)
    {a q b C : ℝ} (ha : -(n : ℝ) < a) (hq1 : 1 ≤ q) (hC : 0 ≤ C)
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : IsSmoothCompactSupp f)
    (hK_int : ∀ᵐ x ∂volume, Integrable (fun y ↦ K x y • f y) volume)
    (hK_x : ∀ᵐ x ∂volume, AEStronglyMeasurable (fun y ↦ K x y) volume)
    (hK_y : ∀ᵐ y ∂volume, AEStronglyMeasurable (fun x ↦ K x y) volume)
    (hK_slice : ∀ᵐ y ∂volume,
      powerWeightedLpNorm q b (fun x ↦ K x y) Set.univ ≤ ENNReal.ofReal C * ‖y‖ₑ ^ a) :
    powerWeightedLpNorm q b (fun x ↦ ∫ y, K x y • f y) Set.univ ≤
      ENNReal.ofReal (C * ∫ y, ‖y‖ ^ a * ‖f y‖) := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hf_prod : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ f p.2)
      (volume.prod volume) :=
    (hf.continuous.comp continuous_snd).aestronglyMeasurable
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun x y ↦ ‖x‖ₑ ^ (b / q) * ‖K x y • f y‖ₑ
  have hF_meas : AEMeasurable (Function.uncurry F) (volume.prod volume) :=
    (((measurable_eNorm.comp measurable_fst).pow_const (b / q)).aemeasurable).mul
      (hK_meas.smul hf_prod).eNorm
  have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := volume) (ν := volume) (f := F) hF_meas hq1
  rw [one_div] at hmink
  have hlhs : powerWeightedLpNorm q b (fun x ↦ ∫ y, K x y • f y) Set.univ ≤
      (∫⁻ x, (∫⁻ y, F x y) ^ q) ^ q⁻¹ := by
    rw [powerWeightedLpNorm_def, Measure.restrict_univ]
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (inv_nonneg.mpr hq0.le)
    filter_upwards [hK_int, hK_x] with x hx_int hx_m
    have hnorm_int : ‖∫ y, K x y • f y‖ₑ ≤ ∫⁻ y, ‖K x y • f y‖ₑ := by
      rw [← ofReal_norm, ← ofReal_integral_norm_eq_lintegral_eNorm hx_int]
      exact ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
    have hpow_eq : ‖x‖ₑ ^ b * (∫⁻ y, ‖K x y • f y‖ₑ) ^ q = (∫⁻ y, F x y) ^ q := by
      have hconst : ∫⁻ y, F x y = ‖x‖ₑ ^ (b / q) * ∫⁻ y, ‖K x y • f y‖ₑ :=
        lintegral_const_mul'' _ (hx_m.smul hf.aestronglyMeasurable).eNorm
      rw [hconst, ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
        div_mul_cancel₀ b hq0.ne']
    rw [← hpow_eq]
    gcongr
  have hslice : ∀ᵐ y ∂volume, (∫⁻ x, F x y ^ q) ^ q⁻¹ ≤ ENNReal.ofReal C * (‖y‖ₑ ^ a * ‖f y‖ₑ) := by
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    filter_upwards [hK_y, hK_slice] with y hy_m hy_bd
    have hFq : ∀ x, F x y ^ q = (‖x‖ₑ ^ b * ‖K x y‖ₑ ^ q) * ‖f y‖ₑ ^ q := fun x ↦ by
      dsimp only [F]
      rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
        ← ENNReal.rpow_mul, div_mul_cancel₀ b hq0.ne', mul_assoc]
    have hm_x : AEMeasurable (fun x ↦ ‖x‖ₑ ^ b * ‖K x y‖ₑ ^ q) volume :=
      (measurable_eNorm.pow_const b).aemeasurable.mul (hy_m.eNorm.pow_const q)
    calc (∫⁻ x, F x y ^ q) ^ q⁻¹
        = (∫⁻ x, (‖x‖ₑ ^ b * ‖K x y‖ₑ ^ q) * ‖f y‖ₑ ^ q) ^ q⁻¹ := by simp_rw [hFq]
      _ = ((∫⁻ x, ‖x‖ₑ ^ b * ‖K x y‖ₑ ^ q) * ‖f y‖ₑ ^ q) ^ q⁻¹ := by
          congr 1; exact lintegral_mul_const'' (‖f y‖ₑ ^ q) hm_x
      _ = powerWeightedLpNorm q b (fun x ↦ K x y) Set.univ * ‖f y‖ₑ := by
          rw [powerWeightedLpNorm_def, Measure.restrict_univ,
            ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hq0.le), ← ENNReal.rpow_mul,
            mul_inv_cancel₀ hq0.ne', ENNReal.rpow_one]
      _ ≤ (ENNReal.ofReal C * ‖y‖ₑ ^ a) * ‖f y‖ₑ :=
          mul_le_mul_of_nonneg_right hy_bd zero_le
      _ = ENNReal.ofReal C * (‖y‖ₑ ^ a * ‖f y‖ₑ) := mul_assoc _ _ _
  calc powerWeightedLpNorm q b (fun x ↦ ∫ y, K x y • f y) Set.univ
      ≤ (∫⁻ x, (∫⁻ y, F x y) ^ q) ^ q⁻¹ := hlhs
    _ ≤ ∫⁻ y, (∫⁻ x, F x y ^ q) ^ q⁻¹ := hmink
    _ ≤ ∫⁻ y, ENNReal.ofReal C * (‖y‖ₑ ^ a * ‖f y‖ₑ) := lintegral_mono_ae hslice
    _ = ENNReal.ofReal C * ∫⁻ y, ‖y‖ₑ ^ a * ‖f y‖ₑ :=
        lintegral_const_mul'' _ ((measurable_eNorm.pow_const a).aemeasurable.mul
          hf.aestronglyMeasurable.eNorm)
    _ = ENNReal.ofReal C * ENNReal.ofReal (∫ y, ‖y‖ ^ a * ‖f y‖) := by
        rw [lintegral_enorm_rpow_mul_enorm_eq_ofReal ha hf]
    _ = ENNReal.ofReal (C * ∫ y, ‖y‖ ^ a * ‖f y‖) := (ENNReal.ofReal_mul hC).symm

private lemma integrable_homogeneous_sub_smul {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam0 : 0 < lam)
    {G : EuclideanSpace ℝ (Fin n) → ℝ} (hG_meas : Measurable G) {C_G : ℝ} (hC_G : 0 ≤ C_G)
    (hG_bd : ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 → |G z| ≤ C_G * ‖z‖ ^ (lam - (n : ℝ)))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : IsSmoothCompactSupp f)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ G (x - y) • f y) volume := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨R_f, _, hRf⟩ := hf.exists_tsupport_subset_ball
  obtain ⟨M_f, hMf⟩ := hf.continuous.bounded_above_of_compact_support hf.2
  have hm : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦ G (x - y) • f y) volume :=
    (hG_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.smul
      hf.aestronglyMeasurable
  have hs : -(n : ℝ) < lam - (n : ℝ) := by linarith
  have hpt : ∀ᵐ y ∂volume, ‖G (x - y) • f y‖ₑ ≤
      ENNReal.ofReal (C_G * max M_f 0) *
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (‖x‖ + R_f)).indicator
          (fun z ↦ ‖z‖ₑ ^ (lam - (n : ℝ))) (x - y) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with y hyx
    by_cases hy : y ∈ tsupport f
    · have hy_norm : ‖y‖ < R_f := by simpa [Metric.mem_ball, dist_zero_right] using hRf hy
      have hxy_ne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
      have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr hxy_ne
      have hxy_mem : x - y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (‖x‖ + R_f) := by
        rw [Metric.mem_ball, dist_zero_right]
        calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
          _ < ‖x‖ + R_f := by linarith
      rw [Set.indicator_of_mem hxy_mem, eNorm_smul, Real.eNorm_eq_ofReal_abs, ← ofReal_norm,
        ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hxy_pos,
        ← ENNReal.ofReal_mul (mul_nonneg hC_G (le_max_right M_f 0)),
        ← ENNReal.ofReal_mul (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc |G (x - y)| * ‖f y‖
          ≤ (C_G * ‖x - y‖ ^ (lam - (n : ℝ))) * max M_f 0 :=
            mul_le_mul (hG_bd (x - y) hxy_ne) ((hMf y).trans (le_max_left M_f 0))
              (norm_nonneg _) (mul_nonneg hC_G (Real.rpow_nonneg hxy_pos.le _))
        _ = C_G * max M_f 0 * ‖x - y‖ ^ (lam - (n : ℝ)) := by ring
    · rw [image_eq_zero_of_notMem_tsupport hy, smul_zero, eNorm_zero]; exact zero_le
  have hlt : ∫⁻ y, ‖G (x - y) • f y‖ₑ < ⊤ := by
    calc ∫⁻ y, ‖G (x - y) • f y‖ₑ
        ≤ ∫⁻ y, ENNReal.ofReal (C_G * max M_f 0) *
            (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (‖x‖ + R_f)).indicator
              (fun z ↦ ‖z‖ₑ ^ (lam - (n : ℝ))) (x - y) := lintegral_mono_ae hpt
      _ = ENNReal.ofReal (C_G * max M_f 0) *
            ∫⁻ y, (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (‖x‖ + R_f)).indicator
              (fun z ↦ ‖z‖ₑ ^ (lam - (n : ℝ))) (x - y) :=
          lintegral_const_mul'' _ (((measurable_eNorm.pow_const _).indicator
            measurableSet_ball).comp (measurable_const.sub measurable_id)).aemeasurable
      _ = ENNReal.ofReal (C_G * max M_f 0) *
            ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (‖x‖ + R_f),
              ‖z‖ₑ ^ (lam - (n : ℝ)) := by
          rw [lintegral_sub_left_eq_self (fun z ↦ (Metric.ball (0 : EuclideanSpace ℝ (Fin n))
            (‖x‖ + R_f)).indicator (fun w ↦ ‖w‖ₑ ^ (lam - (n : ℝ))) z) x,
            lintegral_indicator measurableSet_ball (fun w ↦ ‖w‖ₑ ^ (lam - (n : ℝ)))]
      _ < ⊤ := by
          rcases le_or_gt 0 (‖x‖ + R_f) with hR | hR
          · rw [setLIntegral_norm_rpow_ball hs hR]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
          · rw [Metric.ball_eq_empty.mpr hR.le, setLIntegral_empty, mul_zero]
            exact ENNReal.zero_lt_top
  exact ⟨hm, hlt⟩

private lemma integrable_taylor_mul_smul {n m : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw_meas : AEStronglyMeasurable w volume)
    {M : ℝ} (hw_bd : ∀ᵐ y, |w y| ≤ M)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : IsSmoothCompactSupp f)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (w y * ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
        ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * ∏ i, (-y i) ^ α i) *
          MvPolynomial.partialDerivFun α G x) • f y) volume := by
  have hterm : ∀ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
      Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        (((MvPolynomial.multiFactorial α : ℝ)⁻¹ * MvPolynomial.partialDerivFun α G x) * w y) •
          ((∏ i, (-y i) ^ α i) • f y)) volume := by
    intro α _
    let c := (MvPolynomial.multiFactorial α : ℝ)⁻¹ * MvPolynomial.partialDerivFun α G x
    have hbase := hf.integrable_prod_neg_pow_smul α
    refine (hbase.norm.const_mul (|c| * M)).mono'
      ((hw_meas.const_mul c).smul hbase.aestronglyMeasurable) ?_
    filter_upwards [hw_bd] with y hy
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    dsimp only [c]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      (norm_nonneg ((∏ i, (-y i) ^ α i) • f y))
  refine (integrable_finsetSum _ hterm).congr (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [smul_smul]; congr 1; ring

private lemma technical_reduction_outer_bound {n : ℕ} (hn : 0 < n) {lam a q b r : ℝ}
    (hlam : lam < n) (hq1 : 1 ≤ q) (hscaling : (n + b) / q = n - lam + a) (hr : 1 < r)
    {rho : ℝ → ℝ} (hrho_one : ∀ᵐ t ∂volume.restrict (Set.Icc 0 (1 / (2 * r))), rho t = 1)
    {G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hG_cd : ContDiffOn ℝ ((Nat.floor a + 1 : ℕ) : ℕ∞ω) G {0}ᶜ)
    (hG_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, G (t • x) = t ^ (lam - (n : ℝ)) * G x) :
    ∃ C₁ ≥ 0, ∀ {y : EuclideanSpace ℝ (Fin n)}, y ≠ 0 →
      powerWeightedLpNorm q b
        (fun x ↦ G (x - y) - technicalReductionH n (Nat.floor a) rho G x y)
        (Metric.ball 0 (2 * r * ‖y‖))ᶜ ≤
        ENNReal.ofReal C₁ * ‖y‖ₑ ^ a := by
  let m : ℕ := Nat.floor a
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hr0 : 0 < r := zero_lt_one.trans hr
  obtain ⟨C_D, hC_D, hbd⟩ := exists_norm_iteratedFDeriv_le_of_homogeneous hG_cd hG_hom
  let C_t : ℝ := (((m + 1).factorial : ℝ)⁻¹) * C_D *
    (1 / 2 : ℝ) ^ (lam - (n : ℝ) - ((m + 1 : ℕ) : ℝ))
  have hCt : 0 ≤ C_t := by positivity
  let s₁ : ℝ := b + q * (lam - (n : ℝ) - ((m + 1 : ℕ) : ℝ))
  have hnb : (n - lam + a) * q = n + b := (eq_div_iff hq0.ne').mp hscaling.symm
  have hns₁ : (n : ℝ) + s₁ = q * (a - ((m + 1 : ℕ) : ℝ)) := by dsimp only [s₁]; linarith
  have hs₁ : s₁ < -(n : ℝ) := by
    have ha_lt : a < ((m + 1 : ℕ) : ℝ) := by
      simpa [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one a
    have hneg : q * (a - ((m + 1 : ℕ) : ℝ)) < 0 := mul_neg_of_pos_of_neg hq0 (sub_neg.mpr ha_lt)
    linarith
  have hI_ext_lt : ∫⁻ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ, ‖u‖ₑ ^ s₁ < ⊤ :=
    (setLIntegral_norm_rpow_compl_ball hn hs₁ one_pos).2
  let I_ext : ℝ := (∫⁻ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ, ‖u‖ₑ ^ s₁).toReal
  let Cq₁ : ℝ := C_t ^ q * ((2 * r) ^ ((n : ℝ) + s₁) * I_ext)
  have hCq₁ : 0 ≤ Cq₁ := by positivity
  refine ⟨Cq₁ ^ q⁻¹, Real.rpow_nonneg hCq₁ _, fun {y} hy ↦ ?_⟩
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hR_pos : 0 < 2 * r * ‖y‖ := by positivity
  have hx_ae_one := ae_div_norm_of_ae hn
    ((ae_restrict_iff' measurableSet_Icc).mp hrho_one) hy
  let S₁ : Set (EuclideanSpace ℝ (Fin n)) := (Metric.ball 0 (2 * r * ‖y‖))ᶜ
  have hpt_ae : ∀ᵐ x ∂volume.restrict S₁,
      ‖x‖ₑ ^ b * ‖G (x - y) - technicalReductionH n m rho G x y‖ₑ ^ q ≤
        ENNReal.ofReal (C_t ^ q * ‖y‖ ^ (q * ((m + 1 : ℕ) : ℝ))) * ‖x‖ₑ ^ s₁ := by
    filter_upwards [ae_restrict_of_ae hx_ae_one, ae_restrict_mem measurableSet_ball.compl]
      with x hx_rho hx_mem
    have hxR : 2 * r * ‖y‖ ≤ ‖x‖ := by
      simpa [S₁, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hx_mem
    have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hR_pos hxR
    have hdiv_mem : ‖y‖ / ‖x‖ ∈ Set.Icc (0 : ℝ) (1 / (2 * r)) := by
      refine ⟨div_nonneg (norm_nonneg _) hx_pos.le, ?_⟩
      rw [div_le_div_iff₀ hx_pos (by positivity)]; linarith
    have hx_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖x‖ / 2 ≤ ‖x + t • (-y)‖ := fun t ht ↦ by
      have hty : ‖t • (-y)‖ ≤ ‖y‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht.1, norm_neg]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      have hy_half : ‖y‖ ≤ ‖x‖ / 2 := by nlinarith
      have htri := norm_add_le (x + t • (-y)) (-(t • (-y)))
      simp only [add_neg_cancel_right, norm_neg] at htri
      linarith
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        x + t • (-y) ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := fun t ht ↦
      norm_pos_iff.mp (lt_of_lt_of_le (half_pos hx_pos) (hx_seg t ht))
    have hexp_nonpos : lam - (n : ℝ) - ((m + 1 : ℕ) : ℝ) ≤ 0 := by
      have hm1 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
    have hM : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ (m + 1) G (x + t • (-y))‖ ≤
          C_D * (‖x‖ / 2) ^ (lam - (n : ℝ) - ((m + 1 : ℕ) : ℝ)) := fun t ht ↦
      (hbd _ (hseg t ht)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (half_pos hx_pos) (hx_seg t ht) hexp_nonpos) hC_D)
    have htay := MvPolynomial.norm_sub_sum_partialDerivFun_le (F := ℝ) m hG_cd
      isOpen_compl_singleton le_rfl (x := x) (y := -y) hseg hM
    have hker_eq : ‖G (x + -y) - ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
        ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * ∏ i, (-y) i ^ α i) •
          MvPolynomial.partialDerivFun α G x‖ =
        |G (x - y) - technicalReductionH n m rho G x y| := by
      rw [technicalReductionH_def, hx_rho hdiv_mem, one_mul, Real.norm_eq_abs]
      simp [sub_eq_add_neg, smul_eq_mul, PiLp.neg_apply]
    rw [hker_eq, norm_neg] at htay
    have hpt_real : |G (x - y) - technicalReductionH n m rho G x y| ≤
        (C_t * ‖y‖ ^ (m + 1)) * ‖x‖ ^ (lam - (n : ℝ) - ((m + 1 : ℕ) : ℝ)) := by
      refine htay.trans_eq ?_
      rw [div_eq_mul_one_div, mul_comm ‖x‖ (1 / 2), Real.mul_rpow (by norm_num) hx_pos.le]
      dsimp only [C_t]; ring
    have hq_le := enorm_rpow_of_abs_le_const_mul_rpow hq0 (mul_nonneg hCt (pow_nonneg
      (norm_nonneg _) _)) hx_pos.le hpt_real
    rw [Real.mul_rpow hCt (pow_nonneg (norm_nonneg _) _), ← Real.rpow_natCast ‖y‖ (m + 1),
      ← Real.rpow_mul (norm_nonneg _), mul_comm ((m + 1 : ℕ) : ℝ) q] at hq_le
    calc ‖x‖ₑ ^ b * ‖G (x - y) - technicalReductionH n m rho G x y‖ₑ ^ q
        ≤ ‖x‖ₑ ^ b * (ENNReal.ofReal (C_t ^ q * ‖y‖ ^ (q * ((m + 1 : ℕ) : ℝ))) *
            ‖x‖ₑ ^ (q * (lam - (n : ℝ) - ((m + 1 : ℕ) : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left (hq_le.trans_eq ?_) zero_le
          rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hCt _)
            (Real.rpow_nonneg (norm_nonneg _) _)), ← ENNReal.ofReal_rpow_of_pos hx_pos, ofReal_norm]
      _ = ENNReal.ofReal (C_t ^ q * ‖y‖ ^ (q * ((m + 1 : ℕ) : ℝ))) * ‖x‖ₑ ^ s₁ := by
          rw [mul_left_comm, enorm_rpow_mul_enorm_rpow_of_pos hx_pos]
  have hlint : ∫⁻ x in S₁, ‖x‖ₑ ^ b * ‖G (x - y) - technicalReductionH n m rho G x y‖ₑ ^ q ≤
      ENNReal.ofReal (Cq₁ * ‖y‖ ^ (q * a)) := by
    have hI_ext_eq : ∫⁻ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ, ‖u‖ₑ ^ s₁ =
        ENNReal.ofReal I_ext := (ENNReal.ofReal_toReal hI_ext_lt.ne).symm
    calc ∫⁻ x in S₁, ‖x‖ₑ ^ b * ‖G (x - y) - technicalReductionH n m rho G x y‖ₑ ^ q
        ≤ ∫⁻ x in S₁, ENNReal.ofReal (C_t ^ q * ‖y‖ ^ (q * ((m + 1 : ℕ) : ℝ))) * ‖x‖ₑ ^ s₁ :=
          lintegral_mono_ae hpt_ae
      _ = ENNReal.ofReal (C_t ^ q * ‖y‖ ^ (q * ((m + 1 : ℕ) : ℝ))) * ∫⁻ x in S₁, ‖x‖ₑ ^ s₁ :=
          lintegral_const_mul'' _ (measurable_eNorm.pow_const s₁).aemeasurable.restrict
      _ = ENNReal.ofReal (C_t ^ q * ‖y‖ ^ (q * ((m + 1 : ℕ) : ℝ))) *
            ENNReal.ofReal ((2 * r) ^ ((n : ℝ) + s₁) * I_ext * ‖y‖ ^ ((n : ℝ) + s₁)) := by
          rw [(setLIntegral_norm_rpow_compl_ball hn hs₁ hR_pos).1, hI_ext_eq,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hR_pos.le _)]
          congr 2; rw [Real.mul_rpow (by positivity) hy_pos.le]; ring
      _ = ENNReal.ofReal (Cq₁ * ‖y‖ ^ (q * a)) := by
          exact (ofReal_mul_rpow_mul_eq (Real.rpow_nonneg hCt _) hy_pos
            (show q * ((m + 1 : ℕ) : ℝ) + ((n : ℝ) + s₁) = q * a by rw [hns₁]; ring))
  exact powerWeightedLpNorm_le_of_lintegral_le_ofReal_mul_rpow hq0 b Cq₁ a hCq₁ hy_pos hlint

private lemma technical_reduction_inner_G_bound {n : ℕ} (hn : 0 < n) {lam a q b r : ℝ}
    (hlam : lam < n) (ha : 0 ≤ a) (hq1 : 1 ≤ q) (hq_lt : q < n / (n - lam))
    (hscaling : (n + b) / q = n - lam + a) (hr : 1 < r)
    {G : EuclideanSpace ℝ (Fin n) → ℝ} {C_G : ℝ} (hC_G : 0 ≤ C_G)
    (hG_bd : ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 → |G z| ≤ C_G * ‖z‖ ^ (lam - (n : ℝ))) :
    ∃ C₂ ≥ 0, ∀ {y : EuclideanSpace ℝ (Fin n)}, y ≠ 0 →
      powerWeightedLpNorm q b (fun x ↦ G (x - y)) (Metric.ball 0 (2 * r * ‖y‖)) ≤
        ENNReal.ofReal C₂ * ‖y‖ₑ ^ a := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hnb : (n - lam + a) * q = n + b := (eq_div_iff hq0.ne').mp hscaling.symm
  have hnb_pos : 0 < (n : ℝ) + b := by rw [← hnb]; exact mul_pos (by linarith) hq0
  have hb_neg_n : -(n : ℝ) < b := by linarith
  let s₂ : ℝ := q * (lam - (n : ℝ))
  have hs₂ : -(n : ℝ) < s₂ := by
    have hq_mul : q * ((n : ℝ) - lam) < n := (lt_div_iff₀ (sub_pos.mpr hlam)).mp hq_lt
    dsimp only [s₂]; linarith
  let V₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hV₁ : 0 ≤ V₁ := measureReal_nonneg
  let Cq_B0 : ℝ := (C_G * (1 / 2 : ℝ) ^ (lam - (n : ℝ))) ^ q *
    ((n : ℝ) * V₁ / ((n : ℝ) + b) * (1 / 2 : ℝ) ^ ((n : ℝ) + b))
  have hCq_B0 : 0 ≤ Cq_B0 := mul_nonneg (Real.rpow_nonneg (mul_nonneg hC_G (by positivity)) _)
    (mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hV₁) hnb_pos.le) (by positivity))
  let K_b : ℝ := max ((1 / 2 : ℝ) ^ b) ((2 * r) ^ b)
  have hK_b : 0 ≤ K_b := le_trans (by positivity) (le_max_left _ _)
  let Cq_A : ℝ := K_b * C_G ^ q * ((n : ℝ) * V₁ / ((n : ℝ) + s₂) * (2 * r + 1) ^ ((n : ℝ) + s₂))
  have hCq_A : 0 ≤ Cq_A := mul_nonneg (mul_nonneg hK_b (Real.rpow_nonneg hC_G _))
    (mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hV₁) (by linarith)) (by positivity))
  refine ⟨Cq_B0 ^ q⁻¹ + Cq_A ^ q⁻¹,
    add_nonneg (Real.rpow_nonneg hCq_B0 _) (Real.rpow_nonneg hCq_A _), fun {y} hy ↦ ?_⟩
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let S₂ : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 (2 * r * ‖y‖)
  let B₀ : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 (‖y‖ / 2)
  have hB₀_bound : powerWeightedLpNorm q b (fun x ↦ G (x - y)) (S₂ ∩ B₀) ≤
      ENNReal.ofReal (Cq_B0 ^ q⁻¹) * ‖y‖ₑ ^ a := by
    refine (powerWeightedLpNorm_mono_set hq0 b _ Set.inter_subset_right).trans ?_
    have hpt : ∀ x ∈ B₀, ‖x‖ₑ ^ b * ‖G (x - y)‖ₑ ^ q ≤
        ENNReal.ofReal ((C_G * (1 / 2 : ℝ) ^ (lam - (n : ℝ))) ^ q * ‖y‖ ^ (q * (lam - (n : ℝ)))) *
          ‖x‖ₑ ^ b := by
      intro x hx
      have hx_half : ‖x‖ < ‖y‖ / 2 := by simpa [B₀, Metric.mem_ball, dist_zero_right] using hx
      have hxy_half : ‖y‖ / 2 < ‖x - y‖ := by
        have htri := norm_sub_le x (x - y); simp only [sub_sub_cancel] at htri; linarith
      have hxy_ne : x - y ≠ 0 := norm_pos_iff.mp (lt_trans (half_pos hy_pos) hxy_half)
      have hG_pt : |G (x - y)| ≤ C_G * (1 / 2 : ℝ) ^ (lam - (n : ℝ)) * ‖y‖ ^ (lam - (n : ℝ)) := by
        refine (hG_bd (x - y) hxy_ne).trans ?_
        have hpow := Real.rpow_le_rpow_of_nonpos (half_pos hy_pos) hxy_half.le
          (show lam - (n : ℝ) ≤ 0 by linarith)
        rw [div_eq_mul_one_div, mul_comm ‖y‖ (1 / 2), Real.mul_rpow (by norm_num) hy_pos.le] at hpow
        exact (mul_le_mul_of_nonneg_left hpow hC_G).trans_eq (by ring)
      calc ‖x‖ₑ ^ b * ‖G (x - y)‖ₑ ^ q
          ≤ ‖x‖ₑ ^ b * ENNReal.ofReal ((C_G * (1 / 2 : ℝ) ^ (lam - (n : ℝ))) ^ q *
              ‖y‖ ^ (q * (lam - (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left (enorm_rpow_of_abs_le_const_mul_rpow hq0
              (mul_nonneg hC_G (by positivity)) hy_pos.le hG_pt) zero_le
        _ = _ := mul_comm _ _
    have hlint : ∫⁻ x in B₀, ‖x‖ₑ ^ b * ‖G (x - y)‖ₑ ^ q ≤
        ENNReal.ofReal (Cq_B0 * ‖y‖ ^ (q * a)) := by
      calc ∫⁻ x in B₀, ‖x‖ₑ ^ b * ‖G (x - y)‖ₑ ^ q
          ≤ ∫⁻ x in B₀, ENNReal.ofReal ((C_G * (1 / 2 : ℝ) ^ (lam - (n : ℝ))) ^ q *
              ‖y‖ ^ (q * (lam - (n : ℝ)))) * ‖x‖ₑ ^ b :=
            lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_ball hpt)
        _ = ENNReal.ofReal ((C_G * (1 / 2 : ℝ) ^ (lam - (n : ℝ))) ^ q *
              ‖y‖ ^ (q * (lam - (n : ℝ)))) *
              ENNReal.ofReal ((n : ℝ) * V₁ / ((n : ℝ) + b) * (1 / 2 : ℝ) ^ ((n : ℝ) + b) *
                ‖y‖ ^ ((n : ℝ) + b)) := by
            rw [lintegral_const_mul'' _ (measurable_eNorm.pow_const b).aemeasurable.restrict,
              setLIntegral_norm_rpow_ball hb_neg_n (half_pos hy_pos).le]
            congr 2; rw [Real.div_rpow hy_pos.le zero_le_two, one_div, Real.inv_rpow zero_le_two]
            ring
        _ = ENNReal.ofReal (Cq_B0 * ‖y‖ ^ (q * a)) :=
            ofReal_mul_rpow_mul_eq (Real.rpow_nonneg (mul_nonneg hC_G (by positivity)) _)
              hy_pos (by linarith)
    exact powerWeightedLpNorm_le_of_lintegral_le_ofReal_mul_rpow hq0 b Cq_B0 a hCq_B0 hy_pos hlint
  have hA_bound : powerWeightedLpNorm q b (fun x ↦ G (x - y)) (S₂ \ B₀) ≤
      ENNReal.ofReal (Cq_A ^ q⁻¹) * ‖y‖ₑ ^ a := by
    have hpt_ae : ∀ᵐ x ∂volume.restrict (S₂ \ B₀),
        ‖x‖ₑ ^ b * ‖G (x - y)‖ₑ ^ q ≤ ENNReal.ofReal (K_b * C_G ^ q * ‖y‖ ^ b) * ‖x - y‖ₑ ^ s₂ := by
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton y)),
        ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with x hxy hx
      have hx1 : ‖y‖ / 2 ≤ ‖x‖ := by
        simpa [B₀, Metric.mem_ball, dist_zero_right, not_lt] using hx.2
      have hx2 : ‖x‖ ≤ 2 * r * ‖y‖ :=
        le_of_lt (by simpa [S₂, Metric.mem_ball, dist_zero_right] using hx.1)
      have hxb_le : ‖x‖ₑ ^ b ≤ ENNReal.ofReal (K_b * ‖y‖ ^ b) := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (lt_of_lt_of_le (half_pos hy_pos) hx1)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hxb_r := norm_rpow_le_max_on_annulus (b := b) (half_pos hy_pos) hx1 hx2
        rwa [div_eq_mul_one_div, mul_comm ‖y‖ (1 / 2), Real.mul_rpow (by norm_num) hy_pos.le,
          Real.mul_rpow (by positivity) hy_pos.le,
          ← max_mul_of_nonneg _ _ (Real.rpow_nonneg hy_pos.le b)] at hxb_r
      have hxy_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
      have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr hxy_ne
      have hG_q := enorm_rpow_of_abs_le_const_mul_rpow hq0 hC_G hxy_pos.le (hG_bd (x - y) hxy_ne)
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hC_G _), ← ENNReal.ofReal_rpow_of_pos hxy_pos,
        ofReal_norm] at hG_q
      calc ‖x‖ₑ ^ b * ‖G (x - y)‖ₑ ^ q
          ≤ ENNReal.ofReal (K_b * ‖y‖ ^ b) * (ENNReal.ofReal (C_G ^ q) * ‖x - y‖ₑ ^ s₂) :=
            mul_le_mul' hxb_le hG_q
        _ = ENNReal.ofReal (K_b * C_G ^ q * ‖y‖ ^ b) * ‖x - y‖ₑ ^ s₂ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hK_b (Real.rpow_nonneg hy_pos.le _))]
            congr 2; ring
    have htrans : ∫⁻ x in S₂ \ B₀, ‖x - y‖ₑ ^ s₂ ≤
        ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((2 * r + 1) * ‖y‖), ‖z‖ₑ ^ s₂ := by
      have hsub_ind : ∀ x, (S₂ \ B₀).indicator (fun x ↦ ‖x - y‖ₑ ^ s₂) x ≤
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((2 * r + 1) * ‖y‖)).indicator
            (fun z ↦ ‖z‖ₑ ^ s₂) (x - y) := fun x ↦ by
        by_cases hx : x ∈ S₂ \ B₀
        · have hx_norm : ‖x‖ < 2 * r * ‖y‖ := by
            simpa [S₂, Metric.mem_ball, dist_zero_right] using hx.1
          have hxy_mem :
              x - y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((2 * r + 1) * ‖y‖) := by
            rw [Metric.mem_ball, dist_zero_right]
            calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
              _ < 2 * r * ‖y‖ + ‖y‖ := by linarith
              _ = (2 * r + 1) * ‖y‖ := by ring
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxy_mem]
        · rw [Set.indicator_of_notMem hx]; exact zero_le
      calc ∫⁻ x in S₂ \ B₀, ‖x - y‖ₑ ^ s₂
          = ∫⁻ x, (S₂ \ B₀).indicator (fun x ↦ ‖x - y‖ₑ ^ s₂) x :=
            (lintegral_indicator (measurableSet_ball.diff measurableSet_ball) _).symm
        _ ≤ ∫⁻ x, (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((2 * r + 1) * ‖y‖)).indicator
              (fun z ↦ ‖z‖ₑ ^ s₂) (x - y) := lintegral_mono hsub_ind
        _ = ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((2 * r + 1) * ‖y‖), ‖z‖ₑ ^ s₂ := by
            rw [lintegral_sub_right_eq_self _ y, lintegral_indicator measurableSet_ball]
    have hlint : ∫⁻ x in S₂ \ B₀, ‖x‖ₑ ^ b * ‖G (x - y)‖ₑ ^ q ≤
        ENNReal.ofReal (Cq_A * ‖y‖ ^ (q * a)) := by
      calc ∫⁻ x in S₂ \ B₀, ‖x‖ₑ ^ b * ‖G (x - y)‖ₑ ^ q
          ≤ ENNReal.ofReal (K_b * C_G ^ q * ‖y‖ ^ b) * ∫⁻ x in S₂ \ B₀, ‖x - y‖ₑ ^ s₂ := by
            refine (lintegral_mono_ae hpt_ae).trans_eq ?_
            exact lintegral_const_mul'' _ ((measurable_id.sub measurable_const).eNorm.pow_const
              s₂).aemeasurable.restrict
        _ ≤ ENNReal.ofReal (K_b * C_G ^ q * ‖y‖ ^ b) *
              ENNReal.ofReal ((n : ℝ) * V₁ / ((n : ℝ) + s₂) * (2 * r + 1) ^ ((n : ℝ) + s₂) *
                ‖y‖ ^ ((n : ℝ) + s₂)) := by
            refine mul_le_mul_of_nonneg_left (htrans.trans_eq ?_) zero_le
            rw [setLIntegral_norm_rpow_ball hs₂ (by positivity)]
            congr 1; rw [Real.mul_rpow (by positivity) hy_pos.le]; ring
        _ = ENNReal.ofReal (Cq_A * ‖y‖ ^ (q * a)) :=
            ofReal_mul_rpow_mul_eq (mul_nonneg hK_b (Real.rpow_nonneg hC_G _))
              hy_pos (by dsimp only [s₂]; linarith)
    exact powerWeightedLpNorm_le_of_lintegral_le_ofReal_mul_rpow hq0 b Cq_A a hCq_A hy_pos hlint
  calc powerWeightedLpNorm q b (fun x ↦ G (x - y)) S₂
      ≤ powerWeightedLpNorm q b (fun x ↦ G (x - y)) (S₂ ∩ B₀) +
          powerWeightedLpNorm q b (fun x ↦ G (x - y)) (S₂ \ B₀) :=
        powerWeightedLpNorm_le_add_of_measurableSet hq1 b _ measurableSet_ball
    _ ≤ ENNReal.ofReal (Cq_B0 ^ q⁻¹) * ‖y‖ₑ ^ a + ENNReal.ofReal (Cq_A ^ q⁻¹) * ‖y‖ₑ ^ a :=
        add_le_add hB₀_bound hA_bound
    _ = ENNReal.ofReal (Cq_B0 ^ q⁻¹ + Cq_A ^ q⁻¹) * ‖y‖ₑ ^ a := by
        rw [← add_mul, ENNReal.ofReal_add (Real.rpow_nonneg hCq_B0 _) (Real.rpow_nonneg hCq_A _)]

private lemma technical_reduction_inner_H_bound {n : ℕ} (hn : 0 < n) {lam a q b r : ℝ}
    (hlam : lam < n) (hq1 : 1 ≤ q) (hscaling : (n + b) / q = n - lam + a) (hr : 1 < r)
    {rho : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hrho_bdd : ∀ᵐ t, |rho t| ≤ M)
    (hrho_supp : ∀ᵐ t ∂volume.restrict (Set.Icc 0 (1 / r))ᶜ, rho t = 0)
    {G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hG_cd : ContDiffOn ℝ ((Nat.floor a + 1 : ℕ) : ℕ∞ω) G {0}ᶜ)
    (hG_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, G (t • x) = t ^ (lam - (n : ℝ)) * G x) :
    ∃ C₃ ≥ 0, ∀ {y : EuclideanSpace ℝ (Fin n)}, y ≠ 0 →
      powerWeightedLpNorm q b (fun x ↦ technicalReductionH n (Nat.floor a) rho G x y)
          (Metric.ball 0 (2 * r * ‖y‖)) ≤
        ENNReal.ofReal C₃ * ‖y‖ₑ ^ a := by
  let m : ℕ := Nat.floor a
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hC_deriv_ex : ∀ α : Fin n →₀ ℕ,
      ∃ C_α ≥ 0, ∑ i, α i ≤ m + 1 → ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
        |MvPolynomial.partialDerivFun α G x| ≤ C_α * ‖x‖ ^ (lam - (n : ℝ) - (∑ i, α i : ℝ)) := by
    intro α
    by_cases hα : ∑ i, α i ≤ m + 1
    · obtain ⟨C_α, hC_α, hbd⟩ := exists_norm_partialDerivFun_le_of_homogeneous hG_cd hG_hom α hα
      exact ⟨C_α, hC_α, fun _ ↦ hbd⟩
    · exact ⟨0, le_rfl, fun h ↦ (hα h).elim⟩
  choose C_deriv hC_deriv_nonneg hC_deriv_bd using hC_deriv_ex
  let C_H : ℝ := M * ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
    ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * C_deriv α) * r ^ (lam - (n : ℝ) - (∑ i, α i : ℝ))
  have hC_H : 0 ≤ C_H := mul_nonneg hM (Finset.sum_nonneg fun α _ ↦
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hC_deriv_nonneg α))
      (Real.rpow_nonneg hr0.le _))
  let K_r : ℝ := max (r ^ b) ((2 * r) ^ b)
  have hK_r : 0 ≤ K_r := le_trans (Real.rpow_nonneg hr0.le _) (le_max_left _ _)
  let V₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hV₁ : 0 ≤ V₁ := measureReal_nonneg
  let Cq₃ : ℝ := K_r * C_H ^ q * ((2 * r) ^ (n : ℝ) * V₁)
  have hCq₃ : 0 ≤ Cq₃ := by positivity
  refine ⟨Cq₃ ^ q⁻¹, Real.rpow_nonneg hCq₃ _, fun {y} hy ↦ ?_⟩
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let S₂ : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 (2 * r * ‖y‖)
  let B_r : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 (r * ‖y‖)
  have hzero_supp : powerWeightedLpNorm q b (fun x ↦ technicalReductionH n m rho G x y)
      (S₂ ∩ B_r) = 0 := by
    refine powerWeightedLpNorm_eq_zero_of_ae_zero hq0 b ?_
    filter_upwards [ae_restrict_of_ae (ae_div_norm_of_ae hn
        ((ae_restrict_iff' measurableSet_Icc.compl).mp hrho_supp) hy),
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))),
      ae_restrict_mem (measurableSet_ball.inter measurableSet_ball)] with x hx_rho hx0 hx_mem
    have hx_lt : ‖x‖ < r * ‖y‖ := by simpa [B_r, Metric.mem_ball, dist_zero_right] using hx_mem.2
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hnot : ‖y‖ / ‖x‖ ∉ Set.Icc (0 : ℝ) (1 / r) := fun hmem ↦ by
      have hle := hmem.2; rw [div_le_div_iff₀ hx_pos hr0] at hle; linarith
    rw [technicalReductionH_def, hx_rho hnot, zero_mul]
  have hann_bound : powerWeightedLpNorm q b (fun x ↦ technicalReductionH n m rho G x y)
      (S₂ \ B_r) ≤ ENNReal.ofReal (Cq₃ ^ q⁻¹) * ‖y‖ₑ ^ a := by
    have hpt_ae : ∀ᵐ x ∂volume.restrict (S₂ \ B_r),
        ‖x‖ₑ ^ b * ‖technicalReductionH n m rho G x y‖ₑ ^ q ≤
          ENNReal.ofReal (K_r * C_H ^ q * ‖y‖ ^ (b + q * (lam - (n : ℝ)))) := by
      filter_upwards [ae_restrict_of_ae (ae_div_norm_of_ae hn hrho_bdd hy),
        ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with x hx_bd hx_mem
      have hx1 : r * ‖y‖ ≤ ‖x‖ := by
        simpa [B_r, Metric.mem_ball, dist_zero_right, not_lt] using hx_mem.2
      have hx2 : ‖x‖ ≤ 2 * r * ‖y‖ :=
        le_of_lt (by simpa [S₂, Metric.mem_ball, dist_zero_right] using hx_mem.1)
      have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le (mul_pos hr0 hy_pos) hx1
      have hxb_le : ‖x‖ₑ ^ b ≤ ENNReal.ofReal (K_r * ‖y‖ ^ b) := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hx_pos]
        refine ENNReal.ofReal_le_ofReal ?_
        have hxb_r := norm_rpow_le_max_on_annulus (b := b) (mul_pos hr0 hy_pos) hx1 hx2
        rwa [Real.mul_rpow hr0.le hy_pos.le, Real.mul_rpow (by positivity) hy_pos.le,
          ← max_mul_of_nonneg _ _ (Real.rpow_nonneg hy_pos.le b)] at hxb_r
      have hH_le : |technicalReductionH n m rho G x y| ≤ C_H * ‖y‖ ^ (lam - (n : ℝ)) := by
        rw [technicalReductionH_def, abs_mul]
        have hsum_le : |∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
            ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * ∏ i, (-y i) ^ α i) *
              MvPolynomial.partialDerivFun α G x| ≤
            (∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
              ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * C_deriv α) *
                r ^ (lam - (n : ℝ) - (∑ i, α i : ℝ))) * ‖y‖ ^ (lam - (n : ℝ)) := by
          rw [Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α hα ↦ ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
          have hexp_nonpos : lam - (n : ℝ) - (∑ i, α i : ℝ) ≤ 0 := by
            have h0 : (0 : ℝ) ≤ (∑ i, α i : ℝ) := by positivity
            linarith
          have hderiv_le : |MvPolynomial.partialDerivFun α G x| ≤
              C_deriv α * (r ^ (lam - (n : ℝ) - (∑ i, α i : ℝ)) *
                ‖y‖ ^ (lam - (n : ℝ) - (∑ i, α i : ℝ))) := by
            refine (hC_deriv_bd α ((MvPolynomial.mem_multiIndexDegLEFinset.mp hα).trans
              (Nat.le_succ m)) x (norm_pos_iff.mp hx_pos)).trans ?_
            refine mul_le_mul_of_nonneg_left ?_ (hC_deriv_nonneg α)
            rw [← Real.mul_rpow hr0.le hy_pos.le]
            exact Real.rpow_le_rpow_of_nonpos (mul_pos hr0 hy_pos) hx1 hexp_nonpos
          have hy_term : ‖y‖ ^ (∑ i, α i) * ‖y‖ ^ (lam - (n : ℝ) - (∑ i, α i : ℝ)) =
              ‖y‖ ^ (lam - (n : ℝ)) := by
            rw [← Real.rpow_natCast ‖y‖ (∑ i, α i), Nat.cast_sum, ← Real.rpow_add hy_pos,
              add_sub_cancel]
          calc (MvPolynomial.multiFactorial α : ℝ)⁻¹ * |∏ i, (-y i) ^ α i| *
                |MvPolynomial.partialDerivFun α G x|
              ≤ (MvPolynomial.multiFactorial α : ℝ)⁻¹ * ‖y‖ ^ (∑ i, α i) *
                  (C_deriv α * (r ^ (lam - (n : ℝ) - (∑ i, α i : ℝ)) *
                    ‖y‖ ^ (lam - (n : ℝ) - (∑ i, α i : ℝ)))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (abs_prod_neg_pow_le y α)
                  (inv_nonneg.mpr (Nat.cast_nonneg _))) hderiv_le (abs_nonneg _) (by positivity)
            _ = (MvPolynomial.multiFactorial α : ℝ)⁻¹ * C_deriv α *
                  r ^ (lam - (n : ℝ) - (∑ i, α i : ℝ)) *
                  (‖y‖ ^ (∑ i, α i) * ‖y‖ ^ (lam - (n : ℝ) - (∑ i, α i : ℝ))) := by ring
            _ = _ := by rw [hy_term]
        exact (mul_le_mul hx_bd hsum_le (abs_nonneg _) hM).trans_eq (by dsimp only [C_H]; ring)
      calc ‖x‖ₑ ^ b * ‖technicalReductionH n m rho G x y‖ₑ ^ q
          ≤ ENNReal.ofReal (K_r * ‖y‖ ^ b) *
              ENNReal.ofReal (C_H ^ q * ‖y‖ ^ (q * (lam - (n : ℝ)))) :=
            mul_le_mul' hxb_le (enorm_rpow_of_abs_le_const_mul_rpow hq0 hC_H hy_pos.le hH_le)
        _ = ENNReal.ofReal (K_r * C_H ^ q * ‖y‖ ^ (b + q * (lam - (n : ℝ)))) :=
            ofReal_mul_rpow_mul_eq hK_r hy_pos rfl
    have hvol : volume (S₂ \ B_r) ≤ ENNReal.ofReal ((2 * r) ^ (n : ℝ) * V₁ * ‖y‖ ^ (n : ℝ)) := by
      refine (measure_mono Set.sdiff_subset).trans_eq ?_
      dsimp only [S₂]
      rw [← mul_one (2 * r * ‖y‖),
        Measure.addHaar_ball_mul_of_pos volume (0 : EuclideanSpace ℝ (Fin n))
          (mul_pos (mul_pos zero_lt_two hr0) hy_pos) 1,
        finrank_euclideanSpace_fin, ← Real.rpow_natCast (2 * r * ‖y‖) n,
        Real.mul_rpow (mul_pos zero_lt_two hr0).le hy_pos.le,
        show volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) = ENNReal.ofReal V₁ by
          dsimp only [V₁]; rw [measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne],
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (mul_pos zero_lt_two hr0).le _)
          (Real.rpow_nonneg hy_pos.le _))]
      congr 1; ring
    have hnb : (n - lam + a) * q = n + b := (eq_div_iff hq0.ne').mp hscaling.symm
    have hlint : ∫⁻ x in S₂ \ B_r, ‖x‖ₑ ^ b * ‖technicalReductionH n m rho G x y‖ₑ ^ q ≤
        ENNReal.ofReal (Cq₃ * ‖y‖ ^ (q * a)) := by
      calc ∫⁻ x in S₂ \ B_r, ‖x‖ₑ ^ b * ‖technicalReductionH n m rho G x y‖ₑ ^ q
          ≤ ENNReal.ofReal (K_r * C_H ^ q * ‖y‖ ^ (b + q * (lam - (n : ℝ)))) *
              volume (S₂ \ B_r) :=
            (lintegral_mono_ae hpt_ae).trans_eq (setLIntegral_const _ _)
        _ ≤ ENNReal.ofReal (K_r * C_H ^ q * ‖y‖ ^ (b + q * (lam - (n : ℝ)))) *
              ENNReal.ofReal ((2 * r) ^ (n : ℝ) * V₁ * ‖y‖ ^ (n : ℝ)) := by gcongr
        _ = ENNReal.ofReal (Cq₃ * ‖y‖ ^ (q * a)) :=
            ofReal_mul_rpow_mul_eq (mul_nonneg hK_r (Real.rpow_nonneg hC_H _))
              hy_pos (p₃ := q * a) (by linarith)
    exact powerWeightedLpNorm_le_of_lintegral_le_ofReal_mul_rpow hq0 b Cq₃ a hCq₃ hy_pos hlint
  calc powerWeightedLpNorm q b (fun x ↦ technicalReductionH n m rho G x y) S₂
      ≤ powerWeightedLpNorm q b (fun x ↦ technicalReductionH n m rho G x y) (S₂ ∩ B_r) +
          powerWeightedLpNorm q b (fun x ↦ technicalReductionH n m rho G x y) (S₂ \ B_r) :=
        powerWeightedLpNorm_le_add_of_measurableSet hq1 b _ measurableSet_ball
    _ = powerWeightedLpNorm q b (fun x ↦ technicalReductionH n m rho G x y) (S₂ \ B_r) := by
        rw [hzero_supp, zero_add]
    _ ≤ ENNReal.ofReal (Cq₃ ^ q⁻¹) * ‖y‖ₑ ^ a := hann_bound

/-- **Technical reduction**: for `n ≥ 2`, `0 < λ < n`, `a ≥ 0`, `1 ≤ q < n / (n - λ)` with
`(n + b) / q = n - λ + a`, `r > 1`, an `L^∞` cutoff `rho` equal to `1` a.e. on `[0, 1 / (2r)]`
and `0` a.e. outside `[0, 1 / r]`, and a `C^{⌊a⌋+1}` positively `(λ - n)`-homogeneous kernel `G`
on `{0}ᶜ`, convolution with `G` is controlled in `L^q(|x|^b)` by `L^1(|x|^a)` plus the truncated
Taylor-polynomial integral `technicalReductionH`. -/
theorem technical_reduction {n : ℕ} (hn : 2 ≤ n) {lam a q b r : ℝ} (hlam0 : 0 < lam)
    (hlam : lam < n) (ha : 0 ≤ a) (hq1 : 1 ≤ q) (hq_lt : q < n / (n - lam))
    (hscaling : (n + b) / q = n - lam + a) (hr : 1 < r)
    {rho : ℝ → ℝ} (hrho_meas : AEStronglyMeasurable rho volume)
    (hrho_bdd : ∃ M : ℝ, ∀ᵐ t, |rho t| ≤ M)
    (hrho_one : ∀ᵐ t ∂volume.restrict (Set.Icc 0 (1 / (2 * r))), rho t = 1)
    (hrho_supp : ∀ᵐ t ∂volume.restrict (Set.Icc 0 (1 / r))ᶜ, rho t = 0)
    {G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hG_cd : ContDiffOn ℝ ((Nat.floor a + 1 : ℕ) : ℕ∞ω) G {0}ᶜ)
    (hG_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, G (t • x) = t ^ (lam - (n : ℝ)) * G x)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ C ≥ 0, ∀ {f : EuclideanSpace ℝ (Fin n) → E}, IsSmoothCompactSupp f →
      powerWeightedLpNorm q b (fun x ↦ ∫ y, G (x - y) • f y) Set.univ ≤
        ENNReal.ofReal (C * ∫ y, ‖y‖ ^ a * ‖f y‖) +
          powerWeightedLpNorm q b
            (fun x ↦ ∫ y, technicalReductionH n (Nat.floor a) rho G x y • f y) Set.univ := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_two hn
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn0
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
  have ha_neg_n : -(n : ℝ) < a := lt_of_lt_of_le (neg_lt_zero.mpr hnpos) ha
  let m : ℕ := Nat.floor a
  obtain ⟨M₀, hM₀_bd⟩ := hrho_bdd
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hrho_bd' : ∀ᵐ t, |rho t| ≤ M := hM₀_bd.mono fun t ht ↦ ht.trans (le_max_left _ _)
  obtain ⟨C_G, hC_G, hG_bd⟩ := by
    simpa [MvPolynomial.partialDerivFun_zero] using
      exists_norm_partialDerivFun_le_of_homogeneous hG_cd hG_hom 0 (by simp)
  have hG_meas : Measurable G := by
    have hG_eq : MvPolynomial.partialDerivFun (0 : Fin n →₀ ℕ) G = G :=
      funext (MvPolynomial.partialDerivFun_zero G)
    exact hG_eq ▸ measurable_partialDerivFun_of_contDiffOn_compl_zero hG_cd (by simp)
  obtain ⟨C₁, hC₁, houter⟩ :=
    technical_reduction_outer_bound hn0 hlam hq1 hscaling hr hrho_one hG_cd hG_hom
  obtain ⟨C₂, hC₂, hinnerG⟩ :=
    technical_reduction_inner_G_bound hn0 hlam ha hq1 hq_lt hscaling hr hC_G hG_bd
  obtain ⟨C₃, hC₃, hinnerH⟩ :=
    technical_reduction_inner_H_bound hn0 hlam hq1 hscaling hr hM hrho_bd' hrho_supp hG_cd hG_hom
  let C : ℝ := C₁ + (C₂ + C₃)
  have hC : 0 ≤ C := add_nonneg hC₁ (add_nonneg hC₂ hC₃)
  refine ⟨C, hC, fun {f} hf ↦ ?_⟩
  have hH_prod : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        technicalReductionH n m rho G p.1 p.2) (volume.prod volume) :=
    (aestronglyMeasurable_comp_div_norm_prod hn0 hrho_meas).mul
      (measurable_taylorSum_prod hG_cd).aestronglyMeasurable
  have hG_prod : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ G (p.1 - p.2))
      (volume.prod volume) :=
    (hG_meas.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  have hf_prod : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ f p.2)
      (volume.prod volume) :=
    (hf.continuous.comp continuous_snd).aestronglyMeasurable
  let K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x y ↦ G (x - y) - technicalReductionH n m rho G x y
  have hK_prod : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume) :=
    hG_prod.sub hH_prod
  have hrho_x_meas : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume,
      AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦ rho (‖y‖ / ‖x‖)) volume := by
    filter_upwards [Measure.ae_ae_of_ae_prod
      (ae_prod_div_norm_of_ae hn0 hrho_meas.ae_eq_mk.symm)] with x hx_mk
    exact (hrho_meas.stronglyMeasurable_mk.measurable.comp
      (measurable_norm.div measurable_const)).aestronglyMeasurable.congr hx_mk
  have hae_int_H : ∀ᵐ x ∂volume,
      Integrable (fun y ↦ technicalReductionH n m rho G x y • f y) volume := by
    filter_upwards [hrho_x_meas, Measure.ae_ae_of_ae_prod
      (ae_prod_div_norm_of_ae hn0 hrho_bd')] with x hx_m hx_bd
    exact integrable_taylor_mul_smul G hx_m hx_bd hf x
  have hae_int_K : ∀ᵐ x ∂volume, Integrable (fun y ↦ K x y • f y) volume := by
    filter_upwards [hae_int_H] with x hx_H
    exact ((integrable_homogeneous_sub_smul hn0 hlam0 hG_meas hC_G hG_bd hf x).sub hx_H).congr
      (ae_of_all _ fun y ↦ by dsimp only [Pi.sub_apply, K]; rw [sub_smul])
  have hsplit_ae : ∀ᵐ x ∂volume.restrict Set.univ,
      ‖∫ y, G (x - y) • f y‖ =
        ‖(∫ y, K x y • f y) + (∫ y, technicalReductionH n m rho G x y • f y)‖ := by
    filter_upwards [ae_restrict_of_ae hae_int_H, ae_restrict_of_ae hae_int_K] with x hx_H hx_K
    have heq : ∫ y, G (x - y) • f y =
        (∫ y, K x y • f y) + (∫ y, technicalReductionH n m rho G x y • f y) := by
      rw [← integral_add hx_K hx_H]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only [K]
      rw [sub_smul, sub_add_cancel]
    rw [heq]
  have hnorm_split : powerWeightedLpNorm q b (fun x ↦ ∫ y, G (x - y) • f y) Set.univ ≤
      powerWeightedLpNorm q b (fun x ↦ ∫ y, K x y • f y) Set.univ +
        powerWeightedLpNorm q b
          (fun x ↦ ∫ y, technicalReductionH n m rho G x y • f y) Set.univ :=
    (powerWeightedLpNorm_congr_ae q b hsplit_ae).trans_le
      (powerWeightedLpNorm_add_le hq1 b (hK_prod.smul hf_prod).integral_prod_right'.restrict
        (hH_prod.smul hf_prod).integral_prod_right'.restrict)
  have hK_x : ∀ᵐ x ∂volume, AEStronglyMeasurable (fun y ↦ K x y) volume := by
    filter_upwards [hrho_x_meas] with x hx_m
    exact (hG_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.sub
      (hx_m.mul ((measurable_taylorSum_prod hG_cd).comp
        measurable_prodMk_left).aestronglyMeasurable)
  have hK_y : ∀ᵐ y ∂volume, AEStronglyMeasurable (fun x ↦ K x y) volume := by
    filter_upwards [compl_mem_ae_iff.mpr
      (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))] with y hy
    exact (hG_meas.comp (measurable_id.sub measurable_const)).aestronglyMeasurable.sub
      ((aestronglyMeasurable_comp_div_norm hn0 hrho_meas hy).mul
        ((measurable_taylorSum_prod hG_cd).comp measurable_prodMk_right).aestronglyMeasurable)
  have hK_slice : ∀ᵐ y ∂volume,
      powerWeightedLpNorm q b (fun x ↦ K x y) Set.univ ≤ ENNReal.ofReal C * ‖y‖ₑ ^ a := by
    filter_upwards [compl_mem_ae_iff.mpr
      (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))] with y hy
    have hG_y : AEStronglyMeasurable (fun x ↦ G (x - y))
        (volume.restrict (Metric.ball 0 (2 * r * ‖y‖))) :=
      (hG_meas.comp (measurable_id.sub measurable_const)).aestronglyMeasurable.restrict
    have hH_y : AEStronglyMeasurable (fun x ↦ technicalReductionH n m rho G x y)
        (volume.restrict (Metric.ball 0 (2 * r * ‖y‖))) :=
      ((aestronglyMeasurable_comp_div_norm hn0 hrho_meas hy).mul
        ((measurable_taylorSum_prod hG_cd).comp
          measurable_prodMk_right).aestronglyMeasurable).restrict
    have hinner_diff : powerWeightedLpNorm q b (fun x ↦ K x y) (Metric.ball 0 (2 * r * ‖y‖)) ≤
        ENNReal.ofReal (C₂ + C₃) * ‖y‖ₑ ^ a :=
      (powerWeightedLpNorm_sub_le hq1 b hG_y hH_y).trans
        ((add_le_add (hinnerG hy) (hinnerH hy)).trans_eq
          (by rw [← add_mul, ENNReal.ofReal_add hC₂ hC₃]))
    have hsplit_univ := powerWeightedLpNorm_le_add_of_measurableSet hq1 b
      (fun x ↦ K x y) (S := Set.univ) (T := Metric.ball 0 (2 * r * ‖y‖)) measurableSet_ball
    rw [Set.univ_inter, ← Set.compl_eq_univ_sdiff] at hsplit_univ
    calc powerWeightedLpNorm q b (fun x ↦ K x y) Set.univ
        ≤ powerWeightedLpNorm q b (fun x ↦ K x y) (Metric.ball 0 (2 * r * ‖y‖)) +
            powerWeightedLpNorm q b (fun x ↦ K x y) (Metric.ball 0 (2 * r * ‖y‖))ᶜ := hsplit_univ
      _ ≤ ENNReal.ofReal (C₂ + C₃) * ‖y‖ₑ ^ a + ENNReal.ofReal C₁ * ‖y‖ₑ ^ a :=
          add_le_add hinner_diff (houter hy)
      _ = ENNReal.ofReal C * ‖y‖ₑ ^ a := by
          rw [← add_mul, ← ENNReal.ofReal_add (add_nonneg hC₂ hC₃) hC₁, add_comm (C₂ + C₃) C₁]
  have hK_bound := powerWeightedLpNorm_integral_kernel_le hn0 ha_neg_n hq1 hC hK_prod hf
    hae_int_K hK_x hK_y hK_slice
  exact hnorm_split.trans (add_le_add hK_bound le_rfl)

end TechnicalReduction

/-! ### Section 3: Difference Term `J - \tilde{J}` and Sufficiency (`suff_generic`, `suff_prop`) -/

section Sufficiency

/-- Weighted `L^q(|x|^b)` estimate for the cutoff-minus-full Taylor polynomial kernel
`1 - 1_{[0, 1/4]}(‖y‖ / ‖x‖)` applied to `z ↦ ‖z‖ ^ (λ - n)` whenever `n ≥ 2`, `lam : ℝ`,
`a > 0` with `a ∉ ℕ`, `1 ≤ q`, and `(n + b) / q = n - lam + a`. -/
theorem powerWeightedLpNorm_cutoff_sub_full_le {n : ℕ} (hn : 2 ≤ n) (lam : ℝ) {a q b : ℝ}
    (ha : 0 < a) (ha_int : ∀ k : ℕ, a ≠ (k : ℝ)) (hq1 : 1 ≤ q)
    (hscaling : (n + b) / q = n - lam + a)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ C ≥ 0, ∀ {f : EuclideanSpace ℝ (Fin n) → E}, IsSmoothCompactSupp f →
      powerWeightedLpNorm q b
        (fun x ↦ ∫ y, ((1 - Set.indicator (Set.Icc (0 : ℝ) (1 / 4)) (fun _ ↦ (1 : ℝ))
          (‖y‖ / ‖x‖)) *
            ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) (Nat.floor a),
              ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * ∏ i, (-y i) ^ α i) *
                MvPolynomial.partialDerivFun α
                  (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (lam - (n : ℝ))) x) • f y)
        Set.univ ≤
        ENNReal.ofReal (C * ∫ y, ‖y‖ ^ a * ‖f y‖) := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_two hn
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn0
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
  have ha_neg_n : -(n : ℝ) < a := lt_trans (neg_lt_zero.mpr hnpos) ha
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  let m : ℕ := Nat.floor a
  have hm_lt_a : (m : ℝ) < a := lt_of_le_of_ne (Nat.floor_le ha.le) (ha_int m).symm
  let rho : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) (1 / 4)) (fun _ ↦ (1 : ℝ))
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ‖z‖ ^ (lam - (n : ℝ))
  have hG_cd : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) G {0}ᶜ :=
    (MvPolynomial.contDiffOn_norm_rpow_compl_zero (lam - (n : ℝ))).of_le le_top
  have hG_hom : ∀ t : ℝ, 0 < t → ∀ z ≠ 0, G (t • z) = t ^ (lam - (n : ℝ)) * G z := by
    intro t ht z _
    simp only [G, norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg z)]
  have hC_deriv_ex : ∀ α : Fin n →₀ ℕ,
      ∃ C_α ≥ 0, ∑ i, α i ≤ m + 1 → ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
        |MvPolynomial.partialDerivFun α G x| ≤ C_α * ‖x‖ ^ (lam - (n : ℝ) - (∑ i, α i : ℝ)) := by
    intro α
    by_cases hα : ∑ i, α i ≤ m + 1
    · obtain ⟨C_α, hC_α, hbd⟩ := exists_norm_partialDerivFun_le_of_homogeneous hG_cd hG_hom α hα
      exact ⟨C_α, hC_α, fun _ ↦ hbd⟩
    · exact ⟨0, le_rfl, fun h ↦ (hα h).elim⟩
  choose C_deriv hC_deriv_nonneg hC_deriv_bd using hC_deriv_ex
  let s_α : (Fin n →₀ ℕ) → ℝ := fun α ↦ b + q * (lam - (n : ℝ) - (∑ i, α i : ℝ))
  have hnb : (n - lam + a) * q = n + b := (eq_div_iff hq0.ne').mp hscaling.symm
  have hs_α : ∀ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m, -(n : ℝ) < s_α α := by
    intro α hα
    have hα_le : (∑ i, α i : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast MvPolynomial.mem_multiIndexDegLEFinset.mp hα
    have hpos : 0 < q * (a - (∑ i, α i : ℝ)) := mul_pos hq0 (by linarith)
    dsimp only [s_α]; linarith
  let V₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hV₁ : 0 ≤ V₁ := measureReal_nonneg
  let Cq_term : (Fin n →₀ ℕ) → ℝ := fun α ↦
    ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * C_deriv α) ^ q *
      ((n : ℝ) * V₁ / ((n : ℝ) + s_α α) * 4 ^ ((n : ℝ) + s_α α))
  have hCq_term : ∀ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m, 0 ≤ Cq_term α := by
    intro α hα
    exact mul_nonneg (Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (hC_deriv_nonneg α)) _) (mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hV₁)
        (by linarith [hs_α α hα])) (by positivity))
  let C : ℝ := ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m, (Cq_term α) ^ q⁻¹
  have hC : 0 ≤ C := Finset.sum_nonneg fun α hα ↦ Real.rpow_nonneg (hCq_term α hα) _
  refine ⟨C, hC, fun {f} hf ↦ ?_⟩
  let Kdiff : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ := fun x y ↦
    (1 - rho (‖y‖ / ‖x‖)) * ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
      ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * ∏ i, (-y i) ^ α i) *
        MvPolynomial.partialDerivFun α G x
  have hrho_m : Measurable rho := measurable_const.indicator measurableSet_Icc
  have hKdiff_meas : Measurable (Function.uncurry Kdiff) :=
    (measurable_const.sub (hrho_m.comp (measurable_snd.norm.div measurable_fst.norm))).mul
      (measurable_taylorSum_prod hG_cd)
  have hKdiff_int : ∀ᵐ x ∂volume, Integrable (fun y ↦ Kdiff x y • f y) volume := by
    refine ae_of_all _ fun x ↦ integrable_taylor_mul_smul G (M := (1 : ℝ))
      (measurable_const.sub
        (hrho_m.comp (measurable_norm.div measurable_const))).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        change |1 - Set.indicator (Set.Icc (0 : ℝ) (1 / 4)) (fun _ ↦ (1 : ℝ)) (‖y‖ / ‖x‖)| ≤ 1
        rw [Set.indicator]; split_ifs <;> norm_num)
      hf x
  have hKdiff_slice : ∀ᵐ y ∂volume,
      powerWeightedLpNorm q b (fun x ↦ Kdiff x y) Set.univ ≤ ENNReal.ofReal C * ‖y‖ₑ ^ a := by
    filter_upwards [compl_mem_ae_iff.mpr
      (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))] with y hy
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let g : (Fin n →₀ ℕ) → EuclideanSpace ℝ (Fin n) → ℝ := fun α x ↦
      (Metric.ball 0 (4 * ‖y‖)).indicator
        (fun z ↦ (MvPolynomial.multiFactorial α : ℝ)⁻¹ * C_deriv α *
          ‖y‖ ^ (∑ i, α i) * ‖z‖ ^ (lam - (n : ℝ) - (∑ i, α i : ℝ))) x
    have hg_meas : ∀ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
        AEStronglyMeasurable (g α) (volume.restrict Set.univ) := fun α _ ↦
      ((measurable_const.mul (measurable_norm.pow_const _)).indicator
        measurableSet_ball).aestronglyMeasurable.restrict
    have hK_le_sum : ∀ᵐ x ∂volume.restrict Set.univ,
        ‖Kdiff x y‖ ≤ ‖∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m, g α x‖ := by
      filter_upwards [ae_restrict_of_ae
        (compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin n))))] with x hx0
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hsum_nonneg : 0 ≤ ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m, g α x :=
        Finset.sum_nonneg fun α _ ↦ Set.indicator_nonneg
          (fun _ _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (hC_deriv_nonneg α)) (pow_nonneg (norm_nonneg _) _))
            (Real.rpow_nonneg (norm_nonneg _) _)) _
      rw [Real.norm_eq_abs, Real.norm_of_nonneg hsum_nonneg]
      by_cases hx4 : 4 * ‖y‖ ≤ ‖x‖
      · have hmem : ‖y‖ / ‖x‖ ∈ Set.Icc (0 : ℝ) (1 / 4) := by
          refine ⟨div_nonneg (norm_nonneg _) hx_pos.le, ?_⟩
          rw [div_le_div_iff₀ hx_pos (by norm_num)]; linarith
        have hzero : 1 - rho (‖y‖ / ‖x‖) = 0 := by
          dsimp only [rho]; rw [Set.indicator_of_mem hmem, sub_self]
        simp [Kdiff, hzero, hsum_nonneg]
      · have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * ‖y‖) := by
          simpa [Metric.mem_ball, dist_zero_right] using not_le.mp hx4
        have h1_rho : |1 - rho (‖y‖ / ‖x‖)| ≤ 1 := by
          dsimp only [rho, Set.indicator]; split_ifs <;> norm_num
        dsimp only [Kdiff]; rw [abs_mul]
        calc |1 - rho (‖y‖ / ‖x‖)| *
              |∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
                ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * ∏ i, (-y i) ^ α i) *
                  MvPolynomial.partialDerivFun α G x|
            ≤ 1 * ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
                |((MvPolynomial.multiFactorial α : ℝ)⁻¹ * ∏ i, (-y i) ^ α i) *
                  MvPolynomial.partialDerivFun α G x| :=
              mul_le_mul h1_rho (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
          _ = ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
                |((MvPolynomial.multiFactorial α : ℝ)⁻¹ * ∏ i, (-y i) ^ α i) *
                  MvPolynomial.partialDerivFun α G x| := one_mul _
          _ ≤ ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m, g α x := by
              refine Finset.sum_le_sum fun α hα ↦ ?_
              have hα_le : ∑ i, α i ≤ m + 1 :=
                (MvPolynomial.mem_multiIndexDegLEFinset.mp hα).trans (Nat.le_succ m)
              dsimp only [g]
              rw [Set.indicator_of_mem hx_ball, abs_mul, abs_mul,
                abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
              calc (MvPolynomial.multiFactorial α : ℝ)⁻¹ * |∏ i, (-y i) ^ α i| *
                    |MvPolynomial.partialDerivFun α G x|
                  ≤ (MvPolynomial.multiFactorial α : ℝ)⁻¹ * ‖y‖ ^ (∑ i, α i) *
                      (C_deriv α * ‖x‖ ^ (lam - (n : ℝ) - (∑ i, α i : ℝ))) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left (abs_prod_neg_pow_le y α)
                      (inv_nonneg.mpr (Nat.cast_nonneg _))) (hC_deriv_bd α hα_le x hx0)
                      (abs_nonneg _) (by positivity)
                _ = _ := by ring
    have hterm_bound : ∀ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
        powerWeightedLpNorm q b (g α) Set.univ ≤ ENNReal.ofReal ((Cq_term α) ^ q⁻¹) * ‖y‖ₑ ^ a := by
      intro α hα
      have hcoeff_nonneg : 0 ≤ (MvPolynomial.multiFactorial α : ℝ)⁻¹ * C_deriv α *
          ‖y‖ ^ (∑ i, α i) :=
        mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hC_deriv_nonneg α))
          (pow_nonneg (norm_nonneg _) _)
      have hball : ∫⁻ x in Set.univ, ‖x‖ₑ ^ b * ‖g α x‖ₑ ^ q =
          ENNReal.ofReal (((MvPolynomial.multiFactorial α : ℝ)⁻¹ * C_deriv α) ^ q *
            ‖y‖ ^ (q * (∑ i, α i : ℝ))) *
            ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * ‖y‖), ‖x‖ₑ ^ s_α α := by
        have hcongr_eq : ∀ᵐ x ∂volume, ‖x‖ₑ ^ b * ‖g α x‖ₑ ^ q =
            (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * ‖y‖)).indicator
              (fun z ↦ ENNReal.ofReal (((MvPolynomial.multiFactorial α : ℝ)⁻¹ * C_deriv α) ^ q *
                ‖y‖ ^ (q * (∑ i, α i : ℝ))) * ‖z‖ₑ ^ s_α α) x := by
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))]
            with x hx0
          have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          by_cases hx_mem : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * ‖y‖)
          · rw [Set.indicator_of_mem hx_mem]
            have hgx : g α x = (MvPolynomial.multiFactorial α : ℝ)⁻¹ * C_deriv α *
                ‖y‖ ^ (∑ i, α i) * ‖x‖ ^ (lam - (n : ℝ) - (∑ i, α i : ℝ)) := by
              dsimp only [g]; rw [Set.indicator_of_mem hx_mem]
            have hgx_nonneg : 0 ≤ g α x := by
              rw [hgx]
              exact mul_nonneg hcoeff_nonneg (Real.rpow_nonneg hx_pos.le _)
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hgx_nonneg,
              ENNReal.ofReal_rpow_of_nonneg hgx_nonneg hq0.le, hgx,
              Real.mul_rpow hcoeff_nonneg (Real.rpow_nonneg hx_pos.le _),
              Real.mul_rpow (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hC_deriv_nonneg α))
                (pow_nonneg hy_pos.le _),
              ← Real.rpow_natCast ‖y‖ (∑ i, α i), Nat.cast_sum, ← Real.rpow_mul hy_pos.le,
              ← Real.rpow_mul hx_pos.le, mul_comm (∑ i, (α i : ℝ)) q,
              mul_comm (lam - (n : ℝ) - (∑ i, α i : ℝ)) q,
              ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr
                (Nat.cast_nonneg _)) (hC_deriv_nonneg α)) _) (Real.rpow_nonneg hy_pos.le _)),
              ← ENNReal.ofReal_rpow_of_pos hx_pos, ofReal_norm, mul_left_comm,
              enorm_rpow_mul_enorm_rpow_of_pos hx_pos]
          · have hgx : g α x = 0 := by dsimp only [g]; rw [Set.indicator_of_notMem hx_mem]
            rw [Set.indicator_of_notMem hx_mem, hgx, eNorm_zero, ENNReal.zero_rpow_of_pos hq0,
              mul_zero]
        rw [Measure.restrict_univ, lintegral_congr_ae hcongr_eq,
          lintegral_indicator measurableSet_ball,
          lintegral_const_mul'' _ (measurable_eNorm.pow_const (s_α α)).aemeasurable.restrict]
      have hlint_α : ∫⁻ x in Set.univ, ‖x‖ₑ ^ b * ‖g α x‖ₑ ^ q ≤
          ENNReal.ofReal (Cq_term α * ‖y‖ ^ (q * a)) := by
        rw [hball, setLIntegral_norm_rpow_ball (hs_α α hα) (by positivity)]
        refine le_of_eq ?_
        have hns : (n : ℝ) + s_α α = q * (a - (∑ i, α i : ℝ)) := by
          dsimp only [s_α]; linarith
        have hball_eq : ENNReal.ofReal ((n : ℝ) * V₁ / ((n : ℝ) + s_α α) *
            (4 * ‖y‖) ^ ((n : ℝ) + s_α α)) =
            ENNReal.ofReal (((n : ℝ) * V₁ / ((n : ℝ) + s_α α) * 4 ^ ((n : ℝ) + s_α α)) *
              ‖y‖ ^ ((n : ℝ) + s_α α)) := by
          congr 1; rw [Real.mul_rpow (by positivity) hy_pos.le]; ring
        rw [hball_eq]
        refine (ofReal_mul_rpow_mul_eq (Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr
          (Nat.cast_nonneg _)) (hC_deriv_nonneg α)) _) hy_pos
          (p₃ := q * a) (by rw [hns]; ring)).trans ?_
        congr 1
      exact powerWeightedLpNorm_le_of_lintegral_le_ofReal_mul_rpow hq0 b (Cq_term α) a
        (hCq_term α hα) hy_pos hlint_α
    calc powerWeightedLpNorm q b (fun x ↦ Kdiff x y) Set.univ
        ≤ powerWeightedLpNorm q b
            (fun x ↦ ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m, g α x) Set.univ :=
          powerWeightedLpNorm_mono_ae hq0 b hK_le_sum
      _ ≤ ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
            powerWeightedLpNorm q b (g α) Set.univ :=
          powerWeightedLpNorm_finset_sum_le _ hq1 b hg_meas
      _ ≤ ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
            ENNReal.ofReal ((Cq_term α) ^ q⁻¹) * ‖y‖ₑ ^ a := Finset.sum_le_sum hterm_bound
      _ = ENNReal.ofReal C * ‖y‖ₑ ^ a := by
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg
            (fun α hα ↦ Real.rpow_nonneg (hCq_term α hα) _)]
  exact powerWeightedLpNorm_integral_kernel_le hn0 ha_neg_n hq1 hC hKdiff_meas.aestronglyMeasurable
    hf hKdiff_int (ae_of_all _ fun _ ↦ hKdiff_meas.of_uncurry_left.aestronglyMeasurable)
    (ae_of_all _ fun _ ↦ (hKdiff_meas.comp measurable_prodMk_right).aestronglyMeasurable)
    hKdiff_slice

private lemma rieszPotentialReal_le_of_taylor_zero {n : ℕ} (hn : 2 ≤ n) {lam a q b : ℝ}
    (hlam0 : 0 < lam) (hlam : lam < n) (ha : 0 < a) (ha_int : ∀ k : ℕ, a ≠ (k : ℝ))
    (hq1 : 1 ≤ q) (hq_lt : q < n / (n - lam)) (hscaling : (n + b) / q = n - lam + a)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ C > 0, ∀ {f : EuclideanSpace ℝ (Fin n) → E}, IsSmoothCompactSupp f →
      (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
        (∫ y, (∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) (Nat.floor a),
          ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * ∏ i, (-y i) ^ α i) *
            MvPolynomial.partialDerivFun α
              (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (lam - (n : ℝ))) x) • f y) = 0) →
      powerWeightedLpNorm q b (rieszPotentialReal n lam f) Set.univ ≤
        ENNReal.ofReal (C * ∫ x, ‖x‖ ^ a * ‖f x‖) := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_two hn
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn0
  let m : ℕ := Nat.floor a
  let rho : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) (1 / 4)) (fun _ ↦ (1 : ℝ))
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ‖z‖ ^ (lam - (n : ℝ))
  have hrho_meas : AEStronglyMeasurable rho volume :=
    (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable
  have hrho_bdd : ∃ M : ℝ, ∀ᵐ t, |rho t| ≤ M := by
    refine ⟨1, ae_of_all _ fun t ↦ ?_⟩
    dsimp only [rho, Set.indicator]; split_ifs <;> norm_num
  have hrho_one : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) (1 / (2 * (2 : ℝ)))), rho t = 1 :=
    ae_restrict_of_forall_mem measurableSet_Icc fun (t : ℝ) (ht : t ∈ Set.Icc 0 (1 / (2 * 2))) ↦
      Set.indicator_of_mem (s := Set.Icc (0 : ℝ) (1 / 4)) ⟨ht.1, ht.2.trans (by norm_num)⟩ _
  have hrho_supp : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) (1 / (2 : ℝ)))ᶜ, rho t = 0 :=
    ae_restrict_of_forall_mem measurableSet_Icc.compl
      fun (t : ℝ) (ht : t ∉ Set.Icc (0 : ℝ) (1 / 2)) ↦
        Set.indicator_of_notMem (s := Set.Icc (0 : ℝ) (1 / 4))
          (fun hmem ↦ ht ⟨hmem.1, hmem.2.trans (by norm_num)⟩) _
  have hG_cd : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) G {0}ᶜ :=
    (MvPolynomial.contDiffOn_norm_rpow_compl_zero (lam - (n : ℝ))).of_le le_top
  have hG_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, G (t • x) = t ^ (lam - (n : ℝ)) * G x := by
    intro t ht x _
    simp only [G, norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg x)]
  obtain ⟨C₁, hC₁, hred⟩ :=
    technical_reduction hn hlam0 hlam ha.le hq1 hq_lt hscaling (by norm_num : (1 : ℝ) < 2)
      hrho_meas hrho_bdd hrho_one hrho_supp hG_cd hG_hom (E := E)
  obtain ⟨C₂, hC₂, hdiff⟩ :=
    powerWeightedLpNorm_cutoff_sub_full_le hn lam ha ha_int hq1 hscaling (E := E)
  let C : ℝ := max (C₁ + C₂) 1
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun {f} hf htaylor_zero ↦ ?_⟩
  have hriesz_eq : rieszPotentialReal n lam f = fun x ↦ ∫ y, G (x - y) • f y := rfl
  rw [hriesz_eq]
  have hJ_ae : ∀ᵐ x ∂volume.restrict Set.univ,
      ‖∫ y, technicalReductionH n m rho G x y • f y‖ =
        ‖∫ y, ((1 - rho (‖y‖ / ‖x‖)) *
          ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
            ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * ∏ i, (-y i) ^ α i) *
              MvPolynomial.partialDerivFun α G x) • f y‖ := by
    filter_upwards [ae_restrict_of_ae
      (compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin n))))] with x hx0
    have hint_full : Integrable (fun y ↦ (∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
        ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * ∏ i, (-y i) ^ α i) *
          MvPolynomial.partialDerivFun α G x) • f y) volume :=
      (integrable_taylor_mul_smul (m := m) (w := fun _ ↦ (1 : ℝ)) G (M := (1 : ℝ))
        aestronglyMeasurable_const (ae_of_all _ fun _ ↦ by norm_num) hf x).congr
        (ae_of_all _ fun _ ↦ by simp)
    have hint_diff : Integrable (fun y ↦ ((1 - rho (‖y‖ / ‖x‖)) *
        ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
          ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * ∏ i, (-y i) ^ α i) *
            MvPolynomial.partialDerivFun α G x) • f y) volume := by
      have hrho_m : Measurable rho := measurable_const.indicator measurableSet_Icc
      exact integrable_taylor_mul_smul G (M := (1 : ℝ))
        (measurable_const.sub
          (hrho_m.comp (measurable_norm.div measurable_const))).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          change |1 - Set.indicator (Set.Icc (0 : ℝ) (1 / 4)) (fun _ ↦ (1 : ℝ)) (‖y‖ / ‖x‖)| ≤ 1
          rw [Set.indicator]; split_ifs <;> norm_num)
        hf x
    have hpt_eq : ∀ y, technicalReductionH n m rho G x y • f y =
        (∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
          ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * ∏ i, (-y i) ^ α i) *
            MvPolynomial.partialDerivFun α G x) • f y -
          ((1 - rho (‖y‖ / ‖x‖)) * ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
            ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * ∏ i, (-y i) ^ α i) *
              MvPolynomial.partialDerivFun α G x) • f y := fun y ↦ by
      rw [technicalReductionH_def, ← sub_smul]; congr 1; ring
    simp_rw [hpt_eq]
    rw [integral_sub hint_full hint_diff, htaylor_zero x hx0, zero_sub, norm_neg]
  have hJ_norm : powerWeightedLpNorm q b (fun x ↦ ∫ y, technicalReductionH n m rho G x y • f y)
      Set.univ ≤ ENNReal.ofReal (C₂ * ∫ y, ‖y‖ ^ a * ‖f y‖) :=
    (powerWeightedLpNorm_congr_ae q b hJ_ae).trans_le (hdiff hf)
  have hint_nonneg : 0 ≤ ∫ y : EuclideanSpace ℝ (Fin n), ‖y‖ ^ a * ‖f y‖ :=
    integral_nonneg fun y ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _)
  calc powerWeightedLpNorm q b (fun x ↦ ∫ y, G (x - y) • f y) Set.univ
      ≤ ENNReal.ofReal (C₁ * ∫ y, ‖y‖ ^ a * ‖f y‖) +
          powerWeightedLpNorm q b (fun x ↦ ∫ y, technicalReductionH n m rho G x y • f y)
            Set.univ := hred hf
    _ ≤ ENNReal.ofReal (C₁ * ∫ y, ‖y‖ ^ a * ‖f y‖) +
          ENNReal.ofReal (C₂ * ∫ y, ‖y‖ ^ a * ‖f y‖) := add_le_add_right hJ_norm _
    _ = ENNReal.ofReal ((C₁ + C₂) * ∫ y, ‖y‖ ^ a * ‖f y‖) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hC₁ hint_nonneg) (mul_nonneg hC₂ hint_nonneg), add_mul]
    _ ≤ ENNReal.ofReal (C * ∫ x, ‖x‖ ^ a * ‖f x‖) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hint_nonneg)

/-- **Generic sufficiency**: for `n ≥ 2`, `0 < λ < n`, `a > 0` with `a ∉ ℕ`,
`1 ≤ q < n / (n - λ)`, and `(n + b) / q = n - λ + a`, every smooth compactly supported function
`f : ℝ^n → E` satisfying `VanishingMomentCond ⌊a⌋ f` obeys the power-weighted Stein--Weiss
`L^1 → L^q` inequality. -/
theorem suff_generic {n : ℕ} (hn : 2 ≤ n) {lam a q b : ℝ} (hlam0 : 0 < lam) (hlam : lam < n)
    (ha : 0 < a) (ha_int : ∀ k : ℕ, a ≠ (k : ℝ)) (hq1 : 1 ≤ q) (hq_lt : q < n / (n - lam))
    (hscaling : (n + b) / q = n - lam + a)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ C > 0, ∀ {f : EuclideanSpace ℝ (Fin n) → E}, IsSmoothCompactSupp f →
      VanishingMomentCond (Nat.floor a) f →
      powerWeightedLpNorm q b (rieszPotentialReal n lam f) Set.univ ≤
        ENNReal.ofReal (C * ∫ x, ‖x‖ ^ a * ‖f x‖) := by
  obtain ⟨C, hC, hbound⟩ :=
    rieszPotentialReal_le_of_taylor_zero hn hlam0 hlam ha ha_int hq1 hq_lt hscaling (E := E)
  refine ⟨C, hC, fun {f} hf hmom ↦ hbound hf fun x _ ↦ ?_⟩
  let m : ℕ := Nat.floor a
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ‖z‖ ^ (lam - (n : ℝ))
  have hsmul_eq : (fun y ↦ (∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
      ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * ∏ i, (-y i) ^ α i) *
        MvPolynomial.partialDerivFun α G x) • f y) =
      fun y ↦ ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
        ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * MvPolynomial.partialDerivFun α G x) •
          ((∏ i, (-y i) ^ α i) • f y) := by
    ext y
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← mul_smul, mul_right_comm]
  rw [hsmul_eq, integral_finsetSum (f := fun α y ↦
      ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * MvPolynomial.partialDerivFun α G x) •
        ((∏ i, (-y i) ^ α i) • f y)) _ fun α _ ↦
      (hf.integrable_prod_neg_pow_smul α).smul _]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  have hα_le : ∑ i, α i ≤ m := MvPolynomial.mem_multiIndexDegLEFinset.mp hα
  rw [integral_smul, ← momentNeg_def, (vanishingMomentCond_iff_momentNeg m f).mp hmom α hα_le,
    smul_zero]

/-- **Polyharmonic moment sufficiency**: for `n ≥ 2`, integer `k ≥ 1` with `2k < n`, `a > 0`
with `a ∉ ℕ`, `2k ≤ ⌊a⌋`, `1 ≤ q < n / (n - 2k)`, and `(n + b) / q = n - 2k + a`, every smooth
compactly supported map `f : ℝ^n → E` (`[CompleteSpace E]`) satisfying
`PolyharmonicMomentCond k ⌊a⌋ f` obeys the power-weighted Stein--Weiss `L^1 → L^q` inequality. -/
theorem suff_prop {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : (2 * k : ℝ) < n) {a q b : ℝ}
    (ha : 0 < a) (ha_int : ∀ j : ℕ, a ≠ (j : ℝ)) (hk_floor : 2 * k ≤ Nat.floor a)
    (hq1 : 1 ≤ q) (hq_lt : q < n / (n - (2 * k : ℝ)))
    (hscaling : (n + b) / q = n - (2 * k : ℝ) + a)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    ∃ C > 0, ∀ {f : EuclideanSpace ℝ (Fin n) → E}, IsSmoothCompactSupp f →
      PolyharmonicMomentCond k (Nat.floor a) f →
      powerWeightedLpNorm q b (rieszPotentialReal n (2 * k) f) Set.univ ≤
        ENNReal.ofReal (C * ∫ x, ‖x‖ ^ a * ‖f x‖) := by
  have hlam0 : (0 : ℝ) < (2 * k : ℝ) := by positivity
  obtain ⟨C, hC, hbound⟩ :=
    rieszPotentialReal_le_of_taylor_zero hn hlam0 hkn ha ha_int hq1 hq_lt hscaling (E := E)
  refine ⟨C, hC, fun {f} hf hmom ↦ hbound hf fun x hx0 ↦ ?_⟩
  let m : ℕ := Nat.floor a
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ‖z‖ ^ ((2 * k : ℝ) - (n : ℝ))
  have hdual := (polyharmonicMomentCond_iff_momentPoly hf).mp hmom
  have hint_full : Integrable (fun y ↦ (∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
      ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * ∏ i, (-y i) ^ α i) *
        MvPolynomial.partialDerivFun α G x) • f y) volume :=
    (integrable_finsetSum _ fun α _ ↦
      ((hf.integrable_prod_neg_pow_smul α).smul ((MvPolynomial.multiFactorial α : ℝ)⁻¹ *
        MvPolynomial.partialDerivFun α G x)).congr (ae_of_all _ fun y ↦ by
          rw [Pi.smul_apply, ← mul_smul, mul_right_comm])).congr
      (ae_of_all _ fun y ↦ (Finset.sum_smul).symm)
  rw [SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℝ)]
  intro L
  rw [← L.integral_comp_comm hint_full]
  have hL_eq : (fun y ↦ L ((∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
      ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * ∏ i, (-y i) ^ α i) *
        MvPolynomial.partialDerivFun α G x) • f y)) =
      fun y ↦ ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
        ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * MvPolynomial.partialDerivFun α G x) •
          ((∏ i, (-y i) ^ α i) * L (f y)) := by
    ext y
    rw [L.map_smul, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ by rw [smul_eq_mul]; ring
  have hint_L : ∀ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
      Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * MvPolynomial.partialDerivFun α G x) •
          ((∏ i, (-y i) ^ α i) * L (f y))) volume := fun α _ ↦
    (((hf.comp_clm L).integrable_prod_neg_pow_smul α).const_mul
      ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * MvPolynomial.partialDerivFun α G x)).congr
      (ae_of_all _ fun _ ↦ by simp only [smul_eq_mul])
  rw [hL_eq, integral_finsetSum (f := fun α y ↦
      ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * MvPolynomial.partialDerivFun α G x) •
        ((∏ i, (-y i) ^ α i) * L (f y))) _ hint_L]
  have hL_term : ∀ α : Fin n →₀ ℕ,
      ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * MvPolynomial.partialDerivFun α G x) •
        (∫ y, (∏ i, (-y i) ^ α i) * L (f y)) =
        ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * momentNeg (fun y ↦ L (f y)) α) *
          MvPolynomial.partialDerivFun α G x := fun α ↦ by
    rw [momentNeg_def]; simp only [smul_eq_mul]; ring
  simp_rw [integral_smul, hL_term]
  rw [MvPolynomial.multiIndexDegLEFinset_def, Finset.sum_biUnion (fun i _ j _ hij ↦
      MvPolynomial.disjoint_multiIndexDegEqFinset hij)]
  have hdiff_eq : ∀ ℓ : ℕ,
      (∑ α ∈ MvPolynomial.multiIndexDegEqFinset (Fin n) ℓ,
        ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * momentNeg (fun y ↦ L (f y)) α) *
          MvPolynomial.partialDerivFun α G x) =
        MvPolynomial.diffFunOp (momentPoly (fun y ↦ L (f y)) ℓ) G x := fun ℓ ↦ by
    rw [momentPoly_def, MvPolynomial.diffFunOp_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MvPolynomial.diffFunOp_smul, MvPolynomial.diffFunOp_monomial, smul_eq_mul, smul_eq_mul,
      one_mul]
  simp_rw [hdiff_eq]
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le hk_floor)]
  have hlow : ∑ ℓ ∈ Finset.range (2 * k),
      MvPolynomial.diffFunOp (momentPoly (fun y ↦ L (f y)) ℓ) G x = 0 := by
    refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
    have hlt : ℓ < 2 * k := Finset.mem_range.mp hℓ
    rw [(hdual L ℓ (le_trans hlt.le hk_floor)).1 hlt, MvPolynomial.diffFunOp_zero]
  have hhigh : ∑ ℓ ∈ Finset.Ico (2 * k) (m + 1),
      MvPolynomial.diffFunOp (momentPoly (fun y ↦ L (f y)) ℓ) G x = 0 := by
    refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
    have hmem := Finset.mem_Ico.mp hℓ
    obtain ⟨W, _, hP⟩ := (hdual L ℓ (Nat.lt_succ_iff.mp hmem.2)).2 hmem.1
    rw [hP]
    simpa [G, Fintype.card_fin] using
      MvPolynomial.diffFunOp_mul_normSq_pow_norm_rpow_eq_zero (σ := Fin n) hk W hx0
  rw [hlow, hhigh, zero_add]

end Sufficiency

end Papers.arxiv_2610_11048
