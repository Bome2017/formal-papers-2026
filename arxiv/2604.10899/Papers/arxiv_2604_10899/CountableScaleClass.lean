module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hien Duy Nguyen, "Characterisations of
   Kullback--Leibler approximation by finite Gaussian mixtures", arXiv:2604.10899,
   https://arxiv.org/abs/2604.10899. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_10899.FixedScaleClass

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Countable-Scale Support-Aware Density Class

This module formalizes the countable-scale support-aware density class $\mathcal{F}_{\mathrm{CSSA}}$
on Euclidean space $\mathbb{R}^d$, establishing its positive-entropy bound, finite-mixture joint
convexity of the Kullback–Leibler divergence between densities, and the second-moment
characterization of vanishing Kullback–Leibler infimum over finite Gaussian mixtures, in Lean with
standard axioms.

## Main declarations

- **Piecewise mass and normalized restriction densities**: `pieceMass`, `pieceMass_def`,
  `pieceMass_nonneg`, `pieceMass_le_one`, `hasSum_pieceMass`, `normalizedPieceDensity`,
  `normalizedPieceDensity_def`, `normalizedPieceDensity_apply`,
  `isProbDensity_normalizedPieceDensity`, and `posSupport_normalizedPieceDensity`.
- **Countable-scale support-aware class**: `IsCssaWitness`, `isCssaWitness_def`, `cssaClass`,
  `cssaClass_def`, `mem_cssaClass_iff`, and `fssaClass_subset_cssaClass`.
- **Countable-scale positive-entropy bound**: `integrable_mul_posLog_of_isCssaWitness`,
  `integrable_mul_posLog_of_mem_cssaClass`, and `integral_mul_posLog_le_of_isCssaWitness`.
- **Mixture convexity and second-moment characterization**: `densityKL_finset_sum_le` and
  `iInf_densityKL_eq_zero_iff_of_mem_cssaClass`.

## Source correspondence

- Countable-scale support-aware class (`\label{def:Scnt}` in `arXiv:2604.10899v1`):
  `pieceMass`, `pieceMass_nonneg`, `pieceMass_le_one`, `hasSum_pieceMass`,
  `normalizedPieceDensity`, `IsCssaWitness`, `cssaClass`, `fssaClass_subset_cssaClass`.
- Countable-scale entropy bound (`\label{prop:Scnt-entropy}` in `arXiv:2604.10899v1`):
  `integrable_mul_posLog_of_isCssaWitness`, `integrable_mul_posLog_of_mem_cssaClass`,
  `integral_mul_posLog_le_of_isCssaWitness`.
- Mixture convexity of density KL divergence (`\label{lem:KL-convex}` in `arXiv:2604.10899v1`):
  `densityKL_finset_sum_le`.
- Equivalence on the countable-scale class (`\label{thm:Scntiff}` in `arXiv:2604.10899v1`):
  `iInf_densityKL_eq_zero_iff_of_mem_cssaClass`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2604_10899

/-! ### Countable-scale support-aware class and positive-entropy bound -/

/-- Mass $p_Y = \int_Y f(x)\,\mathrm{d}x$ of a density $f$ on a measurable piece $Y$. -/
noncomputable def pieceMass {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin d))) : ℝ := ∫ x in Y, f x

/-- Unfolding equation for `pieceMass`. -/
theorem pieceMass_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin d))) : pieceMass f Y = ∫ x in Y, f x := by rfl

/-- The piece mass `pieceMass f Y` of a probability density $f$ on a measurable set $Y$ is
nonnegative. -/
theorem pieceMass_nonneg {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsProbDensity f)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : MeasurableSet Y) : 0 ≤ pieceMass f Y :=
  setIntegral_nonneg hY fun x _ ↦ hf.nonneg x

/-- The piece mass `pieceMass f Y` of a probability density $f$ on any set $Y$ is at most $1$. -/
theorem pieceMass_le_one {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsProbDensity f)
    (Y : Set (EuclideanSpace ℝ (Fin d))) : pieceMass f Y ≤ 1 :=
  (setIntegral_le_integral hf.integrable (ae_of_all _ hf.nonneg)).trans_eq hf.integral_eq_one

private lemma indicator_posSupport_eq_self {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsProbDensity f) : (posSupport f).indicator f = f := by
  ext x; by_cases hx : x ∈ posSupport f
  · simp [hx]
  · simp [hx, le_antisymm (not_lt.1 (mem_posSupport_iff.not.1 hx)) (hf.nonneg x)]

/-- Over any countable pairwise-disjoint measurable partition $(Y_\ell)_{\ell \in \mathbb{N}}$ of
$\mathrm{supp}(f)$, the piece masses `pieceMass f (Y ℓ)` of a probability density $f$ sum to $1$. -/
theorem hasSum_pieceMass {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsProbDensity f)
    {Y : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hY_meas : ∀ ℓ, MeasurableSet (Y ℓ))
    (hY_disj : Pairwise (fun i j ↦ Disjoint (Y i) (Y j))) (hY_union : (⋃ ℓ, Y ℓ) = posSupport f) :
    HasSum (fun ℓ ↦ pieceMass f (Y ℓ)) 1 := by
  have hsum := hasSum_integral_iUnion hY_meas hY_disj hf.integrable.integrableOn
  have hint : ∫ x in ⋃ ℓ, Y ℓ, f x = 1 := by
    rw [hY_union, ← integral_indicator hf.measurableSet_posSupport,
      indicator_posSupport_eq_self hf, hf.integral_eq_one]
  exact hint ▸ hsum

/-- Normalized restriction $f_Y(x) = p_Y^{-1} f(x) \mathbf{1}_Y(x)$ of a density $f$ to $Y$. -/
noncomputable def normalizedPieceDensity {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) → ℝ :=
  fun x ↦ (pieceMass f Y)⁻¹ * Y.indicator f x

/-- Unfolding equation for `normalizedPieceDensity`. -/
theorem normalizedPieceDensity_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin d))) :
    normalizedPieceDensity f Y = fun x ↦ (pieceMass f Y)⁻¹ * Y.indicator f x := by rfl

/-- Pointwise evaluation of `normalizedPieceDensity`. -/
@[simp, grind =]
theorem normalizedPieceDensity_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    normalizedPieceDensity f Y x = (pieceMass f Y)⁻¹ * Y.indicator f x := by rfl

/-- When $f$ is a probability density and $Y$ is a measurable set of positive mass $p_Y > 0$,
`normalizedPieceDensity f Y` is a probability density. -/
theorem isProbDensity_normalizedPieceDensity {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsProbDensity f) {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : MeasurableSet Y)
    (hp : 0 < pieceMass f Y) : IsProbDensity (normalizedPieceDensity f Y) := by
  rw [isProbDensity_def, normalizedPieceDensity_def]
  refine ⟨measurable_const.mul (hf.measurable.indicator hY),
    fun x ↦ mul_nonneg (inv_nonneg.2 hp.le) (indicator_nonneg (fun z _ ↦ hf.nonneg z) x), ?_⟩
  rw [integral_const_mul, integral_indicator hY, ← pieceMass_def, inv_mul_cancel₀ hp.ne']

/-- For $p_Y > 0$, the strict positivity support of `normalizedPieceDensity f Y` is
$Y \cap \mathrm{supp}(f)$. -/
@[simp, grind =]
theorem posSupport_normalizedPieceDensity {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hp : 0 < pieceMass f Y) :
    posSupport (normalizedPieceDensity f Y) = Y ∩ posSupport f := by
  ext x; by_cases hx : x ∈ Y <;>
    simp [mem_posSupport_iff, hx, mul_pos_iff_of_pos_left (inv_pos.2 hp)]

/-- Witness predicate for membership of a density $f$ on $\mathbb{R}^d$ in the countable-scale
support-aware class $\mathcal{F}_{\mathrm{CSSA}}$, packaging a countable measurable partition of
$\mathrm{supp}(f)$, fixed-scale witnesses on positive-mass pieces, and summability of the
piecewise log-oscillation integrals and scale penalties $\log_+(1 / r_\ell)$. -/
def IsCssaWitness {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (Y : ℕ → Set (EuclideanSpace ℝ (Fin d))) (r : ℕ → ℝ)
    (C : ℕ → EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (h : ℕ → ℕ → ℝ) (A0 : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (A : (ℓ : ℕ) → (m : ℕ) → Fin m → Set (EuclideanSpace ℝ (Fin d))) (M : ℕ → ℕ) : Prop :=
  ((∀ ℓ, MeasurableSet (Y ℓ)) ∧ Pairwise (fun i j ↦ Disjoint (Y i) (Y j)) ∧
    (⋃ ℓ, Y ℓ) = posSupport f) ∧
  (∀ ℓ, 0 < pieceMass f (Y ℓ) →
    IsFssaWitness (normalizedPieceDensity f (Y ℓ)) (r ℓ) (C ℓ) (h ℓ) (A0 ℓ) (A ℓ) (M ℓ)) ∧
  (∑' ℓ, ENNReal.ofReal (pieceMass f (Y ℓ)) *
      ∫⁻ y in Y ℓ, logOscillation (normalizedPieceDensity f (Y ℓ)) (C ℓ y) y
        ∂densityMeasure (normalizedPieceDensity f (Y ℓ)) < ⊤) ∧
  Summable (fun ℓ ↦ pieceMass f (Y ℓ) * Real.posLog (1 / r ℓ))

/-- Unfolding characterization for `IsCssaWitness`. -/
theorem isCssaWitness_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (Y : ℕ → Set (EuclideanSpace ℝ (Fin d))) (r : ℕ → ℝ)
    (C : ℕ → EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (h : ℕ → ℕ → ℝ) (A0 : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (A : (ℓ : ℕ) → (m : ℕ) → Fin m → Set (EuclideanSpace ℝ (Fin d))) (M : ℕ → ℕ) :
    IsCssaWitness f Y r C h A0 A M ↔
      ((∀ ℓ, MeasurableSet (Y ℓ)) ∧ Pairwise (fun i j ↦ Disjoint (Y i) (Y j)) ∧
        (⋃ ℓ, Y ℓ) = posSupport f) ∧
      (∀ ℓ, 0 < pieceMass f (Y ℓ) →
        IsFssaWitness (normalizedPieceDensity f (Y ℓ)) (r ℓ) (C ℓ) (h ℓ) (A0 ℓ) (A ℓ) (M ℓ)) ∧
      (∑' ℓ, ENNReal.ofReal (pieceMass f (Y ℓ)) *
          ∫⁻ y in Y ℓ, logOscillation (normalizedPieceDensity f (Y ℓ)) (C ℓ y) y
            ∂densityMeasure (normalizedPieceDensity f (Y ℓ)) < ⊤) ∧
      Summable (fun ℓ ↦ pieceMass f (Y ℓ) * Real.posLog (1 / r ℓ)) := by rfl

/-- The countable-scale support-aware class $\mathcal{F}_{\mathrm{CSSA}}$ of probability densities
on $\mathbb{R}^d$. -/
def cssaClass (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | IsProbDensity f ∧ ∃ Y r C h A0 A M, IsCssaWitness f Y r C h A0 A M}

/-- Unfolding equation for `cssaClass`. -/
theorem cssaClass_def (d : ℕ) :
    cssaClass d = {f | IsProbDensity f ∧ ∃ Y r C h A0 A M, IsCssaWitness f Y r C h A0 A M} := by rfl

/-- Membership characterization for `cssaClass`. -/
@[simp, grind =]
theorem mem_cssaClass_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ cssaClass d ↔ IsProbDensity f ∧ ∃ Y r C h A0 A M, IsCssaWitness f Y r C h A0 A M := by rfl

/-- Every fixed-scale support-aware density belongs to the countable-scale support-aware class:
$\mathcal{F}_{\mathrm{FSSA}} \subseteq \mathcal{F}_{\mathrm{CSSA}}$. -/
theorem fssaClass_subset_cssaClass {d : ℕ} : fssaClass d ⊆ cssaClass d := by
  intro f hf
  obtain ⟨hf_prob, r₀, C₀, h₀, A0₀, A₀, M₀, hw₀⟩ := mem_fssaClass_iff.1 hf
  let Y : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun ℓ ↦ if ℓ = 0 then posSupport f else ∅
  have hp0 : pieceMass f (Y 0) = 1 := by
    simp only [Y, ↓reduceIte, pieceMass_def, ← integral_indicator hf_prob.measurableSet_posSupport,
      indicator_posSupport_eq_self hf_prob, hf_prob.integral_eq_one]
  have hp_ne : ∀ ℓ ≠ 0, pieceMass f (Y ℓ) = 0 := fun ℓ hℓ ↦ by simp [Y, hℓ, pieceMass_def]
  have hnorm0 : normalizedPieceDensity f (Y 0) = f := by
    rw [normalizedPieceDensity_def, hp0]; simp [Y, indicator_posSupport_eq_self hf_prob]
  refine mem_cssaClass_iff.2 ⟨hf_prob, Y, fun _ ↦ r₀, fun _ ↦ C₀, fun _ ↦ h₀,
    fun _ ↦ A0₀, fun _ ↦ A₀, fun _ ↦ M₀, (isCssaWitness_def ..).2 ⟨?_, ?_, ?_, ?_⟩⟩
  · refine ⟨fun ℓ ↦ by dsimp [Y]; split_ifs; exacts [hf_prob.measurableSet_posSupport, .empty],
      fun i j hij ↦ ?_, ?_⟩
    · by_cases hi : i = 0
      · simp [Y, hi, show j ≠ 0 by omega]
      · simp [Y, hi]
    · ext x; simp only [mem_iUnion, Y]
      exact ⟨by rintro ⟨ℓ, hℓ⟩; split_ifs at hℓ; exacts [hℓ, hℓ.elim], fun hx ↦ ⟨0, hx⟩⟩
  · intro ℓ hpℓ; rcases eq_or_ne ℓ 0 with rfl | hℓ; · rwa [hnorm0]
    · exact ((hp_ne ℓ hℓ) ▸ hpℓ).false.elim
  · rw [tsum_eq_single 0 fun ℓ hℓ ↦ by simp [hp_ne ℓ hℓ], hp0, hnorm0, ENNReal.ofReal_one, one_mul]
    simpa only [Y, ↓reduceIte] using ((isFssaWitness_def f r₀ C₀ h₀ A0₀ A₀ M₀).1 hw₀).2.2.1.2.2.2
  · exact summable_of_ne_finset_zero (s := {0}) fun ℓ hℓ ↦ by
      simp [hp_ne ℓ (Finset.notMem_singleton.1 hℓ)]

private lemma cssa_entropy_series_aux {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsProbDensity f) {Y : ℕ → Set (EuclideanSpace ℝ (Fin d))} {r : ℕ → ℝ}
    {C : ℕ → EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    {h : ℕ → ℕ → ℝ} {A0 : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {A : (ℓ : ℕ) → (m : ℕ) → Fin m → Set (EuclideanSpace ℝ (Fin d))} {M : ℕ → ℕ}
    (hw : IsCssaWitness f Y r C h A0 A M) :
    let J := fun ℓ ↦ pieceMass f (Y ℓ) *
      (∫⁻ y in Y ℓ, logOscillation (normalizedPieceDensity f (Y ℓ)) (C ℓ y) y
        ∂densityMeasure (normalizedPieceDensity f (Y ℓ))).toReal
    let S := fun ℓ ↦ pieceMass f (Y ℓ) * Real.posLog (2 / r ℓ)
    Summable J ∧ Summable S ∧
      (∫⁻ y, ENNReal.ofReal (f y * Real.posLog (f y)) ≤
        ENNReal.ofReal ((∑' ℓ, J ℓ) + (d : ℝ) * ∑' ℓ, S ℓ)) := by
  intro J S
  rcases (isCssaWitness_def f Y r C h A0 A M).1 hw with
    ⟨⟨hY_meas, hY_disj, hY_union⟩, hpiece, htsum_osc, hsum_scale1⟩
  have hY_sub : ∀ ℓ, Y ℓ ⊆ posSupport f := fun ℓ ↦ hY_union ▸ subset_iUnion Y ℓ
  have hp_sum : Summable (fun ℓ ↦ pieceMass f (Y ℓ)) :=
    (hasSum_pieceMass hf hY_meas hY_disj hY_union).summable
  have hS_sum : Summable S := by
    refine Summable.of_nonneg_of_le
      (fun ℓ ↦ mul_nonneg (pieceMass_nonneg hf (hY_meas ℓ)) Real.posLog_nonneg) (fun ℓ ↦ ?_)
      ((hp_sum.mul_right (Real.posLog 2)).add hsum_scale1)
    rcases (pieceMass_nonneg hf (hY_meas ℓ)).eq_or_lt with hp0 | hp_pos
    · simp [S, ← hp0]
    · have hle : Real.posLog (2 / r ℓ) ≤ Real.posLog 2 + Real.posLog (1 / r ℓ) := by
        simpa [div_eq_mul_inv] using (Real.posLog_mul (x := 2) (y := 1 / r ℓ))
      dsimp [S]; linarith [mul_le_mul_of_nonneg_left hle hp_pos.le]
  have hJ_nn : ∀ ℓ, 0 ≤ J ℓ :=
    fun ℓ ↦ mul_nonneg (pieceMass_nonneg hf (hY_meas ℓ)) ENNReal.toReal_nonneg
  have hJ_sum : Summable J := by
    let J_nn : ℕ → ℝ≥0 := fun ℓ ↦ ⟨J ℓ, hJ_nn ℓ⟩
    refine (NNReal.summable_coe (f := J_nn)).2 (ENNReal.tsum_coe_ne_top_iff_summable.1 (ne_of_lt
      ((tsum_le_tsum fun ℓ ↦ ?_).trans_lt htsum_osc)))
    rw [← ENNReal.ofReal_coe_nnreal]; change ENNReal.ofReal (J ℓ) ≤ _
    rcases (pieceMass_nonneg hf (hY_meas ℓ)).eq_or_lt with hp0 | hp_pos
    · simp [J, ← hp0]
    · have hsupp_ℓ : posSupport (normalizedPieceDensity f (Y ℓ)) = Y ℓ := by
        rw [posSupport_normalizedPieceDensity hp_pos, inter_eq_self_of_subset_left (hY_sub ℓ)]
      have hlt_ℓ := ((isFssaWitness_def ..).1 (hpiece ℓ hp_pos)).2.2.1.2.2.2
      rw [hsupp_ℓ] at hlt_ℓ; rw [ENNReal.ofReal_mul hp_pos.le, ENNReal.ofReal_toReal hlt_ℓ.ne]
  have hpiece_le : ∀ ℓ, ∫⁻ y in Y ℓ, ENNReal.ofReal (f y * Real.posLog (f y)) ≤
      ENNReal.ofReal (J ℓ + (d : ℝ) * S ℓ) := fun ℓ ↦ by
    rcases (pieceMass_nonneg hf (hY_meas ℓ)).eq_or_lt with hp0 | hp_pos
    · have hae0 : ∀ᵐ y ∂volume.restrict (Y ℓ), f y = 0 := (setIntegral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_ae (ae_of_all _ hf.nonneg)) hf.integrable.integrableOn).1 hp0.symm
      have h0 : ∫⁻ y in Y ℓ, ENNReal.ofReal (f y * Real.posLog (f y)) = 0 := by
        rw [lintegral_congr_ae (g := fun _ ↦ 0) (hae0.mono fun y hy ↦ by simp [hy]), lintegral_zero]
      simp [h0]
    · set f_ℓ := normalizedPieceDensity f (Y ℓ)
      have hf_ℓ_prob := isProbDensity_normalizedPieceDensity hf (hY_meas ℓ) hp_pos
      have hf_ℓ_meas : Measurable f_ℓ := hf_ℓ_prob.measurable
      have hposLog_cont : Continuous Real.posLog := Real.continuous_posLog
      have hbound_ℓ := integral_mul_posLog_le_of_isFssaWitness hf_ℓ_prob (hpiece ℓ hp_pos)
      rw [posSupport_normalizedPieceDensity hp_pos,
        inter_eq_self_of_subset_left (hY_sub ℓ)] at hbound_ℓ
      have hpt : ∀ y ∈ Y ℓ,
          f y * Real.posLog (f y) ≤ pieceMass f (Y ℓ) * (f_ℓ y * Real.posLog (f_ℓ y)) := by
        intro y hyY
        have hfy : f y = pieceMass f (Y ℓ) * f_ℓ y := by
          simp [f_ℓ, normalizedPieceDensity_apply, hyY, mul_inv_cancel_left₀ hp_pos.ne']
        have hlog_le : Real.posLog (f y) ≤ Real.posLog (f_ℓ y) :=
          Real.posLog_le_posLog (neg_one_lt_zero.le.trans (hf.nonneg y))
            (hfy ▸ mul_le_of_le_one_left (hf_ℓ_prob.nonneg y) (pieceMass_le_one hf (Y ℓ)))
        exact (by linear_combination Real.posLog (f y) * hfy :
          f y * Real.posLog (f y) = pieceMass f (Y ℓ) * (f_ℓ y * Real.posLog (f y))).trans_le
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlog_le (hf_ℓ_prob.nonneg y)) hp_pos.le)
      have hmeas_rhs :
          Measurable (fun y ↦ pieceMass f (Y ℓ) * (f_ℓ y * Real.posLog (f_ℓ y))) := by fun_prop
      refine (setLIntegral_mono hmeas_rhs.ennreal_ofReal
        fun y hy ↦ ENNReal.ofReal_le_ofReal (hpt y hy)).trans
        ((lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_)
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((integrable_mul_posLog_of_isFssaWitness hf_ℓ_prob (hpiece ℓ hp_pos)).const_mul _)
        (ae_of_all _ fun y ↦ mul_nonneg hp_pos.le
          (mul_nonneg (hf_ℓ_prob.nonneg y) Real.posLog_nonneg)), integral_const_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      have hm := mul_le_mul_of_nonneg_left hbound_ℓ hp_pos.le
      dsimp [J, S, f_ℓ] at hm ⊢; linarith
  refine ⟨hJ_sum, hS_sum, ?_⟩
  have heq_supp : ∫⁻ y, ENNReal.ofReal (f y * Real.posLog (f y)) =
      ∫⁻ y in ⋃ ℓ, Y ℓ, ENNReal.ofReal (f y * Real.posLog (f y)) := by
    rw [hY_union, ← lintegral_indicator hf.measurableSet_posSupport]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ posSupport f
    · simp [hy]
    · simp [hy, le_antisymm (not_lt.1 (mem_posSupport_iff.not.1 hy)) (hf.nonneg y)]
  rw [heq_supp, lintegral_iUnion hY_meas hY_disj]
  refine (tsum_le_tsum hpiece_le).trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun ℓ ↦ add_nonneg (hJ_nn ℓ) (mul_nonneg (Nat.cast_nonneg d)
      (mul_nonneg (pieceMass_nonneg hf (hY_meas ℓ)) Real.posLog_nonneg)))
    (hJ_sum.add (hS_sum.mul_left (d : ℝ))),
    Summable.tsum_add hJ_sum (hS_sum.mul_left (d : ℝ)), tsum_mul_left]

/-- Every probability density $f$ admitting a countable-scale support-aware witness has Lebesgue
integrable positive entropy $y \mapsto f(y) \log_+ f(y)$. -/
theorem integrable_mul_posLog_of_isCssaWitness {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsProbDensity f) {Y : ℕ → Set (EuclideanSpace ℝ (Fin d))} {r : ℕ → ℝ}
    {C : ℕ → EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    {h : ℕ → ℕ → ℝ} {A0 : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {A : (ℓ : ℕ) → (m : ℕ) → Fin m → Set (EuclideanSpace ℝ (Fin d))} {M : ℕ → ℕ}
    (hw : IsCssaWitness f Y r C h A0 A M) :
    Integrable (fun y ↦ f y * Real.posLog (f y)) volume := by
  obtain ⟨_, _, hlint_le⟩ := cssa_entropy_series_aux hf hw
  exact (lintegral_ofReal_ne_top_iff_integrable
    (hf.measurable.mul (Real.continuous_posLog.measurable.comp hf.measurable)).aestronglyMeasurable
    (ae_of_all _ fun y ↦ mul_nonneg (hf.nonneg y) Real.posLog_nonneg)).1
    (hlint_le.trans_lt ENNReal.ofReal_lt_top).ne

/-- Every density $f \in \mathcal{F}_{\mathrm{CSSA}}$ has Lebesgue integrable positive entropy
$y \mapsto f(y) \log_+ f(y)$. -/
theorem integrable_mul_posLog_of_mem_cssaClass {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ cssaClass d) : Integrable (fun y ↦ f y * Real.posLog (f y)) volume := by
  obtain ⟨hf_prob, Y, r, C, h, A0, A, M, hw⟩ := mem_cssaClass_iff.1 hf
  exact integrable_mul_posLog_of_isCssaWitness hf_prob hw

/-- Quantitative positive-entropy bound for any probability density $f$ admitting a countable-scale
support-aware witness:
$\int_{\mathbb{R}^d} f(y) \log_+ f(y)\,\mathrm{d}y \le
\sum_\ell p_\ell \int_{Y_\ell} D_\ell(y)\,\mathrm{d}F_\ell(y) +
d \sum_\ell p_\ell \log_+(2 / r_\ell)$. -/
theorem integral_mul_posLog_le_of_isCssaWitness {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsProbDensity f) {Y : ℕ → Set (EuclideanSpace ℝ (Fin d))} {r : ℕ → ℝ}
    {C : ℕ → EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    {h : ℕ → ℕ → ℝ} {A0 : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {A : (ℓ : ℕ) → (m : ℕ) → Fin m → Set (EuclideanSpace ℝ (Fin d))} {M : ℕ → ℕ}
    (hw : IsCssaWitness f Y r C h A0 A M) :
    ∫ y, f y * Real.posLog (f y) ≤
      (∑' ℓ, pieceMass f (Y ℓ) *
        (∫⁻ y in Y ℓ, logOscillation (normalizedPieceDensity f (Y ℓ)) (C ℓ y) y
          ∂densityMeasure (normalizedPieceDensity f (Y ℓ))).toReal) +
      (d : ℝ) * ∑' ℓ, pieceMass f (Y ℓ) * Real.posLog (2 / r ℓ) := by
  obtain ⟨_, _, hlint_le⟩ := cssa_entropy_series_aux hf hw
  rcases ((isCssaWitness_def ..).1 hw).1 with ⟨hY_meas, _, _⟩
  have hnn : ∀ y, 0 ≤ f y * Real.posLog (f y) :=
    fun y ↦ mul_nonneg (hf.nonneg y) Real.posLog_nonneg
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_mul_posLog_of_isCssaWitness hf hw)
    (ae_of_all _ hnn)] at hlint_le
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
  rwa [ENNReal.toReal_ofReal (integral_nonneg hnn), ENNReal.toReal_ofReal (add_nonneg
    (tsum_nonneg fun ℓ ↦ mul_nonneg (pieceMass_nonneg hf (hY_meas ℓ)) ENNReal.toReal_nonneg)
    (mul_nonneg (Nat.cast_nonneg d)
      (tsum_nonneg fun ℓ ↦ mul_nonneg (pieceMass_nonneg hf (hY_meas ℓ)) Real.posLog_nonneg)))]
    at hto

/-! ### Mixture convexity and countable-scale equivalence theorem -/

/-- Finite-mixture joint convexity of Kullback–Leibler divergence between probability densities:
for nonnegative weights $(a_i)_{i \in s}$ summing to $1$ and probability densities $(q_i)_{i \in s}$
and $(r_i)_{i \in s}$ on $\mathbb{R}^d$,
$\mathrm{KL}\bigl(\sum_{i \in s} a_i q_i \big\Vert \sum_{i \in s} a_i r_i\bigr) \le
\sum_{i \in s} a_i \mathrm{KL}(q_i \Vert r_i)$. -/
theorem densityKL_finset_sum_le {d : ℕ} {ι : Type*} {s : Finset ι} {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hsum : ∑ i ∈ s, a i = 1)
    {q r : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : ∀ i ∈ s, IsProbDensity (q i)) (hr : ∀ i ∈ s, IsProbDensity (r i)) :
    densityKL (fun x ↦ ∑ i ∈ s, a i * q i x) (fun x ↦ ∑ i ∈ s, a i * r i x) ≤
      ∑ i ∈ s, ENNReal.ofReal (a i) * densityKL (q i) (r i) := by
  classical
  let w : ι → ℝ≥0 := fun i ↦ if hi : i ∈ s then ⟨a i, ha i hi⟩ else 0
  have hw_val : ∀ i ∈ s, (w i : ℝ) = a i :=
    fun i hi ↦ congrArg NNReal.toReal (dite_eq_left hi)
  have hw : ∑ i ∈ s, w i = 1 := by
    ext; push_cast
    rw [Finset.sum_congr rfl hw_val, hsum]
  have hw_ofReal : ∀ i ∈ s, (w i : ℝ≥0∞) = ENNReal.ofReal (a i) :=
    fun i hi ↦ ENNReal.ofReal_coe_nnreal.symm.trans (congrArg ENNReal.ofReal (hw_val i hi))
  let μ : ι → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ if i ∈ s then densityMeasure (q i) else 0
  let ν : ι → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ if i ∈ s then densityMeasure (r i) else 0
  let instμ : ∀ i, IsFiniteMeasure (μ i) := fun i ↦ by
    dsimp [μ]; split_ifs with hi
    · have := (hq i hi).isProbabilityMeasure_densityMeasure; infer_instance
    · infer_instance
  let instν : ∀ i, IsFiniteMeasure (ν i) := fun i ↦ by
    dsimp [ν]; split_ifs with hi
    · have := (hr i hi).isProbabilityMeasure_densityMeasure; infer_instance
    · infer_instance
  have hmeas_eq (p : ι → EuclideanSpace ℝ (Fin d) → ℝ) (hp : ∀ i ∈ s, IsProbDensity (p i))
      (m : ι → Measure (EuclideanSpace ℝ (Fin d)))
      (hm : ∀ i ∈ s, m i = densityMeasure (p i)) :
      densityMeasure (fun x ↦ ∑ i ∈ s, a i * p i x) = ∑ i ∈ s, w i • m i := by
    refine Measure.ext fun t ht ↦ ?_
    rw [densityMeasure_apply _ ht, ← Measure.sum_coe_finset, Measure.sum_apply _ ht, tsum_fintype,
      Finset.sum_coe_sort s (fun i ↦ (w i • m i) t)]
    have hpt : ∀ x, ENNReal.ofReal (∑ i ∈ s, a i * p i x) =
        ∑ i ∈ s, (w i : ℝ≥0∞) * ENNReal.ofReal (p i x) := fun x ↦ by
      rw [ENNReal.ofReal_sum_of_nonneg fun i hi ↦ mul_nonneg (ha i hi) ((hp i hi).nonneg x)]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [ENNReal.ofReal_mul (ha i hi), ← hw_ofReal i hi]
    simp_rw [hpt]
    rw [lintegral_finsetSum s fun i hi ↦ (hp i hi).measurable.ennreal_ofReal.const_mul _]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [lintegral_const_mul _ (hp i hi).measurable.ennreal_ofReal, ← densityMeasure_apply _ ht,
        ← hm i hi, smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [densityKL_def, hmeas_eq q hq μ fun i hi ↦ by simp [μ, hi],
    hmeas_eq r hr ν fun i hi ↦ by simp [ν, hi]]
  exact (klDiv_finset_sum_le hw).trans_eq (Finset.sum_congr rfl fun i hi ↦ by
    simp only [μ, ν, hi, ↓reduceIte, densityKL_def, hw_ofReal i hi])

private lemma eq_zero_of_forall_pos_le_ofReal {x : ℝ≥0∞}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ ENNReal.ofReal ε) : x = 0 := by
  have hne_top : x ≠ ⊤ := ((h 1 one_pos).trans_lt ENNReal.ofReal_lt_top).ne
  by_contra hx0
  have hpos : 0 < x.toReal := ENNReal.toReal_pos hx0 hne_top
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h (x.toReal / 2) (half_pos hpos))
  rw [ENNReal.toReal_ofReal (half_pos hpos).le] at hto
  linarith

/-- Second-moment characterization of Kullback–Leibler approximation by finite Gaussian mixtures on
the countable-scale support-aware class $\mathcal{F}_{\mathrm{CSSA}}$: for every
$f \in \mathcal{F}_{\mathrm{CSSA}}$, $\inf_{g \in \mathcal{M}} \mathrm{KL}(f \Vert g) = 0$ if and
only if $f$ has finite second moment. -/
theorem iInf_densityKL_eq_zero_iff_of_mem_cssaClass {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ cssaClass d) :
    (⨅ g ∈ gmmClass d, densityKL f g) = 0 ↔ HasFiniteSecondMoment f := by
  obtain ⟨hf_prob, Y, r, C, h, A0, A, M, hw⟩ := mem_cssaClass_iff.1 hf
  refine ⟨hasFiniteSecondMoment_of_iInf_densityKL_eq_zero hf_prob, fun hmom ↦ ?_⟩
  have hprob_f := hf_prob.isProbabilityMeasure_densityMeasure
  rcases (isCssaWitness_def ..).1 hw with ⟨⟨hY_meas, hY_disj, hY_union⟩, hpiece, _, _⟩
  have hposLog_int : Integrable (fun x ↦ Real.posLog (f x)) (densityMeasure f) :=
    (integrable_densityMeasure_iff hf_prob.measurable hf_prob.nonneg).2
      ((integrable_mul_posLog_of_isCssaWitness hf_prob hw).congr
        (ae_of_all _ fun x ↦ mul_comm (f x) (Real.posLog (f x))))
  have hsq_int : Integrable (fun x ↦ ‖x‖ ^ 2) (densityMeasure f) :=
    (hasFiniteSecondMoment_iff_integrable_densityMeasure hf_prob.measurable hf_prob.nonneg).1 hmom
  set h₀ : EuclideanSpace ℝ (Fin d) → ℝ := isotropicGaussianPDF 1
  have hh₀_mem : h₀ ∈ gmmClass d := isotropicGaussianPDF_mem_gmmClass one_pos
  have hh₀_prob : IsProbDensity h₀ := isProbDensity_of_mem_gmmClass hh₀_mem
  let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun L ↦ ⋃ ℓ, ⋃ (_ : L ≤ ℓ), Y ℓ
  have hB_meas : ∀ L, MeasurableSet (B L) := fun L ↦ .iUnion fun ℓ ↦ .iUnion fun _ ↦ hY_meas ℓ
  have hB_anti : Antitone B := fun L₁ L₂ h12 _ hx ↦ by
    rcases mem_iUnion₂.1 hx with ⟨ℓ, hℓ, hxY⟩; exact mem_iUnion₂.2 ⟨ℓ, h12.trans hℓ, hxY⟩
  have hB_inter : (⋂ L, B L) = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ by
    simp only [B, mem_iInter, mem_iUnion] at hx
    rcases hx 0 with ⟨ℓ₀, -, hx0⟩; rcases hx (ℓ₀ + 1) with ⟨ℓ₁, hℓ₁, hx1⟩
    exact (hY_disj (by omega : ℓ₀ ≠ ℓ₁)).le_bot ⟨hx0, hx1⟩
  have hmul_ae : ∀ S, MeasurableSet S →
      (fun x ↦ pieceMass f S *
        (if 0 < pieceMass f S then normalizedPieceDensity f S else h₀) x) =ᵐ[volume]
        S.indicator f := fun S hS ↦ by
    rcases (pieceMass_nonneg hf_prob hS).eq_or_lt with hp0 | hp_pos
    · have hae0 : ∀ᵐ x ∂volume.restrict S, f x = 0 := (setIntegral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_ae (ae_of_all _ hf_prob.nonneg)) hf_prob.integrable.integrableOn).1 hp0.symm
      filter_upwards [(ae_restrict_iff' hS).1 hae0] with x hx
      by_cases hxS : x ∈ S <;> simp [← hp0, hxS, hx]
    · exact ae_of_all _ fun x ↦ by
        simp [ite_eq_left hp_pos, normalizedPieceDensity_apply, mul_inv_cancel_left₀ hp_pos.ne']
  refine eq_zero_of_forall_pos_le_ofReal fun ε hε ↦ ?_
  let p : ℕ → ℝ := fun ℓ ↦ pieceMass f (Y ℓ)
  let q : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun ℓ ↦ if 0 < p ℓ then normalizedPieceDensity f (Y ℓ) else h₀
  have hq_prob : ∀ ℓ, IsProbDensity (q ℓ) := fun ℓ ↦ by
    dsimp [q]; split_ifs with hp
    exacts [isProbDensity_normalizedPieceDensity hf_prob (hY_meas ℓ) hp, hh₀_prob]
  have hg_ex : ∀ ℓ, ∃ gℓ ∈ gmmClass d,
      ENNReal.ofReal (p ℓ) * densityKL (q ℓ) gℓ ≤ ENNReal.ofReal (ε * (1 / 2) ^ (ℓ + 2)) :=
      fun ℓ ↦ by
    rcases (pieceMass_nonneg hf_prob (hY_meas ℓ)).eq_or_lt with hp0 | hp_pos
    · exact ⟨h₀, hh₀_mem, by simp [p, ← hp0]⟩
    · have hq_eq : q ℓ = normalizedPieceDensity f (Y ℓ) := ite_eq_left hp_pos
      have hq_fssa : q ℓ ∈ fssaClass d := mem_fssaClass_iff.2
        ⟨hq_prob ℓ, r ℓ, C ℓ, h ℓ, A0 ℓ, A ℓ, M ℓ, hq_eq ▸ hpiece ℓ hp_pos⟩
      have hq_mom : HasFiniteSecondMoment (q ℓ) := by
        rw [hasFiniteSecondMoment_def]
        refine (((hasFiniteSecondMoment_def f).1 hmom).const_mul (p ℓ)⁻¹).mono'
          (((continuous_norm.pow 2).measurable).mul (hq_prob ℓ).measurable).aestronglyMeasurable
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) ((hq_prob ℓ).nonneg x)), hq_eq,
          normalizedPieceDensity_apply]
        by_cases hx : x ∈ Y ℓ
        · rw [indicator_of_mem hx]; exact le_of_eq (by ring)
        · rw [indicator_of_notMem hx, mul_zero, mul_zero]
          exact mul_nonneg (inv_nonneg.2 hp_pos.le)
            (mul_nonneg (sq_nonneg _) (hf_prob.nonneg x))
      have hlt : (⨅ g' ∈ gmmClass d, densityKL (q ℓ) g') <
          ENNReal.ofReal (ε * (1 / 2) ^ (ℓ + 2)) :=
        ((iInf_densityKL_eq_zero_iff_of_mem_fssaClass hq_fssa).2 hq_mom) ▸
          ENNReal.ofReal_pos.2 (by positivity)
      have hex_lt : ∃ gℓ ∈ gmmClass d, densityKL (q ℓ) gℓ <
          ENNReal.ofReal (ε * (1 / 2) ^ (ℓ + 2)) := by
        by_contra! hge; exact hlt.not_ge (le_iInf₂ hge)
      obtain ⟨gℓ, hgℓ_mem, hgℓ_lt⟩ := hex_lt
      exact ⟨gℓ, hgℓ_mem, (mul_le_mul_right hgℓ_lt.le _).trans
        (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (pieceMass_le_one hf_prob _)))⟩
  choose g hg_mem hg_bound using hg_ex
  let p_tail : ℕ → ℝ := fun L ↦ pieceMass f (B L)
  let ν : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun L ↦ if 0 < p_tail L then normalizedPieceDensity f (B L) else h₀
  let T : ℕ → ℝ := fun L ↦
    (∫ x in B L, Real.posLog (f x) ∂densityMeasure f) +
      (∫ x in B L, ‖x‖ ^ 2 ∂densityMeasure f) +
      p_tail L * (((d : ℝ) / 2) * Real.log (2 * Real.pi)) + 2 * Real.sqrt (p_tail L)
  have hp_tail_eq : ∀ L, p_tail L = (densityMeasure f (B L)).toReal := fun L ↦ by
    rw [densityMeasure_apply f (hB_meas L), ← ofReal_integral_eq_lintegral_ofReal
      hf_prob.integrable.integrableOn (ae_restrict_of_ae (ae_of_all _ hf_prob.nonneg)),
      ← pieceMass_def, ENNReal.toReal_ofReal (pieceMass_nonneg hf_prob (hB_meas L))]
  have hlim_ptail : Tendsto p_tail atTop (nhds 0) := by
    have hm := tendsto_measure_iInter_atTop (fun L ↦ (hB_meas L).nullMeasurableSet)
      hB_anti ⟨0, measure_ne_top (densityMeasure f) _⟩
    rw [hB_inter, measure_empty] at hm
    have hto0 : Tendsto (fun L ↦ (densityMeasure f (B L)).toReal) atTop (nhds 0) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hm
    exact hto0.congr fun L ↦ (hp_tail_eq L).symm
  have hT_lim : Tendsto T atTop (nhds 0) := by
    have h1 : Tendsto (fun L ↦ ∫ x in B L, Real.posLog (f x) ∂densityMeasure f) atTop (nhds 0) :=
      by simpa [hB_inter] using hB_anti.tendsto_setIntegral hB_meas hposLog_int.integrableOn
    have h2 : Tendsto (fun L ↦ ∫ x in B L, ‖x‖ ^ 2 ∂densityMeasure f) atTop (nhds 0) :=
      by simpa [hB_inter] using hB_anti.tendsto_setIntegral hB_meas hsq_int.integrableOn
    have h3 : Tendsto (fun L ↦ 2 * Real.sqrt (p_tail L)) atTop (nhds 0) := by
      simpa [Function.comp_def] using
        tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto 0).comp hlim_ptail)
    simpa [T] using ((h1.add h2).add (hlim_ptail.mul_const _)).add h3
  obtain ⟨L₀, hL₀⟩ := (hT_lim.eventually (Iio_mem_nhds (by positivity : 0 < ε / 4))).exists
  have htail_kl : ENNReal.ofReal (p_tail L₀) * densityKL (ν L₀) h₀ ≤ ENNReal.ofReal (T L₀) := by
    rcases (pieceMass_nonneg hf_prob (hB_meas L₀)).eq_or_lt with hp0 | hp_pos
    · dsimp [p_tail]; simp [← hp0]
    · have hν_eq : ν L₀ = normalizedPieceDensity f (B L₀) := ite_eq_left hp_pos
      have hν_prob : IsProbDensity (ν L₀) :=
        hν_eq.symm ▸ isProbDensity_normalizedPieceDensity hf_prob (hB_meas L₀) hp_pos
      let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
        Real.posLog (f x) + ‖x‖ ^ 2 + Real.log (1 / p_tail L₀) +
          ((d : ℝ) / 2) * Real.log (2 * Real.pi)
      have hφ_int_f : Integrable φ (densityMeasure f) :=
        ((hposLog_int.fun_add hsq_int).fun_add (integrable_const _)).fun_add (integrable_const _)
      have hφ_nn : ∀ x, 0 ≤ φ x := fun x ↦ add_nonneg (add_nonneg
        (add_nonneg Real.posLog_nonneg (sq_nonneg _))
        (Real.log_nonneg ((one_le_div hp_pos).2 (pieceMass_le_one hf_prob _))))
        (mul_nonneg (by positivity) (Real.log_nonneg (by linarith [Real.two_le_pi])))
      have hpt_ν : ∀ᵐ x ∂densityMeasure (ν L₀), Real.posLog (ν L₀ x / h₀ x) ≤ φ x := by
        filter_upwards [hν_prob.ae_mem_posSupport] with x hx
        rw [hν_eq, posSupport_normalizedPieceDensity hp_pos] at hx
        have hfx : 0 < f x := mem_posSupport_iff.1 hx.2
        have hνx : ν L₀ x = (p_tail L₀)⁻¹ * f x := by simp [hν_eq, p_tail, hx.1]
        have hlog_h₀ :
            -Real.log (h₀ x) = ((d : ℝ) / 2) * Real.log (2 * Real.pi) + ‖x‖ ^ 2 / 2 := by
          dsimp [h₀]; rw [isotropicGaussianPDF_eq one_pos x, one_pow, mul_one,
            Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
            Real.log_exp]; ring
        have hlogf : Real.log (f x) ≤ Real.posLog (f x) := le_max_right 0 (Real.log (f x))
        rw [Real.posLog_apply]; refine max_le (hφ_nn x) ?_
        rw [hνx, Real.log_div (mul_pos (inv_pos.2 hp_pos) hfx).ne'
          (pos_of_mem_gmmClass hh₀_mem x).ne',
          Real.log_mul (inv_pos.2 hp_pos).ne' hfx.ne', ← one_div]
        dsimp [φ, p_tail] at *; linarith [sq_nonneg ‖x‖]
      have hφ_int_ν : Integrable φ (densityMeasure (ν L₀)) := by
        rw [integrable_densityMeasure_iff hν_prob.measurable hν_prob.nonneg, hν_eq]
        refine (((integrable_densityMeasure_iff hf_prob.measurable hf_prob.nonneg).1
          (hφ_int_f.integrableOn.integrable_indicator (hB_meas L₀))).const_mul (p_tail L₀)⁻¹).congr
          (ae_of_all _ fun x ↦ ?_)
        by_cases hx : x ∈ B L₀
        · simp only [hx, indicator_of_mem, normalizedPieceDensity_apply]; dsimp [p_tail]; ring
        · simp [hx, normalizedPieceDensity_apply]
      have hposLog_ν : Integrable (fun x ↦ Real.posLog (ν L₀ x / h₀ x))
          (densityMeasure (ν L₀)) :=
        hφ_int_ν.mono' (Real.continuous_posLog.measurable.comp
          (hν_prob.measurable.div hh₀_prob.measurable)).aestronglyMeasurable
          (hpt_ν.mono fun x hx ↦ (Real.norm_of_nonneg Real.posLog_nonneg).trans_le hx)
      have hkl_le := (densityKL_le_ofReal_integral_posLog hν_prob hh₀_prob
        (ae_of_all _ (pos_of_mem_gmmClass hh₀_mem)) hposLog_ν).2
      refine (mul_le_mul_right hkl_le _).trans ?_
      rw [← ENNReal.ofReal_mul hp_pos.le]; refine ENNReal.ofReal_le_ofReal ?_
      have hint_mono := mul_le_mul_of_nonneg_left
        (integral_mono_ae hposLog_ν hφ_int_ν hpt_ν) hp_pos.le
      have hint_eq : p_tail L₀ * ∫ x, φ x ∂densityMeasure (ν L₀) =
          ∫ x in B L₀, φ x ∂densityMeasure f := by
        rw [integral_densityMeasure hν_prob.measurable hν_prob.nonneg, ← integral_const_mul,
          ← integral_indicator (hB_meas L₀),
          integral_densityMeasure hf_prob.measurable hf_prob.nonneg]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        by_cases hx : x ∈ B L₀
        · simp only [hx, indicator_of_mem, hν_eq, normalizedPieceDensity_apply, smul_eq_mul]
          dsimp [p_tail]; have hne := hp_pos.ne'; field_simp
        · simp [hx, hν_eq, normalizedPieceDensity_apply]
      rw [hint_eq, integral_add ((hposLog_int.fun_add hsq_int).fun_add
        (integrable_const _)).integrableOn (integrableOn_const (hs := measure_ne_top _ _)),
        integral_add (hposLog_int.fun_add hsq_int).integrableOn
          (integrableOn_const (hs := measure_ne_top _ _)),
        integral_add hposLog_int.integrableOn hsq_int.integrableOn,
        setIntegral_const, setIntegral_const, Measure.real_def, ← hp_tail_eq L₀,
        smul_eq_mul, smul_eq_mul] at hint_mono
      have hsqrt_le : p_tail L₀ * Real.log (1 / p_tail L₀) ≤ 2 * Real.sqrt (p_tail L₀) := by
        set u := Real.sqrt (p_tail L₀); have hu : 0 < u := Real.sqrt_pos.2 hp_pos
        have hpu : p_tail L₀ = u ^ 2 := (Real.sq_sqrt hp_pos.le).symm
        have hlu : Real.log (1 / p_tail L₀) ≤ 2 / u := by
          rw [hpu, one_div, ← inv_pow, Real.log_pow, Nat.cast_ofNat]
          have hsub := Real.log_le_sub_one_of_pos (inv_pos.2 hu)
          have h2u : 2 * u⁻¹ = 2 / u := by ring
          linarith
        refine (mul_le_mul_of_nonneg_left hlu hp_pos.le).trans_eq ?_
        change p_tail L₀ * (2 / u) = 2 * u
        rw [hpu]; have hne := hu.ne'; field_simp
      dsimp [T]; linarith
  let a : Option (Fin L₀) → ℝ := fun o ↦ o.elim (p_tail L₀) fun i ↦ p i
  let Q : Option (Fin L₀) → EuclideanSpace ℝ (Fin d) → ℝ := fun o ↦ o.elim (ν L₀) fun i ↦ q i
  let Gc : Option (Fin L₀) → EuclideanSpace ℝ (Fin d) → ℝ := fun o ↦ o.elim h₀ fun i ↦ g i
  have hdisj_ht : Disjoint (⋃ i : Fin L₀, Y i) (B L₀) := Set.disjoint_left.2 fun x hx1 hx2 ↦ by
    rcases mem_iUnion.1 hx1 with ⟨i, hxi⟩; rcases mem_iUnion₂.1 hx2 with ⟨ℓ, hℓ, hxℓ⟩
    exact (hY_disj (by omega : (i : ℕ) ≠ ℓ)).le_bot ⟨hxi, hxℓ⟩
  have hunion_ht : (⋃ i : Fin L₀, Y i) ∪ B L₀ = posSupport f := by
    rw [← hY_union]; ext x; simp only [mem_union, mem_iUnion, B]; constructor
    · rintro (⟨i, hxi⟩ | ⟨ℓ, -, hxℓ⟩); exacts [⟨i, hxi⟩, ⟨ℓ, hxℓ⟩]
    · rintro ⟨ℓ, hxℓ⟩; by_cases hlt : ℓ < L₀
      · exact Or.inl ⟨⟨ℓ, hlt⟩, hxℓ⟩
      · exact Or.inr ⟨ℓ, not_lt.1 hlt, hxℓ⟩
  have ha_nn : ∀ o ∈ (Finset.univ : Finset (Option (Fin L₀))), 0 ≤ a o := by
    rintro (_ | i) _ <;> simp [a, p, p_tail, pieceMass_nonneg hf_prob (hB_meas L₀),
      pieceMass_nonneg hf_prob (hY_meas _)]
  have ha_sum : ∑ o : Option (Fin L₀), a o = 1 := by
    rw [Fintype.sum_option, add_comm]
    have hhead : ∑ i : Fin L₀, p i = ∫ x in ⋃ i : Fin L₀, Y i, f x := by
      simpa [p, pieceMass_def] using (integral_biUnion_finset (Finset.univ : Finset (Fin L₀))
        (fun i _ ↦ hY_meas i) (fun i _ j _ hij ↦ hY_disj (Fin.val_ne_of_ne hij))
        (fun i _ ↦ hf_prob.integrable.integrableOn)).symm
    rw [show (∑ i : Fin L₀, a (some i)) = ∑ i : Fin L₀, p i from rfl, hhead,
      show a none = ∫ x in B L₀, f x from rfl,
      ← setIntegral_union hdisj_ht (hB_meas L₀) hf_prob.integrable.integrableOn
        hf_prob.integrable.integrableOn, hunion_ht,
      ← integral_indicator hf_prob.measurableSet_posSupport,
      indicator_posSupport_eq_self hf_prob, hf_prob.integral_eq_one]
  have hQ_prob : ∀ o ∈ (Finset.univ : Finset (Option (Fin L₀))), IsProbDensity (Q o) := by
    rintro (_ | i) _
    · dsimp [Q, ν]; split_ifs with hp
      exacts [isProbDensity_normalizedPieceDensity hf_prob (hB_meas L₀) hp, hh₀_prob]
    · exact hq_prob i
  have hGc_mem : ∀ o ∈ (Finset.univ : Finset (Option (Fin L₀))), Gc o ∈ gmmClass d := by
    rintro (_ | i) _; exacts [hh₀_mem, hg_mem i]
  have hae_sum : (fun x ↦ ∑ o : Option (Fin L₀), a o * Q o x) =ᵐ[volume] f := by
    have h1 : ∀ᵐ x ∂volume, ∀ i : Fin L₀, p i * q i x = (Y i).indicator f x :=
      Filter.eventually_all.2 fun i ↦ hmul_ae (Y i) (hY_meas i)
    filter_upwards [h1, hmul_ae (B L₀) (hB_meas L₀)] with x hx_head hx_tail
    rw [Fintype.sum_option, add_comm]
    change (∑ i : Fin L₀, p i * q i x) + p_tail L₀ * ν L₀ x = f x
    rw [Finset.sum_congr rfl fun i _ ↦ hx_head i, hx_tail]
    by_cases hx_supp : x ∈ posSupport f
    · rcases hunion_ht.symm ▸ hx_supp with hxU | hxB
      · rcases mem_iUnion.1 hxU with ⟨i₀, hxi₀⟩
        have hnotB : x ∉ B L₀ := fun h ↦ hdisj_ht.le_bot ⟨hxU, h⟩
        rw [indicator_of_notMem hnotB, add_zero, Finset.sum_eq_single i₀
          (fun j _ hj ↦ indicator_of_notMem (f := f) fun hxj ↦
            (hY_disj (Fin.val_ne_of_ne hj.symm)).le_bot ⟨hxi₀, hxj⟩)
          (fun h ↦ (h (Finset.mem_univ i₀)).elim), indicator_of_mem hxi₀]
      · have hnotU : x ∉ ⋃ i : Fin L₀, Y i := fun h ↦ hdisj_ht.le_bot ⟨h, hxB⟩
        rw [indicator_of_mem hxB, Finset.sum_eq_zero fun i _ ↦
          indicator_of_notMem (f := f) fun hxi ↦ hnotU (mem_iUnion.2 ⟨i, hxi⟩), zero_add]
    · have hnot_all : x ∉ (⋃ i : Fin L₀, Y i) ∪ B L₀ := hunion_ht.symm ▸ hx_supp
      rw [Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (f := f) fun hxi ↦
        hnot_all (Or.inl (mem_iUnion.2 ⟨i, hxi⟩)),
        indicator_of_notMem (f := f) fun hxB ↦ hnot_all (Or.inr hxB), add_zero,
        le_antisymm (not_lt.1 (mem_posSupport_iff.not.1 hx_supp)) (hf_prob.nonneg x)]
  have hdm_eq : densityMeasure (fun x ↦ ∑ o : Option (Fin L₀), a o * Q o x) =
      densityMeasure f := by
    rw [densityMeasure_def, densityMeasure_def]
    exact withDensity_congr_ae (hae_sum.mono fun x hx ↦ congrArg ENNReal.ofReal hx)
  have hG_mem : (fun x ↦ ∑ o : Option (Fin L₀), a o * Gc o x) ∈ gmmClass d :=
    finset_sum_mem_gmmClass Finset.univ ha_nn ha_sum hGc_mem
  refine (biInf_le (fun g' ↦ densityKL f g') hG_mem).trans ?_
  rw [densityKL_def, ← hdm_eq, ← densityKL_def]
  refine (densityKL_finset_sum_le ha_nn ha_sum hQ_prob
    fun o ho ↦ isProbDensity_of_mem_gmmClass (hGc_mem o ho)).trans ?_
  rw [Fintype.sum_option, add_comm]
  have hgeom : ∑ i : Fin L₀, ε * (1 / 2 : ℝ) ^ (i.val + 2) ≤ ε / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ ε * (1 / 2 : ℝ) ^ (j + 2))]
    have hfactor : ∑ j ∈ Finset.range L₀, ε * (1 / 2 : ℝ) ^ (j + 2) =
        (ε / 4) * ∑ j ∈ Finset.range L₀, (1 / 2 : ℝ) ^ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfactor, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1),
      show ((1 / 2 : ℝ) ^ L₀ - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ L₀) by ring]
    have hp_nn : 0 ≤ (1 / 2 : ℝ) ^ L₀ := by positivity
    nlinarith
  have hsum_head : ∑ i : Fin L₀, ENNReal.ofReal (p i) * densityKL (q i) (g i) ≤
      ENNReal.ofReal (ε / 2) :=
    (Finset.sum_le_sum fun (i : Fin L₀) _ ↦ hg_bound i.val).trans
      ((ENNReal.ofReal_sum_of_nonneg fun (i : Fin L₀) _ ↦ by positivity).symm.trans_le
        (ENNReal.ofReal_le_ofReal hgeom))
  refine (add_le_add hsum_head (htail_kl.trans (ENNReal.ofReal_le_ofReal
    (le_of_lt hL₀)))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Papers.arxiv_2604_10899
