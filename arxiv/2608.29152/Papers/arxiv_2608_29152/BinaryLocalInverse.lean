module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Belomestny, "Uniform Statistical
   Convergence of Empirical Sinkhorn Potentials with Exponential and Polynomial Dependence on
   the Regularization Parameter", arXiv:2608.29152 (v1), https://arxiv.org/abs/2608.29152.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29152.BinaryModel
public import Papers.arxiv_2608_29152.PolynomialRate

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Explicit Binary Quotient Sinkhorn Linearization and Simultaneous Model Realizations

Explicit one-dimensional coordinate isometry for the quotient Banach space
`PotentialQuotient BinaryEndpoint`, closed-form Sinkhorn map representation and Fréchet derivative
with quadratic remainder on `BinaryEndpoint`, and simultaneous realizations of the polynomial
complexity, global contraction stability, and Fréchet local-inverse assumptions on a genuinely
nonseparable interaction cost, supporting Sections 4.1–4.3 and 6.1 of Denis Belomestny,
*Uniform Statistical Convergence of Empirical Sinkhorn Potentials with Exponential and Polynomial
Dependence on the Regularization Parameter* (`arXiv:2608.29152v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2608.29152».exists_joint_polyRate_witness`:
  simultaneous realization on `BinaryEndpoint` with nonseparable cost `binaryCost 1 (1 / 4)` and
  uniform marginals of `PolyComplexityAssumption`, `PolyStabilityAssumption`, empirical Schrödinger
  potentials, almost-sure admissibility, and the Theorem 4.4 smallness bound.
- `Papers.«arxiv-2608.29152».exists_joint_localInverse_witness`:
  simultaneous realization on the nontrivial quotient Banach space
  `PotentialQuotient BinaryEndpoint` with nonseparable cost `binaryCost 1 (1 / 4)` of
  `LocalInverseAssumptions`, localized `PolyComplexityAssumption`, and the Corollary 4.7 smallness
  bound.

## Source correspondence

- Theorem 4.4 (`thm:poly-main`), Assumptions 4.1–4.2 (`ass:poly-complexity`,
  `ass:poly-stability`), and Section 6.1 (`sec:minimax-lower-bound`):
  `exists_joint_polyRate_witness`.
- Proposition 4.6 (`prop:local-inverse`) and Corollary 4.7 (`cor:local-poly`):
  `exists_joint_localInverse_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2608_29152

/-! ### 1. Simplex Parametrization and Polynomial Complexity on `BinaryEndpoint` -/

section BinaryComplexity

private lemma binaryUnifSection_mem_simplex {c : BinaryEndpoint × BinaryEndpoint → ℝ}
    {ε : ℝ} (u : BinaryEndpoint → ℝ) (y : BinaryEndpoint) :
    0 ≤ normSectionX c ε binaryUnifMeasure u y binaryPos ∧
      normSectionX c ε binaryUnifMeasure u y binaryPos ≤ 2 ∧
      normSectionX c ε binaryUnifMeasure u y binaryNeg =
        2 - normSectionX c ε binaryUnifMeasure u y binaryPos := by
  have hμ_nn : ∀ x : BinaryEndpoint, 0 ≤ binaryUnifWeight x :=
    fun _ ↦ by simp
  set ap := Real.exp ((u binaryPos - c (binaryPos, y)) / ε)
  set an := Real.exp ((u binaryNeg - c (binaryNeg, y)) / ε)
  have hap : 0 < ap := Real.exp_pos _
  have han : 0 < an := Real.exp_pos _
  have hden : ∫ z, Real.exp ((u z - c (z, y)) / ε) ∂binaryUnifMeasure =
      1 / 2 * ap + 1 / 2 * an := by
    rw [binaryUnifMeasure_def, ProbabilityTheory.integral_finiteWeightMeasure hμ_nn, dotProduct,
      sum_binaryEndpoint]
    simp only [binaryUnifWeight_apply, ap, an]
  have hp_eq : normSectionX c ε binaryUnifMeasure u y binaryPos =
      ap / (1 / 2 * ap + 1 / 2 * an) := by
    rw [normSectionX_def, hden]
  have hn_eq : normSectionX c ε binaryUnifMeasure u y binaryNeg =
      an / (1 / 2 * ap + 1 / 2 * an) := by
    rw [normSectionX_def, hden]
  rw [hp_eq, hn_eq]
  have hden_pos : 0 < 1 / 2 * ap + 1 / 2 * an := by positivity
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ hden_pos]; linarith
  · field_simp; ring

private lemma binaryUnifSectionY_mem_simplex {c : BinaryEndpoint × BinaryEndpoint → ℝ}
    {ε : ℝ} (g : BinaryEndpoint → ℝ) (x : BinaryEndpoint) :
    0 ≤ normSectionY c ε binaryUnifMeasure g x binaryPos ∧
      normSectionY c ε binaryUnifMeasure g x binaryPos ≤ 2 ∧
      normSectionY c ε binaryUnifMeasure g x binaryNeg =
        2 - normSectionY c ε binaryUnifMeasure g x binaryPos := by
  have h1 := binaryUnifSection_mem_simplex (c := c ∘ Prod.swap) (ε := ε) g x
  simpa only [normSectionX_def, normSectionY_def, Function.comp_apply, Prod.swap_prod_mk] using h1

private def binarySimplexCurve (θ : Set.Icc (0 : ℝ) 2) : C(BinaryEndpoint, ℝ) :=
  ⟨fun x ↦ if x = binaryPos then θ.1 else 2 - θ.1, continuous_of_discreteTopology⟩

private lemma lipschitzWith_binarySimplexCurve :
    LipschitzWith 1 binarySimplexCurve := by
  refine LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, ContinuousMap.dist_le dist_nonneg]
  intro x
  rcases binaryEndpoint_eq_neg_or_pos x with rfl | rfl
  · simp only [binarySimplexCurve, ContinuousMap.coe_mk, binaryNeg_ne_binaryPos, ite_false,
      Real.dist_eq, Subtype.dist_eq]
    exact le_of_eq (by rw [show (2 - θ₁.1) - (2 - θ₂.1) = -(θ₁.1 - θ₂.1) by ring, abs_neg])
  · simp only [binarySimplexCurve, ContinuousMap.coe_mk, ite_true, Subtype.dist_eq]
    exact le_rfl

private lemma coveringNumber_Icc_zero_two_le {u : ℝ} (hu : 0 < u) :
    (Metric.coveringNumber (Real.toNNReal u) (Set.univ : Set (Set.Icc (0 : ℝ) 2)) : ℝ≥0∞) ≤
      ENNReal.ofReal ((1 + 2 / u) ^ (1 : ℝ)) := by
  let m : ℕ := Nat.floor (2 / u) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_r_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have h2u_lt_m : 2 / u < (m : ℝ) := by
    dsimp [m]
    push_cast
    exact Nat.lt_floor_add_one (2 / u)
  have hstep_le : 2 / (m : ℝ) ≤ u := by
    rw [div_lt_iff₀ hu] at h2u_lt_m
    rw [div_le_iff₀ hm_r_pos]
    linarith
  let grid : Fin m → Set.Icc (0 : ℝ) 2 := fun i ↦
    ⟨(2 * (i.1 : ℝ) + 1) / (m : ℝ), by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hm_r_pos]
      have hi : (i.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast i.2
      linarith⟩
  have his_cov : Metric.IsCover (Real.toNNReal u)
      (Set.univ : Set (Set.Icc (0 : ℝ) 2)) (Set.range grid) := by
    intro x _
    by_cases hx2 : x.1 = 2
    · refine ⟨grid ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩, Set.mem_range_self _, ?_⟩
      change edist x _ ≤ ENNReal.ofReal u
      rw [edist_dist, Subtype.dist_eq, Real.dist_eq, hx2]
      refine ENNReal.ofReal_le_ofReal ?_
      have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm_pos, Nat.cast_one]
      dsimp [grid]
      rw [hm1]
      have hdiff : |2 - (2 * ((m : ℝ) - 1) + 1) / (m : ℝ)| = 1 / (m : ℝ) := by
        have h : 2 - (2 * ((m : ℝ) - 1) + 1) / (m : ℝ) = 1 / (m : ℝ) := by
          field_simp; ring
        rw [h, abs_of_pos (by positivity)]
      rw [hdiff]
      linarith [show 1 / (m : ℝ) ≤ 2 / (m : ℝ) from
        div_le_div_of_nonneg_right one_le_two hm_r_pos.le]
    · have hx_lt2 : x.1 < 2 := lt_of_le_of_ne x.2.2 hx2
      let idx : ℕ := Nat.floor (x.1 * (m : ℝ) / 2)
      have hidx_lt : idx < m := by
        have hnn : 0 ≤ x.1 * (m : ℝ) / 2 := by have := x.2.1; positivity
        rw [Nat.floor_lt hnn]
        calc x.1 * (m : ℝ) / 2 < 2 * (m : ℝ) / 2 := by gcongr
          _ = (m : ℝ) := by ring
      refine ⟨grid ⟨idx, hidx_lt⟩, Set.mem_range_self _, ?_⟩
      change edist x _ ≤ ENNReal.ofReal u
      rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      have hnn : 0 ≤ x.1 * (m : ℝ) / 2 := by have := x.2.1; positivity
      have hfl_le : (idx : ℝ) ≤ x.1 * (m : ℝ) / 2 := Nat.floor_le hnn
      have hlt_fl : x.1 * (m : ℝ) / 2 < (idx : ℝ) + 1 := Nat.lt_floor_add_one _
      dsimp [grid]
      rw [abs_le]
      have hhalf_le : 1 / (m : ℝ) ≤ 2 / (m : ℝ) :=
        div_le_div_of_nonneg_right one_le_two hm_r_pos.le
      constructor
      · have hle1 : (2 * (idx : ℝ)) / (m : ℝ) ≤ x.1 :=
          (div_le_iff₀ hm_r_pos).mpr (by linarith)
        have hsp : (2 * (idx : ℝ) + 1) / (m : ℝ) =
            (2 * (idx : ℝ)) / (m : ℝ) + 1 / (m : ℝ) := add_div _ _ _
        linarith
      · have hle2 : x.1 ≤ (2 * ((idx : ℝ) + 1)) / (m : ℝ) :=
          (le_div_iff₀ hm_r_pos).mpr (by linarith)
        have hsp : (2 * ((idx : ℝ) + 1)) / (m : ℝ) =
            (2 * (idx : ℝ) + 1) / (m : ℝ) + 1 / (m : ℝ) := by field_simp; ring
        linarith
  have hcov_m : Metric.coveringNumber (Real.toNNReal u)
      (Set.univ : Set (Set.Icc (0 : ℝ) 2)) ≤ m := by
    refine (his_cov.coveringNumber_le_encard (Set.subset_univ _)).trans ?_
    have hrange_eq : Set.range grid = ((Finset.univ.image grid : Finset _) : Set _) := by
      ext z; simp
    rw [hrange_eq, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_fin m)
  have hm_le_r : (m : ℝ) ≤ 1 + 2 / u := by
    dsimp [m]
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ 2 / u by positivity)]
  calc (Metric.coveringNumber (Real.toNNReal u)
        (Set.univ : Set (Set.Icc (0 : ℝ) 2)) : ℝ≥0∞)
      ≤ ((m : ℕ) : ℕ∞).toENNReal := ENat.toENNReal_mono hcov_m
    _ = ENNReal.ofReal (m : ℝ) := by simp
    _ ≤ ENNReal.ofReal ((1 + 2 / u) ^ (1 : ℝ)) := by
        rw [Real.rpow_one]
        exact ENNReal.ofReal_le_ofReal hm_le_r

private lemma polyComplexityAssumption_binaryUnif (κ : ℝ)
    (U : Set (PotentialQuotient BinaryEndpoint)) :
    PolyComplexityAssumption binaryUnifMeasure binaryUnifMeasure
      (binaryCost 1 κ) (continuous_binaryCost 1 κ) zero_lt_one U
      (12 * (1 + √(1 + Real.log 3))) 2 0 0 1 := by
  set hc := continuous_binaryCost 1 κ
  have hsubX : paramSectionClassX (binaryCost 1 κ) hc 1 binaryUnifMeasure U ⊆
      Set.range binarySimplexCurve := by
    intro h hh
    rw [mem_paramSectionClassX_iff] at hh
    rcases hh with ⟨u, y, _, rfl⟩
    obtain ⟨h0, h2, hneg⟩ := binaryUnifSection_mem_simplex (c := binaryCost 1 κ) (ε := 1) u y
    refine ⟨⟨normSectionX (binaryCost 1 κ) 1 binaryUnifMeasure u y binaryPos, h0, h2⟩, ?_⟩
    ext x
    rcases binaryEndpoint_eq_neg_or_pos x with rfl | rfl
    · simp [binarySimplexCurve, binaryNeg_ne_binaryPos, paramSectionX_def, hneg]
    · simp [binarySimplexCurve, paramSectionX_def]
  have hsubY : paramSectionClassY (binaryCost 1 κ) hc zero_lt_one
      binaryUnifMeasure binaryUnifMeasure U ⊆ Set.range binarySimplexCurve := by
    intro h hh
    rw [mem_paramSectionClassY_iff] at hh
    rcases hh with ⟨u, x, _, rfl⟩
    obtain ⟨h0, h2, hneg⟩ := binaryUnifSectionY_mem_simplex (c := binaryCost 1 κ) (ε := 1)
      (sinkhornOpX (binaryCost 1 κ) 1 binaryUnifMeasure u) x
    refine ⟨⟨normSectionY (binaryCost 1 κ) 1 binaryUnifMeasure
      (sinkhornOpX (binaryCost 1 κ) 1 binaryUnifMeasure u) x binaryPos, h0, h2⟩, ?_⟩
    ext y
    rcases binaryEndpoint_eq_neg_or_pos y with rfl | rfl
    · simp [binarySimplexCurve, binaryNeg_ne_binaryPos, paramSectionY_def, hneg]
    · simp [binarySimplexCurve, paramSectionY_def]
  have hcov_sub : ∀ (F : Set C(BinaryEndpoint, ℝ)), F ⊆ Set.range binarySimplexCurve →
      ∀ u : ℝ, 0 < u →
        Metric.coveringNumber (Real.toNNReal u) F ≤ ENNReal.ofReal ((1 + 4 / u) ^ (1 : ℝ)) := by
    intro F hF u hu
    have hu2 : 0 < u / 2 := half_pos hu
    have h2r : 2 * Real.toNNReal (u / 2) = Real.toNNReal u := by
      ext
      simp [Real.coe_toNNReal _ hu2.le, Real.coe_toNNReal _ hu.le]
      ring
    have h1 : Metric.coveringNumber (Real.toNNReal u) F ≤
        Metric.coveringNumber (Real.toNNReal (u / 2)) (Set.range binarySimplexCurve) := by
      rw [← h2r]
      exact (Metric.coveringNumber_two_mul_le_externalCoveringNumber _ F).trans
        ((Metric.externalCoveringNumber_mono_set hF).trans
          (Metric.externalCoveringNumber_le_coveringNumber _ _))
    have h2 : Metric.coveringNumber (Real.toNNReal (u / 2)) (Set.range binarySimplexCurve) ≤
        Metric.coveringNumber (Real.toNNReal (u / 2) / 1)
          (Set.univ : Set (Set.Icc (0 : ℝ) 2)) :=
      coveringNumber_range_le_of_lipschitzWith zero_lt_one lipschitzWith_binarySimplexCurve
        (Real.toNNReal (u / 2))
    rw [div_one] at h2
    have hdiv : 1 + 2 / (u / 2) = 1 + 4 / u := by field_simp; ring
    exact (ENat.toENNReal_mono (h1.trans h2)).trans
      ((coveringNumber_Icc_zero_two_le hu2).trans_eq (by rw [hdiv]))
  obtain ⟨hfinX, hintX, hdudX⟩ :=
    entropy_integral_poly_bound (B := 2) (M := 4) (d := 1) zero_lt_two (by norm_num) le_rfl
      (hcov_sub _ hsubX)
  obtain ⟨hfinY, hintY, hdudY⟩ :=
    entropy_integral_poly_bound (B := 2) (M := 4) (d := 1) zero_lt_two (by norm_num) le_rfl
      (hcov_sub _ hsubY)
  rw [polyComplexityAssumption_iff]
  simp only [neg_zero, Real.rpow_zero, mul_one, Real.sqrt_one]
  refine ⟨by positivity, zero_lt_two, le_rfl, le_rfl, le_rfl, ?_, ?_,
    hfinX, hintX, hfinY, hintY, ?_⟩
  · intro h hh x
    rcases hsubX hh with ⟨θ, rfl⟩
    rcases binaryEndpoint_eq_neg_or_pos x with rfl | rfl
    · simp only [binarySimplexCurve, ContinuousMap.coe_mk, binaryNeg_ne_binaryPos, ite_false]
      linarith [θ.2.1]
    · simp only [binarySimplexCurve, ContinuousMap.coe_mk, ite_true]
      exact θ.2.2
  · intro h hh y
    rcases hsubY hh with ⟨θ, rfl⟩
    rcases binaryEndpoint_eq_neg_or_pos y with rfl | rfl
    · simp only [binarySimplexCurve, ContinuousMap.coe_mk, binaryNeg_ne_binaryPos, ite_false]
      linarith [θ.2.1]
    · simp only [binarySimplexCurve, ContinuousMap.coe_mk, ite_true]
      exact θ.2.2
  · simp only [one_mul, show (4 : ℝ) / 2 = 2 by norm_num,
      show (1 : ℝ) + 2 = 3 by norm_num] at hdudX hdudY
    linarith

/-- Simultaneous realization of the hypotheses of `poly_rate_bound` on `BinaryEndpoint` with
genuinely nonseparable interaction cost `c = binaryCost 1 (1 / 4)`, uniform marginals, and
`U = Set.univ`: `PolyComplexityAssumption`, `PolyStabilityAssumption`, empirical Schrödinger
existence, almost-sure admissibility, and the localized smallness condition hold simultaneously.
-/
theorem exists_joint_polyRate_witness :
    let c := binaryCost 1 (1 / 4)
    let hc := continuous_binaryCost 1 (1 / 4)
    (¬ ∃ (a b : BinaryEndpoint → ℝ), ∀ x y, c (x, y) = a x + b y) ∧
    ∃ (A₀ E₀ K₀ : ℝ) (f : C(BinaryEndpoint, ℝ)) (n : ℕ)
      (fhat ghat : (Fin n → BinaryEndpoint) → (Fin n → BinaryEndpoint) → C(BinaryEndpoint, ℝ)),
      0 < n ∧
      PolyComplexityAssumption binaryUnifMeasure binaryUnifMeasure c hc zero_lt_one
        Set.univ A₀ E₀ 0 0 1 ∧
      PolyStabilityAssumption binaryUnifMeasure binaryUnifMeasure c hc zero_lt_one
        Set.univ f K₀ 0 ∧
      (∀ x y, IsSchrodingerPair c 1 (empiricalMeasure x) (empiricalMeasure y)
        (fhat x y) (ghat x y)) ∧
      (∀ᵐ q ∂((Measure.pi fun _ : Fin n ↦ binaryUnifMeasure).prod
          (Measure.pi fun _ : Fin n ↦ binaryUnifMeasure)),
        Submodule.Quotient.mk (p := constSubmodule BinaryEndpoint) (fhat q.1 q.2) ∈ Set.univ) ∧
      polyRateConst * (A₀ * (1 : ℝ) ^ (-(0 : ℝ)) * √(1 : ℝ) +
        E₀ * (1 : ℝ) ^ (-(0 : ℝ)) * √(Real.log (4 / (1 / 2 : ℝ)))) *
          (√(n : ℝ))⁻¹ ≤ 1 / 2 := by
  intro c hc
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, hab⟩
    have h11 := hab binaryPos binaryPos
    have h10 := hab binaryPos binaryNeg
    have h01 := hab binaryNeg binaryPos
    have h00 := hab binaryNeg binaryNeg
    simp only [c, binaryCost_apply, binarySign_pos, binarySign_neg] at h11 h10 h01 h00
    linarith
  · set A₀ : ℝ := 12 * (1 + √(1 + Real.log 3))
    set τ : ℝ := contractionFactor c 1
    have hτ_nn : 0 ≤ τ := contractionFactor_nonneg c zero_lt_one
    set lam₀ : ℝ := 1 - τ ^ 2
    have hlam₀_pos : 0 < lam₀ := one_sub_contractionFactor_sq_pos c 1
    have hpair0 : IsSchrodingerPair c 1 binaryUnifMeasure binaryUnifMeasure
        (binaryPotentialF 1 (1 / 4) 0) (binaryPotentialG 1 (1 / 4) 0) := by
      simpa only [binaryTiltedMeasure_zero] using
        isSchrodingerPair_binaryPotential zero_lt_one (1 / 4) (t := 0) (by norm_num)
    have hstab : PolyStabilityAssumption binaryUnifMeasure binaryUnifMeasure c hc zero_lt_one
        Set.univ (binaryPotentialF 1 (1 / 4) 0) lam₀⁻¹ 0 := by
      refine polyStabilityAssumption_of_contraction binaryUnifMeasure binaryUnifMeasure hc
        zero_lt_one hpair0 (Set.mem_univ _) hlam₀_pos le_rfl fun q₁ _ q₂ _ ↦ ?_
      obtain ⟨u₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      obtain ⟨u₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
      rw [quotSinkhornMap_mkQ, quotSinkhornMap_mkQ, dist_mkQ_eq_half_osc, dist_mkQ_eq_half_osc,
        Real.rpow_zero, mul_one]
      let gu₁ : C(BinaryEndpoint, ℝ) :=
        ⟨sinkhornOpX c 1 binaryUnifMeasure u₁, continuous_of_discreteTopology⟩
      let gu₂ : C(BinaryEndpoint, ℝ) :=
        ⟨sinkhornOpX c 1 binaryUnifMeasure u₂, continuous_of_discreteTopology⟩
      have hgu₁ : ∀ y, |sinkhornOpX c 1 binaryUnifMeasure u₁ y| ≤ ‖gu₁‖ := fun y ↦ by
        have h := ContinuousMap.norm_coe_le_norm gu₁ y
        rwa [Real.norm_eq_abs] at h
      have hgu₂ : ∀ y, |sinkhornOpX c 1 binaryUnifMeasure u₂ y| ≤ ‖gu₂‖ := fun y ↦ by
        have h := ContinuousMap.norm_coe_le_norm gu₂ y
        rwa [Real.norm_eq_abs] at h
      have h1 : osc (fun x ↦ sinkhornMapCont c hc zero_lt_one binaryUnifMeasure
            binaryUnifMeasure u₁ x -
          sinkhornMapCont c hc zero_lt_one binaryUnifMeasure binaryUnifMeasure u₂ x) ≤
          τ * osc (fun y ↦ sinkhornOpX c 1 binaryUnifMeasure u₁ y -
            sinkhornOpX c 1 binaryUnifMeasure u₂ y) := by
        simp only [sinkhornMapCont_apply, sinkhornMap_def]
        have hraw := osc_sinkhornOpY_sub_le_tanh binaryUnifMeasure hc zero_lt_one
          (measurable_of_countable _) (measurable_of_countable _) hgu₁ hgu₂
        rw [← contractionFactor_def] at hraw
        exact hraw
      have h2 : osc (fun y ↦ sinkhornOpX c 1 binaryUnifMeasure u₁ y -
            sinkhornOpX c 1 binaryUnifMeasure u₂ y) ≤
          τ * osc (fun x ↦ u₁ x - u₂ x) := by
        have hu₁_bd : ∀ x, |u₁ x| ≤ ‖u₁‖ := fun x ↦ by
          have h := ContinuousMap.norm_coe_le_norm u₁ x
          rwa [Real.norm_eq_abs] at h
        have hu₂_bd : ∀ x, |u₂ x| ≤ ‖u₂‖ := fun x ↦ by
          have h := ContinuousMap.norm_coe_le_norm u₂ x
          rwa [Real.norm_eq_abs] at h
        have hraw := osc_sinkhornOpX_sub_le_tanh binaryUnifMeasure hc zero_lt_one
          u₁.continuous.measurable u₂.continuous.measurable hu₁_bd hu₂_bd
        rw [← contractionFactor_def] at hraw
        exact hraw
      have hcomb : osc (⇑(sinkhornMapCont c hc zero_lt_one binaryUnifMeasure
          binaryUnifMeasure u₁) -
          ⇑(sinkhornMapCont c hc zero_lt_one binaryUnifMeasure binaryUnifMeasure u₂)) ≤
          τ ^ 2 * osc (⇑u₁ - ⇑u₂) := by
        calc osc (⇑(sinkhornMapCont c hc zero_lt_one binaryUnifMeasure binaryUnifMeasure u₁) -
              ⇑(sinkhornMapCont c hc zero_lt_one binaryUnifMeasure binaryUnifMeasure u₂))
            ≤ τ * (τ * osc (⇑u₁ - ⇑u₂)) := h1.trans (mul_le_mul_of_nonneg_left h2 hτ_nn)
          _ = τ ^ 2 * osc (⇑u₁ - ⇑u₂) := by ring
      change osc (⇑(sinkhornMapCont c hc zero_lt_one binaryUnifMeasure binaryUnifMeasure u₁) -
          ⇑(sinkhornMapCont c hc zero_lt_one binaryUnifMeasure binaryUnifMeasure u₂)) / 2 ≤
        (1 - lam₀) * (osc (⇑u₁ - ⇑u₂) / 2)
      dsimp [lam₀]
      linarith
    set M_num : ℝ := 2 * polyRateConst * (A₀ + 2 * √(Real.log 8))
    let n : ℕ := max 1 ⌈M_num ^ 2⌉₊
    have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hexists_emp : ∀ (x y : Fin n → BinaryEndpoint),
        ∃ fg : C(BinaryEndpoint, ℝ) × C(BinaryEndpoint, ℝ),
          IsSchrodingerPair c 1 (empiricalMeasure x) (empiricalMeasure y) fg.1 fg.2 := by
      intro x y
      have := isProbabilityMeasure_empiricalMeasure hn_pos x
      have := isProbabilityMeasure_empiricalMeasure hn_pos y
      obtain ⟨fh, gh, hp⟩ := exists_isSchrodingerPair (empiricalMeasure x) (empiricalMeasure y)
        hc zero_lt_one
      exact ⟨(fh, gh), hp⟩
    refine ⟨A₀, 2, lam₀⁻¹, binaryPotentialF 1 (1 / 4) 0, n,
      fun x y ↦ (Classical.choose (hexists_emp x y)).1,
      fun x y ↦ (Classical.choose (hexists_emp x y)).2,
      hn_pos, polyComplexityAssumption_binaryUnif (1 / 4) Set.univ, hstab,
      fun x y ↦ Classical.choose_spec (hexists_emp x y),
      ae_of_all _ fun _ ↦ Set.mem_univ _, ?_⟩
    simp only [neg_zero, Real.rpow_zero, mul_one, Real.sqrt_one,
      show (4 : ℝ) / (1 / 2) = 8 by norm_num]
    have hM_nn : 0 ≤ M_num := by
      dsimp [M_num, A₀]
      rw [polyRateConst_def, dudleyConst_def]
      positivity
    have hM_le_sqrt : M_num ≤ √(n : ℝ) := by
      have hceil : ⌈M_num ^ 2⌉₊ ≤ n := le_max_right 1 _
      have hsq : M_num ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq hM_nn] at h
    have hn_r_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
    rw [mul_inv_le_iff₀ hn_r_pos]
    have hlhs : polyRateConst * (A₀ + 2 * √(Real.log 8)) = (1 / 2) * M_num := by
      dsimp [M_num]; ring
    rw [hlhs]
    linarith

end BinaryComplexity

/-! ### 2. Explicit Quotient Linearization and Local-Inverse Realization -/

section BinaryLocalInverse

private def binarySignCont : C(BinaryEndpoint, ℝ) :=
  ⟨binarySign, continuous_binarySign⟩

private def binaryQuotCoordLinear : PotentialQuotient BinaryEndpoint →ₗ[ℝ] ℝ :=
  Submodule.liftQ (constSubmodule BinaryEndpoint)
    (((1 / 2 : ℝ) • ((ContinuousMap.evalCLM ℝ binaryPos).toLinearMap -
      (ContinuousMap.evalCLM ℝ binaryNeg).toLinearMap)))
    (by
      intro u hu
      rw [mem_constSubmodule_iff] at hu
      rcases hu with ⟨a, rfl⟩
      simp)

private lemma abs_binaryQuotCoordLinear (q : PotentialQuotient BinaryEndpoint) :
    |binaryQuotCoordLinear q| = ‖q‖ := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have h0 : (0 : PotentialQuotient BinaryEndpoint) =
      Submodule.Quotient.mk (p := constSubmodule BinaryEndpoint) 0 := rfl
  rw [← dist_zero_right, h0, dist_mkQ_binaryEndpoint_eq]
  simp only [binaryQuotCoordLinear, Submodule.liftQ_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, ContinuousLinearMap.coe_coe, ContinuousMap.evalCLM_apply,
    ContinuousMap.zero_apply, sub_zero, smul_eq_mul]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring

private def binaryQuotCoordCLM : PotentialQuotient BinaryEndpoint →L[ℝ] ℝ :=
  binaryQuotCoordLinear.mkContinuous 1 fun q ↦ by
    rw [one_mul, Real.norm_eq_abs, abs_binaryQuotCoordLinear]

private def binarySignLiftCLM : ℝ →L[ℝ] PotentialQuotient BinaryEndpoint :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
    (Submodule.Quotient.mk (p := constSubmodule BinaryEndpoint) binarySignCont)

private lemma norm_binarySignLiftCLM (t : ℝ) : ‖binarySignLiftCLM t‖ = |t| := by
  rw [← abs_binaryQuotCoordLinear]
  have heq : binaryQuotCoordLinear (binarySignLiftCLM t) = t := by
    simp [binarySignLiftCLM, binaryQuotCoordLinear, binarySignCont]
    ring
  rw [heq]

private lemma binarySignLift_coord (q : PotentialQuotient BinaryEndpoint) :
    binarySignLiftCLM (binaryQuotCoordCLM q) = q := by
  apply norm_sub_eq_zero_iff.mp
  rw [← abs_binaryQuotCoordLinear, map_sub]
  have heq : binaryQuotCoordLinear (binarySignLiftCLM (binaryQuotCoordCLM q)) =
      binaryQuotCoordLinear q := by
    simp [binarySignLiftCLM, binaryQuotCoordCLM, binaryQuotCoordLinear, binarySignCont]
    ring
  rw [heq, sub_self, abs_zero]

private def binaryStepCoord (κ t : ℝ) : ℝ :=
  -(Real.log (Real.cosh (t + κ)) - Real.log (Real.cosh (t - κ))) / 2

private lemma quotSinkhornMap_binary_eq (κ : ℝ) (q : PotentialQuotient BinaryEndpoint) :
    quotSinkhornMap (binaryCost 1 κ) (continuous_binaryCost 1 κ) zero_lt_one
      binaryUnifMeasure binaryUnifMeasure q =
      binarySignLiftCLM (binaryStepCoord κ (binaryStepCoord κ (binaryQuotCoordCLM q))) := by
  set t := binaryQuotCoordCLM q
  have hq : q =
      Submodule.Quotient.mk (p := constSubmodule BinaryEndpoint) (t • binarySignCont) := by
    conv_lhs => rw [← binarySignLift_coord q]
    simp [binarySignLiftCLM, t, Submodule.Quotient.mk_smul]
  rw [hq, quotSinkhornMap_mkQ]
  have hμ_nn : ∀ x : BinaryEndpoint, 0 ≤ binaryUnifWeight x :=
    fun _ ↦ by simp
  have hopX_val : ∀ (s : ℝ) (y : BinaryEndpoint),
      sinkhornOpX (binaryCost 1 κ) 1 binaryUnifMeasure (⇑(s • binarySignCont)) y =
        if y = binaryPos then -Real.log (Real.cosh (s + κ))
        else -Real.log (Real.cosh (s - κ)) := by
    intro s y
    rw [sinkhornOpX_def, binaryUnifMeasure_def,
      ProbabilityTheory.integral_finiteWeightMeasure hμ_nn, dotProduct, sum_binaryEndpoint]
    simp only [binaryUnifWeight_apply, ContinuousMap.smul_apply, binarySignCont,
      ContinuousMap.coe_mk, smul_eq_mul, binaryCost_apply, binarySign_pos, binarySign_neg]
    rcases binaryEndpoint_eq_neg_or_pos y with rfl | rfl
    · simp only [binaryNeg_ne_binaryPos, ite_false, binarySign_neg]
      have hcosh : 1 / 2 * Real.exp ((s * 1 - -1 * κ * 1 * -1) / 1) +
          1 / 2 * Real.exp ((s * -1 - -1 * κ * -1 * -1) / 1) = Real.cosh (s - κ) := by
        rw [Real.cosh_eq, show (s * 1 - -1 * κ * 1 * -1) / 1 = s - κ by ring,
          show (s * -1 - -1 * κ * -1 * -1) / 1 = -(s - κ) by ring]
        ring
      rw [hcosh]; ring
    · simp only [ite_true, binarySign_pos]
      have hcosh : 1 / 2 * Real.exp ((s * 1 - -1 * κ * 1 * 1) / 1) +
          1 / 2 * Real.exp ((s * -1 - -1 * κ * -1 * 1) / 1) = Real.cosh (s + κ) := by
        rw [Real.cosh_eq, show (s * 1 - -1 * κ * 1 * 1) / 1 = s + κ by ring,
          show (s * -1 - -1 * κ * -1 * 1) / 1 = -(s + κ) by ring]
        ring
      rw [hcosh]; ring
  set s₁ := binaryStepCoord κ t
  set m₁ := -(Real.log (Real.cosh (t + κ)) + Real.log (Real.cosh (t - κ))) / 2
  have hopX_decomp : sinkhornOpX (binaryCost 1 κ) 1 binaryUnifMeasure (⇑(t • binarySignCont)) =
      fun y ↦ s₁ * binarySign y + m₁ := by
    ext y
    rw [hopX_val t y]
    rcases binaryEndpoint_eq_neg_or_pos y with rfl | rfl
    · simp only [binaryNeg_ne_binaryPos, ite_false, binarySign_neg, s₁, m₁, binaryStepCoord]
      ring
    · simp only [ite_true, binarySign_pos, s₁, m₁, binaryStepCoord]
      ring
  have hopY_val : ∀ (x : BinaryEndpoint),
      sinkhornMapCont (binaryCost 1 κ) (continuous_binaryCost 1 κ) zero_lt_one
        binaryUnifMeasure binaryUnifMeasure (t • binarySignCont) x =
        (if x = binaryPos then -Real.log (Real.cosh (s₁ + κ))
        else -Real.log (Real.cosh (s₁ - κ))) - m₁ := by
    intro x
    rw [sinkhornMapCont_apply, sinkhornMap_def, hopX_decomp,
      sinkhornOpY_add_const binaryUnifMeasure (binaryCost 1 κ) zero_lt_one x
        (Integrable.of_finite) m₁,
      sinkhornOpY_def, binaryUnifMeasure_def,
      ProbabilityTheory.integral_finiteWeightMeasure hμ_nn, dotProduct, sum_binaryEndpoint]
    simp only [binaryUnifWeight_apply, binaryCost_apply, binarySign_pos, binarySign_neg]
    rcases binaryEndpoint_eq_neg_or_pos x with rfl | rfl
    · simp only [binaryNeg_ne_binaryPos, ite_false, binarySign_neg]
      have hcosh : 1 / 2 * Real.exp ((s₁ * 1 - -1 * κ * -1 * 1) / 1) +
          1 / 2 * Real.exp ((s₁ * -1 - -1 * κ * -1 * -1) / 1) = Real.cosh (s₁ - κ) := by
        rw [Real.cosh_eq, show (s₁ * 1 - -1 * κ * -1 * 1) / 1 = s₁ - κ by ring,
          show (s₁ * -1 - -1 * κ * -1 * -1) / 1 = -(s₁ - κ) by ring]
        ring
      rw [hcosh]; ring
    · simp only [ite_true, binarySign_pos]
      have hcosh : 1 / 2 * Real.exp ((s₁ * 1 - -1 * κ * 1 * 1) / 1) +
          1 / 2 * Real.exp ((s₁ * -1 - -1 * κ * 1 * -1) / 1) = Real.cosh (s₁ + κ) := by
        rw [Real.cosh_eq, show (s₁ * 1 - -1 * κ * 1 * 1) / 1 = s₁ + κ by ring,
          show (s₁ * -1 - -1 * κ * 1 * -1) / 1 = -(s₁ + κ) by ring]
        ring
      rw [hcosh]; ring
  apply dist_eq_zero.mp
  change dist (Submodule.Quotient.mk (p := constSubmodule BinaryEndpoint) _)
    (Submodule.Quotient.mk (p := constSubmodule BinaryEndpoint)
      (binaryStepCoord κ s₁ • binarySignCont)) = 0
  rw [dist_mkQ_binaryEndpoint_eq, hopY_val binaryPos, hopY_val binaryNeg]
  simp only [ite_true, binaryNeg_ne_binaryPos, ite_false, ContinuousMap.smul_apply,
    binarySignCont, ContinuousMap.coe_mk, binarySign_pos, binarySign_neg, smul_eq_mul,
    binaryStepCoord]
  have hzero : -Real.log (Real.cosh (s₁ + κ)) - m₁ - (-Real.log (Real.cosh (s₁ - κ)) - m₁) -
      (-(Real.log (Real.cosh (s₁ + κ)) - Real.log (Real.cosh (s₁ - κ))) / 2 * 1 -
        -(Real.log (Real.cosh (s₁ + κ)) - Real.log (Real.cosh (s₁ - κ))) / 2 * -1) = 0 := by ring
  rw [hzero, abs_zero, zero_div]

private lemma binaryStepCoord_quad_rem (κ t : ℝ) :
    |binaryStepCoord κ t| ≤ |t| ∧
      |binaryStepCoord κ t - (-Real.tanh κ) * t| ≤ t ^ 2 := by
  let f' : ℝ → ℝ := fun u ↦ -(Real.tanh (u + κ) - Real.tanh (u - κ)) / 2
  have hf_deriv : ∀ u : ℝ, HasDerivAt (binaryStepCoord κ) (f' u) u := by
    intro u
    have hc1 : HasDerivAt (fun z ↦ Real.cosh (z + κ)) (Real.sinh (u + κ) * 1) u :=
      ((hasDerivAt_id u).add_const κ).cosh
    rw [mul_one] at hc1
    have hc2 : HasDerivAt (fun z ↦ Real.cosh (z - κ)) (Real.sinh (u - κ) * 1) u :=
      ((hasDerivAt_id u).sub_const κ).cosh
    rw [mul_one] at hc2
    have hl1 : HasDerivAt (fun z ↦ Real.log (Real.cosh (z + κ))) (Real.tanh (u + κ)) u := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact hc1.log (Real.cosh_pos _).ne'
    have hl2 : HasDerivAt (fun z ↦ Real.log (Real.cosh (z - κ))) (Real.tanh (u - κ)) u := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact hc2.log (Real.cosh_pos _).ne'
    exact ((hl1.sub hl2).neg).div_const 2
  have hf0 : binaryStepCoord κ 0 = 0 := by
    simp [binaryStepCoord, Real.cosh_neg]
  have hf'_bound : ∀ u : ℝ, ‖f' u‖ ≤ 1 := by
    intro u
    rw [Real.norm_eq_abs]
    have h1 : |Real.tanh (u + κ)| ≤ 1 := (abs_lt.mpr (Real.abs_tanh_lt_one _ |> abs_lt.mp)).le
    have h2 : |Real.tanh (u - κ)| ≤ 1 := (abs_lt.mpr (Real.abs_tanh_lt_one _ |> abs_lt.mp)).le
    dsimp [f']
    rw [abs_div, abs_neg, show |(2 : ℝ)| = 2 by norm_num]
    linarith [abs_sub (Real.tanh (u + κ)) (Real.tanh (u - κ))]
  have hstep_lip : |binaryStepCoord κ t| ≤ |t| := by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Set.univ) (fun u _ ↦ (hf_deriv u).hasDerivWithinAt) (fun u _ ↦ hf'_bound u)
      convex_univ (Set.mem_univ 0) (Set.mem_univ t)
    simpa [hf0, Real.norm_eq_abs] using hmvt
  let f'' : ℝ → ℝ := fun u ↦ -(1 / Real.cosh (u + κ) ^ 2 - 1 / Real.cosh (u - κ) ^ 2) / 2
  have hf'_deriv : ∀ u : ℝ, HasDerivAt f' (f'' u) u := by
    intro u
    have hf1 : HasDerivAt (fun z : ℝ ↦ z + κ) 1 u := (hasDerivAt_id u).add_const κ
    have ht1 : HasDerivAt (fun z ↦ Real.tanh (z + κ)) ((1 / Real.cosh (u + κ) ^ 2) * 1) u :=
      HasDerivAt.comp (𝕜 := ℝ) (h₂ := Real.tanh) u (Real.hasDerivAt_tanh (u + κ)) hf1
    rw [mul_one] at ht1
    have hf2 : HasDerivAt (fun z : ℝ ↦ z - κ) 1 u := (hasDerivAt_id u).sub_const κ
    have ht2 : HasDerivAt (fun z ↦ Real.tanh (z - κ)) ((1 / Real.cosh (u - κ) ^ 2) * 1) u :=
      HasDerivAt.comp (𝕜 := ℝ) (h₂ := Real.tanh) u (Real.hasDerivAt_tanh (u - κ)) hf2
    rw [mul_one] at ht2
    exact ((ht1.sub ht2).neg).div_const 2
  have hf''_bound : ∀ u : ℝ, ‖f'' u‖ ≤ 1 := by
    intro u
    rw [Real.norm_eq_abs]
    have hc_sq : ∀ z : ℝ, 0 ≤ 1 / Real.cosh z ^ 2 ∧ 1 / Real.cosh z ^ 2 ≤ 1 := fun z ↦ by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by positivity)]
      nlinarith [Real.one_le_cosh z]
    obtain ⟨h1a, h1b⟩ := hc_sq (u + κ)
    obtain ⟨h2a, h2b⟩ := hc_sq (u - κ)
    dsimp [f'']
    rw [abs_div, abs_neg, show |(2 : ℝ)| = 2 by norm_num, div_le_iff₀ zero_lt_two, abs_le]
    constructor <;> linarith
  have hf'0 : f' 0 = -Real.tanh κ := by
    dsimp [f']
    rw [zero_add, zero_sub, Real.tanh_neg]
    ring
  have hf'_diff : ∀ u : ℝ, |f' u - (-Real.tanh κ)| ≤ |u| := by
    intro u
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Set.univ) (fun z _ ↦ (hf'_deriv z).hasDerivWithinAt) (fun z _ ↦ hf''_bound z)
      convex_univ (Set.mem_univ 0) (Set.mem_univ u)
    simpa [hf'0, Real.norm_eq_abs] using hmvt
  let rem : ℝ → ℝ := fun u ↦ binaryStepCoord κ u - (-Real.tanh κ) * u
  have hrem_deriv : ∀ u : ℝ, HasDerivAt rem (f' u - (-Real.tanh κ)) u := by
    intro u
    have hlin : HasDerivAt (fun z ↦ (-Real.tanh κ) * z) ((-Real.tanh κ) * 1) u :=
      (hasDerivAt_id u).const_mul (-Real.tanh κ)
    rw [mul_one] at hlin
    exact (hf_deriv u).sub hlin
  have hrem_mvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.Icc (-|t|) |t|)
    (fun u _ ↦ (hrem_deriv u).hasDerivWithinAt)
    (C := |t|)
    (fun u hu ↦ by
      rw [Real.norm_eq_abs]
      exact (hf'_diff u).trans (abs_le.mpr hu))
    (convex_Icc _ _)
    ⟨neg_nonpos.mpr (abs_nonneg t), abs_nonneg t⟩
    ⟨neg_abs_le t, le_abs_self t⟩
  have hrem0 : rem 0 = 0 := by simp [rem, hf0]
  rw [hrem0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, ← sq, sq_abs] at hrem_mvt
  exact ⟨hstep_lip, hrem_mvt⟩

/-- Simultaneous realization of the hypotheses of `local_poly_rate_bound` on the nontrivial
quotient Banach space `PotentialQuotient BinaryEndpoint` with genuinely nonseparable interaction
cost `c = binaryCost 1 (1 / 4)`: `LocalInverseAssumptions`, `PolyComplexityAssumption` on the
localized closed ball, and the smallness condition hold simultaneously. -/
theorem exists_joint_localInverse_witness :
    Nontrivial (PotentialQuotient BinaryEndpoint) ∧
    ∃ (f g : C(BinaryEndpoint, ℝ))
      (L : PotentialQuotient BinaryEndpoint ≃L[ℝ] PotentialQuotient BinaryEndpoint)
      (K₀ M₀ ρ₀ A₀ E₀ : ℝ) (n : ℕ),
      0 < n ∧
      IsSchrodingerPair (binaryCost 1 (1 / 4)) 1 binaryUnifMeasure binaryUnifMeasure f g ∧
      LocalInverseAssumptions binaryUnifMeasure binaryUnifMeasure
        (binaryCost 1 (1 / 4)) (continuous_binaryCost 1 (1 / 4)) zero_lt_one
        f L K₀ M₀ ρ₀ 0 0 ∧
      PolyComplexityAssumption binaryUnifMeasure binaryUnifMeasure
        (binaryCost 1 (1 / 4)) (continuous_binaryCost 1 (1 / 4)) zero_lt_one
        (Metric.closedBall
          (Submodule.Quotient.mk (p := constSubmodule BinaryEndpoint) f)
          (min ρ₀ ((1 : ℝ) ^ ((0 : ℝ) + 0) / (2 * K₀ * M₀))))
        A₀ E₀ 0 0 1 ∧
      polyRateConst * (A₀ * (1 : ℝ) ^ (-(0 : ℝ)) * √(1 : ℝ) +
        E₀ * (1 : ℝ) ^ (-(0 : ℝ)) * √(Real.log (4 / (1 / 2 : ℝ)))) *
          (√(n : ℝ))⁻¹ ≤ 1 / 2 := by
  have hnt : Nontrivial (PotentialQuotient BinaryEndpoint) := by
    refine ⟨⟨0, binarySignLiftCLM 1, fun h ↦ ?_⟩⟩
    have hn := congrArg norm h
    rw [norm_zero, norm_binarySignLiftCLM, abs_one] at hn
    exact zero_ne_one hn
  refine ⟨hnt, ?_⟩
  set κ : ℝ := 1 / 4
  set c := binaryCost 1 κ
  set hc := continuous_binaryCost 1 κ
  set τ : ℝ := Real.tanh κ
  have hτ_abs : |τ| < 1 := Real.abs_tanh_lt_one κ
  have h1mτ2_pos : 0 < 1 - τ ^ 2 := by
    have : τ ^ 2 < 1 := by
      have hbd := abs_lt.mp hτ_abs
      nlinarith
    linarith
  let u_scale : ℝˣ := Units.mk0 (1 - τ ^ 2) h1mτ2_pos.ne'
  let L : PotentialQuotient BinaryEndpoint ≃L[ℝ] PotentialQuotient BinaryEndpoint :=
    u_scale • ContinuousLinearEquiv.refl ℝ (PotentialQuotient BinaryEndpoint)
  have hpair0 : IsSchrodingerPair c 1 binaryUnifMeasure binaryUnifMeasure
      (binaryPotentialF 1 κ 0) (binaryPotentialG 1 κ 0) := by
    simpa only [binaryTiltedMeasure_zero] using
      isSchrodingerPair_binaryPotential zero_lt_one κ (t := 0) (by norm_num)
  have hf0_mk : Submodule.Quotient.mk (p := constSubmodule BinaryEndpoint)
      (binaryPotentialF 1 κ 0) = 0 := by
    have h0 : (0 : PotentialQuotient BinaryEndpoint) =
        Submodule.Quotient.mk (p := constSubmodule BinaryEndpoint) 0 := rfl
    rw [h0]
    apply dist_eq_zero.mp
    rw [dist_mkQ_binaryEndpoint_eq, binaryPotentialF_pos, binaryPotentialF_neg]
    have hphi0 : binaryPhi κ 0 = 0 := by simp [binaryPhi_def]
    simp [hphi0]
  have hrem_all : ∀ h : PotentialQuotient BinaryEndpoint,
      ‖quotResidualMap c hc zero_lt_one binaryUnifMeasure binaryUnifMeasure
          (Submodule.Quotient.mk (p := constSubmodule BinaryEndpoint)
            (binaryPotentialF 1 κ 0) + h) - L h‖ ≤ 2 * ‖h‖ ^ 2 := by
    intro h
    rw [hf0_mk, zero_add, quotResidualMap_def, quotSinkhornMap_binary_eq]
    have hL_apply : L h = (1 - τ ^ 2) • h := rfl
    rw [hL_apply]
    set t := binaryQuotCoordCLM h
    have ht_norm : |t| = ‖h‖ := abs_binaryQuotCoordLinear h
    have hh_eq : h = binarySignLiftCLM t := (binarySignLift_coord h).symm
    have hdiff_eq : h - binarySignLiftCLM (binaryStepCoord κ (binaryStepCoord κ t)) -
        (1 - τ ^ 2) • h =
        binarySignLiftCLM (τ ^ 2 * t - binaryStepCoord κ (binaryStepCoord κ t)) := by
      conv_lhs => rw [hh_eq]
      rw [← map_smul, ← map_sub, ← map_sub]
      congr 1
      simp [smul_eq_mul]
      ring
    rw [hdiff_eq, norm_binarySignLiftCLM]
    obtain ⟨h1_lip, h1_rem⟩ := binaryStepCoord_quad_rem κ t
    obtain ⟨_, h2_rem⟩ := binaryStepCoord_quad_rem κ (binaryStepCoord κ t)
    have hsplit : τ ^ 2 * t - binaryStepCoord κ (binaryStepCoord κ t) =
        -(binaryStepCoord κ (binaryStepCoord κ t) - (-τ) * binaryStepCoord κ t) -
          (-τ) * (binaryStepCoord κ t - (-τ) * t) := by
      ring
    rw [hsplit]
    have htri : |-(binaryStepCoord κ (binaryStepCoord κ t) - (-τ) * binaryStepCoord κ t) -
          (-τ) * (binaryStepCoord κ t - (-τ) * t)| ≤
        |binaryStepCoord κ (binaryStepCoord κ t) - (-τ) * binaryStepCoord κ t| +
          |τ| * |binaryStepCoord κ t - (-τ) * t| := by
      calc |-(binaryStepCoord κ (binaryStepCoord κ t) - (-τ) * binaryStepCoord κ t) -
            (-τ) * (binaryStepCoord κ t - (-τ) * t)|
          ≤ |-(binaryStepCoord κ (binaryStepCoord κ t) - (-τ) * binaryStepCoord κ t)| +
              |(-τ) * (binaryStepCoord κ t - (-τ) * t)| := abs_sub _ _
        _ = |binaryStepCoord κ (binaryStepCoord κ t) - (-τ) * binaryStepCoord κ t| +
              |τ| * |binaryStepCoord κ t - (-τ) * t| := by rw [abs_neg, abs_mul, abs_neg]
    have hsq_lip : binaryStepCoord κ t ^ 2 ≤ t ^ 2 := by
      nlinarith [abs_nonneg (binaryStepCoord κ t), abs_nonneg t,
        sq_abs (binaryStepCoord κ t), sq_abs t, h1_lip]
    have hprod_rem : |τ| * |binaryStepCoord κ t - (-τ) * t| ≤ t ^ 2 := by
      calc |τ| * |binaryStepCoord κ t - (-τ) * t|
          ≤ 1 * t ^ 2 := mul_le_mul hτ_abs.le h1_rem (abs_nonneg _) zero_le_one
        _ = t ^ 2 := one_mul _
    have ht_sq : t ^ 2 = ‖h‖ ^ 2 := by rw [← sq_abs, ht_norm]
    linarith [h2_rem]
  have hfderiv : HasFDerivAt
      (quotResidualMap c hc zero_lt_one binaryUnifMeasure binaryUnifMeasure)
      (L : PotentialQuotient BinaryEndpoint →L[ℝ] PotentialQuotient BinaryEndpoint)
      (Submodule.Quotient.mk (p := constSubmodule BinaryEndpoint)
        (binaryPotentialF 1 κ 0)) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hG0 : quotResidualMap c hc zero_lt_one binaryUnifMeasure binaryUnifMeasure
        (Submodule.Quotient.mk (p := constSubmodule BinaryEndpoint)
          (binaryPotentialF 1 κ 0)) = 0 :=
      (quotSinkhornMap_fixed_of_isSchrodingerPair c hc zero_lt_one
        binaryUnifMeasure binaryUnifMeasure hpair0).2
    rw [Asymptotics.isLittleO_iff]
    intro ε' hε'
    rw [Metric.eventually_nhds_iff]
    refine ⟨ε' / 2, by positivity, fun h hh ↦ ?_⟩
    rw [dist_zero_right] at hh
    rw [hG0, sub_zero]
    calc ‖quotResidualMap c hc zero_lt_one binaryUnifMeasure binaryUnifMeasure
          (Submodule.Quotient.mk (p := constSubmodule BinaryEndpoint)
            (binaryPotentialF 1 κ 0) + h) - L h‖
        ≤ 2 * ‖h‖ ^ 2 := hrem_all h
      _ = (2 * ‖h‖) * ‖h‖ := by ring
      _ ≤ ε' * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
  have hsymm_norm : ‖(L.symm : PotentialQuotient BinaryEndpoint →L[ℝ]
      PotentialQuotient BinaryEndpoint)‖ ≤ (1 - τ ^ 2)⁻¹ * (1 : ℝ) ^ (-(0 : ℝ)) := by
    rw [neg_zero, Real.rpow_zero, mul_one]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q ↦ ?_
    have hsymm_apply : (L.symm : PotentialQuotient BinaryEndpoint →L[ℝ]
        PotentialQuotient BinaryEndpoint) q = (1 - τ ^ 2)⁻¹ • q := by
      apply L.injective
      have h1 : L (L.symm q) = q := L.apply_symm_apply q
      have h2 : L ((1 - τ ^ 2)⁻¹ • q) = (1 - τ ^ 2) • ((1 - τ ^ 2)⁻¹ • q) := rfl
      rw [ContinuousLinearEquiv.coe_coe, h1, h2, smul_smul, mul_inv_cancel₀ h1mτ2_pos.ne', one_smul]
    rw [hsymm_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1mτ2_pos.le)]
  have hinv : LocalInverseAssumptions binaryUnifMeasure binaryUnifMeasure c hc zero_lt_one
      (binaryPotentialF 1 κ 0) L (1 - τ ^ 2)⁻¹ 2 1 0 0 := by
    rw [localInverseAssumptions_iff]
    refine ⟨inv_pos.mpr h1mτ2_pos, zero_lt_two, zero_le_one, le_rfl, le_rfl,
      hfderiv, hsymm_norm, fun h _ ↦ ?_⟩
    simpa only [neg_zero, Real.rpow_zero, mul_one] using hrem_all h
  set A₀ : ℝ := 12 * (1 + √(1 + Real.log 3))
  set M_num : ℝ := 2 * polyRateConst * (A₀ + 2 * √(Real.log 8))
  let n : ℕ := max 1 ⌈M_num ^ 2⌉₊
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨binaryPotentialF 1 κ 0, binaryPotentialG 1 κ 0, L, (1 - τ ^ 2)⁻¹, 2, 1, A₀, 2, n,
    hn_pos, hpair0, hinv, polyComplexityAssumption_binaryUnif κ _, ?_⟩
  simp only [neg_zero, Real.rpow_zero, mul_one, Real.sqrt_one,
    show (4 : ℝ) / (1 / 2) = 8 by norm_num]
  have hM_nn : 0 ≤ M_num := by
    dsimp [M_num, A₀]
    rw [polyRateConst_def, dudleyConst_def]
    positivity
  have hM_le_sqrt : M_num ≤ √(n : ℝ) := by
    have hceil : ⌈M_num ^ 2⌉₊ ≤ n := le_max_right 1 _
    have hsq : M_num ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hM_nn] at h
  have hn_r_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  rw [mul_inv_le_iff₀ hn_r_pos]
  have hlhs : polyRateConst * (A₀ + 2 * √(Real.log 8)) = (1 / 2) * M_num := by
    dsimp [M_num]; ring
  rw [hlhs]
  linarith

end BinaryLocalInverse

end Papers.arxiv_2608_29152
