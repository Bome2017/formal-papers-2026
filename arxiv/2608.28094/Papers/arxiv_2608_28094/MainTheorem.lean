module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Beretta, Cameron Musco, "A Tight
   Analysis of Khatri-Rao Oblivious Subspace Embeddings", arXiv:2608.28094,
   https://arxiv.org/abs/2608.28094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2608_28094.ChaosTail
public import Papers.arxiv_2608_28094.Defs
public import Papers.arxiv_2608_28094.Isotropy
public import Papers.arxiv_2608_28094.MatrixChernoff

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.Integration

/-!
# Truncation Lemmas and Main Theorem (Khatri-Rao Oblivious Subspace Embeddings)

This module formalizes Section 2.3 (`main.tex:963-1092`) and Theorem 1.3 (`thm: main thm`,
`main.tex:730-740`) of Beretta–Musco (`arXiv:2608.28094`):

* **Truncation (`main.tex:1005-1024`)**: `truncVec` (`z̃ᵢ = zᵢ 1_{‖zᵢ‖₂ ≤ R}`), `truncOuter`
  (`Yᵢ = z̃ᵢ z̃ᵢᵀ`), and **Observation 2.7 (`obs:truncation immaterial`)**: `truncation_immaterial`.
* **Truncated expectation (`lem:expectation of Y_i`, `main.tex:1031`)**:
  `integral_indicator_gt_le_of_stretched_exp_tail` (layer-cake tail integral bound) and
  `expectation_truncOuter_bounds` proving `(1 - η) • 1 ≤ (1 / m) ∑ 𝔼[Yᵢ] ≤ 1`.
* **Concentration of truncated average (`lem:concentration of sum Y_i`, `main.tex:1066`)**:
  `concentration_truncOuter_avg` applying Matrix Chernoff (`matrix_chernoff_upper`,
  `matrix_chernoff_lower`).
* **Main Theorem (`thm: main thm`, `main.tex:730`)**:
  - `khatriRao_ose`: for all `1 ≤ d`, `1 ≤ k ≤ N`, `ε, δ ∈ (0, 1)`, and sub-Gaussian norm `K ≥ 1`,
    `Ψ = (1 / √m) (A₁ ⊙ ⋯ ⊙ A_d)` is an `(ε, δ, k)`-OSE whenever
    `m ≥ (C d)^(2d) (k / ε²) (log(e k / (ε δ)))^(d + 1)`.
  - `khatriRao_ose_of_isSubgaussianVec`: specialization to `PaperLib`'s
    `ProbabilityTheory.IsSubgaussianVec`.
  - `khatriRao_ose_fin`: reindexed version in `Matrix (Fin (∏ i, n i)) (Fin m) ℝ`.
  - `khatriRao_ose_literal_log`: literal `log(k / (ε δ))` version when `2 ≤ k / (ε δ)` (and
    literal `d ^ (C' * d)` when `2 ≤ d`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped BigOperators ENNReal NNReal MatrixOrder Topology RealInnerProductSpace

namespace Papers.arxiv_2608_28094

/-! ### 1. Truncated Projected Vectors and Rank-One Matrices -/

/-- Truncated projected vector `z̃ = z · 1_{‖z‖₂ ≤ R}` (`main.tex:1013`). -/
noncomputable def truncVec {k : ℕ} (R : ℝ) (v : Fin k → ℝ) : Fin k → ℝ :=
  if ‖WithLp.toLp 2 v‖ ≤ R then v else 0

/-- Truncated rank-one outer product `Y = z̃ z̃ᵀ` (`main.tex:1014`). -/
noncomputable def truncOuter {k : ℕ} (R : ℝ) (v : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.vecMulVec (truncVec R v) (truncVec R v)

/-- `truncOuter R v` equals `vecMulVec v v` whenever `‖v‖₂ ≤ R`. -/
theorem truncOuter_eq_vecMulVec_of_norm_le {k : ℕ} {R : ℝ} {v : Fin k → ℝ}
    (hv : ‖WithLp.toLp 2 v‖ ≤ R) :
    truncOuter R v = Matrix.vecMulVec v v := by
  simp [truncOuter, truncVec, hv]

private lemma dotProduct_vecMulVec_mulVec {k : ℕ} (x v : Fin k → ℝ) :
    x ⬝ᵥ Matrix.vecMulVec v v *ᵥ x = (x ⬝ᵥ v) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- `truncOuter R v` is always positive semidefinite. -/
theorem truncOuter_posSemidef {k : ℕ} (R : ℝ) (v : Fin k → ℝ) :
    (truncOuter R v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp [truncOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · simp only [star_trivial, truncOuter, dotProduct_vecMulVec_mulVec]
    exact sq_nonneg _

/-- `truncOuter R v ≤ R² • 1` for every `v` and `R ≥ 0` (`main.tex:1014`). -/
theorem truncOuter_le_sq_smul_one {k : ℕ} {R : ℝ} (hR : 0 ≤ R) (v : Fin k → ℝ) :
    truncOuter R v ≤ R ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)).sub (truncOuter_posSemidef R v).1,
    fun x ↦ ?_⟩
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hquad : x ⬝ᵥ truncOuter R v *ᵥ x = (x ⬝ᵥ truncVec R v) ^ 2 :=
    dotProduct_vecMulVec_mulVec x (truncVec R v)
  have hcs : (x ⬝ᵥ truncVec R v) ^ 2 ≤
      ‖WithLp.toLp 2 x‖ ^ 2 * ‖WithLp.toLp 2 (truncVec R v)‖ ^ 2 := by
    have hinner : x ⬝ᵥ truncVec R v =
        inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 (truncVec R v)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct_comm]
    rw [hinner, ← mul_pow]
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact abs_real_inner_le_norm _ _)
  have hwnorm : ‖WithLp.toLp 2 (truncVec R v)‖ ≤ R := by
    dsimp only [truncVec]
    split_ifs with h
    · exact h
    · simpa using hR
  have hxx : x ⬝ᵥ x = ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [dotProduct, sq]
  rw [hquad, hxx]
  have hwsq : ‖WithLp.toLp 2 (truncVec R v)‖ ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hwnorm 2
  nlinarith [sq_nonneg ‖WithLp.toLp 2 x‖]

/-- Measurability of `truncOuter R`. -/
theorem measurable_truncOuter {k : ℕ} (R : ℝ) : Measurable (truncOuter (k := k) R) := by
  have hset : MeasurableSet {v : Fin k → ℝ | ‖WithLp.toLp 2 v‖ ≤ R} :=
    measurableSet_le (continuous_norm.measurable.comp (WithLp.measurable_toLp 2 _)) measurable_const
  have htv : Measurable (truncVec (k := k) R) := by
    refine Measurable.of_eval fun i ↦ ?_
    have hfun : (fun v : Fin k → ℝ ↦ truncVec R v i) =
        Set.indicator {v : Fin k → ℝ | ‖WithLp.toLp 2 v‖ ≤ R} (fun v ↦ v i) := by
      funext v
      simp only [truncVec, Set.indicator, Set.mem_ofPred_eq]
      split_ifs <;> simp
    rw [hfun]
    exact (measurable_pi_apply i).indicator hset
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  exact ((measurable_pi_apply i).comp htv).mul ((measurable_pi_apply j).comp htv)

/-! ### 2. Observation 2.7 (`obs:truncation immaterial`) -/

/-- **Observation 2.7 (`obs:truncation immaterial`, `main.tex:1020`)**: with threshold
`R = √(e² K^(2d) k (log(m / δ))^d)` (for `1 ≤ log(m / δ)`), with probability at least `1 - δ`
no column is truncated, so `(1 / m) ∑ Yᵢ = Uᵀ Ψ Ψᵀ U`. -/
theorem truncation_immaterial {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d m k : ℕ} (hd : 1 ≤ d) (hm : 0 < m)
    {α : Fin d → Type*} [∀ r, Fintype (α r)]
    (A : (r : Fin d) → Ω → Matrix (α r) (Fin m) ℝ) {K : ℝ} (hK : 1 ≤ K)
    (hmeas : ∀ (r : Fin d) (c : Fin m), Measurable (fun ω (i : α r) ↦ A r ω i c))
    (hindep : iIndepFun (fun p : Fin d × Fin m ↦ fun ω (i : α p.1) ↦ A p.1 ω i p.2) μ)
    (hiso : ∀ (r : Fin d) (c : Fin m), IsIsotropicVec (fun ω (i : α r) ↦ A r ω i c) μ)
    (hsg : ∀ (r : Fin d) (c : Fin m), HasSubgaussianPsi2Vec (fun ω (i : α r) ↦ A r ω i c) K μ)
    (U : Matrix ((r : Fin d) → α r) (Fin k) ℝ) (hU : HasOrthonormalCols U)
    {δ : ℝ} (hδ : 0 < δ) (hlog : 1 ≤ Real.log ((m : ℝ) / δ)) :
    let R : ℝ := Real.sqrt (Real.exp 2 * K ^ (2 * d) * (k : ℝ) * (Real.log ((m : ℝ) / δ)) ^ d)
    1 - δ ≤ μ.real {ω |
      ((m : ℝ)⁻¹) • ∑ c : Fin m,
        truncOuter R (Uᵀ *ᵥ piKroneckerVec (fun r i ↦ A r ω i c)) =
      Uᵀ * khatriRaoSketch (fun r ↦ A r ω) * (khatriRaoSketch (fun r ↦ A r ω))ᵀ * U} := by
  classical
  intro R
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let z : Fin m → Ω → (Fin k → ℝ) :=
    fun c ω ↦ Uᵀ *ᵥ piKroneckerVec (fun r i ↦ A r ω i c)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = Real.exp 2 * K ^ (2 * d) * (k : ℝ) * (Real.log ((m : ℝ) / δ)) ^ d :=
    Real.sq_sqrt (by positivity)
  let bad : Set Ω := ⋃ c : Fin m, {ω | R ^ 2 < ‖WithLp.toLp 2 (z c ω)‖ ^ 2}
  have htail (c : Fin m) : μ.real {ω | R ^ 2 < ‖WithLp.toLp 2 (z c ω)‖ ^ 2} ≤ δ / (m : ℝ) := by
    have hind_c : iIndepFun (fun r : Fin d ↦ fun ω (i : α r) ↦ A r ω i c) μ :=
      hindep.precomp (fun r₁ r₂ (h : (r₁, c) = (r₂, c)) ↦ congrArg Prod.fst h)
    have ht1 : 1 ≤ (Real.log ((m : ℝ) / δ)) ^ d := one_le_pow₀ hlog
    have hbd := proj_norm_sq_tail_bound hd (fun r ω i ↦ A r ω i c) hK
      (fun r ↦ hmeas r c) hind_c (fun r ↦ hiso r c) (fun r ↦ hsg r c) U hU ht1
    rw [← hR_sq] at hbd
    refine hbd.trans_eq ?_
    have hrpow : ((Real.log ((m : ℝ) / δ)) ^ d) ^ ((1 : ℝ) / d) = Real.log ((m : ℝ) / δ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_one_div_cancel hd_pos.ne',
        Real.rpow_one]
    rw [hrpow, Real.exp_neg, Real.exp_log (div_pos hm_pos hδ), inv_div]
  have hbad_le : μ.real bad ≤ δ := by
    calc μ.real bad
        ≤ ∑ c : Fin m, μ.real {ω | R ^ 2 < ‖WithLp.toLp 2 (z c ω)‖ ^ 2} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _c : Fin m, δ / (m : ℝ) := Finset.sum_le_sum fun c _ ↦ htail c
      _ = δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_cancel₀ _ hm_pos.ne']
  let Good : Set Ω := {ω | ((m : ℝ)⁻¹) • ∑ c : Fin m, truncOuter R (z c ω) =
      Uᵀ * khatriRaoSketch (fun r ↦ A r ω) * (khatriRaoSketch (fun r ↦ A r ω))ᵀ * U}
  have hcompl : Goodᶜ ⊆ bad := by
    intro ω hω
    by_contra hnot
    apply hω
    simp only [Good, Set.mem_ofPred_eq]
    rw [transpose_mul_khatriRaoSketch_mul_transpose_mul, Fintype.card_fin]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hc_le : ‖WithLp.toLp 2 (z c ω)‖ ^ 2 ≤ R ^ 2 := by
      by_contra hlt
      push Not at hlt
      exact hnot (Set.mem_iUnion.mpr ⟨c, hlt⟩)
    have hnorm_le : ‖WithLp.toLp 2 (z c ω)‖ ≤ R := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (z c ω))]
    exact truncOuter_eq_vecMulVec_of_norm_le hnorm_le
  have h1 : 1 - δ ≤ 1 - μ.real bad := by linarith
  have h2 : 1 - μ.real bad ≤ 1 - μ.real Goodᶜ := by
    linarith [measureReal_mono hcompl (measure_ne_top μ bad)]
  have h3 : 1 - μ.real Goodᶜ ≤ μ.real Good := by
    have hsum : (1 : ℝ≥0∞) ≤ μ Good + μ Goodᶜ := by
      have := measure_union_le (μ := μ) Good Goodᶜ
      rwa [Set.union_compl_self, measure_univ] at this
    have hto := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hsum
    rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hto
    simp only [Measure.real] at *
    linarith
  exact h1.trans (h2.trans h3)

/-! ### 3. Layer-Cake Tail Integral and Lemma 2.8 (`lem:expectation of Y_i`) -/

/-- Layer-cake tail expectation bound (`main.tex:1048-1062`): if `W ≥ 0` satisfies
`ℙ[W > t] ≤ exp(-(t / A)^(1/d))` for all `t ≥ A`, and `s₀ ≥ 2d`, then
`𝔼[W · 1_{W > A s₀^d}] ≤ 2 (A s₀^d) exp(-s₀)`. -/
theorem integral_indicator_gt_le_of_stretched_exp_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → ℝ} {d : ℕ} (hd : 1 ≤ d)
    {A s₀ : ℝ} (hA : 0 < A) (hs₀ : 2 * (d : ℝ) ≤ s₀)
    (hW_meas : Measurable W) (hW_int : Integrable W μ)
    (htail : ∀ t : ℝ, A ≤ t → μ.real {ω | t < W ω} ≤ Real.exp (-((t / A) ^ ((1 : ℝ) / d)))) :
    ∫ ω, Set.indicator {ω' | A * s₀ ^ d < W ω'} W ω ∂μ ≤
      2 * (A * s₀ ^ d) * Real.exp (-s₀) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hs₀_ge2 : 2 ≤ s₀ := by
    have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    linarith
  have hs₀_pos : 0 < s₀ := by linarith
  let r : ℝ := A * s₀ ^ d
  have hr_geA : A ≤ r := by
    have : 1 ≤ s₀ ^ d := one_le_pow₀ (by linarith)
    dsimp only [r]; nlinarith
  have hr_pos : 0 < r := lt_of_lt_of_le hA hr_geA
  have hr_s₀ : (r / A) ^ ((1 : ℝ) / d) = s₀ := by
    dsimp only [r]
    rw [mul_div_cancel_left₀ _ hA.ne', ← Real.rpow_natCast, ← Real.rpow_mul hs₀_pos.le,
      mul_one_div_cancel hd_pos.ne', Real.rpow_one]
  -- Split `W · 1_{W > r} = r · 1_{W > r} + max(W - r, 0)`.
  let E : Set Ω := {ω' | r < W ω'}
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const hW_meas
  let V : Ω → ℝ := fun ω ↦ max (W ω - r) 0
  have hsplit : (fun ω ↦ E.indicator W ω) =
      fun ω ↦ r * E.indicator (1 : Ω → ℝ) ω + V ω := by
    funext ω
    by_cases hω : r < W ω
    · have hmem : ω ∈ E := hω
      simp only [Set.indicator_of_mem hmem, Pi.one_apply, V, mul_one,
        max_eq_left (sub_nonneg.mpr hω.le)]
      ring
    · have hmem : ω ∉ E := hω
      simp only [Set.indicator_of_notMem hmem, V, mul_zero, zero_add,
        max_eq_right (sub_nonpos.mpr (le_of_not_gt hω))]
  have hV_int : Integrable V μ :=
    ((hW_int.sub (integrable_const r)).sup (integrable_const 0))
  have hind_int : Integrable (fun ω ↦ r * E.indicator (1 : Ω → ℝ) ω) μ :=
    ((integrable_const (1 : ℝ)).indicator hE_meas).const_mul r
  rw [hsplit, integral_add hind_int hV_int, integral_const_mul,
    integral_indicator_one hE_meas]
  -- Term 1: `r * μ.real E ≤ r * exp(-s₀)`.
  have hterm1 : r * μ.real E ≤ r * Real.exp (-s₀) := by
    have ht := htail r hr_geA
    rw [hr_s₀] at ht
    exact mul_le_mul_of_nonneg_left ht hr_pos.le
  -- Term 2: `∫ V ≤ r * exp(-s₀)` via layer cake + explicit antiderivative `F`.
  let F : ℝ → ℝ := fun u ↦
    -(2 * A * (d : ℝ) * s₀ ^ (d - 1) * Real.exp (-(s₀ / 2)) *
      Real.exp (-(((r + u) / A) ^ ((1 : ℝ) / d) / 2)))
  let F' : ℝ → ℝ := fun u ↦
    s₀ ^ (d - 1) * (((r + u) / A) ^ ((1 : ℝ) / d)) ^ (-((d - 1 : ℕ) : ℤ)) *
      Real.exp (-((s₀ + ((r + u) / A) ^ ((1 : ℝ) / d)) / 2))
  have hF_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt F (F' u) u := by
    intro u hu
    have hru : 0 < r + u := by linarith [Set.mem_Ioi.mp hu]
    have hqpos : 0 < (r + u) / A := div_pos hru hA
    have h1 : HasDerivAt (fun x : ℝ ↦ (r + x) / A) (1 / A) u := by
      simpa using ((hasDerivAt_id u).const_add r).div_const A
    have h2 : HasDerivAt (fun x : ℝ ↦ ((r + x) / A) ^ ((1 : ℝ) / d))
        (((1 : ℝ) / d) * ((r + u) / A) ^ ((1 : ℝ) / d - 1) * (1 / A)) u :=
      (h1.rpow_const (Or.inl hqpos.ne')).congr_deriv (by ring)
    have h3 : HasDerivAt (fun x : ℝ ↦ -(((r + x) / A) ^ ((1 : ℝ) / d) / 2))
        (-((((1 : ℝ) / d) * ((r + u) / A) ^ ((1 : ℝ) / d - 1) * (1 / A)) / 2)) u :=
      (h2.div_const 2).neg
    have h4 := (h3.exp.const_mul (2 * A * (d : ℝ) * s₀ ^ (d - 1) * Real.exp (-(s₀ / 2)))).neg
    refine h4.congr_deriv ?_
    set s := ((r + u) / A) ^ ((1 : ℝ) / d)
    have hs_pos : 0 < s := Real.rpow_pos_of_pos hqpos _
    have hpow_eq : ((r + u) / A) ^ ((1 : ℝ) / d - 1) = s ^ (-((d - 1 : ℕ) : ℤ)) := by
      have hexp : (1 : ℝ) / d - 1 = ((1 : ℝ) / d) * ((-((d - 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
        have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd, Nat.cast_one]
        push_cast [hd1]
        field_simp [hd_pos.ne']
        ring
      rw [hexp, Real.rpow_mul hqpos.le, Real.rpow_intCast]
    have hexp_comb : Real.exp (-(s₀ / 2)) * Real.exp (-(s / 2)) = Real.exp (-((s₀ + s) / 2)) := by
      rw [← Real.exp_add]
      congr 1; ring
    dsimp only [F']
    rw [hpow_eq]
    have hsimp : -(2 * A * (d : ℝ) * s₀ ^ (d - 1) * Real.exp (-(s₀ / 2)) *
        (Real.exp (-(s / 2)) * -((1 / (d : ℝ) * s ^ (-((d - 1 : ℕ) : ℤ)) * (1 / A)) / 2))) =
        s₀ ^ (d - 1) * s ^ (-((d - 1 : ℕ) : ℤ)) * (Real.exp (-(s₀ / 2)) * Real.exp (-(s / 2))) := by
      field_simp [hA.ne', hd_pos.ne']
    rw [hsimp, hexp_comb]
  have hF_cont : ContinuousWithinAt F (Set.Ici (0 : ℝ)) 0 := by
    have hcont : ContinuousAt F 0 := by
      dsimp only [F]
      have h0 : (r + (0 : ℝ)) / A ≠ 0 := by simp [div_ne_zero hr_pos.ne' hA.ne']
      fun_prop (disch := assumption)
    exact hcont.continuousWithinAt
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    have hlin : Tendsto (fun u : ℝ ↦ (r + u) / A) atTop atTop :=
      (Filter.tendsto_atTop_add_const_left atTop r tendsto_id).atTop_div_const hA
    have hrpow : Tendsto (fun u : ℝ ↦ ((r + u) / A) ^ ((1 : ℝ) / d)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / d)).comp hlin
    have hhalf : Tendsto (fun u : ℝ ↦ -(((r + u) / A) ^ ((1 : ℝ) / d) / 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (hrpow.atTop_div_const zero_lt_two)
    have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-(((r + u) / A) ^ ((1 : ℝ) / d) / 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hhalf
    simpa only [F, mul_zero, neg_zero] using (hexp.const_mul _).neg
  have hF'_ge : ∀ u ∈ Set.Ioi (0 : ℝ),
      Real.exp (-(((r + u) / A) ^ ((1 : ℝ) / d))) ≤ F' u := by
    intro u hu
    have hru : r < r + u := by linarith [Set.mem_Ioi.mp hu]
    set s := ((r + u) / A) ^ ((1 : ℝ) / d)
    have hs_ge : s₀ ≤ s := by
      rw [← hr_s₀]
      exact Real.rpow_le_rpow (div_nonneg hr_pos.le hA.le)
        (div_le_div_of_nonneg_right hru.le hA.le) (by positivity)
    have hs_pos : 0 < s := lt_of_lt_of_le hs₀_pos hs_ge
    -- `(s / s₀)^(d - 1) ≤ exp((d - 1)(s - s₀) / s₀) ≤ exp((s - s₀) / 2)`.
    have hratio : (s / s₀) ^ (d - 1) ≤ Real.exp ((s - s₀) / 2) := by
      have h1 : s / s₀ ≤ Real.exp ((s - s₀) / s₀) := by
        have hstep := Real.add_one_le_exp ((s - s₀) / s₀)
        have heq : (s - s₀) / s₀ + 1 = s / s₀ := by field_simp [hs₀_pos.ne']; ring
        linarith
      have h2 : (s / s₀) ^ (d - 1) ≤ (Real.exp ((s - s₀) / s₀)) ^ (d - 1) :=
        pow_le_pow_left₀ (div_nonneg hs_pos.le hs₀_pos.le) h1 (d - 1)
      rw [← Real.exp_nat_mul] at h2
      refine h2.trans (Real.exp_le_exp.mpr ?_)
      have hd1 : ((d - 1 : ℕ) : ℝ) ≤ s₀ / 2 := by
        have : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.sub_le d 1)
        linarith
      have hmul := mul_le_mul_of_nonneg_right hd1 (sub_nonneg.mpr hs_ge)
      have hdiv := div_le_div_of_nonneg_right hmul hs₀_pos.le
      have heq1 : (s₀ / 2) * (s - s₀) / s₀ = (s - s₀) / 2 := by field_simp [hs₀_pos.ne']
      have heq2 : ((d - 1 : ℕ) : ℝ) * ((s - s₀) / s₀) = ((d - 1 : ℕ) : ℝ) * (s - s₀) / s₀ := by
        ring
      linarith
    have hfac : 1 ≤ s₀ ^ (d - 1) * s ^ (-((d - 1 : ℕ) : ℤ)) * Real.exp ((s - s₀) / 2) := by
      have hpow_inv : s₀ ^ (d - 1) * s ^ (-((d - 1 : ℕ) : ℤ)) = ((s / s₀) ^ (d - 1))⁻¹ := by
        rw [_root_.zpow_neg, zpow_natCast, div_pow, inv_div, div_eq_mul_inv]
      rw [hpow_inv]
      have hpos : 0 < (s / s₀) ^ (d - 1) := pow_pos (div_pos hs_pos hs₀_pos) _
      rw [inv_mul_eq_div, one_le_div hpos]
      exact hratio
    have hmul_exp := mul_le_mul_of_nonneg_right hfac (Real.exp_pos (-s)).le
    rw [one_mul] at hmul_exp
    refine hmul_exp.trans_eq ?_
    dsimp only [F']
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hF'_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ F' u := fun u hu ↦
    (Real.exp_pos _).le.trans (hF'_ge u hu)
  have hF'_int : IntegrableOn F' (Set.Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg hF_cont hF_deriv hF'_nn hF_tendsto
  have hF'_val : ∫ u in Set.Ioi (0 : ℝ), F' u = 0 - F 0 :=
    integral_Ioi_of_hasDerivAt_of_nonneg hF_cont hF_deriv hF'_nn hF_tendsto
  have hterm2 : ∫ ω, V ω ∂μ ≤ r * Real.exp (-s₀) := by
    have hV_meas : Measurable V := (hW_meas.sub measurable_const).max measurable_const
    have hV_nn : ∀ ω, 0 ≤ V ω := fun ω ↦ le_max_right _ _
    have hlayer : ∫⁻ ω, ENNReal.ofReal (V ω) ∂μ =
        ∫⁻ u in Set.Ioi (0 : ℝ), μ {ω | u < V ω} :=
      lintegral_eq_lintegral_meas_lt μ (ae_of_all _ hV_nn) hV_meas.aemeasurable
    have hle_lint : ∫⁻ u in Set.Ioi (0 : ℝ), μ {ω | u < V ω} ≤
        ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (F' u) := by
      refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun u hu ↦ ?_)
      have hu_pos : 0 < u := Set.mem_Ioi.mp hu
      have hset : {ω | u < V ω} = {ω | r + u < W ω} := by
        ext ω
        simp only [Set.mem_ofPred_eq, V, lt_max_iff]
        constructor
        · rintro (h | h)
          · linarith
          · linarith
        · intro h
          exact Or.inl (by linarith)
      rw [hset]
      have hmu_eq : μ {ω | r + u < W ω} = ENNReal.ofReal (μ.real {ω | r + u < W ω}) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      rw [hmu_eq]
      exact ENNReal.ofReal_le_ofReal
        ((htail (r + u) (by linarith)).trans (hF'_ge u hu))
    have hV_eq : ∫ ω, V ω ∂μ = (∫⁻ ω, ENNReal.ofReal (V ω) ∂μ).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hV_nn) hV_meas.aestronglyMeasurable
    have hF'_lint : ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (F' u) =
        ENNReal.ofReal (∫ u in Set.Ioi (0 : ℝ), F' u) :=
      (ofReal_integral_eq_lintegral_ofReal hF'_int
        (ae_restrict_of_forall_mem measurableSet_Ioi hF'_nn)).symm
    have hbound_real : ∫ ω, V ω ∂μ ≤ ∫ u in Set.Ioi (0 : ℝ), F' u := by
      rw [hV_eq, hlayer]
      have h1 := hle_lint.trans_eq hF'_lint
      have hnn : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), F' u :=
        setIntegral_nonneg measurableSet_Ioi fun u hu ↦ hF'_nn u hu
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq (ENNReal.toReal_ofReal hnn)
    refine hbound_real.trans ?_
    rw [hF'_val]
    have hF0 : 0 - F 0 = 2 * A * (d : ℝ) * s₀ ^ (d - 1) * Real.exp (-s₀) := by
      simp only [F, add_zero, hr_s₀, zero_sub, neg_neg]
      rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
      congr 2; ring
    rw [hF0]
    have hpow : s₀ ^ (d - 1) * s₀ = s₀ ^ d := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    have hstep : 2 * (d : ℝ) * s₀ ^ (d - 1) ≤ s₀ ^ d := by
      rw [← hpow]
      have := mul_le_mul_of_nonneg_right hs₀ (pow_nonneg hs₀_pos.le (d - 1))
      linarith
    dsimp only [r]
    calc 2 * A * (d : ℝ) * s₀ ^ (d - 1) * Real.exp (-s₀)
        = A * (2 * (d : ℝ) * s₀ ^ (d - 1)) * Real.exp (-s₀) := by ring
      _ ≤ A * s₀ ^ d * Real.exp (-s₀) := by gcongr
  linarith

/-- **Lemma 2.8 (`lem:expectation of Y_i`, `main.tex:1031`)**: for each truncated outer product
`Y_c = truncOuter R (Uᵀ φ_c)` with `R² = e² K^(2d) k s₀^d` (`s₀ ≥ 2d`),
`(1 - 2 R² exp(-s₀)) • 1 ≤ (1 / m) ∑ 𝔼[Y_c] ≤ 1`. -/
theorem expectation_truncOuter_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d m k : ℕ} (hd : 1 ≤ d) (hm : 0 < m)
    {α : Fin d → Type*} [∀ r, Fintype (α r)]
    (A : (r : Fin d) → Ω → Matrix (α r) (Fin m) ℝ) {K : ℝ} (hK : 1 ≤ K)
    (hmeas : ∀ (r : Fin d) (c : Fin m), Measurable (fun ω (i : α r) ↦ A r ω i c))
    (hindep : iIndepFun (fun p : Fin d × Fin m ↦ fun ω (i : α p.1) ↦ A p.1 ω i p.2) μ)
    (hiso : ∀ (r : Fin d) (c : Fin m), IsIsotropicVec (fun ω (i : α r) ↦ A r ω i c) μ)
    (hsg : ∀ (r : Fin d) (c : Fin m), HasSubgaussianPsi2Vec (fun ω (i : α r) ↦ A r ω i c) K μ)
    (U : Matrix ((r : Fin d) → α r) (Fin k) ℝ) (hU : HasOrthonormalCols U)
    {s₀ : ℝ} (hs₀ : 2 * (d : ℝ) ≤ s₀) :
    let R : ℝ := Real.sqrt (Real.exp 2 * K ^ (2 * d) * (k : ℝ) * s₀ ^ d)
    (1 - 2 * R ^ 2 * Real.exp (-s₀)) • (1 : Matrix (Fin k) (Fin k) ℝ) ≤
      ((m : ℝ)⁻¹) • ∑ c : Fin m,
        expectedMatrix μ (fun ω ↦ truncOuter R (Uᵀ *ᵥ piKroneckerVec (fun r i ↦ A r ω i c))) ∧
    ((m : ℝ)⁻¹) • ∑ c : Fin m,
      expectedMatrix μ (fun ω ↦ truncOuter R (Uᵀ *ᵥ piKroneckerVec (fun r i ↦ A r ω i c))) ≤
      (1 : Matrix (Fin k) (Fin k) ℝ) := by
  classical
  intro R
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hs₀_pos : 0 < s₀ := by linarith [show (1 : ℝ) ≤ d from Nat.one_le_cast.mpr hd]
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = Real.exp 2 * K ^ (2 * d) * (k : ℝ) * s₀ ^ d :=
    Real.sq_sqrt (by positivity)
  -- Prove the bound for each single column `c : Fin m`, then average over `c`.
  have hcol (c : Fin m) :
      let z : Ω → Fin k → ℝ := fun ω ↦ Uᵀ *ᵥ piKroneckerVec (fun r i ↦ A r ω i c)
      (1 - 2 * R ^ 2 * Real.exp (-s₀)) • (1 : Matrix (Fin k) (Fin k) ℝ) ≤
        expectedMatrix μ (fun ω ↦ truncOuter R (z ω)) ∧
      expectedMatrix μ (fun ω ↦ truncOuter R (z ω)) ≤ (1 : Matrix (Fin k) (Fin k) ℝ) := by
    intro z
    have hφ_iso : IsIsotropicVec (fun ω ↦ piKroneckerVec (fun r i ↦ A r ω i c)) μ :=
      isIsotropicVec_khatriRao_col A hmeas hindep hiso c
    have hz_iso : IsIsotropicVec z μ := isIsotropicVec_transpose_mulVec hφ_iso hU
    have hEz : expectedMatrix μ (fun ω ↦ Matrix.vecMulVec (z ω) (z ω)) = 1 :=
      expectedMatrix_proj_outerProd_eq_one hφ_iso hU
    have hz_meas : Measurable z := by
      have hφ_meas : Measurable fun ω ↦ piKroneckerVec (fun r i ↦ A r ω i c) := by
        refine Measurable.of_eval fun idx ↦ ?_
        simp only [piKroneckerVec_apply]
        exact Finset.measurable_prod _ fun r _ ↦ (measurable_pi_apply (idx r)).comp (hmeas r c)
      refine Measurable.of_eval fun j ↦ ?_
      simp only [z, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact Finset.measurable_sum _ fun idx _ ↦
        measurable_const.mul ((measurable_pi_apply idx).comp hφ_meas)
    let Emat : Ω → Matrix (Fin k) (Fin k) ℝ :=
      fun ω ↦ Matrix.vecMulVec (z ω) (z ω) - truncOuter R (z ω)
    have hE_eq (ω : Ω) :
        Emat ω = if ‖WithLp.toLp 2 (z ω)‖ ≤ R then 0 else Matrix.vecMulVec (z ω) (z ω) := by
      dsimp only [Emat]
      split_ifs with h
      · rw [truncOuter_eq_vecMulVec_of_norm_le h, sub_self]
      · simp [truncOuter, truncVec, h]
    have hZ_int (i j : Fin k) : Integrable (fun ω ↦ Matrix.vecMulVec (z ω) (z ω) i j) μ :=
      hz_iso.integrable_mul i j
    have hY_int (i j : Fin k) : Integrable (fun ω ↦ truncOuter R (z ω) i j) μ := by
      have hmeas_ij : Measurable (fun ω ↦ truncOuter R (z ω) i j) :=
        Matrix.measurable_iff.mp ((measurable_truncOuter R).comp hz_meas) i j
      refine (hZ_int i j).norm.mono' hmeas_ij.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      simp only [truncOuter, truncVec, Matrix.vecMulVec_apply, Real.norm_eq_abs]
      split_ifs
      · exact le_rfl
      · simp only [Pi.zero_apply, zero_mul, abs_zero]
        exact abs_nonneg _
    have hE_int (i j : Fin k) : Integrable (fun ω ↦ Emat ω i j) μ :=
      (hZ_int i j).sub (hY_int i j)
    have hE_psd (ω : Ω) : (Emat ω).PosSemidef := by
      rw [hE_eq ω]
      split_ifs
      · exact Matrix.PosSemidef.zero
      · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by ext i j; simp [Matrix.vecMulVec_apply, mul_comm], fun x ↦ ?_⟩
        simp only [star_trivial, dotProduct_vecMulVec_mulVec]
        exact sq_nonneg _
    have hEY_eq : expectedMatrix μ (fun ω ↦ truncOuter R (z ω)) = 1 - expectedMatrix μ Emat := by
      rw [← hEz, ← expectedMatrix_sub hZ_int hE_int]
      congr 1
      funext ω
      simp [Emat]
    -- Upper bound: `𝔼[Y] = 1 - 𝔼[E] ≤ 1`.
    have hupper : expectedMatrix μ (fun ω ↦ truncOuter R (z ω)) ≤ 1 := by
      rw [hEY_eq, Matrix.le_iff]
      simpa using expectedMatrix_posSemidef hE_int (ae_of_all _ hE_psd)
    -- Lower bound: `𝔼[E] ≤ (2 R² exp(-s₀)) • 1`.
    have hE_upper : expectedMatrix μ Emat ≤
        (2 * R ^ 2 * Real.exp (-s₀)) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
      -- Handle `k = 0` trivially.
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact le_of_eq (Subsingleton.elim _ _)
      have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
      let A_const : ℝ := Real.exp 2 * K ^ (2 * d) * (k : ℝ)
      have hA_pos : 0 < A_const := by positivity
      let W : Ω → ℝ := fun ω ↦ ‖WithLp.toLp 2 (z ω)‖ ^ 2
      have hW_meas : Measurable W :=
        (continuous_norm.measurable.comp ((WithLp.measurable_toLp 2 _).comp hz_meas)).pow_const 2
      have hW_int : Integrable W μ := by
        have hfun : W = fun ω ↦ ∑ j : Fin k, (z ω j) ^ 2 := by
          funext ω
          simp [W, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
        rw [hfun]
        exact integrable_finsetSum _ fun j _ ↦ (hz_iso.memLp j).integrable_sq
      have htailW : ∀ t : ℝ, A_const ≤ t →
          μ.real {ω | t < W ω} ≤ Real.exp (-((t / A_const) ^ ((1 : ℝ) / d))) := by
        intro t ht
        have hind_c : iIndepFun (fun r : Fin d ↦ fun ω (i : α r) ↦ A r ω i c) μ :=
          hindep.precomp (fun r₁ r₂ (h : (r₁, c) = (r₂, c)) ↦ congrArg Prod.fst h)
        have ht1 : 1 ≤ t / A_const := (one_le_div hA_pos).mpr ht
        have hbd := proj_norm_sq_tail_bound hd (fun r ω i ↦ A r ω i c) hK
          (fun r ↦ hmeas r c) hind_c (fun r ↦ hiso r c) (fun r ↦ hsg r c) U hU ht1
        have hmul : A_const * (t / A_const) = t := mul_div_cancel₀ t hA_pos.ne'
        simpa only [A_const, hmul, W, z] using hbd
      have htail_int := integral_indicator_gt_le_of_stretched_exp_tail hd hA_pos hs₀
        hW_meas hW_int htailW
      have hAs₀ : A_const * s₀ ^ d = R ^ 2 := hR_sq.symm
      rw [hAs₀] at htail_int
      -- Now verify the quadratic form bound `v ⬝ᵥ 𝔼[E] *ᵥ v ≤ (2 R² exp(-s₀)) (v ⬝ᵥ v)`.
      rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨(Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)).sub
        (expectedMatrix_isHermitian (ae_of_all _ fun ω ↦ (hE_psd ω).1)), fun v ↦ ?_⟩
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_expectedMatrix_mulVec hE_int v]
      have hvv : v ⬝ᵥ v = ‖WithLp.toLp 2 v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        simp only [dotProduct, sq]
      have hpt (ω : Ω) :
          v ⬝ᵥ Emat ω *ᵥ v ≤
            ‖WithLp.toLp 2 v‖ ^ 2 * Set.indicator {ω' | R ^ 2 < W ω'} W ω := by
        rw [hE_eq ω]
        by_cases hle : ‖WithLp.toLp 2 (z ω)‖ ≤ R
        · have hnot : ¬ (R ^ 2 < W ω) := by
            dsimp only [W]; push Not; exact pow_le_pow_left₀ (norm_nonneg _) hle 2
          simp [hle, Set.indicator, hnot]
        · have hgt : R ^ 2 < W ω := by
            push Not at hle
            dsimp only [W]
            exact pow_lt_pow_left₀ hle hR_nn two_ne_zero
          simp only [ite_eq_right hle, Set.indicator_of_mem (show ω ∈ {ω' | R ^ 2 < W ω'} from hgt)]
          have hq : v ⬝ᵥ Matrix.vecMulVec (z ω) (z ω) *ᵥ v = (v ⬝ᵥ z ω) ^ 2 :=
            dotProduct_vecMulVec_mulVec v (z ω)
          rw [hq]
          have hinner : v ⬝ᵥ z ω = inner ℝ (WithLp.toLp 2 v) (WithLp.toLp 2 (z ω)) := by
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp [dotProduct_comm]
          rw [hinner, ← mul_pow]
          exact sq_le_sq.mpr (by
            rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            exact abs_real_inner_le_norm _ _)
      have hq_int : Integrable (fun ω ↦ v ⬝ᵥ Emat ω *ᵥ v) μ := by
        have hfun : (fun ω ↦ v ⬝ᵥ Emat ω *ᵥ v) = fun ω ↦ ∑ i, ∑ j, v i * v j * Emat ω i j := by
          funext ω
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hfun]
        exact integrable_finsetSum _ fun i _ ↦
          integrable_finsetSum _ fun j _ ↦ (hE_int i j).const_mul _
      have hindW_int : Integrable (fun ω ↦ ‖WithLp.toLp 2 v‖ ^ 2 *
          Set.indicator {ω' | R ^ 2 < W ω'} W ω) μ :=
        (hW_int.indicator (measurableSet_lt measurable_const hW_meas)).const_mul _
      have hint_le := integral_mono hq_int hindW_int hpt
      rw [integral_const_mul] at hint_le
      rw [hvv]
      have hmul := mul_le_mul_of_nonneg_left htail_int (sq_nonneg ‖WithLp.toLp 2 v‖)
      linarith
    have hlower : (1 - 2 * R ^ 2 * Real.exp (-s₀)) • (1 : Matrix (Fin k) (Fin k) ℝ) ≤
        expectedMatrix μ (fun ω ↦ truncOuter R (z ω)) := by
      rw [hEY_eq, Matrix.le_iff]
      have h1 := Matrix.le_iff.mp hE_upper
      have heq : (1 - expectedMatrix μ Emat) -
          (1 - 2 * R ^ 2 * Real.exp (-s₀)) • (1 : Matrix (Fin k) (Fin k) ℝ) =
          (2 * R ^ 2 * Real.exp (-s₀)) • (1 : Matrix (Fin k) (Fin k) ℝ) -
            expectedMatrix μ Emat := by
        rw [sub_smul, one_smul]
        abel
      rwa [heq]
    exact ⟨hlower, hupper⟩
  -- Average over all `c : Fin m`.
  constructor
  · have hsum := Finset.sum_le_sum (s := Finset.univ) fun c _ ↦ (hcol c).1
    have hsmul := smul_le_smul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)
    refine le_trans (le_of_eq ?_) hsmul
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, smul_smul, inv_mul_cancel₀ hm_pos.ne', one_mul]
  · have hsum := Finset.sum_le_sum (s := Finset.univ) fun c _ ↦ (hcol c).2
    have hsmul := smul_le_smul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)
    refine hsmul.trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul]

/-! ### 4. Lemma 2.9 (`lem:concentration of sum Y_i`) -/

/-- **Lemma 2.9 (`lem:concentration of sum Y_i`, `main.tex:1066`)**: concentration of the
truncated average `(1 / m) ∑ Y_c` in Loewner order around `I_k`, proved by applying Matrix
Chernoff (`matrix_chernoff_upper`, `matrix_chernoff_lower`) to `∑ Y_c`. -/
theorem concentration_truncOuter_avg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d m k : ℕ} (hd : 1 ≤ d) (hm : 0 < m) (hk : 0 < k)
    {α : Fin d → Type*} [∀ r, Fintype (α r)]
    (A : (r : Fin d) → Ω → Matrix (α r) (Fin m) ℝ) {K : ℝ} (hK : 1 ≤ K)
    (hmeas : ∀ (r : Fin d) (c : Fin m), Measurable (fun ω (i : α r) ↦ A r ω i c))
    (hindep : iIndepFun (fun p : Fin d × Fin m ↦ fun ω (i : α p.1) ↦ A p.1 ω i p.2) μ)
    (hiso : ∀ (r : Fin d) (c : Fin m), IsIsotropicVec (fun ω (i : α r) ↦ A r ω i c) μ)
    (hsg : ∀ (r : Fin d) (c : Fin m), HasSubgaussianPsi2Vec (fun ω (i : α r) ↦ A r ω i c) K μ)
    (U : Matrix ((r : Fin d) → α r) (Fin k) ℝ) (hU : HasOrthonormalCols U)
    {ε δ s₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hs₀ : 2 * (d : ℝ) ≤ s₀)
    (hmean_err : 2 * (Real.exp 2 * K ^ (2 * d) * (k : ℝ) * s₀ ^ d) * Real.exp (-s₀) ≤ ε / 4)
    (hm_chernoff : 16 * (Real.exp 2 * K ^ (2 * d) * (k : ℝ) * s₀ ^ d) *
        Real.log (2 * (k : ℝ) / δ) / ε ^ 2 ≤ (m : ℝ)) :
    let R : ℝ := Real.sqrt (Real.exp 2 * K ^ (2 * d) * (k : ℝ) * s₀ ^ d)
    1 - δ ≤ μ.real {ω |
      (1 - ε) • (1 : Matrix (Fin k) (Fin k) ℝ) ≤
        ((m : ℝ)⁻¹) • ∑ c : Fin m,
          truncOuter R (Uᵀ *ᵥ piKroneckerVec (fun r i ↦ A r ω i c)) ∧
      ((m : ℝ)⁻¹) • ∑ c : Fin m,
        truncOuter R (Uᵀ *ᵥ piKroneckerVec (fun r i ↦ A r ω i c)) ≤
        (1 + ε) • (1 : Matrix (Fin k) (Fin k) ℝ)} := by
  classical
  intro R
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hs₀_pos : 0 < s₀ := by linarith [show (1 : ℝ) ≤ d from Nat.one_le_cast.mpr hd]
  have hR2_pos : 0 < Real.exp 2 * K ^ (2 * d) * (k : ℝ) * s₀ ^ d := by positivity
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hR2_pos
  have hR_sq : R ^ 2 = Real.exp 2 * K ^ (2 * d) * (k : ℝ) * s₀ ^ d := Real.sq_sqrt hR2_pos.le
  let Y : Fin m → Ω → Matrix (Fin k) (Fin k) ℝ :=
    fun c ω ↦ truncOuter R (Uᵀ *ᵥ piKroneckerVec (fun r i ↦ A r ω i c))
  have hY_meas (c : Fin m) : Measurable (Y c) := by
    have hφ_meas : Measurable fun ω ↦ piKroneckerVec (fun r i ↦ A r ω i c) := by
      refine Measurable.of_eval fun idx ↦ ?_
      simp only [piKroneckerVec_apply]
      exact Finset.measurable_prod _ fun r _ ↦ (measurable_pi_apply (idx r)).comp (hmeas r c)
    have hz_meas : Measurable fun ω ↦ Uᵀ *ᵥ piKroneckerVec (fun r i ↦ A r ω i c) := by
      refine Measurable.of_eval fun j ↦ ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact Finset.measurable_sum _ fun idx _ ↦
        measurable_const.mul ((measurable_pi_apply idx).comp hφ_meas)
    exact (measurable_truncOuter R).comp hz_meas
  have hY_indep : iIndepFun Y μ := by
    have hcols := iIndepFun_khatriRao_cols A hmeas hindep
    have hmap : Measurable (fun v : ((r : Fin d) → α r) → ℝ ↦ truncOuter R (Uᵀ *ᵥ v)) := by
      have hlin : Measurable (fun v : ((r : Fin d) → α r) → ℝ ↦ Uᵀ *ᵥ v) := by
        refine Measurable.of_eval fun j ↦ ?_
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        exact Finset.measurable_sum _ fun idx _ ↦ measurable_const.mul (measurable_pi_apply idx)
      exact (measurable_truncOuter R).comp hlin
    exact hcols.comp (fun _ ↦ fun v ↦ truncOuter R (Uᵀ *ᵥ v)) (fun _ ↦ hmap)
  have hY_psd (c : Fin m) (ω : Ω) : (Y c ω).PosSemidef := truncOuter_posSemidef R _
  have hY_bd (c : Fin m) (ω : Ω) : Y c ω ≤ R ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ) :=
    truncOuter_le_sq_smul_one hR_pos.le _
  -- Bounds on `μ_min` and `μ_max` from Lemma 2.8.
  have hE := expectation_truncOuter_bounds hd hm A hK hmeas hindep hiso hsg U hU hs₀
  let hM : (∑ c : Fin m, expectedMatrix μ (Y c)).IsHermitian :=
    isHermitian_finset_sum _ fun c _ ↦
      expectedMatrix_isHermitian (ae_of_all _ fun ω ↦ (hY_psd c ω).1)
  let hS : ∀ ω, (∑ c : Fin m, Y c ω).IsHermitian :=
    fun ω ↦ isHermitian_finset_sum _ fun c _ ↦ (hY_psd c ω).1
  have hM_lo : ((m : ℝ) * (1 - ε / 4)) • (1 : Matrix (Fin k) (Fin k) ℝ) ≤
      ∑ c : Fin m, expectedMatrix μ (Y c) := by
    have h1 : (1 - ε / 4) • (1 : Matrix (Fin k) (Fin k) ℝ) ≤
        ((m : ℝ)⁻¹) • ∑ c : Fin m, expectedMatrix μ (Y c) := by
      have hle_sc : (1 - ε / 4) • (1 : Matrix (Fin k) (Fin k) ℝ) ≤
          (1 - 2 * R ^ 2 * Real.exp (-s₀)) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
        rw [Matrix.le_iff, ← sub_smul]
        exact Matrix.PosSemidef.one.smul (by rw [hR_sq]; linarith)
      exact hle_sc.trans hE.1
    have h2 := smul_le_smul_of_nonneg_left h1 hm_pos.le
    rwa [smul_smul, smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul] at h2
  have hM_hi : ∑ c : Fin m, expectedMatrix μ (Y c) ≤ (m : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
    have h2 := smul_le_smul_of_nonneg_left hE.2 hm_pos.le
    rwa [smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul] at h2
  have hμmax_le : maxEigenvalue hM hk ≤ (m : ℝ) :=
    (le_smul_one_iff_maxEigenvalue_le hM hk _).mp hM_hi
  have hμmin_ge : (m : ℝ) * (1 - ε / 4) ≤ minEigenvalue hM hk :=
    (smul_one_le_iff_le_minEigenvalue hM hk _).mp hM_lo
  have hμmin_ge34 : 3 / 4 * (m : ℝ) ≤ minEigenvalue hM hk := by nlinarith
  have hμmin_le_max : minEigenvalue hM hk ≤ maxEigenvalue hM hk :=
    (minEigenvalue_le_eigenvalues hM hk ⟨0, hk⟩).trans (eigenvalues_le_maxEigenvalue hM hk ⟨0, hk⟩)
  have hμmax_ge34 : 3 / 4 * (m : ℝ) ≤ maxEigenvalue hM hk := hμmin_ge34.trans hμmin_le_max
  -- Apply Matrix Chernoff upper and lower tails with `t = ε / 2 ∈ (0, 1)`.
  have ht0 : 0 < ε / 2 := by linarith
  have ht1 : ε / 2 < 1 := by linarith
  have hup := matrix_chernoff_upper hk Y hY_meas hY_indep hR_pos hY_psd hY_bd ht0 ht1
  have hlo := matrix_chernoff_lower hk Y hY_meas hY_indep hR_pos hY_psd hY_bd ht0 ht1
  have hexp_bound : (k : ℝ) * Real.exp (-(ε ^ 2 * (m : ℝ) / (16 * R ^ 2))) ≤ δ / 2 := by
    have hlog_le : Real.log (2 * (k : ℝ) / δ) ≤ ε ^ 2 * (m : ℝ) / (16 * R ^ 2) := by
      rw [le_div_iff₀ (by positivity), hR_sq]
      have hmul := mul_le_mul_of_nonneg_right hm_chernoff (pow_pos hε0 2).le
      rw [div_mul_cancel₀ _ (pow_pos hε0 2).ne'] at hmul
      linarith
    calc (k : ℝ) * Real.exp (-(ε ^ 2 * (m : ℝ) / (16 * R ^ 2)))
        ≤ (k : ℝ) * Real.exp (-Real.log (2 * (k : ℝ) / δ)) := by
          gcongr
      _ = (k : ℝ) * (δ / (2 * (k : ℝ))) := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      _ = δ / 2 := by field_simp [hk_pos.ne']
  have hup_le : μ.real {ω | (1 + ε / 2) * maxEigenvalue hM hk ≤
      maxEigenvalue (hS ω) hk} ≤ δ / 2 := by
    refine hup.trans (le_trans ?_ hexp_bound)
    apply mul_le_mul_of_nonneg_left _ hk_pos.le
    apply Real.exp_le_exp.mpr
    have h1 : ε ^ 2 * (m : ℝ) / (16 * R ^ 2) ≤ (ε / 2) ^ 2 * maxEigenvalue hM hk / (3 * R ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpos : 0 ≤ ε ^ 2 * R ^ 2 := by positivity
      calc ε ^ 2 * (m : ℝ) * (3 * R ^ 2)
          = 4 * (3 / 4 * (m : ℝ)) * (ε ^ 2 * R ^ 2) := by ring
        _ ≤ 4 * maxEigenvalue hM hk * (ε ^ 2 * R ^ 2) := by gcongr
        _ = (ε / 2) ^ 2 * maxEigenvalue hM hk * (16 * R ^ 2) := by ring
    linarith
  have hlo_le : μ.real {ω | minEigenvalue (hS ω) hk ≤
      (1 - ε / 2) * minEigenvalue hM hk} ≤ δ / 2 := by
    refine hlo.trans (le_trans ?_ hexp_bound)
    apply mul_le_mul_of_nonneg_left _ hk_pos.le
    apply Real.exp_le_exp.mpr
    have h1 : ε ^ 2 * (m : ℝ) / (16 * R ^ 2) ≤ (ε / 2) ^ 2 * minEigenvalue hM hk / (2 * R ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpos : 0 ≤ ε ^ 2 * R ^ 2 := by positivity
      calc ε ^ 2 * (m : ℝ) * (2 * R ^ 2)
          = 2 * (m : ℝ) * (ε ^ 2 * R ^ 2) := by ring
        _ ≤ 4 * (3 / 4 * (m : ℝ)) * (ε ^ 2 * R ^ 2) := by nlinarith only [hm_pos, hpos]
        _ ≤ 4 * minEigenvalue hM hk * (ε ^ 2 * R ^ 2) := by gcongr
        _ = (ε / 2) ^ 2 * minEigenvalue hM hk * (16 * R ^ 2) := by ring
    linarith
  -- Complement of the good Loewner event lies in the union of the two Chernoff tail events.
  let Good : Set Ω := {ω |
    (1 - ε) • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ ((m : ℝ)⁻¹) • ∑ c : Fin m, Y c ω ∧
    ((m : ℝ)⁻¹) • ∑ c : Fin m, Y c ω ≤ (1 + ε) • (1 : Matrix (Fin k) (Fin k) ℝ)}
  let Bad₁ : Set Ω := {ω | (1 + ε / 2) * maxEigenvalue hM hk ≤ maxEigenvalue (hS ω) hk}
  let Bad₂ : Set Ω := {ω | minEigenvalue (hS ω) hk ≤ (1 - ε / 2) * minEigenvalue hM hk}
  have hcompl : Goodᶜ ⊆ Bad₁ ∪ Bad₂ := by
    intro ω hω
    by_contra hnot
    apply hω
    simp only [Bad₁, Bad₂, Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hnot
    have hhi_sum : ∑ c : Fin m, Y c ω ≤ ((m : ℝ) * (1 + ε)) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
      refine (le_smul_one_iff_maxEigenvalue_le (hS ω) hk _).mpr ?_
      nlinarith only [hnot.1, hμmax_le, hε0, hm_pos]
    have hlo_sum : ((m : ℝ) * (1 - ε)) • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ ∑ c : Fin m, Y c ω := by
      refine (smul_one_le_iff_le_minEigenvalue (hS ω) hk _).mpr ?_
      have hprod : (m : ℝ) * (1 - ε) ≤ (1 - ε / 2) * ((m : ℝ) * (1 - ε / 4)) := by
        nlinarith only [sq_nonneg ε, hm_pos, hε0]
      nlinarith only [hnot.2, hμmin_ge, hprod, hε1]
    constructor
    · have h1 := smul_le_smul_of_nonneg_left hlo_sum (inv_nonneg.mpr hm_pos.le)
      rwa [smul_smul, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul] at h1
    · have h1 := smul_le_smul_of_nonneg_left hhi_sum (inv_nonneg.mpr hm_pos.le)
      rwa [smul_smul, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul] at h1
  have hbad_le : μ.real Goodᶜ ≤ δ := by
    calc μ.real Goodᶜ
        ≤ μ.real (Bad₁ ∪ Bad₂) := measureReal_mono hcompl
      _ ≤ μ.real Bad₁ + μ.real Bad₂ := measureReal_union_le _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add hup_le hlo_le
      _ = δ := by ring
  have hsum_ge : 1 ≤ μ.real Good + μ.real Goodᶜ := by
    have h1 : (1 : ℝ≥0∞) ≤ μ Good + μ Goodᶜ := by
      have := measure_union_le (μ := μ) Good Goodᶜ
      rwa [Set.union_compl_self, measure_univ] at this
    have h2 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
    rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
    exact h2
  linarith

/-! ### 5. Parameter-Regime Solver -/

/-- `u / log u ≥ v` whenever `v ≥ e` and `u ≥ 4 v log v`. -/
private lemma div_log_ge_of_ge_four_mul_log {v u : ℝ} (hv : Real.exp 1 ≤ v)
    (hu : 4 * v * Real.log v ≤ u) :
    Real.exp 2 ≤ u ∧ v ≤ u / Real.log u := by
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have he_lt3 : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have hlogv_ge1 : 1 ≤ Real.log v := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hv
  have hv_pos : 0 < v := lt_of_lt_of_le (Real.exp_pos 1) hv
  set u₀ : ℝ := 4 * v * Real.log v
  have hu₀_ge_e2 : Real.exp 2 ≤ u₀ := by
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [he2]
    dsimp only [u₀]
    nlinarith [Real.exp_pos 1]
  have hu_ge_e2 : Real.exp 2 ≤ u := hu₀_ge_e2.trans hu
  have hu₀_ge_e : Real.exp 1 ≤ u₀ := (Real.exp_le_exp.mpr (by norm_num)).trans hu₀_ge_e2
  have hu₀_pos : 0 < u₀ := lt_of_lt_of_le (Real.exp_pos 1) hu₀_ge_e
  -- Monotonicity of `x ↦ x / log x` on `[e, ∞)`.
  have hmono : MonotoneOn (fun x : ℝ ↦ x / Real.log x) (Set.Ici (Real.exp 1)) := by
    have hderiv : ∀ x ∈ Set.Ioi (Real.exp 1),
        HasDerivAt (fun y : ℝ ↦ y / Real.log y) ((Real.log x - 1) / (Real.log x) ^ 2) x := by
      intro x hx
      have hx_pos : 0 < x := lt_trans (Real.exp_pos 1) hx
      have hlogx_pos : 0 < Real.log x := by
        have h1 : 1 < Real.log x := by
          rw [← Real.log_exp 1]
          exact Real.log_lt_log (Real.exp_pos 1) hx
        linarith
      have hd := (hasDerivAt_id x).div (Real.hasDerivAt_log hx_pos.ne') hlogx_pos.ne'
      refine hd.congr_deriv ?_
      field_simp [hx_pos.ne', hlogx_pos.ne']
      simp only [id_eq]
      ring
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
    · refine continuousOn_id.div ?_ ?_
      · exact Real.continuousOn_log.mono fun x hx ↦ (lt_of_lt_of_le (Real.exp_pos 1) hx).ne'
      · intro x hx
        have : 1 ≤ Real.log x := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
        linarith
    · intro x hx
      rw [interior_Ici] at hx
      exact (hderiv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hderiv x hx).deriv]
      have h1 : 1 ≤ Real.log x := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) (le_of_lt hx)
      exact div_nonneg (sub_nonneg.mpr h1) (sq_nonneg _)
  -- At `u₀ = 4 v log v`, `log u₀ = log 4 + log v + log (log v) ≤ 4 log v`.
  have hlogu₀ : Real.log u₀ ≤ 4 * Real.log v := by
    dsimp only [u₀]
    rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) hv_pos.ne']
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4le : (4 : ℝ) ≤ Real.exp 2 := by
        have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      rw [← Real.log_exp 2]
      exact Real.log_le_log (by norm_num) h4le
    have hloglog : Real.log (Real.log v) ≤ Real.log v := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log v)]
    linarith
  have hlogu₀_pos : 0 < Real.log u₀ := by
    have : 1 ≤ Real.log u₀ := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hu₀_ge_e
    linarith
  have hv_le_u₀ : v ≤ u₀ / Real.log u₀ := by
    rw [le_div_iff₀ hlogu₀_pos]
    dsimp only [u₀]
    nlinarith [mul_le_mul_of_nonneg_left hlogu₀ hv_pos.le]
  exact ⟨hu_ge_e2, hv_le_u₀.trans (hmono hu₀_ge_e (hu₀_ge_e.trans hu) hu)⟩

/-- Explicit parameter-regime solver (`main.tex:738`, `main.tex:1062`, `main.tex:1083`):
setting `C₀ = 16 e K (11 + 2 K)`, whenever
`m ≥ (C₀ d)^(2 d) (k / ε²) (log(e k / (ε δ)))^(d + 1)`, the truncation parameter
`s₀ = log(2 m / δ)` satisfies `s₀ ≥ 2 d`, the mean-error bound, and the Matrix Chernoff
sample-size condition simultaneously. -/
private lemma param_regime_implies_bounds {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {K ε δ m : ℝ} (hK : 1 ≤ K) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : ((16 * Real.exp 1 * K * (11 + 2 * K)) * (d : ℝ)) ^ (2 * d) *
      ((k : ℝ) / ε ^ 2) * (Real.log (Real.exp 1 * (k : ℝ) / (ε * δ))) ^ (d + 1) ≤ m) :
    let s₀ : ℝ := Real.log (2 * m / δ)
    let R2 : ℝ := Real.exp 2 * K ^ (2 * d) * (k : ℝ) * s₀ ^ d
    0 < m ∧ 2 * (d : ℝ) ≤ s₀ ∧
      2 * R2 * Real.exp (-s₀) ≤ ε / 4 ∧
      16 * R2 * Real.log (4 * (k : ℝ) / δ) / ε ^ 2 ≤ m := by
  intro s₀ R2
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hk_ge1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  set L : ℝ := Real.log (Real.exp 1 * (k : ℝ) / (ε * δ))
  have hL_ge1 : 1 ≤ L := by
    have h1 : ε * δ ≤ (k : ℝ) := by nlinarith only [hε0, hε1, hδ0, hδ1, hk_ge1]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 * (k : ℝ) / (ε * δ)) := by
          apply Real.log_le_log (Real.exp_pos 1)
          rw [le_div_iff₀ (mul_pos hε0 hδ0)]
          exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm
  set Y : ℝ := 32 * Real.exp 2 * K ^ (2 * d) * (k : ℝ) * Real.log (4 * (k : ℝ) / δ) / (ε ^ 2 * δ)
  have hlog4_gt1 : 1 ≤ Real.log (4 * (k : ℝ) / δ) := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have : Real.exp 1 * δ < 4 * (k : ℝ) := by nlinarith only [he_lt3, hδ0, hδ1, hk_ge1]
    exact (le_div_iff₀ hδ0).mpr this.le
  have hY_ge_e2 : Real.exp 2 ≤ Y := by
    have hKpow : 1 ≤ K ^ (2 * d) := one_le_pow₀ hK
    have hden : ε ^ 2 * δ ≤ 1 := by nlinarith only [hε0, hε1, hδ0, hδ1]
    dsimp only [Y]
    rw [le_div_iff₀ (by positivity)]
    calc Real.exp 2 * (ε ^ 2 * δ)
        ≤ Real.exp 2 * 1 := by gcongr
      _ ≤ 32 * Real.exp 2 * 1 * 1 * 1 := by linarith only [Real.exp_pos 2]
      _ ≤ 32 * Real.exp 2 * K ^ (2 * d) * (k : ℝ) * Real.log (4 * (k : ℝ) / δ) := by gcongr
  have hY_pos : 0 < Y := lt_of_lt_of_le (Real.exp_pos 2) hY_ge_e2
  -- Show `v := d * Y ^ (1 / d) ≥ e`.
  set v : ℝ := (d : ℝ) * Y ^ ((1 : ℝ) / d)
  have hv_ge_e : Real.exp 1 ≤ v := by
    change Real.exp 1 ≤ (d : ℝ) * Y ^ ((1 : ℝ) / d)
    by_cases hd3 : 3 ≤ d
    · have hd3' : (3 : ℝ) ≤ d := Nat.cast_le.mpr hd3
      have hY1 : 1 ≤ Y ^ ((1 : ℝ) / d) :=
        Real.one_le_rpow
          (le_trans (Real.one_le_exp (by norm_num)) hY_ge_e2) (by positivity)
      nlinarith only [hd3', hY1, he_lt3]
    · interval_cases d
      · norm_num
        exact (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 2)).trans hY_ge_e2
      · have hsq : (Real.exp 2) ^ ((1 : ℝ) / 2) = Real.exp 1 := by
          rw [← Real.exp_mul]; norm_num
        have hY12 : Real.exp 1 ≤ Y ^ ((1 : ℝ) / 2) := by
          rw [← hsq]
          exact Real.rpow_le_rpow (Real.exp_pos 2).le hY_ge_e2 (by positivity)
        norm_num at hY12 ⊢
        linarith only [hY12, Real.exp_pos 1]
  -- Bound `log (4 k / δ) ≤ 2 L` and `d log d + log Y ≤ (11 + 2 K) d² L`.
  have hlog4k_le : Real.log (4 * (k : ℝ) / δ) ≤ 2 * L := by
    have h1 : 4 * (k : ℝ) / δ ≤ (Real.exp 1 * (k : ℝ) / (ε * δ)) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have h4le : (4 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith only [he_gt2]
      have hnum : 4 * (k : ℝ) / δ * (ε * δ) ^ 2 = 4 * (k : ℝ) * (ε ^ 2 * δ) := by
        field_simp [hδ0.ne']
      rw [hnum]
      have hek : (Real.exp 1 * (k : ℝ)) ^ 2 = Real.exp 1 ^ 2 * (k : ℝ) ^ 2 := by ring
      rw [hek]
      have hε2δ : ε ^ 2 * δ ≤ 1 := by nlinarith only [hε0, hε1, hδ0, hδ1]
      have hksq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk_ge1]
      calc 4 * (k : ℝ) * (ε ^ 2 * δ)
          ≤ 4 * (k : ℝ) * 1 := by gcongr
        _ ≤ Real.exp 1 ^ 2 * (k : ℝ) ^ 2 := by
            rw [mul_one]; exact mul_le_mul h4le hksq (by linarith only [hk_ge1]) (by positivity)
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    simpa only [Nat.cast_ofNat, L] using h2
  have hlogY_le : (d : ℝ) * Real.log (d : ℝ) + Real.log Y ≤ (11 + 2 * K) * (d : ℝ) ^ 2 * L := by
    have hY_decomp : Real.log Y =
        Real.log (32 * Real.exp 2) + (2 * (d : ℝ)) * Real.log K +
          Real.log ((k : ℝ) / (ε ^ 2 * δ)) + Real.log (Real.log (4 * (k : ℝ) / δ)) := by
      dsimp only [Y]
      have hrewrite :
          32 * Real.exp 2 * K ^ (2 * d) * (k : ℝ) * Real.log (4 * (k : ℝ) / δ) / (ε ^ 2 * δ) =
            (32 * Real.exp 2) * (K ^ (2 * d)) * ((k : ℝ) / (ε ^ 2 * δ)) *
              Real.log (4 * (k : ℝ) / δ) := by ring
      rw [hrewrite,
        Real.log_mul (by positivity) (by linarith only [hlog4_gt1]),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow]
      push_cast; ring
    have hlog32e2 : Real.log (32 * Real.exp 2) ≤ 6 := by
      rw [← Real.log_exp 6]
      apply Real.log_le_log (by positivity)
      have he4 : (32 : ℝ) ≤ Real.exp 4 := by
        have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have he4_eq : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
        have h2 : (2.5 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have h6 : (6 : ℝ) < Real.exp 2 := by nlinarith only [he2, h2]
        nlinarith only [he4_eq, h6]
      have he6 : Real.exp 6 = Real.exp 4 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
      rw [he6]; nlinarith only [he4, Real.exp_pos 2]
    have hlogK : Real.log K ≤ K := by
      linarith only [Real.log_le_sub_one_of_pos (by linarith only [hK] : 0 < K)]
    have hlog_k_e2d : Real.log ((k : ℝ) / (ε ^ 2 * δ)) ≤ 2 * L := by
      have h1 : (k : ℝ) / (ε ^ 2 * δ) ≤ (Real.exp 1 * (k : ℝ) / (ε * δ)) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul : (k : ℝ) * (ε * δ) ^ 2 ≤ (Real.exp 1 * (k : ℝ)) ^ 2 * (ε ^ 2 * δ) := by
          have h1eq : (k : ℝ) * (ε * δ) ^ 2 = (k : ℝ) * δ * (ε ^ 2 * δ) := by ring
          rw [h1eq]
          have hksq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk_ge1]
          have h4le : (1 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith only [he_gt2]
          have hkd : (k : ℝ) * δ ≤ (Real.exp 1 * (k : ℝ)) ^ 2 := by
            rw [mul_pow]
            calc (k : ℝ) * δ ≤ (k : ℝ) * 1 := by gcongr
              _ ≤ 1 * (k : ℝ) ^ 2 := by linarith only [hksq]
              _ ≤ Real.exp 1 ^ 2 * (k : ℝ) ^ 2 := by gcongr
          exact mul_le_mul_of_nonneg_right hkd (by positivity)
        exact hmul
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2
      simpa only [Nat.cast_ofNat, L] using h2
    have hloglog : Real.log (Real.log (4 * (k : ℝ) / δ)) ≤ 2 * L := by
      linarith only [Real.log_le_sub_one_of_pos (by linarith only [hlog4_gt1] :
        0 < Real.log (4 * (k : ℝ) / δ)), hlog4k_le]
    have hlogd : Real.log (d : ℝ) ≤ (d : ℝ) := by linarith only [Real.log_le_sub_one_of_pos hd_pos]
    rw [hY_decomp]
    have hd2_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hd_ge1]
    have hd2L_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 * L := by nlinarith only [hd2_ge1, hL_ge1]
    have h1 : (d : ℝ) * Real.log (d : ℝ) ≤ (d : ℝ) ^ 2 * L := by
      nlinarith only [hd_pos, hlogd, hd2_ge1, hL_ge1]
    have h2 : Real.log (32 * Real.exp 2) ≤ 6 * (d : ℝ) ^ 2 * L := by
      nlinarith only [hlog32e2, hd2L_ge1]
    have h3 : 2 * (d : ℝ) * Real.log K ≤ 2 * K * (d : ℝ) ^ 2 * L := by
      have hdL : (d : ℝ) ≤ (d : ℝ) ^ 2 * L := by nlinarith only [hd_ge1, hd_pos, hL_ge1]
      have hK_nn : 0 ≤ K := by linarith only [hK]
      nlinarith only [hd_pos, hlogK, hdL, hK_nn]
    have h4 : Real.log ((k : ℝ) / (ε ^ 2 * δ)) ≤ 2 * (d : ℝ) ^ 2 * L := by
      nlinarith only [hlog_k_e2d, hd2_ge1, hL_ge1]
    have h5 : Real.log (Real.log (4 * (k : ℝ) / δ)) ≤ 2 * (d : ℝ) ^ 2 * L := by
      nlinarith only [hloglog, hd2_ge1, hL_ge1]
    linarith only [h1, h2, h3, h4, h5]
  -- Show `(4 v log v) ^ d ≤ 2 m / δ`, hence `u := (2 m / δ)^(1/d) ≥ 4 v log v`.
  have hpow_le : (4 * v * Real.log v) ^ d ≤ 2 * m / δ := by
    have hlogv_eq : (d : ℝ) * Real.log v = (d : ℝ) * Real.log (d : ℝ) + Real.log Y := by
      dsimp only [v]
      rw [Real.log_mul hd_pos.ne' (Real.rpow_pos_of_pos hY_pos _).ne',
        Real.log_rpow hY_pos]
      field_simp [hd_pos.ne']
    have hlhs : (4 * v * Real.log v) ^ d =
        4 ^ d * Y * ((d : ℝ) * Real.log (d : ℝ) + Real.log Y) ^ d := by
      have hv_pow : v ^ d = (d : ℝ) ^ d * Y := by
        dsimp only [v]
        rw [mul_pow, ← Real.rpow_natCast (Y ^ _), ← Real.rpow_mul hY_pos.le,
          one_div_mul_cancel hd_pos.ne', Real.rpow_one]
      have h1 : (4 * v * Real.log v) ^ d = 4 ^ d * v ^ d * (Real.log v) ^ d := by ring
      rw [h1, hv_pow]
      have h2 : (d : ℝ) ^ d * Y * (Real.log v) ^ d = Y * ((d : ℝ) * Real.log v) ^ d := by
        rw [mul_pow]; ring
      rw [mul_assoc, h2, hlogv_eq]; ring
    rw [hlhs]
    have hY_le : Y ≤ 32 * Real.exp 2 * K ^ (2 * d) * (k : ℝ) * (2 * L) / (ε ^ 2 * δ) := by
      dsimp only [Y]; gcongr
    have hlogY_nn : 0 ≤ (d : ℝ) * Real.log (d : ℝ) + Real.log Y := by
      have : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd_ge1
      have : 0 ≤ Real.log Y :=
        Real.log_nonneg ((Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)).trans hY_ge_e2)
      positivity
    have hstep1 : 4 ^ d * Y * ((d : ℝ) * Real.log (d : ℝ) + Real.log Y) ^ d ≤
        4 ^ d * (32 * Real.exp 2 * K ^ (2 * d) * (k : ℝ) * (2 * L) / (ε ^ 2 * δ)) *
          ((11 + 2 * K) * (d : ℝ) ^ 2 * L) ^ d := by
      gcongr
    refine hstep1.trans ?_
    have hrhs_eq :
        4 ^ d * (32 * Real.exp 2 * K ^ (2 * d) * (k : ℝ) * (2 * L) / (ε ^ 2 * δ)) *
            ((11 + 2 * K) * (d : ℝ) ^ 2 * L) ^ d =
          (2 / δ) * ((32 * Real.exp 2 * (4 * K ^ 2 * (11 + 2 * K) * (d : ℝ) ^ 2) ^ d) *
            ((k : ℝ) / ε ^ 2) * L ^ (d + 1)) := by
      rw [mul_pow, mul_pow, pow_succ L d, show K ^ (2 * d) = (K ^ 2) ^ d by rw [← pow_mul]]
      have h4 : (4 : ℝ) ^ d * (K ^ 2) ^ d * (11 + 2 * K) ^ d * ((d : ℝ) ^ 2) ^ d =
          (4 * K ^ 2 * (11 + 2 * K) * (d : ℝ) ^ 2) ^ d := by
        rw [mul_pow, mul_pow, mul_pow]
      have : 4 ^ d * (32 * Real.exp 2 * (K ^ 2) ^ d * (k : ℝ) * (2 * L) / (ε ^ 2 * δ)) *
          ((11 + 2 * K) ^ d * ((d : ℝ) ^ 2) ^ d * L ^ d) =
          (2 / δ) * ((32 * Real.exp 2 *
            (4 ^ d * (K ^ 2) ^ d * (11 + 2 * K) ^ d * ((d : ℝ) ^ 2) ^ d)) *
            ((k : ℝ) / ε ^ 2) * (L ^ d * L)) := by ring
      rw [this, h4]
    rw [hrhs_eq]
    have hcoeff : 32 * Real.exp 2 * (4 * K ^ 2 * (11 + 2 * K) * (d : ℝ) ^ 2) ^ d ≤
        ((16 * Real.exp 1 * K * (11 + 2 * K)) * (d : ℝ)) ^ (2 * d) := by
      have hsq : ((16 * Real.exp 1 * K * (11 + 2 * K)) * (d : ℝ)) ^ (2 * d) =
          (256 * Real.exp 2 * K ^ 2 * (11 + 2 * K) ^ 2 * (d : ℝ) ^ 2) ^ d := by
        rw [pow_mul]
        congr 1
        have he2 : Real.exp 1 ^ 2 = Real.exp 2 := by rw [sq, ← Real.exp_add]; norm_num
        calc ((16 * Real.exp 1 * K * (11 + 2 * K)) * (d : ℝ)) ^ 2
            = 256 * Real.exp 1 ^ 2 * K ^ 2 * (11 + 2 * K) ^ 2 * (d : ℝ) ^ 2 := by ring
          _ = 256 * Real.exp 2 * K ^ 2 * (11 + 2 * K) ^ 2 * (d : ℝ) ^ 2 := by rw [he2]
      rw [hsq]
      have hbase : 32 * Real.exp 2 * (4 * K ^ 2 * (11 + 2 * K) * (d : ℝ) ^ 2) ≤
          256 * Real.exp 2 * K ^ 2 * (11 + 2 * K) ^ 2 * (d : ℝ) ^ 2 := by
        have h11 : (1 : ℝ) ≤ 11 + 2 * K := by linarith only [hK]
        have hpos : 0 ≤ Real.exp 2 * K ^ 2 * (11 + 2 * K) * (d : ℝ) ^ 2 := by positivity
        calc 32 * Real.exp 2 * (4 * K ^ 2 * (11 + 2 * K) * (d : ℝ) ^ 2)
            = 128 * (Real.exp 2 * K ^ 2 * (11 + 2 * K) * (d : ℝ) ^ 2) := by ring
          _ ≤ 256 * (11 + 2 * K) * (Real.exp 2 * K ^ 2 * (11 + 2 * K) * (d : ℝ) ^ 2) := by
              nlinarith only [h11, hpos]
          _ = 256 * Real.exp 2 * K ^ 2 * (11 + 2 * K) ^ 2 * (d : ℝ) ^ 2 := by ring
      have h32_pow : 32 * Real.exp 2 ≤ (32 * Real.exp 2) ^ d := by
        have h32ge1 : (1 : ℝ) ≤ 32 * Real.exp 2 := by
          linarith only [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)]
        exact le_self_pow₀ h32ge1 (by omega)
      calc 32 * Real.exp 2 * (4 * K ^ 2 * (11 + 2 * K) * (d : ℝ) ^ 2) ^ d
          ≤ (32 * Real.exp 2) ^ d * (4 * K ^ 2 * (11 + 2 * K) * (d : ℝ) ^ 2) ^ d :=
            mul_le_mul_of_nonneg_right h32_pow (by positivity)
        _ = (32 * Real.exp 2 * (4 * K ^ 2 * (11 + 2 * K) * (d : ℝ) ^ 2)) ^ d := (mul_pow _ _ _).symm
        _ ≤ (256 * Real.exp 2 * K ^ 2 * (11 + 2 * K) ^ 2 * (d : ℝ) ^ 2) ^ d :=
            pow_le_pow_left₀ (by positivity) hbase d
    have hmul_m : (32 * Real.exp 2 * (4 * K ^ 2 * (11 + 2 * K) * (d : ℝ) ^ 2) ^ d) *
        ((k : ℝ) / ε ^ 2) * L ^ (d + 1) ≤ m :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (by positivity))
        (by positivity)).trans hm
    have := mul_le_mul_of_nonneg_left hmul_m (div_nonneg zero_le_two hδ0.le)
    linarith [show (2 / δ) * m = 2 * m / δ by ring]
  -- Apply `div_log_ge_of_ge_four_mul_log` to `u = (2 m / δ)^(1/d)`.
  set u : ℝ := (2 * m / δ) ^ ((1 : ℝ) / d)
  have hu_ge : 4 * v * Real.log v ≤ u := by
    have h4v_nn : 0 ≤ 4 * v * Real.log v := by
      have : 0 ≤ Real.log v := by
        rw [← Real.log_one]; exact Real.log_le_log zero_lt_one (by linarith)
      have : 0 ≤ v := by linarith [Real.exp_pos 1]
      positivity
    have h1 : ((4 * v * Real.log v) ^ d) ^ ((1 : ℝ) / d) ≤ u :=
      Real.rpow_le_rpow (pow_nonneg h4v_nn d) hpow_le (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul h4v_nn, mul_one_div_cancel hd_pos.ne',
      Real.rpow_one] at h1
    exact h1
  obtain ⟨hu_e2, hv_le_div⟩ := div_log_ge_of_ge_four_mul_log hv_ge_e hu_ge
  have hs₀_eq : s₀ = (d : ℝ) * Real.log u := by
    dsimp only [s₀, u]
    rw [Real.log_rpow (div_pos (by positivity) hδ0)]
    field_simp [hd_pos.ne']
  have hs₀_ge2d : 2 * (d : ℝ) ≤ s₀ := by
    rw [hs₀_eq]
    have hlogu : 2 ≤ Real.log u := by
      rw [← Real.log_exp 2]
      exact Real.log_le_log (Real.exp_pos 2) hu_e2
    nlinarith
  have hs₀_pos : 0 < s₀ := by linarith
  have hY_le_div : Y ≤ (2 * m / δ) / s₀ ^ d := by
    have h1 : Y ^ ((1 : ℝ) / d) ≤ u / s₀ := by
      rw [hs₀_eq, mul_comm (d : ℝ), ← div_div, le_div_iff₀' hd_pos]
      exact hv_le_div
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hY_pos.le _) h1 hd_pos.le
    rw [← Real.rpow_mul hY_pos.le, one_div_mul_cancel hd_pos.ne', Real.rpow_one,
      Real.div_rpow (Real.rpow_nonneg (by positivity) _) hs₀_pos.le,
      ← Real.rpow_mul (by positivity), one_div_mul_cancel hd_pos.ne', Real.rpow_one,
      Real.rpow_natCast] at hpow
    exact hpow
  -- Unpack `Y ≤ (2 m / δ) / s₀^d` to obtain the Matrix Chernoff sample-size condition.
  have hm_ch : 16 * R2 * Real.log (4 * (k : ℝ) / δ) / ε ^ 2 ≤ m := by
    have h1 := (le_div_iff₀ (pow_pos hs₀_pos d)).mp hY_le_div
    have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg hδ0.le zero_le_two)
    have hrhs : δ / 2 * (2 * m / δ) = m := by field_simp [hδ0.ne']
    have hlhs : δ / 2 * (Y * s₀ ^ d) = 16 * R2 * Real.log (4 * (k : ℝ) / δ) / ε ^ 2 := by
      dsimp only [Y, R2]; field_simp [hδ0.ne', hε0.ne']; ring
    linarith
  -- Deduce `2 * R2 * exp(-s₀) ≤ ε / 4` directly from `hm_ch`.
  have hmean : 2 * R2 * Real.exp (-s₀) ≤ ε / 4 := by
    have hexp_s₀ : Real.exp (-s₀) = δ / (2 * m) := by
      dsimp only [s₀]
      rw [Real.exp_neg, Real.exp_log (div_pos (by positivity) hδ0), inv_div]
    rw [hexp_s₀]
    have hR2_le : 16 * R2 / ε ^ 2 ≤ m := by
      have : 16 * R2 / ε ^ 2 ≤ 16 * R2 * Real.log (4 * (k : ℝ) / δ) / ε ^ 2 := by
        have hR2_nn : 0 ≤ R2 := by positivity
        rw [div_le_div_iff_of_pos_right (pow_pos hε0 2)]
        nlinarith [hlog4_gt1]
      exact this.trans hm_ch
    have h4 : 4 * R2 * δ ≤ ε * m := by
      have h1 := (div_le_iff₀ (pow_pos hε0 2)).mp hR2_le
      have hR2_nn : 0 ≤ R2 := by positivity
      calc 4 * R2 * δ ≤ 4 * R2 * 1 := by gcongr
        _ ≤ 16 * R2 := by linarith only [hR2_nn]
        _ ≤ m * ε ^ 2 := h1
        _ ≤ m * ε := by
            have : ε ^ 2 ≤ ε := by nlinarith only [hε0, hε1]
            nlinarith only [hm_pos, this]
        _ = ε * m := mul_comm _ _
    have hdiv : 2 * R2 * (δ / (2 * m)) = R2 * δ / m := by field_simp [hm_pos.ne']
    rw [hdiv, div_le_iff₀ hm_pos]
    linarith
  exact ⟨hm_pos, hs₀_ge2d, hmean, hm_ch⟩

/-! ### 6. Main Theorem (`thm: main thm`, `main.tex:730-740`) -/

/-- **Main Theorem (`thm: main thm`, `main.tex:730-740`)**: for any sub-Gaussian norm bound
`K ≥ 1`, there exists an explicit constant `C > 0` (depending only on `K`) such that for all
`d ≥ 1`, `n₁, ..., n_d ≥ 2`, `1 ≤ k ≤ ∏ i, n i`, `ε, δ ∈ (0, 1)`, and random factor matrices
`A_r ∈ ℝ^{n_r × m}` whose columns are jointly independent, isotropic, and have `ψ₂`-sub-Gaussian
norm at most `K`, the normalized Khatri-Rao sketch `Ψ = (1 / √m) (A₁ ⊙ ⋯ ⊙ A_d)` is an
`(ε, δ, k)`-OSE provided that
`m ≥ (C d)^(2 d) · (k / ε²) · (log(e k / (ε δ)))^(d + 1)`. -/
theorem khatriRao_ose (K : ℝ) (hK : 1 ≤ K) :
    ∃ C > 0, ∀ {d m k : ℕ} (_ : 1 ≤ d) (_ : 1 ≤ k) (n : Fin d → ℕ)
      (_ : ∀ r, 2 ≤ n r) (_ : k ≤ ∏ r, n r)
      {ε δ : ℝ} (_ : 0 < ε) (_ : ε < 1) (_ : 0 < δ) (_ : δ < 1)
      {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (A : (r : Fin d) → Ω → Matrix (Fin (n r)) (Fin m) ℝ)
      (_ : ∀ (r : Fin d) (c : Fin m), Measurable (fun ω (i : Fin (n r)) ↦ A r ω i c))
      (_ : iIndepFun (fun p : Fin d × Fin m ↦ fun ω (i : Fin (n p.1)) ↦ A p.1 ω i p.2) μ)
      (_ : ∀ (r : Fin d) (c : Fin m), IsIsotropicVec (fun ω (i : Fin (n r)) ↦ A r ω i c) μ)
      (_ : ∀ (r : Fin d) (c : Fin m), HasSubgaussianPsi2Vec (fun ω (i : Fin (n r)) ↦ A r ω i c) K μ)
      (_ : (C * (d : ℝ)) ^ (2 * d) * ((k : ℝ) / ε ^ 2) *
        (Real.log (Real.exp 1 * (k : ℝ) / (ε * δ))) ^ (d + 1) ≤ (m : ℝ)),
      IsObliviousSubspaceEmbedding μ (fun ω ↦ khatriRaoSketch (fun r ↦ A r ω)) ε δ k := by
  refine ⟨16 * Real.exp 1 * K * (11 + 2 * K), by positivity, ?_⟩
  intro d m k hd hk n _ _ ε δ hε0 hε1 hδ0 hδ1 Ω _ μ _ A hmeas hindep hiso hsg hm
  obtain ⟨hm_pos_real, hs₀_ge2d, hmean_err, hm_ch⟩ :=
    param_regime_implies_bounds hd hk hK hε0 hε1 hδ0 hδ1 hm
  have hm_pos : 0 < m := Nat.cast_pos.mp hm_pos_real
  have hδ2_pos : 0 < δ / 2 := by linarith
  have hs₀_eq : Real.log ((m : ℝ) / (δ / 2)) = Real.log (2 * (m : ℝ) / δ) := by
    congr 1; field_simp [hδ0.ne']
  have hlog_ge1 : 1 ≤ Real.log ((m : ℝ) / (δ / 2)) := by
    rw [hs₀_eq]
    have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    linarith
  refine ⟨fun V hV ↦ ?_⟩
  obtain ⟨U, hU, hrange⟩ := exists_orthonormalCols_range_eq V hV
  -- Combine Observation 2.7 and Lemma 2.9 at failure probability `δ / 2` each.
  set s₀ : ℝ := Real.log (2 * (m : ℝ) / δ)
  set R : ℝ := Real.sqrt (Real.exp 2 * K ^ (2 * d) * (k : ℝ) * s₀ ^ d)
  have hobs := truncation_immaterial hd hm_pos A hK hmeas hindep hiso hsg U hU hδ2_pos hlog_ge1
  have hconc := concentration_truncOuter_avg hd hm_pos hk A hK hmeas hindep hiso hsg U hU
    hε0 hε1 hδ2_pos hs₀_ge2d hmean_err (by
      have h4 : 2 * (k : ℝ) / (δ / 2) = 4 * (k : ℝ) / δ := by field_simp [hδ0.ne']; norm_num
      rw [h4]; exact hm_ch)
  rw [hs₀_eq] at hobs
  let E₁ : Set Ω := {ω |
    ((m : ℝ)⁻¹) • ∑ c : Fin m,
      truncOuter R (Uᵀ *ᵥ piKroneckerVec (fun r i ↦ A r ω i c)) =
    Uᵀ * khatriRaoSketch (fun r ↦ A r ω) * (khatriRaoSketch (fun r ↦ A r ω))ᵀ * U}
  let E₂ : Set Ω := {ω |
    (1 - ε) • (1 : Matrix (Fin k) (Fin k) ℝ) ≤
      ((m : ℝ)⁻¹) • ∑ c : Fin m,
        truncOuter R (Uᵀ *ᵥ piKroneckerVec (fun r i ↦ A r ω i c)) ∧
    ((m : ℝ)⁻¹) • ∑ c : Fin m,
      truncOuter R (Uᵀ *ᵥ piKroneckerVec (fun r i ↦ A r ω i c)) ≤
      (1 + ε) • (1 : Matrix (Fin k) (Fin k) ℝ)}
  let E_ose : Set Ω := {ω | ∀ x ∈ V,
    (1 - ε) * ‖x‖ ≤ ‖Matrix.toEuclideanLin (khatriRaoSketch (fun r ↦ A r ω))ᵀ x‖ ∧
      ‖Matrix.toEuclideanLin (khatriRaoSketch (fun r ↦ A r ω))ᵀ x‖ ≤ (1 + ε) * ‖x‖}
  have hinter : E₁ ∩ E₂ ⊆ E_ose := by
    rintro ω ⟨hω₁, hω₂⟩ x hx
    dsimp only [E₁, E₂, Set.mem_ofPred_eq] at hω₁ hω₂
    rw [← hrange] at hx
    have hlo : (1 - ε) • (1 : Matrix (Fin k) (Fin k) ℝ) ≤
        Uᵀ * khatriRaoSketch (fun r ↦ A r ω) * (khatriRaoSketch (fun r ↦ A r ω))ᵀ * U := by
      rw [← hω₁]; exact hω₂.1
    have hhi : Uᵀ * khatriRaoSketch (fun r ↦ A r ω) * (khatriRaoSketch (fun r ↦ A r ω))ᵀ * U ≤
        (1 + ε) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
      rw [← hω₁]; exact hω₂.2
    exact norm_bounds_of_loewner_bounds hU hε0.le hε1.le hlo hhi hx
  -- Union bound on complements: `ℙ[E₁ᶜ] ≤ δ / 2`, `ℙ[E₂ᶜ] ≤ δ / 2`, hence `ℙ[E_ose] ≥ 1 - δ`.
  have hcol_meas (c : Fin m) : Measurable fun ω ↦ Uᵀ *ᵥ piKroneckerVec (fun r i ↦ A r ω i c) := by
    have hφ : Measurable fun ω ↦ piKroneckerVec (fun r i ↦ A r ω i c) := by
      refine Measurable.of_eval fun idx ↦ ?_
      simp only [piKroneckerVec_apply]
      exact Finset.measurable_prod _ fun r _ ↦ (measurable_pi_apply (idx r)).comp (hmeas r c)
    refine Measurable.of_eval fun j ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.measurable_sum _ fun idx _ ↦
      measurable_const.mul ((measurable_pi_apply idx).comp hφ)
  have havg_meas : Measurable fun ω ↦ ((m : ℝ)⁻¹) • ∑ c : Fin m,
      truncOuter R (Uᵀ *ᵥ piKroneckerVec (fun r i ↦ A r ω i c)) := by
    refine Matrix.measurable_iff.mpr fun i j ↦ ?_
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    exact (Finset.measurable_sum _ fun c _ ↦
      Matrix.measurable_iff.mp ((measurable_truncOuter R).comp (hcol_meas c)) i j).const_mul _
  have hE₁_meas : MeasurableSet E₁ := by
    have hrhs : Measurable fun ω ↦
        Uᵀ * khatriRaoSketch (fun r ↦ A r ω) * (khatriRaoSketch (fun r ↦ A r ω))ᵀ * U := by
      have heq : (fun ω ↦
          Uᵀ * khatriRaoSketch (fun r ↦ A r ω) * (khatriRaoSketch (fun r ↦ A r ω))ᵀ * U) =
          fun ω ↦ ((m : ℝ)⁻¹) • ∑ c : Fin m,
            Matrix.vecMulVec (Uᵀ *ᵥ piKroneckerVec (fun r i ↦ A r ω i c))
              (Uᵀ *ᵥ piKroneckerVec (fun r i ↦ A r ω i c)) := by
        funext ω
        simpa only [Fintype.card_fin] using
          transpose_mul_khatriRaoSketch_mul_transpose_mul (fun r ↦ A r ω) U
      rw [heq]
      refine Matrix.measurable_iff.mpr fun i j ↦ ?_
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.vecMulVec_apply]
      exact (Finset.measurable_sum _ fun c _ ↦
        ((measurable_pi_apply i).comp (hcol_meas c)).mul
          ((measurable_pi_apply j).comp (hcol_meas c))).const_mul _
    have hset_eq : E₁ = ⋂ i : Fin k, ⋂ j : Fin k, {ω |
        (((m : ℝ)⁻¹) • ∑ c : Fin m,
          truncOuter R (Uᵀ *ᵥ piKroneckerVec (fun r i ↦ A r ω i c))) i j =
        (Uᵀ * khatriRaoSketch (fun r ↦ A r ω) * (khatriRaoSketch (fun r ↦ A r ω))ᵀ * U) i j} := by
      ext ω
      simp only [E₁, Set.mem_ofPred_eq, Set.mem_iInter]
      exact Matrix.ext_iff.symm
    rw [hset_eq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      measurableSet_eq_fun (Matrix.measurable_iff.mp havg_meas i j)
        (Matrix.measurable_iff.mp hrhs i j)
  have hE₂_meas : MeasurableSet E₂ := by
    have hclosed : IsClosed (Set.Icc ((1 - ε) • (1 : Matrix (Fin k) (Fin k) ℝ))
        ((1 + ε) • (1 : Matrix (Fin k) (Fin k) ℝ))) := isClosed_Icc
    exact hclosed.measurableSet.preimage havg_meas
  have hE₁c : μ.real E₁ᶜ ≤ δ / 2 := by
    rw [probReal_compl_eq_one_sub hE₁_meas]
    linarith [hobs]
  have hE₂c : μ.real E₂ᶜ ≤ δ / 2 := by
    rw [probReal_compl_eq_one_sub hE₂_meas]
    linarith [hconc]
  have hcompl_inter : μ.real (E₁ ∩ E₂)ᶜ ≤ δ := by
    rw [Set.compl_inter]
    exact (measureReal_union_le _ _).trans (by linarith)
  have hinter_ge : 1 - δ ≤ μ.real (E₁ ∩ E₂) := by
    have h := probReal_compl_eq_one_sub (μ := μ) (hE₁_meas.inter hE₂_meas)
    linarith
  exact hinter_ge.trans (measureReal_mono hinter)

/-- **Main Theorem (`thm: main thm`, `main.tex:730`)** for `PaperLib`'s MGF-based
`ProbabilityTheory.IsSubgaussianVec` carrier. -/
theorem khatriRao_ose_of_isSubgaussianVec (c : ℝ≥0) (hc : 0 < c) :
    ∃ C > 0, ∀ {d m k : ℕ} (_ : 1 ≤ d) (_ : 1 ≤ k) (n : Fin d → ℕ)
      (_ : ∀ r, 2 ≤ n r) (_ : k ≤ ∏ r, n r)
      {ε δ : ℝ} (_ : 0 < ε) (_ : ε < 1) (_ : 0 < δ) (_ : δ < 1)
      {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (A : (r : Fin d) → Ω → Matrix (Fin (n r)) (Fin m) ℝ)
      (_ : ∀ (r : Fin d) (j : Fin m), Measurable (fun ω (i : Fin (n r)) ↦ A r ω i j))
      (_ : iIndepFun (fun p : Fin d × Fin m ↦ fun ω (i : Fin (n p.1)) ↦ A p.1 ω i p.2) μ)
      (_ : ∀ (r : Fin d) (j : Fin m), IsIsotropicVec (fun ω (i : Fin (n r)) ↦ A r ω i j) μ)
      (_ : ∀ (r : Fin d) (j : Fin m),
        IsSubgaussianVec (fun ω ↦ WithLp.toLp 2 (fun i : Fin (n r) ↦ A r ω i j)) c μ)
      (_ : (C * (d : ℝ)) ^ (2 * d) * ((k : ℝ) / ε ^ 2) *
        (Real.log (Real.exp 1 * (k : ℝ) / (ε * δ))) ^ (d + 1) ≤ (m : ℝ)),
      IsObliviousSubspaceEmbedding μ (fun ω ↦ khatriRaoSketch (fun r ↦ A r ω)) ε δ k := by
  let K : ℝ := max 1 (2 * Real.sqrt c)
  obtain ⟨C, hC, hmain⟩ := khatriRao_ose K (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro d m k hd hk n hn hkN ε δ hε0 hε1 hδ0 hδ1 Ω _ μ _ A hmeas hindep hiso hsg hm
  refine hmain hd hk n hn hkN hε0 hε1 hδ0 hδ1 A hmeas hindep hiso (fun r j ↦ ?_) hm
  exact (hasSubgaussianPsi2Vec_of_isSubgaussianVec (hmeas r j).aemeasurable (hsg r j) hc).mono
    (le_max_right _ _)

/-- **Main Theorem (`thm: main thm`, `main.tex:730`)** reindexed explicitly to
`Matrix (Fin (∏ r, n r)) (Fin m) ℝ`. -/
theorem khatriRao_ose_fin (K : ℝ) (hK : 1 ≤ K) :
    ∃ C > 0, ∀ {d m k : ℕ} (_ : 1 ≤ d) (_ : 1 ≤ k) (n : Fin d → ℕ)
      (_ : ∀ r, 2 ≤ n r) (_ : k ≤ ∏ r, n r)
      {ε δ : ℝ} (_ : 0 < ε) (_ : ε < 1) (_ : 0 < δ) (_ : δ < 1)
      {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (A : (r : Fin d) → Ω → Matrix (Fin (n r)) (Fin m) ℝ)
      (_ : ∀ (r : Fin d) (c : Fin m), Measurable (fun ω (i : Fin (n r)) ↦ A r ω i c))
      (_ : iIndepFun (fun p : Fin d × Fin m ↦ fun ω (i : Fin (n p.1)) ↦ A p.1 ω i p.2) μ)
      (_ : ∀ (r : Fin d) (c : Fin m), IsIsotropicVec (fun ω (i : Fin (n r)) ↦ A r ω i c) μ)
      (_ : ∀ (r : Fin d) (c : Fin m), HasSubgaussianPsi2Vec (fun ω (i : Fin (n r)) ↦ A r ω i c) K μ)
      (_ : (C * (d : ℝ)) ^ (2 * d) * ((k : ℝ) / ε ^ 2) *
        (Real.log (Real.exp 1 * (k : ℝ) / (ε * δ))) ^ (d + 1) ≤ (m : ℝ)),
      let e : ((r : Fin d) → Fin (n r)) ≃ Fin (∏ r, n r) :=
        Fintype.equivFinOfCardEq (by simp [Fintype.card_pi])
      IsObliviousSubspaceEmbedding μ
        (fun ω ↦ Matrix.reindex e (Equiv.refl (Fin m))
          (khatriRaoSketch (fun r ↦ A r ω))) ε δ k := by
  obtain ⟨C, hC, hmain⟩ := khatriRao_ose K hK
  refine ⟨C, hC, ?_⟩
  intro d m k hd hk n hn hkN ε δ hε0 hε1 hδ0 hδ1 Ω _ μ _ A hmeas hindep hiso hsg hm e
  exact (hmain hd hk n hn hkN hε0 hε1 hδ0 hδ1 A hmeas hindep hiso hsg hm).reindexRows e

/-- **Literal `log(k / (ε δ))` and `d^(C' d)` corollary of `thm: main thm` (`main.tex:738`)**:
whenever `2 ≤ d` and `2 ≤ k / (ε δ)` (which holds in particular for all `k ≥ 2`, or whenever
`ε ≤ 1 / 2`, or whenever `δ ≤ 1 / 2`), the literal bound
`m ≥ d ^ (C' * d) * (k / ε²) * (log (k / (ε δ))) ^ (d + 1)` suffices. -/
theorem khatriRao_ose_literal_log (K : ℝ) (hK : 1 ≤ K) :
    ∃ C' > 0, ∀ {d m k : ℕ} (_ : 2 ≤ d) (_ : 1 ≤ k) (n : Fin d → ℕ)
      (_ : ∀ r, 2 ≤ n r) (_ : k ≤ ∏ r, n r)
      {ε δ : ℝ} (_ : 0 < ε) (_ : ε < 1) (_ : 0 < δ) (_ : δ < 1)
      (_ : 2 ≤ (k : ℝ) / (ε * δ))
      {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (A : (r : Fin d) → Ω → Matrix (Fin (n r)) (Fin m) ℝ)
      (_ : ∀ (r : Fin d) (c : Fin m), Measurable (fun ω (i : Fin (n r)) ↦ A r ω i c))
      (_ : iIndepFun (fun p : Fin d × Fin m ↦ fun ω (i : Fin (n p.1)) ↦ A p.1 ω i p.2) μ)
      (_ : ∀ (r : Fin d) (c : Fin m), IsIsotropicVec (fun ω (i : Fin (n r)) ↦ A r ω i c) μ)
      (_ : ∀ (r : Fin d) (c : Fin m), HasSubgaussianPsi2Vec (fun ω (i : Fin (n r)) ↦ A r ω i c) K μ)
      (_ : ((d : ℝ) ^ (C' * (d : ℝ))) * ((k : ℝ) / ε ^ 2) *
        (Real.log ((k : ℝ) / (ε * δ))) ^ (d + 1) ≤ (m : ℝ)),
      IsObliviousSubspaceEmbedding μ (fun ω ↦ khatriRaoSketch (fun r ↦ A r ω)) ε δ k := by
  obtain ⟨C, hC, hmain⟩ := khatriRao_ose K hK
  -- Since `log(e x) = 1 + log x ≤ (1 + 1 / log 2) log x ≤ 3 log x` for `x ≥ 2`,
  -- `(C d)^(2d) * 3^(d + 1) ≤ d^(C' d)` for `d ≥ 2` with `C' = 2 + 2 log₂(max 1 C) + 4`.
  let C' : ℝ := 2 + 2 * Real.log (max 1 (3 * C)) / Real.log 2 + 2
  have hC'_pos : 0 < C' := by
    have h1 : 0 ≤ Real.log (max 1 (3 * C)) := Real.log_nonneg (le_max_left _ _)
    have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h3 : 0 ≤ 2 * Real.log (max 1 (3 * C)) / Real.log 2 := div_nonneg (by linarith) h2.le
    dsimp only [C']; linarith
  refine ⟨C', hC'_pos, ?_⟩
  intro d m k hd2 hk n hn hkN ε δ hε0 hε1 hδ0 hδ1 h2le Ω _ μ _ A hmeas hindep hiso hsg hm
  refine hmain (by omega) hk n hn hkN hε0 hε1 hδ0 hδ1 A hmeas hindep hiso hsg ?_
  have hd_ge2 : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd2
  have hd_pos : (0 : ℝ) < d := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge : Real.log 2 ≤ Real.log ((k : ℝ) / (ε * δ)) :=
    Real.log_le_log zero_lt_two h2le
  have hlog_nn : 0 ≤ Real.log ((k : ℝ) / (ε * δ)) := hlog2_pos.le.trans hlog_ge
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_shift : Real.log (Real.exp 1 * (k : ℝ) / (ε * δ)) ≤
      3 * Real.log ((k : ℝ) / (ε * δ)) := by
    have hmul : Real.exp 1 * (k : ℝ) / (ε * δ) = Real.exp 1 * ((k : ℝ) / (ε * δ)) := by ring
    rw [hmul, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
    linarith
  have hlog_shift_nn : 0 ≤ Real.log (Real.exp 1 * (k : ℝ) / (ε * δ)) := by
    have hmul : Real.exp 1 * (k : ℝ) / (ε * δ) = Real.exp 1 * ((k : ℝ) / (ε * δ)) := by ring
    rw [hmul, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
    linarith
  have h3_pow : (3 : ℝ) ^ (d + 1) ≤ (3 : ℝ) ^ (2 * d) := by
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h3C_le : 3 * C ≤ (d : ℝ) ^ (Real.log (max 1 (3 * C)) / Real.log 2) := by
    have h1 : (2 : ℝ) ^ (Real.log (max 1 (3 * C)) / Real.log 2) = max 1 (3 * C) := by
      rw [Real.rpow_def_of_pos zero_lt_two, mul_div_cancel₀ _ hlog2_pos.ne',
        Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
    have h2 : (2 : ℝ) ^ (Real.log (max 1 (3 * C)) / Real.log 2) ≤
        (d : ℝ) ^ (Real.log (max 1 (3 * C)) / Real.log 2) :=
      Real.rpow_le_rpow zero_le_two hd_ge2
        (div_nonneg (Real.log_nonneg (le_max_left _ _)) hlog2_pos.le)
    calc 3 * C ≤ max 1 (3 * C) := le_max_right 1 (3 * C)
      _ = (2 : ℝ) ^ (Real.log (max 1 (3 * C)) / Real.log 2) := h1.symm
      _ ≤ (d : ℝ) ^ (Real.log (max 1 (3 * C)) / Real.log 2) := h2
  have hcoeff : (C * (d : ℝ)) ^ (2 * d) * (3 : ℝ) ^ (d + 1) ≤ (d : ℝ) ^ (C' * (d : ℝ)) := by
    calc (C * (d : ℝ)) ^ (2 * d) * (3 : ℝ) ^ (d + 1)
        ≤ (C * (d : ℝ)) ^ (2 * d) * (3 : ℝ) ^ (2 * d) :=
          mul_le_mul_of_nonneg_left h3_pow (by positivity)
      _ = (3 * C * (d : ℝ)) ^ (2 * d) := by rw [← mul_pow]; ring_nf
      _ ≤ ((d : ℝ) ^ (Real.log (max 1 (3 * C)) / Real.log 2) * (d : ℝ)) ^ (2 * d) := by
          gcongr
      _ = (d : ℝ) ^ (((Real.log (max 1 (3 * C)) / Real.log 2) + 1) * (2 * (d : ℝ))) := by
          rw [← Real.rpow_add_one hd_pos.ne', ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
          push_cast; ring_nf
      _ ≤ (d : ℝ) ^ (C' * (d : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by linarith)
          dsimp only [C']
          have heq : (Real.log (max 1 (3 * C)) / Real.log 2 + 1) * (2 * (d : ℝ)) =
              (2 + 2 * Real.log (max 1 (3 * C)) / Real.log 2) * (d : ℝ) := by ring
          rw [heq]
          nlinarith only [hd_pos]
  calc (C * (d : ℝ)) ^ (2 * d) * ((k : ℝ) / ε ^ 2) *
        (Real.log (Real.exp 1 * (k : ℝ) / (ε * δ))) ^ (d + 1)
      ≤ (C * (d : ℝ)) ^ (2 * d) * ((k : ℝ) / ε ^ 2) *
          (3 * Real.log ((k : ℝ) / (ε * δ))) ^ (d + 1) := by
        gcongr
    _ = ((C * (d : ℝ)) ^ (2 * d) * (3 : ℝ) ^ (d + 1)) * ((k : ℝ) / ε ^ 2) *
          (Real.log ((k : ℝ) / (ε * δ))) ^ (d + 1) := by
        rw [mul_pow]; ring
    _ ≤ ((d : ℝ) ^ (C' * (d : ℝ))) * ((k : ℝ) / ε ^ 2) *
          (Real.log ((k : ℝ) / (ε * δ))) ^ (d + 1) := by
        gcongr
    _ ≤ (m : ℝ) := hm

end Papers.arxiv_2608_28094
