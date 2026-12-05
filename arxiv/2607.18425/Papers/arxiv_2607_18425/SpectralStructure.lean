module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Marinescu, "Mutual Information
   second order expansion is the Pearson's chi-square statistic", arXiv:2607.18425,
   https://arxiv.org/abs/2607.18425. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18425.Defs
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.Multinomial.Moments
public import TauCeti.Probability.Moments.Covariance
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Spectral Structure and Exact Finite-Sample Moments of the Quadratic Form

Formalizes the multinomial covariance identification (`covMatrix_scaledEmpiricalDiff_eq`,
`posSemidef_multinomialCovMatrix`), the Section 3 independence spectral collapse of
$\Sigma^{1/2} H \Sigma^{1/2}$ (`mul_miHessian_apply`, `mul_miHessian_idempotent`,
`miHessian_mul_idempotent`, `sandwich_miHessian_idempotent`,
`eigenvalues_sandwich_miHessian_eq_zero_or_one`, `trace_miHessian_mul_covMatrix_eq`,
`card_filter_eigenvalues_sandwich_eq`), and the Section 2 Theorem 1 exact finite-sample
expectation and variance of $B_n$ (`integral_quadFormStat_eq_trace`, `variance_quadFormStat_eq`,
`tendsto_variance_quadFormStat`, `isBigO_variance_quadFormStat_sub`).
-/

@[expose] public section

noncomputable section

open Asymptotics Convexity Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2607_18425

section CovarianceIdentification

variable {I J : ℕ} [NeZero I] [NeZero J]

/-- Centered and $\sqrt{n}$-scaled empirical cell-frequency vector
$\sqrt{n}(\hat{\bm{p}}_n - \bm{p})$ restricted to the $(IJ - 1)$ reduced cells. -/
def scaledEmpiricalDiff (n : ℕ) (p : Fin I × Fin J → ℝ)
    (counts : Fin I × Fin J → ℕ) : EuclideanSpace ℝ (ReducedCell I J) :=
  (√(n : ℝ)) • WithLp.toLp 2 (restrictCell (empiricalTable n counts - p))

/-- Definitional unfolding of `scaledEmpiricalDiff`. -/
theorem scaledEmpiricalDiff_def (n : ℕ) (p : Fin I × Fin J → ℝ)
    (counts : Fin I × Fin J → ℕ) :
    scaledEmpiricalDiff n p counts =
      (√(n : ℝ)) • WithLp.toLp 2 (restrictCell (empiricalTable n counts - p)) :=
  rfl

/-- Coordinate evaluation of `scaledEmpiricalDiff`. -/
@[simp]
theorem scaledEmpiricalDiff_apply (n : ℕ) (p : Fin I × Fin J → ℝ)
    (counts : Fin I × Fin J → ℕ) (a : ReducedCell I J) :
    scaledEmpiricalDiff n p counts a = √(n : ℝ) * ((counts a.1 : ℝ) / (n : ℝ) - p a.1) := by
  simp [scaledEmpiricalDiff_def, restrictCell_apply, empiricalTable_apply]

private theorem measurable_scaledEmpiricalDiff (n : ℕ) (p : Fin I × Fin J → ℝ) :
    Measurable (scaledEmpiricalDiff n p) :=
  Measurable.const_smul
    ((WithLp.measurable_toLp 2 (ReducedCell I J → ℝ)).comp
      (Measurable.of_eval (α := Fin I × Fin J → ℕ) fun a ↦
        ((measurable_from_nat.comp (measurable_pi_apply a.1)).div_const _).sub measurable_const))
    (√(n : ℝ))

/-- The covariance matrix of the $\sqrt{n}$-scaled centered empirical frequency vector under
the multinomial law equals `multinomialCovMatrix p` for every positive sample size `n`. -/
theorem covMatrix_scaledEmpiricalDiff_eq {n : ℕ} (hn : 0 < n) {p : Fin I × Fin J → ℝ}
    (hp : IsJointProbTable p) :
    TauCeti.covMatrix
      ((multinomialMeasure n (toStdSimplex p hp.1 hp.2)).map (scaledEmpiricalDiff n p)) =
      multinomialCovMatrix p := by
  classical
  let q := toStdSimplex p hp.1 hp.2
  let _ := isProbabilityMeasure_multinomialMeasure n q
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set c : ℝ := √(n : ℝ) / (n : ℝ)
  have hcc : (n : ℝ) * (c * c) = 1 := by
    have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
    calc (n : ℝ) * (c * c) = (n : ℝ) * ((√(n : ℝ) * √(n : ℝ)) / ((n : ℝ) * (n : ℝ))) := by
          simp only [c]; ring
      _ = 1 := by rw [hsq]; field_simp [hn0]
  ext a b
  rw [TauCeti.covMatrix_apply,
    covariance_map (by fun_prop) (by fun_prop) (measurable_scaledEmpiricalDiff n p).aemeasurable]
  have hfun (x : ReducedCell I J) :
      ((fun z : EuclideanSpace ℝ (ReducedCell I J) ↦ z x) ∘ scaledEmpiricalDiff n p) =
        fun counts : Fin I × Fin J → ℕ ↦ (counts x.1 : ℝ) * c - √(n : ℝ) * p x.1 := by
    ext counts; simp only [Function.comp_apply, scaledEmpiricalDiff_apply, c]; ring
  rw [hfun a, hfun b, covariance_sub_const_left (integrable_multinomialMeasure _ n q) _,
    covariance_sub_const_right (integrable_multinomialMeasure _ n q) _,
    covariance_mul_const_left c, covariance_mul_const_right c,
    TauCeti.Probability.covariance_cast_apply_multinomialMeasure n q a.1 b.1]
  simp only [q, toStdSimplex_weights_apply, Subtype.ext_iff, multinomialCovMatrix_apply]
  calc (n : ℝ) * ((if a.1 = b.1 then p a.1 else 0) - p a.1 * p b.1) * c * c
      = ((if a.1 = b.1 then p a.1 else 0) - p a.1 * p b.1) * ((n : ℝ) * (c * c)) := by ring
    _ = (if a.1 = b.1 then p a.1 else 0) - p a.1 * p b.1 := by rw [hcc, mul_one]

/-- The reduced multinomial covariance matrix `multinomialCovMatrix p` is positive
semidefinite for every joint probability table `p`. -/
theorem posSemidef_multinomialCovMatrix {p : Fin I × Fin J → ℝ} (hp : IsJointProbTable p) :
    (multinomialCovMatrix p).PosSemidef := by
  let q := toStdSimplex p hp.1 hp.2
  let _ := isProbabilityMeasure_multinomialMeasure 1 q
  have hmeas : Measurable (scaledEmpiricalDiff 1 p) := measurable_scaledEmpiricalDiff 1 p
  have hmem : MemLp id 2 ((multinomialMeasure 1 q).map (scaledEmpiricalDiff 1 p)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hmeas.aemeasurable).2
      ((memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).2
        (integrable_multinomialMeasure _ 1 q))
  rw [← covMatrix_scaledEmpiricalDiff_eq Nat.zero_lt_one hp]
  exact TauCeti.posSemidef_covMatrix _ hmem

/-- Symmetry of `multinomialCovMatrix p`. -/
theorem isSymm_multinomialCovMatrix (p : Fin I × Fin J → ℝ) :
    (multinomialCovMatrix p).IsSymm := by
  classical
  ext a b; simp only [Matrix.transpose_apply, multinomialCovMatrix_apply]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, Ne.symm hab, mul_comm]

/-- Symmetry of `miHessian p`. -/
theorem isSymm_miHessian (p : Fin I × Fin J → ℝ) : (miHessian p).IsSymm := by
  classical
  ext a b
  simp only [Matrix.transpose_apply, miHessian_def, Matrix.add_apply,
    hessianA_apply, hessianB_apply, hessianC_apply]
  by_cases hab : a = b
  · subst hab; simp
  · by_cases h1 : a.1.1 = b.1.1 <;> by_cases h2 : a.1.2 = b.1.2 <;>
      simp [hab, Ne.symm hab, h1, h2, eq_comm] <;> ring

end CovarianceIdentification

section IndependenceSpectralCollapse

variable {I J : ℕ} [NeZero I] [NeZero J]

private lemma lastCell_fst : (lastCell I J).1 = lastRow I := rfl
private lemma lastCell_snd : (lastCell I J).2 = lastCol J := rfl

private lemma sum_reducedCell_eq_sub_lastCell (f : Fin I × Fin J → ℝ) :
    ∑ a : ReducedCell I J, f a.1 = (∑ c : Fin I × Fin J, f c) - f (lastCell I J) := by
  have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ (lastCell I J))
  have herase : ∑ c ∈ Finset.univ.erase (lastCell I J), f c = ∑ a : ReducedCell I J, f a.1 :=
    Finset.sum_bij (fun c hc ↦ ⟨c, (Finset.mem_erase.mp hc).1⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
      (fun a _ ↦ ⟨a.1, Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩, rfl⟩) (fun _ _ ↦ rfl)
  linarith

private lemma miHessian_mulVec_apply {p : Fin I × Fin J → ℝ} (v : ReducedCell I J → ℝ)
    (b : ReducedCell I J) :
    let w := tangentExtend v
    let ψ : Fin I × Fin J → ℝ := fun c ↦
      w c / p c - rowMarginal w c.1 / rowMarginal p c.1 - colMarginal w c.2 / colMarginal p c.2
    ((miHessian p).mulVec v) b = ψ b.1 - ψ (lastCell I J) := by
  classical
  intro w ψ
  have hw_sum : ∑ c : Fin I × Fin J, w c = 0 := sum_affineLift 0 v
  have hw_last : w (lastCell I J) = - ∑ d : ReducedCell I J, v d := by
    calc w (lastCell I J) = affineLift 0 v (lastCell I J) := rfl
      _ = - ∑ d : ReducedCell I J, v d := by rw [affineLift_lastCell, zero_sub]
  have hw_coe (d : ReducedCell I J) : w d.1 = v d := affineLift_coe 0 v d
  have hrow_sum (r : Fin I) :
      ∑ d : ReducedCell I J, (if d.1.1 = r then (1 : ℝ) else 0) * v d =
        rowMarginal w r - (if (lastCell I J).1 = r then w (lastCell I J) else 0) := by
    have h1 := sum_reducedCell_eq_sub_lastCell
      (fun c : Fin I × Fin J ↦ (if c.1 = r then (1 : ℝ) else 0) * w c)
    have h2 : ∑ c : Fin I × Fin J, (if c.1 = r then (1 : ℝ) else 0) * w c = rowMarginal w r := by
      rw [Fintype.sum_prod_type, rowMarginal_def w r, Finset.sum_eq_single r]
      · simp
      · intro i _ hir; simp [hir]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [hw_coe] at h1; rw [h1, h2]; split_ifs <;> ring
  have hcol_sum (q : Fin J) :
      ∑ d : ReducedCell I J, (if d.1.2 = q then (1 : ℝ) else 0) * v d =
        colMarginal w q - (if (lastCell I J).2 = q then w (lastCell I J) else 0) := by
    have h1 := sum_reducedCell_eq_sub_lastCell
      (fun c : Fin I × Fin J ↦ (if c.2 = q then (1 : ℝ) else 0) * w c)
    have h2 : ∑ c : Fin I × Fin J, (if c.2 = q then (1 : ℝ) else 0) * w c = colMarginal w q := by
      rw [Fintype.sum_prod_type_right, colMarginal_def w q, Finset.sum_eq_single q]
      · simp
      · intro j _ hjq; simp [hjq]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [hw_coe] at h1; rw [h1, h2]; split_ifs <;> ring
  simp only [Matrix.mulVec, dotProduct, miHessian_def, Matrix.add_apply,
    hessianA_apply, hessianB_apply, hessianC_apply]
  rw [← lastCell_fst (I := I) (J := J), ← lastCell_snd (I := I) (J := J)]
  have hsplit (d : ReducedCell I J) :
      ((if b = d then (p b.1)⁻¹ else 0) -
        (if b.1.1 = d.1.1 then (rowMarginal p b.1.1)⁻¹ else 0) -
        (if b.1.2 = d.1.2 then (colMarginal p b.1.2)⁻¹ else 0) +
        ((p (lastCell I J))⁻¹ - (rowMarginal p (lastCell I J).1)⁻¹ -
          (colMarginal p (lastCell I J).2)⁻¹ +
          (if d.1.1 = (lastCell I J).1 then (rowMarginal p (lastCell I J).1)⁻¹ else 0) +
          (if d.1.2 = (lastCell I J).2 then (colMarginal p (lastCell I J).2)⁻¹ else 0)) +
        ((if b.1.1 = (lastCell I J).1 then (rowMarginal p (lastCell I J).1)⁻¹ else 0) +
          (if b.1.2 = (lastCell I J).2 then (colMarginal p (lastCell I J).2)⁻¹ else 0))) *
        v d =
      (if b = d then (p b.1)⁻¹ * v d else 0) -
        (rowMarginal p b.1.1)⁻¹ * ((if d.1.1 = b.1.1 then (1 : ℝ) else 0) * v d) -
        (colMarginal p b.1.2)⁻¹ * ((if d.1.2 = b.1.2 then (1 : ℝ) else 0) * v d) +
        (rowMarginal p (lastCell I J).1)⁻¹ *
          ((if d.1.1 = (lastCell I J).1 then (1 : ℝ) else 0) * v d) +
        (colMarginal p (lastCell I J).2)⁻¹ *
          ((if d.1.2 = (lastCell I J).2 then (1 : ℝ) else 0) * v d) +
        ((p (lastCell I J))⁻¹ - (rowMarginal p (lastCell I J).1)⁻¹ -
          (colMarginal p (lastCell I J).2)⁻¹ +
          (if b.1.1 = (lastCell I J).1 then (rowMarginal p (lastCell I J).1)⁻¹ else 0) +
          (if b.1.2 = (lastCell I J).2 then (colMarginal p (lastCell I J).2)⁻¹ else 0)) *
        v d := by
    have h1 : (if b = d then (p b.1)⁻¹ else 0) * v d =
        if b = d then (p b.1)⁻¹ * v d else 0 := by split_ifs <;> ring
    have h2 : (if b.1.1 = d.1.1 then (rowMarginal p b.1.1)⁻¹ else 0) * v d =
        (rowMarginal p b.1.1)⁻¹ * ((if d.1.1 = b.1.1 then (1 : ℝ) else 0) * v d) := by
      by_cases h : b.1.1 = d.1.1 <;> simp [h, eq_comm]
    have h3 : (if b.1.2 = d.1.2 then (colMarginal p b.1.2)⁻¹ else 0) * v d =
        (colMarginal p b.1.2)⁻¹ * ((if d.1.2 = b.1.2 then (1 : ℝ) else 0) * v d) := by
      by_cases h : b.1.2 = d.1.2 <;> simp [h, eq_comm]
    have h4 : (if d.1.1 = (lastCell I J).1 then (rowMarginal p (lastCell I J).1)⁻¹ else 0) * v d =
        (rowMarginal p (lastCell I J).1)⁻¹ *
          ((if d.1.1 = (lastCell I J).1 then (1 : ℝ) else 0) * v d) := by split_ifs <;> ring
    have h5 : (if d.1.2 = (lastCell I J).2 then (colMarginal p (lastCell I J).2)⁻¹ else 0) * v d =
        (colMarginal p (lastCell I J).2)⁻¹ *
          ((if d.1.2 = (lastCell I J).2 then (1 : ℝ) else 0) * v d) := by split_ifs <;> ring
    simp only [sub_mul, add_mul, h1, h2, h3, h4, h5]; ring
  rw [Finset.sum_congr rfl fun d _ ↦ hsplit d,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    hrow_sum b.1.1, hcol_sum b.1.2, hrow_sum (lastCell I J).1, hcol_sum (lastCell I J).2,
    ← hw_coe b]
  simp only [Finset.mem_univ, ite_true]
  have hsum_v : ∑ d : ReducedCell I J, v d = - w (lastCell I J) := by linarith
  rw [hsum_v]; simp only [ψ, div_eq_mul_inv]
  by_cases hb1 : b.1.1 = (lastCell I J).1
  · by_cases hb2 : b.1.2 = (lastCell I J).2
    · simp only [hb1, hb2, ite_true]; ring
    · simp only [hb1, hb2, Ne.symm hb2, ite_true, ite_false]; ring
  · by_cases hb2 : b.1.2 = (lastCell I J).2
    · simp only [hb1, Ne.symm hb1, hb2, ite_true, ite_false]; ring
    · simp only [hb1, Ne.symm hb1, hb2, Ne.symm hb2, ite_false]; ring

private lemma covMatrix_mul_miHessian_apply_pos {p : Fin I × Fin J → ℝ}
    (hp : IsPosJointProbTable p) (v : ReducedCell I J → ℝ) (a : ReducedCell I J) :
    ((multinomialCovMatrix p * miHessian p).mulVec v) a =
      tangentExtend v a.1 -
        (p a.1 / rowMarginal p a.1.1) * rowMarginal (tangentExtend v) a.1.1 -
        (p a.1 / colMarginal p a.1.2) * colMarginal (tangentExtend v) a.1.2 := by
  let w := tangentExtend v
  let ψ : Fin I × Fin J → ℝ := fun c ↦
    w c / p c - rowMarginal w c.1 / rowMarginal p c.1 - colMarginal w c.2 / colMarginal p c.2
  have hz (b : ReducedCell I J) : ((miHessian p).mulVec v) b = ψ b.1 - ψ (lastCell I J) :=
    miHessian_mulVec_apply v b
  have hpsi_sum : ∑ c : Fin I × Fin J, p c * ψ c = 0 := by
    have hterm (c : Fin I × Fin J) : p c * ψ c =
        w c - p c * (rowMarginal w c.1 / rowMarginal p c.1) -
          p c * (colMarginal w c.2 / colMarginal p c.2) := by
      simp only [ψ]; rw [mul_sub, mul_sub, mul_div_cancel₀ _ (hp.1 c).ne']
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hrow_tot : ∑ c : Fin I × Fin J, p c * (rowMarginal w c.1 / rowMarginal p c.1) = 0 := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.sum_mul, ← rowMarginal_def,
        mul_div_cancel₀ _ (rowMarginal_pos hp.1 _).ne']
      rw [sum_rowMarginal, sum_affineLift]
    have hcol_tot : ∑ c : Fin I × Fin J, p c * (colMarginal w c.2 / colMarginal p c.2) = 0 := by
      rw [Fintype.sum_prod_type_right]
      simp_rw [← Finset.sum_mul, ← colMarginal_def,
        mul_div_cancel₀ _ (colMarginal_pos hp.1 _).ne']
      rw [sum_colMarginal, sum_affineLift]
    rw [sum_affineLift, hrow_tot, hcol_tot, sub_zero, sub_zero]
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
  simp_rw [hz, multinomialCovMatrix_apply]
  have hsplit (b : ReducedCell I J) :
      ((if a = b then p a.1 else 0) - p a.1 * p b.1) * (ψ b.1 - ψ (lastCell I J)) =
      (if a = b then p a.1 * (ψ a.1 - ψ (lastCell I J)) else 0) -
        p a.1 * (p b.1 * ψ b.1) + p a.1 * ψ (lastCell I J) * p b.1 := by
    by_cases hab : a = b
    · subst hab; simp; ring
    · simp [hab]; ring
  rw [Finset.sum_congr rfl fun b _ ↦ hsplit b]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_reducedCell_eq_sub_lastCell (fun c ↦ p c * ψ c),
    sum_reducedCell_eq_sub_lastCell p, hpsi_sum, hp.2]
  have hpa : p a.1 * ψ a.1 =
      w a.1 - (p a.1 / rowMarginal p a.1.1) * rowMarginal w a.1.1 -
        (p a.1 / colMarginal p a.1.2) * colMarginal w a.1.2 := by
    simp only [ψ]; rw [mul_sub, mul_sub, mul_div_cancel₀ _ (hp.1 a.1).ne']; ring
  linarith

/-- Under independence $p_{ij} = p_{i*}p_{*j}$, the product $\Sigma H$ acts on reduced tangent
vectors by subtracting the row and column marginal projections. -/
theorem mul_miHessian_apply {p : Fin I × Fin J → ℝ} (hp : IsPosJointProbTable p)
    (hind : ∀ c, p c = indepTable p c) (v : ReducedCell I J → ℝ) (a : ReducedCell I J) :
    ((multinomialCovMatrix p * miHessian p).mulVec v) a =
      tangentExtend v a.1 -
        rowMarginal p a.1.1 * colMarginal (tangentExtend v) a.1.2 -
        colMarginal p a.1.2 * rowMarginal (tangentExtend v) a.1.1 := by
  have hpa : p a.1 = rowMarginal p a.1.1 * colMarginal p a.1.2 := by
    simpa [indepTable_def] using hind a.1
  rw [covMatrix_mul_miHessian_apply_pos hp v a, hpa,
    mul_div_cancel_left₀ _ (rowMarginal_pos hp.1 a.1.1).ne',
    mul_div_cancel_right₀ _ (colMarginal_pos hp.1 a.1.2).ne']; ring

/-- Under independence, $\Sigma H$ is idempotent: $(\Sigma H)^2 = \Sigma H$. -/
theorem mul_miHessian_idempotent {p : Fin I × Fin J → ℝ} (hp : IsPosJointProbTable p)
    (hind : ∀ c, p c = indepTable p c) :
    (multinomialCovMatrix p * miHessian p) ^ 2 = multinomialCovMatrix p * miHessian p := by
  classical
  set M := multinomialCovMatrix p * miHessian p
  have hvec (v : ReducedCell I J → ℝ) : M.mulVec (M.mulVec v) = M.mulVec v := by
    let w := tangentExtend v
    let w' : Fin I × Fin J → ℝ := fun c ↦
      w c - rowMarginal p c.1 * colMarginal w c.2 - colMarginal p c.2 * rowMarginal w c.1
    have hrowp : ∑ i : Fin I, rowMarginal p i = 1 := by rw [sum_rowMarginal, hp.2]
    have hcolp : ∑ j : Fin J, colMarginal p j = 1 := by rw [sum_colMarginal, hp.2]
    have hroww : ∑ i : Fin I, rowMarginal w i = 0 := by rw [sum_rowMarginal, sum_affineLift]
    have hcolw : ∑ j : Fin J, colMarginal w j = 0 := by rw [sum_colMarginal, sum_affineLift]
    have hw'_sum : ∑ c : Fin I × Fin J, w' c = 0 := by
      simp only [w', Finset.sum_sub_distrib, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← rowMarginal_def]
      rw [sum_rowMarginal, sum_affineLift, hrowp, hcolw, hcolp]; simp [hroww]
    have hMv : M.mulVec v = restrictCell w' := by ext a; exact mul_miHessian_apply hp hind v a
    have htan : tangentExtend (M.mulVec v) = w' := by
      rw [hMv]; exact tangentExtend_restrictCell hw'_sum
    have hrow_w' (i : Fin I) : rowMarginal w' i = 0 := by
      simp only [rowMarginal_def, w', Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hcolw, hcolp]; ring
    have hcol_w' (j : Fin J) : colMarginal w' j = 0 := by
      simp only [colMarginal_def, w', Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hrowp, hroww]; ring
    ext a; rw [mul_miHessian_apply hp hind (M.mulVec v) a, htan, hrow_w', hcol_w', hMv]; simp
  rw [sq]; ext a b
  simpa [Matrix.mulVec_mulVec, Matrix.mulVec, Matrix.mul_apply, dotProduct, Pi.single_apply] using
    congr_fun (hvec (Pi.single b 1)) a

/-- Under independence, $H \Sigma$ is idempotent: $(H \Sigma)^2 = H \Sigma$. -/
theorem miHessian_mul_idempotent {p : Fin I × Fin J → ℝ} (hp : IsPosJointProbTable p)
    (hind : ∀ c, p c = indepTable p c) :
    (miHessian p * multinomialCovMatrix p) ^ 2 = miHessian p * multinomialCovMatrix p := by
  have htr : (miHessian p * multinomialCovMatrix p)ᵀ = multinomialCovMatrix p * miHessian p := by
    rw [Matrix.transpose_mul, (isSymm_miHessian p).eq, (isSymm_multinomialCovMatrix p).eq]
  apply Matrix.transpose_inj.mp
  rw [sq, Matrix.transpose_mul, htr, ← sq, mul_miHessian_idempotent hp hind]

/-- Under independence, the symmetric sandwich $\Sigma^{1/2} H \Sigma^{1/2}$ is idempotent:
$(\Sigma^{1/2} H \Sigma^{1/2})^2 = \Sigma^{1/2} H \Sigma^{1/2}$. -/
theorem sandwich_miHessian_idempotent {p : Fin I × Fin J → ℝ} (hp : IsPosJointProbTable p)
    (hind : ∀ c, p c = indepTable p c) :
    (CFC.sqrt (multinomialCovMatrix p) * miHessian p * CFC.sqrt (multinomialCovMatrix p)) ^ 2 =
      CFC.sqrt (multinomialCovMatrix p) * miHessian p * CFC.sqrt (multinomialCovMatrix p) := by
  classical
  set S := multinomialCovMatrix p
  set H := miHessian p
  set R := CFC.sqrt S
  set B := R * H * R
  have hS : S.PosSemidef := posSemidef_multinomialCovMatrix hp.isJointProbTable
  have hRsq : R * R = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  have hHS2 : (H * S) ^ 2 = H * S := miHessian_mul_idempotent hp hind
  have hBpow : ∀ k : ℕ, B ^ (k + 1) = R * ((H * S) ^ k * H) * R := by
    intro k; induction k with
    | zero => simp [B]
    | succ k ih =>
      calc B ^ (k + 2) = B ^ (k + 1) * B := pow_succ B (k + 1)
        _ = (R * ((H * S) ^ k * H) * R) * (R * H * R) := by rw [ih]
        _ = R * ((H * S) ^ k * H * (R * R) * H) * R := by simp only [Matrix.mul_assoc]
        _ = R * ((H * S) ^ (k + 1) * H) * R := by
            rw [hRsq, pow_succ]; simp only [Matrix.mul_assoc]
  have hBpow_tr (k : ℕ) : (B ^ (k + 1)).trace = (H * S).trace := by
    rw [hBpow, hS.trace_sqrt_mul_mul_sqrt]
    induction k with
    | zero => simp
    | succ k ih =>
      have hmul : (H * S) ^ (k + 1) * H * S = (H * S) ^ k * H * S * (H * S) := by
        rw [pow_succ]; simp only [Matrix.mul_assoc]
      calc ((H * S) ^ (k + 1) * H * S).trace
          = ((H * S) ^ k * (H * S) * (H * S)).trace := by
              rw [hmul]; simp only [Matrix.mul_assoc]
        _ = ((H * S) ^ k * ((H * S) ^ 2)).trace := by rw [sq]; simp only [Matrix.mul_assoc]
        _ = ((H * S) ^ k * H * S).trace := by rw [hHS2]; simp only [Matrix.mul_assoc]
        _ = (H * S).trace := ih
  have hHherm : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (isSymm_miHessian p)
  have hBsymm : Bᵀ = B :=
    (Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_sqrt_mul_mul_sqrt S hHherm)).eq
  set D := B ^ 2 - B
  have hDsymm : Dᵀ = D := by simp only [D, sq, Matrix.transpose_sub, Matrix.transpose_mul, hBsymm]
  have hDsq_tr : (D * D).trace = 0 := by
    have hDsq : D * D = B ^ 4 - B ^ 3 - B ^ 3 + B ^ 2 := by dsimp only [D]; noncomm_ring
    rw [hDsq, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      hBpow_tr 3, hBpow_tr 2, hBpow_tr 1]; ring
  have hDsum : ∑ a : ReducedCell I J, ∑ b : ReducedCell I J, D a b ^ 2 = 0 := by
    rw [← hDsq_tr]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hba : D b a = D a b := congr_fun (congr_fun hDsymm a) b
    simp only [hba, sq]
  ext a b
  have ha := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
    Finset.sum_nonneg fun y _ ↦ sq_nonneg (D x y)).mp hDsum a (Finset.mem_univ a)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ sq_nonneg (D a y)).mp ha b (Finset.mem_univ b)))

/-- Every eigenvalue of the symmetric sandwich $\Sigma^{1/2} H \Sigma^{1/2}$ under independence
is either `0` or `1`. -/
theorem eigenvalues_sandwich_miHessian_eq_zero_or_one {p : Fin I × Fin J → ℝ}
    (hp : IsPosJointProbTable p) (hind : ∀ c, p c = indepTable p c)
    (hB : (CFC.sqrt (multinomialCovMatrix p) * miHessian p *
      CFC.sqrt (multinomialCovMatrix p)).IsHermitian)
    (j : ReducedCell I J) :
    hB.eigenvalues j = 0 ∨ hB.eigenvalues j = 1 := by
  classical
  set B := CFC.sqrt (multinomialCovMatrix p) * miHessian p * CFC.sqrt (multinomialCovMatrix p)
  set v : ReducedCell I J → ℝ := ⇑(hB.eigenvectorBasis j)
  have hv : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (hB.eigenvectorBasis.orthonormal.ne_zero j)
  have heig : B.mulVec v = hB.eigenvalues j • v := hB.mulVec_eigenvectorBasis j
  have heig2 : (hB.eigenvalues j ^ 2) • v = hB.eigenvalues j • v := by
    calc (hB.eigenvalues j ^ 2) • v
        = hB.eigenvalues j • (hB.eigenvalues j • v) := by rw [sq, mul_smul]
      _ = hB.eigenvalues j • B.mulVec v := by rw [heig]
      _ = B.mulVec (hB.eigenvalues j • v) := (Matrix.mulVec_smul B (hB.eigenvalues j) v).symm
      _ = B.mulVec (B.mulVec v) := by rw [heig]
      _ = (B ^ 2).mulVec v := by rw [sq, Matrix.mulVec_mulVec]
      _ = B.mulVec v := by rw [sandwich_miHessian_idempotent hp hind]
      _ = hB.eigenvalues j • v := heig
  have hsq : hB.eigenvalues j ^ 2 = hB.eigenvalues j := smul_left_injective ℝ hv heig2
  rcases mul_eq_zero.mp (by linarith : hB.eigenvalues j * (hB.eigenvalues j - 1) = 0) with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- Under independence, the trace $\mathrm{tr}(H\Sigma)$ equals $(I - 1)(J - 1)$. -/
theorem trace_miHessian_mul_covMatrix_eq {p : Fin I × Fin J → ℝ}
    (hp : IsPosJointProbTable p) (hind : ∀ c, p c = indepTable p c) :
    (miHessian p * multinomialCovMatrix p).trace = ((I - 1) * (J - 1) : ℝ) := by
  classical
  rw [Matrix.trace_mul_comm]
  set M := multinomialCovMatrix p * miHessian p
  have hdiag (a : ReducedCell I J) : M a a =
      1 - rowMarginal p a.1.1 * (1 - (if a.1.2 = (lastCell I J).2 then (1 : ℝ) else 0)) -
        colMarginal p a.1.2 * (1 - (if a.1.1 = (lastCell I J).1 then (1 : ℝ) else 0)) := by
    let e : ReducedCell I J → ℝ := Pi.single a 1
    let w := tangentExtend e
    have hw_apply (c : Fin I × Fin J) :
        w c = (if c = a.1 then (1 : ℝ) else 0) - (if c = lastCell I J then (1 : ℝ) else 0) := by
      by_cases hc : c = lastCell I J
      · subst hc
        calc w (lastCell I J) = affineLift 0 e (lastCell I J) := rfl
          _ = - ∑ d : ReducedCell I J, e d := by rw [affineLift_lastCell, zero_sub]
          _ = (if lastCell I J = a.1 then (1 : ℝ) else 0) -
                (if lastCell I J = lastCell I J then (1 : ℝ) else 0) := by simp [e, a.2.symm]
      · by_cases hca : c = a.1
        · calc w c = affineLift 0 e (⟨c, hc⟩ : ReducedCell I J).1 := rfl
            _ = e ⟨c, hc⟩ := affineLift_coe 0 e ⟨c, hc⟩
            _ = (if c = a.1 then (1 : ℝ) else 0) -
                  (if c = lastCell I J then (1 : ℝ) else 0) := by simp [e, hca, a.2]
        · have hne : (⟨c, hc⟩ : ReducedCell I J) ≠ a := fun h ↦ hca (congr_arg Subtype.val h)
          calc w c = affineLift 0 e (⟨c, hc⟩ : ReducedCell I J).1 := rfl
            _ = e ⟨c, hc⟩ := affineLift_coe 0 e ⟨c, hc⟩
            _ = (if c = a.1 then (1 : ℝ) else 0) -
                  (if c = lastCell I J then (1 : ℝ) else 0) := by simp [e, hne, hca, hc]
    have hrow_w : rowMarginal w a.1.1 = 1 - (if a.1.1 = (lastCell I J).1 then (1 : ℝ) else 0) := by
      simp only [rowMarginal_def, hw_apply, Finset.sum_sub_distrib]
      have h1 : ∑ j : Fin J, (if (a.1.1, j) = a.1 then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single a.1.2] <;> simp [Prod.ext_iff]
      have h2 : ∑ j : Fin J, (if (a.1.1, j) = lastCell I J then (1 : ℝ) else 0) =
          if a.1.1 = (lastCell I J).1 then (1 : ℝ) else 0 := by
        by_cases hr : a.1.1 = (lastCell I J).1
        · simp only [hr, ite_true]
          rw [Finset.sum_eq_single (lastCell I J).2] <;> simp [Prod.ext_iff]
        · simp only [hr, ite_false]
          exact Finset.sum_eq_zero fun j _ ↦ by simp [Prod.ext_iff, hr]
      rw [h1, h2]
    have hcol_w : colMarginal w a.1.2 = 1 - (if a.1.2 = (lastCell I J).2 then (1 : ℝ) else 0) := by
      simp only [colMarginal_def, hw_apply, Finset.sum_sub_distrib]
      have h1 : ∑ i : Fin I, (if (i, a.1.2) = a.1 then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single a.1.1] <;> simp [Prod.ext_iff]
      have h2 : ∑ i : Fin I, (if (i, a.1.2) = lastCell I J then (1 : ℝ) else 0) =
          if a.1.2 = (lastCell I J).2 then (1 : ℝ) else 0 := by
        by_cases hc : a.1.2 = (lastCell I J).2
        · simp only [hc, ite_true]
          rw [Finset.sum_eq_single (lastCell I J).1] <;> simp [Prod.ext_iff]
        · simp only [hc, ite_false]
          exact Finset.sum_eq_zero fun i _ ↦ by simp [Prod.ext_iff, hc]
      rw [h1, h2]
    have hmul : (M.mulVec e) a = M a a := by simp [Matrix.mulVec, dotProduct, e, Pi.single_apply]
    have hwa : tangentExtend e a.1 = 1 := (affineLift_coe 0 e a).trans (Pi.single_eq_same a 1)
    change rowMarginal (tangentExtend e) a.1.1 = _ at hrow_w
    change colMarginal (tangentExtend e) a.1.2 = _ at hcol_w
    rw [← hmul, mul_miHessian_apply hp hind e a, hwa, hrow_w, hcol_w]
  simp only [Matrix.trace, Matrix.diag_apply, hdiag]
  rw [sum_reducedCell_eq_sub_lastCell
    (fun c : Fin I × Fin J ↦
      1 - rowMarginal p c.1 * (1 - (if c.2 = (lastCell I J).2 then (1 : ℝ) else 0)) -
        colMarginal p c.2 * (1 - (if c.1 = (lastCell I J).1 then (1 : ℝ) else 0)))]
  have hlast : (1 : ℝ) -
      rowMarginal p (lastCell I J).1 *
        (1 - (if (lastCell I J).2 = (lastCell I J).2 then 1 else 0)) -
      colMarginal p (lastCell I J).2 *
        (1 - (if (lastCell I J).1 = (lastCell I J).1 then 1 else 0)) = 1 := by simp
  have hsumJ : ∑ j : Fin J, (1 - (if j = (lastCell I J).2 then (1 : ℝ) else 0)) = (J : ℝ) - 1 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsumI : ∑ i : Fin I, (1 - (if i = (lastCell I J).1 then (1 : ℝ) else 0)) = (I : ℝ) - 1 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hlast, Fintype.sum_prod_type]; simp_rw [Finset.sum_sub_distrib]
  have hrow_term :
      (∑ i : Fin I, ∑ j : Fin J,
        rowMarginal p i * (1 - (if j = (lastCell I J).2 then (1 : ℝ) else 0))) = (J : ℝ) - 1 := by
    simp_rw [← Finset.mul_sum, hsumJ, ← Finset.sum_mul, sum_rowMarginal, hp.2, one_mul]
  have hcol_term :
      (∑ i : Fin I, ∑ j : Fin J,
        colMarginal p j * (1 - (if i = (lastCell I J).1 then (1 : ℝ) else 0))) = (I : ℝ) - 1 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hsumI, ← Finset.sum_mul, sum_colMarginal, hp.2, one_mul]
  rw [hrow_term, hcol_term]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring

/-- Under independence, the number of unit eigenvalues of the symmetric sandwich
$\Sigma^{1/2} H \Sigma^{1/2}$ equals $(I - 1)(J - 1)$. -/
theorem card_filter_eigenvalues_sandwich_eq {p : Fin I × Fin J → ℝ}
    (hp : IsPosJointProbTable p) (hind : ∀ c, p c = indepTable p c)
    (hB : (CFC.sqrt (multinomialCovMatrix p) * miHessian p *
      CFC.sqrt (multinomialCovMatrix p)).IsHermitian) :
    (Finset.univ.filter fun j : ReducedCell I J ↦ hB.eigenvalues j = 1).card =
      (I - 1) * (J - 1) := by
  classical
  set B := CFC.sqrt (multinomialCovMatrix p) * miHessian p * CFC.sqrt (multinomialCovMatrix p)
  have htr1 : B.trace = ((I - 1) * (J - 1) : ℝ) := by
    dsimp only [B]
    rw [(posSemidef_multinomialCovMatrix hp.isJointProbTable).trace_sqrt_mul_mul_sqrt (miHessian p),
      trace_miHessian_mul_covMatrix_eq hp hind]
  have htr2 : B.trace =
      ((Finset.univ.filter fun j : ReducedCell I J ↦ hB.eigenvalues j = 1).card : ℝ) := by
    rw [hB.trace_eq_sum_eigenvalues]; simp only [RCLike.ofReal_real_eq_id, id_eq]
    have hsplit : ∑ j : ReducedCell I J, hB.eigenvalues j =
        ∑ j : ReducedCell I J, if hB.eigenvalues j = 1 then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        rcases eigenvalues_sandwich_miHessian_eq_zero_or_one hp hind hB j with h0 | h1
        · simp [h0]
        · simp [h1]
    rw [hsplit, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
      nsmul_eq_mul, mul_one]
  have hcast : (((I - 1) * (J - 1) : ℕ) : ℝ) = ((I - 1) * (J - 1) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (Nat.succ_le_of_lt (NeZero.pos I)),
      Nat.cast_sub (Nat.succ_le_of_lt (NeZero.pos J)), Nat.cast_one]
  exact Nat.cast_injective (htr2.symm.trans (htr1.trans hcast.symm))

end IndependenceSpectralCollapse

section ExactMoments

variable {I J : ℕ} [NeZero I] [NeZero J]

/-- The exact expectation of $B_n$ under the multinomial distribution is $\mathrm{tr}(H\Sigma)$. -/
theorem integral_quadFormStat_eq_trace {n : ℕ} (hn : 0 < n) {p : Fin I × Fin J → ℝ}
    (hp : IsJointProbTable p) :
    ∫ counts, quadFormStat n p counts ∂multinomialMeasure n (toStdSimplex p hp.1 hp.2) =
      (miHessian p * multinomialCovMatrix p).trace := by
  classical
  let q := toStdSimplex p hp.1 hp.2
  let P := multinomialMeasure n q
  let _ := isProbabilityMeasure_multinomialMeasure n q
  let X := scaledEmpiricalDiff n p
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hX : MemLp X 2 P :=
    (memLp_two_iff_integrable_sq_norm (measurable_scaledEmpiricalDiff n p).aestronglyMeasurable).2
      (integrable_multinomialMeasure _ n q)
  have hmean : ∫ counts, X counts ∂P = 0 := by
    ext a
    rw [eval_integral_piLp (fun b ↦ ((hX.integrable one_le_two).eval_piLp b)), PiLp.zero_apply]
    have hpt : (fun counts ↦ X counts a) =
        fun counts ↦ (√(n : ℝ) / (n : ℝ)) * (counts a.1 : ℝ) - √(n : ℝ) * p a.1 := by
      ext counts; simp only [X, scaledEmpiricalDiff_apply]; ring
    rw [hpt, integral_sub ((integrable_multinomialMeasure _ n q).const_mul _) (integrable_const _),
      integral_const_mul, TauCeti.Probability.integral_cast_apply_multinomialMeasure n q a.1,
      integral_const, probReal_univ, one_smul]
    simp only [q, toStdSimplex_weights_apply]; field_simp [hn0]; ring
  have hquad (counts : Fin I × Fin J → ℕ) :
      quadFormStat n p counts = ⟪(miHessian p).toEuclideanLin (X counts), X counts⟫ := by
    rw [quadFormStat_def]
    change _ = ⟪(miHessian p).toEuclideanLin
      ((√(n : ℝ)) • WithLp.toLp 2 (restrictCell (empiricalTable n counts - p))),
      (√(n : ℝ)) • WithLp.toLp 2 (restrictCell (empiricalTable n counts - p))⟫
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      Real.mul_self_sqrt (Nat.cast_nonneg n), real_inner_comm]
  simp_rw [hquad]
  have h :=
    TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix_map hX (miHessian p)
  rw [hmean, covMatrix_scaledEmpiricalDiff_eq hn hp] at h; simpa using h

/-- Centered indicator vector $\mathbf{1}_{c = a} - p_a$ on `ReducedCell I J` for a single
categorical draw `c`. -/
def cellCenterVec (p : Fin I × Fin J → ℝ) (c : Fin I × Fin J) (a : ReducedCell I J) : ℝ :=
  by classical exact (if c = a.1 then (1 : ℝ) else 0) - p a.1

/-- Bilinear Hessian kernel $y(c_1)^\top H y(c_2)$ of two centered single-draw indicators. -/
def cellQuadKernel (p : Fin I × Fin J → ℝ) (c₁ c₂ : Fin I × Fin J) : ℝ :=
  ∑ a : ReducedCell I J, ∑ b : ReducedCell I J,
    miHessian p a b * cellCenterVec p c₁ a * cellCenterVec p c₂ b

/-- Finite-sample fourth-cumulant remainder constant in the exact variance formula
$\mathrm{Var}(B_n) = 2\,\mathrm{tr}(H\Sigma H\Sigma) + \mathrm{quadFormVarRem}(p)/n$. -/
def quadFormVarRem (p : Fin I × Fin J → ℝ) : ℝ :=
  (∑ c : Fin I × Fin J, p c * (cellQuadKernel p c c) ^ 2) -
    ((miHessian p * multinomialCovMatrix p).trace) ^ 2 -
    2 * (miHessian p * multinomialCovMatrix p * miHessian p * multinomialCovMatrix p).trace

/-- Definitional unfolding of `quadFormVarRem`. -/
theorem quadFormVarRem_def (p : Fin I × Fin J → ℝ) :
    quadFormVarRem p =
      (∑ c : Fin I × Fin J, p c * (cellQuadKernel p c c) ^ 2) -
        ((miHessian p * multinomialCovMatrix p).trace) ^ 2 -
        2 * (miHessian p * multinomialCovMatrix p * miHessian p *
          multinomialCovMatrix p).trace :=
  rfl

private lemma cellQuadKernel_symm (p : Fin I × Fin J → ℝ) (c₁ c₂ : Fin I × Fin J) :
    cellQuadKernel p c₁ c₂ = cellQuadKernel p c₂ c₁ := by
  dsimp only [cellQuadKernel]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [(isSymm_miHessian p).apply b a]; ring

private lemma sum_cellCenterVec_eq_zero {p : Fin I × Fin J → ℝ}
    (hp : IsJointProbTable p) (a : ReducedCell I J) :
    ∑ c : Fin I × Fin J, p c * cellCenterVec p c a = 0 := by
  classical
  simp only [cellCenterVec, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul, hp.2, one_mul, sub_self]

private lemma sum_cellCenterVec_mul_eq_cov {p : Fin I × Fin J → ℝ}
    (hp : IsJointProbTable p) (a b : ReducedCell I J) :
    ∑ c : Fin I × Fin J, p c * cellCenterVec p c a * cellCenterVec p c b =
      multinomialCovMatrix p a b := by
  classical
  have hpt (c : Fin I × Fin J) :
      p c * cellCenterVec p c a * cellCenterVec p c b =
        (if c = a.1 then (if a = b then p a.1 else 0) else 0) -
          (if c = a.1 then p a.1 * p b.1 else 0) -
          (if c = b.1 then p b.1 * p a.1 else 0) + p c * (p a.1 * p b.1) := by
    dsimp only [cellCenterVec]
    by_cases hca : c = a.1 <;> by_cases hcb : c = b.1
    · obtain rfl : a = b := Subtype.ext (hca.symm.trans hcb); simp only [hca, ite_true]; ring
    · have hab : a ≠ b := fun h ↦ hcb (hca.trans (congr_arg Subtype.val h))
      have hab1 : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
      simp only [hca, hab, hab1, ite_true, ite_false]; ring
    · have hab : a ≠ b := fun h ↦ hca (hcb.trans (congr_arg Subtype.val h).symm)
      have hab1 : b.1 ≠ a.1 := fun h ↦ hab (Subtype.ext h.symm)
      simp only [hcb, hab, hab1, ite_true, ite_false]; ring
    · simp only [hca, hcb, ite_false]; ring
  simp_rw [hpt]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ← Finset.sum_mul, hp.2, one_mul, multinomialCovMatrix_apply]; ring

private lemma sum_cellQuadKernel_diag {p : Fin I × Fin J → ℝ} (hp : IsJointProbTable p) :
    ∑ c : Fin I × Fin J, p c * cellQuadKernel p c c =
      (miHessian p * multinomialCovMatrix p).trace := by
  dsimp only [cellQuadKernel]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hfac : ∑ c : Fin I × Fin J,
      p c * (miHessian p a b * cellCenterVec p c a * cellCenterVec p c b) =
      miHessian p a b * ∑ c : Fin I × Fin J, p c * cellCenterVec p c a * cellCenterVec p c b := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hfac, sum_cellCenterVec_mul_eq_cov hp a b]
  simp only [(isSymm_multinomialCovMatrix p).apply b a]

private lemma trace_miHessian_covMatrix_sq_eq (p : Fin I × Fin J → ℝ) :
    (miHessian p * multinomialCovMatrix p * miHessian p * multinomialCovMatrix p).trace =
      ∑ a : ReducedCell I J, ∑ b : ReducedCell I J, ∑ a' : ReducedCell I J, ∑ b' : ReducedCell I J,
        miHessian p a b * miHessian p a' b' *
          multinomialCovMatrix p a a' * multinomialCovMatrix p b b' := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hswap (a' : ReducedCell I J) :
      (∑ b' : ReducedCell I J, ∑ b : ReducedCell I J,
        (miHessian p a b * multinomialCovMatrix p b b' * miHessian p b' a') *
          multinomialCovMatrix p a' a) =
      ∑ b : ReducedCell I J, ∑ b' : ReducedCell I J,
        (miHessian p a b * multinomialCovMatrix p b b' * miHessian p b' a') *
          multinomialCovMatrix p a' a := Finset.sum_comm
  simp_rw [hswap]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a' _ ↦
    Finset.sum_congr rfl fun b' _ ↦ ?_
  have hH := (isSymm_miHessian p).apply a' b'
  have hS := (isSymm_multinomialCovMatrix p).apply a a'
  simp only [hH, hS]; ring

private lemma quadFormStat_card_filter_eq {n : ℕ} (hn : 0 < n) (p : Fin I × Fin J → ℝ)
    (ω : Fin n → Fin I × Fin J) :
    quadFormStat n p (fun c ↦ (Finset.univ.filter fun r : Fin n ↦ ω r = c).card) =
      (n : ℝ)⁻¹ * ∑ r : Fin n, ∑ s : Fin n, cellQuadKernel p (ω r) (ω s) := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdiff (a : ReducedCell I J) :
      restrictCell (empiricalTable n
        (fun c ↦ (Finset.univ.filter fun r : Fin n ↦ ω r = c).card) - p) a =
        (n : ℝ)⁻¹ * ∑ r : Fin n, cellCenterVec p (ω r) a := by
    simp only [restrictCell_apply, Pi.sub_apply, empiricalTable_apply, Finset.card_filter,
      Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, cellCenterVec,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn0]
  rw [quadFormStat_def]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, hdiff]
  dsimp only [cellQuadKernel]; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hswap (a : ReducedCell I J) :
      (n : ℝ) * ∑ b : ReducedCell I J, ∑ s : Fin n,
        miHessian p a b * ((n : ℝ)⁻¹ * cellCenterVec p (ω s) b) *
          ((n : ℝ)⁻¹ * cellCenterVec p (ω r) a) =
      ∑ s : Fin n, (n : ℝ) * ∑ b : ReducedCell I J,
        miHessian p a b * ((n : ℝ)⁻¹ * cellCenterVec p (ω s) b) *
          ((n : ℝ)⁻¹ * cellCenterVec p (ω r) a) := by rw [Finset.sum_comm, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun a _ ↦ hswap a, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hinv : (n : ℝ) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) = (n : ℝ)⁻¹ := by field_simp [hn0]
  calc (n : ℝ) * (miHessian p a b * ((n : ℝ)⁻¹ * cellCenterVec p (ω s) b) *
        ((n : ℝ)⁻¹ * cellCenterVec p (ω r) a))
      = ((n : ℝ) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹)) *
          (miHessian p a b * cellCenterVec p (ω r) a * cellCenterVec p (ω s) b) := by ring
    _ = (n : ℝ)⁻¹ * (miHessian p a b * cellCenterVec p (ω r) a * cellCenterVec p (ω s) b) := by
        rw [hinv]

private lemma integral_pi_cellQuadKernel_mul {n : ℕ} {p : Fin I × Fin J → ℝ}
    (hp : IsJointProbTable p) (r s u v : Fin n) :
    ∫ ω : Fin n → Fin I × Fin J,
      cellQuadKernel p (ω r) (ω s) * cellQuadKernel p (ω u) (ω v)
      ∂(Measure.pi fun _ : Fin n ↦ categoricalMeasure (toStdSimplex p hp.1 hp.2)) =
    ∑ a : ReducedCell I J, ∑ b : ReducedCell I J,
      ∑ a' : ReducedCell I J, ∑ b' : ReducedCell I J,
        miHessian p a b * miHessian p a' b' *
          (∏ k : Fin n, ∑ c : Fin I × Fin J, p c *
            ((if k = r then cellCenterVec p c a else 1) *
             (if k = s then cellCenterVec p c b else 1) *
             (if k = u then cellCenterVec p c a' else 1) *
             (if k = v then cellCenterVec p c b' else 1))) := by
  classical
  have hexp (ω : Fin n → Fin I × Fin J) :
      cellQuadKernel p (ω r) (ω s) * cellQuadKernel p (ω u) (ω v) =
        ∑ a : ReducedCell I J, ∑ b : ReducedCell I J,
          ∑ a' : ReducedCell I J, ∑ b' : ReducedCell I J,
            miHessian p a b * miHessian p a' b' *
              (∏ k : Fin n,
                (if k = r then cellCenterVec p (ω k) a else 1) *
                (if k = s then cellCenterVec p (ω k) b else 1) *
                (if k = u then cellCenterVec p (ω k) a' else 1) *
                (if k = v then cellCenterVec p (ω k) b' else 1)) := by
    dsimp only [cellQuadKernel]; rw [Finset.sum_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.prod_mul_distrib,
      Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ by ring
  simp_rw [hexp, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite, integral_const_mul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
  congr 1
  rw [MeasureTheory.integral_fintype_prod_eq_prod (fun k (c : Fin I × Fin J) ↦
    (if k = r then cellCenterVec p c a else 1) * (if k = s then cellCenterVec p c b else 1) *
    (if k = u then cellCenterVec p c a' else 1) * (if k = v then cellCenterVec p c b' else 1))]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [integral_categoricalMeasure]; simp only [toStdSimplex_weights_apply, smul_eq_mul]

private lemma integral_pi_cellQuadKernel_mul_zero {n : ℕ} {p : Fin I × Fin J → ℝ}
    (hp : IsJointProbTable p) {r s u v k0 : Fin n}
    (hk0 : ∀ a b a' b' : ReducedCell I J, ∑ c : Fin I × Fin J, p c *
      ((if k0 = r then cellCenterVec p c a else 1) * (if k0 = s then cellCenterVec p c b else 1) *
       (if k0 = u then cellCenterVec p c a' else 1) *
       (if k0 = v then cellCenterVec p c b' else 1)) = 0) :
    ∫ ω : Fin n → Fin I × Fin J,
      cellQuadKernel p (ω r) (ω s) * cellQuadKernel p (ω u) (ω v)
      ∂(Measure.pi fun _ : Fin n ↦ categoricalMeasure (toStdSimplex p hp.1 hp.2)) = 0 := by
  rw [integral_pi_cellQuadKernel_mul hp]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
    Finset.sum_eq_zero fun a' _ ↦ Finset.sum_eq_zero fun b' _ ↦ ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ k0) (hk0 a b a' b'), mul_zero]

private lemma sum_fin_erase_const {n : ℕ} (hn : 0 < n) (r : Fin n) (c : ℝ) :
    (∑ _ ∈ Finset.univ.erase r, c) = ((n : ℝ) - 1) * c := by
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one]

private lemma integral_quadFormStat_sq_eq {n : ℕ} (hn : 0 < n) {p : Fin I × Fin J → ℝ}
    (hp : IsJointProbTable p) :
    ∫ counts, (quadFormStat n p counts) ^ 2 ∂multinomialMeasure n (toStdSimplex p hp.1 hp.2) =
      ((miHessian p * multinomialCovMatrix p).trace) ^ 2 +
        2 * (miHessian p * multinomialCovMatrix p * miHessian p * multinomialCovMatrix p).trace +
        quadFormVarRem p / (n : ℝ) := by
  classical
  let q := toStdSimplex p hp.1 hp.2
  let Ppi := Measure.pi fun _ : Fin n ↦ categoricalMeasure q
  let _ := isProbabilityMeasure_multinomialMeasure n q
  have hmap : Ppi.map (fun ω : Fin n → Fin I × Fin J ↦
      fun c ↦ (Finset.univ.filter fun r : Fin n ↦ ω r = c).card) = multinomialMeasure n q := by
    simp only [Ppi, TauCeti.Probability.map_card_filter_pi_categoricalMeasure, Fintype.card_fin]
  rw [← hmap, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  simp_rw [quadFormStat_card_filter_eq hn p]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set μ1 := (miHessian p * multinomialCovMatrix p).trace
  set μ2 := (miHessian p * multinomialCovMatrix p * miHessian p * multinomialCovMatrix p).trace
  set μ4 := ∑ c : Fin I × Fin J, p c * (cellQuadKernel p c c) ^ 2
  have hquad_exp (r s u v : Fin n) :
      ∫ ω : Fin n → Fin I × Fin J,
        cellQuadKernel p (ω r) (ω s) * cellQuadKernel p (ω u) (ω v) ∂Ppi =
      if r = s then (if u = v then (if r = u then μ4 else μ1 ^ 2) else 0)
      else (if (r = u ∧ s = v) ∨ (r = v ∧ s = u) then μ2 else 0) := by
    have hpair (r' s' : Fin n) (hrs' : r' ≠ s') :
        ∫ ω : Fin n → Fin I × Fin J,
          cellQuadKernel p (ω r') (ω s') * cellQuadKernel p (ω r') (ω s') ∂Ppi = μ2 := by
      have hprod (a b a' b' : ReducedCell I J) :
          (∏ k : Fin n, ∑ c : Fin I × Fin J, p c *
            ((if k = r' then cellCenterVec p c a else 1) *
             (if k = s' then cellCenterVec p c b else 1) *
             (if k = r' then cellCenterVec p c a' else 1) *
             (if k = s' then cellCenterVec p c b' else 1))) =
          multinomialCovMatrix p a a' * multinomialCovMatrix p b b' := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r'), Finset.prod_eq_single s']
        · simp only [ite_true, hrs', Ne.symm hrs', ite_false, mul_one, one_mul]
          simp_rw [← mul_assoc]
          rw [sum_cellCenterVec_mul_eq_cov hp a a', sum_cellCenterVec_mul_eq_cov hp b b']
        · intro k hk hks; have hkr : k ≠ r' := (Finset.mem_erase.mp hk).1
          simp only [hkr, hks, ite_false, mul_one, hp.2]
        · intro h; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hrs', Finset.mem_univ _⟩) h
      rw [integral_pi_cellQuadKernel_mul hp]; dsimp only [μ2]; rw [trace_miHessian_covMatrix_sq_eq]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
      simp only [hprod]; ring
    by_cases hrs : r = s
    · subst hrs; by_cases huv : u = v
      · subst huv; by_cases hru : r = u
        · subst hru; simp only [ite_true]
          have h1 (ω : Fin n → Fin I × Fin J) :
              cellQuadKernel p (ω r) (ω r) * cellQuadKernel p (ω r) (ω r) =
                ∏ k : Fin n, if k = r then (cellQuadKernel p (ω k) (ω k)) ^ 2 else 1 := by
            simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true, sq]
          simp_rw [h1]
          rw [MeasureTheory.integral_fintype_prod_eq_prod
              (fun k (c : Fin I × Fin J) ↦ if k = r then (cellQuadKernel p c c) ^ 2 else 1),
            Finset.prod_eq_single r]
          · simp only [ite_true, integral_categoricalMeasure, q, toStdSimplex_weights_apply,
              smul_eq_mul, μ4]
          · intro k _ hkr; simp [hkr]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [ite_true, hru, ite_false]
          have h1 (ω : Fin n → Fin I × Fin J) :
              cellQuadKernel p (ω r) (ω r) * cellQuadKernel p (ω u) (ω u) =
                ∏ k : Fin n, (if k = r then cellQuadKernel p (ω k) (ω k) else 1) *
                  (if k = u then cellQuadKernel p (ω k) (ω k) else 1) := by
            simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
          simp_rw [h1]
          rw [MeasureTheory.integral_fintype_prod_eq_prod
              (fun k (c : Fin I × Fin J) ↦
                (if k = r then cellQuadKernel p c c else 1) *
                  (if k = u then cellQuadKernel p c c else 1)),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), Finset.prod_eq_single u]
          · simp only [ite_true, hru, Ne.symm hru, ite_false, mul_one, one_mul,
              integral_categoricalMeasure, q, toStdSimplex_weights_apply, smul_eq_mul,
              sum_cellQuadKernel_diag hp, μ1, sq]
          · intro k hk hku; have hkr : k ≠ r := (Finset.mem_erase.mp hk).1; simp [hkr, hku]
          · intro h; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hru, Finset.mem_univ _⟩) h
      · simp only [ite_true, huv, ite_false]
        by_cases hru : r = u
        · subst hru; exact integral_pi_cellQuadKernel_mul_zero hp (k0 := v) fun a b a' b' ↦ by
            simp only [Ne.symm huv, ite_true, ite_false, mul_one, one_mul,
              sum_cellCenterVec_eq_zero hp b']
        · exact integral_pi_cellQuadKernel_mul_zero hp (k0 := u) fun a b a' b' ↦ by
            simp only [Ne.symm hru, huv, ite_true, ite_false, mul_one, one_mul,
              sum_cellCenterVec_eq_zero hp a']
    · simp only [hrs, ite_false]
      by_cases hru : r = u
      · subst hru; by_cases hsv : s = v
        · subst hsv; simp only [and_self, true_or, ite_true]; exact hpair r s hrs
        · rw [ite_eq_right_iff.mpr fun h ↦ by
              rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact absurd h hsv; exact absurd h.symm hrs]]
          exact integral_pi_cellQuadKernel_mul_zero hp (k0 := s) fun a b a' b' ↦ by
            simp only [Ne.symm hrs, hsv, ite_true, ite_false, mul_one, one_mul,
              sum_cellCenterVec_eq_zero hp b]
      · by_cases hrv : r = v
        · subst hrv; by_cases hsu : s = u
          · subst hsu; simp only [and_self, or_true, ite_true]
            have hsym (ω : Fin n → Fin I × Fin J) :
                cellQuadKernel p (ω r) (ω s) * cellQuadKernel p (ω s) (ω r) =
                  cellQuadKernel p (ω r) (ω s) * cellQuadKernel p (ω r) (ω s) := by
              rw [cellQuadKernel_symm p (ω s) (ω r)]
            simp_rw [hsym]; exact hpair r s hrs
          · rw [ite_eq_right_iff.mpr fun h ↦ by
                rcases h with ⟨_, h⟩ | ⟨_, h⟩
                · exact absurd h (Ne.symm hrs)
                · exact absurd h hsu]
            exact integral_pi_cellQuadKernel_mul_zero hp (k0 := s) fun a b a' b' ↦ by
              simp only [Ne.symm hrs, hsu, ite_true, ite_false, mul_one, one_mul,
                sum_cellCenterVec_eq_zero hp b]
        · rw [ite_eq_right_iff.mpr (by simp [hru, hrv])]
          exact integral_pi_cellQuadKernel_mul_zero hp (k0 := r) fun a b a' b' ↦ by
            simp only [hrs, hru, hrv, ite_true, ite_false, mul_one, sum_cellCenterVec_eq_zero hp a]
  have hsq_expand (ω : Fin n → Fin I × Fin J) :
      ((n : ℝ)⁻¹ * ∑ r : Fin n, ∑ s : Fin n, cellQuadKernel p (ω r) (ω s)) ^ 2 =
        ((n : ℝ)⁻¹) ^ 2 * ∑ r : Fin n, ∑ s : Fin n, ∑ u : Fin n, ∑ v : Fin n,
          cellQuadKernel p (ω r) (ω s) * cellQuadKernel p (ω u) (ω v) := by
    rw [mul_pow, sq (∑ r : Fin n, ∑ s : Fin n, cellQuadKernel p (ω r) (ω s)), Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.mul_sum]
  simp_rw [hsq_expand, integral_const_mul,
    integral_finsetSum _ fun _ _ ↦ Integrable.of_finite, hquad_exp]
  have hinner (r s : Fin n) :
      (∑ u : Fin n, ∑ v : Fin n,
        if r = s then (if u = v then (if r = u then μ4 else μ1 ^ 2) else 0)
        else (if (r = u ∧ s = v) ∨ (r = v ∧ s = u) then μ2 else 0)) =
      if r = s then μ4 + ((n : ℝ) - 1) * μ1 ^ 2 else 2 * μ2 := by
    by_cases hrs : r = s
    · subst hrs
      have hu : (∑ u : Fin n, if r = u then μ4 else μ1 ^ 2) = μ4 + ((n : ℝ) - 1) * μ1 ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have her : ∑ u ∈ Finset.univ.erase r, (if r = u then μ4 else μ1 ^ 2) =
            ∑ _ ∈ Finset.univ.erase r, μ1 ^ 2 :=
          Finset.sum_congr rfl fun u hu ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hu)
        rw [her, sum_fin_erase_const hn r]
      simp only [ite_true, Finset.sum_ite_eq, Finset.mem_univ, hu]
    · simp only [hrs, ite_false]
      have hsp (u v : Fin n) : (if (r = u ∧ s = v) ∨ (r = v ∧ s = u) then μ2 else 0) =
          (if r = u ∧ s = v then μ2 else 0) + (if r = v ∧ s = u then μ2 else 0) := by
        by_cases h1 : r = u ∧ s = v
        · rcases h1 with ⟨rfl, rfl⟩; simp [hrs]
        · by_cases h2 : r = v ∧ s = u
          · rcases h2 with ⟨rfl, rfl⟩; simp [hrs]
          · simp [h1, h2]
      simp_rw [hsp, Finset.sum_add_distrib]
      have hs1 : (∑ u : Fin n, ∑ v : Fin n, if r = u ∧ s = v then μ2 else 0) = μ2 := by
        rw [Finset.sum_eq_single r, Finset.sum_eq_single s]
        · simp
        · intro v _ hvs; simp [Ne.symm hvs]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro u _ hur; exact Finset.sum_eq_zero fun v _ ↦ by simp [Ne.symm hur]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hs2 : (∑ u : Fin n, ∑ v : Fin n, if r = v ∧ s = u then μ2 else 0) = μ2 := by
        rw [Finset.sum_eq_single s, Finset.sum_eq_single r]
        · simp
        · intro v _ hvr; simp [Ne.symm hvr]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro u _ hus; exact Finset.sum_eq_zero fun v _ ↦ by simp [Ne.symm hus]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hs1, hs2]; ring
  simp_rw [hinner]
  have hrow (r : Fin n) :
      (∑ s : Fin n, if r = s then μ4 + ((n : ℝ) - 1) * μ1 ^ 2 else 2 * μ2) =
      μ4 + ((n : ℝ) - 1) * μ1 ^ 2 + ((n : ℝ) - 1) * (2 * μ2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have her : ∑ s ∈ Finset.univ.erase r,
        (if r = s then μ4 + ((n : ℝ) - 1) * μ1 ^ 2 else 2 * μ2) =
        ∑ _ ∈ Finset.univ.erase r, (2 * μ2) :=
      Finset.sum_congr rfl fun s hs ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hs)
    rw [her, sum_fin_erase_const hn r]
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp only [quadFormVarRem, μ1, μ2, μ4]; field_simp [hn0]; ring

/-- Exact finite-sample variance of $B_n$ under the multinomial distribution. -/
theorem variance_quadFormStat_eq {n : ℕ} (hn : 0 < n) {p : Fin I × Fin J → ℝ}
    (hp : IsJointProbTable p) :
    Var[quadFormStat n p; multinomialMeasure n (toStdSimplex p hp.1 hp.2)] =
      2 * (miHessian p * multinomialCovMatrix p * miHessian p * multinomialCovMatrix p).trace +
        quadFormVarRem p / (n : ℝ) := by
  let q := toStdSimplex p hp.1 hp.2
  let P := multinomialMeasure n q
  let _ := isProbabilityMeasure_multinomialMeasure n q
  have hmem : MemLp (quadFormStat n p) 2 P :=
    (memLp_two_iff_integrable_sq_norm (measurable_of_countable _).aestronglyMeasurable).2
      (integrable_multinomialMeasure _ n q)
  rw [variance_eq_integral hmem.aemeasurable]
  set m := ∫ x, quadFormStat n p x ∂P
  have hsq (counts : Fin I × Fin J → ℕ) : (quadFormStat n p counts - m) ^ 2 =
      (quadFormStat n p counts ^ 2 - 2 * m * quadFormStat n p counts) + m ^ 2 := by ring
  simp_rw [hsq]
  rw [integral_add (f := fun c ↦ quadFormStat n p c ^ 2 - 2 * m * quadFormStat n p c)
      (g := fun _ ↦ m ^ 2)
      ((integrable_multinomialMeasure _ n q).sub
        ((integrable_multinomialMeasure _ n q).const_mul _)) (integrable_const _),
    integral_sub (f := fun c ↦ quadFormStat n p c ^ 2) (g := fun c ↦ 2 * m * quadFormStat n p c)
      (integrable_multinomialMeasure _ n q)
      ((integrable_multinomialMeasure _ n q).const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  dsimp only [m, P, q]
  rw [integral_quadFormStat_sq_eq hn hp, integral_quadFormStat_eq_trace hn hp]; ring

/-- As $n \to \infty$, the variance of $B_n$ converges to $2\,\mathrm{tr}(H\Sigma H\Sigma)$. -/
theorem tendsto_variance_quadFormStat {p : Fin I × Fin J → ℝ} (hp : IsJointProbTable p) :
    Tendsto (fun n ↦ Var[quadFormStat n p; multinomialMeasure n (toStdSimplex p hp.1 hp.2)])
      atTop
      (𝓝 (2 * (miHessian p * multinomialCovMatrix p * miHessian p *
        multinomialCovMatrix p).trace)) := by
  set V := 2 * (miHessian p * multinomialCovMatrix p * miHessian p * multinomialCovMatrix p).trace
  have hlim : Tendsto (fun n : ℕ ↦ V + quadFormVarRem p / (n : ℝ)) atTop (𝓝 V) := by
    simpa [add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ hn⟩] with n hn
  exact (variance_quadFormStat_eq hn hp).symm

/-- The finite-sample variance of $B_n$ differs from $2\,\mathrm{tr}(H\Sigma H\Sigma)$ by
$O(n^{-1})$ as $n \to \infty$. -/
theorem isBigO_variance_quadFormStat_sub {p : Fin I × Fin J → ℝ} (hp : IsJointProbTable p) :
    (fun n ↦ Var[quadFormStat n p; multinomialMeasure n (toStdSimplex p hp.1 hp.2)] -
      2 * (miHessian p * multinomialCovMatrix p * miHessian p *
        multinomialCovMatrix p).trace) =O[atTop] fun n : ℕ ↦ (n : ℝ)⁻¹ := by
  have hO : (fun n : ℕ ↦ quadFormVarRem p * (n : ℝ)⁻¹) =O[atTop] fun n : ℕ ↦ (n : ℝ)⁻¹ :=
    (Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop).const_mul_left (quadFormVarRem p)
  refine hO.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ hn⟩] with n hn
  rw [variance_quadFormStat_eq hn hp, div_eq_mul_inv]; ring

end ExactMoments

end Papers.arxiv_2607_18425
