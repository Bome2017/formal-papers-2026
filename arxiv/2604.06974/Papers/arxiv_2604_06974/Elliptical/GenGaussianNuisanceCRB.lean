module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Pierre Delmas and Habti Abeida, "The Gaussian data assumption does not always lead to the
largest CRB" (arXiv metadata title: "The Gaussian data assumption does not always lead to the
largest Cramér-Rao bound"), arXiv:2604.06974 (v2), https://arxiv.org/abs/2604.06974. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2604_06974.Elliptical.GenGaussianShapeSign

import PaperLib.Probability.Distributions.GammaScoreMoments
import Mathlib.Analysis.Convex.Deriv
import Papers.arxiv_2604_06974.Gamma.TrigammaAndCRB

/-!
# Generalized Gaussian Nuisance CRB and Fig. 1 Dashed Curve

Building on `GenGaussianShapeSign`, formalizes the Fig. 1 dashed-curve comparison
(`genGaussianIIDCRBUnknownS_one`, `genGaussianIIDCRB_le_unknownS`,
`genGaussianIIDCRB_lt_unknownS_iff`, `not_forall_genGaussianIIDCRB_lt_unknownS`,
`lt_genGaussianIIDCRBUnknownS_of_lt_one`, `genGaussianIIDCRBUnknownS_lt_of_one_lt`,
`tendsto_genGaussianIIDCRBUnknownS_zero`), centered shape score
`integral_genGaussianShapeScore_eq_zero`, 3-parameter odd/even decoupling
`ellipticalLocScore_genGaussianShapeScore_crossFIM_eq_zero`, and the multivariate nuisance witness
`exists_nuisance_schur_witness` (`arXiv:2604.06974v2`, `paper4.tex`).
-/

public section
noncomputable section

namespace Papers.arxiv_2604_06974

open MeasureTheory Real Set Filter
open scoped Topology Matrix Kronecker MatrixOrder ENNReal InnerProductSpace

/-! ### 5. Unknown-`s` Univariate i.i.d. CRB, Joint `2 × 2` FIM, and Fig. 1 Dashed Curve -/

section Fig1DashedCurve

private lemma nonempty_unitSphere' {ι : Type*} [Fintype ι] [Nonempty ι] :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨⟨EuclideanSpace.single i₀ (1 : ℝ),
    mem_sphere_zero_iff_norm.mpr (by simp [PiLp.norm_single])⟩⟩

private lemma hasDerivAt_digamma_of_pos {k : ℝ} (hk : 0 < k) :
    HasDerivAt Real.digamma (Real.polygamma 1 k) k := by
  have hdiff : DifferentiableAt ℝ (Real.polygamma 0) k :=
    Real.differentiableAt_polygamma 0 fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  simpa [funext Real.polygamma_zero, Real.polygamma_succ] using hdiff.hasDerivAt

private lemma measurable_genGaussianGenerator (n : ℕ) (s : ℝ) :
    Measurable (genGaussianGenerator n s) := by
  have heq : genGaussianGenerator n s =
      fun t ↦ genGaussianB n s * Real.exp (-genGaussianC n s * t ^ s) :=
    funext (genGaussianGenerator_def n s)
  rw [heq]
  fun_prop

private lemma isProbabilityMeasure_stdRadialMeasure_genGaussian {n : ℕ} (hn : 0 < n)
    {s : ℝ} (hs : 0 < s) (ι : Type*) [Fintype ι] [Nonempty ι] (hcard : Fintype.card ι = n) :
    IsProbabilityMeasure (stdRadialMeasure ι (genGaussianGenerator n s)) := by
  let g := genGaussianGenerator n s
  have hint : IntegrableOn (radialPDF n g) (Set.Ioi (0 : ℝ)) := by
    simpa only [genGaussianRegularGenerator_g] using
      (genGaussianRegularGenerator hn hs).integrable_radialPDF
  have hnorm : ∫ q in Set.Ioi (0 : ℝ), radialPDF n g q = 1 := by
    simpa only [genGaussianRegularGenerator_g] using
      (genGaussianRegularGenerator hn hs).integral_radialPDF
  rw [← hcard] at hint hnorm
  exact isProbabilityMeasure_stdRadialMeasure (measurable_genGaussianGenerator n s)
    (fun q _ ↦ (genGaussianGenerator_pos hn hs q).le) hint hnorm

/-- **Gaussian coincidence point `(1, 2)` on `Fig1.pdf`**: at $s = 1$,
$\mathrm{CRB}_{\text{unknown } s}(\sigma^2) = 2\sigma^4 / n$. -/
@[simp, grind =]
theorem genGaussianIIDCRBUnknownS_one (n : ℕ) (σSq : ℝ) :
    genGaussianIIDCRBUnknownS n σSq 1 = 2 * σSq ^ 2 / (n : ℝ) := by
  rw [genGaussianIIDCRBUnknownS_def, genGaussianShapeA3_one one_pos, add_zero]
  ring

/-- **Non-strict CRB enlargement (`Fig1.pdf` dashed vs solid curve)**:
$\mathrm{CRB}_{\text{known } s}(\sigma^2) \le \mathrm{CRB}_{\text{unknown } s}(\sigma^2)$ for all
$s > 0$. -/
theorem genGaussianIIDCRB_le_unknownS (n : ℕ) (σSq : ℝ) {s : ℝ} (hs : 0 < s) :
    genGaussianIIDCRB n σSq s ≤ genGaussianIIDCRBUnknownS n σSq s := by
  have hpos := genGaussianIIDFIUnknownS_pos hs
  have ha3 : genGaussianShapeA3 1 s ≤ 0 := by
    rw [genGaussianShapeA3_def]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (genGaussianShapeFIM_pos one_pos hs).le
  rw [genGaussianIIDCRB_def, genGaussianIIDCRBUnknownS_def]
  have hrew : 2 * σSq ^ 2 / s = σSq ^ 2 / (s / 2) := by field_simp [hs.ne']
  rw [hrew]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact div_le_div_of_nonneg_left (sq_nonneg σSq) hpos (by linarith)

/-- **Strict CRB enlargement characterization (`Fig1.pdf` dashed vs solid curve)**:
for $n > 0$, $\sigma^2 > 0$, and $s > 0$,
$\mathrm{CRB}_{\text{known } s}(\sigma^2) < \mathrm{CRB}_{\text{unknown } s}(\sigma^2)$ iff
$s \ne 1$. -/
theorem genGaussianIIDCRB_lt_unknownS_iff {n : ℕ} (hn : 0 < n) {σSq s : ℝ} (hσ : 0 < σSq)
    (hs : 0 < s) :
    genGaussianIIDCRB n σSq s < genGaussianIIDCRBUnknownS n σSq s ↔ s ≠ 1 := by
  have hpos := genGaussianIIDFIUnknownS_pos hs
  have hnR : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hσ2 : 0 < σSq ^ 2 := sq_pos_of_pos hσ
  have hrew : 2 * σSq ^ 2 / s = σSq ^ 2 / (s / 2) := by field_simp [hs.ne']
  rw [genGaussianIIDCRB_def, genGaussianIIDCRBUnknownS_def, hrew, mul_lt_mul_iff_of_pos_left hnR,
    div_lt_div_iff₀ (by positivity) hpos, mul_lt_mul_iff_of_pos_left hσ2,
    add_lt_iff_neg_left, genGaussianShapeA3_lt_zero_iff one_pos hs]

/-- **Failure of universal strict CRB enlargement for all $s > 0$**:
at the Gaussian point $s = 1$, both $\mathrm{CRB}_{\mathrm{known}\,s}$ and
$\mathrm{CRB}_{\mathrm{unknown}\,s}$ equal $2\sigma^4 / n$. -/
theorem not_forall_genGaussianIIDCRB_lt_unknownS {n : ℕ} (hn : 0 < n) {σSq : ℝ} (hσ : 0 < σSq) :
    ¬ ∀ s > 0, genGaussianIIDCRB n σSq s < genGaussianIIDCRBUnknownS n σSq s := by
  intro h
  exact (genGaussianIIDCRB_lt_unknownS_iff hn hσ one_pos).mp (h 1 one_pos) rfl

/-- **Unknown-`s` CRB exceeds the Gaussian variance CRB for $0 < s < 1$** (`Fig1.pdf` dashed
curve). -/
theorem lt_genGaussianIIDCRBUnknownS_of_lt_one {n : ℕ} (hn : 0 < n) {σSq s : ℝ}
    (hσ : 0 < σSq) (hs0 : 0 < s) (hs1 : s < 1) :
    2 * σSq ^ 2 / (n : ℝ) < genGaussianIIDCRBUnknownS n σSq s :=
  (lt_genGaussianIIDCRB_of_lt_one hn hσ hs0 hs1).trans_le (genGaussianIIDCRB_le_unknownS n σSq hs0)

private lemma genGaussianShapeFIM_one_gram {s : ℝ} (hs : 0 < s) :
    let a := (2 * s)⁻¹
    s ^ 2 * genGaussianShapeFIM 1 s =
      a * ((a + 1) * Real.polygamma 1 (a + 1) - 1) + 2 * s * (genGaussianCrossW 1 s) ^ 2 := by
  intro a
  have ha : 0 < a := by positivity
  have ha1 : 0 < a + 1 := by positivity
  let μ := ProbabilityTheory.gammaMeasure a 1
  have _ : IsProbabilityMeasure μ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha one_pos
  let d : ℝ := Real.digamma a
  let M : ℝ := (3 / 2 : ℝ) * (d - Real.digamma (3 * a))
  let A : ℝ := 1 + a * M
  let B : ℝ := M - d
  have h22 := PaperLib.ProbabilityTheory.integrable_pow_mul_log_pow_gammaMeasure ha one_pos 2 2
  have h21 :=
    (PaperLib.ProbabilityTheory.integrable_pow_mul_log_pow_gammaMeasure ha one_pos 2 1).const_mul
      (2 * B)
  have h11 :=
    (PaperLib.ProbabilityTheory.integrable_pow_mul_log_pow_gammaMeasure ha one_pos 1 1).const_mul
      (2 * A)
  have h20 :=
    (PaperLib.ProbabilityTheory.integrable_pow_mul_log_pow_gammaMeasure ha one_pos 2 0).const_mul
      (B ^ 2)
  have h10 :=
    (PaperLib.ProbabilityTheory.integrable_pow_mul_log_pow_gammaMeasure ha one_pos 1 0).const_mul
      (2 * A * B)
  have h00 : Integrable (fun _ : ℝ ↦ A ^ 2) μ := integrable_const _
  have hpt :
      (fun u : ℝ ↦ s ^ 2 * (genGaussianShapeScore 1 s ((u / genGaussianC 1 s) ^ s⁻¹)) ^ 2) =ᵐ[μ]
        fun u ↦ (u ^ 2 * Real.log u ^ 2 + 2 * B * (u ^ 2 * Real.log u ^ 1)) -
          2 * A * (u ^ 1 * Real.log u ^ 1) +
          ((B ^ 2 * (u ^ 2 * Real.log u ^ 0) - 2 * A * B * (u ^ 1 * Real.log u ^ 0)) + A ^ 2) := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure a 1] with u hu
    have hsc := genGaussianShapeScore_in_u 1 hs hu one_pos
    rw [show ((1 : ℕ) : ℝ) / (2 * s) = a by simp [a, one_div],
      show (((1 : ℕ) : ℝ) + 2) / 2 *
        (Real.digamma a - Real.digamma (((1 : ℕ) + 2 : ℝ) / (2 * s))) = M by
        simp only [M, d, Nat.cast_one, a]; ring_nf] at hsc
    rw [hsc]; dsimp only [A, B, d]; simp only [pow_zero, pow_one, mul_one]; field_simp [hs.ne']
    ring
  have hΓ : Real.Gamma (a + 2) / Real.Gamma a = a * (a + 1) := by
    rw [show a + 2 = (a + 1) + 1 by ring, Real.Gamma_add_one ha1.ne', Real.Gamma_add_one ha.ne']
    field_simp [(Real.Gamma_pos_of_pos ha).ne']
  have he22 : ∫ u : ℝ, u ^ 2 * Real.log u ^ 2 ∂μ =
      a * (a + 1) * (Real.digamma (a + 2) ^ 2 + Real.polygamma 1 (a + 2)) := by
    have h := PaperLib.ProbabilityTheory.integral_pow_mul_log_sq_gammaMeasure ha one_pos 2
    simp only [Nat.cast_ofNat, one_pow, mul_one, Real.log_one, sub_zero] at h
    rwa [hΓ] at h
  have he21 : ∫ u : ℝ, u ^ 2 * Real.log u ^ 1 ∂μ = a * (a + 1) * Real.digamma (a + 2) := by
    have h := PaperLib.ProbabilityTheory.integral_pow_mul_log_gammaMeasure ha one_pos 2
    simp only [Nat.cast_ofNat, one_pow, mul_one, Real.log_one, sub_zero] at h
    rw [hΓ] at h; simpa only [pow_one] using h
  have he11 : ∫ u : ℝ, u ^ 1 * Real.log u ^ 1 ∂μ = a * Real.digamma (a + 1) := by
    simpa [pow_one, div_one, Real.log_one] using
      PaperLib.ProbabilityTheory.integral_id_mul_log_gammaMeasure ha one_pos
  have he20 : ∫ u : ℝ, u ^ 2 * Real.log u ^ 0 ∂μ = a * (a + 1) := by
    simpa [pow_zero] using TauCeti.Probability.integral_sq_gammaMeasure ha one_pos
  have he10 : ∫ u : ℝ, u ^ 1 * Real.log u ^ 0 ∂μ = a := by
    simpa [pow_zero, pow_one, div_one] using
      TauCeti.Probability.integral_id_gammaMeasure ha one_pos
  have hdig1 : Real.digamma (a + 1) = d + 1 / a :=
    Real.digamma_apply_add_one fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hdig2 : Real.digamma (a + 2) = d + 1 / a + 1 / (a + 1) := by
    rw [show a + 2 = (a + 1) + 1 by ring,
      Real.digamma_apply_add_one fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m], hdig1]
  have hpoly : Real.polygamma 1 (a + 2) = Real.polygamma 1 (a + 1) - 1 / (a + 1) ^ 2 := by
    rw [show a + 2 = (a + 1) + 1 by ring, Real.polygamma_add_one_of_pos (le_refl 1) ha1]
    norm_num [Nat.factorial]; ring
  have hw : genGaussianCrossW 1 s = -(a + 1 + a * M) := by
    rw [genGaussianCrossW_eq_digamma one_pos hs,
      show ((1 : ℕ) : ℝ) / (2 * s) = a by simp [a, one_div],
      show (((1 : ℕ) : ℝ) + 2) / (2 * s) = 3 * a by simp [a]; ring]
    dsimp only [M, d, a]; field_simp [hs.ne']; ring
  have hL1 : Integrable (fun u : ℝ ↦
      u ^ 2 * Real.log u ^ 2 + 2 * B * (u ^ 2 * Real.log u ^ 1)) μ :=
    (h22.add h21).congr (Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply])
  have hL : Integrable (fun u : ℝ ↦
      (u ^ 2 * Real.log u ^ 2 + 2 * B * (u ^ 2 * Real.log u ^ 1)) -
        2 * A * (u ^ 1 * Real.log u ^ 1)) μ :=
    (hL1.sub h11).congr (Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply])
  have hR1 : Integrable (fun u : ℝ ↦
      B ^ 2 * (u ^ 2 * Real.log u ^ 0) - 2 * A * B * (u ^ 1 * Real.log u ^ 0)) μ :=
    (h20.sub h10).congr (Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply])
  have hR : Integrable (fun u : ℝ ↦
      (B ^ 2 * (u ^ 2 * Real.log u ^ 0) - 2 * A * B * (u ^ 1 * Real.log u ^ 0)) + A ^ 2) μ :=
    (hR1.add h00).congr (Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply])
  rw [genGaussianShapeFIM_def, integral_radialPDF_genGaussian_eq_gammaMeasure one_pos hs,
    show ((1 : ℕ) : ℝ) / (2 * s) = a by simp [a, one_div],
    ← integral_const_mul, integral_congr_ae hpt, integral_add hL hR, integral_sub hL1 h11,
    integral_add h22 h21, integral_add hR1 h00, integral_sub h20 h10,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    he22, he21, he11, he20, he10, hdig2, hdig1, hpoly, hw]
  dsimp only [A, B, a]; field_simp [ha.ne', ha1.ne', hs.ne']; ring

private lemma genGaussianCrossW_one_eq_digamma_shift {s : ℝ} (hs : 0 < s) :
    let a := (2 * s)⁻¹
    genGaussianCrossW 1 s =
      -a * (1 + (3 / 2 : ℝ) * (Real.digamma (a + 1) - Real.digamma (3 * a + 1))) := by
  intro a
  have ha : 0 < a := by positivity
  have hdig1 := Real.digamma_apply_add_one (x := a)
    fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hdig3 := Real.digamma_apply_add_one (x := 3 * a)
    fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [genGaussianCrossW_eq_digamma one_pos hs, show (1 : ℕ) / (2 * s) = a by simp [a, one_div],
    show ((1 : ℕ) + 2 : ℝ) / (2 * s) = 3 * a by simp [a]; ring,
    show Real.digamma a = Real.digamma (a + 1) - 1 / a by linarith,
    show Real.digamma (3 * a) = Real.digamma (3 * a + 1) - 1 / (3 * a) by linarith]
  dsimp only [a]; field_simp [hs.ne']; ring

private lemma hasDerivAt_polygamma_of_pos (m : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Real.polygamma m) (Real.polygamma (m + 1) x) x := by
  rw [Real.polygamma_succ]
  exact (Real.differentiableAt_polygamma m fun k _ ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]).hasDerivAt

private lemma digamma_shift_diff_bounds {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    let F : ℝ → ℝ := fun u ↦ Real.digamma (3 * u + 1) - Real.digamma (u + 1)
    0 < 1 - (3 / 2 : ℝ) * F a ∧ 1 - (3 / 2 : ℝ) * F a ≤ 1 - 2 * a := by
  intro F
  let F' : ℝ → ℝ := fun u ↦ 3 * Real.polygamma 1 (3 * u + 1) - Real.polygamma 1 (u + 1)
  let F'' : ℝ → ℝ := fun u ↦ 9 * Real.polygamma 2 (3 * u + 1) - Real.polygamma 2 (u + 1)
  have hlin3 (u : ℝ) : HasDerivAt (fun t : ℝ ↦ 3 * t + 1) 3 u := by
    simpa using ((hasDerivAt_id' u).const_mul 3).add_const (1 : ℝ)
  have hlin1 (u : ℝ) : HasDerivAt (fun t : ℝ ↦ t + 1) 1 u := (hasDerivAt_id' u).add_const (1 : ℝ)
  have hF_deriv : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt F (F' u) u := fun u hu ↦
    (((hasDerivAt_digamma_of_pos (by linarith [hu.1])).comp u (hlin3 u)).congr_deriv (by ring)).sub
      (((hasDerivAt_digamma_of_pos (by linarith [hu.1])).comp u (hlin1 u)).congr_deriv (by ring))
  have hF'_deriv : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt F' (F'' u) u := fun u hu ↦
    ((((hasDerivAt_polygamma_of_pos 1 (by linarith [hu.1])).comp u
      (hlin3 u)).const_mul 3).congr_deriv (by ring)).sub
      (((hasDerivAt_polygamma_of_pos 1 (by linarith [hu.1])).comp u
        (hlin1 u)).congr_deriv (by ring))
  have hF'_pos : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), 0 < F' u := by
    intro u hu
    have hsum : HasSum (fun k : ℕ ↦ 3 / (3 * u + 1 + k) ^ 2 - 1 / (u + 1 + k) ^ 2) (F' u) :=
      (((Real.hasSum_polygamma_of_pos (le_refl 1) (by linarith [hu.1] : 0 < 3 * u + 1)).mul_left
        3).sub (Real.hasSum_polygamma_of_pos (le_refl 1)
          (by linarith [hu.1] : 0 < u + 1))).congr_fun fun k ↦ by ring
    have hterm (k : ℕ) : 0 < 3 / (3 * u + 1 + k) ^ 2 - 1 / (u + 1 + k) ^ 2 := by
      have hA : 0 < 3 * u + 1 + (k : ℝ) := by linarith [hu.1, Nat.cast_nonneg (α := ℝ) k]
      have hB : 0 < u + 1 + (k : ℝ) := by linarith [hu.1, Nat.cast_nonneg (α := ℝ) k]
      rw [sub_pos, div_lt_div_iff₀ (sq_pos_of_pos hB) (sq_pos_of_pos hA)]
      have hk1 : 1 ≤ 1 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hsq : 3 * u ^ 2 < (1 + (k : ℝ)) ^ 2 := by nlinarith [hu.1, hu.2]
      nlinarith
    exact hasSum_lt (f := 0) (i := 0) (fun k ↦ (hterm k).le) (hterm 0) hasSum_zero hsum
  have hF''_nonpos : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), F'' u ≤ 0 := by
    intro u hu
    have hsum : HasSum (fun k : ℕ ↦ 2 / (u + 1 + k) ^ 3 - 18 / (3 * u + 1 + k) ^ 3) (F'' u) :=
      (((Real.hasSum_polygamma_of_pos (by norm_num : 1 ≤ 2)
        (by linarith [hu.1] : 0 < 3 * u + 1)).mul_left 9).sub
        (Real.hasSum_polygamma_of_pos (by norm_num : 1 ≤ 2)
          (by linarith [hu.1] : 0 < u + 1))).congr_fun fun k ↦ by
        norm_num [Nat.factorial]; ring
    have hterm (k : ℕ) : 2 / (u + 1 + k) ^ 3 - 18 / (3 * u + 1 + k) ^ 3 ≤ 0 := by
      have hA : 0 < 3 * u + 1 + (k : ℝ) := by linarith [hu.1, Nat.cast_nonneg (α := ℝ) k]
      have hB : 0 < u + 1 + (k : ℝ) := by linarith [hu.1, Nat.cast_nonneg (α := ℝ) k]
      rw [sub_nonpos, div_le_div_iff₀ (pow_pos hB 3) (pow_pos hA 3)]
      have hcube : (3 * u + 1 + (k : ℝ)) ^ 3 ≤ 8 * (u + 1 + (k : ℝ)) ^ 3 := by
        calc (3 * u + 1 + (k : ℝ)) ^ 3 ≤ (2 * (u + 1 + (k : ℝ))) ^ 3 :=
              pow_le_pow_left₀ hA.le (by linarith [hu.2, Nat.cast_nonneg (α := ℝ) k]) 3
          _ = 8 * (u + 1 + (k : ℝ)) ^ 3 := by ring
      nlinarith [pow_pos hB 3]
    exact hasSum_le hterm hsum hasSum_zero
  have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) (1 / 2)) :=
    fun u hu ↦ (hF_deriv u hu).continuousAt.continuousWithinAt
  have hF_mono : StrictMonoOn F (Set.Icc (0 : ℝ) (1 / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2)) hF_cont fun u hu ↦ ?_
    rw [interior_Icc] at hu
    rw [(hF_deriv u ⟨hu.1.le, hu.2.le⟩).deriv]; exact hF'_pos u ⟨hu.1.le, hu.2.le⟩
  have hF_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) F :=
    concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 (1 / 2)) hF_cont
      (fun u hu ↦ (hF_deriv u (interior_subset hu)).hasDerivWithinAt)
      (fun u hu ↦ (hF'_deriv u (interior_subset hu)).hasDerivWithinAt)
      (fun u hu ↦ hF''_nonpos u (interior_subset hu))
  have hF0 : F 0 = 0 := by simp [F]
  have hFhalf : F (1 / 2) = 2 / 3 := by
    have h := Real.digamma_apply_add_one (x := (3 / 2 : ℝ))
      fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    simp only [F]
    rw [show (3 : ℝ) * (1 / 2) + 1 = 3 / 2 + 1 by ring,
      show (1 / 2 : ℝ) + 1 = 3 / 2 by ring, h]; norm_num
  have hFa_lt : F a < 2 / 3 := hFhalf ▸ hF_mono ⟨ha0.le, ha1.le⟩ (by norm_num) ha1
  have hFa_ge := hF_conc.2 (by norm_num : (0 : ℝ) ∈ Set.Icc 0 (1 / 2))
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 (1 / 2))
    (by linarith : 0 ≤ 1 - 2 * a) (by positivity : 0 ≤ 2 * a) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, hF0, hFhalf] at hFa_ge
  rw [show 2 * a * (1 / 2 : ℝ) = a by ring] at hFa_ge
  constructor <;> linarith

/-- **Unknown-`s` CRB is strictly smaller than the Gaussian variance CRB for $s > 1$** (`Fig1.pdf`
dashed curve). -/
theorem genGaussianIIDCRBUnknownS_lt_of_one_lt {n : ℕ} (hn : 0 < n) {σSq s : ℝ}
    (hσ : 0 < σSq) (hs1 : 1 < s) :
    genGaussianIIDCRBUnknownS n σSq s < 2 * σSq ^ 2 / (n : ℝ) := by
  have hs : 0 < s := zero_lt_one.trans hs1
  have ha : 0 < (2 * s)⁻¹ := by positivity
  have ha1 : (2 * s)⁻¹ < 1 / 2 := by
    rw [one_div]; exact inv_strictAnti₀ (by norm_num) (by linarith)
  let a : ℝ := (2 * s)⁻¹
  let F : ℝ → ℝ := fun u ↦ Real.digamma (3 * u + 1) - Real.digamma (u + 1)
  obtain ⟨hF_pos, hF_le⟩ := digamma_shift_diff_bounds ha ha1
  have hL_le : a * (1 - (3 / 2 : ℝ) * F a) ^ 2 ≤ (1 - 2 * a) * (1 / 8 : ℝ) := by
    have h1 : a * (1 - (3 / 2 : ℝ) * F a) ^ 2 ≤ a * (1 - 2 * a) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hF_pos.le hF_le 2) ha.le
    have h2 : a * (1 - 2 * a) ≤ 1 / 8 := by nlinarith [sq_nonneg (4 * a - 1)]
    have h12a : 0 ≤ 1 - 2 * a := by linarith
    nlinarith
  have hpoly : (1 / 8 : ℝ) < ((a + 1) * Real.polygamma 1 (a + 1) - 1) / 2 := by
    have hmul := mul_lt_mul_of_pos_left (polygamma_one_gt_inv_add (by positivity : 0 < a + 1))
      (by positivity : 0 < a + 1)
    rw [show (a + 1) * (1 / (a + 1) + 1 / (2 * (a + 1) ^ 2)) = 1 + 1 / (2 * (a + 1)) by
      field_simp [show a + 1 ≠ 0 by positivity]] at hmul
    have h6 : (1 / 8 : ℝ) < 1 / (4 * (a + 1)) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith [show (1 / (2 * (a + 1))) / 2 = 1 / (4 * (a + 1)) by
      field_simp [show a + 1 ≠ 0 by positivity]; ring]
  have hw_eq : genGaussianCrossW 1 s = -a * (1 - (3 / 2 : ℝ) * F a) := by
    rw [genGaussianCrossW_one_eq_digamma_shift hs]; dsimp only [a, F]; ring
  have hI33_eq := genGaussianShapeFIM_one_gram hs
  dsimp only at hI33_eq
  have hI33_pos : 0 < genGaussianShapeFIM 1 s := genGaussianShapeFIM_pos one_pos hs
  have hcross_lt : 2 * s ^ 2 * (genGaussianCrossW 1 s) ^ 2 <
      (s - 1) * (s ^ 2 * genGaussianShapeFIM 1 s) := by
    have hkey : 2 * s * (genGaussianCrossW 1 s) ^ 2 <
        (s - 1) * (a * ((a + 1) * Real.polygamma 1 (a + 1) - 1)) := by
      rw [show 2 * s * (genGaussianCrossW 1 s) ^ 2 = a * (1 - (3 / 2 : ℝ) * F a) ^ 2 by
          rw [hw_eq]; dsimp only [a]; field_simp [hs.ne'],
        show (s - 1) * (a * ((a + 1) * Real.polygamma 1 (a + 1) - 1)) =
          (1 - 2 * a) * (((a + 1) * Real.polygamma 1 (a + 1) - 1) / 2) by
          dsimp only [a]; field_simp [hs.ne']]
      exact hL_le.trans_lt (mul_lt_mul_of_pos_left hpoly (by linarith))
    rw [hI33_eq]; nlinarith
  have hhalf_lt : 1 / 2 < s / 2 + genGaussianShapeA3 1 s := by
    rw [genGaussianShapeA3_def, ← sub_pos,
      show s / 2 + -(genGaussianCrossW 1 s) ^ 2 / genGaussianShapeFIM 1 s - 1 / 2 =
        ((s - 1) * (s ^ 2 * genGaussianShapeFIM 1 s) -
          2 * s ^ 2 * (genGaussianCrossW 1 s) ^ 2) /
          (2 * s ^ 2 * genGaussianShapeFIM 1 s) by
        field_simp [hs.ne', hI33_pos.ne']; ring]
    exact div_pos (sub_pos.mpr hcross_lt) (by positivity)
  have hinv : σSq ^ 2 / (s / 2 + genGaussianShapeA3 1 s) < σSq ^ 2 / (1 / 2 : ℝ) :=
    div_lt_div_of_pos_left (sq_pos_of_pos hσ) (by norm_num) hhalf_lt
  rw [genGaussianIIDCRBUnknownS_def, show 2 * σSq ^ 2 / (n : ℝ) =
    (1 / (n : ℝ)) * (σSq ^ 2 / (1 / 2 : ℝ)) by ring]
  exact mul_lt_mul_of_pos_left hinv (div_pos one_pos (Nat.cast_pos.mpr hn))

/-- **Divergence of the unknown-`s` CRB as $s \to 0^+$** (`Fig1.pdf` dashed curve):
$\mathrm{CRB}_{\text{unknown } s}(\sigma^2) \to +\infty$ as $s \to 0^+$. -/
theorem tendsto_genGaussianIIDCRBUnknownS_zero {n : ℕ} (hn : 0 < n) {σSq : ℝ} (hσ : 0 < σSq) :
    Tendsto (genGaussianIIDCRBUnknownS n σSq) (𝓝[>] 0) Filter.atTop := by
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ (tendsto_genGaussianIIDCRB_zero hn hσ)
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  exact genGaussianIIDCRB_le_unknownS n σSq hs

/-- **Centered generalized Gaussian shape score**: $\mathrm{E}[s_s(\mathcal{Q})] = 0$ for all
$n > 0$ and $s > 0$. -/
theorem integral_genGaussianShapeScore_eq_zero {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
    ∫ q in Set.Ioi (0 : ℝ),
      genGaussianShapeScore n s q * radialPDF n (genGaussianGenerator n s) q = 0 := by
  have ha : (0 : ℝ) < (n : ℝ) / (2 * s) := by positivity
  let a : ℝ := (n : ℝ) / (2 * s)
  let M : ℝ := (((n : ℝ) + 2) / 2) *
    (Real.digamma ((n : ℝ) / (2 * s)) - Real.digamma (((n : ℝ) + 2) / (2 * s)))
  let μ := ProbabilityTheory.gammaMeasure a 1
  have _ : IsProbabilityMeasure μ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha one_pos
  have h00 : Integrable (fun _ : ℝ ↦ 1 + a * M) μ := integrable_const _
  have h11 : Integrable (fun u : ℝ ↦ u ^ 1 * Real.log u ^ 1) μ :=
    PaperLib.ProbabilityTheory.integrable_pow_mul_log_pow_gammaMeasure ha one_pos 1 1
  have h10 : Integrable (fun u : ℝ ↦ (M - Real.digamma a) * (u ^ 1 * Real.log u ^ 0)) μ :=
    (PaperLib.ProbabilityTheory.integrable_pow_mul_log_pow_gammaMeasure
      ha one_pos 1 0).const_mul _
  have h11_10 : Integrable (fun u : ℝ ↦
      u ^ 1 * Real.log u ^ 1 + (M - Real.digamma a) * (u ^ 1 * Real.log u ^ 0)) μ :=
    (h11.add h10).congr (Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply])
  have hpt :
      (fun u : ℝ ↦ genGaussianShapeScore n s ((u / genGaussianC n s) ^ s⁻¹)) =ᵐ[μ]
        fun u ↦ s⁻¹ * ((1 + a * M) - (u ^ 1 * Real.log u ^ 1 +
          (M - Real.digamma a) * (u ^ 1 * Real.log u ^ 0))) := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure a 1] with u hu
    rw [genGaussianShapeScore_in_u n hs hu hn]; dsimp only [a, M]
    simp only [pow_zero, pow_one, mul_one]; ring
  have he11 : ∫ u : ℝ, u ^ 1 * Real.log u ^ 1 ∂μ = a * Real.digamma (a + 1) := by
    simpa [pow_one, div_one, Real.log_one] using
      PaperLib.ProbabilityTheory.integral_id_mul_log_gammaMeasure ha one_pos
  have he10 : ∫ u : ℝ, u ^ 1 * Real.log u ^ 0 ∂μ = a := by
    simpa [pow_zero, pow_one, div_one] using
      TauCeti.Probability.integral_id_gammaMeasure ha one_pos
  have hdig1 : Real.digamma (a + 1) = Real.digamma a + 1 / a :=
    Real.digamma_apply_add_one fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [integral_radialPDF_genGaussian_eq_gammaMeasure hn hs, integral_congr_ae hpt,
    integral_const_mul, integral_sub h00 h11_10, integral_add h11 h10,
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
    he11, he10, hdig1]
  rw [show 1 + a * M - (a * (Real.digamma a + 1 / a) + (M - Real.digamma a) * a) =
      1 - a * a⁻¹ by rw [one_div]; ring,
    mul_inv_cancel₀ ha.ne', sub_self, mul_zero]

/-- **Location–shape cross-FIM decoupling** for the 3-parameter $(\mathbf{m}, \mathbf{\Sigma}, s)$
generalized Gaussian model under `stdRadialMeasure ι (genGaussianGenerator n s)`: the cross-FIM
integral vanishes by oddness of `ellipticalLocScore` and evenness of $\|\mathbf{y}\|^2$. -/
theorem ellipticalLocScore_genGaussianShapeScore_crossFIM_eq_zero
    {ι q₁ : Type*} [Fintype ι] [DecidableEq ι]
    (dm : Matrix ι q₁ ℝ) (S : Matrix ι ι ℝ) (n : ℕ) (s : ℝ) (k : q₁) :
    ∫ y : EuclideanSpace ℝ ι,
      ellipticalLocScore dm S (genGaussianGenerator n s) y k *
        genGaussianShapeScore n s (‖y‖ ^ 2)
      ∂(stdRadialMeasure ι (genGaussianGenerator n s)) = 0 := by
  have hneg :
      ∫ y : EuclideanSpace ℝ ι, ellipticalLocScore dm S (genGaussianGenerator n s) y k *
          genGaussianShapeScore n s (‖y‖ ^ 2)
          ∂(stdRadialMeasure ι (genGaussianGenerator n s)) =
        ∫ y : EuclideanSpace ℝ ι, ellipticalLocScore dm S (genGaussianGenerator n s) (-y) k *
          genGaussianShapeScore n s (‖-y‖ ^ 2)
          ∂(stdRadialMeasure ι (genGaussianGenerator n s)) := by
    conv_lhs =>
      rw [← (isSphericallySymmetric_stdRadialMeasure ι (genGaussianGenerator n s)).map_neg_eq_self]
    exact integral_map_equiv (MeasurableEquiv.neg (EuclideanSpace ℝ ι)) _
  have hodd : (fun y : EuclideanSpace ℝ ι ↦
      ellipticalLocScore dm S (genGaussianGenerator n s) (-y) k *
        genGaussianShapeScore n s (‖-y‖ ^ 2)) =
      fun y ↦ -(ellipticalLocScore dm S (genGaussianGenerator n s) y k *
        genGaussianShapeScore n s (‖y‖ ^ 2)) :=
    funext fun y ↦ by rw [ellipticalLocScore_neg, Pi.neg_apply, norm_neg, neg_mul]
  rw [hodd, integral_neg] at hneg; linarith

/-- Non-degenerate multi-dimensional witness on `ι = Fin 2`, `q₂ = Fin 1`, `q₃ = Fin 1`
($\mathbf{\Sigma} = \mathbf{I}_2$, $d\mathbf{\Sigma}/d\theta_2 = \mathrm{diag}(1, 0)$, and
regularized generalized Gaussian generator $g_{2, 1/2}$ with shape nuisance $s = 1/2$), jointly
inhabiting all regularity, symmetry, measurability, integrability, centered-score, FIM, and strict
CRB enlargement hypotheses of `NuisanceSchur` (`paper4.tex`, Section IV-D). -/
theorem exists_nuisance_schur_witness :
    ∃ (dS : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (dvecS : Matrix (Fin 2 × Fin 2) (Fin 1) ℝ)
      (S : Matrix (Fin 2) (Fin 2) ℝ)
      (G : RegularEllipticalGenerator 2)
      (s3 : ℝ → Fin 1 → ℝ),
      (∀ ij k, dvecS ij k = (dS k).vec ij) ∧
      S.PosDef ∧
      (∀ k, (dS k).IsSymm) ∧
      IsProbabilityMeasure (stdRadialMeasure (Fin 2) G.g) ∧
      Measurable G.g ∧
      (∀ r, Measurable (fun q ↦ s3 q r)) ∧
      (∀ r, IntegrableOn
        (fun q ↦ (q * ellipticalPhi G.g q) * s3 q r * radialPDF 2 G.g q) (Set.Ioi (0 : ℝ))) ∧
      (∀ r, IntegrableOn (fun q ↦ s3 q r * radialPDF 2 G.g q) (Set.Ioi (0 : ℝ))) ∧
      (∀ r, ∫ q in Set.Ioi (0 : ℝ), s3 q r * radialPDF 2 G.g q = 0) ∧
      (ellipticalFIM33 (ι := Fin 2) G.g s3).PosDef ∧
      (ellipticalFIM22 2 G.g dvecS S).PosDef ∧
      (ellipticalFIM22Schur (ellipticalFIM22 2 G.g dvecS S)
        (ellipticalCrossFIM23 dS S G.g s3) (ellipticalFIM33 (ι := Fin 2) G.g s3)).PosDef ∧
      ellipticalCrossW 2 G.g s3 ≠ 0 ∧
      dvecSᵀ *ᵥ S⁻¹.vec ≠ 0 ∧
      ellipticalA3 (ellipticalCrossW 2 G.g s3) (ellipticalFIM33 (ι := Fin 2) G.g s3) < 0 ∧
      ((ellipticalFIM22Schur (ellipticalFIM22 2 G.g dvecS S)
          (ellipticalCrossFIM23 dS S G.g s3) (ellipticalFIM33 (ι := Fin 2) G.g s3))⁻¹ -
        (ellipticalFIM22 2 G.g dvecS S)⁻¹).PosSemidef ∧
      (ellipticalFIM22Schur (ellipticalFIM22 2 G.g dvecS S)
        (ellipticalCrossFIM23 dS S G.g s3) (ellipticalFIM33 (ι := Fin 2) G.g s3))⁻¹ ≠
        (ellipticalFIM22 2 G.g dvecS S)⁻¹ := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := 1
  let dS : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![1, (0 : ℝ)]
  let dvecS : Matrix (Fin 2 × Fin 2) (Fin 1) ℝ :=
    Matrix.of fun ij _ ↦ (Matrix.diagonal ![1, (0 : ℝ)]).vec ij
  let s0 : ℝ := 1 / 2
  have hs0 : 0 < s0 := by norm_num
  have hn2 : 0 < (2 : ℕ) := by decide
  let G : RegularEllipticalGenerator 2 := genGaussianRegularGenerator hn2 hs0
  have hg_eq : G.g = genGaussianGenerator 2 s0 := genGaussianRegularGenerator_g hn2 hs0
  let g : ℝ → ℝ := genGaussianGenerator 2 s0
  let s3 : ℝ → Fin 1 → ℝ := fun q _ ↦ genGaussianShapeScore 2 s0 q
  have hprob : IsProbabilityMeasure (stdRadialMeasure (Fin 2) g) :=
    isProbabilityMeasure_stdRadialMeasure_genGaussian hn2 hs0 (Fin 2) (Fintype.card_fin 2)
  have hmeas_g : Measurable g := measurable_genGaussianGenerator 2 s0
  have hs3_meas : ∀ r : Fin 1, Measurable (fun q ↦ s3 q r) := fun _ ↦ by
    dsimp only [s3]
    simp_rw [genGaussianShapeScore_def]
    fun_prop
  have hint_phi : ∀ r : Fin 1, IntegrableOn
      (fun q ↦ (q * ellipticalPhi g q) * s3 q r * radialPDF 2 g q) (Set.Ioi (0 : ℝ)) :=
    fun _ ↦ integrableOn_mul_phi_genGaussianShapeScore hn2 hs0
  have hint_s3 : ∀ r : Fin 1,
      IntegrableOn (fun q ↦ s3 q r * radialPDF 2 g q) (Set.Ioi (0 : ℝ)) :=
    fun _ ↦ integrableOn_genGaussianShapeScore hn2 hs0
  have hint_centered : ∀ r : Fin 1,
      ∫ q in Set.Ioi (0 : ℝ), s3 q r * radialPDF 2 g q = 0 :=
    fun _ ↦ integral_genGaussianShapeScore_eq_zero hn2 hs0
  have hS : S.PosDef := Matrix.PosDef.one
  have hdvec : ∀ ij k, dvecS ij k = (dS k).vec ij := fun ij k ↦ by fin_cases k; rfl
  have hSinv : S⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have hv_ne : dvecSᵀ *ᵥ S⁻¹.vec ≠ 0 := by
    intro h0; have h00 := congrFun h0 0
    simp [dvecS, hSinv, Matrix.mulVec, dotProduct, Matrix.vec, Fintype.sum_prod_type,
      Fin.sum_univ_two] at h00
  have hw_ne : ellipticalCrossW 2 g s3 ≠ 0 := by
    intro h0; have h00 := congrFun h0 0
    have hne : genGaussianCrossW 2 s0 ≠ 0 :=
      mt (genGaussianCrossW_eq_zero_iff hn2 hs0).mp (by norm_num [s0])
    rw [genGaussianCrossW_eq_ellipticalCrossW] at hne; exact hne h00
  have hI33_eq : ellipticalFIM33 (ι := Fin 2) g s3 =
      Matrix.of fun (_ _ : Fin 1) ↦ genGaussianShapeFIM 2 s0 := by
    ext r s; fin_cases r; fin_cases s
    obtain ⟨e⟩ := nonempty_unitSphere' (ι := Fin 2)
    have hfac := integral_mul_sphereDirection_norm_sq e hmeas_g
      (fun q _ ↦ (genGaussianGenerator_pos hn2 hs0 q).le)
      (f := fun q ↦ (genGaussianShapeScore 2 s0 q) ^ 2)
      (by simp_rw [genGaussianShapeScore_def]; fun_prop) (h := fun _ ↦ (1 : ℝ)) continuous_const
    simp only [mul_one, integral_const, probReal_univ, smul_eq_mul, Fintype.card_fin] at hfac
    simpa [ellipticalFIM33_def, s3, sq, genGaussianShapeFIM_def] using hfac
  have hI33_pos : 0 < genGaussianShapeFIM 2 s0 := genGaussianShapeFIM_pos hn2 hs0
  have hI33 : (ellipticalFIM33 (ι := Fin 2) g s3).PosDef := by
    rw [hI33_eq, show (Matrix.of fun (_ _ : Fin 1) ↦ genGaussianShapeFIM 2 s0) =
      Matrix.diagonal (fun _ : Fin 1 ↦ genGaussianShapeFIM 2 s0) by
        ext i j; fin_cases i; fin_cases j; simp]
    exact Matrix.PosDef.diagonal fun _ ↦ hI33_pos
  have hM1 : covBasisM1 dvecS S = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [covBasisM1_def, hSinv, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, dvecS, Matrix.of_apply, Matrix.vec,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.diagonal_apply]
    norm_num
  have hM2 : covBasisM2 dvecS S = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [covBasisM2_def, hSinv, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.vecMulVec_apply, dvecS, Matrix.of_apply, Matrix.vec, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.one_apply]
    norm_num
  have hI22_eq : ellipticalFIM22 2 g dvecS S = (5 / 16 : ℝ) • 1 := by
    simp only [g, ellipticalFIM22_def, ellipticalA1_genGaussianGenerator hn2 hs0,
      ellipticalA2_genGaussianGenerator hn2 hs0, hM1, hM2, ← add_smul, genGaussianA1_def,
      genGaussianA2_def, s0]
    norm_num
  have hI22 : (ellipticalFIM22 2 g dvecS S).PosDef := by
    rw [hI22_eq]; exact Matrix.PosDef.one.smul (by norm_num)
  have hcross : ellipticalCrossFIM23 dS S g s3 =
      Matrix.vecMulVec (dvecSᵀ *ᵥ S⁻¹.vec) (ellipticalCrossW 2 g s3) := by
    simpa [Fintype.card_fin] using ellipticalCrossFIM23_eq_vecMulVec dS dvecS hS hdvec
      hmeas_g (fun q _ ↦ (genGaussianGenerator_pos hn2 hs0 q).le)
      hs3_meas (fun _ ↦ by simpa [Fintype.card_fin] using hint_phi 0)
      (fun _ ↦ by simpa [Fintype.card_fin] using hint_s3 0)
  have ha3_eq : ellipticalA3 (ellipticalCrossW 2 g s3) (ellipticalFIM33 (ι := Fin 2) g s3) =
      genGaussianShapeA3 2 s0 := by
    have hw_eq : ellipticalCrossW 2 g s3 = fun _ : Fin 1 ↦ genGaussianCrossW 2 s0 := by
      ext r; fin_cases r; exact (genGaussianCrossW_eq_ellipticalCrossW 2 s0).symm
    rw [hI33_eq, hw_eq, ← genGaussianShapeA3_eq_ellipticalA3]
  have ha3_bound : -1 / 8 ≤ genGaussianShapeA3 2 s0 := by
    let p := radialPDF 2 g
    let f2 : ℝ → ℝ := fun q ↦ (4 : ℝ)⁻¹ * (q * ellipticalPhi g q - 2)
    let f3 : ℝ → ℝ := genGaussianShapeScore 2 s0
    let t : ℝ := genGaussianCrossW 2 s0 / genGaussianShapeFIM 2 s0
    have hint_sq : IntegrableOn (fun q ↦ q ^ 2 * (ellipticalPhi g q) ^ 2 * p q)
        (Set.Ioi (0 : ℝ)) := by
      simpa only [genGaussianRegularGenerator_g, p, g] using
        (genGaussianRegularGenerator hn2 hs0).integrable_sq_score
    have hint_sc : IntegrableOn (fun q ↦ q * ellipticalPhi g q * p q)
        (Set.Ioi (0 : ℝ)) := by
      simpa only [genGaussianRegularGenerator_g, p, g] using
        (genGaussianRegularGenerator hn2 hs0).integrable_score
    have hint_p : IntegrableOn p (Set.Ioi (0 : ℝ)) := by
      simpa only [genGaussianRegularGenerator_g, p, g] using
        (genGaussianRegularGenerator hn2 hs0).integrable_radialPDF
    have hint_f2_sq : IntegrableOn (fun q ↦ (f2 q) ^ 2 * p q) (Set.Ioi (0 : ℝ)) := by
      have hcomb : IntegrableOn _ (Set.Ioi (0 : ℝ)) :=
        ((hint_sq.sub' (hint_sc.const_mul 4)).add (hint_p.const_mul 4)).const_mul (16⁻¹ : ℝ)
      refine hcomb.congr_fun (fun q _ ↦ ?_) measurableSet_Ioi
      dsimp [f2, p]
      ring
    have hint_f2f3 : IntegrableOn (fun q ↦ f2 q * f3 q * p q) (Set.Ioi (0 : ℝ)) := by
      have h1 := integrableOn_mul_phi_genGaussianShapeScore hn2 hs0
      have h2 := integrableOn_genGaussianShapeScore hn2 hs0
      have h12 : IntegrableOn _ (Set.Ioi (0 : ℝ)) := (h1.sub (h2.const_mul 2)).const_mul (4⁻¹ : ℝ)
      refine h12.congr_fun (fun q _ ↦ ?_) measurableSet_Ioi
      dsimp [f2, f3, p, g]
      ring
    have hint_f3_sq := integrableOn_genGaussianShapeScore_sq hn2 hs0
    have hnn : 0 ≤ ∫ q in Set.Ioi (0 : ℝ), (f2 q - t * f3 q) ^ 2 * p q :=
      setIntegral_nonneg measurableSet_Ioi fun q hq ↦
        mul_nonneg (sq_nonneg _) (radialPDF_pos hn2 hq (genGaussianGenerator_pos hn2 hs0 q)).le
    have hsplit : ∫ q in Set.Ioi (0 : ℝ), (f2 q - t * f3 q) ^ 2 * p q =
        (∫ q in Set.Ioi (0 : ℝ), (f2 q) ^ 2 * p q) -
          (2 * t) * (∫ q in Set.Ioi (0 : ℝ), f2 q * f3 q * p q) +
          t ^ 2 * (∫ q in Set.Ioi (0 : ℝ), (f3 q) ^ 2 * p q) := by
      have hint_sub : IntegrableOn (fun q ↦ (f2 q) ^ 2 * p q - 2 * t * (f2 q * f3 q * p q))
          (Set.Ioi (0 : ℝ)) :=
        (hint_f2_sq.sub (hint_f2f3.const_mul (2 * t))).congr
          (Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply])
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_sub hint_f2_sq (hint_f2f3.const_mul (2 * t)),
        ← integral_add hint_sub (hint_f3_sq.const_mul (t ^ 2))]
      exact setIntegral_congr_fun measurableSet_Ioi fun q _ ↦ by ring
    have hval1 : ∫ q in Set.Ioi (0 : ℝ), (f2 q) ^ 2 * p q = 1 / 8 := by
      have hcongr : ∫ q in Set.Ioi (0 : ℝ), (f2 q) ^ 2 * p q =
          (16⁻¹ : ℝ) * ∫ q in Set.Ioi (0 : ℝ),
            (q ^ 2 * (ellipticalPhi g q) ^ 2 * p q - 4 * (q * ellipticalPhi g q * p q)) +
              4 * p q := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun q _ ↦ ?_
        dsimp [f2, p]
        ring
      rw [hcongr, integral_add (hint_sq.sub' (hint_sc.const_mul 4)) (hint_p.const_mul 4),
        integral_sub hint_sq (hint_sc.const_mul 4), integral_const_mul,
        integral_const_mul]
      dsimp only [p, g]
      rw [integral_sq_score_genGaussianGenerator hn2 hs0,
        integral_score_genGaussianGenerator hn2 hs0,
        integral_radialPDF_genGaussianGenerator hn2 hs0]
      norm_num [s0]
    have hval2 : ∫ q in Set.Ioi (0 : ℝ), f2 q * f3 q * p q = genGaussianCrossW 2 s0 := by
      rw [genGaussianCrossW_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun q _ ↦ ?_
      dsimp [f2, f3, p, g]; norm_num; ring
    rw [hsplit, hval1, hval2, (genGaussianShapeFIM_def 2 s0).symm] at hnn
    have hfin : 1 / 8 + genGaussianShapeA3 2 s0 =
        1 / 8 - 2 * t * genGaussianCrossW 2 s0 + t ^ 2 * genGaussianShapeFIM 2 s0 := by
      rw [genGaussianShapeA3_def]; dsimp only [t]; field_simp [hI33_pos.ne']; ring
    linarith
  have hschur_eq : ellipticalFIM22Schur (ellipticalFIM22 2 g dvecS S)
      (ellipticalCrossFIM23 dS S g s3) (ellipticalFIM33 (ι := Fin 2) g s3) =
      (5 / 16 + genGaussianShapeA3 2 s0) • 1 := by
    rw [ellipticalFIM22Schur_eq_ofCoeffs 2 g dvecS S (ellipticalFIM33 (ι := Fin 2) g s3)
        (ellipticalCrossW 2 g s3) hcross,
      ha3_eq, ellipticalFIM22OfCoeffs_def, ellipticalA1_genGaussianGenerator hn2 hs0,
      ellipticalA2_genGaussianGenerator hn2 hs0, hM1, hM2, ← add_smul, genGaussianA1_def,
      genGaussianA2_def]
    norm_num [s0]; ring_nf
  have hschur : (ellipticalFIM22Schur (ellipticalFIM22 2 g dvecS S)
      (ellipticalCrossFIM23 dS S g s3) (ellipticalFIM33 (ι := Fin 2) g s3)).PosDef := by
    rw [hschur_eq]
    exact Matrix.PosDef.one.smul (by linarith)
  have hschur' : (ellipticalFIM22Schur (ellipticalFIM22 2 g dvecS S)
      (Matrix.vecMulVec (dvecSᵀ *ᵥ S⁻¹.vec) (ellipticalCrossW 2 g s3))
      (ellipticalFIM33 (ι := Fin 2) g s3)).PosDef := by
    rwa [← hcross]
  refine ⟨dS, dvecS, S, G, s3, ?_⟩
  simp_rw [hg_eq]
  refine ⟨hdvec, hS, fun _ ↦ Matrix.isSymm_diagonal _, hprob, hmeas_g, hs3_meas,
    hint_phi, hint_s3, hint_centered, hI33, hI22, hschur, hw_ne, hv_ne,
    (ellipticalA3_lt_zero_iff (ellipticalCrossW 2 g s3) hI33).mpr hw_ne,
    posSemidef_inv_ellipticalFIM22Schur_sub_inv _ _ hI33 hschur, ?_⟩
  rw [hcross]
  exact inv_ellipticalFIM22Schur_ne_inv_of_ne dvecS S hI33 hI22 hschur' hw_ne hv_ne

end Fig1DashedCurve

end Papers.arxiv_2604_06974
