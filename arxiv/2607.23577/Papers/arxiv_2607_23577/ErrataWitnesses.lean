module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Ranjan Bhowal, Debashis Paul, Gopal K
   Basak, Samarjit Das, "Estimation of multiple precision matrices under shared support with
   heterogeneous edge strengths", arXiv:2607.23577 (v1), https://arxiv.org/abs/2607.23577v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_23577/README.md.
-/

public import Papers.arxiv_2607_23577.Carriers
public import Papers.arxiv_2607_23577.BiConvexity
public import Papers.arxiv_2607_23577.TailBounds
public import Papers.arxiv_2607_23577.NeumannGlasso
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Real-Carrier Counterexamples for Formalization Notes (`arXiv:2607.23577v1`)

Constructive, `sorry`-free counterexamples on genuine positive-definite matrices and probability
spaces witnessing compiled-source discrepancies in `main2.tex`, proved under standard Lean axioms.

## Main declarations

- `exists_not_convexOn_mglassoObj_supNormPosDefBall`,
  `exists_offSupport_strictly_smaller_mglassoObj`
- `union_bound_reversal_counterexample`
- `kappaEta_per_pop_counterexample`, `kappaEta_per_pop_sampleThreshold_counterexample`,
  `unsquared_alpha_counterexample`
- `one_div_one_sub_gt_one`, `lemma_0_4_tildeM_counterexample`
- `subgaussian_non_prob_one_witness`
- `corollary_1_1_heterogeneous_n_counterexample`,
  `corollary_1_1_heterogeneous_n_admissible_witness`

## Source correspondence (`main2.tex`)

- `\label{Theorem 1}`, `\label{(46)}`:
  `exists_not_convexOn_mglassoObj_supNormPosDefBall`,
  `exists_offSupport_strictly_smaller_mglassoObj`.
- `\label{Lemma 0.1.1}`, `\label{(82)}`: `union_bound_reversal_counterexample`,
  `kappaEta_per_pop_counterexample`, `kappaEta_per_pop_sampleThreshold_counterexample`,
  `unsquared_alpha_counterexample`.
- `\label{Lemma 0.4}`, `\label{(77)}`: `one_div_one_sub_gt_one`,
  `lemma_0_4_tildeM_counterexample`.
- `\label{Theorem 2}` item 2, `\label{(85)}`:
  `subgaussian_non_prob_one_witness`, `corollary_1_1_heterogeneous_n_counterexample`,
  `corollary_1_1_heterogeneous_n_admissible_witness`.

## Formalization notes

Documents and witnesses compiled-source discrepancies in `arXiv:2607.23577v1`; see
Papers/arxiv_2607_23577/README.md (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2607_23577

/-! ### 1. Private Finite-Matrix Spectral and Norm Helpers -/

section MatrixHelpers
private lemma finTwo_forall {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ l, P l :=
  fun l ↦ by rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;> assumption

private def swapOffDiagMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]

private lemma quadForm_two_pos {a b u v : ℝ} (ha : 0 < a) (hb : |b| < a)
    (huv : u ≠ 0 ∨ v ≠ 0) : 0 < a * (u ^ 2 + v ^ 2) + 2 * b * (u * v) := by
  have hab : b ^ 2 < a ^ 2 := sq_lt_sq' (abs_lt.mp hb).1 (abs_lt.mp hb).2
  have hc : 0 < a - b ^ 2 / a := sub_pos.mpr ((div_lt_iff₀ ha).mpr (by nlinarith))
  rw [show a * (u ^ 2 + v ^ 2) + 2 * b * (u * v) =
      a * (u + b / a * v) ^ 2 + (a - b ^ 2 / a) * v ^ 2 by field_simp [ha.ne']; ring]
  rcases eq_or_ne v 0 with rfl | hv
  · linarith [mul_pos ha (sq_pos_iff.mpr (by simpa using huv.resolve_right (not_not.mpr rfl)))]
  · linarith [mul_nonneg ha.le (sq_nonneg (u + b / a * v)), mul_pos hc (sq_pos_iff.mpr hv)]

private lemma posDef_add_smul_swapOffDiag {a b : ℝ} (ha : 0 < a) (hb : |b| < a) :
    (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • swapOffDiagMat).PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos (by
    rw [Matrix.isHermitian_iff_isSymm]; ext i j
    fin_cases i <;> fin_cases j <;> simp [swapOffDiagMat]) fun x hx ↦ by
    have hx0 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    rw [show star x ⬝ᵥ (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • swapOffDiagMat) *ᵥ x =
        a * (x 0 ^ 2 + x 1 ^ 2) + 2 * b * (x 0 * x 1) by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, swapOffDiagMat]; ring]
    exact quadForm_two_pos ha hb hx0

private lemma one_add_smul_swapOffDiag_posDef {b : ℝ} (hb : |b| < 1) :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) + b • swapOffDiagMat).PosDef := by
  simpa [one_smul] using posDef_add_smul_swapOffDiag one_pos hb
private lemma det_one_add_smul_swapOffDiag (b : ℝ) :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) + b • swapOffDiagMat).det = 1 - b ^ 2 := by
  simp [Matrix.det_fin_two, swapOffDiagMat]; ring
private lemma trace_one_add_smul_swapOffDiag (b : ℝ) :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) + b • swapOffDiagMat).trace = 2 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, swapOffDiagMat]; ring
private lemma offDiagL1Norm_one_add_smul_swapOffDiag {b : ℝ} (hb : 0 ≤ b) :
    offDiagL1Norm ((1 : Matrix (Fin 2) (Fin 2) ℝ) + b • swapOffDiagMat) = 2 * b := by
  rw [offDiagL1Norm_eq_sum, Fin.sum_univ_two]
  simp [Fin.sum_univ_two, swapOffDiagMat, abs_of_nonneg hb]; ring
private lemma entryMaxNorm_add_smul_swapOffDiag (a b : ℝ) :
    Matrix.entryMaxNorm (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • swapOffDiagMat) =
      max |a| |b| :=
  le_antisymm ((Matrix.entryMaxNorm_le_iff _).mpr ⟨le_max_of_le_left (abs_nonneg _),
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [swapOffDiagMat]⟩) (max_le
      ((le_of_eq (by simp [swapOffDiagMat])).trans (Matrix.abs_entry_le_entryMaxNorm _ 0 0))
      ((le_of_eq (by simp [swapOffDiagMat])).trans (Matrix.abs_entry_le_entryMaxNorm _ 0 1)))

private lemma hasEigenvalueBounds_of_smul_one {n ι : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {c : ι → ℝ} {L₁ : ℝ} (hL₁ : 0 < L₁) (hc : ∀ l, L₁ < c l ∧ c l < L₁⁻¹) :
    HasEigenvalueBounds (fun l ↦ c l • (1 : Matrix n n ℝ)) L₁ := ⟨hL₁, fun l ↦ by
  have hH : (c l • (1 : Matrix n n ℝ)).IsHermitian :=
    Matrix.isHermitian_one.smul (star_trivial (c l))
  have heig : ∀ i : n, hH.eigenvalues i = c l := fun i ↦ by
    have hne : (hH.eigenvectorBasis i).ofLp ≠ 0 := fun h0 ↦ zero_ne_one <| by
      have hn := hH.eigenvectorBasis.norm_eq_one i
      rwa [show hH.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hn
    exact (smul_left_injective ℝ hne ((by rw [Matrix.smul_mulVec, Matrix.one_mulVec] :
      (c l • (1 : Matrix n n ℝ)) *ᵥ (hH.eigenvectorBasis i).ofLp =
        c l • (hH.eigenvectorBasis i).ofLp).symm.trans (hH.mulVec_eigenvectorBasis i))).symm
  obtain ⟨i, hi⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
  obtain ⟨j, hj⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
  exact ⟨hH, by rw [← hi, heig i]; exact (hc l).1, by rw [← hj, heig j]; exact (hc l).2⟩⟩

private lemma inv_smul_one {n : Type*} [Fintype n] [DecidableEq n] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix n n ℝ))⁻¹ = c⁻¹ • (1 : Matrix n n ℝ) :=
  Matrix.inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    mul_inv_cancel₀ hc, one_smul])
private lemma kappaSigma_smul_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] (c : ℝ) :
    kappaSigma (c • (1 : Matrix n n ℝ)) = |c| := by
  rw [kappaSigma_def, lInfOpNorm_smul, lInfOpNorm_one, mul_one]

private lemma kappaEta_diag_smul_one {c : ℝ} (hc : c ≠ 0) :
    kappaEta (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) {(0, 0), (1, 1)} = (c ^ 2)⁻¹ := by
  let E : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
  have hmul : edgeHessianBlock (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) E E *
      ((c ^ 2)⁻¹ • (1 : Matrix E E ℝ)) = 1 := by
    ext ⟨⟨p1, p2⟩, hp⟩ ⟨⟨q1, q2⟩, hq⟩; rw [Matrix.mul_apply]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, edgeHessianBlock_apply]
    fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;>
      simp [E] at hp hq ⊢ <;> field_simp [hc]
  let _ : Nonempty E := ⟨⟨(0, 0), by simp [E]⟩⟩
  rw [kappaEta_def, Matrix.inv_eq_right_inv hmul, lInfOpNorm_smul, lInfOpNorm_one, mul_one,
    abs_of_pos (inv_pos.mpr (sq_pos_of_ne_zero hc))]
private lemma maxRowCard_diag_finTwo :
    maxRowCard ({(0, 0), (1, 1)} : Finset (Fin 2 × Fin 2)) = 1 := by decide

private lemma isIrrepresentable_diag_finTwo {ι : Type*} (S : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (hdiag : ∀ l i j, i ≠ j → S l i j = 0) : IsIrrepresentable S {(0, 0), (1, 1)} 1 :=
  ⟨zero_lt_one, le_rfl, fun l ↦ by
    have hzero : edgeHessianBlock (S l) ({(0, 0), (1, 1)} : Finset (Fin 2 × Fin 2))ᶜ
        {(0, 0), (1, 1)} = 0 := by
      ext ⟨⟨p1, p2⟩, hp⟩ ⟨⟨q1, q2⟩, hq⟩
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hp hq
      fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;> simp at hp hq ⊢ <;>
        simp [hdiag l _ _ (by decide : (0 : Fin 2) ≠ 1),
          hdiag l _ _ (by decide : (1 : Fin 2) ≠ 0)]
    rw [hzero, Matrix.zero_mul, lInfOpNorm_zero, sub_self]⟩

private lemma perPop_diag_consts :
    let Ω₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, (4 : ℝ) • 1]
    let Sigma₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun l ↦ (Ω₀ l)⁻¹
    let E : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
    let thresh : Fin 2 → ℝ := fun l ↦
      constC1 Sigma₀ E / (2 * (maxRowCard E : ℝ) * (1 + 8 / (1 : ℝ)) * kappaEta (Sigma₀ l) E)
    Sigma₀ 0 = (1 : ℝ) • 1 ∧ Sigma₀ 1 = (1 / 4 : ℝ) • 1 ∧ kappaEta (Sigma₀ 1) E = 16 ∧
      constC1 Sigma₀ E = 1 / 3 ∧ thresh 0 = 1 / 54 ∧ thresh 1 = 1 / 864 := by
  intro Ω₀ Sigma₀ E thresh
  have hS0 : Sigma₀ 0 = (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [Sigma₀, Ω₀]
  have hS1 : Sigma₀ 1 = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simpa [Sigma₀, Ω₀] using inv_smul_one (n := Fin 2) (c := (4 : ℝ)) (by norm_num)
  have hkE0 : kappaEta (Sigma₀ 0) E = 1 := by
    rw [hS0]; simpa [E] using kappaEta_diag_smul_one (c := (1 : ℝ)) one_ne_zero
  have hkE1 : kappaEta (Sigma₀ 1) E = 16 := by
    have h := kappaEta_diag_smul_one (c := (1 / 4 : ℝ)) (by norm_num)
    norm_num at h; rw [hS1]; exact h
  have hC₁ : constC1 Sigma₀ E = 1 / 3 := by
    let g : Fin 2 → ℝ := fun l₁ ↦ min (1 / (3 * kappaSigma (Sigma₀ l₁)))
      (1 / (3 * (kappaSigma (Sigma₀ l₁)) ^ 3 * kappaEta (Sigma₀ l₁) E))
    rw [constC1_def, show Finset.univ.inf' Finset.univ_nonempty g = min (g 0) (g 1) by
      simp [Fin.univ_succ, Finset.inf'_insert]]
    dsimp [g]; rw [hkE0, hkE1, hS0, hS1]; simp only [kappaSigma_smul_one]; norm_num
  have hd : (maxRowCard E : ℝ) = 1 := by simp [E, maxRowCard_diag_finTwo]
  exact ⟨hS0, hS1, hkE1, hC₁, by dsimp [thresh]; rw [hC₁, hd, hkE0]; norm_num,
    by dsimp [thresh]; rw [hC₁, hd, hkE1]; norm_num⟩
end MatrixHelpers

/-! ### 3. Note 1: Unrestricted `mglassoObj` Non-Convexity and Off-Support Minimization -/

section Note1
/-- **Note 1a witness**: Without support restriction (`HasSupportIn · E`), for every
`lam : ℝ`, `mu > 0`, and `ε > 0`, `mglassoObj S lam mu` fails convexity on `supNormPosDefBall`
`Ω₀ ε`, even on diagonal identity precision/sample matrices satisfying `HasCommonSupport` and
`HasEigenvalueBounds`. -/
theorem exists_not_convexOn_mglassoObj_supNormPosDefBall {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : 0 < ε) :
    let Ω₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let E : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
    HasCommonSupport Ω₀ E ∧ HasEigenvalueBounds Ω₀ (1 / 2) ∧ ArePosDef S ∧
      ¬ ConvexOn ℝ (supNormPosDefBall Ω₀ ε) (mglassoObj S lam mu) := by
  intro Ω₀ S E
  refine ⟨fun _ i j ↦ by fin_cases i <;> fin_cases j <;> simp [Ω₀, E], by
    simpa [Ω₀, one_smul] using hasEigenvalueBounds_of_smul_one (n := Fin 2)
      (c := fun _ : Fin 2 ↦ (1 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 2)
      fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ Matrix.PosDef.one, fun hconv ↦ ?_⟩
  set δ : ℝ := min (ε / 4) (min (1 / 16) (Real.sqrt (mu / 200)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hδ_le_ε : 3 * δ ≤ ε := by linarith [min_le_left (ε / 4) (min (1 / 16) √(mu / 200))]
  have hδ_le_16 : δ ≤ 1 / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_sq : δ ^ 2 ≤ mu / 200 := (pow_le_pow_left₀ hδ_pos.le
    ((min_le_right _ _).trans (min_le_right _ _)) 2).trans_eq (Real.sq_sqrt (by positivity))
  have h1m4 : 0 < 1 - 4 * δ ^ 2 := by nlinarith [sq_nonneg δ]
  have hlog_bound : Real.log (1 - 4 * δ ^ 2) - Real.log (1 - 9 * δ ^ 2) ≤ 10 * δ ^ 2 := by
    have h1m9 : 1 / 2 ≤ 1 - 9 * δ ^ 2 := by nlinarith [sq_nonneg δ]
    rw [← Real.log_div h1m4.ne' (by linarith)]
    have h1 := (Real.log_le_sub_one_of_pos
      (div_pos h1m4 (by linarith : 0 < 1 - 9 * δ ^ 2))).trans_eq (div_sub_one (by linarith))
    linarith [(div_le_iff₀ (by linarith : 0 < 1 - 9 * δ ^ 2)).mpr (by nlinarith [sq_nonneg δ] :
      1 - 4 * δ ^ 2 - (1 - 9 * δ ^ 2) ≤ 10 * δ ^ 2 * (1 - 9 * δ ^ 2))]
  let J := swapOffDiagMat; let Ω₁ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1 + (3 * δ) • J
  let Ω₂ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1 + (-δ) • J, 1 + δ • J]
  let Ωmid : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1 + δ • J, 1 + (2 * δ) • J]
  have h20 : Ω₂ 0 = 1 + (-δ) • J := rfl; have h21 : Ω₂ 1 = 1 + δ • J := rfl
  have hm0 : Ωmid 0 = 1 + δ • J := rfl; have hm1 : Ωmid 1 = 1 + (2 * δ) • J := rfl
  have hball : ∀ c : ℝ, |c| ≤ ε → Matrix.entryMaxNorm ((1 : Matrix (Fin 2) (Fin 2) ℝ) + c • J - 1)
      ≤ ε := fun c hc ↦ by rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ) + c • J - 1 = (0 : ℝ) • 1 +
    c • J by simp, entryMaxNorm_add_smul_swapOffDiag, abs_zero]; exact max_le hε.le hc
  have hΩ₁_mem : Ω₁ ∈ supNormPosDefBall Ω₀ ε :=
    ⟨fun _ ↦ one_add_smul_swapOffDiag_posDef (by rw [abs_of_pos (by positivity)]; linarith),
      fun _ ↦ hball (3 * δ) (by rw [abs_of_pos (by positivity)]; exact hδ_le_ε)⟩
  have hΩ₂_mem : Ω₂ ∈ supNormPosDefBall Ω₀ ε := ⟨finTwo_forall
    (h20 ▸ one_add_smul_swapOffDiag_posDef (by simp [abs_of_pos hδ_pos]; linarith))
    (h21 ▸ one_add_smul_swapOffDiag_posDef (by simp [abs_of_pos hδ_pos]; linarith)),
    finTwo_forall (h20 ▸ hball (-δ) (by simp [abs_of_pos hδ_pos]; linarith))
      (h21 ▸ hball δ (by simp [abs_of_pos hδ_pos]; linarith))⟩
  have hineq := hconv.2 hΩ₁_mem hΩ₂_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid_eq : (1 / 2 : ℝ) • Ω₁ + (1 / 2 : ℝ) • Ω₂ = Ωmid := by
    ext l i j; rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;>
      simp [Ω₁, Ω₂, Ωmid] <;> ring
  have hmean₂ : meanMat Ω₂ = 1 := by
    ext i j; rw [meanMat_apply, Fin.sum_univ_two, h20, h21]; simp [J]; ring
  have hmeanMid : meanMat Ωmid = 1 + ((3 / 2 : ℝ) * δ) • J := by
    ext i j; rw [meanMat_apply, Fin.sum_univ_two, hm0, hm1]; simp [J]; ring
  have hpenMid : (∑ l : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2, if meanMat Ωmid i j ≠ 0 then
      (Ωmid l i j - meanMat Ωmid i j) ^ 2 / (meanMat Ωmid i j) ^ 2 else 0) = 4 / 9 := by
    rw [hmeanMid, Fin.sum_univ_two, hm0, hm1]
    simp [Fin.sum_univ_two, J, swapOffDiagMat, (by positivity : (3 / 2 : ℝ) * δ ≠ 0)]
    field_simp [hδ_pos.ne']; norm_num
  have hobj₁ : mglassoObj S lam mu Ω₁ = -2 * Real.log (1 - 9 * δ ^ 2) + 4 + lam * (6 * δ) := by
    classical rw [mglassoObj_def, Finset.sum_add_distrib, show meanMat Ω₁ = 1 + (3 * δ) • J by
      simp [Ω₁]]
    simp only [J, offDiagL1Norm_one_add_smul_swapOffDiag (by positivity : 0 ≤ 3 * δ),
      Fin.sum_univ_two, Ω₁, S, Matrix.one_mul, det_one_add_smul_swapOffDiag,
      trace_one_add_smul_swapOffDiag, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_div,
      ite_self, Finset.sum_const_zero, mul_zero, add_zero]; ring_nf
  have hobj₂ : mglassoObj S lam mu Ω₂ = -2 * Real.log (1 - δ ^ 2) + 4 := by
    classical rw [mglassoObj_def, hmean₂, show offDiagL1Norm (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 by
        simpa using offDiagL1Norm_one_add_smul_swapOffDiag (b := 0) le_rfl,
      show (∑ l : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2, if (1 : Matrix (Fin 2) (Fin 2) ℝ) i j ≠ 0 then
        (Ω₂ l i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) ^ 2 /
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j) ^ 2 else 0) = 0 by
        rw [Fin.sum_univ_two, h20, h21]; simp [Fin.sum_univ_two, J, swapOffDiagMat]]
    simp only [Fin.sum_univ_two, S, h20, h21, J, Matrix.one_mul, det_one_add_smul_swapOffDiag,
      trace_one_add_smul_swapOffDiag, mul_zero, add_zero]; ring_nf
  have hobjMid : mglassoObj S lam mu Ωmid =
      -Real.log (1 - δ ^ 2) - Real.log (1 - 4 * δ ^ 2) + 4 + lam * (3 * δ) + mu * (4 / 9) := by
    classical rw [mglassoObj_def, Finset.sum_add_distrib, hpenMid, hmeanMid]
    simp only [J, offDiagL1Norm_one_add_smul_swapOffDiag (by positivity : 0 ≤ (3 / 2 : ℝ) * δ),
      Fin.sum_univ_two, hm0, hm1, S, Matrix.one_mul, det_one_add_smul_swapOffDiag,
      trace_one_add_smul_swapOffDiag]; ring_nf
  rw [hmid_eq, smul_eq_mul, smul_eq_mul, hobjMid, hobj₁, hobj₂] at hineq; linarith

/-- **Note 1b witness**: Without restricting minimization to `HasSupportIn · E`, an
off-support positive-definite pair `Ω_off ∈ supNormPosDefBall Ω₀ (C₁ / d)` with `meanMat Ω_off`
diagonal strictly outperforms every support-restricted positive-definite family `Ω` (including
`Ω₀`) in `mglassoObj` for all `lam ≥ 0` and `mu ≥ 0`, even when every assumption of Theorem 2
holds on `(Ω₀, E)`. -/
theorem exists_offSupport_strictly_smaller_mglassoObj :
    let Ω₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (2 : ℝ) • 1
    let E : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![(1 / 2 : ℝ) • 1 + (1 / 100 : ℝ) • J, (1 / 2 : ℝ) • 1 - (1 / 100 : ℝ) • J]
    let Ω_off : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![(10000 / 2499 : ℝ) • ((1 / 2 : ℝ) • 1 - (1 / 100 : ℝ) • J),
        (10000 / 2499 : ℝ) • ((1 / 2 : ℝ) • 1 + (1 / 100 : ℝ) • J)]
    let C₁ : ℝ := constC1 (fun l ↦ (Ω₀ l)⁻¹) E
    let d : ℝ := (maxRowCard E : ℝ)
    HasCommonSupport Ω₀ E ∧ HasEigenvalueBounds Ω₀ (1 / 3) ∧
      IsIrrepresentable (fun l ↦ (Ω₀ l)⁻¹) E 1 ∧ HasMinSignalStrength Ω₀ E ∧
      ArePosDef S ∧ C₁ / d = 2 / 3 ∧
      Ω_off ∈ supNormPosDefBall Ω₀ (C₁ / d) ∧ ¬ HasSupportIn (Ω_off 0) E ∧
      HasSupportIn (meanMat Ω_off) E ∧
      ∀ {lam mu : ℝ}, 0 ≤ lam → 0 ≤ mu →
        ∀ {Ω : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ},
          ArePosDef Ω → (∀ l, HasSupportIn (Ω l) E) →
          mglassoObj S lam mu Ω_off < mglassoObj S lam mu Ω := by
  intro Ω₀ E J S Ω_off C₁ d
  have hSig0 : ∀ l, (Ω₀ l)⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun l ↦ by
    simpa [Ω₀] using inv_smul_one (n := Fin 2) (c := (2 : ℝ)) (by norm_num)
  have hC₁d : C₁ / d = 2 / 3 := by
    have hkS : ∀ l, kappaSigma ((Ω₀ l)⁻¹) = 1 / 2 := fun l ↦ by
      rw [hSig0 l, kappaSigma_smul_one]; norm_num
    have hkE : ∀ l, kappaEta ((Ω₀ l)⁻¹) E = 4 := fun l ↦ by
      have h := kappaEta_diag_smul_one (c := (1 / 2 : ℝ)) (by norm_num)
      norm_num at h; rw [hSig0 l]; exact h
    rw [show C₁ = 2 / 3 by simp only [C₁, constC1_def, hkS, hkE]; norm_num,
      show d = 1 by simp [d, E, maxRowCard_diag_finTwo], div_one]
  have hS : ArePosDef S := finTwo_forall
    (posDef_add_smul_swapOffDiag (by norm_num) (by norm_num))
    (by rw [show S 1 = (1 / 2 : ℝ) • 1 + (-(1 / 100) : ℝ) • swapOffDiagMat by
          ext i j; simp [S, J, swapOffDiagMat, sub_eq_add_neg]]
        exact posDef_add_smul_swapOffDiag (by norm_num) (by norm_num))
  have hO0 : Ω_off 0 = (5000 / 2499 : ℝ) • 1 + (-(100 / 2499) : ℝ) • J := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ω_off, J] <;> norm_num
  have hO1 : Ω_off 1 = (5000 / 2499 : ℝ) • 1 + (100 / 2499 : ℝ) • J := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ω_off, J] <;> norm_num
  have hinv_S : ∀ l, (S l)⁻¹ = Ω_off l := fun l ↦ Matrix.inv_eq_right_inv <| by
    rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;> [rw [hO0]; rw [hO1]] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [S, J, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hmeanOff : meanMat Ω_off = (5000 / 2499 : ℝ) • 1 := by
    ext i j; rw [meanMat_apply, Fin.sum_univ_two, hO0, hO1]
    simp only [Fintype.card_fin, Nat.cast_ofNat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  refine ⟨fun _ i j ↦ by fin_cases i <;> fin_cases j <;> simp [Ω₀, E],
    hasEigenvalueBounds_of_smul_one (by norm_num : (0 : ℝ) < 1 / 3)
      fun _ ↦ ⟨by norm_num, by norm_num⟩,
    isIrrepresentable_diag_finTwo (fun l ↦ (Ω₀ l)⁻¹) fun l i j hij ↦ by rw [hSig0 l]; simp [hij],
    by rw [hasMinSignalStrength_iff]; refine ⟨by simp [E, maxRowCard_diag_finTwo], fun p hp ↦ ?_⟩
       change C₁ / d + (C₁ / d) ^ ((1 : ℝ) / 4) < |meanMat Ω₀ p.1 p.2|
       have hpow : ((2 / 3 : ℝ) ^ ((1 : ℝ) / 4)) < 1 :=
         Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
       rcases Finset.mem_insert.mp hp with rfl | h1 <;>
         [skip; rw [Finset.mem_singleton.mp h1]] <;> simp [hC₁d, Ω₀] <;> linarith,
    hS, hC₁d,
    ⟨fun l ↦ by rw [← hinv_S l]; exact (hS l).inv, fun l ↦ by
      rw [hC₁d, show Ω_off l - Ω₀ l = (2 / 2499 : ℝ) • 1 +
          ((if l = 0 then -(100 / 2499) else 100 / 2499 : ℝ)) • swapOffDiagMat by
        rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;> [rw [hO0]; rw [hO1]] <;>
          ext i j <;> fin_cases i <;> fin_cases j <;> simp [Ω₀, J, swapOffDiagMat] <;> norm_num,
        entryMaxNorm_add_smul_swapOffDiag]; fin_cases l <;> norm_num⟩,
    fun h ↦ by have h01 := h 0 1 (by simp [E]); rw [hO0] at h01; simp [J] at h01,
    fun i j hij ↦ by rw [hmeanOff]; fin_cases i <;> fin_cases j <;> simp [E] at hij ⊢, ?_⟩
  intro lam mu hlam hmu Ω hΩ_pd hΩ_supp
  have hoff_obj : mglassoObj S lam mu Ω_off =
      ∑ l : Fin 2, (-Real.log (Ω_off l).det + (S l * Ω_off l).trace) := by
    classical rw [mglassoObj_def, show offDiagL1Norm (meanMat Ω_off) = 0 by
        rw [hmeanOff, offDiagL1Norm_eq_sum]; simp [Fin.sum_univ_two],
      show (∑ l : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2, if meanMat Ω_off i j ≠ 0 then
        (Ω_off l i j - meanMat Ω_off i j) ^ 2 / (meanMat Ω_off i j) ^ 2 else 0) = 0 by
        rw [hmeanOff, Fin.sum_univ_two, hO0, hO1]; simp [Fin.sum_univ_two, J]]; ring
  have hpen_nn : 0 ≤ ∑ l : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2, if meanMat Ω i j ≠ 0 then
      (Ω l i j - meanMat Ω i j) ^ 2 / (meanMat Ω i j) ^ 2 else 0 := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hΩ_ge : ∑ l, (-Real.log (Ω l).det + (S l * Ω l).trace) ≤ mglassoObj S lam mu Ω := by
    classical rw [mglassoObj_def]
    linarith [mul_nonneg hlam (offDiagL1Norm_nonneg (meanMat Ω)), mul_nonneg hmu hpen_nn]
  have hstrict : ∀ l : Fin 2, -Real.log (Ω_off l).det + (S l * Ω_off l).trace <
      -Real.log (Ω l).det + (S l * Ω l).trace := fun l ↦ by
    have hne : Ω_off l ≠ Ω l := fun heq ↦ by
      have h01 := congrFun (congrFun heq 0) 1; rw [hΩ_supp l 0 1 (by simp [E])] at h01
      rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;>
        [rw [hO0] at h01; rw [hO1] at h01] <;> simp [J] at h01
    have htan := Matrix.log_det_lt_add_trace_mul_sub (hS l).inv (hΩ_pd l)
      (by simpa [hinv_S l] using hne)
    rw [Matrix.nonsing_inv_nonsing_inv (S l) (isUnit_iff_ne_zero.mpr (hS l).det_pos.ne'),
      hinv_S l, Matrix.mul_sub, Matrix.trace_sub] at htan; linarith
  linarith [Finset.sum_lt_sum (fun l _ ↦ (hstrict l).le) ⟨0, Finset.mem_univ 0, hstrict 0⟩]
end Note1

/-! ### 4. Note 2: Reversed Union Bound in Lemma 0.1.1 and Theorem 3 -/

section Note2
/-- **Note 2 witness**: Even when `L = 2` events `A l` each hold with probability
`≥ 1 - p ^ (2 - gamma)`, their intersection `⋂ l, A l` can have probability
`1 - L * p ^ (2 - gamma) < 1 - p ^ (2 - gamma)`, refuting `Lemma 0.1.1`'s `1 - p ^ (2 - gamma)`
bound. -/
theorem union_bound_reversal_counterexample :
    let ℙ : Measure (Fin 4) := Measure.uniformOfFinset (Finset.univ : Finset (Fin 4))
    let A : Fin 2 → Set (Fin 4) := fun l ↦ {ω : Fin 4 | ω.val ≠ l.val}
    let p : ℝ := 2
    let gamma : ℝ := 4
    IsProbabilityMeasure ℙ ∧
      (∀ l : Fin 2, 1 - p ^ (2 - gamma) ≤ ℙ.real (A l)) ∧
      ℙ.real (⋂ l : Fin 2, A l) = 1 - (2 : ℝ) * p ^ (2 - gamma) ∧
      ℙ.real (⋂ l : Fin 2, A l) < 1 - p ^ (2 - gamma) := by
  intro ℙ A p gamma
  have hprob : IsProbabilityMeasure ℙ := ⟨by
    rw [Measure.uniformOfFinset_apply]; simp [ENNReal.div_self]⟩
  have hrpow : p ^ (2 - gamma) = 1 / 4 := by
    rw [show (2 : ℝ) - gamma = ((-2 : ℤ) : ℝ) by norm_num [gamma], Real.rpow_intCast]
    norm_num [p]
  have card_eq : ∀ s t : Finset (Fin 4), (∀ x, x ∈ s ↔ x ∈ t) → s.card = t.card :=
    fun _ _ h ↦ congrArg Finset.card (Finset.ext h)
  have hAl : ∀ l : Fin 2, ℙ.real (A l) = 3 / 4 := fun l ↦ by
    have hcard : (Finset.univ.filter fun x : Fin 4 ↦ x.val ≠ l.val).card = 3 := by
      rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;> decide
    classical rw [measureReal_def, Measure.uniformOfFinset_apply, ENNReal.toReal_div,
      card_eq _ (Finset.univ.filter fun x : Fin 4 ↦ x.val ≠ l.val) (fun _ ↦ by simp [A]),
      hcard]; norm_num
  have hInter : ℙ.real (⋂ l : Fin 2, A l) = 1 / 2 := by
    classical rw [measureReal_def, Measure.uniformOfFinset_apply, ENNReal.toReal_div,
      card_eq _ (Finset.univ.filter fun x : Fin 4 ↦ x.val ≠ 0 ∧ x.val ≠ 1)
        (fun _ ↦ by simp [A, Fin.forall_fin_two]),
      show (Finset.univ.filter fun x : Fin 4 ↦ x.val ≠ 0 ∧ x.val ≠ 1).card = 2 by decide]
    norm_num
  refine ⟨hprob, fun l ↦ by rw [hAl l, hrpow]; norm_num, ?_, ?_⟩ <;>
    · rw [hInter, hrpow]; norm_num
end Note2

/-! ### 5. Note 3: Per-Population `κ_{η_l^0}` and Un-Squared `(1 + 8/α)` in `(31)`/`(82)` -/

section Note3
/-- **Note 3a witness**: Per-population sample-size thresholds in `(31)` bound each `δ_l` using
its own `κ_{η_l^0}`, which does not force `δ = max_l δ_l` to satisfy `(82)` or `(75)` at a less
well-conditioned population `l = 1`. -/
theorem kappaEta_per_pop_counterexample :
    let Ω₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, (4 : ℝ) • 1]
    let Sigma₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun l ↦ (Ω₀ l)⁻¹
    let E : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
    let α : ℝ := 1
    let d : ℝ := (maxRowCard E : ℝ)
    let C₁ : ℝ := constC1 Sigma₀ E
    let thresh : Fin 2 → ℝ := fun l ↦ C₁ / (2 * d * (1 + 8 / α) * kappaEta (Sigma₀ l) E)
    let δ₀ : ℝ := 1 / 108
    let δ₁ : ℝ := 1 / 1000
    let δ : ℝ := max δ₀ δ₁
    HasCommonSupport Ω₀ E ∧ HasEigenvalueBounds Ω₀ (1 / 5) ∧ IsIrrepresentable Sigma₀ E α ∧
      0 < δ₀ ∧ δ₀ < thresh 0 ∧ 0 < δ₁ ∧ δ₁ < thresh 1 ∧
      thresh 1 < δ ∧ C₁ / d < 2 * kappaEta (Sigma₀ 1) E * (1 + 8 / α) * δ := by
  intro Ω₀ Sigma₀ E α d C₁ thresh δ₀ δ₁ δ
  obtain ⟨hS0, hS1, hkE1, hC₁_eq, ht0, ht1⟩ := perPop_diag_consts
  refine ⟨fun l i j ↦ by fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [Ω₀, E], by
    rw [show Ω₀ = fun l : Fin 2 ↦ (![(1 : ℝ), 4] l) • (1 : Matrix (Fin 2) (Fin 2) ℝ) by
      ext l i j; fin_cases l <;> simp [Ω₀]]
    exact hasEigenvalueBounds_of_smul_one (by norm_num : (0 : ℝ) < 1 / 5)
      fun l ↦ by fin_cases l <;> constructor <;> norm_num, by
    simpa [α, E] using isIrrepresentable_diag_finTwo Sigma₀ fun l i j hij ↦ by
      rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;>
        [rw [show Sigma₀ 0 = (1 : ℝ) • 1 from hS0];
         rw [show Sigma₀ 1 = (1 / 4 : ℝ) • 1 from hS1]] <;> simp [hij],
    by norm_num, by rw [show thresh 0 = 1 / 54 from ht0]; norm_num [δ₀], by norm_num,
    by rw [show thresh 1 = 1 / 864 from ht1]; norm_num [δ₁],
    by rw [show thresh 1 = 1 / 864 from ht1]; norm_num [δ, δ₀, δ₁],
    by rw [show C₁ = 1 / 3 from hC₁_eq, show d = 1 by simp [d, E, maxRowCard_diag_finTwo], hkE1]
       norm_num [α, δ, δ₀, δ₁]⟩

/-- **Note 3a sample-size witness**: Explicit sample sizes `(n₀, n₁) = (10^9, 10^12)` satisfy
`(31)` (`sampleThresholdN ... (thresh l) < n l`) for the sub-Gaussian tail profile, while
`δ = max_l δ_f(n_l, p^γ)` still violates `(82)` and `(75)` at `l = 1`. -/
theorem kappaEta_per_pop_sampleThreshold_counterexample :
    let Ω₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, (4 : ℝ) • 1]
    let Sigma₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun l ↦ (Ω₀ l)⁻¹
    let E : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
    let α : ℝ := 1
    let d : ℝ := (maxRowCard E : ℝ)
    let C₁ : ℝ := constC1 Sigma₀ E
    let thresh : Fin 2 → ℝ := fun l ↦ C₁ / (2 * d * (1 + 8 / α) * kappaEta (Sigma₀ l) E)
    let f := subGaussianTailFun 1 1
    let r : ℝ := (2 : ℝ) ^ (4 : ℝ)
    let n : Fin 2 → ℕ := ![10 ^ 9, 10 ^ 12]
    let δ : ℝ := max (tailDeviationDelta f (n 0) r) (tailDeviationDelta f (n 1) r)
    (∀ l : Fin 2, sampleThresholdN f (thresh l) r < n l) ∧
      thresh 1 < δ ∧ C₁ / d < 2 * kappaEta (Sigma₀ 1) E * (1 + 8 / α) * δ := by
  intro Ω₀ Sigma₀ E α d C₁ thresh f r n δ
  obtain ⟨_, _, hkE1, hC₁_eq, ht0, ht1⟩ := perPop_diag_consts
  have ht0' : thresh 0 = 1 / 54 := ht0; have ht1' : thresh 1 = 1 / 864 := ht1
  have hr_eq : r = 16 := by norm_num [r]
  have hlog64 : 4 < Real.log 64 ∧ Real.log 64 < 5 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num
    constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
  have hn_lt : ∀ l : Fin 2, sampleThresholdN f (thresh l) r < n l := finTwo_forall
    (Nat.cast_lt.mp ((coe_sampleThresholdN_subGaussianTailFun_le one_pos (by rw [ht0']; norm_num)
      (by rw [hr_eq]; norm_num)).trans_lt (by
        rw [subGaussianNFormula_def, hr_eq, ht0', show (n 0 : ℝ) = 10 ^ 9 by simp [n]; norm_num]
        norm_num; linarith [hlog64.2])))
    (Nat.cast_lt.mp ((coe_sampleThresholdN_subGaussianTailFun_le one_pos (by rw [ht1']; norm_num)
      (by rw [hr_eq]; norm_num)).trans_lt (by
        rw [subGaussianNFormula_def, hr_eq, ht1', show (n 1 : ℝ) = 10 ^ 12 by simp [n]; norm_num]
        norm_num; linarith [hlog64.2])))
  have hδ0_gt : 1 / 120 < tailDeviationDelta f (n 0) r := by
    rw [tailDeviationDelta_subGaussianTailFun (K₁ := 1) (M := 1) one_pos (by simp [n])
      (by rw [hr_eq]; norm_num), subGaussianDeltaFormula_def, hr_eq,
      show (4 : ℝ) * 16 = 64 by norm_num]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith [hlog64.1]) (by positivity)),
      mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
      show (n 0 : ℝ) = 10 ^ 9 by simp [n]; norm_num]; norm_num; linarith [hlog64.1]
  have hδ0_le : tailDeviationDelta f (n 0) r ≤ δ := le_max_left _ _
  refine ⟨hn_lt, by rw [ht1']; linarith [hδ0_gt.trans_le hδ0_le], by
    rw [show C₁ = 1 / 3 from hC₁_eq, show d = 1 by simp [d, E, maxRowCard_diag_finTwo], hkE1]
    norm_num [α]; linarith [hδ0_gt.trans_le hδ0_le]⟩

private def threeBlockMat (b a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![b, a, 0], ![a, b, 0], ![0, 0, 1]]
private lemma threeBlockMat_zero_off {b a : ℝ} {i j : Fin 3} (h : ¬ (i = 2 ↔ j = 2)) :
    threeBlockMat b a i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp at h <;> simp [threeBlockMat]
private lemma inv_threeBlockMat {b a : ℝ} (h : b ^ 2 - a ^ 2 ≠ 0) :
    (threeBlockMat b a)⁻¹ = threeBlockMat (b / (b ^ 2 - a ^ 2)) (-(a / (b ^ 2 - a ^ 2))) :=
  Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [threeBlockMat, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [h] <;> ring)
private lemma posDef_threeBlockMat {b a : ℝ} (hb : 0 < b) (ha : |a| < b) :
    (threeBlockMat b a).PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos
    (by rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [threeBlockMat]) fun x hx ↦ by
    rw [show star x ⬝ᵥ threeBlockMat b a *ᵥ x =
        (b * (x 0 ^ 2 + x 1 ^ 2) + 2 * a * (x 0 * x 1)) + x 2 ^ 2 by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, threeBlockMat]; ring]
    by_cases h01 : x 0 ≠ 0 ∨ x 1 ≠ 0
    · linarith [quadForm_two_pos (u := x 0) (v := x 1) hb ha h01, sq_nonneg (x 2)]
    · have hx2 : x 2 ≠ 0 := fun h2 ↦ by
        push Not at h01; exact hx (funext fun i ↦ by fin_cases i <;> simp [h01.1, h01.2, h2])
      push Not at h01; simp [h01.1, h01.2, sq_pos_iff.mpr hx2]

/-- **Note 3b witness**: On a genuine `3 × 3` block-diagonal positive-definite matrix `Ω₀`
with nontrivial edge complement `Eᶜ` and `α = 1`, `δ = 1 / 120` satisfies `(82)` with un-squared
`(1 + 8 / α)`, yet at `r = 2 * kappaEta * (1 + 8 / α) * δ`, both Lemma 0.3's bound and the actual
remainder `entryMaxNorm (invRemainder Ω₀ Δ)` strictly exceed `δ`, refuting `(65)`. -/
theorem unsquared_alpha_counterexample :
    let Ω₀ : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1, 1 / 1000, 0], ![1 / 1000, 1, 0], ![0, 0, 1]]
    let Sigma₀ : Matrix (Fin 3) (Fin 3) ℝ := Ω₀⁻¹
    let E : Finset (Fin 3 × Fin 3) := {(0, 0), (0, 1), (1, 0), (1, 1), (2, 2)}
    let α : ℝ := 1
    let d : ℝ := (maxRowCard E : ℝ)
    let C₁ : ℝ := constC1 (fun _ : Fin 1 ↦ Sigma₀) E
    let δ : ℝ := 1 / 120
    let r : ℝ := 2 * kappaEta Sigma₀ E * (1 + 8 / α) * δ
    let Δ : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![-r, 0, 0], ![0, -r, 0], ![0, 0, 0]]
    Ω₀.PosDef ∧ HasCommonSupport (fun _ : Fin 1 ↦ Ω₀) E ∧
      IsIrrepresentable (fun _ : Fin 1 ↦ Sigma₀) E α ∧ Eᶜ.Nonempty ∧
      0 < δ ∧ δ < C₁ / (2 * d * (1 + 8 / α) * kappaEta Sigma₀ E) ∧
      r ≤ 1 / (3 * d * kappaSigma Sigma₀) ∧
      δ < (3 / 2) * d * r ^ 2 * kappaSigma Sigma₀ ^ 3 ∧
      (Ω₀ + Δ).PosDef ∧ HasSupportIn Δ E ∧ Matrix.entryMaxNorm Δ = r ∧
      δ < Matrix.entryMaxNorm (invRemainder Ω₀ Δ) := by
  intro Ω₀ Sigma₀ E α d C₁ δ r Δ
  have hΩ₀_pd : Ω₀.PosDef := posDef_threeBlockMat one_pos (by norm_num)
  have hmemE : ∀ i j : Fin 3, (i, j) ∈ E ↔ (i = 2 ↔ j = 2) :=
    fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  have hSig0_eq : Sigma₀ = threeBlockMat (1000000 / 999999) (-1000 / 999999) := by
    change (threeBlockMat 1 (1 / 1000))⁻¹ = _
    rw [inv_threeBlockMat (b := (1 : ℝ)) (a := 1 / 1000) (by norm_num)]; norm_num
  have hSig0_off : ∀ {i j : Fin 3}, ¬ (i = 2 ↔ j = 2) → Sigma₀ i j = 0 := fun h ↦ by
    rw [hSig0_eq]; exact threeBlockMat_zero_off h
  have hd_eq : d = 2 := by simp [d, show maxRowCard E = 2 by decide]
  have hhess_mul : edgeHessianBlock Sigma₀ E E * edgeHessianBlock Ω₀ E E = 1 := by
    ext p q; rw [Matrix.mul_apply]
    have hzero : ∀ k : Fin 3 × Fin 3, k ∉ E → Sigma₀ p.1.1 k.1 * Sigma₀ p.1.2 k.2 = 0 :=
      fun k hk ↦ by
        by_cases h1 : p.1.1 = 2 ↔ k.1 = 2
        · rw [hSig0_off fun h2 ↦ (mt (hmemE k.1 k.2).mpr hk)
            ((h1.symm.trans ((hmemE p.1.1 p.1.2).mp p.2)).trans h2), mul_zero]
        · rw [hSig0_off h1, zero_mul]
    let f : Fin 3 × Fin 3 → ℝ :=
      fun k ↦ Sigma₀ p.1.1 k.1 * Sigma₀ p.1.2 k.2 * (Ω₀ k.1 q.1.1 * Ω₀ k.2 q.1.2)
    calc ∑ k : E, edgeHessianBlock Sigma₀ E E p k * edgeHessianBlock Ω₀ E E k q
        = ∑ k ∈ E, f k := by simpa [f, edgeHessianBlock_apply] using Finset.sum_coe_sort E f
      _ = ∑ k : Fin 3 × Fin 3, f k := Finset.sum_subset (Finset.subset_univ E) fun k _ hk ↦ by
            dsimp [f]; rw [hzero k hk, zero_mul]
      _ = (Sigma₀ * Ω₀) p.1.1 q.1.1 * (Sigma₀ * Ω₀) p.1.2 q.1.2 := by
            simp only [f, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
            refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (1 : Matrix E E ℝ) p q := by
            rw [Matrix.nonsing_inv_mul Ω₀ (isUnit_iff_ne_zero.mpr hΩ₀_pd.det_pos.ne'),
              Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
            by_cases h : p = q
            · subst h; simp
            · rcases not_and_or.mp (mt (fun ⟨h1, h2⟩ ↦ Subtype.ext (Prod.ext h1 h2)) h) with
                h1 | h2 <;> [simp [h, h1]; simp [h, h2]]
  have hhess_inv : (edgeHessianBlock Sigma₀ E E)⁻¹ = edgeHessianBlock Ω₀ E E :=
    Matrix.inv_eq_right_inv hhess_mul
  have hkSigma : kappaSigma Sigma₀ = 1000 / 999 := by
    rw [kappaSigma_def]; refine le_antisymm ((lInfOpNorm_le_iff _).mpr ⟨by norm_num, fun i ↦ by
      fin_cases i <;> simp [hSig0_eq, threeBlockMat, Fin.sum_univ_three] <;> norm_num⟩) ?_
    have h0 : ∑ j : Fin 3, |Sigma₀ 0 j| = 1000 / 999 := by
      simp [hSig0_eq, threeBlockMat, Fin.sum_univ_three]; norm_num
    linarith [((lInfOpNorm_le_iff Sigma₀).mp le_rfl).2 0]
  have hkEta : kappaEta Sigma₀ E = (1001 / 1000) ^ 2 := by
    have hsumE : ∀ p : E, (∑ q : E, |edgeHessianBlock Ω₀ E E p q|) =
        ∑ q ∈ E, |Ω₀ p.1.1 q.1 * Ω₀ p.1.2 q.2| := fun p ↦ by
      simpa [edgeHessianBlock_apply] using
        (Finset.sum_coe_sort E fun q ↦ |Ω₀ p.1.1 q.1 * Ω₀ p.1.2 q.2|)
    have hp0 : (0, 0) ∈ E := by simp [E]
    have heval : ∑ q : E, |edgeHessianBlock Ω₀ E E ⟨(0, 0), hp0⟩ q| = (1001 / 1000) ^ 2 := by
      rw [hsumE ⟨(0, 0), hp0⟩]; simp [E, Ω₀]; norm_num
    have hle : lInfOpNorm (edgeHessianBlock Ω₀ E E) ≤ (1001 / 1000) ^ 2 :=
      (lInfOpNorm_le_iff _).mpr ⟨by norm_num, fun ⟨⟨p1, p2⟩, hp⟩ ↦ by
        rw [hsumE ⟨(p1, p2), hp⟩]
        fin_cases p1 <;> fin_cases p2 <;> simp [E] at hp <;> simp [E, Ω₀] <;> norm_num⟩
    rw [kappaEta_def, hhess_inv]; exact le_antisymm hle
      (by linarith [((lInfOpNorm_le_iff (edgeHessianBlock Ω₀ E E)).mp le_rfl).2 ⟨(0, 0), hp0⟩])
  have hC₁_eq : C₁ = 1 / (3 * (1000 / 999) ^ 3 * (1001 / 1000) ^ 2) := by
    simp only [C₁, constC1_def, Finset.univ_unique, Fin.default_eq_zero, Finset.inf'_singleton,
      hkSigma, hkEta]; rw [min_eq_right (by norm_num)]
  have hr_exact : r = 3006003 / 20000000 := by dsimp [r]; rw [hkEta]; norm_num [α, δ]
  have hΩΔ_eq : Ω₀ + Δ = threeBlockMat (1 - r) (1 / 1000) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ω₀, Δ, threeBlockMat] <;> ring
  have hpert_inv : (Ω₀ + Δ)⁻¹ = threeBlockMat ((1 - r) / ((1 - r) ^ 2 - (1 / 1000) ^ 2))
      (-((1 / 1000) / ((1 - r) ^ 2 - (1 / 1000) ^ 2))) := by
    rw [hΩΔ_eq]; exact inv_threeBlockMat (by rw [hr_exact]; norm_num)
  refine ⟨hΩ₀_pd, fun _ i j ↦ by fin_cases i <;> fin_cases j <;> simp [Ω₀, E],
    ⟨zero_lt_one, le_rfl, fun _ ↦ by
      have hzero : edgeHessianBlock Sigma₀ Eᶜ E = 0 := by
        ext p q; rw [edgeHessianBlock_apply, Matrix.zero_apply]
        by_cases h1 : p.1.1 = 2 ↔ q.1.1 = 2
        · rw [hSig0_off fun h2 ↦ mt (hmemE p.1.1 p.1.2).mpr (Finset.mem_compl.mp p.2)
            ((h1.trans ((hmemE q.1.1 q.1.2).mp q.2)).trans h2.symm), mul_zero]
        · rw [hSig0_off h1, zero_mul]
      rw [hzero, Matrix.zero_mul, lInfOpNorm_zero, sub_self]⟩,
    ⟨(0, 2), by simp [E]⟩, by norm_num, by rw [hC₁_eq, hd_eq, hkEta]; norm_num [α, δ],
    by rw [hr_exact, hd_eq, hkSigma]; norm_num, by rw [hr_exact, hd_eq, hkSigma]; norm_num [δ],
    (by rw [hΩΔ_eq]; exact posDef_threeBlockMat (b := 1 - r) (a := 1 / 1000)
          (by rw [hr_exact]; norm_num) (by rw [hr_exact]; norm_num)),
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [Δ, E] at hij ⊢,
    le_antisymm ((Matrix.entryMaxNorm_le_iff _).mpr ⟨by rw [hr_exact]; norm_num, fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [Δ, hr_exact] <;> norm_num⟩)
      (by simpa [Δ, abs_neg, abs_of_pos (by rw [hr_exact]; norm_num : 0 < r)] using
        Matrix.abs_entry_le_entryMaxNorm Δ 0 0),
    (show δ < |invRemainder Ω₀ Δ 0 0| by
      have hΩ₀_inv : Ω₀⁻¹ = threeBlockMat (1000000 / 999999) (-1000 / 999999) := hSig0_eq
      rw [invRemainder_apply, hpert_inv, hΩ₀_inv]
      simp [threeBlockMat, Δ, Matrix.mul_apply, Fin.sum_univ_three]
      norm_num [hr_exact, δ]).trans_le (Matrix.abs_entry_le_entryMaxNorm _ 0 0)⟩
end Note3

/-! ### 6. Note 4: Lemma 0.4 Algebraic and Boundary Failures (`L1359`, `(76)-(77)`) -/

section Note4
/-- **Note 4a witness**: For all `0 < r < m₀`, `1 < 1 / (1 - r / m₀)`, contradicting Lemma 0.4
line 1359's claim `1 / (1 - r / |Ω̄_{ij}^0|) ≤ 1`. -/
theorem one_div_one_sub_gt_one {r m₀ : ℝ} (hr : 0 < r) (hrm : r < m₀) :
    1 < 1 / (1 - r / m₀) := by
  have hm₀ : 0 < m₀ := hr.trans hrm
  exact one_lt_one_div (sub_pos.mpr ((div_lt_one hm₀).mpr hrm)) (by linarith [div_pos hr hm₀])

/-- **Note 4b witness**: Explicit finite `2 × 2` positive-definite precision matrices and
perturbation `Δ l = (-r) • 1` satisfying Lemma 0.4's hypotheses `(76)-(77)` (`m₀ > r + r^(1/4)`
and `m₁ ≤ (-1 + √(1 + 2 r^(1/4))) / 2`) while `1 < |M̃_{1,00}|`, contradicting `(63)`. -/
theorem lemma_0_4_tildeM_counterexample :
    let r : ℝ := 1 / 16
    let m₁ : ℝ := 1 / 5
    let m₀ : ℝ := 229 / 400
    let Ω₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![(m₀ * (1 + m₁)) • (1 : Matrix (Fin 2) (Fin 2) ℝ),
        (m₀ * (1 - m₁)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)]
    let Δ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (-r) • 1
    let Ωtilde : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun l ↦ Ω₀ l + Δ l
    let E : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
    ArePosDef Ω₀ ∧ ArePosDef Ωtilde ∧ HasCommonSupport Ω₀ E ∧
      (∀ p ∈ E, r + r ^ ((1 : ℝ) / 4) < |meanMat Ω₀ p.1 p.2|) ∧
      (∀ l : Fin 2, ∀ p ∈ E,
        |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2| ≤
          (-1 + Real.sqrt (1 + 2 * r ^ ((1 : ℝ) / 4))) / 2) ∧
      (∀ l : Fin 2, Matrix.entryMaxNorm (Δ l) ≤ r ∧ HasSupportIn (Δ l) E) ∧
      1 < |hetPenaltyGrad Ωtilde 1 0 0| := by
  intro r m₁ m₀ Ω₀ Δ Ωtilde E
  have hr4 : r ^ ((1 : ℝ) / 4) = 1 / 2 := by
    rw [show r = (1 / 2 : ℝ) ^ (4 : ℕ) by norm_num [r], ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have hΩ0 : Ω₀ 0 = (m₀ * (1 + m₁)) • 1 := rfl; have hΩ1 : Ω₀ 1 = (m₀ * (1 - m₁)) • 1 := rfl
  have hΩt0 : Ωtilde 0 = (m₀ * (1 + m₁) - r) • 1 := by ext i j; simp [Ωtilde, Ω₀, Δ]; ring
  have hΩt1 : Ωtilde 1 = (m₀ * (1 - m₁) - r) • 1 := by ext i j; simp [Ωtilde, Ω₀, Δ]; ring
  have hmean₀ : meanMat Ω₀ = m₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; rw [meanMat_apply, Fin.sum_univ_two, hΩ0, hΩ1]; simp; ring
  have hsqrt2 : (7 / 5 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  refine ⟨finTwo_forall (hΩ0 ▸ Matrix.PosDef.one.smul (by norm_num [m₀, m₁]))
      (hΩ1 ▸ Matrix.PosDef.one.smul (by norm_num [m₀, m₁])),
    finTwo_forall (hΩt0 ▸ Matrix.PosDef.one.smul (by norm_num [m₀, m₁, r]))
      (hΩt1 ▸ Matrix.PosDef.one.smul (by norm_num [m₀, m₁, r])),
    fun l i j ↦ by
      fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [Ω₀, E] <;> norm_num [m₀, m₁],
    fun p hp ↦ by rw [hr4, hmean₀]; rcases Finset.mem_insert.mp hp with rfl | h1 <;>
      [skip; rw [Finset.mem_singleton.mp h1]] <;> norm_num [r, m₀],
    fun l p hp ↦ by
      rw [hr4, hmean₀, show (1 + 2 * (1 / 2 : ℝ)) = 2 by norm_num]
      rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;>
        rcases Finset.mem_insert.mp hp with rfl | h1 <;>
        [rw [hΩ0]; rw [Finset.mem_singleton.mp h1, hΩ0]; rw [hΩ1];
          rw [Finset.mem_singleton.mp h1, hΩ1]] <;> simp [m₀, m₁] <;> norm_num <;> linarith,
    fun l ↦ ⟨by rw [show Δ l = (-r) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (0 : ℝ) • swapOffDiagMat
        by simp [Δ], entryMaxNorm_add_smul_swapOffDiag]; norm_num [r], fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp [Δ, E] at hij ⊢⟩, ?_⟩
  rw [show hetPenaltyGrad Ωtilde 1 0 0 = -286021 / 265302 by
    rw [hetPenaltyGrad_apply, Fin.sum_univ_two, show meanMat Ωtilde 0 0 = m₀ - r by
      rw [meanMat_apply, Fin.sum_univ_two, hΩt0, hΩt1]; simp; ring, hΩt0, hΩt1]
    simp [m₀, m₁, r]; norm_num]; norm_num
end Note4

/-! ### 7. Note 5 & 6: Theorem 2 Item 2 Probability-1 Claim and Corollary 1.1 `(85)` -/

section Note5And6
/-- **Note 5 witness**: On the `n = m + m` independent product of binary symmetric coin pairs
`Bool × Bool`, `X` satisfies `IsSubGaussianPop` (`K₁ = 2`) with independent observations, yet for
every `δ ∈ (0, 1)`, the outlier event `{ω | δ < ‖S - Sigma₀‖_∞}` has probability strictly in
`(0, 1)`. -/
theorem subgaussian_non_prob_one_witness {m : ℕ} (hm : 0 < m) :
    let ℙ₀ : Measure (Bool × Bool) := Measure.uniformOfFinset (Finset.univ : Finset (Bool × Bool))
    let Ω := Fin (m + m) → Bool × Bool
    let ℙ : Measure Ω := Measure.pi (fun _ ↦ ℙ₀)
    let X : Fin 1 → Fin (m + m) → Ω → Fin 2 → ℝ :=
      fun _ k ω ↦ ![if (ω k).1 then 1 else -1, if (ω k).2 then 1 else -1]
    let Sigma₀ : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    IsProbabilityMeasure ℙ ∧
      ProbabilityTheory.iIndepFun (fun k ω ↦ X 0 k ω) ℙ ∧
      IsSubGaussianPop ℙ (fun _ ↦ m + m) X Sigma₀ 2 ∧
      ∀ {δ : ℝ}, 0 < δ → δ < 1 →
        0 < ℙ.real {ω | δ < Matrix.entryMaxNorm (sampleCovMat (m + m) (X 0) ω - Sigma₀ 0)} ∧
        ℙ.real {ω | δ < Matrix.entryMaxNorm (sampleCovMat (m + m) (X 0) ω - Sigma₀ 0)} < 1 := by
  intro ℙ₀ Ω ℙ X Sigma₀
  let _ : IsProbabilityMeasure ℙ₀ := ⟨by
    rw [Measure.uniformOfFinset_apply]; simp [ENNReal.div_self]⟩
  let xVec : Bool × Bool → Fin 2 → ℝ := fun b ↦ ![if b.1 then 1 else -1, if b.2 then 1 else -1]
  have hint_eval : ∀ (k : Fin (m + m)) (g : Bool × Bool → ℝ),
      ∫ ω, g (ω k) ∂ℙ = ∑ b : Bool × Bool, (1 / 4 : ℝ) * g b := fun k g ↦ by
    have heq : ∫ ω, g (ω k) ∂ℙ = ∫ b, g b ∂ℙ₀ := by
      conv_rhs => rw [← (MeasureTheory.measurePreserving_eval (fun _ ↦ ℙ₀) k).map_eq]
      exact (MeasureTheory.integral_map (measurable_pi_apply k).aemeasurable
        (measurable_of_finite g).aestronglyMeasurable).symm
    rw [heq, integral_fintype Integrable.of_finite]; exact Finset.sum_congr rfl fun b _ ↦ by
      rw [smul_eq_mul, measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem
        (Finset.mem_univ b)]; simp [ENNReal.toReal_inv]
  have hcov : ∀ l k i j, ∫ ω, X l k ω i * X l k ω j ∂ℙ = Sigma₀ l i j := fun l k i j ↦ by
    rcases Subsingleton.elim l 0 with rfl
    rw [show (∫ ω, X 0 k ω i * X 0 k ω j ∂ℙ) = ∫ ω, xVec (ω k) i * xVec (ω k) j ∂ℙ from rfl,
      hint_eval k (fun b ↦ xVec b i * xVec b j)]
    fin_cases i <;> fin_cases j <;> simp [xVec, Sigma₀, Fintype.sum_prod_type] <;> norm_num
  have hsg : ∀ l k i,
      IsSubGaussianRV ℙ (fun ω ↦ X l k ω i / Real.sqrt (Sigma₀ l i i)) 2 := fun l k i ↦ by
    rcases Subsingleton.elim l 0 with rfl
    simp_rw [show Real.sqrt (Sigma₀ 0 i i) = 1 by fin_cases i <;> simp [Sigma₀], div_one]
    have hexp : ∀ ω, Real.exp ((X 0 k ω i) ^ 2 / (2 : ℝ) ^ 2) = Real.exp (1 / 4) := fun ω ↦ by
      rw [show (X 0 k ω i) ^ 2 = 1 by
        fin_cases i <;> dsimp [X] <;> cases (ω k).1 <;> cases (ω k).2 <;> norm_num]; norm_num
    refine ⟨by norm_num, ((measurable_of_finite (fun b : Bool × Bool ↦ xVec b i)).comp
        (measurable_pi_apply k)).aestronglyMeasurable, by
      rw [show (∫ ω, X 0 k ω i ∂ℙ) = ∫ ω, xVec (ω k) i ∂ℙ from rfl,
        hint_eval k (fun b ↦ xVec b i)]; fin_cases i <;> simp [xVec, Fintype.sum_prod_type],
      by simp_rw [hexp]; exact integrable_const _, by
      simp_rw [hexp, integral_const, probReal_univ, one_smul]
      exact (lt_of_pow_lt_pow_left₀ 4 (by positivity) (by
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9] :
          (Real.exp (1 / 4 : ℝ)) ^ (4 : ℕ) < (2 : ℝ) ^ (4 : ℕ))).le⟩
  refine ⟨inferInstance, ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ xVec)
      fun _ ↦ (measurable_of_finite _).aemeasurable,
    ⟨by norm_num, fun l i ↦ by fin_cases l; fin_cases i <;> simp [Sigma₀], hcov, hsg⟩,
    fun {δ} _ hδ_lt ↦ ?_⟩
  let S_out : Set Ω := {ω | δ < Matrix.entryMaxNorm (sampleCovMat (m + m) (X 0) ω - Sigma₀ 0)}
  let ω₀ : Ω := fun _ ↦ (true, true); let ω₁ : Ω := fun k ↦ (true, decide (k.val < m))
  have hm_pos : (0 : ℝ) < (m : ℝ) + m := by positivity
  have hω₀_mem : ω₀ ∈ S_out := by
    have hcov0 : sampleCovMat (m + m) (X 0) ω₀ 0 1 = 1 := by
      rw [sampleCovMat_apply]; simp [X, ω₀, Nat.cast_add, inv_mul_cancel₀ hm_pos.ne']
    exact hδ_lt.trans_le ((show |(sampleCovMat (m + m) (X 0) ω₀ - Sigma₀ 0) 0 1| = 1 by
      rw [Matrix.sub_apply, hcov0]; simp [Sigma₀]).symm.trans_le
        (Matrix.abs_entry_le_entryMaxNorm _ 0 1))
  have hω₁_notMem : ω₁ ∉ S_out := by
    have hcov1 : sampleCovMat (m + m) (X 0) ω₁ = 1 := by
      ext i j; rw [sampleCovMat_apply, Fin.sum_univ_add]
      have hcast : ∀ x : Fin m, ω₁ (x.castAdd m) = (true, true) :=
        fun x ↦ by simp [ω₁, Fin.val_castAdd, x.isLt]
      have hadd : ∀ x : Fin m, ω₁ (x.addNat m) = (true, false) := fun x ↦ by simp [ω₁]
      fin_cases i <;> fin_cases j <;> simp [X, hcast, hadd, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] <;> field_simp [hm_pos.ne']
    change ¬ (δ < Matrix.entryMaxNorm (sampleCovMat (m + m) (X 0) ω₁ - Sigma₀ 0))
    rw [hcov1, show Sigma₀ 0 = 1 from rfl, sub_self, Matrix.entryMaxNorm_zero]; linarith
  have hsing_pos : ∀ ω : Ω, 0 < ℙ.real {ω} := fun ω ↦ by
    have hk : ∀ k, ℙ₀ {ω k} = (4 : ℝ≥0∞)⁻¹ := fun k ↦ by
      rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ (ω k))]; simp
    rw [measureReal_def, Measure.pi_singleton, Finset.prod_congr rfl fun k _ ↦ hk k,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]; simp
  refine ⟨(hsing_pos ω₀).trans_le (measureReal_mono (Set.singleton_subset_iff.mpr hω₀_mem)), ?_⟩
  linarith [(measureReal_mono (Set.subset_compl_singleton_iff.mpr hω₁_notMem)).trans_eq
    (by rw [measureReal_compl (measurableSet_singleton ω₁), probReal_univ] :
      ℙ.real ({ω₁}ᶜ : Set Ω) = 1 - ℙ.real {ω₁}), hsing_pos ω₁]

private lemma sup_diag_one_eq :
    (Finset.univ.sup' Finset.univ_nonempty fun r : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) r r) =
      1 := le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by simp)
  (Finset.le_sup' (fun r : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) r r) (Finset.mem_univ 0))

/-- **Note 6 witness**: Pulling `n_l` outside `max_l` in Corollary 1.1 `(85)` fails whenever
`0 < n₁ < n₀` (e.g., `n₀ = 1000000`, `n₁ = 100`). -/
theorem corollary_1_1_heterogeneous_n_counterexample {n₀ n₁ : ℕ}
    (hn₁ : 0 < n₁) (hlt : n₁ < n₀) :
    let Sigma₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let E : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
    let K₁ : ℝ := 1
    let p : ℝ := 2
    let gamma : ℝ := 4
    let α : ℝ := 1
    let n : Fin 2 → ℕ := ![n₀, n₁]
    let δ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun l ↦
      subGaussianDeltaFormula K₁ (Finset.univ.sup' Finset.univ_nonempty fun r ↦ Sigma₀ l r r)
        (n l) (p ^ gamma)
    16 * Real.sqrt 2 * kappaEta (Sigma₀ 0) E * (1 + 8 / α) *
        (Finset.univ.sup' Finset.univ_nonempty fun l' ↦
          (1 + 12 * K₁ ^ 2) * Finset.univ.sup' Finset.univ_nonempty fun r ↦ Sigma₀ l' r r) *
        Real.sqrt (Real.log (4 * p ^ gamma) / (n 0 : ℝ)) <
      2 * kappaEta (Sigma₀ 0) E * (1 + 8 / α) * δ := by
  intro Sigma₀ E K₁ p gamma α n δ
  have hM : ∀ l : Fin 2, (Finset.univ.sup' Finset.univ_nonempty fun r ↦ Sigma₀ l r r) = 1 :=
    fun _ ↦ sup_diag_one_eq
  have hMmax : (Finset.univ.sup' Finset.univ_nonempty fun l' : Fin 2 ↦ (1 + 12 * K₁ ^ 2) *
      Finset.univ.sup' Finset.univ_nonempty fun r ↦ Sigma₀ l' r r) = 13 := by
    simp only [hM, mul_one, K₁]; norm_num
  have hlog : 0 < Real.log (4 * p ^ gamma) := by
    rw [show p ^ gamma = 16 by norm_num [p, gamma]]; exact Real.log_pos (by norm_num)
  have hsqrt_lt : Real.sqrt (Real.log (4 * p ^ gamma) / (n₀ : ℝ)) <
      Real.sqrt (Real.log (4 * p ^ gamma) / (n₁ : ℝ)) := Real.sqrt_lt_sqrt (by positivity)
    (div_lt_div_of_pos_left hlog (Nat.cast_pos.mpr hn₁) (Nat.cast_lt.mpr hlt))
  have hδ₁_le : subGaussianDeltaFormula K₁ 1 n₁ (p ^ gamma) ≤ δ := by
    simpa [n, hM 1] using Finset.le_sup' (fun l ↦ subGaussianDeltaFormula K₁
      (Finset.univ.sup' Finset.univ_nonempty fun r ↦ Sigma₀ l r r) (n l) (p ^ gamma))
      (Finset.mem_univ (1 : Fin 2))
  have hkE : kappaEta (Sigma₀ 0) E = 1 := by
    simpa [Sigma₀, E, one_smul] using kappaEta_diag_smul_one (c := (1 : ℝ)) one_ne_zero
  rw [hMmax, hkE]; simp only [n, Matrix.cons_val_zero, α]
  have h1 := mul_lt_mul_of_pos_left hsqrt_lt (by positivity : 0 < 16 * √2 * 1 * (1 + 8 / 1) * 13)
  rw [show 16 * √2 * 1 * (1 + 8 / 1) * 13 * √(Real.log (4 * p ^ gamma) / (n₁ : ℝ)) =
      2 * 1 * (1 + 8 / 1) * subGaussianDeltaFormula K₁ 1 n₁ (p ^ gamma) by
    rw [subGaussianDeltaFormula_def]; simp only [K₁]; ring] at h1
  linarith [mul_le_mul_of_nonneg_left hδ₁_le (by positivity : (0 : ℝ) ≤ 2 * 1 * (1 + 8 / 1))]

/-- **Note 6 admissible witness**: Explicit sample sizes `(n₀, n₁) = (10^13, 10^9)` satisfy
Corollary 1.1's sample-size condition `(84)` for both populations, while the true bound strictly
exceeds `(85)`'s right-hand side at `l = 0`. -/
theorem corollary_1_1_heterogeneous_n_admissible_witness :
    let Sigma₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let E : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
    let K₁ : ℝ := 1
    let p : ℝ := 2
    let gamma : ℝ := 4
    let α : ℝ := 1
    let d : ℝ := (maxRowCard E : ℝ)
    let n : Fin 2 → ℕ := ![10 ^ 13, 10 ^ 9]
    let C₁l : Fin 2 → ℝ := fun l ↦
      (48 * Real.sqrt 2 * kappaEta (Sigma₀ l) E * (1 + 12 * K₁ ^ 2) *
        (Finset.univ.sup' Finset.univ_nonempty fun r ↦ Sigma₀ l r r) *
        Finset.univ.sup' Finset.univ_nonempty fun l₁ ↦
          max (kappaSigma (Sigma₀ l₁)) (kappaSigma (Sigma₀ l₁) ^ 3 * kappaEta (Sigma₀ l₁) E)) ^ 2
    let δ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun l ↦
      subGaussianDeltaFormula K₁ (Finset.univ.sup' Finset.univ_nonempty fun r ↦ Sigma₀ l r r)
        (n l) (p ^ gamma)
    (∀ l : Fin 2, C₁l l * d ^ 2 * (1 + 8 / α) ^ 2 * Real.log (4 * p ^ gamma) < (n l : ℝ)) ∧
      16 * Real.sqrt 2 * kappaEta (Sigma₀ 0) E * (1 + 8 / α) *
          (Finset.univ.sup' Finset.univ_nonempty fun l' ↦
            (1 + 12 * K₁ ^ 2) * Finset.univ.sup' Finset.univ_nonempty fun r ↦ Sigma₀ l' r r) *
          Real.sqrt (Real.log (4 * p ^ gamma) / (n 0 : ℝ)) <
        2 * kappaEta (Sigma₀ 0) E * (1 + 8 / α) * δ := by
  intro Sigma₀ E K₁ p gamma α d n C₁l δ
  have hkS : ∀ l : Fin 2, kappaSigma (Sigma₀ l) = 1 := fun _ ↦ by
    simpa [Sigma₀, one_smul] using kappaSigma_smul_one (n := Fin 2) 1
  have hkE : ∀ l : Fin 2, kappaEta (Sigma₀ l) E = 1 := fun _ ↦ by
    simpa [Sigma₀, E, one_smul] using kappaEta_diag_smul_one (c := (1 : ℝ)) one_ne_zero
  have hsup1 : (Finset.univ.sup' Finset.univ_nonempty fun l₁ : Fin 2 ↦ max (kappaSigma
      (Sigma₀ l₁)) (kappaSigma (Sigma₀ l₁) ^ 3 * kappaEta (Sigma₀ l₁) E)) = 1 :=
    le_antisymm (Finset.sup'_le _ _ fun l₁ _ ↦ by simp [hkS l₁, hkE l₁]) (by simp [hkS 0, hkE 0])
  have hlog64 : Real.log (4 * p ^ gamma) < 5 := by
    rw [show (4 : ℝ) * p ^ gamma = 2 ^ 6 by norm_num [p, gamma], Real.log_pow]
    norm_num; linarith [Real.log_two_lt_d9]
  refine ⟨fun l ↦ ?_, corollary_1_1_heterogeneous_n_counterexample (by norm_num) (by norm_num)⟩
  have hC₁l : C₁l l = 778752 := by
    simp only [C₁l, hkE l, show (Finset.univ.sup' Finset.univ_nonempty fun r ↦ Sigma₀ l r r) = 1
      from sup_diag_one_eq, hsup1, K₁]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [hC₁l, show d = 1 by simp [d, E, maxRowCard_diag_finTwo]]
  fin_cases l <;> simp [n, α] <;> linarith
end Note5And6

end Papers.arxiv_2607_23577
