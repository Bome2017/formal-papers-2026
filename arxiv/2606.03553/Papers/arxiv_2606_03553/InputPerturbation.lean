module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Vävinggren, Francis Bach,
   André M. H. Teixeira, Dave Zachariah, and Antônio H. Ribeiro, "A Robust Optimization
   Approach to Sparse Principal Component Analysis", arXiv:2606.03553 (v1),
   https://arxiv.org/abs/2606.03553.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Data.Real.ConjExponents
public import Papers.arxiv_2606_03553.Formulation

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases

/-!
# Input-Space vs. Latent-Space Perturbations in Adversarial PCA (`arXiv:2606.03553v1`)

This module formalizes the relationship between input-space and latent-space adversarial
perturbations for rank-one principal component reconstruction and adversarial linear regression,
the bridges to the multi-component formulation at `k = 1`, and the multi-dimensional (`k > 1`)
coupling versus decoupling phenomenon.

## Main declarations

- **Vector $\ell_p$ norms & duality**: `lpVecNorm`, `lpVecNorm_def`, `lpVecNorm_nonneg`,
  `lpVecNorm_top`, `lpVecNorm_one`, `lpVecNorm_two_sq`, `lpVecNorm_one_eq_l1VecNorm`,
  `lpVecNorm_top_eq_lInfVecNorm`, `lpVecNorm_two_sq_eq_l2VecNormSq`, `holder_dotProduct_le`,
  `exists_unit_lpVecNorm_dotProduct_eq`.
- **Adversarial losses**: `inputAdvLoss`, `latentAdvLoss`, `closedFormRankOneAdvLoss`,
  `advLinearRegSampleLoss`, `advLinearRegRisk`.
- **Adversarial linear regression**: `advLinearRegSampleLoss_eq`,
  `exists_advLinearRegSampleLoss_maximizer`, `advLinearRegRisk_eq`.
- **Rank-one equivalence, closed form & `k = 1` bridges**: `inputAdvLoss_eq_latentAdvLoss`,
  `exists_latentAdvLoss_maximizer`, `exists_inputAdvLoss_maximizer`,
  `latentAdvLoss_eq_closedForm`, `inputAdvLoss_eq_closedForm`, `inputAdvLoss_self_eq`,
  `inputAdvLoss_top_eq_l1`, `closedFormRankOneAdvLoss_one_eq_advPCAClosedFormSample`,
  `latentAdvLoss_one_eq_advPCASampleSupLoss`, `inputAdvLoss_top_eq_advPCASampleSupLoss`.
- **Multi-dimensional coupling & concrete witnesses**: `inputPert_sum_sq_le_latent_sum_sq`,
  `multiDim_latentHyperrect_sSup_eq`, `exists_strict_multiDim_coupling_witness`,
  `multiDim_coupling_sSup_gap`, `exists_nontrivial_prop3_witness`.

## Source correspondence

- `main_preprint.tex` (`arXiv:2606.03553v1`):
  - Section 3 (adversarial linear regression): `advLinearRegSampleLoss`, `advLinearRegRisk`,
    `advLinearRegSampleLoss_eq`, `advLinearRegRisk_eq`.
  - Section 5 (Proposition 3 and multi-dimensional coupling discussion) and
    Appendix B.3: `inputAdvLoss_eq_latentAdvLoss`,
    `inputAdvLoss_eq_closedForm`, `inputAdvLoss_top_eq_advPCASampleSupLoss`,
    `inputPert_sum_sq_le_latent_sum_sq`, `multiDim_coupling_sSup_gap`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2606_03553

/-! ### Canonical $\ell_p$ vector norms and Hölder duality on `Fin d → ℝ` -/

/-- Canonical $\ell_p$ norm on `Fin d → ℝ` for `p : ℝ≥0∞` via Mathlib's `PiLp`. -/
def lpVecNorm {d : ℕ} (p : ℝ≥0∞) (v : Fin d → ℝ) : ℝ :=
  ‖WithLp.toLp p v‖

/-- Definitional unfolding of `lpVecNorm`. -/
theorem lpVecNorm_def {d : ℕ} (p : ℝ≥0∞) (v : Fin d → ℝ) :
    lpVecNorm p v = ‖WithLp.toLp p v‖ := rfl

/-- Nonnegativity of `lpVecNorm`. -/
theorem lpVecNorm_nonneg {d : ℕ} (p : ℝ≥0∞) (v : Fin d → ℝ) :
    0 ≤ lpVecNorm p v := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [lpVecNorm_def, PiLp.norm_eq_card]; exact Nat.cast_nonneg _
  · rcases eq_or_ne p ⊤ with rfl | hptop
    · rw [lpVecNorm_def, PiLp.norm_toLp]; exact norm_nonneg v
    · rw [lpVecNorm_def, PiLp.norm_eq_sum (ENNReal.toReal_pos hp0 hptop)]
      exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _

/-- The $\ell_\infty$ vector norm coincides with the supremum norm on `Fin d → ℝ`. -/
theorem lpVecNorm_top {d : ℕ} (v : Fin d → ℝ) :
    lpVecNorm ⊤ v = ‖v‖ := PiLp.norm_toLp v

/-- The $\ell_1$ vector norm is the sum of absolute values of coordinates. -/
theorem lpVecNorm_one {d : ℕ} (v : Fin d → ℝ) :
    lpVecNorm 1 v = ∑ i : Fin d, |v i| := by
  rw [lpVecNorm_def, PiLp.norm_eq_of_L1]; simp [Real.norm_eq_abs]

/-- The squared $\ell_2$ vector norm is the sum of squares of coordinates. -/
theorem lpVecNorm_two_sq {d : ℕ} (v : Fin d → ℝ) :
    lpVecNorm 2 v ^ 2 = ∑ i : Fin d, v i ^ 2 := by
  rw [lpVecNorm_def, PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]

/-- Bridge identifying `lpVecNorm 1` with `l1VecNorm`. -/
@[simp]
theorem lpVecNorm_one_eq_l1VecNorm {d : ℕ} (v : Fin d → ℝ) :
    lpVecNorm 1 v = l1VecNorm v := by
  rw [lpVecNorm_one, l1VecNorm_def]

/-- Bridge identifying `lpVecNorm ⊤` with `lInfVecNorm`. -/
@[simp]
theorem lpVecNorm_top_eq_lInfVecNorm {d : ℕ} (v : Fin d → ℝ) :
    lpVecNorm ⊤ v = lInfVecNorm v := rfl

/-- Bridge identifying `lpVecNorm 2 v ^ 2` with `l2VecNormSq v`. -/
@[simp]
theorem lpVecNorm_two_sq_eq_l2VecNormSq {d : ℕ} (v : Fin d → ℝ) :
    lpVecNorm 2 v ^ 2 = l2VecNormSq v := by
  rw [lpVecNorm_two_sq, l2VecNormSq_def]

/-- The squared $\ell_2$ vector norm equals the Euclidean self dot product. -/
theorem lpVecNorm_two_sq_eq_dotProduct {d : ℕ} (v : Fin d → ℝ) :
    lpVecNorm 2 v ^ 2 = v ⬝ᵥ v := by
  rw [lpVecNorm_two_sq_eq_l2VecNormSq, l2VecNormSq_eq_dotProduct]

/-- The $\ell_p$ norm of the zero vector vanishes for every exponent `p : ℝ≥0∞`. -/
@[simp]
theorem lpVecNorm_zero {d : ℕ} (p : ℝ≥0∞) :
    lpVecNorm p (0 : Fin d → ℝ) = 0 := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [lpVecNorm_def, PiLp.norm_eq_card]; simp
  · rcases eq_or_ne p ⊤ with rfl | hptop
    · rw [lpVecNorm_top, norm_zero]
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
      rw [lpVecNorm_def, PiLp.norm_eq_sum hp_pos]
      simp [hp_pos.ne', inv_ne_zero hp_pos.ne']

/-- Negation preserves `lpVecNorm`. -/
@[simp]
theorem lpVecNorm_neg {d : ℕ} (p : ℝ≥0∞) (v : Fin d → ℝ) :
    lpVecNorm p (-v) = lpVecNorm p v := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [lpVecNorm_def, lpVecNorm_def, PiLp.norm_eq_card, PiLp.norm_eq_card]; simp
  · rcases eq_or_ne p ⊤ with rfl | hptop
    · rw [lpVecNorm_top, lpVecNorm_top, norm_neg]
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
      rw [lpVecNorm_def, lpVecNorm_def, PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]; simp

/-- Sum representation of `lpVecNorm p v` when `0 < p.toReal`. -/
theorem lpVecNorm_eq_sum {d : ℕ} {p : ℝ≥0∞} (hp : 0 < p.toReal) (v : Fin d → ℝ) :
    lpVecNorm p v = (∑ i : Fin d, |v i| ^ p.toReal) ^ (1 / p.toReal) := by
  rw [lpVecNorm_def, PiLp.norm_eq_sum hp]; simp [Real.norm_eq_abs]

/-- Positive homogeneity of `lpVecNorm` for nonzero exponents `p : ℝ≥0∞`. -/
theorem lpVecNorm_smul {d : ℕ} {p : ℝ≥0∞} (hp : p ≠ 0) (c : ℝ) (v : Fin d → ℝ) :
    lpVecNorm p (c • v) = |c| * lpVecNorm p v := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · rw [lpVecNorm_top, lpVecNorm_top, norm_smul, Real.norm_eq_abs]
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp hp_top
    rw [lpVecNorm_eq_sum hp_pos, lpVecNorm_eq_sum hp_pos]
    have hsum : ∑ i : Fin d, |(c • v) i| ^ p.toReal =
        |c| ^ p.toReal * ∑ i : Fin d, |v i| ^ p.toReal := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (v i))]
    rw [hsum, Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    congr 1
    rw [← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Characterization of `lpVecNorm ⊤ v ≤ δ` for `0 ≤ δ` via coordinate bounds. -/
theorem lpVecNorm_top_le_iff {d : ℕ} (v : Fin d → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    lpVecNorm ⊤ v ≤ δ ↔ ∀ i : Fin d, |v i| ≤ δ := by
  rw [lpVecNorm_top, pi_norm_le_iff_of_nonneg hδ]; simp [Real.norm_eq_abs]

/-- Hölder's inequality for the Euclidean dot product on `Fin d → ℝ`. -/
theorem holder_dotProduct_le {d : ℕ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (u v : Fin d → ℝ) :
    |u ⬝ᵥ v| ≤ lpVecNorm p u * lpVecNorm q v := by
  have htri : |u ⬝ᵥ v| ≤ ∑ i : Fin d, |u i| * |v i| := by
    rw [dotProduct]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun i _ ↦ abs_mul (u i) (v i))
  refine htri.trans ?_
  rcases eq_or_ne p 1 with rfl | hp1
  · have hq : q = ⊤ := (hpq.symm.eq_top_iff_eq_one).mpr rfl
    subst hq
    rw [lpVecNorm_one, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg (u i))
    rw [lpVecNorm_top, ← Real.norm_eq_abs]; exact norm_le_pi_norm v i
  · rcases eq_or_ne p ⊤ with rfl | hptop
    · have hq : q = 1 := (hpq.eq_top_iff_eq_one).mp rfl
      subst hq
      rw [lpVecNorm_one, mul_comm, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (v i))
      rw [lpVecNorm_top, ← Real.norm_eq_abs]; exact norm_le_pi_norm u i
    · have hqtop : q ≠ ⊤ := (hpq.symm.ne_top_iff_ne_one).mpr hp1
      have hpq_real : p.toReal.HolderConjugate q.toReal := hpq.toReal_of_ne_top hptop hqtop
      rw [lpVecNorm_eq_sum hpq_real.pos, lpVecNorm_eq_sum hpq_real.symm.pos]
      have hholder :=
        Real.inner_le_Lp_mul_Lq Finset.univ (fun i ↦ |u i|) (fun i ↦ |v i|) hpq_real
      simp_rw [abs_abs] at hholder
      exact hholder

private lemma mul_posSign (t : ℝ) : t * posSign t = |t| := by
  rw [mul_comm, posSign_mul_self_eq_abs]

/-- Exact dual-norm attainment for `lpVecNorm`: for any conjugate pair `p, q : ℝ≥0∞` and vector
`β : Fin d → ℝ`, there exists `ν : Fin d → ℝ` with `lpVecNorm p ν ≤ 1` and
`β ⬝ᵥ ν = lpVecNorm q β`. -/
theorem exists_unit_lpVecNorm_dotProduct_eq {d : ℕ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (β : Fin d → ℝ) :
    ∃ ν : Fin d → ℝ, lpVecNorm p ν ≤ 1 ∧ β ⬝ᵥ ν = lpVecNorm q β := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, by rw [lpVecNorm_zero]; exact zero_le_one, ?_⟩
    rw [Subsingleton.elim β 0, lpVecNorm_zero, dotProduct_zero]
  · have huniv : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    rcases eq_or_ne p 1 with rfl | hp1
    · have hq : q = ⊤ := (hpq.symm.eq_top_iff_eq_one).mpr rfl
      subst hq
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin d ↦ |β i|) huniv
      refine ⟨Pi.single i₀ (posSign (β i₀)), ?_, ?_⟩
      · rw [lpVecNorm_one]
        have hsum : ∑ i : Fin d, |Pi.single (M := fun _ ↦ ℝ) i₀ (posSign (β i₀)) i| =
            |posSign (β i₀)| :=
          (Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hj])
            (fun hmem ↦ False.elim (hmem (Finset.mem_univ i₀)))).trans (by simp)
        rw [hsum, abs_posSign_eq_one]
      · rw [dotProduct]
        have hsum : ∑ i : Fin d, β i * Pi.single (M := fun _ ↦ ℝ) i₀ (posSign (β i₀)) i =
            β i₀ * posSign (β i₀) :=
          (Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hj])
            (fun hmem ↦ False.elim (hmem (Finset.mem_univ i₀)))).trans (by simp)
        rw [hsum, mul_posSign, lpVecNorm_top]
        refine le_antisymm (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm β i₀) ?_
        rw [pi_norm_le_iff_of_nonneg (abs_nonneg (β i₀))]
        intro i; rw [Real.norm_eq_abs]; exact hi₀ i (Finset.mem_univ i)
    · rcases eq_or_ne p ⊤ with rfl | hptop
      · have hq : q = 1 := (hpq.eq_top_iff_eq_one).mp rfl
        subst hq
        refine ⟨fun i ↦ posSign (β i), ?_, ?_⟩
        · rw [lpVecNorm_top_le_iff _ zero_le_one]; intro i; rw [abs_posSign_eq_one]
        · rw [dotProduct, lpVecNorm_one]
          exact Finset.sum_congr rfl fun i _ ↦ mul_posSign (β i)
      · have hqtop : q ≠ ⊤ := (hpq.symm.ne_top_iff_ne_one).mpr hp1
        have hpq_real : p.toReal.HolderConjugate q.toReal := hpq.toReal_of_ne_top hptop hqtop
        by_cases hM : lpVecNorm q β = 0
        · exact ⟨0, by simp, by simp [hM]⟩
        · have hM_pos : 0 < lpVecNorm q β :=
            lt_of_le_of_ne (lpVecNorm_nonneg q β) (Ne.symm hM)
          set M := lpVecNorm q β
          have hq_pos : 0 < q.toReal := hpq_real.symm.pos
          have hp_pos : 0 < p.toReal := hpq_real.pos
          have hMq : M ^ q.toReal = ∑ i : Fin d, |β i| ^ q.toReal := by
            have hdef : M = (∑ i : Fin d, |β i| ^ q.toReal) ^ (1 / q.toReal) :=
              lpVecNorm_eq_sum hq_pos β
            rw [hdef, one_div, Real.rpow_inv_rpow
              (Finset.sum_nonneg fun _ _ ↦ by positivity) hq_pos.ne']
          have hMq_pos : 0 < M ^ q.toReal := Real.rpow_pos_of_pos hM_pos _
          refine ⟨fun i ↦ posSign (β i) * (|β i| / M) ^ (q.toReal - 1), ?_, ?_⟩
          · rw [lpVecNorm_eq_sum hp_pos]
            have hexp : (q.toReal - 1) * p.toReal = q.toReal :=
              hpq_real.symm.sub_one_mul_conj
            have hsum_eq : ∑ i : Fin d,
                |posSign (β i) * (|β i| / M) ^ (q.toReal - 1)| ^ p.toReal = 1 := by
              have hterm : ∀ i : Fin d,
                  |posSign (β i) * (|β i| / M) ^ (q.toReal - 1)| ^ p.toReal =
                    |β i| ^ q.toReal / M ^ q.toReal := fun i ↦ by
                rw [abs_mul, abs_posSign_eq_one, one_mul,
                  abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
                  ← Real.rpow_mul (by positivity), hexp,
                  Real.div_rpow (abs_nonneg (β i)) hM_pos.le]
              simp_rw [hterm]
              rw [← Finset.sum_div, ← hMq, div_self hMq_pos.ne']
            rw [hsum_eq, Real.one_rpow]
          · rw [dotProduct]
            have hterm : ∀ i : Fin d,
                β i * (posSign (β i) * (|β i| / M) ^ (q.toReal - 1)) =
                  M * (|β i| ^ q.toReal / M ^ q.toReal) := fun i ↦ by
              rw [← mul_assoc, mul_posSign]
              by_cases hbi : β i = 0
              · simp [hbi, Real.zero_rpow hpq_real.symm.sub_one_ne_zero,
                  Real.zero_rpow hq_pos.ne']
              · have hratio_pos : 0 < |β i| / M := div_pos (abs_pos.mpr hbi) hM_pos
                rw [Real.rpow_sub_one hratio_pos.ne',
                  Real.div_rpow (abs_nonneg (β i)) hM_pos.le]
                field_simp
            simp_rw [hterm]
            rw [← Finset.mul_sum, ← Finset.sum_div, ← hMq, div_self hMq_pos.ne', mul_one]

/-! ### Rank-one adversarial reconstruction and linear regression losses -/

/-- Worst-case rank-one reconstruction loss under input perturbations bounded in $\ell_p$ norm
by `δ`: `sup_{‖Δx‖_p ≤ δ} ‖x - α βᵀ (x + Δx)‖₂²`. -/
def inputAdvLoss {d : ℕ} (p : ℝ≥0∞) (x α β : Fin d → ℝ) (δ : ℝ) : ℝ :=
  sSup {‖WithLp.toLp 2 (x - (β ⬝ᵥ (x + dx)) • α)‖ ^ 2 |
    (dx : Fin d → ℝ) (_ : lpVecNorm p dx ≤ δ)}

/-- Worst-case rank-one reconstruction loss under scalar latent perturbations bounded by
`|r| ≤ δ ‖β‖_q`: `sup_{|r| ≤ δ ‖β‖_q} ‖x - α (βᵀ x + r)‖₂²`. -/
def latentAdvLoss {d : ℕ} (q : ℝ≥0∞) (x α β : Fin d → ℝ) (δ : ℝ) : ℝ :=
  sSup {‖WithLp.toLp 2 (x - (β ⬝ᵥ x + r) • α)‖ ^ 2 |
    (r : ℝ) (_ : |r| ≤ δ * lpVecNorm q β)}

/-- Closed-form rank-one adversarial reconstruction objective:
`‖x - α (αᵀ x)‖₂² + (|βᵀ x - αᵀ x| + δ ‖β‖_q)²`. -/
def closedFormRankOneAdvLoss {d : ℕ} (q : ℝ≥0∞) (x α β : Fin d → ℝ) (δ : ℝ) : ℝ :=
  ‖WithLp.toLp 2 (x - (α ⬝ᵥ x) • α)‖ ^ 2 +
    (|β ⬝ᵥ x - α ⬝ᵥ x| + δ * lpVecNorm q β) ^ 2

/-- Sample-level worst-case squared loss for adversarial linear regression with $\ell_p$
input perturbation budget `δ`. -/
def advLinearRegSampleLoss {d : ℕ} (p : ℝ≥0∞) (x β : Fin d → ℝ) (y δ : ℝ) : ℝ :=
  sSup {(y - β ⬝ᵥ (x + dx)) ^ 2 | (dx : Fin d → ℝ) (_ : lpVecNorm p dx ≤ δ)}

/-- Empirical risk for adversarial linear regression over data matrix `X` and targets `y`. -/
def advLinearRegRisk {n d : ℕ} (p : ℝ≥0∞) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : Fin n → ℝ) (β : Fin d → ℝ) (δ : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, advLinearRegSampleLoss p (X i) β (y i) δ

private lemma dotProduct_ball_eq_abs_le {d : ℕ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (β : Fin d → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    {r : ℝ | ∃ dx : Fin d → ℝ, lpVecNorm p dx ≤ δ ∧ β ⬝ᵥ dx = r} =
      {r : ℝ | |r| ≤ δ * lpVecNorm q β} := by
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨dx, hdx, rfl⟩
    calc
      |β ⬝ᵥ dx| = |dx ⬝ᵥ β| := by rw [dotProduct_comm]
      _ ≤ lpVecNorm p dx * lpVecNorm q β := holder_dotProduct_le hpq dx β
      _ ≤ δ * lpVecNorm q β :=
        mul_le_mul_of_nonneg_right hdx (lpVecNorm_nonneg q β)
  · intro hr
    obtain ⟨ν, hν_norm, hν_dot⟩ := exists_unit_lpVecNorm_dotProduct_eq hpq β
    by_cases hM : lpVecNorm q β = 0
    · have hr0 : r = 0 := abs_nonpos_iff.mp (hr.trans_eq (by simp [hM]))
      exact ⟨0, by simpa using hδ, by simp [hr0]⟩
    · have hM_pos : 0 < lpVecNorm q β :=
        lt_of_le_of_ne (lpVecNorm_nonneg q β) (Ne.symm hM)
      refine ⟨(r / lpVecNorm q β) • ν, ?_, ?_⟩
      · rw [lpVecNorm_smul hpq.ne_zero, abs_div, abs_of_pos hM_pos]
        calc
          (|r| / lpVecNorm q β) * lpVecNorm p ν
              ≤ (|r| / lpVecNorm q β) * 1 :=
            mul_le_mul_of_nonneg_left hν_norm (by positivity)
          _ = |r| / lpVecNorm q β := mul_one _
          _ ≤ δ := (div_le_iff₀ hM_pos).mpr hr
      · rw [dotProduct_smul, smul_eq_mul, hν_dot, div_mul_cancel₀ _ hM]

private lemma image_dotProduct_ball {d : ℕ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (β : Fin d → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (f : ℝ → ℝ) :
    {f (β ⬝ᵥ dx) | (dx : Fin d → ℝ) (_ : lpVecNorm p dx ≤ δ)} =
      {f r | (r : ℝ) (_ : |r| ≤ δ * lpVecNorm q β)} := by
  have hset := dotProduct_ball_eq_abs_le hpq β hδ
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨dx, hdx, rfl⟩
    have hr : β ⬝ᵥ dx ∈ {r : ℝ | |r| ≤ δ * lpVecNorm q β} := by
      rw [← hset]; exact ⟨dx, hdx, rfl⟩
    exact ⟨β ⬝ᵥ dx, hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    have hdx : r ∈ {r : ℝ | ∃ dx : Fin d → ℝ, lpVecNorm p dx ≤ δ ∧ β ⬝ᵥ dx = r} := by
      rw [hset]; exact hr
    rcases hdx with ⟨dx, hdx, rfl⟩
    exact ⟨dx, hdx, rfl⟩

private lemma sSup_const_add_sq_add {C e M : ℝ} (hM : 0 ≤ M) :
    sSup {C + (e + r) ^ 2 | (r : ℝ) (_ : |r| ≤ M)} = C + (|e| + M) ^ 2 := by
  have hbound : ∀ r : ℝ, |r| ≤ M → C + (e + r) ^ 2 ≤ C + (|e| + M) ^ 2 := fun r hr ↦ by
    have habs : |e + r| ≤ |e| + M := (abs_add_le e r).trans (add_le_add_right hr _)
    have hsq : (e + r) ^ 2 ≤ (|e| + M) ^ 2 := by
      rw [← sq_abs (e + r)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    exact add_le_add_right hsq C
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨C + (e + 0) ^ 2, 0, by simpa using hM, rfl⟩ ?_
    rintro z ⟨r, hr, rfl⟩; exact hbound r hr
  · refine le_csSup ⟨C + (|e| + M) ^ 2, ?_⟩ ⟨posSign e * M, ?_, ?_⟩
    · rintro z ⟨r, hr, rfl⟩; exact hbound r hr
    · rw [abs_mul, abs_posSign_eq_one, one_mul, abs_of_nonneg hM]
    · congr 1
      rw [posSign_def]
      split_ifs with he
      · rw [one_mul, abs_of_nonneg he]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge he)]; ring

private lemma sSup_const_add_quad_attained {A B C M : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) :
    ∃ r : ℝ, |r| ≤ M ∧
      A * r ^ 2 + B * r + C = sSup {A * s ^ 2 + B * s + C | (s : ℝ) (_ : |s| ≤ M)} := by
  let r₀ : ℝ := posSign B * M
  have hr₀_abs : |r₀| ≤ M := by
    rw [abs_mul, abs_posSign_eq_one, one_mul, abs_of_nonneg hM]
  have hbound : ∀ s : ℝ, |s| ≤ M → A * s ^ 2 + B * s + C ≤ A * r₀ ^ 2 + B * r₀ + C :=
    fun s hs ↦ by
      have hs_sq : s ^ 2 ≤ r₀ ^ 2 := by
        rw [← sq_abs s, ← sq_abs r₀, abs_mul, abs_posSign_eq_one, one_mul, abs_of_nonneg hM]
        exact pow_le_pow_left₀ (abs_nonneg s) hs 2
      have hBs : B * s ≤ B * r₀ := by
        calc
          B * s ≤ |B * s| := le_abs_self _
          _ = |B| * |s| := abs_mul B s
          _ ≤ |B| * M := mul_le_mul_of_nonneg_left hs (abs_nonneg B)
          _ = B * r₀ := by dsimp [r₀]; rw [← mul_assoc, mul_posSign]
      linarith [mul_le_mul_of_nonneg_left hs_sq hA]
  refine ⟨r₀, hr₀_abs, le_antisymm ?_ ?_⟩
  · refine le_csSup ⟨A * r₀ ^ 2 + B * r₀ + C, ?_⟩ ⟨r₀, hr₀_abs, rfl⟩
    rintro z ⟨s, hs, rfl⟩; exact hbound s hs
  · refine csSup_le ⟨A * 0 ^ 2 + B * 0 + C, 0, by simpa using hM, rfl⟩ ?_
    rintro z ⟨s, hs, rfl⟩; exact hbound s hs

private lemma norm_sq_sub_smul_eq {d : ℕ} (x α : Fin d → ℝ) (t : ℝ) :
    ‖WithLp.toLp 2 (x - t • α)‖ ^ 2 =
      (α ⬝ᵥ α) * t ^ 2 - 2 * (α ⬝ᵥ x) * t + ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [← lpVecNorm_def (2 : ℝ≥0∞), ← lpVecNorm_def (2 : ℝ≥0∞), lpVecNorm_two_sq, lpVecNorm_two_sq,
    dotProduct, dotProduct]
  have hexp : ∀ i : Fin d, (x i - t * α i) ^ 2 =
      (α i * α i) * t ^ 2 - 2 * (α i * x i) * t + x i ^ 2 := fun _ ↦ by ring
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hexp, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

private lemma norm_sq_sub_smul_unit_eq {d : ℕ} (x α : Fin d → ℝ)
    (hα : ‖WithLp.toLp 2 α‖ = 1) (t : ℝ) :
    ‖WithLp.toLp 2 (x - t • α)‖ ^ 2 =
      ‖WithLp.toLp 2 (x - (α ⬝ᵥ x) • α)‖ ^ 2 + (t - α ⬝ᵥ x) ^ 2 := by
  have hα_dot : α ⬝ᵥ α = 1 := by
    rw [← lpVecNorm_two_sq_eq_dotProduct, lpVecNorm_def, hα, one_pow]
  rw [norm_sq_sub_smul_eq x α t, norm_sq_sub_smul_eq x α (α ⬝ᵥ x), hα_dot]
  ring

/-! ### Main equivalence theorems and `k = 1` bridges -/

/-- Closed-form evaluation of the sample-level adversarial linear regression loss for
conjugate exponents `p, q : ℝ≥0∞` and perturbation radius `δ ≥ 0`. -/
theorem advLinearRegSampleLoss_eq {d : ℕ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (x β : Fin d → ℝ) (y : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    advLinearRegSampleLoss p x β y δ = (|y - β ⬝ᵥ x| + δ * lpVecNorm q β) ^ 2 := by
  unfold advLinearRegSampleLoss
  have hfun : ∀ dx : Fin d → ℝ,
      (y - β ⬝ᵥ (x + dx)) ^ 2 = ((β ⬝ᵥ x - y) + β ⬝ᵥ dx) ^ 2 := fun dx ↦ by
    rw [dotProduct_add]; ring
  simp_rw [hfun]
  rw [image_dotProduct_ball hpq β hδ (fun r : ℝ ↦ ((β ⬝ᵥ x - y) + r) ^ 2)]
  have hs := sSup_const_add_sq_add (C := 0) (e := β ⬝ᵥ x - y)
    (mul_nonneg hδ (lpVecNorm_nonneg q β))
  simp only [zero_add] at hs
  rw [hs, abs_sub_comm]

/-- Explicit attainment of the supremum in the sample-level adversarial linear regression loss
for conjugate exponents `p, q : ℝ≥0∞` and `δ ≥ 0`. -/
theorem exists_advLinearRegSampleLoss_maximizer {d : ℕ} {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) (x β : Fin d → ℝ) (y : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ dx : Fin d → ℝ, lpVecNorm p dx ≤ δ ∧
      (y - β ⬝ᵥ (x + dx)) ^ 2 = advLinearRegSampleLoss p x β y δ := by
  let r : ℝ := posSign (β ⬝ᵥ x - y) * (δ * lpVecNorm q β)
  have hr_abs : |r| ≤ δ * lpVecNorm q β := by
    rw [abs_mul, abs_posSign_eq_one, one_mul,
      abs_of_nonneg (mul_nonneg hδ (lpVecNorm_nonneg q β))]
  have hr_mem : r ∈ {s : ℝ | ∃ dx : Fin d → ℝ, lpVecNorm p dx ≤ δ ∧ β ⬝ᵥ dx = s} := by
    rw [dotProduct_ball_eq_abs_le hpq β hδ]; exact hr_abs
  rcases hr_mem with ⟨dx, hdx, hdot⟩
  refine ⟨dx, hdx, ?_⟩
  rw [advLinearRegSampleLoss_eq hpq x β y hδ, dotProduct_add, hdot]
  dsimp [r]; rw [posSign_def]
  split_ifs with he
  · have hlin : y - (β ⬝ᵥ x + 1 * (δ * lpVecNorm q β)) =
        -(|y - β ⬝ᵥ x| + δ * lpVecNorm q β) := by
      rw [abs_sub_comm, abs_of_nonneg he]; ring
    rw [hlin, neg_sq]
  · have hlin : y - (β ⬝ᵥ x + -1 * (δ * lpVecNorm q β)) =
        |y - β ⬝ᵥ x| + δ * lpVecNorm q β := by
      rw [abs_of_pos (by linarith : 0 < y - β ⬝ᵥ x)]; ring
    rw [hlin]

/-- Closed-form equivalence for the empirical adversarial linear regression risk across all
conjugate exponents `p, q : ℝ≥0∞` and `δ ≥ 0`. -/
theorem advLinearRegRisk_eq {n d : ℕ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (β : Fin d → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    advLinearRegRisk p X y β δ =
      (1 / (n : ℝ)) * ∑ i : Fin n, (|y i - β ⬝ᵥ X i| + δ * lpVecNorm q β) ^ 2 := by
  unfold advLinearRegRisk
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ advLinearRegSampleLoss_eq hpq (X i) β (y i) hδ

/-- Exact equivalence between rank-one input-space $\ell_p$ perturbations and scalar
latent-space perturbations for conjugate exponents `p, q : ℝ≥0∞` and `δ ≥ 0`. -/
theorem inputAdvLoss_eq_latentAdvLoss {d : ℕ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (x α β : Fin d → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    inputAdvLoss p x α β δ = latentAdvLoss q x α β δ := by
  unfold inputAdvLoss latentAdvLoss
  simp_rw [dotProduct_add]
  rw [image_dotProduct_ball hpq β hδ
    (fun r : ℝ ↦ ‖WithLp.toLp 2 (x - (β ⬝ᵥ x + r) • α)‖ ^ 2)]

/-- Explicit attainment of the supremum in the latent-space rank-one adversarial loss for
`δ ≥ 0`. -/
theorem exists_latentAdvLoss_maximizer {d : ℕ} (q : ℝ≥0∞) (x α β : Fin d → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ r : ℝ, |r| ≤ δ * lpVecNorm q β ∧
      ‖WithLp.toLp 2 (x - (β ⬝ᵥ x + r) • α)‖ ^ 2 = latentAdvLoss q x α β δ := by
  unfold latentAdvLoss
  have hpoly : ∀ s : ℝ, ‖WithLp.toLp 2 (x - (β ⬝ᵥ x + s) • α)‖ ^ 2 =
      (α ⬝ᵥ α) * s ^ 2 + (2 * (α ⬝ᵥ α * (β ⬝ᵥ x) - α ⬝ᵥ x)) * s +
        ((α ⬝ᵥ α) * (β ⬝ᵥ x) ^ 2 - 2 * (α ⬝ᵥ x) * (β ⬝ᵥ x) + ‖WithLp.toLp 2 x‖ ^ 2) :=
    fun s ↦ by rw [norm_sq_sub_smul_eq x α (β ⬝ᵥ x + s)]; ring
  simp_rw [hpoly]
  have hα_nonneg : 0 ≤ α ⬝ᵥ α := by
    rw [← lpVecNorm_two_sq_eq_dotProduct]; exact sq_nonneg _
  exact sSup_const_add_quad_attained hα_nonneg (mul_nonneg hδ (lpVecNorm_nonneg q β))

/-- Explicit attainment of the supremum in the input-space rank-one adversarial loss for
conjugate exponents `p, q : ℝ≥0∞` and `δ ≥ 0`. -/
theorem exists_inputAdvLoss_maximizer {d : ℕ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (x α β : Fin d → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ dx : Fin d → ℝ, lpVecNorm p dx ≤ δ ∧
      ‖WithLp.toLp 2 (x - (β ⬝ᵥ (x + dx)) • α)‖ ^ 2 = inputAdvLoss p x α β δ := by
  obtain ⟨r, hr_abs, hr_eq⟩ := exists_latentAdvLoss_maximizer q x α β hδ
  have hr_mem : r ∈ {r : ℝ | ∃ dx : Fin d → ℝ, lpVecNorm p dx ≤ δ ∧ β ⬝ᵥ dx = r} := by
    rw [dotProduct_ball_eq_abs_le hpq β hδ]; exact hr_abs
  rcases hr_mem with ⟨dx, hdx, rfl⟩
  refine ⟨dx, hdx, ?_⟩
  rw [dotProduct_add, hr_eq, inputAdvLoss_eq_latentAdvLoss hpq x α β hδ]

/-- Closed-form evaluation of the latent-space rank-one adversarial loss when `‖α‖₂ = 1`
and `δ ≥ 0`. -/
theorem latentAdvLoss_eq_closedForm {d : ℕ} (q : ℝ≥0∞) (x α β : Fin d → ℝ)
    (hα : ‖WithLp.toLp 2 α‖ = 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    latentAdvLoss q x α β δ = closedFormRankOneAdvLoss q x α β δ := by
  unfold latentAdvLoss closedFormRankOneAdvLoss
  have hfun : ∀ r : ℝ, ‖WithLp.toLp 2 (x - (β ⬝ᵥ x + r) • α)‖ ^ 2 =
      ‖WithLp.toLp 2 (x - (α ⬝ᵥ x) • α)‖ ^ 2 + ((β ⬝ᵥ x - α ⬝ᵥ x) + r) ^ 2 := fun r ↦ by
    rw [norm_sq_sub_smul_unit_eq x α hα (β ⬝ᵥ x + r)]; ring_nf
  simp_rw [hfun]
  exact sSup_const_add_sq_add (mul_nonneg hδ (lpVecNorm_nonneg q β))

/-- Closed-form evaluation of the input-space rank-one adversarial loss for conjugate
exponents `p, q : ℝ≥0∞` when `‖α‖₂ = 1` and `δ ≥ 0`. -/
theorem inputAdvLoss_eq_closedForm {d : ℕ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (x α β : Fin d → ℝ) (hα : ‖WithLp.toLp 2 α‖ = 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    inputAdvLoss p x α β δ = closedFormRankOneAdvLoss q x α β δ :=
  (inputAdvLoss_eq_latentAdvLoss hpq x α β hδ).trans
    (latentAdvLoss_eq_closedForm q x α β hα hδ)

/-- Symmetric specialization `α = β` (`‖β‖₂ = 1`) of the rank-one adversarial loss. -/
theorem inputAdvLoss_self_eq {d : ℕ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (x β : Fin d → ℝ) (hβ : ‖WithLp.toLp 2 β‖ = 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    inputAdvLoss p x β β δ =
      ‖WithLp.toLp 2 (x - (β ⬝ᵥ x) • β)‖ ^ 2 + δ ^ 2 * lpVecNorm q β ^ 2 := by
  rw [inputAdvLoss_eq_closedForm hpq x β β hβ hδ, closedFormRankOneAdvLoss]
  simp [mul_pow]

/-- Sparse PCA specialization (`p = ⊤`, `q = 1`): $\ell_\infty$ input-space perturbations induce
an $\ell_1$ norm penalty on `β`. -/
theorem inputAdvLoss_top_eq_l1 {d : ℕ} (x α β : Fin d → ℝ)
    (hα : ‖WithLp.toLp 2 α‖ = 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    inputAdvLoss ⊤ x α β δ = closedFormRankOneAdvLoss 1 x α β δ :=
  inputAdvLoss_eq_closedForm ENNReal.HolderConjugate.top_one x α β hα hδ

private lemma rankOne_mulVec_eq {d : ℕ} (v : Fin d → ℝ) (w : Fin 1 → ℝ) :
    (Matrix.of fun i (_ : Fin 1) ↦ v i) *ᵥ w = (w 0) • v := by
  ext i; simp [Matrix.mulVec, dotProduct, mul_comm]

private lemma rankOne_transpose_mulVec_zero {d : ℕ} (v x : Fin d → ℝ) :
    ((Matrix.of fun i (_ : Fin 1) ↦ v i)ᵀ *ᵥ x) 0 = v ⬝ᵥ x := by
  simp [Matrix.mulVec, dotProduct]

/-- Identification of `closedFormRankOneAdvLoss 1` with the single-column (`k = 1`)
specialization of `advPCAClosedFormSample`. -/
theorem closedFormRankOneAdvLoss_one_eq_advPCAClosedFormSample {d : ℕ}
    (x α β : Fin d → ℝ) (δ : ℝ) :
    let A : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun i _ ↦ α i
    let B : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun i _ ↦ β i
    closedFormRankOneAdvLoss 1 x α β δ = advPCAClosedFormSample x (fun _ ↦ δ) A B := by
  intro A B
  rw [closedFormRankOneAdvLoss, advPCAClosedFormSample_def, lpVecNorm_one_eq_l1VecNorm,
    ← l2VecNormSq_eq_norm_sq, rankOne_mulVec_eq, rankOne_transpose_mulVec_zero, Fin.sum_univ_one]
  rfl

/-- Identification of `latentAdvLoss 1` with the single-column (`k = 1`) specialization of
`advPCASampleSupLoss`. -/
theorem latentAdvLoss_one_eq_advPCASampleSupLoss {d : ℕ} (x α β : Fin d → ℝ) (δ : ℝ) :
    let A : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun i _ ↦ α i
    let B : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun i _ ↦ β i
    latentAdvLoss 1 x α β δ = advPCASampleSupLoss x (fun _ ↦ δ) A B := by
  intro A B
  rw [latentAdvLoss, advPCASampleSupLoss_def, lpVecNorm_one_eq_l1VecNorm]
  congr 1
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_image, mem_latentHyperrectangle_iff, Fin.forall_fin_one]
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨fun _ ↦ r, hr, ?_⟩
    rw [advPCASampleLoss_def, l2VecNormSq_eq_norm_sq, rankOne_mulVec_eq, Pi.add_apply,
      rankOne_transpose_mulVec_zero]
  · rintro ⟨rVec, hrVec, rfl⟩
    refine ⟨rVec 0, hrVec, ?_⟩
    rw [advPCASampleLoss_def, l2VecNormSq_eq_norm_sq, rankOne_mulVec_eq, Pi.add_apply,
      rankOne_transpose_mulVec_zero]

/-- Rank-one (`k = 1`) bridge from `inputAdvLoss ⊤` to `advPCASampleSupLoss` and
`advPCAClosedFormSample` when `‖WithLp.toLp 2 α‖ = 1` and `0 ≤ δ`. -/
theorem inputAdvLoss_top_eq_advPCASampleSupLoss {d : ℕ} (x α β : Fin d → ℝ)
    (hα : ‖WithLp.toLp 2 α‖ = 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    let A : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun i _ ↦ α i
    let B : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun i _ ↦ β i
    Aᵀ * A = 1 ∧
      closedFormRankOneAdvLoss 1 x α β δ = advPCAClosedFormSample x (fun _ ↦ δ) A B ∧
      inputAdvLoss ⊤ x α β δ = advPCASampleSupLoss x (fun _ ↦ δ) A B := by
  intro A B
  have hAtA : Aᵀ * A = 1 := by
    ext i j
    fin_cases i; fin_cases j
    have hsq : ∑ r : Fin d, α r * α r = 1 := by
      calc ∑ r : Fin d, α r * α r = l2VecNormSq α := by
            rw [l2VecNormSq_eq_dotProduct, dotProduct]
        _ = ‖WithLp.toLp 2 α‖ ^ 2 := l2VecNormSq_eq_norm_sq α
        _ = 1 := by rw [hα, one_pow]
    simpa [A, Matrix.mul_apply] using hsq
  exact ⟨hAtA, closedFormRankOneAdvLoss_one_eq_advPCAClosedFormSample x α β δ,
    (inputAdvLoss_eq_latentAdvLoss ENNReal.HolderConjugate.top_one x α β hδ).trans
      (latentAdvLoss_one_eq_advPCASampleSupLoss x α β δ)⟩

/-! ### Higher-rank (`k > 1`) coupling vs. decoupling and concrete witnesses -/

/-- For `k` latent components with loading matrix `B : Matrix (Fin d) (Fin k) ℝ`, any input
perturbation `dx` with `‖dx‖_∞ ≤ δ` satisfies a columnwise sum-of-squares upper bound by the
decoupled latent hyperrectangle bound `∑ j, (δ ‖B_j‖₁)²`. -/
theorem inputPert_sum_sq_le_latent_sum_sq {d k : ℕ} (B : Matrix (Fin d) (Fin k) ℝ)
    {dx : Fin d → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hdx : lpVecNorm ⊤ dx ≤ δ) :
    ∑ j : Fin k, ((fun i ↦ B i j) ⬝ᵥ dx) ^ 2 ≤
      ∑ j : Fin k, (δ * lpVecNorm 1 (fun i ↦ B i j)) ^ 2 := by
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hcol : |(fun i ↦ B i j) ⬝ᵥ dx| ≤ δ * lpVecNorm 1 (fun i ↦ B i j) := by
    calc
      |(fun i ↦ B i j) ⬝ᵥ dx|
          ≤ lpVecNorm 1 (fun i ↦ B i j) * lpVecNorm ⊤ dx :=
        holder_dotProduct_le ENNReal.HolderConjugate.one_top (fun i ↦ B i j) dx
      _ ≤ lpVecNorm 1 (fun i ↦ B i j) * δ :=
        mul_le_mul_of_nonneg_left hdx (lpVecNorm_nonneg 1 _)
      _ = δ * lpVecNorm 1 (fun i ↦ B i j) := mul_comm _ _
  have hnonneg : 0 ≤ δ * lpVecNorm 1 (fun i ↦ B i j) := mul_nonneg hδ (lpVecNorm_nonneg 1 _)
  rw [← sq_abs ((fun i ↦ B i j) ⬝ᵥ dx), ← sq_abs (δ * lpVecNorm 1 (fun i ↦ B i j)),
    abs_of_nonneg hnonneg]
  exact pow_le_pow_left₀ (abs_nonneg _) hcol 2

/-- Decoupled evaluation of the multi-dimensional latent hyperrectangle supremum across `k`
components for any loading matrix `B : Matrix (Fin d) (Fin k) ℝ` and `δ ≥ 0`. -/
theorem multiDim_latentHyperrect_sSup_eq {d k : ℕ} (B : Matrix (Fin d) (Fin k) ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    sSup {∑ j : Fin k, r j ^ 2 |
        (r : Fin k → ℝ) (_ : ∀ j : Fin k, |r j| ≤ δ * lpVecNorm 1 (fun i ↦ B i j))} =
      ∑ j : Fin k, (δ * lpVecNorm 1 (fun i ↦ B i j)) ^ 2 := by
  let M : Fin k → ℝ := fun j ↦ δ * lpVecNorm 1 (fun i ↦ B i j)
  have hM_nonneg : ∀ j : Fin k, 0 ≤ M j := fun _ ↦ mul_nonneg hδ (lpVecNorm_nonneg 1 _)
  have hbound : ∀ r : Fin k → ℝ, (∀ j : Fin k, |r j| ≤ M j) →
      ∑ j : Fin k, r j ^ 2 ≤ ∑ j : Fin k, M j ^ 2 := fun r hr ↦
    Finset.sum_le_sum fun j _ ↦ by
      rw [← sq_abs (r j), ← sq_abs (M j), abs_of_nonneg (hM_nonneg j)]
      exact pow_le_pow_left₀ (abs_nonneg (r j)) (hr j) 2
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨∑ j : Fin k, (0 : ℝ) ^ 2, fun _ ↦ 0,
        fun j ↦ by simpa [M] using hM_nonneg j, rfl⟩ ?_
    rintro z ⟨r, hr, rfl⟩; exact hbound r hr
  · refine le_csSup ⟨∑ j : Fin k, M j ^ 2, ?_⟩ ⟨M, fun j ↦ ?_, rfl⟩
    · rintro z ⟨r, hr, rfl⟩; exact hbound r hr
    · exact le_of_eq (abs_of_nonneg (hM_nonneg j))

/-- Strict coupling gap in dimension `d = 2`, `k = 2`: for `B = [[1, 1], [1, -1]]` and `δ = 1`,
every input perturbation `dx` with `‖dx‖_∞ ≤ 1` satisfies `∑ j, (B_jᵀ dx)² ≤ 4 < 8`, whereas
the decoupled latent hyperrectangle bound equals `8`. -/
theorem exists_strict_multiDim_coupling_witness :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
      B = Matrix.of ![![1, 1], ![1, -1]] ∧
      (∀ dx : Fin 2 → ℝ, lpVecNorm ⊤ dx ≤ 1 →
        ∑ j : Fin 2, ((fun i ↦ B i j) ⬝ᵥ dx) ^ 2 ≤ 4) ∧
      (4 : ℝ) < 8 ∧
      ∑ j : Fin 2, ((1 : ℝ) * lpVecNorm 1 (fun i ↦ B i j)) ^ 2 = 8 := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, -1]]
  refine ⟨B, rfl, ?_, by norm_num, ?_⟩
  · intro dx hdx
    rw [lpVecNorm_top_le_iff dx zero_le_one] at hdx
    have hcoord : ∀ i : Fin 2, dx i ^ 2 ≤ 1 := fun i ↦ by
      rw [← sq_abs (dx i)]; simpa using pow_le_pow_left₀ (abs_nonneg (dx i)) (hdx i) 2
    have h0 : dx 0 ^ 2 ≤ 1 := hcoord 0
    have h1 : dx 1 ^ 2 ≤ 1 := hcoord 1
    have hsum : ∑ j : Fin 2, ((fun i ↦ B i j) ⬝ᵥ dx) ^ 2 =
        (dx 0 + dx 1) ^ 2 + (dx 0 - dx 1) ^ 2 := by
      simp [B, Fin.sum_univ_two, dotProduct]; ring
    rw [hsum]; nlinarith
  · simp [B, PiLp.norm_eq_of_L1, Real.norm_eq_abs, Fin.sum_univ_two]; norm_num

/-- Exact supremum gap between coupled $\ell_\infty$ input perturbations (`4`) and decoupled
latent hyperrectangle perturbations (`8`) for the 2-component witness matrix. -/
theorem multiDim_coupling_sSup_gap :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, -1]]
    sSup {∑ j : Fin 2, ((fun i ↦ B i j) ⬝ᵥ dx) ^ 2 |
        (dx : Fin 2 → ℝ) (_ : lpVecNorm ⊤ dx ≤ 1)} = 4 ∧
      sSup {∑ j : Fin 2, r j ^ 2 |
        (r : Fin 2 → ℝ) (_ : ∀ j : Fin 2, |r j| ≤ (1 : ℝ) * lpVecNorm 1 (fun i ↦ B i j))} =
        8 := by
  intro B
  obtain ⟨B', hB', hupper, _, hlatent⟩ := exists_strict_multiDim_coupling_witness
  have hupper' : ∀ dx : Fin 2 → ℝ, lpVecNorm ⊤ dx ≤ 1 →
      ∑ j : Fin 2, ((fun i ↦ B i j) ⬝ᵥ dx) ^ 2 ≤ 4 := by simpa [B, ← hB'] using hupper
  have hlatent' : ∑ j : Fin 2, ((1 : ℝ) * lpVecNorm 1 (fun i ↦ B i j)) ^ 2 = 8 := by
    simpa [B, ← hB'] using hlatent
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · refine csSup_le ⟨∑ j : Fin 2, ((fun i ↦ B i j) ⬝ᵥ (0 : Fin 2 → ℝ)) ^ 2,
        0, by simp, rfl⟩ ?_
    rintro z ⟨dx, hdx, rfl⟩; exact hupper' dx hdx
  · refine le_csSup ⟨4, ?_⟩ ⟨![1, 1], ?_, ?_⟩
    · rintro z ⟨dx, hdx, rfl⟩; exact hupper' dx hdx
    · rw [lpVecNorm_top_le_iff _ zero_le_one]; intro i; fin_cases i <;> norm_num
    · simp [B, Fin.sum_univ_two, dotProduct]; norm_num
  · rw [multiDim_latentHyperrect_sSup_eq B zero_le_one, hlatent']

/-- Non-degenerate 4-dimensional intended-domain witness verifying `inputAdvLoss`,
`latentAdvLoss`, and `closedFormRankOneAdvLoss` at `p = ⊤`, `q = 1`, `δ = 1 / 2`. -/
theorem exists_nontrivial_prop3_witness :
    ∃ x α β : Fin 4 → ℝ,
      ‖WithLp.toLp 2 α‖ = 1 ∧
      α ≠ β ∧
      β ≠ 0 ∧
      inputAdvLoss ⊤ x α β (1 / 2) = latentAdvLoss 1 x α β (1 / 2) ∧
      latentAdvLoss 1 x α β (1 / 2) = closedFormRankOneAdvLoss 1 x α β (1 / 2) ∧
      closedFormRankOneAdvLoss 1 x α β (1 / 2) = 29 := by
  let x : Fin 4 → ℝ := ![2, 0, -2, 4]
  let α : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
  let β : Fin 4 → ℝ := ![1, -1 / 2, 0, 1 / 2]
  have hα : ‖WithLp.toLp 2 α‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]; simp [α, Fin.sum_univ_four, Real.norm_eq_abs]; norm_num
  have hαβ : α ≠ β := fun h ↦ by have h0 := congr_fun h 0; simp [α, β] at h0
  have hβ0 : β ≠ 0 := fun h ↦ by have h0 := congr_fun h 0; simp [β] at h0
  have hδ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  refine ⟨x, α, β, hα, hαβ, hβ0,
    inputAdvLoss_eq_latentAdvLoss ENNReal.HolderConjugate.top_one x α β hδ,
    latentAdvLoss_eq_closedForm 1 x α β hα hδ, ?_⟩
  unfold closedFormRankOneAdvLoss
  have hdot_αx : α ⬝ᵥ x = 2 := by simp [α, x, dotProduct, Fin.sum_univ_four]; norm_num
  have hdot_βx : β ⬝ᵥ x = 4 := by simp [β, x, dotProduct, Fin.sum_univ_four]; norm_num
  have hβ_l1 : lpVecNorm 1 β = 2 := by
    simp [β, PiLp.norm_eq_of_L1, Real.norm_eq_abs, Fin.sum_univ_four]; norm_num
  have hproj_sq : ‖WithLp.toLp 2 (x - (α ⬝ᵥ x) • α)‖ ^ 2 = 20 := by
    rw [PiLp.norm_sq_eq_of_L2, hdot_αx]
    simp [x, α, Fin.sum_univ_four, Real.norm_eq_abs]; norm_num
  rw [hproj_sq, hdot_αx, hdot_βx, hβ_l1]; norm_num

end Papers.arxiv_2606_03553

end
