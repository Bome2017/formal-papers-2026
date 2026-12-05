module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabella Yin, Laura P. Schaposnik,
   "Movement Stability of D-Optimal Sensor Placement Under Projector Perturbations",
   arXiv:2610.08152, https://arxiv.org/abs/2610.08152. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_08152.DiscreteSturm
public import Papers.arxiv_2610_08152.MainStability

import TauCeti.Analysis.Matrix.EntrywiseOpNorm

/-!
# Perturbation Impossibility Without Distance Margin on Weighted Paths (Theorem 4.5)

Formalizes Theorem 4.5 (`\label{thm:impossibility}`) of `arXiv:2610.08152` under standard Lean
axioms (`n ≥ 4`): `impossibilityLaplacian n θ` (`|θ| < impossibilityRadius n`) satisfies
`λ_2(L(θ)) = 1`, `δ_n = λ_3(L(0)) - 1 > 0`, `L(θ) → L(0)`, `L(θ) ≠ L(0)` (`θ ≠ 0`), and
`K = 2, m = 1` maximizers `{{0}, {n - 1}}` at `θ = 0`, `{0}` (`θ > 0`), `{n - 1}` (`θ < 0`),
ruling out any uniform movement bound even under a fixed tie-breaking selector.

## Main declarations & source correspondence (`ArXivPaper1_Final.tex`, L660–752)

- Path family & spectrum: `impossibilityA`, `impossibilityQ`, `impossibilityU`,
  `impossibilityPartialSum`, `impossibilityRadius`, `impossibilityWeights`,
  `impossibilityLaplacian`, `impossibilityLaplacian_eig_two`.
- Projector & maximizers: `uHat`, `impossibilityProj`, `isLowFreqSpectralProj_impossibilityProj`,
  `unique_lowFreqSpectralProj_impossibility`, `impossibility_argmax_{zero,pos,neg}`.
- Theorem 4.5 (`\label{thm:impossibility}`): `impossibility_path_sequence`,
  `no_uniform_eigengap_movement_bound_selector`, `no_uniform_eigengap_movement_bound`.
-/

public section
noncomputable section

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2610_08152

/-! ### 1. Path Construction Vectors, Partial Sums, and Algebraic Identities -/

/-- Antisymmetric baseline vector `a_i = n - 1 - 2 * i` (0-indexed version of `n + 1 - 2 i`). -/
def impossibilityA (n : ℕ) (i : Fin n) : ℝ := (n : ℝ) - 1 - 2 * (i.1 : ℝ)
theorem impossibilityA_def (n : ℕ) : impossibilityA n =
    fun i : Fin n ↦ (n : ℝ) - 1 - 2 * (i.1 : ℝ) := by unfold impossibilityA; rfl
@[simp] theorem impossibilityA_apply (n : ℕ) (i : Fin n) :
    impossibilityA n i = (n : ℝ) - 1 - 2 * (i.1 : ℝ) := by rw [impossibilityA_def]

/-- Symmetric quadratic perturbation vector `q_i = (i + 1 - (n + 1) / 2)^2 - (n^2 - 1) / 12`. -/
def impossibilityQ (n : ℕ) (i : Fin n) : ℝ :=
  ((i.1 : ℝ) + 1 - ((n : ℝ) + 1) / 2) ^ 2 - ((n : ℝ) ^ 2 - 1) / 12
theorem impossibilityQ_def (n : ℕ) : impossibilityQ n = fun i : Fin n ↦
    ((i.1 : ℝ) + 1 - ((n : ℝ) + 1) / 2) ^ 2 - ((n : ℝ) ^ 2 - 1) / 12 := by
  unfold impossibilityQ; rfl
@[simp] theorem impossibilityQ_apply (n : ℕ) (i : Fin n) : impossibilityQ n i =
    ((i.1 : ℝ) + 1 - ((n : ℝ) + 1) / 2) ^ 2 - ((n : ℝ) ^ 2 - 1) / 12 := by
  rw [impossibilityQ_def]

/-- One-parameter perturbed eigenvector `u_i(θ) = a_i + θ * q_i`. -/
def impossibilityU (n : ℕ) (θ : ℝ) (i : Fin n) : ℝ :=
  impossibilityA n i + θ * impossibilityQ n i
theorem impossibilityU_def (n : ℕ) (θ : ℝ) : impossibilityU n θ =
    fun i : Fin n ↦ impossibilityA n i + θ * impossibilityQ n i := by unfold impossibilityU; rfl
@[simp] theorem impossibilityU_apply (n : ℕ) (θ : ℝ) (i : Fin n) :
    impossibilityU n θ i = impossibilityA n i + θ * impossibilityQ n i := by rw [impossibilityU_def]

/-- Partial sums `A_k(θ) = ∑_{j ≤ k} u_j(θ)`. -/
def impossibilityPartialSum (n : ℕ) (θ : ℝ) (k : ℕ) : ℝ :=
  ∑ j : Fin n, if j.1 ≤ k then impossibilityU n θ j else 0
theorem impossibilityPartialSum_def (n : ℕ) (θ : ℝ) : impossibilityPartialSum n θ =
    fun k : ℕ ↦ ∑ j : Fin n, if j.1 ≤ k then impossibilityU n θ j else 0 := by
  unfold impossibilityPartialSum; rfl
theorem impossibilityPartialSum_apply (n : ℕ) (θ : ℝ) (k : ℕ) : impossibilityPartialSum n θ k =
    ∑ j : Fin n, if j.1 ≤ k then impossibilityU n θ j else 0 := by
  rw [impossibilityPartialSum_def]

/-- Consecutive difference `a_i - a_{i+1} = 2`. -/
theorem impossibilityA_step {n i : ℕ} (hi : i + 1 < n) :
    impossibilityA n ⟨i, by omega⟩ - impossibilityA n ⟨i + 1, hi⟩ = 2 := by
  simp only [impossibilityA_apply, Nat.cast_add, Nat.cast_one]; ring

/-- `impossibilityA n` is strictly decreasing. -/
theorem impossibilityA_anti (n : ℕ) : StrictAnti (impossibilityA n) := fun i j hij ↦ by
  simp only [impossibilityA_apply]; linarith [show (i.1 : ℝ) < j.1 from Nat.cast_lt.mpr hij]

/-- Antisymmetry of `impossibilityA`: `a_{n - 1 - i} = -a_i`. -/
theorem impossibilityA_symm {n : ℕ} (i : Fin n) :
    impossibilityA n ⟨n - 1 - i.1, by have := i.2; omega⟩ = -impossibilityA n i := by
  have := i.2; simp only [impossibilityA_apply]
  rw [Nat.cast_sub (by omega : i.1 ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring

private lemma sum_fin_val (n : ℕ) : ∑ i : Fin n, (i.1 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with | zero => simp | succ n ih => simp [Fin.sum_univ_castSucc, ih]; ring
private lemma sum_fin_val_sq (n : ℕ) :
    ∑ i : Fin n, (i.1 : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with | zero => simp | succ n ih => simp [Fin.sum_univ_castSucc, ih]; ring

/-- Zero sum `∑ i, a_i = 0`. -/
theorem impossibilityA_sum_zero (n : ℕ) : ∑ i : Fin n, impossibilityA n i = 0 := by
  simp only [impossibilityA_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, sum_fin_val]; ring

/-- Symmetry of `impossibilityQ`: `q_{n - 1 - i} = q_i`. -/
theorem impossibilityQ_symm {n : ℕ} (i : Fin n) :
    impossibilityQ n ⟨n - 1 - i.1, by have := i.2; omega⟩ = impossibilityQ n i := by
  have := i.2; simp only [impossibilityQ_apply]
  rw [Nat.cast_sub (by omega : i.1 ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring

/-- Endpoint value `q_0 = (n - 1) * (n - 2) / 6`. -/
theorem impossibilityQ_zero_eq {n : ℕ} (hn : 1 ≤ n) :
    impossibilityQ n ⟨0, hn⟩ = ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by simp; ring

/-- Zero sum `∑ i, q_i = 0`. -/
theorem impossibilityQ_sum_zero (n : ℕ) : ∑ i : Fin n, impossibilityQ n i = 0 := by
  simp_rw [show ∀ i : Fin n, impossibilityQ n i = (i.1 : ℝ) ^ 2 - ((n : ℝ) - 1) * (i.1 : ℝ) +
      (((n : ℝ) - 1) ^ 2 / 4 - ((n : ℝ) ^ 2 - 1) / 12) from fun i ↦ by simp; ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sum_fin_val_sq, sum_fin_val]; ring

/-- Zero sum `∑ i, u_i(θ) = 0` for every `θ : ℝ`. -/
theorem impossibilityU_sum_zero (n : ℕ) (θ : ℝ) : ∑ i : Fin n, impossibilityU n θ i = 0 := by
  simp only [impossibilityU_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    impossibilityA_sum_zero, impossibilityQ_sum_zero, mul_zero, add_zero]

/-- `impossibilityU n θ` is nonzero whenever `4 ≤ n`. -/
theorem impossibilityU_ne_zero {n : ℕ} (hn : 4 ≤ n) (θ : ℝ) : impossibilityU n θ ≠ 0 := by
  intro h0; have hh := congrFun h0 ⟨0, by omega⟩; have hl := congrFun h0 ⟨n - 1, by omega⟩
  have ha := impossibilityA_symm (⟨0, by omega⟩ : Fin n)
  have hq := impossibilityQ_symm (⟨0, by omega⟩ : Fin n); simp only [Nat.sub_zero] at ha hq
  simp only [impossibilityU_apply, ha, hq, Pi.zero_apply, impossibilityA_apply, Nat.cast_zero,
    mul_zero, sub_zero] at hh hl; linarith [show (4 : ℝ) ≤ n from by exact_mod_cast hn]

private lemma impossibilityPartialSum_zero_index {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    impossibilityPartialSum n θ 0 = impossibilityU n θ ⟨0, hn⟩ := by
  rw [impossibilityPartialSum_apply, Finset.sum_eq_single_of_mem ⟨0, hn⟩ (Finset.mem_univ _)
    fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (Nat.le_zero.mp h)) hj]; simp

private lemma impossibilityPartialSum_succ {n : ℕ} (θ : ℝ) {k : ℕ} (hk : k + 1 < n) :
    impossibilityPartialSum n θ (k + 1) =
      impossibilityPartialSum n θ k + impossibilityU n θ ⟨k + 1, hk⟩ := by
  simp only [impossibilityPartialSum_apply, show impossibilityU n θ ⟨k + 1, hk⟩ =
      ∑ j : Fin n, if j = ⟨k + 1, hk⟩ then impossibilityU n θ j else 0 by simp,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases h2 : j = ⟨k + 1, hk⟩
  · subst h2; simp [show ¬k + 1 ≤ k by omega]
  · have : j.1 ≠ k + 1 := fun h ↦ h2 (Fin.ext h); simp [h2, show j.1 ≤ k + 1 ↔ j.1 ≤ k by omega]

private lemma impossibilityPartialSum_last (n : ℕ) (θ : ℝ) :
    impossibilityPartialSum n θ (n - 1) = 0 := by
  rw [impossibilityPartialSum_apply, ← impossibilityU_sum_zero n θ]
  exact Finset.sum_congr rfl fun j _ ↦ ite_eq_left_iff.mpr fun h ↦ (h (Nat.le_pred_of_lt j.2)).elim

/-- Explicit partial sum at `θ = 0`: `A_k(0) = (k + 1) * (n - 1 - k)` for `k < n`. -/
theorem impossibilityPartialSum_zero_param {n k : ℕ} (hk : k < n) :
    impossibilityPartialSum n 0 k = ((k : ℝ) + 1) * ((n : ℝ) - 1 - (k : ℝ)) := by
  induction k with
  | zero => simp [impossibilityPartialSum_zero_index hk]
  | succ k ih => rw [impossibilityPartialSum_succ 0 hk, ih (by omega)]; simp; ring

/-! ### 2. Perturbation Radius `impossibilityRadius` and Monotonicity/Dominance Bounds -/

/-- Explicit positive radius `1 / (n^3 + 1)` guaranteeing monotonicity, positive partial sums,
and endpoint dominance on `|θ| < impossibilityRadius n` for `n ≥ 4`. -/
def impossibilityRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) ^ 3 + 1)
theorem impossibilityRadius_def (n : ℕ) :
    impossibilityRadius n = 1 / ((n : ℝ) ^ 3 + 1) := by unfold impossibilityRadius; rfl

/-- Positivity of `impossibilityRadius n` for `n ≥ 4`. -/
theorem impossibilityRadius_pos {n : ℕ} (hn : 4 ≤ n) : 0 < impossibilityRadius n := by
  have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); rw [impossibilityRadius_def]; positivity

private lemma abs_impossibilityQ_le {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    |impossibilityQ n i| ≤ (n : ℝ) ^ 2 / 4 := by
  have : (i.1 : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [impossibilityQ_apply, abs_le]; constructor <;>
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ i.1 from Nat.cast_nonneg _)
      (show (0 : ℝ) ≤ n - 1 - i.1 by linarith), sq_nonneg ((i.1 : ℝ) + 1 - ((n : ℝ) + 1) / 2)]

/-- Structural properties of `impossibilityU n θ` for `n ≥ 4` and `|θ| < impossibilityRadius n`.
-/
theorem impossibilityRadius_spec {n : ℕ} (hn : 4 ≤ n) {θ : ℝ}
    (hθ : |θ| < impossibilityRadius n) :
    StrictAnti (impossibilityU n θ) ∧ (∀ k : Fin (n - 1), 0 < impossibilityPartialSum n θ k.1) ∧
    (0 < impossibilityU n θ ⟨0, by omega⟩ ∧ impossibilityU n θ ⟨n - 1, by omega⟩ < 0) ∧
    (∀ i : Fin n, i.1 ≠ 0 → i.1 ≠ n - 1 →
      |impossibilityU n θ i| < |impossibilityU n θ ⟨0, by omega⟩| ∧
      |impossibilityU n θ i| < |impossibilityU n θ ⟨n - 1, by omega⟩|) ∧
    (|impossibilityU n θ ⟨0, by omega⟩| =
      impossibilityA n ⟨0, by omega⟩ + θ * impossibilityQ n ⟨0, by omega⟩ ∧
     |impossibilityU n θ ⟨n - 1, by omega⟩| =
      impossibilityA n ⟨0, by omega⟩ - θ * impossibilityQ n ⟨0, by omega⟩) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq_bd : ∀ i : Fin n, |θ * impossibilityQ n i| < 1 / (4 * (n : ℝ)) := fun i ↦ by
    have hrad : impossibilityRadius n < 1 / (n : ℝ) ^ 3 := by
      rw [impossibilityRadius_def]; exact one_div_lt_one_div_of_lt (by positivity) (lt_add_one _)
    rw [abs_mul]; exact ((mul_le_mul_of_nonneg_left (abs_impossibilityQ_le (by omega) i)
      (abs_nonneg θ)).trans_lt (mul_lt_mul_of_pos_right (hθ.trans hrad) (by positivity))).trans_eq
      (by field_simp [hn_pos.ne'])
  have hq_six : ∀ i : Fin n, |θ * impossibilityQ n i| < 1 / 16 := fun i ↦
    (hq_bd i).trans_le (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have ha_last : impossibilityA n ⟨n - 1, by omega⟩ = -((n : ℝ) - 1) := by
    simpa [Nat.sub_zero] using impossibilityA_symm (⟨0, by omega⟩ : Fin n)
  have hanti : StrictAnti (impossibilityU n θ) := fun i j hij ↦ by
    have : (i.1 : ℝ) + 1 ≤ j.1 := by exact_mod_cast (hij : i.1 + 1 ≤ j.1)
    simp only [impossibilityU_apply, impossibilityA_apply]
    linarith [(abs_lt.mp (hq_six i)).1, (abs_lt.mp (hq_six j)).2]
  have hpartial : ∀ k : Fin (n - 1), 0 < impossibilityPartialSum n θ k.1 := fun k ↦ by
    have hsum_abs : |∑ j : Fin n, if j.1 ≤ k.1 then θ * impossibilityQ n j else 0| < 1 / 4 :=
      (Finset.abs_sum_le_sum_abs _ _).trans_lt <| (Finset.sum_lt_sum_of_nonempty
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j _ ↦ by
          split_ifs; exacts [hq_bd j, by rw [abs_zero]; positivity]).trans_eq <| by
        simp [Finset.card_univ]; field_simp [hn_pos.ne']
    have hsplit : impossibilityPartialSum n θ k.1 - impossibilityPartialSum n 0 k.1 =
        ∑ j : Fin n, if j.1 ≤ k.1 then θ * impossibilityQ n j else 0 := by
      simp only [impossibilityPartialSum_apply, impossibilityU_apply, zero_mul, add_zero,
        ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    have hk2 : (k.1 : ℝ) + 2 ≤ n := by exact_mod_cast (by have := k.2; omega : k.1 + 2 ≤ n)
    nlinarith [show (0 : ℝ) ≤ k.1 from Nat.cast_nonneg _,
      impossibilityPartialSum_zero_param (n := n) (by have := k.2; omega : k.1 < n),
      (abs_lt.mp hsum_abs).1]
  have hq0 := abs_lt.mp (hq_six ⟨0, by omega⟩)
  have hhead : 0 < impossibilityU n θ ⟨0, by omega⟩ := by
    simp only [impossibilityU_apply, impossibilityA_apply, Nat.cast_zero, mul_zero, sub_zero]
    linarith [hq0.1]
  have hlast : impossibilityU n θ ⟨n - 1, by omega⟩ < 0 := by
    rw [impossibilityU_apply, ha_last]; linarith [(abs_lt.mp (hq_six ⟨n - 1, by omega⟩)).2]
  have hu0_eq := (abs_of_pos hhead).trans (impossibilityU_apply n θ ⟨0, by omega⟩)
  have hql : impossibilityQ n ⟨n - 1, by omega⟩ = impossibilityQ n ⟨0, by omega⟩ := by
    simpa [Nat.sub_zero] using impossibilityQ_symm (⟨0, by omega⟩ : Fin n)
  have hulast_eq : |impossibilityU n θ ⟨n - 1, by omega⟩| =
      impossibilityA n ⟨0, by omega⟩ - θ * impossibilityQ n ⟨0, by omega⟩ := by
    rw [abs_of_neg hlast, impossibilityU_apply, ha_last, hql]; simp; ring
  refine ⟨hanti, hpartial, ⟨hhead, hlast⟩, fun i hi0 hil ↦ ?_, hu0_eq, hulast_eq⟩
  have : (1 : ℝ) ≤ i.1 := by exact_mod_cast (by omega : 1 ≤ i.1)
  have : (i.1 : ℝ) + 2 ≤ n := by exact_mod_cast (by have := i.2; omega : i.1 + 2 ≤ n)
  have hui : |impossibilityU n θ i| < (n : ℝ) - 3 + 1 / 16 :=
    (impossibilityU_apply n θ i ▸ abs_add_le _ _).trans_lt (add_lt_add_of_le_of_lt
      (abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩) (hq_six i))
  rw [hu0_eq, hulast_eq]; simp only [impossibilityA_apply, Nat.cast_zero, mul_zero, sub_zero]
  exact ⟨by linarith [hq0.1], by linarith [hq0.2]⟩

/-! ### 3. Path Weights, Weighted Path Laplacian `L(θ)`, and Second Eigenvalue `λ_2 = 1` -/

/-- Path edge weights `w_i(θ) = A_i(θ) / (u_i(θ) - u_{i+1}(θ))`. -/
def impossibilityWeights {n : ℕ} (θ : ℝ) (i : Fin (n - 1)) : ℝ :=
  impossibilityPartialSum n θ i.1 /
    (impossibilityU n θ ⟨i.1, by omega⟩ - impossibilityU n θ ⟨i.1 + 1, by omega⟩)
theorem impossibilityWeights_def {n : ℕ} (θ : ℝ) : impossibilityWeights (n := n) θ =
    fun i : Fin (n - 1) ↦ impossibilityPartialSum n θ i.1 /
      (impossibilityU n θ ⟨i.1, by omega⟩ - impossibilityU n θ ⟨i.1 + 1, by omega⟩) := by
  unfold impossibilityWeights; rfl
theorem impossibilityWeights_apply {n : ℕ} (θ : ℝ) (i : Fin (n - 1)) : impossibilityWeights θ i =
    impossibilityPartialSum n θ i.1 /
      (impossibilityU n θ ⟨i.1, by omega⟩ - impossibilityU n θ ⟨i.1 + 1, by omega⟩) := by
  rw [impossibilityWeights_def]

/-- All edge weights `impossibilityWeights θ i` are positive (`4 ≤ n`, `|θ| < radius n`). -/
theorem impossibilityWeights_pos {n : ℕ} (hn : 4 ≤ n) {θ : ℝ}
    (hθ : |θ| < impossibilityRadius n) (i : Fin (n - 1)) : 0 < impossibilityWeights θ i := by
  have hspec := impossibilityRadius_spec hn hθ; rw [impossibilityWeights_apply]
  exact div_pos (hspec.2.1 i) (sub_pos.mpr (hspec.1 (Fin.lt_def.mpr (by dsimp; omega))))

/-- Weighted path Laplacian `L(θ) = pathLaplacian (impossibilityWeights θ)`. -/
def impossibilityLaplacian (n : ℕ) (θ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  pathLaplacian (impossibilityWeights θ)
theorem impossibilityLaplacian_def (n : ℕ) (θ : ℝ) :
    impossibilityLaplacian n θ = pathLaplacian (impossibilityWeights θ) := by
  unfold impossibilityLaplacian; rfl
@[simp] theorem impossibilityLaplacian_apply (n : ℕ) (θ : ℝ) (i j : Fin n) :
    impossibilityLaplacian n θ i j = pathLaplacian (impossibilityWeights θ) i j := by
  rw [impossibilityLaplacian_def]
theorem impossibilityLaplacian_isSymm (n : ℕ) (θ : ℝ) : (impossibilityLaplacian n θ).IsSymm :=
  pathLaplacian_isSymm (impossibilityWeights θ)
theorem impossibilityLaplacian_isHermitian (n : ℕ) (θ : ℝ) :
    (impossibilityLaplacian n θ).IsHermitian :=
  (Matrix.conjTranspose_eq_transpose_of_trivial _).trans (impossibilityLaplacian_isSymm n θ).eq

/-- `u(θ)` is a `1`-eigenvector of `L(θ)`: `impossibilityLaplacian n θ *ᵥ u(θ) = u(θ)`. -/
theorem impossibilityLaplacian_mulVec_u {n : ℕ} (hn : 4 ≤ n) {θ : ℝ}
    (hθ : |θ| < impossibilityRadius n) :
    impossibilityLaplacian n θ *ᵥ impossibilityU n θ = impossibilityU n θ := by
  have hanti : StrictAnti (impossibilityU n θ) := (impossibilityRadius_spec hn hθ).1
  ext i; rw [impossibilityLaplacian_def, pathLaplacian_mulVec_apply]
  have hleft : ∀ h1 : 0 < i.1, impossibilityWeights (n := n) θ ⟨i.1 - 1, by omega⟩ *
      (impossibilityU n θ i - impossibilityU n θ ⟨i.1 - 1, by omega⟩) =
      -impossibilityPartialSum n θ (i.1 - 1) := fun h1 ↦ by
    rw [impossibilityWeights_apply, show (⟨(i.1 - 1) + 1, by omega⟩ : Fin n) = i from
      Fin.ext (by dsimp; omega)]
    have hne : impossibilityU n θ ⟨i.1 - 1, by omega⟩ - impossibilityU n θ i ≠ 0 :=
      (sub_pos.mpr (hanti (Fin.lt_def.mpr (by change i.1 - 1 < i.1; omega)))).ne'
    calc impossibilityPartialSum n θ (i.1 - 1) /
          (impossibilityU n θ ⟨i.1 - 1, by omega⟩ - impossibilityU n θ i) *
          (impossibilityU n θ i - impossibilityU n θ ⟨i.1 - 1, by omega⟩)
        = -(impossibilityPartialSum n θ (i.1 - 1) /
          (impossibilityU n θ ⟨i.1 - 1, by omega⟩ - impossibilityU n θ i) *
          (impossibilityU n θ ⟨i.1 - 1, by omega⟩ - impossibilityU n θ i)) := by ring
      _ = -impossibilityPartialSum n θ (i.1 - 1) := by rw [div_mul_cancel₀ _ hne]
  have hright : ∀ h2 : i.1 + 1 < n, impossibilityWeights (n := n) θ ⟨i.1, by omega⟩ *
      (impossibilityU n θ i - impossibilityU n θ ⟨i.1 + 1, h2⟩) =
      impossibilityPartialSum n θ i.1 := fun h2 ↦ by
    rw [impossibilityWeights_apply, show (⟨i.1, by omega⟩ : Fin n) = i from Fin.ext rfl,
      show (⟨i.1 + 1, by omega⟩ : Fin n) = ⟨i.1 + 1, h2⟩ from Fin.ext rfl]
    exact div_mul_cancel₀ _
      (sub_pos.mpr (hanti (Fin.lt_def.mpr (by change i.1 < i.1 + 1; omega)))).ne'
  by_cases h1 : 0 < i.1
  · have hs := impossibilityPartialSum_succ (n := n) θ (k := i.1 - 1) (by omega)
    rw [show (⟨(i.1 - 1) + 1, by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega),
      show (i.1 - 1) + 1 = i.1 by omega] at hs
    by_cases h2 : i.1 + 1 < n
    · simp only [h1, h2, ↓reduceDIte]; rw [hleft h1, hright h2]; linarith
    · have hlast : impossibilityPartialSum n θ i.1 = 0 := by
        rw [← show n - 1 = i.1 by omega]; exact impossibilityPartialSum_last n θ
      simp only [h1, h2, ↓reduceDIte, add_zero]; rw [hleft h1]; linarith
  · obtain ⟨h2, hi0⟩ : i.1 + 1 < n ∧ i.1 = 0 := by omega
    simp only [h1, h2, ↓reduceDIte, zero_add]
    rw [hright h2, hi0, impossibilityPartialSum_zero_index (by omega)]
    exact congrArg (impossibilityU n θ) (Fin.ext hi0.symm)

/-- For `n ≥ 4` and `|θ| < impossibilityRadius n`, `λ_2(L(θ)) = 1` and `0 < λ_3(L(θ)) - 1`. -/
theorem impossibilityLaplacian_eig_two {n : ℕ} (hn : 4 ≤ n) {θ : ℝ}
    (hθ : |θ| < impossibilityRadius n) (hL : (impossibilityLaplacian n θ).IsHermitian) :
    hL.eigenvaluesInc ⟨1, by simp only [Fintype.card_fin]; omega⟩ = 1 ∧
      0 < hL.eigenvaluesInc ⟨2, by simp only [Fintype.card_fin]; omega⟩ - 1 := by
  have hsturm := discrete_sturm_oscillation_path (by omega : 1 ≤ n)
    (impossibilityWeights_pos hn hθ) hL
  have hspec := impossibilityRadius_spec hn hθ
  have h1 : hL.eigenvaluesInc ⟨1, by simp only [Fintype.card_fin]; omega⟩ = 1 :=
    (hsturm.2.2 (by omega) 1 (impossibilityU n θ) (impossibilityU_ne_zero hn θ)
      (by rw [one_smul]; exact impossibilityLaplacian_mulVec_u hn hθ)
      (signChangesAfterZeroRemoval_eq_one_of_strictAnti (by omega : 1 ≤ n) hspec.1
        hspec.2.2.1.1 hspec.2.2.1.2)).symm
  exact ⟨h1, sub_pos.mpr (h1 ▸ hsturm.1.2 (Fin.lt_def.mpr (by dsimp; omega)))⟩

/-! ### 4. Rank-2 Low-Frequency Spectral Projector and Uniqueness -/

/-- Normalized vector `uHat n θ = u(θ) / ‖u(θ)‖_2`. -/
def uHat (n : ℕ) (θ : ℝ) : Fin n → ℝ :=
  (Real.sqrt (∑ i : Fin n, (impossibilityU n θ i) ^ 2))⁻¹ • impossibilityU n θ
theorem uHat_def (n : ℕ) (θ : ℝ) : uHat n θ =
    (Real.sqrt (∑ i : Fin n, (impossibilityU n θ i) ^ 2))⁻¹ • impossibilityU n θ := by
  unfold uHat; rfl
theorem uHat_apply (n : ℕ) (θ : ℝ) (i : Fin n) : uHat n θ i =
    (Real.sqrt (∑ j : Fin n, (impossibilityU n θ j) ^ 2))⁻¹ * impossibilityU n θ i := by
  rw [uHat_def]; rfl

private lemma impossibilityU_sum_sq_pos {n : ℕ} (hn : 4 ≤ n) (θ : ℝ) :
    0 < ∑ i : Fin n, (impossibilityU n θ i) ^ 2 :=
  lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm fun h0 ↦
    impossibilityU_ne_zero hn θ <| funext fun i ↦ sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0 i (Finset.mem_univ i))

theorem uHat_sum_zero (n : ℕ) (θ : ℝ) : ∑ i : Fin n, uHat n θ i = 0 := by
  simp only [uHat_apply, ← Finset.mul_sum, impossibilityU_sum_zero, mul_zero]

theorem uHat_dotProduct_self {n : ℕ} (hn : 4 ≤ n) (θ : ℝ) :
    dotProduct (uHat n θ) (uHat n θ) = 1 := by
  have hpos := impossibilityU_sum_sq_pos hn θ
  simp only [dotProduct, uHat_apply, show ∀ c x : ℝ, c * x * (c * x) = c ^ 2 * x ^ 2 from
    fun _ _ ↦ by ring, ← Finset.mul_sum, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- Explicit rank-2 low-frequency spectral projector `(1/n) 1 1ᵀ + uHat(θ) uHat(θ)ᵀ`. -/
def impossibilityProj (n : ℕ) (θ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ 1 / (n : ℝ) + uHat n θ i * uHat n θ j
theorem impossibilityProj_def (n : ℕ) (θ : ℝ) : impossibilityProj n θ =
    Matrix.of fun i j ↦ 1 / (n : ℝ) + uHat n θ i * uHat n θ j := by
  unfold impossibilityProj; rfl
@[simp] theorem impossibilityProj_apply (n : ℕ) (θ : ℝ) (i j : Fin n) :
    impossibilityProj n θ i j = 1 / (n : ℝ) + uHat n θ i * uHat n θ j := by
  rw [impossibilityProj_def]; rfl

private def impossibilityBasisMatrix (n : ℕ) (θ : ℝ) : Matrix (Fin n) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j.1 = 0 then 1 / Real.sqrt (n : ℝ) else uHat n θ i

private lemma impossibilityBasisMatrix_orthonormal {n : ℕ} (hn : 4 ≤ n) (θ : ℝ) :
    IsOrthonormalBasisFor (impossibilityProj n θ) (impossibilityBasisMatrix n θ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [isOrthonormalBasisFor_def]; refine ⟨?_, ?_⟩
  · ext j₁ j₂; simp only [impossibilityBasisMatrix, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.one_apply]
    fin_cases j₁ <;> fin_cases j₂
    · simp [← sq, inv_pow, Real.sq_sqrt hn_pos.le, mul_inv_cancel₀ hn_pos.ne']
    · simp [← Finset.mul_sum, uHat_sum_zero]
    · simp [← Finset.sum_mul, uHat_sum_zero]
    · simpa [dotProduct] using uHat_dotProduct_self hn θ
  · ext i j; simp only [impossibilityBasisMatrix, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fin.sum_univ_two, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
      impossibilityProj_apply, one_div, ← sq, inv_pow, Real.sq_sqrt hn_pos.le]

/-- `impossibilityProj n θ` is a rank-2 low-frequency spectral projector of
`impossibilityLaplacian n θ` (`4 ≤ n`, `|θ| < impossibilityRadius n`). -/
theorem isLowFreqSpectralProj_impossibilityProj {n : ℕ} (hn : 4 ≤ n) {θ : ℝ}
    (hθ : |θ| < impossibilityRadius n) (hL : (impossibilityLaplacian n θ).IsHermitian) :
    IsLowFreqSpectralProj hL 2 (impossibilityProj n θ) := by
  rw [IsLowFreqSpectralProj_def]; refine ⟨by simp only [Fintype.card_fin]; omega,
    impossibilityBasisMatrix n θ, impossibilityBasisMatrix_orthonormal hn θ, fun j ↦ ?_⟩
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
  · have hmul : impossibilityLaplacian n θ *ᵥ (1 : Fin n → ℝ) = 0 := by
      rw [impossibilityLaplacian_def]; exact pathLaplacian_mulVec_ones (impossibilityWeights θ)
    rw [show (impossibilityBasisMatrix n θ).col 0 = (1 / Real.sqrt n) • (1 : Fin n → ℝ) from
        funext fun i ↦ by simp [impossibilityBasisMatrix], Matrix.mulVec_smul, hmul, smul_zero,
      show hL.eigenvaluesInc ⟨↑(0 : Fin 2), by simp only [Fintype.card_fin]; omega⟩ = 0 from
        (congrArg hL.eigenvaluesInc (Fin.ext rfl)).trans (discrete_sturm_oscillation_path
          (by omega : 1 ≤ n) (impossibilityWeights_pos hn hθ) hL).1.1, zero_smul]
  · rw [show (impossibilityBasisMatrix n θ).col 1 = uHat n θ from
        funext fun i ↦ by simp [impossibilityBasisMatrix], uHat_def, Matrix.mulVec_smul,
      impossibilityLaplacian_mulVec_u hn hθ,
      show hL.eigenvaluesInc ⟨↑(1 : Fin 2), by simp only [Fintype.card_fin]; omega⟩ = 1 from
        (congrArg hL.eigenvaluesInc (Fin.ext rfl)).trans
          (impossibilityLaplacian_eig_two hn hθ hL).1, one_smul]

private lemma pathLaplacian_unit_eigenvector_outer_eq {n : ℕ} (hn : 1 ≤ n)
    {w : Fin (n - 1) → ℝ} (hw : ∀ i, 0 < w i) {μ : ℝ} {u v : Fin n → ℝ}
    (hu_eig : pathLaplacian w *ᵥ u = μ • u) (hv_eig : pathLaplacian w *ᵥ v = μ • v)
    (hu_norm : dotProduct u u = 1) (hv_norm : dotProduct v v = 1) (i j : Fin n) :
    u i * u j = v i * v j := by
  have hv0 : v ⟨0, hn⟩ ≠ 0 := fun h0 ↦ by
    rw [pathLaplacian_eigenvector_eq_zero_of_zero_head hn hw hv_eig h0,
      zero_dotProduct] at hv_norm; norm_num at hv_norm
  let z : Fin n → ℝ := v ⟨0, hn⟩ • u - u ⟨0, hn⟩ • v
  have hz_eig : pathLaplacian w *ᵥ z = μ • z := by
    simp only [z, Matrix.mulVec_sub, Matrix.mulVec_smul, hu_eig, hv_eig]; module
  have hz0 : z ⟨0, hn⟩ = 0 := by simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hz_zero := pathLaplacian_eigenvector_eq_zero_of_zero_head hn hw hz_eig hz0
  let c := u ⟨0, hn⟩ / v ⟨0, hn⟩
  have hu_eq : ∀ k : Fin n, u k = c * v k := fun k ↦ by
    have hk := congrFun hz_zero k
    simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    dsimp only [c]; field_simp [hv0]; linarith
  have hc_sq : c ^ 2 = 1 := by
    have hdot : dotProduct u u = c ^ 2 * dotProduct v v := by
      simp only [dotProduct, hu_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hu_norm, hv_norm, mul_one] at hdot; exact hdot.symm
  rw [hu_eq i, hu_eq j]; linear_combination (v i * v j) * hc_sq

/-- Every `Proj` satisfying `IsLowFreqSpectralProj hL 2 Proj` equals `impossibilityProj n θ`. -/
theorem unique_lowFreqSpectralProj_impossibility {n : ℕ} (hn : 4 ≤ n) {θ : ℝ}
    (hθ : |θ| < impossibilityRadius n) (hL : (impossibilityLaplacian n θ).IsHermitian)
    {Proj : Matrix (Fin n) (Fin n) ℝ} (hProj : IsLowFreqSpectralProj hL 2 Proj) :
    Proj = impossibilityProj n θ := by
  rw [IsLowFreqSpectralProj_def] at hProj; rcases hProj with ⟨_, U, ⟨hUtU, hUUt⟩, hcols⟩
  have hw := impossibilityWeights_pos hn hθ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let v₀ : Fin n → ℝ := fun _ ↦ (Real.sqrt n)⁻¹
  have hv₀_eig : pathLaplacian (impossibilityWeights θ) *ᵥ v₀ = (0 : ℝ) • v₀ := by
    rw [show v₀ = (Real.sqrt n)⁻¹ • (1 : Fin n → ℝ) from funext fun _ ↦ (mul_one _).symm,
      Matrix.mulVec_smul, pathLaplacian_mulVec_ones, smul_zero, zero_smul]
  have hv₀_norm : dotProduct v₀ v₀ = 1 := by
    simp [dotProduct, v₀, ← sq, inv_pow, Real.sq_sqrt hn_pos.le, hn_pos.ne']
  have hv₁_eig : pathLaplacian (impossibilityWeights θ) *ᵥ uHat n θ = (1 : ℝ) • uHat n θ := by
    rw [uHat_def, Matrix.mulVec_smul, ← impossibilityLaplacian_def,
      impossibilityLaplacian_mulVec_u hn hθ, one_smul]
  have hU_norm : ∀ a : Fin 2, dotProduct (U.col a) (U.col a) = 1 := fun a ↦ by
    simpa [dotProduct, Matrix.mul_apply] using congrFun (congrFun hUtU a) a
  have hU_eig (a : Fin 2) {μ : ℝ} (hμ : hL.eigenvaluesInc ⟨a.1, by simp; omega⟩ = μ) :
      pathLaplacian (impossibilityWeights θ) *ᵥ U.col a = μ • U.col a := by
    rw [← impossibilityLaplacian_def, hcols a, hμ]
  ext i j; rw [← hUUt, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    Matrix.transpose_apply, impossibilityProj_apply]
  have h0 := pathLaplacian_unit_eigenvector_outer_eq (by omega) hw
    (hU_eig 0 (discrete_sturm_oscillation_path (by omega : 1 ≤ n) hw hL).1.1)
    hv₀_eig (hU_norm 0) hv₀_norm i j
  have h1 := pathLaplacian_unit_eigenvector_outer_eq (by omega) hw
    (hU_eig 1 (impossibilityLaplacian_eig_two hn hθ hL).1)
    hv₁_eig (hU_norm 1) (uHat_dotProduct_self hn θ) i j
  simp only [Matrix.col_apply] at h0 h1; rw [h0, h1]
  simp only [v₀, ← sq, inv_pow, Real.sq_sqrt hn_pos.le, one_div]

/-- `impossibilityProj n θ` is a rank-2 orthogonal projector (`n ≥ 4`). -/
theorem isRankKOrthProj_impossibilityProj {n : ℕ} (hn : 4 ≤ n) (θ : ℝ) :
    IsRankKOrthProj (impossibilityProj n θ) 2 :=
  isRankKOrthProj_of_isOrthonormalBasisFor (impossibilityBasisMatrix_orthonormal hn θ)

/-! ### 5. One-Sensor Maximizers at `θ = 0`, `θ > 0`, and `θ < 0` -/

private lemma det_compressedProj_singleton {V : Type*} [DecidableEq V]
    (Proj : Matrix V V ℝ) (i : V) : (compressedProj Proj {i}).det = Proj i i := by
  let e : Fin 1 ≃ ({i} : Finset V) := ⟨fun _ ↦ ⟨i, Finset.mem_singleton_self i⟩, fun _ ↦ 0,
    fun _ ↦ Fin.ext (by simp), fun s ↦ Subtype.ext (Finset.mem_singleton.mp s.2).symm⟩
  rw [← Matrix.det_submatrix_equiv_self e (compressedProj Proj {i}), Matrix.det_fin_one]; rfl

/-- Objective value `undersampledObj (impossibilityProj n θ) {i}` on a singleton. -/
theorem undersampledObj_impossibilityProj_singleton {n : ℕ} (hn : 4 ≤ n) (θ : ℝ) (i : Fin n) :
    undersampledObj (impossibilityProj n θ) {i} =
      (Real.log (1 / (n : ℝ) + (uHat n θ i) ^ 2) : EReal) := by
  have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hdet : (compressedProj (impossibilityProj n θ) {i}).det =
      1 / (n : ℝ) + (uHat n θ i) ^ 2 := by
    rw [det_compressedProj_singleton, impossibilityProj_apply, sq]
  rw [undersampledObj_of_det_pos (by rw [hdet]; positivity), hdet]

private lemma undersampledObj_impossibilityProj_le_iff {n : ℕ} (hn : 4 ≤ n) (θ : ℝ) (i j : Fin n) :
    undersampledObj (impossibilityProj n θ) {i} ≤ undersampledObj (impossibilityProj n θ) {j} ↔
      |impossibilityU n θ i| ≤ |impossibilityU n θ j| := by
  have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < (Real.sqrt (∑ k : Fin n, (impossibilityU n θ k) ^ 2))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (impossibilityU_sum_sq_pos hn θ))
  rw [undersampledObj_impossibilityProj_singleton hn,
    undersampledObj_impossibilityProj_singleton hn,
    EReal.coe_le_coe_iff, Real.log_le_log_iff (by positivity) (by positivity)]
  simp only [uHat_apply, add_le_add_iff_left, mul_pow,
    mul_le_mul_iff_right₀ (sq_pos_of_pos hc_pos), sq_le_sq]

private lemma mem_argmaxConfig_impossibilityProj_iff {n : ℕ} (hn : 4 ≤ n) (θ : ℝ)
    (S : Finset (Fin n)) :
    S ∈ argmaxConfig (undersampledObj (impossibilityProj n θ)) 1 ↔
      ∃ i : Fin n, S = {i} ∧ ∀ j : Fin n, |impossibilityU n θ j| ≤ |impossibilityU n θ i| := by
  rw [mem_argmaxConfig_iff]; constructor
  · rintro ⟨hcard, hmax⟩; obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
    exact ⟨i, rfl, fun j ↦ (undersampledObj_impossibilityProj_le_iff hn θ j i).mp
      (hmax {j} (Finset.card_singleton j))⟩
  · rintro ⟨i, rfl, hmax⟩; refine ⟨Finset.card_singleton i, fun S' hS' ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hS'
    exact (undersampledObj_impossibilityProj_le_iff hn θ j i).mpr (hmax j)

private lemma impossibilityQ_zero_pos {n : ℕ} (hn : 4 ≤ n) :
    0 < impossibilityQ n ⟨0, by omega⟩ := by
  rw [impossibilityQ_zero_eq (by omega)]
  have : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn
  nlinarith

/-- At `θ = 0`, `{0}` and `{n - 1}` are maximizers of `undersampledObj (impossibilityProj n 0) 1`,
and every maximizer is `{0}` or `{n - 1}` (`n ≥ 4`). -/
theorem impossibility_argmax_zero {n : ℕ} (hn : 4 ≤ n) :
    {⟨0, by omega⟩} ∈ argmaxConfig (undersampledObj (impossibilityProj n 0)) 1 ∧
    {⟨n - 1, by omega⟩} ∈ argmaxConfig (undersampledObj (impossibilityProj n 0)) 1 ∧
    ∀ S ∈ argmaxConfig (undersampledObj (impossibilityProj n 0)) 1,
      S = {⟨0, by omega⟩} ∨ S = {⟨n - 1, by omega⟩} := by
  have hspec := impossibilityRadius_spec hn (by rw [abs_zero]; exact impossibilityRadius_pos hn)
  have h0_eq : |impossibilityU n 0 ⟨0, by omega⟩| = (n : ℝ) - 1 := by rw [hspec.2.2.2.2.1]; simp
  have hl_eq : |impossibilityU n 0 ⟨n - 1, by omega⟩| = (n : ℝ) - 1 := by rw [hspec.2.2.2.2.2]; simp
  have hmax : ∀ j : Fin n, |impossibilityU n 0 j| ≤ (n : ℝ) - 1 := fun j ↦ by
    by_cases hj0 : j.1 = 0; · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, h0_eq]
    by_cases hjl : j.1 = n - 1; · rw [show j = ⟨n - 1, by omega⟩ from Fin.ext hjl, hl_eq]
    exact ((hspec.2.2.2.1 j hj0 hjl).1.le).trans h0_eq.le
  refine ⟨(mem_argmaxConfig_impossibilityProj_iff hn 0 _).mpr ⟨⟨0, by omega⟩, rfl,
      fun j ↦ (hmax j).trans h0_eq.symm.le⟩, (mem_argmaxConfig_impossibilityProj_iff hn 0 _).mpr
      ⟨⟨n - 1, by omega⟩, rfl, fun j ↦ (hmax j).trans hl_eq.symm.le⟩, fun S hS ↦ ?_⟩
  rcases (mem_argmaxConfig_impossibilityProj_iff hn 0 _).mp hS with ⟨i, rfl, hi⟩
  by_cases hi0 : i.1 = 0; · exact Or.inl (congrArg singleton (Fin.ext hi0))
  by_cases hil : i.1 = n - 1; · exact Or.inr (congrArg singleton (Fin.ext hil))
  exfalso; linarith [(hspec.2.2.2.1 i hi0 hil).1, hi ⟨0, by omega⟩]

private lemma argmax_singleton_of_strict_endpoint {n : ℕ} (hn : 4 ≤ n) (θ : ℝ) (e : Fin n)
    (hstrict : ∀ j : Fin n, j ≠ e → |impossibilityU n θ j| < |impossibilityU n θ e|) :
    argmaxConfig (undersampledObj (impossibilityProj n θ)) 1 = { {e} } := by
  ext S; rw [Set.mem_singleton_iff, mem_argmaxConfig_impossibilityProj_iff hn θ]; constructor
  · rintro ⟨i, rfl, hi⟩; by_cases hie : i = e; · rw [hie]
    exfalso; linarith [hstrict i hie, hi e]
  · rintro rfl; exact ⟨e, rfl, fun j ↦ if hje : j = e then hje ▸ le_rfl else (hstrict j hje).le⟩

/-- For `0 < θ < impossibilityRadius n`, `{0}` is the unique maximizer (`n ≥ 4`). -/
theorem impossibility_argmax_pos {n : ℕ} (hn : 4 ≤ n) {θ : ℝ}
    (hθ_pos : 0 < θ) (hθ_lt : θ < impossibilityRadius n) :
    argmaxConfig (undersampledObj (impossibilityProj n θ)) 1 = { {⟨0, by omega⟩} } := by
  have hspec := impossibilityRadius_spec hn (by rwa [abs_of_pos hθ_pos])
  refine argmax_singleton_of_strict_endpoint hn θ ⟨0, by omega⟩ fun j hj0 ↦ ?_
  by_cases hjl : j.1 = n - 1
  · rw [show j = ⟨n - 1, by omega⟩ from Fin.ext hjl, hspec.2.2.2.2.1, hspec.2.2.2.2.2]
    linarith [mul_pos hθ_pos (impossibilityQ_zero_pos hn)]
  · exact (hspec.2.2.2.1 j (fun h ↦ hj0 (Fin.ext h)) hjl).1

/-- For `-impossibilityRadius n < θ < 0`, `{n - 1}` is the unique maximizer (`n ≥ 4`). -/
theorem impossibility_argmax_neg {n : ℕ} (hn : 4 ≤ n) {θ : ℝ}
    (hθ_lt : -impossibilityRadius n < θ) (hθ_neg : θ < 0) :
    argmaxConfig (undersampledObj (impossibilityProj n θ)) 1 = { {⟨n - 1, by omega⟩} } := by
  have hspec := impossibilityRadius_spec hn (by rw [abs_of_neg hθ_neg]; linarith)
  refine argmax_singleton_of_strict_endpoint hn θ ⟨n - 1, by omega⟩ fun j hjl ↦ ?_
  by_cases hj0 : j.1 = 0
  · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, hspec.2.2.2.2.1, hspec.2.2.2.2.2]
    linarith [mul_neg_of_neg_of_pos hθ_neg (impossibilityQ_zero_pos hn)]
  · exact (hspec.2.2.2.1 j hj0 (fun h ↦ hjl (Fin.ext h))).2

/-! ### 6. Non-Constancy and Operator-Norm Continuity at `θ = 0` -/

/-- For `n ≥ 4` and `0 < |θ| < impossibilityRadius n`, `impossibilityLaplacian n θ ≠
impossibilityLaplacian n 0`. -/
theorem impossibilityLaplacian_ne_zero {n : ℕ} (hn : 4 ≤ n) {θ : ℝ} (hθ0 : θ ≠ 0)
    (hθ : |θ| < impossibilityRadius n) :
    impossibilityLaplacian n θ ≠ impossibilityLaplacian n 0 := by
  intro heq
  have hrad0 : |(0 : ℝ)| < impossibilityRadius n := by simpa using impossibilityRadius_pos hn
  have hu0 : pathLaplacian (impossibilityWeights (n := n) 0) *ᵥ impossibilityU n 0 =
      (1 : ℝ) • impossibilityU n 0 := by
    rw [one_smul, ← impossibilityLaplacian_def]; exact impossibilityLaplacian_mulVec_u hn hrad0
  have huθ : pathLaplacian (impossibilityWeights (n := n) 0) *ᵥ impossibilityU n θ =
      (1 : ℝ) • impossibilityU n θ := by
    rw [one_smul, ← impossibilityLaplacian_def, ← heq]; exact impossibilityLaplacian_mulVec_u hn hθ
  let z := impossibilityU n 0 ⟨0, by omega⟩ • impossibilityU n θ -
    impossibilityU n θ ⟨0, by omega⟩ • impossibilityU n 0
  have hz_eig : pathLaplacian (impossibilityWeights (n := n) 0) *ᵥ z = (1 : ℝ) • z := by
    simp only [z, Matrix.mulVec_sub, Matrix.mulVec_smul, huθ, hu0]; module
  have hlast := congrFun (pathLaplacian_eigenvector_eq_zero_of_zero_head (by omega)
    (impossibilityWeights_pos hn hrad0) hz_eig (by simp [z]; ring)) ⟨n - 1, by omega⟩
  have ha0 : impossibilityA n ⟨0, by omega⟩ = (n : ℝ) - 1 := by simp
  have ha_last := impossibilityA_symm (⟨0, by omega⟩ : Fin n)
  have hq_last := impossibilityQ_symm (⟨0, by omega⟩ : Fin n)
  simp only [Nat.sub_zero, ha0] at ha_last hq_last
  simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, impossibilityU_apply,
    zero_mul, add_zero, ha0, ha_last, hq_last] at hlast
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hθ0)
    (by linarith [show (4 : ℝ) ≤ n from by exact_mod_cast hn])) (impossibilityQ_zero_pos hn).ne'
    (by linarith : 2 * θ * ((n : ℝ) - 1) * impossibilityQ n ⟨0, by omega⟩ = 0)

private lemma continuousAt_impossibilityWeights_zero {n : ℕ} (k : Fin (n - 1)) :
    ContinuousAt (fun θ : ℝ ↦ impossibilityWeights θ k) 0 := by
  have hk : k.1 < n - 1 := k.2
  have hnum_eq : (fun θ : ℝ ↦ impossibilityPartialSum n θ k.1) =
      fun θ : ℝ ↦ (∑ j : Fin n, if j.1 ≤ k.1 then impossibilityA n j else 0) +
        θ * (∑ j : Fin n, if j.1 ≤ k.1 then impossibilityQ n j else 0) := funext fun θ ↦ by
    simp only [impossibilityPartialSum_apply, impossibilityU_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  have hu : ∀ i : Fin n, Continuous (fun θ : ℝ ↦ impossibilityU n θ i) := fun i ↦ by
    simp only [impossibilityU_def]; exact continuous_const.add (continuous_id.mul continuous_const)
  have hne : impossibilityU n 0 ⟨k.1, by omega⟩ - impossibilityU n 0 ⟨k.1 + 1, by omega⟩ ≠ 0 := by
    simp only [impossibilityU_apply, zero_mul, add_zero]
    rw [impossibilityA_step (by omega)]; norm_num
  exact ((by rw [hnum_eq]; exact continuous_const.add (continuous_id.mul continuous_const) :
      Continuous (fun θ : ℝ ↦ impossibilityPartialSum n θ k.1)).continuousAt.div
    ((hu ⟨k.1, by omega⟩).sub (hu ⟨k.1 + 1, by omega⟩)).continuousAt hne).congr
    (Filter.Eventually.of_forall fun θ ↦ (impossibilityWeights_apply (n := n) θ k).symm)

private lemma continuousAt_impossibilityLaplacian_entry_zero {n : ℕ} (i j : Fin n) :
    ContinuousAt (fun θ : ℝ ↦ impossibilityLaplacian n θ i j) 0 := by
  let cw (m : ℕ) (hm : m < n - 1) := continuousAt_impossibilityWeights_zero (n := n) ⟨m, hm⟩
  have hite : ∀ {p : Prop} [Decidable p] (f : p → ℝ → ℝ), (∀ hp, ContinuousAt (f hp) 0) →
      ContinuousAt (fun θ ↦ if hp : p then f hp θ else 0) 0 := fun {p} _ f hf ↦ by
    by_cases hp : p <;> simp only [hp, ↓reduceDIte]; exacts [hf hp, continuousAt_const]
  simp only [impossibilityLaplacian_apply, pathLaplacian_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; exact (hite _ fun _ ↦ cw (i.1 - 1)
      (by have := i.2; omega)).add (hite _ fun _ ↦ cw i.1 (by omega))
  · simp only [hij, ↓reduceIte]; by_cases h1 : i.1 + 1 = j.1
    · simpa [h1] using (cw i.1 (by have := j.2; omega)).neg
    · by_cases h2 : j.1 + 1 = i.1
      · simpa [h1, h2] using (cw j.1 (by have := i.2; omega)).neg
      · simpa [h1, h2] using continuousAt_const

/-- Operator-norm continuity at `θ = 0`: `‖L(θ) - L(0)‖_2 → 0` as `θ → 0`. -/
theorem tendsto_impossibilityLaplacian_zero (n : ℕ) :
    Filter.Tendsto (fun θ ↦ ‖impossibilityLaplacian n θ - impossibilityLaplacian n 0‖)
      (nhds 0) (nhds 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [show ∀ θ, impossibilityLaplacian 0 θ - impossibilityLaplacian 0 0 = 0 from
      fun _ ↦ Matrix.ext fun i _ ↦ Fin.elim0 i]
  · rw [Metric.tendsto_nhds]; intro ε hε; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let ε' : ℝ := (ε / 2) / n; have hε' : 0 < ε' := div_pos (half_pos hε) hn_pos
    have hall : ∀ᶠ θ in nhds (0 : ℝ), ∀ i j : Fin n,
        ‖(impossibilityLaplacian n θ - impossibilityLaplacian n 0) i j‖ ≤ ε' :=
      Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ by
        filter_upwards [Metric.tendsto_nhds.mp
          (continuousAt_impossibilityLaplacian_entry_zero i j).tendsto ε' hε'] with θ hθ
        simpa [Real.dist_eq, Real.norm_eq_abs] using hθ.le
    filter_upwards [hall] with θ hentry
    have hnorm : ‖impossibilityLaplacian n θ - impossibilityLaplacian n 0‖ ≤ (n : ℝ) * ε' := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hn_pos.le hε'.le) fun x ↦ ?_
      change ‖Matrix.toEuclideanLin
          (impossibilityLaplacian n θ - impossibilityLaplacian n 0) x‖ ≤ (n : ℝ) * ε' * ‖x‖
      simpa using Matrix.norm_toEuclideanLin_le_of_entry_le_square hentry x
    have hval : (n : ℝ) * ε' = ε / 2 := by simp only [ε']; field_simp [hn_pos.ne']
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]; linarith

/-! ### 7. Bottleneck Distance on Singletons and Theorem 4.5 (`\label{thm:impossibility}`) -/

/-- Bottleneck matching distance between two singletons `{u}` and `{v}` equals `G_mv.dist u v`.
-/
theorem bottleneckDist_singleton {V : Type*} [DecidableEq V] (G_mv : SimpleGraph V) (u v : V) :
    bottleneckDist G_mv {u} {v} = G_mv.dist u v := by
  refine le_antisymm ?_ ?_
  · rw [bottleneckDist_le_iff_exists_equiv (by simp)]
    let e : ({u} : Finset V) ≃ ({v} : Finset V) :=
      ⟨fun _ ↦ ⟨v, Finset.mem_singleton_self v⟩, fun _ ↦ ⟨u, Finset.mem_singleton_self u⟩,
       fun s ↦ Subtype.ext (Finset.mem_singleton.mp s.2).symm,
       fun s ↦ Subtype.ext (Finset.mem_singleton.mp s.2).symm⟩
    exact ⟨e, fun s ↦ by rw [Finset.mem_singleton.mp s.2, Finset.mem_singleton.mp (e s).2]⟩
  · obtain ⟨e, he⟩ := (bottleneckDist_le_iff_exists_equiv (by simp : ({u} : Finset V).card =
      ({v} : Finset V).card) (bottleneckDist G_mv {u} {v})).mp le_rfl
    simpa [Finset.mem_singleton.mp (e ⟨u, Finset.mem_singleton_self u⟩).2] using
      he ⟨u, Finset.mem_singleton_self u⟩

private lemma signed_ne_zero {b : Bool} {θ : ℝ} (h : if b then θ < 0 else 0 < θ) : θ ≠ 0 := by
  cases b <;> simp at h <;> linarith

private lemma exists_signed_param_lt {n : ℕ} (hn : 4 ≤ n) (b : Bool) {bound : ℝ}
    (hbound : 0 < bound) :
    ∃ θ : ℝ, |θ| < impossibilityRadius n ∧ (if b then θ < 0 else 0 < θ) ∧
      ‖impossibilityLaplacian n θ - impossibilityLaplacian n 0‖ < bound := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp (tendsto_impossibilityLaplacian_zero n) bound hbound)
  let r : ℝ := min δ (impossibilityRadius n) / 2
  have hr_pos : 0 < r := half_pos (lt_min hδ (impossibilityRadius_pos hn))
  let θ := if b then -r else r
  have hθ_abs : |θ| = r := by cases b <;> simp [θ, abs_of_pos hr_pos]
  exact ⟨θ, hθ_abs ▸ (by dsimp [r]; linarith [min_le_right δ (impossibilityRadius n),
      impossibilityRadius_pos hn] : r < impossibilityRadius n), by cases b <;> simp [θ, hr_pos],
    by simpa [Real.dist_eq] using hball (by simpa [Real.dist_eq, hθ_abs] using
      (by dsimp [r]; linarith [min_le_left δ (impossibilityRadius n)] : r < δ))⟩

private def signedParamSeq (n : ℕ) (hn : 4 ≤ n) (b : Bool) :
    ℕ → {θ : ℝ // |θ| < impossibilityRadius n ∧ (if b then θ < 0 else 0 < θ)}
  | 0 => let r₀ : ℝ := impossibilityRadius n / 2
      have hr : 0 < r₀ := half_pos (impossibilityRadius_pos hn)
      ⟨if b then -r₀ else r₀, by cases b <;> simp [r₀, abs_of_pos hr] <;>
        linarith [impossibilityRadius_pos hn], by cases b <;> simp [hr]⟩
  | k + 1 => let p := signedParamSeq n hn b k
      let h := exists_signed_param_lt hn b (lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr
        (impossibilityLaplacian_ne_zero hn (signed_ne_zero p.2.2) p.2.1)))
        (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 2)))
      ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩

private lemma signedParamSeq_props {n : ℕ} (hn : 4 ≤ n) (b : Bool) :
    let w : ℕ → Fin (n - 1) → ℝ := fun k ↦ impossibilityWeights (signedParamSeq n hn b k).1
    let w₀ : Fin (n - 1) → ℝ := impossibilityWeights 0
    let ε : ℕ → ℝ := fun k ↦ ‖pathLaplacian (w k) - pathLaplacian w₀‖
    (∀ k i, 0 < w k i) ∧ (∀ k, 0 < ε k) ∧ StrictAnti ε ∧
      Filter.Tendsto ε Filter.atTop (nhds 0) := by
  intro w w₀ ε
  have hpos_k : ∀ k, 0 < ε k := fun k ↦ norm_pos_iff.mpr (sub_ne_zero.mpr
    (impossibilityLaplacian_ne_zero hn (signed_ne_zero (signedParamSeq n hn b k).2.2)
      (signedParamSeq n hn b k).2.1))
  have hstep : ∀ k, ε (k + 1) < min (ε k) (1 / ((k : ℝ) + 2)) := fun k ↦
    (Classical.choose_spec (exists_signed_param_lt hn b
      (lt_min (hpos_k k) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 2))))).2.2
  exact ⟨fun k ↦ impossibilityWeights_pos hn (signedParamSeq n hn b k).2.1, hpos_k,
    strictAnti_nat_of_succ_lt fun k ↦ (hstep k).trans_le (min_le_left _ _),
    (Filter.tendsto_add_atTop_iff_nat 1).mp (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
      (fun k ↦ (hpos_k (k + 1)).le) fun k ↦ ((hstep k).le.trans (min_le_right _ _)).trans
        (one_div_le_one_div_of_le (by positivity) (by linarith)))⟩

/-- Theorem 4.5 (`\label{thm:impossibility}`, constructive path sequence): for every `n ≥ 4`,
there exist a positively weighted baseline path `w₀` with fixed eigengap `λ_3(L₀) - λ_2(L₀) > 0`
and sequences `wNeg`, `wPos` of strictly positive path weights converging strictly monotonically
to `L₀` while uniquely selecting `{n - 1}` (resp. `{0}`), at matching distance `n - 1`. -/
theorem impossibility_path_sequence {n : ℕ} (hn : 4 ≤ n) :
    ∃ (w₀ : Fin (n - 1) → ℝ) (wNeg wPos : ℕ → Fin (n - 1) → ℝ),
      (∀ i, 0 < w₀ i) ∧ (∀ k i, 0 < wNeg k i) ∧ (∀ k i, 0 < wPos k i) ∧
      (∃ (hL₀ : (pathLaplacian w₀).IsHermitian),
        0 < hL₀.eigenvaluesInc ⟨2, by simp only [Fintype.card_fin]; omega⟩ -
          hL₀.eigenvaluesInc ⟨1, by simp only [Fintype.card_fin]; omega⟩ ∧
        (∀ Proj₀, IsLowFreqSpectralProj hL₀ 2 Proj₀ →
          {⟨0, by omega⟩} ∈ argmaxConfig (undersampledObj Proj₀) 1 ∧
          {⟨n - 1, by omega⟩} ∈ argmaxConfig (undersampledObj Proj₀) 1 ∧
          (∀ S ∈ argmaxConfig (undersampledObj Proj₀) 1,
            S = {⟨0, by omega⟩} ∨ S = {⟨n - 1, by omega⟩}))) ∧
      (let εNeg : ℕ → ℝ := fun k ↦ ‖pathLaplacian (wNeg k) - pathLaplacian w₀‖
       (∀ k, 0 < εNeg k) ∧ StrictAnti εNeg ∧ Filter.Tendsto εNeg Filter.atTop (nhds 0) ∧
       (∀ k, ∀ (hLk : (pathLaplacian (wNeg k)).IsHermitian) Proj_k,
         IsLowFreqSpectralProj hLk 2 Proj_k →
         argmaxConfig (undersampledObj Proj_k) 1 = { {⟨n - 1, by omega⟩} }) ∧
       bottleneckDist (SimpleGraph.pathGraph n) {⟨0, by omega⟩} {⟨n - 1, by omega⟩} = n - 1) ∧
      (let εPos : ℕ → ℝ := fun k ↦ ‖pathLaplacian (wPos k) - pathLaplacian w₀‖
       (∀ k, 0 < εPos k) ∧ StrictAnti εPos ∧ Filter.Tendsto εPos Filter.atTop (nhds 0) ∧
       (∀ k, ∀ (hLk : (pathLaplacian (wPos k)).IsHermitian) Proj_k,
         IsLowFreqSpectralProj hLk 2 Proj_k →
         argmaxConfig (undersampledObj Proj_k) 1 = { {⟨0, by omega⟩} }) ∧
       bottleneckDist (SimpleGraph.pathGraph n) {⟨n - 1, by omega⟩} {⟨0, by omega⟩} =
         n - 1) := by
  let w₀ := impossibilityWeights (n := n) 0
  obtain ⟨hwN, hεN_pos, hεN_anti, hεN_tend⟩ := signedParamSeq_props hn true
  obtain ⟨hwP, hεP_pos, hεP_anti, hεP_tend⟩ := signedParamSeq_props hn false
  have hrad0 : |(0 : ℝ)| < impossibilityRadius n := by
    rw [abs_zero]; exact impossibilityRadius_pos hn
  have hL₀ : (pathLaplacian w₀).IsHermitian := impossibilityLaplacian_isHermitian n 0
  have heig := impossibilityLaplacian_eig_two hn hrad0 hL₀
  have h1 : hL₀.eigenvaluesInc ⟨1, by simp only [Fintype.card_fin]; omega⟩ = 1 := heig.1
  refine ⟨w₀, _, _, impossibilityWeights_pos hn hrad0, hwN, hwP, ⟨hL₀, by rw [h1]; exact heig.2,
      fun Proj₀ hP ↦ ?_⟩, ⟨hεN_pos, hεN_anti, hεN_tend, fun k hLk Pk hPk ↦ ?_,
      by rw [bottleneckDist_singleton]; exact pathGraph_dist_zero_last (by omega)⟩,
    ⟨hεP_pos, hεP_anti, hεP_tend, fun k hLk Pk hPk ↦ ?_,
      by rw [bottleneckDist_singleton, (SimpleGraph.pathGraph n).dist_comm]
         exact pathGraph_dist_zero_last (by omega)⟩⟩
  · rw [unique_lowFreqSpectralProj_impossibility hn hrad0 hL₀ hP]
    exact impossibility_argmax_zero hn
  · have hs := (signedParamSeq n hn true k).2; have hneg : (signedParamSeq n hn true k).1 < 0 :=
      by simpa using hs.2
    rw [unique_lowFreqSpectralProj_impossibility hn hs.1 hLk hPk]
    exact impossibility_argmax_neg hn (by have h := hs.1; rw [abs_of_neg hneg] at h; linarith) hneg
  · have hs := (signedParamSeq n hn false k).2; have hpos : 0 < (signedParamSeq n hn false k).1 :=
      by simpa using hs.2
    rw [unique_lowFreqSpectralProj_impossibility hn hs.1 hLk hPk]
    exact impossibility_argmax_pos hn hpos (by have h := hs.1; rwa [abs_of_pos hpos] at h)

private lemma isLowFreqSpectralProj_congr {V : Type*} [Fintype V] [DecidableEq V]
    {L₁ L₂ : Matrix V V ℝ} (hEq : L₁ = L₂) (hL₁ : L₁.IsHermitian) (hL₂ : L₂.IsHermitian)
    {K : ℕ} {Proj : Matrix V V ℝ} (hP : IsLowFreqSpectralProj hL₁ K Proj) :
    IsLowFreqSpectralProj hL₂ K Proj := by subst hEq; exact hP
private lemma eigenvaluesInc_congr {V : Type*} [Fintype V] [DecidableEq V]
    {L₁ L₂ : Matrix V V ℝ} (hEq : L₁ = L₂) (hL₁ : L₁.IsHermitian) (hL₂ : L₂.IsHermitian)
    (j : Fin (Fintype.card V)) :
    hL₁.eigenvaluesInc j = hL₂.eigenvaluesInc j := by subst hEq; rfl

/-- Theorem 4.5 (`\label{thm:impossibility}`, fixed baseline tie-breaking selector form): there
is no function `g(ε, δ)` tending to `0` as `ε → 0^+` at fixed `δ > 0` that uniformly bounds the
`K = 2, m = 1` bottleneck movement across connected weighted graphs, even when the baseline
reference maximizer `S_star` is chosen by an arbitrary fixed tie-breaking selector `pick`. -/
theorem no_uniform_eigengap_movement_bound_selector
    (pick : ∀ {n : ℕ}, SimpleGraph (Fin n) → (Fin n → Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ →
      Finset (Fin n))
    (hpick : ∀ {n : ℕ} (_ : 3 ≤ n) (G : SimpleGraph (Fin n))
      (w_t : Fin n → Fin n → ℝ), (∀ i j, w_t i j = w_t j i) →
      (∀ i j, G.Adj i j → 0 < w_t i j) → G.Connected → ∀ (Proj_t : Matrix (Fin n) (Fin n) ℝ)
      (hLt : (SimpleGraph.weightedLapMatrix G w_t).IsHermitian),
      IsLowFreqSpectralProj hLt 2 Proj_t →
      pick G w_t Proj_t ∈ argmaxConfig (undersampledObj Proj_t) 1) :
    ¬ ∃ g : ℝ → ℝ → ℝ,
      (∀ δ > 0, Filter.Tendsto (fun ε ↦ g ε δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
      (∀ (n : ℕ) (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
        (w_t w_next : Fin n → Fin n → ℝ), (∀ i j, w_t i j = w_t j i) →
        (∀ i j, w_next i j = w_next j i) → (∀ i j, G.Adj i j → 0 < w_t i j) →
        (∀ i j, G.Adj i j → 0 < w_next i j) → G.Connected → ∀ ε : ℝ, 0 < ε →
        ‖SimpleGraph.weightedLapMatrix G w_t - SimpleGraph.weightedLapMatrix G w_next‖ ≤ ε →
        ∀ (hLt : (SimpleGraph.weightedLapMatrix G w_t).IsHermitian)
          (hLn : (SimpleGraph.weightedLapMatrix G w_next).IsHermitian),
        let δ_t := hLt.eigenvaluesInc ⟨2, by simp only [Fintype.card_fin]; omega⟩ -
          hLt.eigenvaluesInc ⟨1, by simp only [Fintype.card_fin]; omega⟩
        0 < δ_t → ∀ (Proj_t Proj_next : Matrix (Fin n) (Fin n) ℝ),
          IsLowFreqSpectralProj hLt 2 Proj_t → IsLowFreqSpectralProj hLn 2 Proj_next →
          ∀ S ∈ argmaxConfig (undersampledObj Proj_next) 1,
            (bottleneckDist G (pick G w_t Proj_t) S : ℝ) ≤ g ε δ_t) := by
  rintro ⟨g, hg_lim, hg_bound⟩
  let G : SimpleGraph (Fin 4) := SimpleGraph.pathGraph 4
  have hconn : G.Connected := SimpleGraph.connected_pathGraph.mpr (by decide)
  obtain ⟨w₀, wNeg, wPos, hw₀_pos, hwN_pos, hwP_pos, ⟨hL₀, hδ_pos, hP₀⟩,
    ⟨hεN_pos, _, hεN_tend, hargN, hdistN⟩, ⟨hεP_pos, _, hεP_tend, hargP, hdistP⟩⟩ :=
    impossibility_path_sequence (by decide : 4 ≤ 4)
  let wt := pathAdjWeight (n := 4) w₀; have hwt_symm := pathAdjWeight_symm (n := 4) w₀
  have hwt_pos : ∀ i j, G.Adj i j → 0 < wt i j := fun _ _ hij ↦ pathAdjWeight_pos hw₀_pos hij
  have hLt_eq : SimpleGraph.weightedLapMatrix G wt = pathLaplacian w₀ :=
    weightedLapMatrix_pathGraph_eq_pathLaplacian (n := 4) w₀
  have hLt : (SimpleGraph.weightedLapMatrix G wt).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (SimpleGraph.isSymm_weightedLapMatrix G hwt_symm)
  obtain ⟨Proj₀, hP₀'⟩ := exists_isLowFreqSpectralProj hL₀ (K := 2) (by simp)
  have hPt := isLowFreqSpectralProj_congr hLt_eq.symm hL₀ hLt hP₀'
  let δ_t := hLt.eigenvaluesInc ⟨2, by simp only [Fintype.card_fin]; omega⟩ -
    hLt.eigenvaluesInc ⟨1, by simp only [Fintype.card_fin]; omega⟩
  have hδt_pos : 0 < δ_t := by
    dsimp [δ_t]; rw [eigenvaluesInc_congr hLt_eq hLt hL₀, eigenvaluesInc_congr hLt_eq hLt hL₀]
    exact hδ_pos
  have hcontra : ∀ (wseq : ℕ → Fin 3 → ℝ), (∀ k i, 0 < wseq k i) →
      (∀ k, 0 < ‖pathLaplacian (n := 4) (wseq k) - pathLaplacian w₀‖) →
      Filter.Tendsto (fun k ↦ ‖pathLaplacian (n := 4) (wseq k) - pathLaplacian w₀‖)
        Filter.atTop (nhds 0) → ∀ T : Finset (Fin 4),
      (∀ k (hLk : (pathLaplacian (n := 4) (wseq k)).IsHermitian) Pk,
        IsLowFreqSpectralProj hLk 2 Pk → argmaxConfig (undersampledObj Pk) 1 = {T}) →
      bottleneckDist G (pick G wt Proj₀) T = 3 → False := by
    intro wseq hw_pos hε_pos hε_tend T hT_arg hdist
    refine absurd (le_of_tendsto_of_tendsto'
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ (3 : ℝ)) Filter.atTop (nhds 3))
      ((hg_lim δ_t hδt_pos).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hε_tend (.of_forall hε_pos))) fun k ↦ ?_) (by norm_num)
    have hLn_eq : SimpleGraph.weightedLapMatrix G (pathAdjWeight (n := 4) (wseq k)) =
        pathLaplacian (n := 4) (wseq k) :=
      weightedLapMatrix_pathGraph_eq_pathLaplacian (n := 4) _
    have hLn : (SimpleGraph.weightedLapMatrix G (pathAdjWeight (n := 4) (wseq k))).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr
        (SimpleGraph.isSymm_weightedLapMatrix G (pathAdjWeight_symm (n := 4) (wseq k)))
    obtain ⟨Pk, hPk⟩ := exists_isLowFreqSpectralProj hLn (K := 2) (by simp)
    have hbd := hg_bound 4 (by decide) G wt (pathAdjWeight (n := 4) (wseq k)) hwt_symm
      (pathAdjWeight_symm (n := 4) (wseq k)) hwt_pos
      (fun _ _ hij ↦ pathAdjWeight_pos (hw_pos k) hij) hconn _ (hε_pos k)
      (by rw [hLt_eq, hLn_eq, norm_sub_rev]) hLt hLn hδt_pos Proj₀ Pk hPt hPk T
      (by rw [hT_arg k (hLn_eq ▸ hLn) Pk
        (isLowFreqSpectralProj_congr hLn_eq hLn (hLn_eq ▸ hLn) hPk)]; simp)
    rw [hdist] at hbd; exact_mod_cast hbd
  rcases (hP₀ Proj₀ hP₀').2.2 _ (hpick (by decide) G wt hwt_symm hwt_pos hconn Proj₀ hLt hPt) with
      hS0 | hSlast
  · exact hcontra wNeg hwN_pos hεN_pos hεN_tend {(3 : Fin 4)} hargN (by simpa [G, hS0] using hdistN)
  · exact hcontra wPos hwP_pos hεP_pos hεP_tend {(0 : Fin 4)} hargP
      (by simpa [G, hSlast] using hdistP)

/-- Theorem 4.5 (`\label{thm:impossibility}`): there is no function `g(ε, δ)` tending to `0` as
`ε → 0^+` at fixed `δ > 0` that uniformly bounds `d_match(S_star, S)` over all connected weighted
graphs, all reference maximizers `S_star ∈ argmax F_t 1`, and all `S ∈ argmax F_{t+1} 1`. -/
theorem no_uniform_eigengap_movement_bound :
    ¬ ∃ g : ℝ → ℝ → ℝ,
      (∀ δ > 0, Filter.Tendsto (fun ε ↦ g ε δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
      (∀ (n : ℕ) (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
        (w_t w_next : Fin n → Fin n → ℝ), (∀ i j, w_t i j = w_t j i) →
        (∀ i j, w_next i j = w_next j i) → (∀ i j, G.Adj i j → 0 < w_t i j) →
        (∀ i j, G.Adj i j → 0 < w_next i j) → G.Connected → ∀ ε : ℝ, 0 < ε →
        ‖SimpleGraph.weightedLapMatrix G w_t - SimpleGraph.weightedLapMatrix G w_next‖ ≤ ε →
        ∀ (hLt : (SimpleGraph.weightedLapMatrix G w_t).IsHermitian)
          (hLn : (SimpleGraph.weightedLapMatrix G w_next).IsHermitian),
        let δ_t := hLt.eigenvaluesInc ⟨2, by simp only [Fintype.card_fin]; omega⟩ -
          hLt.eigenvaluesInc ⟨1, by simp only [Fintype.card_fin]; omega⟩
        0 < δ_t → ∀ (Proj_t Proj_next : Matrix (Fin n) (Fin n) ℝ),
          IsLowFreqSpectralProj hLt 2 Proj_t → IsLowFreqSpectralProj hLn 2 Proj_next →
          ∀ S_star ∈ argmaxConfig (undersampledObj Proj_t) 1,
          ∀ S ∈ argmaxConfig (undersampledObj Proj_next) 1,
            (bottleneckDist G S_star S : ℝ) ≤ g ε δ_t) := by
  let pick : ∀ {n : ℕ}, SimpleGraph (Fin n) → (Fin n → Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ →
      Finset (Fin n) := fun {n} _ _ Proj ↦
    if hn : 1 ≤ n then
      @Classical.choose _ _ (argmaxConfig_nonempty (undersampledObj Proj) (by simpa using hn))
    else ∅
  have hpick : ∀ {n : ℕ} (_ : 3 ≤ n) (G : SimpleGraph (Fin n))
      (w : Fin n → Fin n → ℝ), (∀ i j, w i j = w j i) → (∀ i j, G.Adj i j → 0 < w i j) →
      G.Connected → ∀ (Proj : Matrix (Fin n) (Fin n) ℝ)
      (hL : (SimpleGraph.weightedLapMatrix G w).IsHermitian),
      IsLowFreqSpectralProj hL 2 Proj →
      pick G w Proj ∈ argmaxConfig (undersampledObj Proj) 1 := fun {n} hn _ _ _ _ _ Proj _ _ ↦ by
    have hn1 : 1 ≤ n := by omega
    simpa [pick, hn1] using @Classical.choose_spec _ _
      (argmaxConfig_nonempty (undersampledObj Proj) (by simpa using hn1))
  rintro ⟨g, hg_lim, hg_bound⟩
  exact no_uniform_eigengap_movement_bound_selector pick hpick ⟨g, hg_lim,
    fun n hn G wt wn hwts hwns hwtp hwnp hc ε hε hnm hLt hLn hδ Pt Pn hPt hPn S hS ↦
      hg_bound n hn G wt wn hwts hwns hwtp hwnp hc ε hε hnm hLt hLn hδ Pt Pn hPt hPn
        (pick G wt Pt) (hpick hn G wt hwts hwtp hc Pt hLt hPt) S hS⟩

end Papers.arxiv_2610_08152
