module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyukpyo Hong, Qin Li, Matthew J. Colbrook,
   Hanbaek Lyu, "Finding Koopman Invariant Subspaces via Personalized PageRank",
   arXiv:2605.24666, https://arxiv.org/abs/2605.24666. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24666.Basic

/-!
# Entrywise Coupling and Unconditional Multi-Step Leakage Bounds

Formalization of the entrywise coupling bound and unconditional multi-step Personalized PageRank
(PPR) leakage guarantee under standard Lean axioms:

1. **Entrywise coupling to a row-normalized matrix**: `norm_pow_apply_le_entryNorm_pow`,
   `entryNorm_pow_apply_le_linfty_opNorm_pow_mul_rowNorm`, and
   `norm_pow_apply_le_linfty_opNorm_pow_mul_rowNorm`.
2. **Discounted multi-step leakage and PPR bound**: `discountedLeakage`, `discountedLeakage_def`,
   `pprVec_single_eq_tsum`, `summable_discountedLeakage`, and `discountedLeakage_le`.

## Source correspondence

- `neurips_2026_ver-for-arXiv-3.tex` (`arXiv:2605.24666`), Section
  `\label{sec:proofs-leakage}`:
  - `\label{lem:coupling-bound}`: `norm_pow_apply_le_entryNorm_pow`,
    `entryNorm_pow_apply_le_linfty_opNorm_pow_mul_rowNorm`,
    `norm_pow_apply_le_linfty_opNorm_pow_mul_rowNorm`.
  - `\label{prop:unconditional}`: `discountedLeakage`, `discountedLeakage_def`,
    `pprVec_single_eq_tsum`, `summable_discountedLeakage`, `discountedLeakage_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function
open scoped Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2605_24666

/-! ### 1. Entrywise coupling to a row-normalized matrix -/

section CouplingBound

private lemma rowSumAbs_le_linfty_opNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    rowSumAbs A i ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  have hle :
      (∑ b : Fin n, ‖A i b‖₊) ≤
        Finset.univ.sup (fun a : Fin n ↦ ∑ b : Fin n, ‖A a b‖₊) :=
    Finset.le_sup (f := fun a : Fin n ↦ ∑ b : Fin n, ‖A a b‖₊) (Finset.mem_univ i)
  simpa [rowSumAbs_def, coe_nnNorm] using NNReal.coe_le_coe.mpr hle

private lemma matrix_pow_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ a b, 0 ≤ M a b) (k : ℕ) (a b : Fin n) : 0 ≤ (M ^ k) a b := by
  induction k generalizing b with
  | zero => by_cases hab : a = b <;> simp [hab]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (ih l) (hM l b)

/-- Entrywise modulus domination `‖(A ^ k) v j‖ ≤ (entryNorm A ^ k) v j` for complex square
matrices `A` and exponents `k : ℕ`. -/
theorem norm_pow_apply_le_entryNorm_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (k : ℕ) (v j : Fin n) :
    ‖(A ^ k) v j‖ ≤ (entryNorm A ^ k) v j := by
  induction k generalizing j with
  | zero => by_cases hvj : v = j <;> simp [hvj]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    calc
      ‖∑ l : Fin n, (A ^ k) v l * A l j‖
          ≤ ∑ l : Fin n, ‖(A ^ k) v l * A l j‖ := norm_sum_le _ _
      _ = ∑ l : Fin n, ‖(A ^ k) v l‖ * ‖A l j‖ := by simp_rw [norm_mul]
      _ ≤ ∑ l : Fin n, (entryNorm A ^ k) v l * entryNorm A l j :=
        Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (ih l) (norm_nonneg _)

/-- Entrywise power bound `(entryNorm A ^ k) v j ≤ ‖A‖ ^ k * (rowNorm A ^ k) v j` in the `L^∞`
operator norm when every row of `A` has positive `rowSumAbs`. -/
theorem entryNorm_pow_apply_le_linfty_opNorm_pow_mul_rowNorm {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i : Fin n, 0 < rowSumAbs A i)
    (k : ℕ) (v j : Fin n) :
    (entryNorm A ^ k) v j ≤ ‖A‖ ^ k * (rowNorm A ^ k) v j := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have h_entry : entryNorm A l j ≤ ‖A‖ * rowNorm A l j := by
      calc
        entryNorm A l j = rowSumAbs A l * rowNorm A l j := by
          rw [entryNorm_apply, rowNorm_apply, mul_div_cancel₀ _ (hA l).ne']
        _ ≤ ‖A‖ * rowNorm A l j :=
          mul_le_mul_of_nonneg_right (rowSumAbs_le_linfty_opNorm A l) (rowNorm_nonneg A l j)
    have h_nn : 0 ≤ ‖A‖ ^ k * (rowNorm A ^ k) v l :=
      mul_nonneg (pow_nonneg (norm_nonneg A) k) (matrix_pow_nonneg (rowNorm_nonneg A) k v l)
    calc
      (entryNorm A ^ k) v l * entryNorm A l j
          ≤ (‖A‖ ^ k * (rowNorm A ^ k) v l) * (‖A‖ * rowNorm A l j) :=
        mul_le_mul (ih l) h_entry (norm_nonneg (A l j)) h_nn
      _ = ‖A‖ ^ k * ‖A‖ * ((rowNorm A ^ k) v l * rowNorm A l j) := by ring

/-- Combined entrywise coupling bound `‖(A ^ k) v j‖ ≤ ‖A‖ ^ k * (rowNorm A ^ k) v j` in the
`L^∞` operator norm when every row of `A` has positive `rowSumAbs`. -/
theorem norm_pow_apply_le_linfty_opNorm_pow_mul_rowNorm {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i : Fin n, 0 < rowSumAbs A i)
    (k : ℕ) (v j : Fin n) :
    ‖(A ^ k) v j‖ ≤ ‖A‖ ^ k * (rowNorm A ^ k) v j :=
  (norm_pow_apply_le_entryNorm_pow A k v j).trans
    (entryNorm_pow_apply_le_linfty_opNorm_pow_mul_rowNorm A hA k v j)

end CouplingBound

/-! ### 2. Discounted multi-step leakage and Personalized PageRank -/

section UnconditionalLeakage

/-- The `γ`-discounted multi-step leakage
`(1 - γ) * ∑' k, γ ^ (k + 1) * ∑ j ∉ S_N, (s ᵥ* (entryNorm Kᵀ ^ (k + 1))) j`. -/
noncomputable def discountedLeakage {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (S_N : Finset (Fin n)) (s : Fin n → ℝ) (γ : ℝ) : ℝ :=
  (1 - γ) * ∑' k : ℕ, γ ^ (k + 1) * ∑ j ∈ Finset.univ \ S_N, (s ᵥ* (entryNorm Kᵀ ^ (k + 1))) j

/-- Definitional unfolding of `discountedLeakage`. -/
lemma discountedLeakage_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (S_N : Finset (Fin n)) (s : Fin n → ℝ) (γ : ℝ) :
    discountedLeakage K S_N s γ =
      (1 - γ) *
        ∑' k : ℕ, γ ^ (k + 1) * ∑ j ∈ Finset.univ \ S_N, (s ᵥ* (entryNorm Kᵀ ^ (k + 1))) j :=
  rfl

private lemma linfty_opNorm_le_one_of_mem_rowStochastic {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ (Fin n)) : ‖Q‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def, ← NNReal.coe_one, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro i _
  rw [← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_one]
  have hnn : ∀ a b, 0 ≤ Q a b := fun a b ↦ Matrix.nonneg_of_mem_rowStochastic hQ
  simpa [coe_nnNorm, Real.norm_of_nonneg (hnn i _)] using
    (Matrix.sum_row_of_mem_rowStochastic hQ i).le

/-- Neumann series representation of single-seed Personalized PageRank for row-stochastic `Q` and
`0 ≤ α < 1`. -/
theorem pprVec_single_eq_tsum {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.rowStochastic ℝ (Fin n)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (v j : Fin n) :
    pprVec Q (Pi.single v 1) α j = (1 - α) * ∑' k : ℕ, α ^ k * (Q ^ k) v j := by
  rw [pprVec_apply]
  have hsingle : (∑ i : Fin n, (Pi.single v 1 : Fin n → ℝ) i * dampedResolvent Q α i j) =
      dampedResolvent Q α v j := by
    simp [Pi.single_apply]
  rw [hsingle, dampedResolvent_eq_tsum (linfty_opNorm_le_one_of_mem_rowStochastic hQ) hα0
    (by linarith) v j]

private lemma pprVec_sum {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n))
    (f : Fin n → Fin n → ℝ) (α : ℝ) :
    pprVec Q (∑ v ∈ S, f v) α = ∑ v ∈ S, pprVec Q (f v) α := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, pprVec_def, Matrix.zero_vecMul, smul_zero]
  | insert v S hv ih => rw [Finset.sum_insert hv, Finset.sum_insert hv, pprVec_add, ih]

private lemma pprVec_eq_sum_single {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ)
    (α : ℝ) : pprVec Q s α = ∑ v : Fin n, s v • pprVec Q (Pi.single v 1) α := by
  have hs : s = ∑ v : Fin n, s v • (Pi.single v (1 : ℝ) : Fin n → ℝ) := by
    ext i
    simp [Pi.single_apply]
  conv_lhs => rw [hs]
  rw [pprVec_sum]
  exact Finset.sum_congr rfl fun v _ ↦ pprVec_smul Q (s v) (Pi.single v 1) α

private lemma gamma_nonneg_and_lt_one {Ntilde : ℕ} (K : Matrix (Fin Ntilde) (Fin Ntilde) ℂ)
    {α : ℝ} (hα0 : 0 ≤ α) (hαr : α < ‖Kᵀ‖) :
    0 ≤ α / ‖Kᵀ‖ ∧ α / ‖Kᵀ‖ < 1 := by
  have hr_pos : 0 < ‖Kᵀ‖ := hα0.trans_lt hαr
  exact ⟨div_nonneg hα0 hr_pos.le, (div_lt_one hr_pos).mpr hαr⟩

private lemma leakage_term_le {Ntilde : ℕ} (K : Matrix (Fin Ntilde) (Fin Ntilde) ℂ)
    (hK : ∀ i : Fin Ntilde, 0 < rowSumAbs Kᵀ i) (S_N : Finset (Fin Ntilde))
    (s : Fin Ntilde → ℝ) (hs_nn : ∀ i, 0 ≤ s i) (m : ℕ) :
    ∑ j ∈ Finset.univ \ S_N, (s ᵥ* (entryNorm Kᵀ ^ m)) j ≤
      ‖Kᵀ‖ ^ m * ∑ v : Fin Ntilde, s v * ∑ j ∈ Finset.univ \ S_N, (rowNorm Kᵀ ^ m) v j := by
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  rw [← Finset.mul_sum, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hs_nn v)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦
    entryNorm_pow_apply_le_linfty_opNorm_pow_mul_rowNorm Kᵀ hK m v j

private lemma gamma_leakage_term_le {Ntilde : ℕ} (K : Matrix (Fin Ntilde) (Fin Ntilde) ℂ)
    (hK : ∀ i : Fin Ntilde, 0 < rowSumAbs Kᵀ i) (S_N : Finset (Fin Ntilde))
    (s : Fin Ntilde → ℝ) (hs_nn : ∀ i, 0 ≤ s i) {α : ℝ} (hα0 : 0 ≤ α) (hαr : α < ‖Kᵀ‖)
    (m : ℕ) :
    (α / ‖Kᵀ‖) ^ m * ∑ j ∈ Finset.univ \ S_N, (s ᵥ* (entryNorm Kᵀ ^ m)) j ≤
      ∑ v : Fin Ntilde, s v * (α ^ m * ∑ j ∈ Finset.univ \ S_N, (rowNorm Kᵀ ^ m) v j) := by
  have hr_pos : 0 < ‖Kᵀ‖ := hα0.trans_lt hαr
  have hγ0 : 0 ≤ α / ‖Kᵀ‖ := div_nonneg hα0 hr_pos.le
  calc
    (α / ‖Kᵀ‖) ^ m * ∑ j ∈ Finset.univ \ S_N, (s ᵥ* (entryNorm Kᵀ ^ m)) j
        ≤ (α / ‖Kᵀ‖) ^ m *
            (‖Kᵀ‖ ^ m * ∑ v : Fin Ntilde, s v * ∑ j ∈ Finset.univ \ S_N, (rowNorm Kᵀ ^ m) v j) :=
      mul_le_mul_of_nonneg_left (leakage_term_le K hK S_N s hs_nn m) (pow_nonneg hγ0 m)
    _ = ((α / ‖Kᵀ‖) * ‖Kᵀ‖) ^ m *
          ∑ v : Fin Ntilde, s v * ∑ j ∈ Finset.univ \ S_N, (rowNorm Kᵀ ^ m) v j := by
      rw [← mul_assoc, ← mul_pow]
    _ = α ^ m * ∑ v : Fin Ntilde, s v * ∑ j ∈ Finset.univ \ S_N, (rowNorm Kᵀ ^ m) v j := by
      rw [div_mul_cancel₀ _ hr_pos.ne']
    _ = ∑ v : Fin Ntilde, s v * (α ^ m * ∑ j ∈ Finset.univ \ S_N, (rowNorm Kᵀ ^ m) v j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      ring

private lemma rowStochastic_pow_out_nonneg_and_le_one {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.rowStochastic ℝ (Fin n)) (S_N : Finset (Fin n)) (m : ℕ) (v : Fin n) :
    0 ≤ ∑ j ∈ Finset.univ \ S_N, (Q ^ m) v j ∧
      ∑ j ∈ Finset.univ \ S_N, (Q ^ m) v j ≤ 1 := by
  have hm : Q ^ m ∈ Matrix.rowStochastic ℝ (Fin n) :=
    Submonoid.pow_mem (Matrix.rowStochastic ℝ (Fin n)) hQ m
  have hnn : ∀ a b, 0 ≤ (Q ^ m) a b := fun a b ↦ Matrix.nonneg_of_mem_rowStochastic hm
  refine ⟨Finset.sum_nonneg fun j _ ↦ hnn v j, ?_⟩
  calc
    ∑ j ∈ Finset.univ \ S_N, (Q ^ m) v j
        ≤ ∑ j : Fin n, (Q ^ m) v j :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun j _ _ ↦ hnn v j
    _ = 1 := Matrix.sum_row_of_mem_rowStochastic hm v

/-- Summability of the `γ`-discounted multi-step leakage series for `γ = α / ‖Kᵀ‖`. -/
theorem summable_discountedLeakage {Ntilde : ℕ} (K : Matrix (Fin Ntilde) (Fin Ntilde) ℂ)
    (hK : ∀ i : Fin Ntilde, 0 < rowSumAbs Kᵀ i) (S_N : Finset (Fin Ntilde))
    (s : Fin Ntilde → ℝ) (hs_nn : ∀ i, 0 ≤ s i) (hs_sum : ∑ i, s i = 1)
    (hs_supp : ∀ i ∉ S_N, s i = 0) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hαr : α < ‖Kᵀ‖) :
    Summable (fun k : ℕ ↦
      (α / ‖Kᵀ‖) ^ (k + 1) *
        ∑ j ∈ Finset.univ \ S_N, (s ᵥ* (entryNorm Kᵀ ^ (k + 1))) j) := by
  have hγ0 : 0 ≤ α / ‖Kᵀ‖ := (gamma_nonneg_and_lt_one K hα0 hαr).1
  have hP : rowNorm Kᵀ ∈ Matrix.rowStochastic ℝ (Fin Ntilde) := rowNorm_mem_rowStochastic Kᵀ hK
  have hsum_SN : ∑ v ∈ S_N, s v = 1 :=
    (Finset.sum_subset (Finset.subset_univ S_N) fun v _ hv ↦ hs_supp v hv).trans hs_sum
  have hgeom : Summable (fun k : ℕ ↦ α ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hα0 hα1)
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hgeom
  · refine mul_nonneg (pow_nonneg hγ0 _) (Finset.sum_nonneg fun j _ ↦ ?_)
    simp only [Matrix.vecMul, dotProduct]
    exact Finset.sum_nonneg fun v _ ↦ mul_nonneg (hs_nn v)
      (matrix_pow_nonneg (fun a b ↦ show 0 ≤ entryNorm Kᵀ a b from norm_nonneg (Kᵀ a b))
        (k + 1) v j)
  · calc
      (α / ‖Kᵀ‖) ^ (k + 1) * ∑ j ∈ Finset.univ \ S_N, (s ᵥ* (entryNorm Kᵀ ^ (k + 1))) j
          ≤ ∑ v : Fin Ntilde,
              s v * (α ^ (k + 1) * ∑ j ∈ Finset.univ \ S_N, (rowNorm Kᵀ ^ (k + 1)) v j) :=
        gamma_leakage_term_le K hK S_N s hs_nn hα0 hαr (k + 1)
      _ ≤ ∑ v : Fin Ntilde, s v * (α ^ (k + 1) * 1) := by
        refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (hs_nn v)
        exact mul_le_mul_of_nonneg_left
          (rowStochastic_pow_out_nonneg_and_le_one hP S_N (k + 1) v).2 (pow_nonneg hα0 _)
      _ = ∑ v ∈ S_N, s v * (α ^ (k + 1) * 1) :=
        (Finset.sum_subset (Finset.subset_univ S_N) fun v _ hv ↦ by simp [hs_supp v hv]).symm
      _ = α ^ (k + 1) := by
        simp_rw [mul_one, ← Finset.sum_mul, hsum_SN, one_mul]

private lemma single_ppr_out_series_eq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.rowStochastic ℝ (Fin n)) (S_N : Finset (Fin n))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {v : Fin n} (hv : v ∈ S_N) :
    (∑' k : ℕ, α ^ (k + 1) * ∑ j ∈ Finset.univ \ S_N, (Q ^ (k + 1)) v j) =
      (1 - ∑ j ∈ S_N, pprVec Q (Pi.single v 1) α j) / (1 - α) := by
  have hgeom : Summable (fun k : ℕ ↦ α ^ k) := summable_geometric_of_lt_one hα0 hα1
  have hsum_entry : ∀ j : Fin n, Summable (fun k : ℕ ↦ α ^ k * (Q ^ k) v j) := fun j ↦ by
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hgeom
    · exact mul_nonneg (pow_nonneg hα0 k)
        (matrix_pow_nonneg (fun a b ↦ Matrix.nonneg_of_mem_rowStochastic hQ) k v j)
    · have hk : Q ^ k ∈ Matrix.rowStochastic ℝ (Fin n) :=
        Submonoid.pow_mem (Matrix.rowStochastic ℝ (Fin n)) hQ k
      have hnn : ∀ a b, 0 ≤ (Q ^ k) a b := fun a b ↦ Matrix.nonneg_of_mem_rowStochastic hk
      have hle1 : (Q ^ k) v j ≤ 1 := by
        calc
          (Q ^ k) v j ≤ ∑ b : Fin n, (Q ^ k) v b :=
            Finset.single_le_sum (fun b _ ↦ hnn v b) (Finset.mem_univ j)
          _ = 1 := Matrix.sum_row_of_mem_rowStochastic hk v
      simpa using mul_le_mul_of_nonneg_left hle1 (pow_nonneg hα0 k)
  have hsum_out : Summable (fun k : ℕ ↦ α ^ k * ∑ j ∈ Finset.univ \ S_N, (Q ^ k) v j) := by
    simp_rw [Finset.mul_sum]
    exact summable_sum fun j _ ↦ hsum_entry j
  have hzero : (∑ j ∈ Finset.univ \ S_N, (Q ^ 0) v j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hvj : v ≠ j := fun h ↦ (Finset.mem_sdiff.mp hj).2 (h ▸ hv)
    simp [hvj]
  have hshift :
      (∑' k : ℕ, α ^ (k + 1) * ∑ j ∈ Finset.univ \ S_N, (Q ^ (k + 1)) v j) =
        ∑' k : ℕ, α ^ k * ∑ j ∈ Finset.univ \ S_N, (Q ^ k) v j := by
    rw [hsum_out.tsum_eq_zero_add, hzero, mul_zero, zero_add]
  have hswap :
      (1 - α) * ∑' k : ℕ, α ^ k * ∑ j ∈ Finset.univ \ S_N, (Q ^ k) v j =
        ∑ j ∈ Finset.univ \ S_N, pprVec Q (Pi.single v 1) α j := by
    simp_rw [Finset.mul_sum]
    rw [Summable.tsum_finsetSum (fun j _ ↦ hsum_entry j), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (pprVec_single_eq_tsum hQ hα0 hα1 v j).symm
  have hprob : Matrix.IsProbVec (Pi.single v (1 : ℝ)) := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hi : i = v <;> simp [hi]
    · simp [Pi.single_apply]
  have htot : (∑ j ∈ Finset.univ \ S_N, pprVec Q (Pi.single v 1) α j) +
      (∑ j ∈ S_N, pprVec Q (Pi.single v 1) α j) = 1 := by
    rw [Finset.sum_sdiff (Finset.subset_univ S_N)]
    exact sum_pprVec_eq_one hQ hprob hα0 hα1
  rw [hshift, eq_div_iff (sub_ne_zero.mpr hα1.ne'), mul_comm, hswap]
  linarith

/-- **Unconditional multi-step leakage bound**: for `γ = α / ‖Kᵀ‖` with `0 ≤ α < 1` and
`α < ‖Kᵀ‖`, the `γ`-discounted leakage of a preference vector `s` supported on `S_N` is bounded
above by `((1 - γ) / (1 - α)) * (1 - ∑ j ∈ S_N, pprVec (rowNorm Kᵀ) s α j)`. -/
theorem discountedLeakage_le {Ntilde : ℕ} (K : Matrix (Fin Ntilde) (Fin Ntilde) ℂ)
    (hK : ∀ i : Fin Ntilde, 0 < rowSumAbs Kᵀ i) (S_N : Finset (Fin Ntilde))
    (s : Fin Ntilde → ℝ) (hs_nn : ∀ i, 0 ≤ s i) (hs_sum : ∑ i, s i = 1)
    (hs_supp : ∀ i ∉ S_N, s i = 0) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hαr : α < ‖Kᵀ‖) :
    discountedLeakage K S_N s (α / ‖Kᵀ‖) ≤
      ((1 - α / ‖Kᵀ‖) / (1 - α)) * (1 - ∑ j ∈ S_N, pprVec (rowNorm Kᵀ) s α j) := by
  have hγ1 : α / ‖Kᵀ‖ < 1 := (gamma_nonneg_and_lt_one K hα0 hαr).2
  have hP : rowNorm Kᵀ ∈ Matrix.rowStochastic ℝ (Fin Ntilde) := rowNorm_mem_rowStochastic Kᵀ hK
  have h_out_sum : ∀ v : Fin Ntilde,
      Summable (fun k : ℕ ↦ α ^ (k + 1) * ∑ j ∈ Finset.univ \ S_N, (rowNorm Kᵀ ^ (k + 1)) v j) := by
    intro v
    have hgeom : Summable (fun k : ℕ ↦ α ^ (k + 1)) :=
      (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hα0 hα1)
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hgeom
    · exact mul_nonneg (pow_nonneg hα0 _)
        (rowStochastic_pow_out_nonneg_and_le_one hP S_N (k + 1) v).1
    · simpa using mul_le_mul_of_nonneg_left
        (rowStochastic_pow_out_nonneg_and_le_one hP S_N (k + 1) v).2 (pow_nonneg hα0 _)
  have h_summand : ∀ v : Fin Ntilde,
      Summable (fun k : ℕ ↦
        s v * (α ^ (k + 1) * ∑ j ∈ Finset.univ \ S_N, (rowNorm Kᵀ ^ (k + 1)) v j)) :=
    fun v ↦ (h_out_sum v).mul_left (s v)
  have hppr_sum : (∑ j ∈ S_N, pprVec (rowNorm Kᵀ) s α j) =
      ∑ v : Fin Ntilde, s v * ∑ j ∈ S_N, pprVec (rowNorm Kᵀ) (Pi.single v 1) α j := by
    conv_lhs => rw [pprVec_eq_sum_single (rowNorm Kᵀ) s α]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm
  have h_tsum_le :
      (∑' k : ℕ, (α / ‖Kᵀ‖) ^ (k + 1) *
          ∑ j ∈ Finset.univ \ S_N, (s ᵥ* (entryNorm Kᵀ ^ (k + 1))) j) ≤
        (1 - ∑ j ∈ S_N, pprVec (rowNorm Kᵀ) s α j) / (1 - α) := by
    calc
      (∑' k : ℕ, (α / ‖Kᵀ‖) ^ (k + 1) *
          ∑ j ∈ Finset.univ \ S_N, (s ᵥ* (entryNorm Kᵀ ^ (k + 1))) j)
          ≤ ∑' k : ℕ, ∑ v : Fin Ntilde,
              s v * (α ^ (k + 1) * ∑ j ∈ Finset.univ \ S_N, (rowNorm Kᵀ ^ (k + 1)) v j) :=
        Summable.tsum_le_tsum
          (fun k ↦ gamma_leakage_term_le K hK S_N s hs_nn hα0 hαr (k + 1))
          (summable_discountedLeakage K hK S_N s hs_nn hs_sum hs_supp hα0 hα1 hαr)
          (summable_sum fun v _ ↦ h_summand v)
      _ = ∑ v : Fin Ntilde, ∑' k : ℕ,
            s v * (α ^ (k + 1) * ∑ j ∈ Finset.univ \ S_N, (rowNorm Kᵀ ^ (k + 1)) v j) :=
        Summable.tsum_finsetSum fun v _ ↦ h_summand v
      _ = ∑ v : Fin Ntilde,
            s v * ∑' k : ℕ, α ^ (k + 1) * ∑ j ∈ Finset.univ \ S_N, (rowNorm Kᵀ ^ (k + 1)) v j :=
        Finset.sum_congr rfl fun v _ ↦ Summable.tsum_mul_left (s v) (h_out_sum v)
      _ = ∑ v : Fin Ntilde,
            s v * ((1 - ∑ j ∈ S_N, pprVec (rowNorm Kᵀ) (Pi.single v 1) α j) / (1 - α)) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hv : v ∈ S_N
        · rw [single_ppr_out_series_eq hP S_N hα0 hα1 hv]
        · simp [hs_supp v hv]
      _ = ∑ v : Fin Ntilde,
            (s v * (1 - ∑ j ∈ S_N, pprVec (rowNorm Kᵀ) (Pi.single v 1) α j)) / (1 - α) :=
        Finset.sum_congr rfl fun v _ ↦ mul_div_assoc' _ _ _
      _ = (∑ v : Fin Ntilde,
            s v * (1 - ∑ j ∈ S_N, pprVec (rowNorm Kᵀ) (Pi.single v 1) α j)) / (1 - α) :=
        (Finset.sum_div _ _ _).symm
      _ = ((∑ v : Fin Ntilde, s v) -
            ∑ v : Fin Ntilde, s v * ∑ j ∈ S_N, pprVec (rowNorm Kᵀ) (Pi.single v 1) α j) /
          (1 - α) := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      _ = (1 - ∑ j ∈ S_N, pprVec (rowNorm Kᵀ) s α j) / (1 - α) := by
        rw [hs_sum, hppr_sum]
  rw [discountedLeakage_def]
  calc
    (1 - α / ‖Kᵀ‖) *
        (∑' k : ℕ, (α / ‖Kᵀ‖) ^ (k + 1) *
          ∑ j ∈ Finset.univ \ S_N, (s ᵥ* (entryNorm Kᵀ ^ (k + 1))) j)
        ≤ (1 - α / ‖Kᵀ‖) * ((1 - ∑ j ∈ S_N, pprVec (rowNorm Kᵀ) s α j) / (1 - α)) :=
      mul_le_mul_of_nonneg_left h_tsum_le (by linarith)
    _ = ((1 - α / ‖Kᵀ‖) / (1 - α)) * (1 - ∑ j ∈ S_N, pprVec (rowNorm Kᵀ) s α j) := by
      rw [mul_div_assoc', mul_div_right_comm]

end UnconditionalLeakage

end Papers.arxiv_2605_24666
