module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thu Le-Anh, Tuan Phung-Duc,
   "Energy-performance tradeoffs in server farms with batch services and setup times",
   arXiv:2610.04881, https://arxiv.org/abs/2610.04881, DOI:
   https://doi.org/10.1016/j.peva.2025.102468. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thu Le-Anh, Tuan Phung-Duc,
"Energy-performance tradeoffs in server farms with batch services and setup times",
arXiv:2610.04881 (v1), https://arxiv.org/abs/2610.04881 (DOI: 10.1016/j.peva.2025.102468).
Original paper copyright (c) 2026 Thu Le-Anh, Tuan Phung-Duc, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2610_04881/README.md.
-/

public import Papers.arxiv_2610_04881.HomogeneousRate
public import Papers.arxiv_2610_04881.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quasi-Skip-Free Generators, Rate Matrices, and Stationary Distributions for Delayoff and Dynamic

Formalization of the quasi-skip-free (QSF) generator blocks, homogeneous rate-matrix analysis,
boundary equations, global balance, normalization series, and positive rational non-vacuity
witnesses for `M/M/c/SET--BATCH/Delayoff` (Section 4.2, lines 355–436) and
`M/M/c/SET--BATCH/Dynamic` (Section 4.3, Eqs. (7)–(8), lines 437–542) from Thu Le-Anh and
Tuan Phung-Duc, *"Energy-performance tradeoffs in server farms with batch services and setup
times"* (`arXiv:2610.04881v1`), under standard Lean axioms.

## Main declarations

* **Delayoff (Section 4.2)**: `delayoffLevelQ0Low`, `delayoffLevelSetupRate`,
  `delayoffLevelIdleRate`, `delayoffLevelDiagLoss`, `delayoffLevelQ0High`, `delayoffLevelQ0`,
  `mulVec_one_delayoffGeneratorLow`, `mulVec_one_delayoffGeneratorHigh`,
  `delayoffMatrixGeomDist`, `IsDelayoffBoundaryBalance`, `IsDelayoffBoundarySolution`,
  `delayoffMatrixGeomDist_balance_of_ge`, `hasSum_delayoffMatrixGeomDist_total`,
  `hasSum_delayoffMatrixGeomDist_one`, `delayoffMatrixGeomDist_stationary_of_setBatchRateMatrix`,
  `exists_delayoffBoundarySolution_witness`.
* **Dynamic (Section 4.3)**: `dynamicLevelQ0Low`, `dynamicLevelQ0High`, `dynamicLevelQ0`,
  `dynamicLevelQDown`, `dynamicHomQ0`, `dynamicHomQDown`, `mulVec_one_dynamicGeneratorLow`,
  `mulVec_one_dynamicGeneratorHigh`, `mulVec_one_dynamicHomGenerator`, `IsDynamicRateMatrix`,
  `dynamicRateMatrix`, `isDynamicRateMatrix_dynamicRateMatrix`, `dynamicRateMatrix_pos_of_le`,
  `dynamicRateMatrix_nonneg`, `inv_one_sub_dynamicRateMatrix`,
  `realSpectralRadius_dynamicRateMatrix_lt_one`, `hasSum_dynamicRateMatrix_pow`,
  `one_sub_dynamicRateMatrix_inv_nonneg`, `dynamicRateMatrix_le_of_nonneg`, `dynamicHomThreshold`,
  `dynamicMatrixGeomDist`, `IsDynamicBoundaryBalance`, `IsDynamicBoundarySolution`,
  `dynamicMatrixGeomDist_balance_of_ge`, `dynamicMatrixGeomDist_balance_all`,
  `hasSum_dynamicMatrixGeomDist_total`, `hasSum_dynamicMatrixGeomDist_one`,
  `dynamicMatrixGeomDist_stationary_of_dynamicRateMatrix`,
  `exists_dynamicBoundarySolution_witness`.

## Source correspondence

* Section 4.2 (`\label{sec:4.2}`, lines 355–436): Delayoff QSF blocks, homogeneous reduction for
  $i \ge c b$, matrix-geometric ansatz, boundary balance, and normalization condition.
* Section 4.3 (`\label{sec:4.3}`, lines 437–542): Dynamic QSF
  blocks, conservativity, homogeneous reduction for $i \ge b_1 + (c - 1)b_2$, minimal nonnegative
  rate matrix $R$, full boundary balance, global balance, and normalization condition.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04881

open Matrix

/-! ### 1. Shared Summation and Upper-Triangular Helpers -/

private lemma sum_subdiag_fin {c : ℕ} (j : Fin (c + 1)) (a : ℝ) (h0 : j.1 = 0 → a = 0) :
    ∑ k : Fin (c + 1), (if k.1 + 1 = j.1 then a else 0) = a := by
  by_cases hj : 0 < j.1
  · let kP : Fin (c + 1) := ⟨j.1 - 1, by omega⟩
    have hiff : ∀ k : Fin (c + 1), (k.1 + 1 = j.1) ↔ k = kP :=
      fun k ↦ ⟨fun _ ↦ Fin.ext (by dsimp [kP]; omega), fun h ↦ by subst h; dsimp [kP]; omega⟩
    simp_rw [hiff]; simp
  · have hj0 : j.1 = 0 := by omega
    simp [hj0, h0 hj0]
private lemma sum_superdiag_fin {c : ℕ} (j : Fin (c + 1)) (a : ℝ) (hc : j.1 = c → a = 0) :
    ∑ k : Fin (c + 1), (if k.1 = j.1 + 1 then a else 0) = a := by
  by_cases hj : j.1 < c
  · let k1 : Fin (c + 1) := ⟨j.1 + 1, by omega⟩
    have hiff : ∀ k : Fin (c + 1), (k.1 = j.1 + 1) ↔ k = k1 :=
      fun k ↦ ⟨fun h ↦ Fin.ext h, fun h ↦ by subst h; rfl⟩
    simp_rw [hiff]; simp
  · have hjc : j.1 = c := by omega
    have hne : ∀ k : Fin (c + 1), k.1 ≠ j.1 + 1 := fun k ↦ by omega
    simp [hne, hc hjc]
private lemma upperTriangular_mul_diag_apply {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ u v : Fin n, v < u → A u v = 0) (hB : ∀ u v : Fin n, v < u → B u v = 0) (i : Fin n) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hki; rcases lt_or_gt_of_ne hki with h | h <;> [rw [hA i k h, zero_mul];
      rw [hB k i h, mul_zero]]
  · simp
private lemma upperTriangular_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ u v : Fin n, v < u → A u v = 0) (hB : ∀ u v : Fin n, v < u → B u v = 0) :
    ∀ u v : Fin n, v < u → (A * B) u v = 0 := fun u v huv ↦ by
  rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦ by
    by_cases hku : k < u <;> [rw [hA u k hku, zero_mul];
      rw [hB k v (lt_of_lt_of_le huv (not_lt.mp hku)), mul_zero]]
private lemma upperTriangular_pow {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ u v : Fin n, v < u → R u v = 0) (k : ℕ) : ∀ u v : Fin n, v < u → (R ^ k) u v = 0 := by
  induction k with
  | zero => intro u v huv; simp [ne_of_gt huv]
  | succ k ih => rw [pow_succ']; exact upperTriangular_mul hR ih
private lemma upperTriangular_pow_diag_apply {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ u v : Fin n, v < u → R u v = 0) (k : ℕ) (i : Fin n) : (R ^ k) i i = (R i i) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', upperTriangular_mul_diag_apply hR (upperTriangular_pow hR k), ih]
private lemma upperTriangular_pow_congr_on_interval {n : ℕ} {R₁ R₂ : Matrix (Fin n) (Fin n) ℝ}
    (hR₁ : ∀ u v : Fin n, v < u → R₁ u v = 0) (hR₂ : ∀ u v : Fin n, v < u → R₂ u v = 0)
    {i m : Fin n} (hEq : ∀ u v : Fin n, i ≤ u → u ≤ v → v ≤ m → R₁ u v = R₂ u v)
    (k : ℕ) {u v : Fin n} (hiu : i ≤ u) (huv : u ≤ v) (hvm : v ≤ m) :
    (R₁ ^ k) u v = (R₂ ^ k) u v := by
  induction k generalizing u v with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hut : u ≤ t
    · by_cases htv : t ≤ v
      · rw [ih hiu hut (le_trans htv hvm), hEq t v (le_trans hiu hut) htv hvm]
      · rw [hR₁ t v (lt_of_not_ge htv), hR₂ t v (lt_of_not_ge htv), mul_zero, mul_zero]
    · rw [upperTriangular_pow hR₁ k u t (lt_of_not_ge hut),
        upperTriangular_pow hR₂ k u t (lt_of_not_ge hut), zero_mul, zero_mul]
private lemma pow_apply_nonneg {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hNonneg : ∀ u v : Fin n, 0 ≤ R u v) (k : ℕ) (u v : Fin n) : 0 ≤ (R ^ k) u v := by
  induction k generalizing u v with
  | zero => by_cases huv : u = v <;> simp [huv]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hNonneg u m) (ih m v)
private lemma pow_succ_apply_pos_of_pos_diag {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hNonneg : ∀ u v : Fin n, 0 ≤ R u v) (hDiag : ∀ w : Fin n, 0 < R w w)
    (k : ℕ) {u v : Fin n} (huv : 0 < R u v) : 0 < (R ^ (k + 1)) u v := by
  induction k with
  | zero => simpa using huv
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos ih (hDiag v)) <| Finset.single_le_sum
      (fun m _ ↦ mul_nonneg (pow_apply_nonneg hNonneg (k + 1) u m) (hNonneg m v))
      (Finset.mem_univ v)
private lemma vecMul_pow_pos_of_pos_diag {n : ℕ} {v : Fin n → ℝ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hv : ∀ j : Fin n, 0 < v j) (hNonneg : ∀ i j : Fin n, 0 ≤ R i j)
    (hDiag : ∀ j : Fin n, 0 < R j j) (k : ℕ) (j : Fin n) : 0 < vecMul v (R ^ k) j := by
  induction k generalizing j with
  | zero => simpa using hv j
  | succ k ih =>
    rw [pow_succ, ← vecMul_vecMul]; change 0 < ∑ m : Fin n, vecMul v (R ^ k) m * R m j
    exact lt_of_lt_of_le (mul_pos (ih j) (hDiag j)) <| Finset.single_le_sum
      (fun m _ ↦ mul_nonneg (le_of_lt (ih m)) (hNonneg m j)) (Finset.mem_univ j)
private lemma hasSum_matrixGeom_total {n : ℕ} (N : ℕ) (piBound : ℕ → Fin n → ℝ)
    (R U : Matrix (Fin n) (Fin n) ℝ) (hSum : HasSum (fun k : ℕ ↦ R ^ k) U) :
    HasSum (fun i : ℕ ↦ ∑ j : Fin n,
        (if i < N then piBound i else vecMul (piBound N) (R ^ (i - N))) j)
      (((∑ i ∈ Finset.range N, piBound i) + vecMul (piBound N) U) ⬝ᵥ (1 : Fin n → ℝ)) := by
  let f : ℕ → ℝ := fun i ↦
    ∑ j : Fin n, (if i < N then piBound i else vecMul (piBound N) (R ^ (i - N))) j
  have hHead : ∑ i ∈ Finset.range N, f i = (∑ i ∈ Finset.range N, piBound i) ⬝ᵥ 1 := by
    simp only [f, dotProduct, Pi.one_apply, mul_one, Finset.sum_apply]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_range] at hi; simp [hi]
  have hTail : HasSum (fun k : ℕ ↦ f (k + N)) (vecMul (piBound N) U ⬝ᵥ 1) := by
    have hFun : (fun k : ℕ ↦ f (k + N)) =
        fun k : ℕ ↦ ∑ j : Fin n, ∑ u : Fin n, piBound N u * (R ^ k) u j := by
      funext k
      simp only [f, show ¬(k + N < N) by omega, ↓reduceIte, Nat.add_sub_cancel, vecMul, dotProduct]
    rw [hFun, show vecMul (piBound N) U ⬝ᵥ (1 : Fin n → ℝ) =
        ∑ j : Fin n, ∑ u : Fin n, piBound N u * U u j by simp [vecMul, dotProduct]]
    exact hasSum_sum fun j _ ↦ hasSum_sum fun u _ ↦
      (Pi.hasSum.mp (Pi.hasSum.mp hSum u) j).mul_left (piBound N u)
  rw [add_dotProduct, ← hHead]; refine (hasSum_nat_add_iff' N).mp ?_
  change HasSum (fun k ↦ f (k + N))
    (∑ i ∈ Finset.range N, f i + vecMul (piBound N) U ⬝ᵥ 1 - ∑ i ∈ Finset.range N, f i)
  rwa [add_sub_cancel_left]
private lemma setBatchDiagRoot_witness_vals :
    setBatchDiagRoot 1 1 0 1 2 1 = 1 / 2 ∧ setBatchDiagRoot 1 1 1 1 2 1 = 1 / 2 := by
  have hc := Nat.one_pos; have h1 : (0 : ℝ) < 1 := zero_lt_one; have h2 : (0 : ℝ) < 2 := zero_lt_two
  have hstab : (1 : ℝ) < ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * 2 := by norm_num
  exact ⟨Eq.symm <| eq_setBatchDiagRoot_of_mem_Ioo hc hc (by decide) h1 h2 h1 hstab
      ⟨by norm_num, by norm_num⟩ (by rw [setBatchCharPoly_def]; norm_num),
    Eq.symm <| eq_setBatchDiagRoot_of_mem_Ioo hc hc (by decide) h1 h2 h1 hstab
      ⟨by norm_num, by norm_num⟩ (by rw [setBatchCharPoly_def]; norm_num)⟩

/-! ### 2. Section 4.2: `M/M/c/SET--BATCH/Delayoff` QSF Generator and Stationary Distribution -/

/-- Intra-level transition block $Q_0^{(i)}$ for $i < b$ in `M/M/c/SET--BATCH/Delayoff`, with
diagonal entries $-(\lambda + j\beta)$ and subdiagonal entries $j\beta$. -/
def delayoffLevelQ0Low (c : ℕ) (lam beta : ℝ) : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ :=
  Matrix.of fun j k ↦ if k.1 = j.1 then -(lam + (j.1 : ℝ) * beta)
    else if k.1 + 1 = j.1 then (j.1 : ℝ) * beta else 0
theorem delayoffLevelQ0Low_def (c : ℕ) (lam beta : ℝ) :
    delayoffLevelQ0Low c lam beta = Matrix.of fun j k ↦
      if k.1 = j.1 then -(lam + (j.1 : ℝ) * beta)
      else if k.1 + 1 = j.1 then (j.1 : ℝ) * beta else 0 := by rfl
@[simp, grind =]
theorem delayoffLevelQ0Low_apply (c : ℕ) (lam beta : ℝ) (j k : Fin (c + 1)) :
    delayoffLevelQ0Low c lam beta j k = if k.1 = j.1 then -(lam + (j.1 : ℝ) * beta)
      else if k.1 + 1 = j.1 then (j.1 : ℝ) * beta else 0 := by rfl
/-- Every row $j$ of `delayoffLevelQ0Low c lam beta` sums to $-\lambda$. -/
theorem sum_row_delayoffLevelQ0Low (c : ℕ) (lam beta : ℝ) (j : Fin (c + 1)) :
    ∑ k : Fin (c + 1), delayoffLevelQ0Low c lam beta j k = -lam := by
  have hsplit : ∀ k : Fin (c + 1), delayoffLevelQ0Low c lam beta j k =
      (if k = j then -(lam + (j.1 : ℝ) * beta) else 0) +
        (if k.1 + 1 = j.1 then (j.1 : ℝ) * beta else 0) := fun k ↦ by
    rw [delayoffLevelQ0Low_apply]; by_cases hkj : k = j
    · subst hkj; simp
    · have hval : k.1 ≠ j.1 := fun h ↦ hkj (Fin.ext h); simp [hkj, hval]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [show ∑ k : Fin (c + 1), (if k = j then -(lam + (j.1 : ℝ) * beta) else 0) =
        -(lam + (j.1 : ℝ) * beta) by simp,
    sum_subdiag_fin j ((j.1 : ℝ) * beta) (fun h ↦ by simp [h])]; ring
/-- Row-sum conservativity for levels $i < b$ in `M/M/c/SET--BATCH/Delayoff`:
$(Q_0^{(i)} + Q_1)\mathbf{e} = \mathbf{0}$. -/
theorem mulVec_one_delayoffGeneratorLow (c : ℕ) (lam beta : ℝ) :
    (delayoffLevelQ0Low c lam beta + setBatchHomQ1 c lam) *ᵥ (1 : Fin (c + 1) → ℝ) = 0 := by
  ext j; simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Pi.one_apply, mul_one,
    Pi.zero_apply, Finset.sum_add_distrib]
  have h1 : ∑ k : Fin (c + 1), setBatchHomQ1 c lam j k = lam := by simp [setBatchHomQ1_apply]
  rw [sum_row_delayoffLevelQ0Low, h1]; ring
/-- Setup transition rate $m_j^{(i)} = \min(\max(\lfloor i / b \rfloor - j, 0), c - j)\alpha$
in state $(j, i)$ ($i \ge b$) of `M/M/c/SET--BATCH/Delayoff`. -/
def delayoffLevelSetupRate (c b : ℕ) (alpha : ℝ) (i : ℕ) (j : Fin (c + 1)) : ℝ :=
  ((min (i / b - j.1) (c - j.1) : ℕ) : ℝ) * alpha
theorem delayoffLevelSetupRate_def (c b : ℕ) (alpha : ℝ) (i : ℕ) (j : Fin (c + 1)) :
    delayoffLevelSetupRate c b alpha i j = ((min (i / b - j.1) (c - j.1) : ℕ) : ℝ) * alpha := by
  rfl
/-- Idle-turnoff transition rate $n_j^{(i)} = \max(j - \lfloor i / b \rfloor, 0)\beta$ in state
$(j, i)$ ($i \ge b$) of `M/M/c/SET--BATCH/Delayoff`. -/
def delayoffLevelIdleRate (c b : ℕ) (beta : ℝ) (i : ℕ) (j : Fin (c + 1)) : ℝ :=
  (delayoffIdleServers b j.1 i : ℝ) * beta
theorem delayoffLevelIdleRate_def (c b : ℕ) (beta : ℝ) (i : ℕ) (j : Fin (c + 1)) :
    delayoffLevelIdleRate c b beta i j = (delayoffIdleServers b j.1 i : ℝ) * beta := by rfl
/-- Diagonal total exit rate $q_j^{(i)} = \lambda + j\mu + m_j^{(i)} + n_j^{(i)}$ in state
$(j, i)$ ($i \ge b$) of `M/M/c/SET--BATCH/Delayoff`. -/
def delayoffLevelDiagLoss (c b : ℕ) (lam mu alpha beta : ℝ) (i : ℕ) (j : Fin (c + 1)) : ℝ :=
  lam + (j.1 : ℝ) * mu + delayoffLevelSetupRate c b alpha i j +
    delayoffLevelIdleRate c b beta i j
theorem delayoffLevelDiagLoss_def (c b : ℕ) (lam mu alpha beta : ℝ) (i : ℕ) (j : Fin (c + 1)) :
    delayoffLevelDiagLoss c b lam mu alpha beta i j =
      lam + (j.1 : ℝ) * mu + delayoffLevelSetupRate c b alpha i j +
        delayoffLevelIdleRate c b beta i j := by rfl
/-- Intra-level tridiagonal transition block $Q_0^{(i)}$ for $i \ge b$ in
`M/M/c/SET--BATCH/Delayoff`. -/
def delayoffLevelQ0High (c b : ℕ) (lam mu alpha beta : ℝ) (i : ℕ) :
    Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ :=
  Matrix.of fun j k ↦ if k.1 = j.1 then -delayoffLevelDiagLoss c b lam mu alpha beta i j
    else if k.1 = j.1 + 1 then delayoffLevelSetupRate c b alpha i j
    else if k.1 + 1 = j.1 then delayoffLevelIdleRate c b beta i j else 0
theorem delayoffLevelQ0High_def (c b : ℕ) (lam mu alpha beta : ℝ) (i : ℕ) :
    delayoffLevelQ0High c b lam mu alpha beta i = Matrix.of fun j k ↦
      if k.1 = j.1 then -delayoffLevelDiagLoss c b lam mu alpha beta i j
      else if k.1 = j.1 + 1 then delayoffLevelSetupRate c b alpha i j
      else if k.1 + 1 = j.1 then delayoffLevelIdleRate c b beta i j else 0 := by rfl
@[simp, grind =]
theorem delayoffLevelQ0High_apply (c b : ℕ) (lam mu alpha beta : ℝ) (i : ℕ) (j k : Fin (c + 1)) :
    delayoffLevelQ0High c b lam mu alpha beta i j k =
      if k.1 = j.1 then -delayoffLevelDiagLoss c b lam mu alpha beta i j
      else if k.1 = j.1 + 1 then delayoffLevelSetupRate c b alpha i j
      else if k.1 + 1 = j.1 then delayoffLevelIdleRate c b beta i j else 0 := by rfl
/-- Full level-$i$ intra-level block $Q_0^{(i)}$ for `M/M/c/SET--BATCH/Delayoff` across all
queue lengths $i \in \mathbb{N}$. -/
def delayoffLevelQ0 (c b : ℕ) (lam mu alpha beta : ℝ) (i : ℕ) :
    Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ :=
  if i < b then delayoffLevelQ0Low c lam beta else delayoffLevelQ0High c b lam mu alpha beta i
theorem delayoffLevelQ0_def (c b : ℕ) (lam mu alpha beta : ℝ) (i : ℕ) :
    delayoffLevelQ0 c b lam mu alpha beta i =
      if i < b then delayoffLevelQ0Low c lam beta
      else delayoffLevelQ0High c b lam mu alpha beta i := by rfl
/-- In the homogeneous regime $i \ge c b$ ($b > 0$), `delayoffLevelQ0High` reduces to
`setBatchHomQ0 c lam mu alpha`. -/
theorem delayoffLevelQ0High_eq_setBatchHomQ0_of_ge {c b i : ℕ}
    (hb : 0 < b) (hi : c * b ≤ i) (lam mu alpha beta : ℝ) :
    delayoffLevelQ0High c b lam mu alpha beta i = setBatchHomQ0 c lam mu alpha := by
  have hc_div : c ≤ i / b := (Nat.le_div_iff_mul_le hb).mpr hi
  ext j k
  have hmin : min (i / b - j.1) (c - j.1) = c - j.1 :=
    Nat.min_eq_right (Nat.sub_le_sub_right hc_div j.1)
  have hidle : delayoffIdleServers b j.1 i = 0 := by
    rw [delayoffIdleServers_def, Nat.sub_eq_zero_iff_le]
    exact le_trans (Nat.le_of_lt_succ j.2) hc_div
  simp only [delayoffLevelQ0High_apply, setBatchHomQ0_apply, delayoffLevelDiagLoss_def,
    delayoffLevelSetupRate_def, delayoffLevelIdleRate_def, setBatchHomDiagLoss_def, hmin, hidle,
    Nat.cast_zero, zero_mul, add_zero]
  split_ifs <;> rfl
/-- In the homogeneous regime $i \ge c b$ ($c, b > 0$), `delayoffLevelQ0` equals
`setBatchHomQ0 c lam mu alpha`. -/
theorem delayoffLevelQ0_eq_setBatchHomQ0_of_ge {c b i : ℕ}
    (hc : 0 < c) (hb : 0 < b) (hi : c * b ≤ i) (lam mu alpha beta : ℝ) :
    delayoffLevelQ0 c b lam mu alpha beta i = setBatchHomQ0 c lam mu alpha := by
  have hnot_lt : ¬(i < b) := by
    have hbc : b ≤ c * b := by simpa using Nat.mul_le_mul_right b hc
    omega
  rw [delayoffLevelQ0_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_lt),
    delayoffLevelQ0High_eq_setBatchHomQ0_of_ge hb hi]
/-- Every row $j$ of `delayoffLevelQ0High c b lam mu alpha beta i` sums to $-(\lambda + j\mu)$. -/
theorem sum_row_delayoffLevelQ0High (c b : ℕ) (lam mu alpha beta : ℝ) (i : ℕ) (j : Fin (c + 1)) :
    ∑ k : Fin (c + 1), delayoffLevelQ0High c b lam mu alpha beta i j k =
      -(lam + (j.1 : ℝ) * mu) := by
  have hsplit : ∀ k : Fin (c + 1), delayoffLevelQ0High c b lam mu alpha beta i j k =
      (if k = j then -delayoffLevelDiagLoss c b lam mu alpha beta i j else 0) +
        (if k.1 = j.1 + 1 then delayoffLevelSetupRate c b alpha i j else 0) +
        (if k.1 + 1 = j.1 then delayoffLevelIdleRate c b beta i j else 0) := fun k ↦ by
    rw [delayoffLevelQ0High_apply]; by_cases hkj : k = j
    · subst hkj; simp
    · have hval : k.1 ≠ j.1 := fun h ↦ hkj (Fin.ext h)
      by_cases hsup : k.1 = j.1 + 1
      · have hsub : j.1 + 1 + 1 ≠ j.1 := by omega
        simp [hkj, hsup, hsub]
      · simp [hkj, hval, hsup]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hdiag : ∑ k : Fin (c + 1),
      (if k = j then -delayoffLevelDiagLoss c b lam mu alpha beta i j else 0) =
      -delayoffLevelDiagLoss c b lam mu alpha beta i j := by simp
  rw [hdiag, sum_superdiag_fin j _ (fun h ↦ by simp [delayoffLevelSetupRate_def, h]),
    sum_subdiag_fin j _ (fun h ↦ by simp [delayoffLevelIdleRate_def, delayoffIdleServers_def, h]),
    delayoffLevelDiagLoss_def]; ring
/-- Row-sum conservativity for levels $i \ge b$ in `M/M/c/SET--BATCH/Delayoff`:
$(Q_{-b} + Q_0^{(i)} + Q_1)\mathbf{e} = \mathbf{0}$. -/
theorem mulVec_one_delayoffGeneratorHigh (c b : ℕ) (lam mu alpha beta : ℝ) (i : ℕ) :
    (setBatchHomQDown c mu + delayoffLevelQ0High c b lam mu alpha beta i +
      setBatchHomQ1 c lam) *ᵥ (1 : Fin (c + 1) → ℝ) = 0 := by
  ext j; simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Pi.one_apply, mul_one,
    Pi.zero_apply, Finset.sum_add_distrib]
  have h1 : ∑ k : Fin (c + 1), setBatchHomQDown c mu j k = (j.1 : ℝ) * mu := by
    simp [setBatchHomQDown_apply]
  have h2 : ∑ k : Fin (c + 1), setBatchHomQ1 c lam j k = lam := by simp [setBatchHomQ1_apply]
  rw [h1, sum_row_delayoffLevelQ0High, h2]; ring
/-- Matrix-geometric stationary distribution ansatz for `M/M/c/SET--BATCH/Delayoff`:
$\boldsymbol{\pi}_i = \boldsymbol{\pi}_{cb} R^{i - cb}$ for all $i \ge cb$. -/
def delayoffMatrixGeomDist (c b : ℕ) (piBound : ℕ → Fin (c + 1) → ℝ)
    (R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) (i : ℕ) : Fin (c + 1) → ℝ :=
  if i < c * b then piBound i else vecMul (piBound (c * b)) (R ^ (i - c * b))
theorem delayoffMatrixGeomDist_def (c b : ℕ) (piBound : ℕ → Fin (c + 1) → ℝ)
    (R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) (i : ℕ) :
    delayoffMatrixGeomDist c b piBound R i =
      if i < c * b then piBound i else vecMul (piBound (c * b)) (R ^ (i - c * b)) := by rfl
@[simp]
theorem delayoffMatrixGeomDist_of_lt {c b i : ℕ} (hi : i < c * b)
    (piBound : ℕ → Fin (c + 1) → ℝ) (R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) :
    delayoffMatrixGeomDist c b piBound R i = piBound i := by simp [delayoffMatrixGeomDist_def, hi]
@[simp]
theorem delayoffMatrixGeomDist_of_ge {c b i : ℕ} (hi : c * b ≤ i)
    (piBound : ℕ → Fin (c + 1) → ℝ) (R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) :
    delayoffMatrixGeomDist c b piBound R i = vecMul (piBound (c * b)) (R ^ (i - c * b)) := by
  have hnot : ¬(i < c * b) := not_lt.mpr hi; simp [delayoffMatrixGeomDist_def, hnot]
theorem delayoffMatrixGeomDist_threshold (c b : ℕ) (piBound : ℕ → Fin (c + 1) → ℝ)
    (R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) :
    delayoffMatrixGeomDist c b piBound R (c * b) = piBound (c * b) := by simp
/-- Boundary balance equations for $\boldsymbol{\pi}_0, \ldots, \boldsymbol{\pi}_{cb}$ in
`M/M/c/SET--BATCH/Delayoff`. -/
def IsDelayoffBoundaryBalance (c b : ℕ) (lam mu alpha beta : ℝ)
    (piBound : ℕ → Fin (c + 1) → ℝ) (R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) : Prop :=
  let pi := delayoffMatrixGeomDist c b piBound R
  vecMul (pi 0) (delayoffLevelQ0 c b lam mu alpha beta 0) +
      vecMul (pi b) (setBatchHomQDown c mu) = 0 ∧
    (∀ i : ℕ, 1 ≤ i → i < c * b →
      vecMul (pi (i - 1)) (setBatchHomQ1 c lam) +
        vecMul (pi i) (delayoffLevelQ0 c b lam mu alpha beta i) +
        vecMul (pi (i + b)) (setBatchHomQDown c mu) = 0) ∧
    vecMul (pi (c * b - 1)) (setBatchHomQ1 c lam) +
      vecMul (piBound (c * b))
        (delayoffLevelQ0 c b lam mu alpha beta (c * b) + R ^ b * setBatchHomQDown c mu) = 0
@[simp, grind =]
theorem isDelayoffBoundaryBalance_iff (c b : ℕ) (lam mu alpha beta : ℝ)
    (piBound : ℕ → Fin (c + 1) → ℝ) (R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) :
    IsDelayoffBoundaryBalance c b lam mu alpha beta piBound R ↔
      let pi := delayoffMatrixGeomDist c b piBound R
      vecMul (pi 0) (delayoffLevelQ0 c b lam mu alpha beta 0) +
          vecMul (pi b) (setBatchHomQDown c mu) = 0 ∧
        (∀ i : ℕ, 1 ≤ i → i < c * b →
          vecMul (pi (i - 1)) (setBatchHomQ1 c lam) +
            vecMul (pi i) (delayoffLevelQ0 c b lam mu alpha beta i) +
            vecMul (pi (i + b)) (setBatchHomQDown c mu) = 0) ∧
        vecMul (pi (c * b - 1)) (setBatchHomQ1 c lam) +
          vecMul (piBound (c * b)) (delayoffLevelQ0 c b lam mu alpha beta (c * b) +
            R ^ b * setBatchHomQDown c mu) = 0 := Iff.rfl
/-- Full boundary solution (boundary balance equations together with the normalization condition)
for $\boldsymbol{\pi}_0, \ldots, \boldsymbol{\pi}_{cb}$ in `M/M/c/SET--BATCH/Delayoff`. -/
def IsDelayoffBoundarySolution (c b : ℕ) (lam mu alpha beta : ℝ)
    (piBound : ℕ → Fin (c + 1) → ℝ) (R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) : Prop :=
  IsDelayoffBoundaryBalance c b lam mu alpha beta piBound R ∧
    ((∑ i ∈ Finset.range (c * b), piBound i) +
      vecMul (piBound (c * b)) (1 - R)⁻¹) ⬝ᵥ (1 : Fin (c + 1) → ℝ) = 1
@[simp, grind =]
theorem isDelayoffBoundarySolution_iff (c b : ℕ) (lam mu alpha beta : ℝ)
    (piBound : ℕ → Fin (c + 1) → ℝ) (R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) :
    IsDelayoffBoundarySolution c b lam mu alpha beta piBound R ↔
      IsDelayoffBoundaryBalance c b lam mu alpha beta piBound R ∧
        ((∑ i ∈ Finset.range (c * b), piBound i) +
          vecMul (piBound (c * b)) (1 - R)⁻¹) ⬝ᵥ (1 : Fin (c + 1) → ℝ) = 1 := Iff.rfl
/-- Global balance theorem for `M/M/c/SET--BATCH/Delayoff`: if $R$ solves
$Q_1 + R Q_0 + R^{b+1} Q_{-b} = O$ and the boundary subvectors satisfy
`IsDelayoffBoundaryBalance`, then $\boldsymbol{\pi} Q = \mathbf{0}$ holds at every level
$i \ge 0$. -/
theorem delayoffMatrixGeomDist_balance_of_ge {c b : ℕ} {lam mu alpha beta : ℝ}
    {piBound : ℕ → Fin (c + 1) → ℝ} {R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ}
    (hc : 0 < c) (hb : 0 < b) (hRate : IsSetBatchRateMatrix c b lam mu alpha R)
    (hBound : IsDelayoffBoundaryBalance c b lam mu alpha beta piBound R) :
    let pi := delayoffMatrixGeomDist c b piBound R
    vecMul (pi 0) (delayoffLevelQ0 c b lam mu alpha beta 0) +
        vecMul (pi b) (setBatchHomQDown c mu) = 0 ∧
      ∀ i : ℕ, 1 ≤ i →
        vecMul (pi (i - 1)) (setBatchHomQ1 c lam) +
          vecMul (pi i) (delayoffLevelQ0 c b lam mu alpha beta i) +
          vecMul (pi (i + b)) (setBatchHomQDown c mu) = 0 := by
  intro pi; refine ⟨hBound.1, fun i hi1 ↦ ?_⟩
  rcases lt_trichotomy i (c * b) with hlt | rfl | hgt
  · exact hBound.2.1 i hi1 hlt
  · have hpi_cb : pi (c * b) = piBound (c * b) := delayoffMatrixGeomDist_threshold c b piBound R
    have hpi_cbb : pi (c * b + b) = vecMul (piBound (c * b)) (R ^ b) := by
      change delayoffMatrixGeomDist c b piBound R (c * b + b) = _
      rw [delayoffMatrixGeomDist_of_ge (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    rw [hpi_cb, hpi_cbb, vecMul_vecMul, add_assoc, ← vecMul_add]; exact hBound.2.2
  · let k := i - c * b - 1
    have hpi_prev : pi (i - 1) = vecMul (piBound (c * b)) (R ^ k) := by
      change delayoffMatrixGeomDist c b piBound R (i - 1) = _
      rw [show i - 1 = c * b + k by omega, delayoffMatrixGeomDist_of_ge (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
    have hpi_cur : pi i = vecMul (piBound (c * b)) (R ^ (k + 1)) := by
      change delayoffMatrixGeomDist c b piBound R i = _
      rw [show i = c * b + (k + 1) by omega, delayoffMatrixGeomDist_of_ge (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
    have hpi_next : pi (i + b) = vecMul (piBound (c * b)) (R ^ (k + (b + 1))) := by
      change delayoffMatrixGeomDist c b piBound R (i + b) = _
      rw [show i + b = c * b + (k + (b + 1)) by omega,
        delayoffMatrixGeomDist_of_ge (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    rw [hpi_prev, hpi_cur, hpi_next,
      delayoffLevelQ0_eq_setBatchHomQ0_of_ge hc hb (le_of_lt hgt) lam mu alpha beta,
      pow_add R k 1, pow_one, pow_add R k (b + 1), vecMul_vecMul, vecMul_vecMul, vecMul_vecMul,
      Matrix.mul_assoc (R ^ k) R, Matrix.mul_assoc (R ^ k) (R ^ (b + 1)), ← vecMul_add,
      ← vecMul_add, ← Matrix.mul_add, ← Matrix.mul_add, (isSetBatchRateMatrix_iff ..).mp hRate,
      Matrix.mul_zero, vecMul_zero]
/-- Total mass series for the matrix-geometric ansatz in `M/M/c/SET--BATCH/Delayoff`: whenever
$\mathrm{sp}(R) < 1$ and $(I - R)(I - R)^{-1} = I$, the level probabilities sum to
$(\sum_{i=0}^{cb - 1} \boldsymbol{\pi}_i + \boldsymbol{\pi}_{cb}(I - R)^{-1})\mathbf{e}$. -/
theorem hasSum_delayoffMatrixGeomDist_total {c b : ℕ}
    {piBound : ℕ → Fin (c + 1) → ℝ} {R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ}
    (hRad : R.realSpectralRadius < 1) (hInv : (1 - R) * (1 - R)⁻¹ = 1) :
    HasSum (fun i : ℕ ↦ ∑ j : Fin (c + 1), delayoffMatrixGeomDist c b piBound R i j)
      (((∑ i ∈ Finset.range (c * b), piBound i) +
        vecMul (piBound (c * b)) (1 - R)⁻¹) ⬝ᵥ (1 : Fin (c + 1) → ℝ)) := by
  simpa [delayoffMatrixGeomDist_def] using
    hasSum_matrixGeom_total (c * b) piBound R (1 - R)⁻¹
      (Matrix.hasSum_pow_of_realSpectralRadius_lt_one hRad hInv)
/-- Normalization theorem for `M/M/c/SET--BATCH/Delayoff`: under `IsDelayoffBoundarySolution`,
$\mathrm{sp}(R) < 1$, and $(I - R)(I - R)^{-1} = I$, the level probabilities sum to $1$. -/
theorem hasSum_delayoffMatrixGeomDist_one {c b : ℕ} {lam mu alpha beta : ℝ}
    {piBound : ℕ → Fin (c + 1) → ℝ} {R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ}
    (hRad : R.realSpectralRadius < 1) (hInv : (1 - R) * (1 - R)⁻¹ = 1)
    (hSol : IsDelayoffBoundarySolution c b lam mu alpha beta piBound R) :
    HasSum (fun i : ℕ ↦ ∑ j : Fin (c + 1), delayoffMatrixGeomDist c b piBound R i j) 1 := by
  simpa [hSol.2] using
    hasSum_delayoffMatrixGeomDist_total (c := c) (b := b) (piBound := piBound) hRad hInv
/-- Stationary balance and normalization theorem for `M/M/c/SET--BATCH/Delayoff` instantiated
with the canonical rate matrix `setBatchRateMatrix c b lam mu alpha`. -/
theorem delayoffMatrixGeomDist_stationary_of_setBatchRateMatrix {c b : ℕ}
    {lam mu alpha beta : ℝ} {piBound : ℕ → Fin (c + 1) → ℝ}
    (hc : 0 < c) (hb : 0 < b) (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b : ℝ) * mu)
    (hSol : IsDelayoffBoundarySolution c b lam mu alpha beta piBound
      (setBatchRateMatrix c b lam mu alpha)) :
    let R := setBatchRateMatrix c b lam mu alpha
    let pi := delayoffMatrixGeomDist c b piBound R
    (vecMul (pi 0) (delayoffLevelQ0 c b lam mu alpha beta 0) +
        vecMul (pi b) (setBatchHomQDown c mu) = 0 ∧
      ∀ i : ℕ, 1 ≤ i →
        vecMul (pi (i - 1)) (setBatchHomQ1 c lam) +
          vecMul (pi i) (delayoffLevelQ0 c b lam mu alpha beta i) +
          vecMul (pi (i + b)) (setBatchHomQDown c mu) = 0) ∧
      HasSum (fun i : ℕ ↦ ∑ j : Fin (c + 1), pi i j) 1 := by
  refine ⟨delayoffMatrixGeomDist_balance_of_ge hc hb
    (isSetBatchRateMatrix_setBatchRateMatrix hc hb hlam hmu halpha hstab) hSol.1, ?_⟩
  have hInv : (1 - setBatchRateMatrix c b lam mu alpha) *
      (1 - setBatchRateMatrix c b lam mu alpha)⁻¹ = 1 := by
    rw [inv_one_sub_setBatchRateMatrix hc hb hlam hmu halpha hstab]
    exact one_sub_mul_upperTriOneSubInv (blockTriangular_setBatchRateMatrix c b lam mu alpha)
      fun i ↦ by rw [setBatchRateMatrix_diag_apply]
                 exact setBatchDiagRoot_lt_one hc hb (Nat.le_of_lt_succ i.2) hlam hmu halpha hstab
  exact hasSum_delayoffMatrixGeomDist_one
    (realSpectralRadius_setBatchRateMatrix_lt_one hc hb hlam hmu halpha hstab) hInv hSol
/-- Non-vacuity witness for `IsDelayoffBoundarySolution` on the stable two-phase system
$c = 1, b = 1, \lambda = 1, \mu = 2, \alpha = 1, \beta = 1$, with
$R = \begin{pmatrix} 1/2 & 1/2 \\ 0 & 1/2 \end{pmatrix}$,
$\boldsymbol{\pi}_0 = (1/6, 1/6)$, $\boldsymbol{\pi}_1 = (1/12, 1/6)$, and strict positivity
across all states. -/
theorem exists_delayoffBoundarySolution_witness :
    ∃ piBound : ℕ → Fin 2 → ℝ,
      IsDelayoffBoundarySolution 1 1 1 2 1 1 piBound (setBatchRateMatrix 1 1 1 2 1) ∧
        ∀ i : ℕ, ∀ j : Fin 2,
          0 < delayoffMatrixGeomDist 1 1 piBound (setBatchRateMatrix 1 1 1 2 1) i j := by
  have hc := Nat.one_pos; have h1 : (0 : ℝ) < 1 := zero_lt_one; have h2 : (0 : ℝ) < 2 := zero_lt_two
  have hstab : (1 : ℝ) < ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * 2 := by norm_num
  set R := setBatchRateMatrix 1 1 1 2 1
  have hr00 : R 0 0 = 1 / 2 := (setBatchRateMatrix_diag_apply 1 1 1 2 1 0).trans
    setBatchDiagRoot_witness_vals.1
  have hr11 : R 1 1 = 1 / 2 := (setBatchRateMatrix_diag_apply 1 1 1 2 1 1).trans
    setBatchDiagRoot_witness_vals.2
  have hr10 : R 1 0 = 0 := blockTriangular_setBatchRateMatrix 1 1 1 2 1 (by decide)
  have hr01 : R 0 1 = 1 / 2 := by
    rw [show R 0 1 = _ from setBatchRateMatrix_offDiag_apply 1 1 1 2 1 (i := (0 : Fin 2))
        (j := (1 : Fin 2)) (by decide),
      show (⟨(1 : Fin 2).1 - 1, by omega⟩ : Fin 2) = 0 from rfl,
      setBatchIntermediatePathSum_eq_zero_of_succ (blockTriangular_setBatchRateMatrix 1 1 1 2 1)
        1 (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide),
      setBatchOffDiagDenom_def, Finset.sum_range_succ, Finset.sum_range_one,
      show setBatchRateMatrix 1 1 1 2 1 0 0 = 1 / 2 from hr00,
      show setBatchRateMatrix 1 1 1 2 1 1 1 = 1 / 2 from hr11]
    norm_num
  have hInvEq : (1 - R)⁻¹ = !![(2 : ℝ), 2; 0, 2] := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hr00, hr01, hr10, hr11] <;> norm_num
  let piBound : ℕ → Fin 2 → ℝ := fun i ↦ if i = 0 then ![1 / 6, 1 / 6] else ![1 / 12, 1 / 6]
  refine ⟨piBound, ⟨⟨?_, fun _ hi1 hlt ↦ by omega, ?_⟩, ?_⟩, fun i j ↦ ?_⟩
  · ext j
    rw [delayoffMatrixGeomDist_of_lt (by decide), delayoffMatrixGeomDist_threshold,
      show delayoffLevelQ0 1 1 1 2 1 1 0 = delayoffLevelQ0Low 1 1 1 by simp [delayoffLevelQ0_def]]
    fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two, piBound, delayoffLevelQ0Low_apply,
      setBatchHomQDown_apply]; norm_num
  · ext j
    rw [show 1 * 1 - 1 = 0 from rfl, delayoffMatrixGeomDist_of_lt (by decide),
      delayoffLevelQ0_eq_setBatchHomQ0_of_ge hc hc le_rfl 1 2 1 1, pow_one]
    fin_cases j <;> simp [vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, piBound,
      setBatchHomQ1_apply, setBatchHomQ0_apply, setBatchHomDiagLoss_def, setBatchHomQDown_apply,
      hr01, hr11] <;> norm_num
  · rw [show 1 * 1 = 1 from rfl, Finset.sum_range_one, hInvEq]
    simp [dotProduct, Fin.sum_univ_two, piBound]; norm_num
  · rcases i with _ | k
    · rw [delayoffMatrixGeomDist_of_lt (by decide)]; fin_cases j <;> simp [piBound]
    · rw [delayoffMatrixGeomDist_of_ge (by omega)]
      exact vecMul_pow_pos_of_pos_diag (fun w ↦ by fin_cases w <;> simp [piBound])
        (setBatchRateMatrix_nonneg hc hc h1 h2 h1 hstab)
        (fun _ ↦ setBatchRateMatrix_pos_of_le hc hc h1 h2 h1 hstab le_rfl) _ j

/-! ### 3. Section 4.3: `M/M/c/SET--BATCH/Dynamic` QSF Generator Blocks -/

/-- Intra-level transition block $Q_0^{(i)}$ for $i < b_1$ in `M/M/c/SET--BATCH/Dynamic`. -/
def dynamicLevelQ0Low (c : ℕ) (lam mu : ℝ) : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ :=
  delayoffLevelQ0Low c lam mu
theorem dynamicLevelQ0Low_def (c : ℕ) (lam mu : ℝ) :
    dynamicLevelQ0Low c lam mu = delayoffLevelQ0Low c lam mu := by rfl
/-- Row-sum conservativity for levels $i < b_1$ in `M/M/c/SET--BATCH/Dynamic`:
$(Q_0^{(i)} + Q_1)\mathbf{e} = \mathbf{0}$. -/
theorem mulVec_one_dynamicGeneratorLow (c : ℕ) (lam mu : ℝ) :
    (dynamicLevelQ0Low c lam mu + setBatchHomQ1 c lam) *ᵥ (1 : Fin (c + 1) → ℝ) = 0 :=
  mulVec_one_delayoffGeneratorLow c lam mu
/-- Intra-level diagonal transition block $Q_0^{(i)}$ for $i \ge b_1$ in
`M/M/c/SET--BATCH/Dynamic`. -/
def dynamicLevelQ0High (c b₁ b₂ : ℕ) (lam mu alpha : ℝ) (i : ℕ) :
    Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ :=
  Matrix.diagonal fun j : Fin (c + 1) ↦
    -(lam + (j.1 : ℝ) * mu + (dynamicSetupServers c b₁ b₂ j.1 i : ℝ) * alpha)
theorem dynamicLevelQ0High_def (c b₁ b₂ : ℕ) (lam mu alpha : ℝ) (i : ℕ) :
    dynamicLevelQ0High c b₁ b₂ lam mu alpha i = Matrix.diagonal fun j : Fin (c + 1) ↦
      -(lam + (j.1 : ℝ) * mu + (dynamicSetupServers c b₁ b₂ j.1 i : ℝ) * alpha) := by rfl
@[simp, grind =]
theorem dynamicLevelQ0High_apply (c b₁ b₂ : ℕ) (lam mu alpha : ℝ) (i : ℕ) (j k : Fin (c + 1)) :
    dynamicLevelQ0High c b₁ b₂ lam mu alpha i j k =
      if j = k then -(lam + (j.1 : ℝ) * mu + (dynamicSetupServers c b₁ b₂ j.1 i : ℝ) * alpha)
      else 0 := by simp [dynamicLevelQ0High_def, Matrix.diagonal_apply]
/-- Full level-$i$ intra-level block $Q_0^{(i)}$ for `M/M/c/SET--BATCH/Dynamic` across all queue
lengths $i \in \mathbb{N}$. -/
def dynamicLevelQ0 (c b₁ b₂ : ℕ) (lam mu alpha : ℝ) (i : ℕ) :
    Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ :=
  if i < b₁ then dynamicLevelQ0Low c lam mu else dynamicLevelQ0High c b₁ b₂ lam mu alpha i
theorem dynamicLevelQ0_def (c b₁ b₂ : ℕ) (lam mu alpha : ℝ) (i : ℕ) :
    dynamicLevelQ0 c b₁ b₂ lam mu alpha i =
      if i < b₁ then dynamicLevelQ0Low c lam mu
      else dynamicLevelQ0High c b₁ b₂ lam mu alpha i := by rfl
/-- Downward batch-initiation transition block ($Q_{-i}^{(i)}$ for $b_1 \le i < b_2$ and
$Q_{-b_2}^{(i)}$ for $i \ge b_2$) in `M/M/c/SET--BATCH/Dynamic`. -/
def dynamicLevelQDown (c b₁ b₂ : ℕ) (mu alpha : ℝ) (i : ℕ) :
    Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ :=
  Matrix.of fun j k ↦ if k.1 = j.1 then (j.1 : ℝ) * mu
    else if k.1 = j.1 + 1 then (dynamicSetupServers c b₁ b₂ j.1 i : ℝ) * alpha else 0
theorem dynamicLevelQDown_def (c b₁ b₂ : ℕ) (mu alpha : ℝ) (i : ℕ) :
    dynamicLevelQDown c b₁ b₂ mu alpha i = Matrix.of fun j k ↦ if k.1 = j.1 then (j.1 : ℝ) * mu
      else if k.1 = j.1 + 1 then (dynamicSetupServers c b₁ b₂ j.1 i : ℝ) * alpha else 0 := by rfl
@[simp, grind =]
theorem dynamicLevelQDown_apply (c b₁ b₂ : ℕ) (mu alpha : ℝ) (i : ℕ) (j k : Fin (c + 1)) :
    dynamicLevelQDown c b₁ b₂ mu alpha i j k = if k.1 = j.1 then (j.1 : ℝ) * mu
      else if k.1 = j.1 + 1 then (dynamicSetupServers c b₁ b₂ j.1 i : ℝ) * alpha else 0 := by rfl
/-- Row-sum conservativity for all levels $i \in \mathbb{N}$ in `M/M/c/SET--BATCH/Dynamic`:
$(Q_1 + Q_0^{(i)} + Q_{\mathrm{down}}^{(i)})\mathbf{e} = \mathbf{0}$. -/
theorem mulVec_one_dynamicGeneratorHigh (c b₁ b₂ : ℕ) (lam mu alpha : ℝ) (i : ℕ) :
    (setBatchHomQ1 c lam + dynamicLevelQ0High c b₁ b₂ lam mu alpha i +
      dynamicLevelQDown c b₁ b₂ mu alpha i) *ᵥ (1 : Fin (c + 1) → ℝ) = 0 := by
  ext j; simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Pi.one_apply, mul_one,
    Pi.zero_apply, Finset.sum_add_distrib]
  have h1 : ∑ k : Fin (c + 1), setBatchHomQ1 c lam j k = lam := by simp [setBatchHomQ1_apply]
  have h0 : ∑ k : Fin (c + 1), dynamicLevelQ0High c b₁ b₂ lam mu alpha i j k =
      -(lam + (j.1 : ℝ) * mu + (dynamicSetupServers c b₁ b₂ j.1 i : ℝ) * alpha) := by
    simp [dynamicLevelQ0High_apply]
  have hsplit : ∀ k : Fin (c + 1), dynamicLevelQDown c b₁ b₂ mu alpha i j k =
      (if k = j then (j.1 : ℝ) * mu else 0) +
        (if k.1 = j.1 + 1 then (dynamicSetupServers c b₁ b₂ j.1 i : ℝ) * alpha else 0) :=
    fun k ↦ by
      rw [dynamicLevelQDown_apply]; by_cases hkj : k = j
      · subst hkj; simp
      · have hval : k.1 ≠ j.1 := fun h ↦ hkj (Fin.ext h); simp [hkj, hval]
  have hd : ∑ k : Fin (c + 1), dynamicLevelQDown c b₁ b₂ mu alpha i j k =
      (j.1 : ℝ) * mu + (dynamicSetupServers c b₁ b₂ j.1 i : ℝ) * alpha := by
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [show ∑ k : Fin (c + 1), (if k = j then (j.1 : ℝ) * mu else 0) = (j.1 : ℝ) * mu by simp,
      sum_superdiag_fin j _ (fun h ↦ by simp [h, dynamicSetupServers_self])]
  rw [h1, h0, hd]; ring
/-- Homogeneous intra-level diagonal block $Q_0$ for $i \ge b_1 + (c - 1)b_2$ in
`M/M/c/SET--BATCH/Dynamic`. -/
def dynamicHomQ0 (c : ℕ) (lam mu alpha : ℝ) : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ :=
  Matrix.diagonal fun j : Fin (c + 1) ↦ -setBatchHomDiagLoss c lam mu alpha j
theorem dynamicHomQ0_def (c : ℕ) (lam mu alpha : ℝ) :
    dynamicHomQ0 c lam mu alpha =
      Matrix.diagonal fun j : Fin (c + 1) ↦ -setBatchHomDiagLoss c lam mu alpha j := by rfl
@[simp, grind =]
theorem dynamicHomQ0_apply (c : ℕ) (lam mu alpha : ℝ) (j k : Fin (c + 1)) :
    dynamicHomQ0 c lam mu alpha j k =
      if j = k then -setBatchHomDiagLoss c lam mu alpha j else 0 := by
  simp [dynamicHomQ0_def, Matrix.diagonal_apply]
/-- Homogeneous downward block $Q_{-b_2}$ for $i \ge b_1 + (c - 1)b_2$ in
`M/M/c/SET--BATCH/Dynamic`. -/
def dynamicHomQDown (c : ℕ) (mu alpha : ℝ) : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ :=
  Matrix.of fun j k ↦ if k.1 = j.1 then (j.1 : ℝ) * mu
    else if k.1 = j.1 + 1 then ((c - j.1 : ℕ) : ℝ) * alpha else 0
theorem dynamicHomQDown_def (c : ℕ) (mu alpha : ℝ) :
    dynamicHomQDown c mu alpha = Matrix.of fun j k ↦ if k.1 = j.1 then (j.1 : ℝ) * mu
      else if k.1 = j.1 + 1 then ((c - j.1 : ℕ) : ℝ) * alpha else 0 := by rfl
@[simp, grind =]
theorem dynamicHomQDown_apply (c : ℕ) (mu alpha : ℝ) (j k : Fin (c + 1)) :
    dynamicHomQDown c mu alpha j k = if k.1 = j.1 then (j.1 : ℝ) * mu
      else if k.1 = j.1 + 1 then ((c - j.1 : ℕ) : ℝ) * alpha else 0 := by rfl
/-- The homogeneous downward block `dynamicHomQDown c mu alpha` is upper-triangular. -/
theorem blockTriangular_dynamicHomQDown (c : ℕ) (mu alpha : ℝ) :
    (dynamicHomQDown c mu alpha).BlockTriangular id := fun j k hkj ↦ by
  have hlt : k.1 < j.1 := hkj
  have h1 : k.1 ≠ j.1 := Nat.ne_of_lt hlt; have h2 : k.1 ≠ j.1 + 1 := by omega
  simp [h1, h2]
/-- Above the homogeneous threshold $i \ge b_1 + (c - 1)b_2$, `dynamicLevelQ0` reduces to
`dynamicHomQ0`. -/
theorem dynamicLevelQ0_eq_dynamicHomQ0_of_ge {c b₁ b₂ i : ℕ}
    (hc : 0 < c) (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂) (hi : b₁ + (c - 1) * b₂ ≤ i)
    (lam mu alpha : ℝ) :
    dynamicLevelQ0 c b₁ b₂ lam mu alpha i = dynamicHomQ0 c lam mu alpha := by
  have hnot_lt : ¬(i < b₁) := by omega
  rw [dynamicLevelQ0_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_lt),
    dynamicLevelQ0High_def, dynamicHomQ0_def]
  ext j k; by_cases hjk : j = k
  · subst hjk; rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
      dynamicSetupServers_eq_sub_of_ge_threshold hc hb₁ hb (Nat.le_of_lt_succ j.2) hi,
      setBatchHomDiagLoss_def]
  · simp [Matrix.diagonal_apply_ne _ hjk]
/-- Above the homogeneous threshold $i \ge b_1 + (c - 1)b_2$, `dynamicLevelQDown` reduces to
`dynamicHomQDown`. -/
theorem dynamicLevelQDown_eq_dynamicHomQDown_of_ge {c b₁ b₂ i : ℕ}
    (hc : 0 < c) (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂) (hi : b₁ + (c - 1) * b₂ ≤ i) (mu alpha : ℝ) :
    dynamicLevelQDown c b₁ b₂ mu alpha i = dynamicHomQDown c mu alpha := by
  ext j k; simp only [dynamicLevelQDown_apply, dynamicHomQDown_apply,
    dynamicSetupServers_eq_sub_of_ge_threshold hc hb₁ hb (Nat.le_of_lt_succ j.2) hi]
/-- The sum of the intra-level and downward homogeneous blocks in `M/M/c/SET--BATCH/Dynamic`
coincides with the sum in `M/M/c/SET--BATCH`. -/
theorem dynamicHomQ0_add_dynamicHomQDown_eq (c : ℕ) (lam mu alpha : ℝ) :
    dynamicHomQ0 c lam mu alpha + dynamicHomQDown c mu alpha =
      setBatchHomQ0 c lam mu alpha + setBatchHomQDown c mu := by
  ext j k; simp only [Matrix.add_apply, dynamicHomQ0_apply, dynamicHomQDown_apply,
    setBatchHomQ0_apply, setBatchHomQDown_apply]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hval : k.1 ≠ j.1 := fun h ↦ hjk (Fin.ext h.symm); simp [hjk, hval]
/-- Row-sum conservativity of the homogeneous generator blocks in `M/M/c/SET--BATCH/Dynamic`:
$(Q_1 + Q_0 + Q_{-b_2})\mathbf{e} = \mathbf{0}$. -/
theorem mulVec_one_dynamicHomGenerator (c : ℕ) (lam mu alpha : ℝ) :
    (setBatchHomQ1 c lam + dynamicHomQ0 c lam mu alpha + dynamicHomQDown c mu alpha) *ᵥ
      (1 : Fin (c + 1) → ℝ) = 0 := by
  rw [add_assoc, dynamicHomQ0_add_dynamicHomQDown_eq, ← add_assoc]
  exact mulVec_one_setBatchHomGenerator c lam mu alpha

/-! ### 4. Dynamic Rate Matrix Construction, Spectral Radius, and Minimality -/

/-- Homogeneous rate-matrix equation $Q_1 + R Q_0 + R^{b_2+1} Q_{-b_2} = O$ for
`M/M/c/SET--BATCH/Dynamic`. -/
def IsDynamicRateMatrix (c b₂ : ℕ) (lam mu alpha : ℝ)
    (R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) : Prop :=
  setBatchHomQ1 c lam + R * dynamicHomQ0 c lam mu alpha +
    R ^ (b₂ + 1) * dynamicHomQDown c mu alpha = 0
@[simp, grind =]
theorem isDynamicRateMatrix_iff (c b₂ : ℕ) (lam mu alpha : ℝ)
    (R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) :
    IsDynamicRateMatrix c b₂ lam mu alpha R ↔
      setBatchHomQ1 c lam + R * dynamicHomQ0 c lam mu alpha +
        R ^ (b₂ + 1) * dynamicHomQDown c mu alpha = 0 := Iff.rfl
/-- For any upper-triangular matrix $R$, the $(i, i)$ diagonal entry of
$Q_1 + R Q_0 + R^{b_2+1} Q_{-b_2}$ equals `setBatchCharPoly c b₂ i.1 lam mu alpha (R i i)`. -/
theorem dynamicRateEq_diag_apply_of_upperTriangular {c b₂ : ℕ} {lam mu alpha : ℝ}
    {R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ}
    (hR : ∀ j k : Fin (c + 1), k < j → R j k = 0) (i : Fin (c + 1)) :
    (setBatchHomQ1 c lam + R * dynamicHomQ0 c lam mu alpha +
      R ^ (b₂ + 1) * dynamicHomQDown c mu alpha) i i =
      setBatchCharPoly c b₂ i.1 lam mu alpha (R i i) := by
  simp only [Matrix.add_apply]
  have hQ0 : (R * dynamicHomQ0 c lam mu alpha) i i =
      R i i * (-setBatchHomDiagLoss c lam mu alpha i) := by
    rw [dynamicHomQ0_def, Matrix.mul_diagonal]
  have hQd : (R ^ (b₂ + 1) * dynamicHomQDown c mu alpha) i i =
      (R i i) ^ (b₂ + 1) * ((i.1 : ℝ) * mu) := by
    rw [upperTriangular_mul_diag_apply (upperTriangular_pow hR (b₂ + 1))
        (blockTriangular_dynamicHomQDown c mu alpha),
      upperTriangular_pow_diag_apply hR (b₂ + 1) i]; simp [dynamicHomQDown_apply]
  rw [setBatchHomQ1_apply_self, hQ0, hQd, setBatchHomDiagLoss_def, setBatchCharPoly_def]; ring
private lemma mul_dynamicHomQDown_apply_of_pos {c : ℕ} {mu alpha : ℝ}
    (M : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) (i j : Fin (c + 1)) (hj : 0 < j.1) :
    (M * dynamicHomQDown c mu alpha) i j =
      ((c - j.1 + 1 : ℕ) : ℝ) * alpha * M i ⟨j.1 - 1, by omega⟩ + (j.1 : ℝ) * mu * M i j := by
  rw [Matrix.mul_apply]
  have hsplit : ∀ k : Fin (c + 1), dynamicHomQDown c mu alpha k j =
      (if j = k then (k.1 : ℝ) * mu else 0) +
        (if j.1 = k.1 + 1 then ((c - k.1 : ℕ) : ℝ) * alpha else 0) := fun k ↦ by
    rw [dynamicHomQDown_apply]; by_cases hjk : j = k
    · subst hjk; simp
    · have hval : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h); simp [hjk, hval]
  simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
  let jP : Fin (c + 1) := ⟨j.1 - 1, by omega⟩
  have hiff : ∀ k : Fin (c + 1), (j.1 = k.1 + 1) ↔ k = jP :=
    fun k ↦ ⟨fun _ ↦ Fin.ext (by dsimp [jP]; omega), fun h ↦ by subst h; dsimp [jP]; omega⟩
  have hsub : c - jP.1 = c - j.1 + 1 := by dsimp [jP]; have := Nat.le_of_lt_succ j.2; omega
  simp_rw [hiff]; simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_ite_eq', hsub]; ring
/-- Off-diagonal entry expansion ($i < j$) of $Q_1 + R Q_0 + R^{b_2+1} Q_{-b_2}$ for
`M/M/c/SET--BATCH/Dynamic`. -/
theorem dynamicRateEq_offDiag_apply {c b₂ : ℕ} {lam mu alpha : ℝ}
    (R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) {i j : Fin (c + 1)} (hij : i < j) :
    (setBatchHomQ1 c lam + R * dynamicHomQ0 c lam mu alpha +
      R ^ (b₂ + 1) * dynamicHomQDown c mu alpha) i j =
      ((c - j.1 + 1 : ℕ) : ℝ) * alpha * (R ^ (b₂ + 1)) i ⟨j.1 - 1, by omega⟩ +
        (j.1 : ℝ) * mu * setBatchIntermediatePathSum c R b₂ i j -
        setBatchOffDiagDenom c b₂ lam mu alpha (R i i) (R j j) j.1 * R i j := by
  simp only [Matrix.add_apply]
  have hQ0 : (R * dynamicHomQ0 c lam mu alpha) i j =
      R i j * (-setBatchHomDiagLoss c lam mu alpha j) := by
    rw [dynamicHomQ0_def, Matrix.mul_diagonal]
  rw [setBatchHomQ1_apply_of_ne (ne_of_lt hij), hQ0,
    mul_dynamicHomQDown_apply_of_pos (R ^ (b₂ + 1)) i j (lt_of_le_of_lt (Nat.zero_le i.1) hij),
    setBatchIntermediatePathSum_def, setBatchOffDiagDenom_def, setBatchHomDiagLoss_def]; ring
private lemma offDiag_apply_of_isDynamicRateMatrix {c b₂ : ℕ} {lam mu alpha : ℝ}
    {R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ} (hRate : IsDynamicRateMatrix c b₂ lam mu alpha R)
    {i j : Fin (c + 1)} (hij : i < j)
    (hDen : setBatchOffDiagDenom c b₂ lam mu alpha (R i i) (R j j) j.1 ≠ 0) :
    R i j = (((c - j.1 + 1 : ℕ) : ℝ) * alpha * (R ^ (b₂ + 1)) i ⟨j.1 - 1, by omega⟩ +
        (j.1 : ℝ) * mu * setBatchIntermediatePathSum c R b₂ i j) /
        setBatchOffDiagDenom c b₂ lam mu alpha (R i i) (R j j) j.1 := by
  have hEq : (setBatchHomQ1 c lam + R * dynamicHomQ0 c lam mu alpha +
      R ^ (b₂ + 1) * dynamicHomQDown c mu alpha) i j = 0 := by
    rw [(isDynamicRateMatrix_iff ..).mp hRate, Matrix.zero_apply]
  rw [dynamicRateEq_offDiag_apply R hij] at hEq; rw [eq_div_iff hDen]; linarith
/-- Step-$d$ diagonal-band recursion constructing the upper-triangular rate matrix $R$ of
`M/M/c/SET--BATCH/Dynamic` superdiagonal by superdiagonal from `setBatchDiagRoot c b₂`. -/
noncomputable def dynamicRateMatrixStep (c b₂ : ℕ) (lam mu alpha : ℝ) :
    ℕ → Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ
  | 0 => Matrix.diagonal fun i : Fin (c + 1) ↦ setBatchDiagRoot c b₂ i.1 lam mu alpha
  | d + 1 =>
      let Rd := dynamicRateMatrixStep c b₂ lam mu alpha d
      Matrix.of fun i j : Fin (c + 1) ↦
        if h : j.1 = i.1 + (d + 1) then
          (((c - j.1 + 1 : ℕ) : ℝ) * alpha * (Rd ^ (b₂ + 1)) i ⟨j.1 - 1, by omega⟩ +
            (j.1 : ℝ) * mu * setBatchIntermediatePathSum c Rd b₂ i j) /
            setBatchOffDiagDenom c b₂ lam mu alpha (Rd i i) (Rd j j) j.1
        else Rd i j
/-- Constructive upper-triangular homogeneous rate matrix $R$ on `Fin (c + 1)` for
`M/M/c/SET--BATCH/Dynamic`. -/
noncomputable def dynamicRateMatrix (c b₂ : ℕ) (lam mu alpha : ℝ) :
    Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ := dynamicRateMatrixStep c b₂ lam mu alpha c
theorem dynamicRateMatrix_def (c b₂ : ℕ) (lam mu alpha : ℝ) :
    dynamicRateMatrix c b₂ lam mu alpha = dynamicRateMatrixStep c b₂ lam mu alpha c := by rfl
private lemma dynamicRateMatrixStep_upperTriangular (c b₂ : ℕ) (lam mu alpha : ℝ) (d : ℕ) :
    ∀ u v : Fin (c + 1), v < u → dynamicRateMatrixStep c b₂ lam mu alpha d u v = 0 := by
  induction d with
  | zero => intro u v huv; simp [dynamicRateMatrixStep, ne_of_gt huv]
  | succ d ih =>
    intro u v huv; have hne : v.1 ≠ u.1 + (d + 1) := by have : v.1 < u.1 := huv; omega
    simp [dynamicRateMatrixStep, hne, ih u v huv]
/-- The constructive rate matrix `dynamicRateMatrix c b₂ lam mu alpha` is upper-triangular. -/
theorem blockTriangular_dynamicRateMatrix (c b₂ : ℕ) (lam mu alpha : ℝ) :
    (dynamicRateMatrix c b₂ lam mu alpha).BlockTriangular id :=
  dynamicRateMatrixStep_upperTriangular c b₂ lam mu alpha c
private lemma dynamicRateMatrixStep_eq_of_le (c b₂ : ℕ) (lam mu alpha : ℝ)
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {u v : Fin (c + 1)} (huv : v.1 - u.1 ≤ d₁) :
    dynamicRateMatrixStep c b₂ lam mu alpha d₂ u v =
      dynamicRateMatrixStep c b₂ lam mu alpha d₁ u v := by
  induction d₂ with
  | zero => rw [Nat.eq_zero_of_le_zero hd]
  | succ d ih =>
    rcases Nat.of_le_succ hd with hle | rfl
    · have hne : v.1 ≠ u.1 + (d + 1) := by omega
      simp [dynamicRateMatrixStep, hne, ih hle]
    · rfl
/-- The $(i, i)$ diagonal entry of `dynamicRateMatrix c b₂ lam mu alpha` is
`setBatchDiagRoot c b₂ i.1 lam mu alpha`. -/
@[simp, grind =]
theorem dynamicRateMatrix_diag_apply (c b₂ : ℕ) (lam mu alpha : ℝ) (i : Fin (c + 1)) :
    dynamicRateMatrix c b₂ lam mu alpha i i = setBatchDiagRoot c b₂ i.1 lam mu alpha := by
  rw [dynamicRateMatrix_def,
    dynamicRateMatrixStep_eq_of_le c b₂ lam mu alpha (Nat.zero_le c) (by omega)]
  simp [dynamicRateMatrixStep]
private lemma dynamicOffDiagDenom_pos {c b₂ : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb₂ : 0 < b₂) (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b₂ : ℝ) * mu) {i j : Fin (c + 1)} (hij : i < j) :
    0 < setBatchOffDiagDenom c b₂ lam mu alpha (setBatchDiagRoot c b₂ i.1 lam mu alpha)
      (setBatchDiagRoot c b₂ j.1 lam mu alpha) j.1 :=
  setBatchOffDiagDenom_pos (by have : i.1 < j.1 := hij; omega) hb₂ hmu (le_of_lt halpha)
    (le_of_lt (setBatchDiagRoot_pos hc hb₂ (Nat.le_of_lt_succ i.2) hlam hmu halpha hstab))
    (setBatchDiagRoot_lt_one hc hb₂ (Nat.le_of_lt_succ i.2) hlam hmu halpha hstab)
    (le_of_lt (setBatchDiagRoot_pos hc hb₂ (Nat.le_of_lt_succ j.2) hlam hmu halpha hstab))
    (setBatchDiagRoot_lt_one hc hb₂ (Nat.le_of_lt_succ j.2) hlam hmu halpha hstab)
    (setBatchCharPoly_setBatchDiagRoot hc hb₂ (Nat.le_of_lt_succ j.2) hlam hmu halpha hstab)
/-- For every $i < j$, the $(i, j)$ entry of `dynamicRateMatrix c b₂ lam mu alpha` satisfies the
off-diagonal recursion of $Q_1 + R Q_0 + R^{b_2+1} Q_{-b_2} = O$. -/
theorem dynamicRateMatrix_offDiag_apply (c b₂ : ℕ) (lam mu alpha : ℝ)
    {i j : Fin (c + 1)} (hij : i < j) :
    dynamicRateMatrix c b₂ lam mu alpha i j =
      (((c - j.1 + 1 : ℕ) : ℝ) * alpha *
          ((dynamicRateMatrix c b₂ lam mu alpha) ^ (b₂ + 1)) i ⟨j.1 - 1, by omega⟩ +
        (j.1 : ℝ) * mu *
          setBatchIntermediatePathSum c (dynamicRateMatrix c b₂ lam mu alpha) b₂ i j) /
        setBatchOffDiagDenom c b₂ lam mu alpha (dynamicRateMatrix c b₂ lam mu alpha i i)
          (dynamicRateMatrix c b₂ lam mu alpha j j) j.1 := by
  let d := j.1 - i.1 - 1; have hij_val : i.1 < j.1 := hij
  have hdc : d + 1 ≤ c := by have := Nat.le_of_lt_succ j.2; omega
  have hjd : j.1 = i.1 + (d + 1) := by omega
  rw [show dynamicRateMatrix c b₂ lam mu alpha i j =
      dynamicRateMatrixStep c b₂ lam mu alpha (d + 1) i j from
    dynamicRateMatrixStep_eq_of_le c b₂ lam mu alpha hdc (by omega)]
  simp only [dynamicRateMatrixStep, Matrix.of_apply, eq_true hjd, ↓reduceDIte]
  have hAg : ∀ u v : Fin (c + 1), i ≤ u → u ≤ v → v ≤ j → (u, v) ≠ (i, j) →
      dynamicRateMatrixStep c b₂ lam mu alpha d u v = dynamicRateMatrix c b₂ lam mu alpha u v :=
    fun u v hiu _ hvj hne ↦ by
      have hdiff : v.1 - u.1 ≤ d := by
        have h1 : i.1 ≤ u.1 := hiu; have h2 : v.1 ≤ j.1 := hvj
        have : ¬(u.1 = i.1 ∧ v.1 = j.1) := fun ⟨hu, hv⟩ ↦ hne (Prod.ext (Fin.ext hu) (Fin.ext hv))
        omega
      rw [dynamicRateMatrix_def]
      exact (dynamicRateMatrixStep_eq_of_le c b₂ lam mu alpha (Nat.le_of_succ_le hdc) hdiff).symm
  rw [upperTriangular_pow_congr_on_interval
      (dynamicRateMatrixStep_upperTriangular c b₂ lam mu alpha d)
      (blockTriangular_dynamicRateMatrix c b₂ lam mu alpha)
      (fun u v hiu huv hvP ↦ hAg u v hiu huv (le_trans hvP (by change j.1 - 1 ≤ j.1; omega))
        fun hEq ↦ by
          have : v.1 = j.1 := congrArg Fin.val (Prod.mk.inj hEq).2
          have : v.1 ≤ j.1 - 1 := hvP; omega)
      (b₂ + 1) le_rfl (by change i.1 ≤ j.1 - 1; omega) le_rfl,
    hAg i i le_rfl le_rfl (le_of_lt hij) (fun h ↦ ne_of_lt hij (Prod.mk.inj h).2),
    hAg j j (le_of_lt hij) le_rfl le_rfl (fun h ↦ ne_of_gt hij (Prod.mk.inj h).1),
    setBatchIntermediatePathSum_congr (dynamicRateMatrixStep_upperTriangular c b₂ lam mu alpha d)
      (blockTriangular_dynamicRateMatrix c b₂ lam mu alpha) b₂ hij hAg]
/-- Under the dynamic stability condition $\lambda < c b_2 \mu$ ($c, b_2 \ge 1, \lambda, \mu,
\alpha > 0$), `dynamicRateMatrix c b₂ lam mu alpha` solves
$Q_1 + R Q_0 + R^{b_2+1} Q_{-b_2} = O$. -/
theorem isDynamicRateMatrix_dynamicRateMatrix {c b₂ : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb₂ : 0 < b₂) (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b₂ : ℝ) * mu) :
    IsDynamicRateMatrix c b₂ lam mu alpha (dynamicRateMatrix c b₂ lam mu alpha) := by
  have hTri := blockTriangular_dynamicRateMatrix c b₂ lam mu alpha
  rw [isDynamicRateMatrix_iff]; ext i j; rw [Matrix.zero_apply]
  rcases lt_trichotomy j i with hji | rfl | hij
  · simp only [Matrix.add_apply]
    have hQ0_tri : ∀ u v : Fin (c + 1), v < u → dynamicHomQ0 c lam mu alpha u v = 0 :=
      fun u v huv ↦ by simp [dynamicHomQ0_apply, ne_of_gt huv]
    rw [setBatchHomQ1_apply_of_ne (ne_of_gt hji), upperTriangular_mul hTri hQ0_tri i j hji,
      upperTriangular_mul (upperTriangular_pow hTri (b₂ + 1))
        (blockTriangular_dynamicHomQDown c mu alpha) i j hji, add_zero, add_zero]
  · rw [dynamicRateEq_diag_apply_of_upperTriangular hTri j, dynamicRateMatrix_diag_apply,
      setBatchCharPoly_setBatchDiagRoot hc hb₂ (Nat.le_of_lt_succ j.2) hlam hmu halpha hstab]
  · have hDen : setBatchOffDiagDenom c b₂ lam mu alpha (dynamicRateMatrix c b₂ lam mu alpha i i)
        (dynamicRateMatrix c b₂ lam mu alpha j j) j.1 ≠ 0 := by
      rw [dynamicRateMatrix_diag_apply, dynamicRateMatrix_diag_apply]
      exact ne_of_gt (dynamicOffDiagDenom_pos hc hb₂ hlam hmu halpha hstab hij)
    rw [dynamicRateEq_offDiag_apply (dynamicRateMatrix c b₂ lam mu alpha) hij,
      dynamicRateMatrix_offDiag_apply c b₂ lam mu alpha hij, mul_div_cancel₀ _ hDen, sub_self]
/-- Under the dynamic stability hypotheses, every entry of `dynamicRateMatrix` on or above the
diagonal ($i \le j$) is strictly positive. -/
theorem dynamicRateMatrix_pos_of_le {c b₂ : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb₂ : 0 < b₂) (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b₂ : ℝ) * mu) {i j : Fin (c + 1)} (hij : i ≤ j) :
    0 < dynamicRateMatrix c b₂ lam mu alpha i j := by
  let S := dynamicRateMatrixStep c b₂ lam mu alpha
  have hStep : ∀ d, d ≤ c →
      (∀ u v, 0 ≤ S d u v) ∧ (∀ u v, u ≤ v → v.1 - u.1 ≤ d → 0 < S d u v) := fun d ↦ by
    induction d with
    | zero =>
      intro _; refine ⟨fun u v ↦ ?_, fun u v huv hdiff ↦ ?_⟩
      · by_cases h : u = v
        · subst h; simp only [S, dynamicRateMatrixStep, Matrix.diagonal_apply_eq]
          exact le_of_lt (setBatchDiagRoot_pos hc hb₂ (Nat.le_of_lt_succ u.2) hlam hmu halpha hstab)
        · simp [S, dynamicRateMatrixStep, Matrix.diagonal_apply_ne _ h]
      · have h : u = v := Fin.ext (by have : u.1 ≤ v.1 := huv; omega); subst h
        simp only [S, dynamicRateMatrixStep, Matrix.diagonal_apply_eq]
        exact setBatchDiagRoot_pos hc hb₂ (Nat.le_of_lt_succ u.2) hlam hmu halpha hstab
    | succ d ih =>
      intro hdc; obtain ⟨hNN, hPosD⟩ := ih (Nat.le_of_succ_le hdc)
      have hPos : ∀ u v : Fin (c + 1), v.1 = u.1 + (d + 1) → 0 < S (d + 1) u v := fun u v huv ↦ by
        simp only [S, dynamicRateMatrixStep, Matrix.of_apply, eq_true huv, ↓reduceDIte]
        have hlt : u < v := by change u.1 < v.1; omega
        have hA : 0 < ((c - v.1 + 1 : ℕ) : ℝ) * alpha *
            ((S d) ^ (b₂ + 1)) u ⟨v.1 - 1, by omega⟩ :=
          mul_pos (mul_pos (Nat.cast_pos.mpr (by have := Nat.le_of_lt_succ v.2; omega)) halpha)
            (pow_succ_apply_pos_of_pos_diag hNN (fun w ↦ hPosD w w le_rfl (by omega)) b₂
              (hPosD u ⟨v.1 - 1, by omega⟩ (by change u.1 ≤ v.1 - 1; omega) (by dsimp; omega)))
        have hP : 0 ≤ (v.1 : ℝ) * mu * setBatchIntermediatePathSum c (S d) b₂ u v :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hmu))
            (setBatchIntermediatePathSum_nonneg
              (dynamicRateMatrixStep_upperTriangular c b₂ lam mu alpha d) hNN b₂ hlt)
        have hdg : ∀ w : Fin (c + 1), dynamicRateMatrixStep c b₂ lam mu alpha d w w =
            setBatchDiagRoot c b₂ w.1 lam mu alpha := fun w ↦ by
          rw [dynamicRateMatrixStep_eq_of_le c b₂ lam mu alpha (Nat.zero_le d) (by omega)]
          simp [dynamicRateMatrixStep]
        rw [hdg u, hdg v]
        exact div_pos (by linarith) (dynamicOffDiagDenom_pos hc hb₂ hlam hmu halpha hstab hlt)
      refine ⟨fun u v ↦ ?_, fun u v huv hdiff ↦ ?_⟩ <;> by_cases h : v.1 = u.1 + (d + 1)
      · exact le_of_lt (hPos u v h)
      · simp only [S, dynamicRateMatrixStep, Matrix.of_apply, eq_false h, ↓reduceDIte]
        exact hNN u v
      · exact hPos u v h
      · simp only [S, dynamicRateMatrixStep, Matrix.of_apply, eq_false h, ↓reduceDIte]
        exact hPosD u v huv (by have : u.1 ≤ v.1 := huv; omega)
  exact (hStep c le_rfl).2 i j hij (by have := Nat.le_of_lt_succ j.2; omega)
/-- Under the dynamic stability hypotheses, every entry of `dynamicRateMatrix` is nonnegative. -/
theorem dynamicRateMatrix_nonneg {c b₂ : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb₂ : 0 < b₂) (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b₂ : ℝ) * mu) (i j : Fin (c + 1)) :
    0 ≤ dynamicRateMatrix c b₂ lam mu alpha i j := by
  by_cases hij : i ≤ j
  · exact le_of_lt (dynamicRateMatrix_pos_of_le hc hb₂ hlam hmu halpha hstab hij)
  · rw [blockTriangular_dynamicRateMatrix c b₂ lam mu alpha (lt_of_not_ge hij)]
private lemma dynamicRateMatrix_diag_lt_one {c b₂ : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb₂ : 0 < b₂) (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b₂ : ℝ) * mu) (i : Fin (c + 1)) :
    dynamicRateMatrix c b₂ lam mu alpha i i < 1 := by
  rw [dynamicRateMatrix_diag_apply]
  exact setBatchDiagRoot_lt_one hc hb₂ (Nat.le_of_lt_succ i.2) hlam hmu halpha hstab
private lemma dynamicRateMatrix_one_sub_inv_spec {c b₂ : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb₂ : 0 < b₂) (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b₂ : ℝ) * mu) :
    (1 - dynamicRateMatrix c b₂ lam mu alpha) *
        upperTriOneSubInv (dynamicRateMatrix c b₂ lam mu alpha) = 1 ∧
      ∀ i j, 0 ≤ upperTriOneSubInv (dynamicRateMatrix c b₂ lam mu alpha) i j :=
  ⟨one_sub_mul_upperTriOneSubInv (blockTriangular_dynamicRateMatrix c b₂ lam mu alpha)
      (dynamicRateMatrix_diag_lt_one hc hb₂ hlam hmu halpha hstab),
    upperTriOneSubInv_nonneg (dynamicRateMatrix_nonneg hc hb₂ hlam hmu halpha hstab)
      (dynamicRateMatrix_diag_lt_one hc hb₂ hlam hmu halpha hstab)⟩
/-- Under the dynamic stability hypotheses, $(I - R)^{-1} = \mathrm{upperTriOneSubInv}(R)$ for
`dynamicRateMatrix`. -/
theorem inv_one_sub_dynamicRateMatrix {c b₂ : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb₂ : 0 < b₂) (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b₂ : ℝ) * mu) :
    (1 - dynamicRateMatrix c b₂ lam mu alpha)⁻¹ =
      upperTriOneSubInv (dynamicRateMatrix c b₂ lam mu alpha) :=
  Matrix.inv_eq_right_inv (dynamicRateMatrix_one_sub_inv_spec hc hb₂ hlam hmu halpha hstab).1
/-- Under the dynamic stability hypotheses, the real spectral radius of `dynamicRateMatrix` is
strictly less than $1$. -/
theorem realSpectralRadius_dynamicRateMatrix_lt_one {c b₂ : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb₂ : 0 < b₂) (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b₂ : ℝ) * mu) :
    (dynamicRateMatrix c b₂ lam mu alpha).realSpectralRadius < 1 :=
  let h := dynamicRateMatrix_one_sub_inv_spec hc hb₂ hlam hmu halpha hstab
  Matrix.realSpectralRadius_lt_one_of_one_sub_mul_eq_one_of_nonneg
    (dynamicRateMatrix_nonneg hc hb₂ hlam hmu halpha hstab) h.1 h.2
/-- Under the dynamic stability hypotheses, $\sum_{k=0}^\infty R^k = (I - R)^{-1}$ for
`dynamicRateMatrix`. -/
theorem hasSum_dynamicRateMatrix_pow {c b₂ : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb₂ : 0 < b₂) (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b₂ : ℝ) * mu) :
    HasSum (fun k : ℕ ↦ (dynamicRateMatrix c b₂ lam mu alpha) ^ k)
      (1 - dynamicRateMatrix c b₂ lam mu alpha)⁻¹ := by
  have h := dynamicRateMatrix_one_sub_inv_spec hc hb₂ hlam hmu halpha hstab
  rw [inv_one_sub_dynamicRateMatrix hc hb₂ hlam hmu halpha hstab]
  exact Matrix.hasSum_pow_of_one_sub_mul_eq_one_of_nonneg
    (dynamicRateMatrix_nonneg hc hb₂ hlam hmu halpha hstab) h.1 h.2
/-- Under the dynamic stability hypotheses, every entry of $(I - R)^{-1}$ for `dynamicRateMatrix`
is nonnegative. -/
theorem one_sub_dynamicRateMatrix_inv_nonneg {c b₂ : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb₂ : 0 < b₂) (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b₂ : ℝ) * mu) (i j : Fin (c + 1)) :
    0 ≤ (1 - dynamicRateMatrix c b₂ lam mu alpha)⁻¹ i j := by
  rw [inv_one_sub_dynamicRateMatrix hc hb₂ hlam hmu halpha hstab]
  exact (dynamicRateMatrix_one_sub_inv_spec hc hb₂ hlam hmu halpha hstab).2 i j
private lemma matrix_mul_le_mul_of_nonneg {n : ℕ} {A A' B B' : Matrix (Fin n) (Fin n) ℝ}
    (hA0 : ∀ i j, 0 ≤ A i j) (hB0 : ∀ i j, 0 ≤ B' i j) (hA : ∀ i j, A i j ≤ A' i j)
    (hB : ∀ i j, B i j ≤ B' i j) (i j : Fin n) : (A * B) i j ≤ (A' * B') i j := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_le_sum fun k _ ↦ (mul_le_mul_of_nonneg_left (hB k j) (hA0 i k)).trans
    (mul_le_mul_of_nonneg_right (hA i k) (hB0 k j))
private lemma matrix_pow_le_pow_of_nonneg {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA0 : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) (k : ℕ) (i j : Fin n) :
    (A ^ k) i j ≤ (B ^ k) i j := by
  induction k generalizing i j with
  | zero => exact le_rfl
  | succ k ih =>
    rw [pow_succ', pow_succ']; exact matrix_mul_le_mul_of_nonneg hA0
      (pow_apply_nonneg (fun u v ↦ le_trans (hA0 u v) (hAB u v)) k) hAB ih i j
private lemma tendsto_matrix_mul_entry {n : ℕ} {A B : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {A₀ B₀ : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, Filter.Tendsto (fun m ↦ A m i j) Filter.atTop (nhds (A₀ i j)))
    (hB : ∀ i j, Filter.Tendsto (fun m ↦ B m i j) Filter.atTop (nhds (B₀ i j))) (i j : Fin n) :
    Filter.Tendsto (fun m ↦ (A m * B m) i j) Filter.atTop (nhds ((A₀ * B₀) i j)) := by
  simp only [Matrix.mul_apply]
  exact Finset.cons_induction tendsto_const_nhds (fun k s _ ih ↦ by
    simp only [Finset.sum_cons]; exact ((hA i k).mul (hB k j)).add ih) Finset.univ
private lemma tendsto_matrix_pow_entry {n : ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {A₀ : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, Filter.Tendsto (fun m ↦ A m i j) Filter.atTop (nhds (A₀ i j)))
    (k : ℕ) (i j : Fin n) :
    Filter.Tendsto (fun m ↦ ((A m) ^ k) i j) Filter.atTop (nhds ((A₀ ^ k) i j)) := by
  induction k generalizing i j with
  | zero => simp only [pow_zero]; exact tendsto_const_nhds
  | succ k ih => simp only [pow_succ']; exact tendsto_matrix_mul_entry hA ih i j
private noncomputable def negDynamicHomQ0Inv (c : ℕ) (lam mu alpha : ℝ) :
    Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ :=
  Matrix.diagonal fun j : Fin (c + 1) ↦ (setBatchHomDiagLoss c lam mu alpha j)⁻¹
private noncomputable def dynamicPicardSeq (c b₂ : ℕ) (lam mu alpha : ℝ) :
    ℕ → Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ
  | 0 => 0
  | n + 1 => (setBatchHomQ1 c lam + (dynamicPicardSeq c b₂ lam mu alpha n) ^ (b₂ + 1) *
      dynamicHomQDown c mu alpha) * negDynamicHomQ0Inv c lam mu alpha
/-- Entrywise minimality of `dynamicRateMatrix`: under the dynamic stability hypotheses, any
entrywise nonnegative matrix $S$ solving $Q_1 + S Q_0 + S^{b_2 + 1} Q_{-b_2} = O$ dominates
`dynamicRateMatrix c b₂ lam mu alpha` entrywise. -/
theorem dynamicRateMatrix_le_of_nonneg {c b₂ : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb₂ : 0 < b₂) (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b₂ : ℝ) * mu) {S : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ}
    (hS_nonneg : ∀ i j : Fin (c + 1), 0 ≤ S i j)
    (hS_rate : IsDynamicRateMatrix c b₂ lam mu alpha S) :
    ∀ i j : Fin (c + 1), dynamicRateMatrix c b₂ lam mu alpha i j ≤ S i j := by
  set Q1 := setBatchHomQ1 c lam; set Q0 := dynamicHomQ0 c lam mu alpha
  set Qd := dynamicHomQDown c mu alpha; set V := negDynamicHomQ0Inv c lam mu alpha
  set T := dynamicPicardSeq c b₂ lam mu alpha; set R := dynamicRateMatrix c b₂ lam mu alpha
  have hq : ∀ j : Fin (c + 1), 0 < setBatchHomDiagLoss c lam mu alpha j :=
    setBatchHomDiagLoss_pos hlam (le_of_lt hmu) (le_of_lt halpha)
  have hQ0V : (-Q0) * V = 1 := by
    ext i j
    rw [show (-Q0) = Matrix.diagonal fun k ↦ setBatchHomDiagLoss c lam mu alpha k by
          ext u v; by_cases huv : u = v <;> simp [Q0, dynamicHomQ0_apply, huv],
        show V = Matrix.diagonal fun k ↦ (setBatchHomDiagLoss c lam mu alpha k)⁻¹ from rfl,
        Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_inv_cancel₀ (ne_of_gt (hq i))]
    · simp [hij]
  have hVQ0 : V * (-Q0) = 1 := mul_eq_one_comm.mp hQ0V
  have hV_nn : ∀ i j, 0 ≤ V i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp only [V, negDynamicHomQ0Inv, Matrix.diagonal_apply_eq]
      exact inv_nonneg.mpr (le_of_lt (hq i))
    · simp [V, negDynamicHomQ0Inv, Matrix.diagonal_apply_ne _ hij]
  have hV_tri : ∀ u v : Fin (c + 1), v < u → V u v = 0 :=
    fun _ _ huv ↦ Matrix.diagonal_apply_ne _ (ne_of_gt huv)
  have hQ1_nn : ∀ i j, 0 ≤ Q1 i j := fun i j ↦ by
    rw [show Q1 i j = setBatchHomQ1 c lam i j from rfl, setBatchHomQ1_apply]; split_ifs <;> linarith
  have hQd_nn : ∀ i j, 0 ≤ Qd i j := fun i j ↦ by
    rw [show Qd i j = dynamicHomQDown c mu alpha i j from rfl, dynamicHomQDown_apply]; split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt hmu)
    · exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt halpha)
    · exact le_rfl
  have hFix : ∀ X, IsDynamicRateMatrix c b₂ lam mu alpha X ↔ X = (Q1 + X ^ (b₂ + 1) * Qd) * V :=
    fun X ↦ by
      have hNeg : IsDynamicRateMatrix c b₂ lam mu alpha X ↔ X * (-Q0) = Q1 + X ^ (b₂ + 1) * Qd := by
        rw [isDynamicRateMatrix_iff, Matrix.mul_neg]; constructor <;> intro h
        all_goals ext i j; have hij := congr_fun (congr_fun h i) j
        all_goals simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.neg_apply] at hij ⊢
        all_goals linarith
      rw [hNeg]; exact ⟨fun h ↦ by rw [← h, Matrix.mul_assoc, hQ0V, Matrix.mul_one],
        fun h ↦ by have h' := congr_arg (· * (-Q0)) h
                   rwa [Matrix.mul_assoc, hVQ0, Matrix.mul_one] at h'⟩
  have hMono : ∀ {A B : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ}, (∀ i j, 0 ≤ A i j) →
      (∀ i j, A i j ≤ B i j) → ∀ i j,
      ((Q1 + A ^ (b₂ + 1) * Qd) * V) i j ≤ ((Q1 + B ^ (b₂ + 1) * Qd) * V) i j :=
    fun {A _} hA0 hAB ↦ matrix_mul_le_mul_of_nonneg
      (fun u v ↦ add_nonneg (hQ1_nn u v) (by
        rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun k _ ↦
          mul_nonneg (pow_apply_nonneg hA0 (b₂ + 1) u k) (hQd_nn k v))) hV_nn
      (fun u v ↦ add_le_add le_rfl (matrix_mul_le_mul_of_nonneg (pow_apply_nonneg hA0 (b₂ + 1))
        hQd_nn (matrix_pow_le_pow_of_nonneg hA0 hAB (b₂ + 1)) (fun _ _ ↦ le_rfl) u v))
      (fun _ _ ↦ le_rfl)
  have hT1 : T 1 = lam • V := by
    change (Q1 + (0 : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) ^ (b₂ + 1) * Qd) * V = lam • V
    rw [zero_pow (Nat.succ_ne_zero b₂), Matrix.zero_mul, add_zero,
      show Q1 = lam • (1 : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) from setBatchHomQ1_def c lam,
      Matrix.smul_mul, Matrix.one_mul]
  have hT_nm : ∀ n, (∀ i j, 0 ≤ T n i j) ∧ (∀ i j, T n i j ≤ T (n + 1) i j) := fun n ↦ by
    induction n with
    | zero => exact ⟨fun _ _ ↦ le_rfl, fun i j ↦ by
        rw [hT1]; exact mul_nonneg (le_of_lt hlam) (hV_nn i j)⟩
    | succ n ih => exact ⟨fun i j ↦ le_trans (ih.1 i j) (ih.2 i j), hMono ih.1 ih.2⟩
  have hT_tri : ∀ n, ∀ u v : Fin (c + 1), v < u → T n u v = 0 := fun n ↦ by
    induction n with
    | zero => intro u v _; simp [T, dynamicPicardSeq]
    | succ n ih =>
      refine upperTriangular_mul (fun u v huv ↦ ?_) hV_tri
      rw [Matrix.add_apply, setBatchHomQ1_apply_of_ne (ne_of_gt huv),
        upperTriangular_mul (upperTriangular_pow ih (b₂ + 1))
          (blockTriangular_dynamicHomQDown c mu alpha) u v huv, add_zero]
  have hT_le : ∀ {X : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ}, (∀ i j, 0 ≤ X i j) →
      IsDynamicRateMatrix c b₂ lam mu alpha X → ∀ n i j, T n i j ≤ X i j := by
    intro X hX0 hX n; induction n with
    | zero => intro i j; simpa [T, dynamicPicardSeq] using hX0 i j
    | succ n ih =>
      intro i j
      exact (hMono (hT_nm n).1 ih i j).trans_eq (congr_fun (congr_fun ((hFix X).mp hX).symm i) j)
  have hR_rate : IsDynamicRateMatrix c b₂ lam mu alpha R :=
    isDynamicRateMatrix_dynamicRateMatrix hc hb₂ hlam hmu halpha hstab
  have hT_le_R := hT_le (dynamicRateMatrix_nonneg hc hb₂ hlam hmu halpha hstab) hR_rate
  let Rinf : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ := Matrix.of fun i j ↦ ⨆ n : ℕ, T n i j
  have hBdd : ∀ i j, BddAbove (Set.range fun n : ℕ ↦ T n i j) :=
    fun i j ↦ ⟨R i j, by rintro _ ⟨n, rfl⟩; exact hT_le_R n i j⟩
  have hTend : ∀ i j, Filter.Tendsto (fun n ↦ T n i j) Filter.atTop (nhds (Rinf i j)) := fun i j ↦
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n ↦ (hT_nm n).2 i j) (hBdd i j)
  have hRinf_tri : ∀ u v : Fin (c + 1), v < u → Rinf u v = 0 := fun u v huv ↦
    tendsto_nhds_unique (hTend u v) (by simp_rw [hT_tri _ u v huv]; exact tendsto_const_nhds)
  have hRinf_rate : IsDynamicRateMatrix c b₂ lam mu alpha Rinf := (hFix Rinf).mpr <| by
    ext i j; refine tendsto_nhds_unique ((Filter.tendsto_add_atTop_iff_nat 1).mpr (hTend i j))
      (tendsto_matrix_mul_entry (A := fun n ↦ Q1 + (T n) ^ (b₂ + 1) * Qd) (B := fun _ ↦ V)
        (A₀ := Q1 + Rinf ^ (b₂ + 1) * Qd) (B₀ := V)
        (fun u v ↦ tendsto_const_nhds.add (tendsto_matrix_mul_entry (A := fun n ↦ (T n) ^ (b₂ + 1))
          (B := fun _ ↦ Qd) (A₀ := Rinf ^ (b₂ + 1)) (B₀ := Qd)
          (tendsto_matrix_pow_entry hTend (b₂ + 1)) (fun _ _ ↦ tendsto_const_nhds) u v))
        (fun _ _ ↦ tendsto_const_nhds) i j)
  have hRinf_diag : ∀ i : Fin (c + 1), Rinf i i = R i i := fun i ↦ by
    have hT1p : 0 < T 1 i i := by
      rw [hT1, Matrix.smul_apply, smul_eq_mul]
      simp only [V, negDynamicHomQ0Inv, Matrix.diagonal_apply_eq]
      exact mul_pos hlam (inv_pos.mpr (hq i))
    have hChar : setBatchCharPoly c b₂ i.1 lam mu alpha (Rinf i i) = 0 := by
      rw [← dynamicRateEq_diag_apply_of_upperTriangular hRinf_tri i,
        (isDynamicRateMatrix_iff ..).mp hRinf_rate, Matrix.zero_apply]
    rw [show R i i = _ from dynamicRateMatrix_diag_apply c b₂ lam mu alpha i]
    exact eq_setBatchDiagRoot_of_mem_Ioo hc hb₂ (Nat.le_of_lt_succ i.2) hlam hmu halpha hstab
      ⟨lt_of_lt_of_le hT1p (le_ciSup (hBdd i i) 1), lt_of_le_of_lt (ciSup_le fun n ↦ hT_le_R n i i)
        (dynamicRateMatrix_diag_lt_one hc hb₂ hlam hmu halpha hstab i)⟩ hChar
  have hRinf_eq : ∀ d u v, u ≤ v → v.1 - u.1 ≤ d → Rinf u v = R u v := fun d ↦ by
    induction d with
    | zero => intro u v huv hdiff; have h : u = v := Fin.ext (by have : u.1 ≤ v.1 := huv; omega)
              subst h; exact hRinf_diag u
    | succ d ih =>
      intro u v huv hdiff; by_cases hle : v.1 - u.1 ≤ d
      · exact ih u v huv hle
      · have hlt : u < v := by change u.1 < v.1; omega
        have hD : setBatchOffDiagDenom c b₂ lam mu alpha (R u u) (R v v) v.1 ≠ 0 := by
          rw [show R u u = _ from dynamicRateMatrix_diag_apply c b₂ lam mu alpha u,
            show R v v = _ from dynamicRateMatrix_diag_apply c b₂ lam mu alpha v]
          exact ne_of_gt (dynamicOffDiagDenom_pos hc hb₂ hlam hmu halpha hstab hlt)
        rw [offDiag_apply_of_isDynamicRateMatrix hRinf_rate hlt (by rwa [hRinf_diag, hRinf_diag]),
          offDiag_apply_of_isDynamicRateMatrix hR_rate hlt hD, hRinf_diag u, hRinf_diag v,
          upperTriangular_pow_congr_on_interval hRinf_tri
            (blockTriangular_dynamicRateMatrix c b₂ lam mu alpha)
            (fun x y hux hxy hyvP ↦ ih x y hxy (by
              have : u.1 ≤ x.1 := hux; have : y.1 ≤ v.1 - 1 := hyvP; omega))
            (b₂ + 1) le_rfl (by change u.1 ≤ v.1 - 1; omega) le_rfl,
          setBatchIntermediatePathSum_congr hRinf_tri
            (blockTriangular_dynamicRateMatrix c b₂ lam mu alpha) b₂ hlt
            fun x y hux hxy hyv hne ↦ ih x y hxy (by
              have h1 : u.1 ≤ x.1 := hux; have h2 : y.1 ≤ v.1 := hyv
              have : ¬(x.1 = u.1 ∧ y.1 = v.1) :=
                fun ⟨hx, hy⟩ ↦ hne (Prod.ext (Fin.ext hx) (Fin.ext hy))
              omega)]
  intro i j
  suffices R i j = Rinf i j from this.symm ▸ ciSup_le fun n ↦ hT_le hS_nonneg hS_rate n i j
  by_cases hij : i ≤ j
  · exact (hRinf_eq c i j hij (by have := Nat.le_of_lt_succ j.2; omega)).symm
  · rw [show R i j = 0 from blockTriangular_dynamicRateMatrix c b₂ lam mu alpha (lt_of_not_ge hij),
      hRinf_tri i j (lt_of_not_ge hij)]

/-! ### 5. Section 4.3: Dynamic Boundary System, Global Balance, and Normalization -/

/-- Homogeneous threshold $b_1 + (c - 1)b_2$ for `M/M/c/SET--BATCH/Dynamic`. -/
def dynamicHomThreshold (c b₁ b₂ : ℕ) : ℕ := b₁ + (c - 1) * b₂
theorem dynamicHomThreshold_def (c b₁ b₂ : ℕ) :
    dynamicHomThreshold c b₁ b₂ = b₁ + (c - 1) * b₂ := by rfl
/-- Matrix-geometric stationary distribution ansatz for `M/M/c/SET--BATCH/Dynamic`:
$\boldsymbol{\pi}_i = \boldsymbol{\pi}_{b_1 + (c - 1)b_2} R^{i - b_1 - (c - 1)b_2}$ for all
$i \ge b_1 + (c - 1)b_2$. -/
def dynamicMatrixGeomDist (c b₁ b₂ : ℕ) (piBound : ℕ → Fin (c + 1) → ℝ)
    (R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) (i : ℕ) : Fin (c + 1) → ℝ :=
  if i < dynamicHomThreshold c b₁ b₂ then piBound i
  else vecMul (piBound (dynamicHomThreshold c b₁ b₂)) (R ^ (i - dynamicHomThreshold c b₁ b₂))
theorem dynamicMatrixGeomDist_def (c b₁ b₂ : ℕ) (piBound : ℕ → Fin (c + 1) → ℝ)
    (R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) (i : ℕ) :
    dynamicMatrixGeomDist c b₁ b₂ piBound R i =
      if i < dynamicHomThreshold c b₁ b₂ then piBound i
      else vecMul (piBound (dynamicHomThreshold c b₁ b₂))
        (R ^ (i - dynamicHomThreshold c b₁ b₂)) := by rfl
@[simp]
theorem dynamicMatrixGeomDist_of_lt {c b₁ b₂ i : ℕ} (hi : i < dynamicHomThreshold c b₁ b₂)
    (piBound : ℕ → Fin (c + 1) → ℝ) (R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) :
    dynamicMatrixGeomDist c b₁ b₂ piBound R i = piBound i := by simp [dynamicMatrixGeomDist_def, hi]
@[simp]
theorem dynamicMatrixGeomDist_of_ge {c b₁ b₂ i : ℕ} (hi : dynamicHomThreshold c b₁ b₂ ≤ i)
    (piBound : ℕ → Fin (c + 1) → ℝ) (R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) :
    dynamicMatrixGeomDist c b₁ b₂ piBound R i =
      vecMul (piBound (dynamicHomThreshold c b₁ b₂)) (R ^ (i - dynamicHomThreshold c b₁ b₂)) := by
  have hnot : ¬(i < dynamicHomThreshold c b₁ b₂) := not_lt.mpr hi
  simp [dynamicMatrixGeomDist_def, hnot]
theorem dynamicMatrixGeomDist_threshold (c b₁ b₂ : ℕ) (piBound : ℕ → Fin (c + 1) → ℝ)
    (R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) :
    dynamicMatrixGeomDist c b₁ b₂ piBound R (dynamicHomThreshold c b₁ b₂) =
      piBound (dynamicHomThreshold c b₁ b₂) := by simp
/-- Boundary balance equations (first $b_1 + (c - 1)b_2 + 1$ equations of
$\boldsymbol{\pi} Q = \mathbf{0}$) for `M/M/c/SET--BATCH/Dynamic`. -/
def IsDynamicBoundaryBalance (c b₁ b₂ : ℕ) (lam mu alpha : ℝ)
    (piBound : ℕ → Fin (c + 1) → ℝ) (R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) : Prop :=
  let i₀ := dynamicHomThreshold c b₁ b₂; let pi := dynamicMatrixGeomDist c b₁ b₂ piBound R
  vecMul (pi 0) (dynamicLevelQ0 c b₁ b₂ lam mu alpha 0) +
      ∑ k ∈ Finset.Icc b₁ b₂, vecMul (pi k) (dynamicLevelQDown c b₁ b₂ mu alpha k) = 0 ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ i₀ →
      vecMul (pi (i - 1)) (setBatchHomQ1 c lam) +
        vecMul (pi i) (dynamicLevelQ0 c b₁ b₂ lam mu alpha i) +
        vecMul (pi (i + b₂)) (dynamicLevelQDown c b₁ b₂ mu alpha (i + b₂)) = 0
@[simp, grind =]
theorem isDynamicBoundaryBalance_iff (c b₁ b₂ : ℕ) (lam mu alpha : ℝ)
    (piBound : ℕ → Fin (c + 1) → ℝ) (R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) :
    IsDynamicBoundaryBalance c b₁ b₂ lam mu alpha piBound R ↔
      let i₀ := dynamicHomThreshold c b₁ b₂; let pi := dynamicMatrixGeomDist c b₁ b₂ piBound R
      vecMul (pi 0) (dynamicLevelQ0 c b₁ b₂ lam mu alpha 0) +
          ∑ k ∈ Finset.Icc b₁ b₂, vecMul (pi k) (dynamicLevelQDown c b₁ b₂ mu alpha k) = 0 ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ i₀ →
          vecMul (pi (i - 1)) (setBatchHomQ1 c lam) +
            vecMul (pi i) (dynamicLevelQ0 c b₁ b₂ lam mu alpha i) +
            vecMul (pi (i + b₂)) (dynamicLevelQDown c b₁ b₂ mu alpha (i + b₂)) = 0 := Iff.rfl
/-- Full boundary solution (first $i_0 + 1$ balance equations together with the normalization
equation $\boldsymbol{\pi}\mathbf{e} = 1$) for `M/M/c/SET--BATCH/Dynamic`. -/
def IsDynamicBoundarySolution (c b₁ b₂ : ℕ) (lam mu alpha : ℝ)
    (piBound : ℕ → Fin (c + 1) → ℝ) (R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) : Prop :=
  IsDynamicBoundaryBalance c b₁ b₂ lam mu alpha piBound R ∧
    ((∑ i ∈ Finset.range (dynamicHomThreshold c b₁ b₂), piBound i) +
      vecMul (piBound (dynamicHomThreshold c b₁ b₂)) (1 - R)⁻¹) ⬝ᵥ
        (1 : Fin (c + 1) → ℝ) = 1
@[simp, grind =]
theorem isDynamicBoundarySolution_iff (c b₁ b₂ : ℕ) (lam mu alpha : ℝ)
    (piBound : ℕ → Fin (c + 1) → ℝ) (R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) :
    IsDynamicBoundarySolution c b₁ b₂ lam mu alpha piBound R ↔
      IsDynamicBoundaryBalance c b₁ b₂ lam mu alpha piBound R ∧
        ((∑ i ∈ Finset.range (dynamicHomThreshold c b₁ b₂), piBound i) +
          vecMul (piBound (dynamicHomThreshold c b₁ b₂)) (1 - R)⁻¹) ⬝ᵥ
            (1 : Fin (c + 1) → ℝ) = 1 := Iff.rfl
/-- Homogeneous-tail balance theorem for `M/M/c/SET--BATCH/Dynamic`: whenever $R$ satisfies
`IsDynamicRateMatrix`, the matrix-geometric ansatz satisfies level-$i$ balance for every
$i > b_1 + (c - 1)b_2$. -/
theorem dynamicMatrixGeomDist_balance_of_ge {c b₁ b₂ : ℕ} {lam mu alpha : ℝ}
    {piBound : ℕ → Fin (c + 1) → ℝ} {R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ}
    (hc : 0 < c) (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂)
    (hRate : IsDynamicRateMatrix c b₂ lam mu alpha R) {i : ℕ}
    (hi : dynamicHomThreshold c b₁ b₂ < i) :
    let pi := dynamicMatrixGeomDist c b₁ b₂ piBound R
    vecMul (pi (i - 1)) (setBatchHomQ1 c lam) +
      vecMul (pi i) (dynamicLevelQ0 c b₁ b₂ lam mu alpha i) +
      vecMul (pi (i + b₂)) (dynamicLevelQDown c b₁ b₂ mu alpha (i + b₂)) = 0 := by
  intro pi; let i₀ := dynamicHomThreshold c b₁ b₂; let k := i - i₀ - 1
  have hpi_prev : pi (i - 1) = vecMul (piBound i₀) (R ^ k) := by
    change dynamicMatrixGeomDist c b₁ b₂ piBound R (i - 1) = _
    rw [show i - 1 = i₀ + k by omega, dynamicMatrixGeomDist_of_ge (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
  have hpi_cur : pi i = vecMul (piBound i₀) (R ^ (k + 1)) := by
    change dynamicMatrixGeomDist c b₁ b₂ piBound R i = _
    rw [show i = i₀ + (k + 1) by omega, dynamicMatrixGeomDist_of_ge (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
  have hpi_next : pi (i + b₂) = vecMul (piBound i₀) (R ^ (k + (b₂ + 1))) := by
    change dynamicMatrixGeomDist c b₁ b₂ piBound R (i + b₂) = _
    rw [show i + b₂ = i₀ + (k + (b₂ + 1)) by omega,
      dynamicMatrixGeomDist_of_ge (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  rw [hpi_prev, hpi_cur, hpi_next,
    dynamicLevelQ0_eq_dynamicHomQ0_of_ge hc hb₁ hb (le_of_lt hi) lam mu alpha,
    dynamicLevelQDown_eq_dynamicHomQDown_of_ge hc hb₁ hb
      (le_trans (le_of_lt hi) (Nat.le_add_right i b₂)) mu alpha,
    pow_add R k 1, pow_one, pow_add R k (b₂ + 1), vecMul_vecMul, vecMul_vecMul, vecMul_vecMul,
    Matrix.mul_assoc (R ^ k) R, Matrix.mul_assoc (R ^ k) (R ^ (b₂ + 1)), ← vecMul_add,
    ← vecMul_add, ← Matrix.mul_add, ← Matrix.mul_add, (isDynamicRateMatrix_iff ..).mp hRate,
    Matrix.mul_zero, vecMul_zero]
/-- Full global balance theorem $\boldsymbol{\pi} Q = \mathbf{0}$ for `M/M/c/SET--BATCH/Dynamic`
across every level $i \ge 0$. -/
theorem dynamicMatrixGeomDist_balance_all {c b₁ b₂ : ℕ} {lam mu alpha : ℝ}
    {piBound : ℕ → Fin (c + 1) → ℝ} {R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ}
    (hc : 0 < c) (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂)
    (hRate : IsDynamicRateMatrix c b₂ lam mu alpha R)
    (hBound : IsDynamicBoundaryBalance c b₁ b₂ lam mu alpha piBound R) :
    let pi := dynamicMatrixGeomDist c b₁ b₂ piBound R
    vecMul (pi 0) (dynamicLevelQ0 c b₁ b₂ lam mu alpha 0) +
        ∑ k ∈ Finset.Icc b₁ b₂, vecMul (pi k) (dynamicLevelQDown c b₁ b₂ mu alpha k) = 0 ∧
      ∀ i : ℕ, 1 ≤ i →
        vecMul (pi (i - 1)) (setBatchHomQ1 c lam) +
          vecMul (pi i) (dynamicLevelQ0 c b₁ b₂ lam mu alpha i) +
          vecMul (pi (i + b₂)) (dynamicLevelQDown c b₁ b₂ mu alpha (i + b₂)) = 0 := by
  intro pi; refine ⟨hBound.1, fun i hi1 ↦ ?_⟩
  by_cases hle : i ≤ dynamicHomThreshold c b₁ b₂
  · exact hBound.2 i hi1 hle
  · exact dynamicMatrixGeomDist_balance_of_ge hc hb₁ hb hRate (lt_of_not_ge hle)
/-- Total mass series for the matrix-geometric ansatz in `M/M/c/SET--BATCH/Dynamic`: whenever
$\mathrm{sp}(R) < 1$ and $(I - R)(I - R)^{-1} = I$, the level probabilities sum to
$(\sum_{i=0}^{i_0 - 1} \boldsymbol{\pi}_i + \boldsymbol{\pi}_{i_0}(I - R)^{-1})\mathbf{e}$. -/
theorem hasSum_dynamicMatrixGeomDist_total {c b₁ b₂ : ℕ}
    {piBound : ℕ → Fin (c + 1) → ℝ} {R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ}
    (hRad : R.realSpectralRadius < 1) (hInv : (1 - R) * (1 - R)⁻¹ = 1) :
    HasSum (fun i : ℕ ↦ ∑ j : Fin (c + 1), dynamicMatrixGeomDist c b₁ b₂ piBound R i j)
      (((∑ i ∈ Finset.range (dynamicHomThreshold c b₁ b₂), piBound i) +
        vecMul (piBound (dynamicHomThreshold c b₁ b₂)) (1 - R)⁻¹) ⬝ᵥ
          (1 : Fin (c + 1) → ℝ)) := by
  simpa [dynamicMatrixGeomDist_def] using
    hasSum_matrixGeom_total (dynamicHomThreshold c b₁ b₂) piBound R (1 - R)⁻¹
      (Matrix.hasSum_pow_of_realSpectralRadius_lt_one hRad hInv)
/-- Normalization theorem for `M/M/c/SET--BATCH/Dynamic`: under `IsDynamicBoundarySolution`,
$\mathrm{sp}(R) < 1$, and $(I - R)(I - R)^{-1} = I$, the level probabilities sum to $1$. -/
theorem hasSum_dynamicMatrixGeomDist_one {c b₁ b₂ : ℕ} {lam mu alpha : ℝ}
    {piBound : ℕ → Fin (c + 1) → ℝ} {R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ}
    (hRad : R.realSpectralRadius < 1) (hInv : (1 - R) * (1 - R)⁻¹ = 1)
    (hSol : IsDynamicBoundarySolution c b₁ b₂ lam mu alpha piBound R) :
    HasSum (fun i : ℕ ↦ ∑ j : Fin (c + 1), dynamicMatrixGeomDist c b₁ b₂ piBound R i j) 1 := by
  simpa [hSol.2] using hasSum_dynamicMatrixGeomDist_total (c := c) (b₁ := b₁) (b₂ := b₂)
    (piBound := piBound) hRad hInv
/-- Stationary balance and normalization theorem for `M/M/c/SET--BATCH/Dynamic` instantiated
with the canonical minimal rate matrix `dynamicRateMatrix c b₂ lam mu alpha`. -/
theorem dynamicMatrixGeomDist_stationary_of_dynamicRateMatrix {c b₁ b₂ : ℕ}
    {lam mu alpha : ℝ} {piBound : ℕ → Fin (c + 1) → ℝ}
    (hc : 0 < c) (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂)
    (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b₂ : ℝ) * mu)
    (hSol : IsDynamicBoundarySolution c b₁ b₂ lam mu alpha piBound
      (dynamicRateMatrix c b₂ lam mu alpha)) :
    let R := dynamicRateMatrix c b₂ lam mu alpha
    let pi := dynamicMatrixGeomDist c b₁ b₂ piBound R
    (vecMul (pi 0) (dynamicLevelQ0 c b₁ b₂ lam mu alpha 0) +
        ∑ k ∈ Finset.Icc b₁ b₂, vecMul (pi k) (dynamicLevelQDown c b₁ b₂ mu alpha k) = 0 ∧
      ∀ i : ℕ, 1 ≤ i →
        vecMul (pi (i - 1)) (setBatchHomQ1 c lam) +
          vecMul (pi i) (dynamicLevelQ0 c b₁ b₂ lam mu alpha i) +
          vecMul (pi (i + b₂)) (dynamicLevelQDown c b₁ b₂ mu alpha (i + b₂)) = 0) ∧
      HasSum (fun i : ℕ ↦ ∑ j : Fin (c + 1), pi i j) 1 := by
  have hb₂ : 0 < b₂ := lt_of_lt_of_le hb₁ hb
  refine ⟨dynamicMatrixGeomDist_balance_all hc hb₁ hb
    (isDynamicRateMatrix_dynamicRateMatrix hc hb₂ hlam hmu halpha hstab) hSol.1, ?_⟩
  have hInv : (1 - dynamicRateMatrix c b₂ lam mu alpha) *
      (1 - dynamicRateMatrix c b₂ lam mu alpha)⁻¹ = 1 := by
    rw [inv_one_sub_dynamicRateMatrix hc hb₂ hlam hmu halpha hstab]
    exact one_sub_mul_upperTriOneSubInv (blockTriangular_dynamicRateMatrix c b₂ lam mu alpha)
      (dynamicRateMatrix_diag_lt_one hc hb₂ hlam hmu halpha hstab)
  exact hasSum_dynamicMatrixGeomDist_one
    (realSpectralRadius_dynamicRateMatrix_lt_one hc hb₂ hlam hmu halpha hstab) hInv hSol
/-- Non-vacuity witness for `IsDynamicBoundarySolution` on the stable two-phase system
$c = 1, b_1 = 1, b_2 = 1, \lambda = 1, \mu = 2, \alpha = 1$, with
$R = \begin{pmatrix} 1/2 & 1/4 \\ 0 & 1/2 \end{pmatrix}$,
$\boldsymbol{\pi}_0 = (1/4, 1/8)$, $\boldsymbol{\pi}_1 = (1/8, 1/8)$, and strict positivity
across all states. -/
theorem exists_dynamicBoundarySolution_witness :
    ∃ piBound : ℕ → Fin 2 → ℝ,
      IsDynamicBoundarySolution 1 1 1 1 2 1 piBound (dynamicRateMatrix 1 1 1 2 1) ∧
        ∀ i : ℕ, ∀ j : Fin 2,
          0 < dynamicMatrixGeomDist 1 1 1 piBound (dynamicRateMatrix 1 1 1 2 1) i j := by
  have hc := Nat.one_pos; have h1 : (0 : ℝ) < 1 := zero_lt_one; have h2 : (0 : ℝ) < 2 := zero_lt_two
  have hstab : (1 : ℝ) < ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * 2 := by norm_num
  set R := dynamicRateMatrix 1 1 1 2 1
  have hr00 : R 0 0 = 1 / 2 := (dynamicRateMatrix_diag_apply 1 1 1 2 1 0).trans
    setBatchDiagRoot_witness_vals.1
  have hr11 : R 1 1 = 1 / 2 := (dynamicRateMatrix_diag_apply 1 1 1 2 1 1).trans
    setBatchDiagRoot_witness_vals.2
  have hr10 : R 1 0 = 0 := blockTriangular_dynamicRateMatrix 1 1 1 2 1 (by decide)
  have hr01 : R 0 1 = 1 / 4 := by
    rw [show R 0 1 = _ from dynamicRateMatrix_offDiag_apply 1 1 1 2 1 (i := (0 : Fin 2))
        (j := (1 : Fin 2)) (by decide),
      show (⟨(1 : Fin 2).1 - 1, by omega⟩ : Fin 2) = 0 from rfl,
      upperTriangular_pow_diag_apply (blockTriangular_dynamicRateMatrix 1 1 1 2 1) 2 0,
      setBatchIntermediatePathSum_eq_zero_of_succ (blockTriangular_dynamicRateMatrix 1 1 1 2 1)
        1 (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide),
      setBatchOffDiagDenom_def, Finset.sum_range_succ, Finset.sum_range_one,
      show dynamicRateMatrix 1 1 1 2 1 0 0 = 1 / 2 from hr00,
      show dynamicRateMatrix 1 1 1 2 1 1 1 = 1 / 2 from hr11]
    norm_num
  have hInvEq : (1 - R)⁻¹ = !![(2 : ℝ), 1; 0, 2] := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hr00, hr01, hr10, hr11] <;> norm_num
  have hThr : dynamicHomThreshold 1 1 1 = 1 := by simp [dynamicHomThreshold_def]
  let piBound : ℕ → Fin 2 → ℝ := fun i ↦ if i = 0 then ![1 / 4, 1 / 8] else ![1 / 8, 1 / 8]
  refine ⟨piBound, ⟨⟨?_, ?_⟩, ?_⟩, fun i j ↦ ?_⟩
  · ext j
    have hpi1 : dynamicMatrixGeomDist 1 1 1 piBound R 1 = piBound 1 := by
      rw [dynamicMatrixGeomDist_of_ge (by omega), hThr, Nat.sub_self, pow_zero, vecMul_one]
    rw [Finset.Icc_self, Finset.sum_singleton, dynamicMatrixGeomDist_of_lt (by omega), hpi1,
      show dynamicLevelQ0 1 1 1 1 2 1 0 = dynamicLevelQ0Low 1 1 2 by simp [dynamicLevelQ0_def],
      dynamicLevelQ0Low_def, dynamicLevelQDown_eq_dynamicHomQDown_of_ge hc hc le_rfl (by omega) 2 1]
    fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two, piBound, delayoffLevelQ0Low_apply,
      dynamicHomQDown_apply] <;> norm_num
  · intro i hi1 hle; have hi : i = 1 := by omega
    subst hi
    have hpi0 : dynamicMatrixGeomDist 1 1 1 piBound R (1 - 1) = piBound 0 :=
      dynamicMatrixGeomDist_of_lt (by omega) piBound R
    have hpi1 : dynamicMatrixGeomDist 1 1 1 piBound R 1 = piBound 1 := by
      rw [dynamicMatrixGeomDist_of_ge (by omega), hThr, Nat.sub_self, pow_zero, vecMul_one]
    have hpi2 : dynamicMatrixGeomDist 1 1 1 piBound R (1 + 1) = vecMul (piBound 1) R := by
      rw [dynamicMatrixGeomDist_of_ge (by omega), hThr]; simp
    ext j; rw [hpi0, hpi1, hpi2,
      dynamicLevelQ0_eq_dynamicHomQ0_of_ge hc hc le_rfl (by omega) 1 2 1,
      dynamicLevelQDown_eq_dynamicHomQDown_of_ge hc hc le_rfl (by omega) 2 1]
    fin_cases j <;> simp [vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, piBound,
      setBatchHomQ1_apply, dynamicHomQ0_apply, setBatchHomDiagLoss_def, dynamicHomQDown_apply,
      hr00, hr01, hr10, hr11] <;> norm_num
  · rw [hThr, Finset.sum_range_one, hInvEq]
    simp [dotProduct, Fin.sum_univ_two, piBound]; norm_num
  · rcases i with _ | k
    · rw [dynamicMatrixGeomDist_of_lt (by omega)]; fin_cases j <;> simp [piBound]
    · rw [dynamicMatrixGeomDist_of_ge (by omega)]
      exact vecMul_pow_pos_of_pos_diag (fun w ↦ by fin_cases w <;> simp [piBound, hThr])
        (dynamicRateMatrix_nonneg hc hc h1 h2 h1 hstab)
        (fun _ ↦ dynamicRateMatrix_pos_of_le hc hc h1 h2 h1 hstab le_rfl) _ j

end Papers.arxiv_2610_04881
