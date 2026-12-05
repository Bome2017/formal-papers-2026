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

public import Papers.arxiv_2610_04881.HomogeneousCharPoly
public import PaperLib.Probability.Queueing.HypoexponentialRate

/-!
# Homogeneous Rate Matrix Construction, Spectral Contraction, and Minimality

Formalization of the off-diagonal recursion, constructive upper-triangular homogeneous rate matrix
$R$, explicit nonnegative inverse $(I - R)^{-1}$, spectral contraction $\mathrm{sp}(R) < 1$,
Neumann series $\sum_{k=0}^\infty R^k = (I - R)^{-1}$, flow-balance identity, and entrywise
minimality of $R$ among all nonnegative solutions of $Q_1 + R Q_0 + R^{b+1} Q_{-b} = O$ from
Section 4.1.1 of Thu Le-Anh and Tuan Phung-Duc (`arXiv:2610.04881v1`), under standard Lean axioms.

## Main declarations

* `setBatchIntermediatePathSum`, `isSetBatchRateMatrix_iff_entries_of_upperTriangular`,
  `setBatchRateMatrixStep`, `setBatchRateMatrix`, `isSetBatchRateMatrix_setBatchRateMatrix`,
  `setBatchRateMatrix_pos_of_le`, `setBatchRateMatrix_nonneg`,
  `setBatch_line325_literal_denom_counterexample`.
* `upperTriOneSubInv`, `upperTriOneSubInv_nonneg`, `one_sub_mul_upperTriOneSubInv`,
  `inv_one_sub_setBatchRateMatrix`, `realSpectralRadius_setBatchRateMatrix_lt_one`,
  `hasSum_setBatchRateMatrix_pow`, `one_sub_setBatchRateMatrix_inv_nonneg`,
  `sum_pow_mul_setBatchHomQDown_mulVec_one`, `setBatchRateMatrix_le_of_nonneg`.

## Source correspondence

* Eq. (1) `\label{eq:1}` and off-diagonal recursion ($r_{i, i+1}$, $r_{i, j}$): Section 4.1.1,
  lines 279–331; minimality, $\mathrm{sp}(R) < 1$, and $(I - R)^{-1}$: Section 4.1.1–4.1.2.
* Line 325 of `main.tex` prints $r_{i+1, i+1}^k$ instead of
  $r_{j, j}^k$ in the denominator of $r_{i, j}$ ($j > i + 1$); refuted by
  `setBatch_line325_literal_denom_counterexample` at $c = 2, b = 1, \lambda = 1, \mu = 2,
  \alpha = 1$.
-/

public section

namespace Papers.arxiv_2610_04881

open Matrix

/-! ### 1. Upper-Triangular Powers and Strict-Intermediate Path Sum -/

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
    by_cases h : k < u <;> [rw [hA u k h, zero_mul];
      rw [hB k v (lt_of_lt_of_le huv (not_lt.mp h)), mul_zero]]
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
private lemma upperTriangular_mul_apply_of_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ u v : Fin n, v < u → A u v = 0) (hB : ∀ u v : Fin n, v < u → B u v = 0) {i j : Fin n} :
    (A * B) i j = ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ i ≤ m ∧ m ≤ j), A i m * B m j := by
  rw [Matrix.mul_apply, ← Finset.sum_filter_add_sum_filter_not
    (s := Finset.univ) (p := fun m : Fin n ↦ i ≤ m ∧ m ≤ j)]
  have h0 : ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ ¬(i ≤ m ∧ m ≤ j)), A i m * B m j = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      rw [Finset.mem_filter] at hm; by_cases him : i ≤ m
      · rw [hB m j (lt_of_not_ge fun hmj ↦ hm.2 ⟨him, hmj⟩), mul_zero]
      · rw [hA i m (lt_of_not_ge him), zero_mul]
  rw [h0, add_zero]
private lemma upperTriangular_pow_succ_apply_of_lt {c : ℕ}
    {R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ}
    (hR : ∀ u v : Fin (c + 1), v < u → R u v = 0) (n : ℕ) {i j : Fin (c + 1)} (hij : i < j) :
    (R ^ (n + 2)) i j = (R i i) ^ (n + 1) * R i j + (R ^ (n + 1)) i j * R j j +
      ∑ m ∈ Finset.univ.filter (fun m : Fin (c + 1) ↦ i < m ∧ m < j),
        (R ^ (n + 1)) i m * R m j := by
  rw [pow_succ R (n + 1), upperTriangular_mul_apply_of_le (upperTriangular_pow hR (n + 1)) hR,
    ← Finset.add_sum_erase _ _ (by simp [le_of_lt hij] : i ∈ _),
    ← Finset.add_sum_erase _ _ (by simp [ne_of_gt hij, le_of_lt hij] : j ∈ _),
    show ((Finset.univ.filter (fun m : Fin (c + 1) ↦ i ≤ m ∧ m ≤ j)).erase i).erase j =
        Finset.univ.filter (fun m : Fin (c + 1) ↦ i < m ∧ m < j) by
      ext m; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hmj, hmi, him, hmle⟩ ↦ ⟨lt_of_le_of_ne him (Ne.symm hmi),
        lt_of_le_of_ne hmle hmj⟩, fun ⟨him, hmj⟩ ↦ ⟨ne_of_lt hmj, ne_of_gt him, le_of_lt him,
        le_of_lt hmj⟩⟩, upperTriangular_pow_diag_apply hR (n + 1) i, add_assoc]

/-- The strict-intermediate path sum $A_r$ in $(R^{b+1})_{i, j}$ after separating
$R_{i, j} \sum_{k=0}^b R_{i, i}^{b-k} R_{j, j}^k$. -/
def setBatchIntermediatePathSum (c : ℕ) (R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ)
    (b : ℕ) (i j : Fin (c + 1)) : ℝ :=
  (R ^ (b + 1)) i j - R i j * ∑ k ∈ Finset.range (b + 1), (R i i) ^ (b - k) * (R j j) ^ k
@[grind =]
theorem setBatchIntermediatePathSum_def (c : ℕ) (R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ)
    (b : ℕ) (i j : Fin (c + 1)) : setBatchIntermediatePathSum c R b i j =
      (R ^ (b + 1)) i j - R i j * ∑ k ∈ Finset.range (b + 1), (R i i) ^ (b - k) * (R j j) ^ k := by
  rfl
@[simp, grind =]
theorem setBatchIntermediatePathSum_zero (c : ℕ) (R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ)
    (i j : Fin (c + 1)) : setBatchIntermediatePathSum c R 0 i j = 0 := by
  simp [setBatchIntermediatePathSum_def]
/-- Step-$b$ recurrence for `setBatchIntermediatePathSum` on an upper-triangular matrix $R$. -/
theorem setBatchIntermediatePathSum_succ_of_upperTriangular {c : ℕ}
    {R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ}
    (hR : ∀ u v : Fin (c + 1), v < u → R u v = 0) (n : ℕ) {i j : Fin (c + 1)} (hij : i < j) :
    setBatchIntermediatePathSum c R (n + 1) i j = setBatchIntermediatePathSum c R n i j * R j j +
      ∑ m ∈ Finset.univ.filter (fun m : Fin (c + 1) ↦ i < m ∧ m < j),
        (R ^ (n + 1)) i m * R m j := by
  rw [setBatchIntermediatePathSum_def, setBatchIntermediatePathSum_def,
    upperTriangular_pow_succ_apply_of_lt hR n hij, Finset.sum_range_succ']
  simp only [Nat.sub_zero, pow_zero, mul_one]
  rw [show ∑ k ∈ Finset.range (n + 1), (R i i) ^ (n + 1 - (k + 1)) * (R j j) ^ (k + 1) =
      (∑ k ∈ Finset.range (n + 1), (R i i) ^ (n - k) * (R j j) ^ k) * R j j by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Nat.succ_sub_succ, pow_succ]; ring]; ring
/-- On the first superdiagonal $j = i + 1$, `setBatchIntermediatePathSum` vanishes. -/
theorem setBatchIntermediatePathSum_eq_zero_of_succ {c : ℕ}
    {R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ} (hR : ∀ u v : Fin (c + 1), v < u → R u v = 0)
    (b : ℕ) {i j : Fin (c + 1)} (hij : j.1 = i.1 + 1) :
    setBatchIntermediatePathSum c R b i j = 0 := by
  have hlt : i < j := by change i.1 < j.1; omega
  induction b with
  | zero => simp
  | succ n ih =>
    rw [setBatchIntermediatePathSum_succ_of_upperTriangular hR n hlt, ih, zero_mul, zero_add]
    exact Finset.sum_eq_zero fun m hm ↦ by
      rw [Finset.mem_filter] at hm; have : i.1 < m.1 := hm.2.1; have : m.1 < j.1 := hm.2.2; omega
/-- On the first superdiagonal $j = i + 1$, $(R^{b+1})_{i, i+1}$ factors as
$R_{i, i+1} \sum_{k=0}^b R_{i, i}^{b-k} R_{i+1, i+1}^k$. -/
theorem pow_succ_apply_eq_mul_sum_of_succ {c : ℕ} {R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ}
    (hR : ∀ u v : Fin (c + 1), v < u → R u v = 0) (b : ℕ) {i j : Fin (c + 1)}
    (hij : j.1 = i.1 + 1) :
    (R ^ (b + 1)) i j = R i j * ∑ k ∈ Finset.range (b + 1), (R i i) ^ (b - k) * (R j j) ^ k := by
  have h0 := setBatchIntermediatePathSum_eq_zero_of_succ hR b hij
  rw [setBatchIntermediatePathSum_def] at h0; linarith
private lemma upperTriangular_pow_congr_on_interval {c : ℕ}
    {R₁ R₂ : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ}
    (hR₁ : ∀ u v : Fin (c + 1), v < u → R₁ u v = 0) (hR₂ : ∀ u v : Fin (c + 1), v < u → R₂ u v = 0)
    {i m : Fin (c + 1)} (hEq : ∀ u v : Fin (c + 1), i ≤ u → u ≤ v → v ≤ m → R₁ u v = R₂ u v)
    (n : ℕ) {u v : Fin (c + 1)} (hiu : i ≤ u) (huv : u ≤ v) (hvm : v ≤ m) :
    (R₁ ^ n) u v = (R₂ ^ n) u v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, upperTriangular_mul_apply_of_le (upperTriangular_pow hR₁ n) hR₁,
      upperTriangular_mul_apply_of_le (upperTriangular_pow hR₂ n) hR₂]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_filter] at hk
      rw [ih hiu hk.2.1 (le_trans hk.2.2 hvm), hEq k v (le_trans hiu hk.2.1) hk.2.2 hvm]
/-- For upper-triangular matrices, `setBatchIntermediatePathSum c R b i j` ($i < j$) depends only
on entries $R_{u, v}$ with $i \le u \le v \le j$ and $(u, v) \ne (i, j)$. -/
theorem setBatchIntermediatePathSum_congr {c : ℕ} {R₁ R₂ : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ}
    (hR₁ : ∀ u v : Fin (c + 1), v < u → R₁ u v = 0) (hR₂ : ∀ u v : Fin (c + 1), v < u → R₂ u v = 0)
    (b : ℕ) {i j : Fin (c + 1)} (hij : i < j)
    (hEq : ∀ u v : Fin (c + 1), i ≤ u → u ≤ v → v ≤ j → (u, v) ≠ (i, j) → R₁ u v = R₂ u v) :
    setBatchIntermediatePathSum c R₁ b i j = setBatchIntermediatePathSum c R₂ b i j := by
  induction b with
  | zero => simp
  | succ n ih =>
    rw [setBatchIntermediatePathSum_succ_of_upperTriangular hR₁ n hij,
      setBatchIntermediatePathSum_succ_of_upperTriangular hR₂ n hij, ih,
      hEq j j (le_of_lt hij) le_rfl le_rfl (fun h ↦ ne_of_gt hij (Prod.mk.inj h).1)]
    congr 1; exact Finset.sum_congr rfl fun m hm ↦ by
      rw [Finset.mem_filter] at hm
      rw [upperTriangular_pow_congr_on_interval hR₁ hR₂
          (fun u v hiu huv hvm ↦ hEq u v hiu huv (le_trans hvm (le_of_lt hm.2.2)) fun heq ↦
            absurd ((Prod.mk.inj heq).2 ▸ hvm) (not_le_of_gt hm.2.2))
          (n + 1) le_rfl (le_of_lt hm.2.1) le_rfl,
        hEq m j (le_of_lt hm.2.1) (le_of_lt hm.2.2) le_rfl
          (fun h ↦ ne_of_gt hm.2.1 (Prod.mk.inj h).1)]
private lemma pow_apply_nonneg_of_nonneg {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hNonneg : ∀ u v : Fin n, 0 ≤ R u v) (k : ℕ) (u v : Fin n) : 0 ≤ (R ^ k) u v := by
  induction k generalizing u v with
  | zero => by_cases huv : u = v <;> simp [huv]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hNonneg u m) (ih m v)
/-- If $R$ is upper-triangular with nonnegative entries, then `setBatchIntermediatePathSum` is
nonnegative for all $i < j$. -/
theorem setBatchIntermediatePathSum_nonneg {c : ℕ} {R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ}
    (hR : ∀ u v : Fin (c + 1), v < u → R u v = 0) (hNonneg : ∀ u v : Fin (c + 1), 0 ≤ R u v)
    (b : ℕ) {i j : Fin (c + 1)} (hij : i < j) : 0 ≤ setBatchIntermediatePathSum c R b i j := by
  induction b with
  | zero => simp
  | succ n ih =>
    rw [setBatchIntermediatePathSum_succ_of_upperTriangular hR n hij]
    exact add_nonneg (mul_nonneg ih (hNonneg j j)) (Finset.sum_nonneg fun m _ ↦
      mul_nonneg (pow_apply_nonneg_of_nonneg hNonneg (n + 1) i m) (hNonneg m j))

/-! ### 2. Entrywise Characterization of the Rate-Matrix Equation -/

/-- For any upper-triangular matrix $R$, the $(i, i)$ diagonal entry of
$Q_1 + R Q_0 + R^{b+1} Q_{-b}$ equals `setBatchCharPoly c b i.1 lam mu alpha (R i i)`. -/
theorem setBatchRateEq_diag_apply_of_upperTriangular {c b : ℕ} {lam mu alpha : ℝ}
    {R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ}
    (hR : ∀ j k : Fin (c + 1), k < j → R j k = 0) (i : Fin (c + 1)) :
    (setBatchHomQ1 c lam + R * setBatchHomQ0 c lam mu alpha +
      R ^ (b + 1) * setBatchHomQDown c mu) i i = setBatchCharPoly c b i.1 lam mu alpha (R i i) := by
  simp only [Matrix.add_apply]
  rw [upperTriangular_mul_diag_apply hR (blockTriangular_setBatchHomQ0 c lam mu alpha),
    upperTriangular_mul_diag_apply (upperTriangular_pow hR (b + 1))
      (blockTriangular_setBatchHomQDown c mu), upperTriangular_pow_diag_apply hR (b + 1) i,
    setBatchHomQ1_apply_self, setBatchHomQ0_apply_self, setBatchHomQDown_apply_self,
    setBatchHomDiagLoss_def, setBatchCharPoly_def]; ring
/-- Every diagonal entry $R_{i, i}$ of an upper-triangular rate matrix solving Eq. (1) is a root
of `setBatchCharPoly`. -/
theorem setBatchCharPoly_diag_eq_zero_of_isSetBatchRateMatrix {c b : ℕ} {lam mu alpha : ℝ}
    {R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ} (hRate : IsSetBatchRateMatrix c b lam mu alpha R)
    (hTri : ∀ j k : Fin (c + 1), k < j → R j k = 0) (i : Fin (c + 1)) :
    setBatchCharPoly c b i.1 lam mu alpha (R i i) = 0 := by
  rw [← setBatchRateEq_diag_apply_of_upperTriangular hTri i,
    (isSetBatchRateMatrix_iff ..).mp hRate, Matrix.zero_apply]
private lemma setBatchHomQ0_apply_split (c : ℕ) (lam mu alpha : ℝ) (j k : Fin (c + 1)) :
    setBatchHomQ0 c lam mu alpha j k =
      (if k = j then -setBatchHomDiagLoss c lam mu alpha j else 0) +
        (if k.1 = j.1 + 1 then ((c - j.1 : ℕ) : ℝ) * alpha else 0) := by
  rw [setBatchHomQ0_apply]; by_cases hkj : k = j
  · subst hkj; simp
  · have hval : k.1 ≠ j.1 := fun h ↦ hkj (Fin.ext h); simp [hkj, hval]
private lemma mul_setBatchHomQ0_apply_of_pos {c : ℕ} {lam mu alpha : ℝ}
    (R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) (i j : Fin (c + 1)) (hj : 0 < j.1) :
    (R * setBatchHomQ0 c lam mu alpha) i j =
      ((c - j.1 + 1 : ℕ) : ℝ) * alpha * R i ⟨j.1 - 1, by omega⟩ -
        setBatchHomDiagLoss c lam mu alpha j * R i j := by
  rw [Matrix.mul_apply]; simp_rw [setBatchHomQ0_apply_split, mul_add, Finset.sum_add_distrib]
  let jP : Fin (c + 1) := ⟨j.1 - 1, by omega⟩
  have hiff : ∀ k : Fin (c + 1), (j.1 = k.1 + 1) ↔ k = jP :=
    fun k ↦ ⟨fun _ ↦ by ext; dsimp [jP]; omega, fun h ↦ by subst h; dsimp [jP]; omega⟩
  have hsub : c - jP.1 = c - j.1 + 1 := by dsimp [jP]; have := Nat.le_of_lt_succ j.2; omega
  simp_rw [hiff]; simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_ite_eq', hsub]; ring
/-- For any matrix $R$ and any $i < j$, the $(i, j)$ entry of $Q_1 + R Q_0 + R^{b+1} Q_{-b}$
expands in terms of $R_{i, j-1}$, the intermediate path sum, and `setBatchOffDiagDenom`. -/
theorem setBatchRateEq_offDiag_apply {c b : ℕ} {lam mu alpha : ℝ}
    (R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) {i j : Fin (c + 1)} (hij : i < j) :
    (setBatchHomQ1 c lam + R * setBatchHomQ0 c lam mu alpha +
      R ^ (b + 1) * setBatchHomQDown c mu) i j =
      ((c - j.1 + 1 : ℕ) : ℝ) * alpha * R i ⟨j.1 - 1, by omega⟩ +
        (j.1 : ℝ) * mu * setBatchIntermediatePathSum c R b i j -
        setBatchOffDiagDenom c b lam mu alpha (R i i) (R j j) j.1 * R i j := by
  simp only [Matrix.add_apply]
  rw [setBatchHomQ1_apply_of_ne (ne_of_lt hij),
    mul_setBatchHomQ0_apply_of_pos R i j (lt_of_le_of_lt (Nat.zero_le i.1) hij),
    setBatchHomQDown_def, Matrix.mul_diagonal, setBatchIntermediatePathSum_def,
    setBatchOffDiagDenom_def, setBatchHomDiagLoss_def]; ring
/-- General off-diagonal formula for $R_{i, j}$ ($i < j$) in any matrix solving Eq. (1). -/
theorem offDiag_apply_of_isSetBatchRateMatrix {c b : ℕ} {lam mu alpha : ℝ}
    {R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ} (hRate : IsSetBatchRateMatrix c b lam mu alpha R)
    {i j : Fin (c + 1)} (hij : i < j)
    (hDen : setBatchOffDiagDenom c b lam mu alpha (R i i) (R j j) j.1 ≠ 0) :
    R i j = (((c - j.1 + 1 : ℕ) : ℝ) * alpha * R i ⟨j.1 - 1, by omega⟩ +
        (j.1 : ℝ) * mu * setBatchIntermediatePathSum c R b i j) /
        setBatchOffDiagDenom c b lam mu alpha (R i i) (R j j) j.1 := by
  have hEq : (setBatchHomQ1 c lam + R * setBatchHomQ0 c lam mu alpha +
      R ^ (b + 1) * setBatchHomQDown c mu) i j = 0 := by
    rw [(isSetBatchRateMatrix_iff ..).mp hRate, Matrix.zero_apply]
  rw [setBatchRateEq_offDiag_apply R hij] at hEq; rw [eq_div_iff hDen]; linarith
/-- Superdiagonal formula for $R_{i, i+1}$ in an upper-triangular rate matrix solving Eq. (1). -/
theorem superDiag_apply_of_isSetBatchRateMatrix {c b : ℕ} {lam mu alpha : ℝ}
    {R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ} (hRate : IsSetBatchRateMatrix c b lam mu alpha R)
    (hTri : ∀ u v : Fin (c + 1), v < u → R u v = 0) {i j : Fin (c + 1)} (hij : j.1 = i.1 + 1)
    (hDen : setBatchOffDiagDenom c b lam mu alpha (R i i) (R j j) j.1 ≠ 0) :
    R i j = (((c - i.1 : ℕ) : ℝ) * alpha * R i i) /
        setBatchOffDiagDenom c b lam mu alpha (R i i) (R j j) j.1 := by
  rw [offDiag_apply_of_isSetBatchRateMatrix hRate (by change i.1 < j.1; omega) hDen,
    setBatchIntermediatePathSum_eq_zero_of_succ hTri b hij, mul_zero, add_zero,
    show (⟨j.1 - 1, by omega⟩ : Fin (c + 1)) = i by ext; dsimp; omega,
    show c - j.1 + 1 = c - i.1 by have := Nat.le_of_lt_succ j.2; omega]
/-- Complete entrywise characterization of $Q_1 + R Q_0 + R^{b+1} Q_{-b} = O$ for upper-triangular
matrices $R$. -/
theorem isSetBatchRateMatrix_iff_entries_of_upperTriangular {c b : ℕ} {lam mu alpha : ℝ}
    {R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ} (hTri : ∀ u v : Fin (c + 1), v < u → R u v = 0)
    (hDen : ∀ i j : Fin (c + 1), i < j →
      setBatchOffDiagDenom c b lam mu alpha (R i i) (R j j) j.1 ≠ 0) :
    IsSetBatchRateMatrix c b lam mu alpha R ↔
      (∀ i : Fin (c + 1), setBatchCharPoly c b i.1 lam mu alpha (R i i) = 0) ∧
      (∀ i j : Fin (c + 1), (hij : i < j) →
        R i j = (((c - j.1 + 1 : ℕ) : ℝ) * alpha * R i ⟨j.1 - 1, by omega⟩ +
            (j.1 : ℝ) * mu * setBatchIntermediatePathSum c R b i j) /
            setBatchOffDiagDenom c b lam mu alpha (R i i) (R j j) j.1) := by
  refine ⟨fun hR ↦ ⟨setBatchCharPoly_diag_eq_zero_of_isSetBatchRateMatrix hR hTri,
      fun i j hij ↦ offDiag_apply_of_isSetBatchRateMatrix hR hij (hDen i j hij)⟩, ?_⟩
  rintro ⟨hDiag, hOff⟩; rw [isSetBatchRateMatrix_iff]; ext i j; rw [Matrix.zero_apply]
  rcases lt_trichotomy j i with hji | rfl | hij
  · simp only [Matrix.add_apply]
    rw [setBatchHomQ1_apply_of_ne (ne_of_gt hji),
      upperTriangular_mul hTri (blockTriangular_setBatchHomQ0 c lam mu alpha) i j hji,
      upperTriangular_mul (upperTriangular_pow hTri (b + 1))
        (blockTriangular_setBatchHomQDown c mu) i j hji, add_zero, add_zero]
  · rw [setBatchRateEq_diag_apply_of_upperTriangular hTri j, hDiag j]
  · rw [setBatchRateEq_offDiag_apply R hij, hOff i j hij, mul_div_cancel₀ _ (hDen i j hij),
      sub_self]

/-! ### 3. Constructive Homogeneous Rate Matrix and Line-325 Counterexample -/

private lemma upperTriStep_eq_of_le {n : ℕ} {f : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ d (u v : Fin n), v.1 ≠ u.1 + (d + 1) → f (d + 1) u v = f d u v)
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {u v : Fin n} (huv : v.1 - u.1 ≤ d₁) : f d₂ u v = f d₁ u v := by
  induction d₂ with
  | zero => rw [Nat.eq_zero_of_le_zero hd]
  | succ d ih =>
    rcases Nat.of_le_succ hd with hle | rfl <;> [rw [h d u v (by omega), ih hle]; rfl]
/-- Step-$d$ diagonal-band approximation building $R$ superdiagonal by superdiagonal from
`setBatchDiagRoot` ($d = 0$) up to offset $d = c$. -/
noncomputable def setBatchRateMatrixStep (c b : ℕ) (lam mu alpha : ℝ) :
    ℕ → Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ
  | 0 => Matrix.diagonal fun i : Fin (c + 1) ↦ setBatchDiagRoot c b i.1 lam mu alpha
  | d + 1 =>
      let Rd := setBatchRateMatrixStep c b lam mu alpha d
      Matrix.of fun i j : Fin (c + 1) ↦
        if h : j.1 = i.1 + (d + 1) then
          (((c - j.1 + 1 : ℕ) : ℝ) * alpha * Rd i ⟨j.1 - 1, by omega⟩ +
            (j.1 : ℝ) * mu * setBatchIntermediatePathSum c Rd b i j) /
            setBatchOffDiagDenom c b lam mu alpha (Rd i i) (Rd j j) j.1
        else Rd i j
/-- The constructive upper-triangular homogeneous rate matrix $R$ on `Fin (c + 1)`. -/
noncomputable def setBatchRateMatrix (c b : ℕ) (lam mu alpha : ℝ) :
    Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ := setBatchRateMatrixStep c b lam mu alpha c
theorem setBatchRateMatrix_def (c b : ℕ) (lam mu alpha : ℝ) :
    setBatchRateMatrix c b lam mu alpha = setBatchRateMatrixStep c b lam mu alpha c := by rfl
private lemma setBatchRateMatrixStep_eq_of_le (c b : ℕ) (lam mu alpha : ℝ)
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {u v : Fin (c + 1)} (huv : v.1 - u.1 ≤ d₁) :
    setBatchRateMatrixStep c b lam mu alpha d₂ u v =
      setBatchRateMatrixStep c b lam mu alpha d₁ u v :=
  upperTriStep_eq_of_le (fun _ _ _ hne ↦ by simp [setBatchRateMatrixStep, hne]) hd huv
private lemma setBatchRateMatrixStep_upperTriangular (c b : ℕ) (lam mu alpha : ℝ) (d : ℕ) :
    ∀ u v : Fin (c + 1), v < u → setBatchRateMatrixStep c b lam mu alpha d u v = 0 :=
  fun u v huv ↦ by
    rw [setBatchRateMatrixStep_eq_of_le c b lam mu alpha (Nat.zero_le d)
      (by have : v.1 < u.1 := huv; omega)]
    simp [setBatchRateMatrixStep, ne_of_gt huv]
/-- `setBatchRateMatrix c b lam mu alpha` is upper-triangular. -/
theorem blockTriangular_setBatchRateMatrix (c b : ℕ) (lam mu alpha : ℝ) :
    (setBatchRateMatrix c b lam mu alpha).BlockTriangular id :=
  setBatchRateMatrixStep_upperTriangular c b lam mu alpha c
/-- The $(i, i)$ diagonal entry of `setBatchRateMatrix` is `setBatchDiagRoot`. -/
@[simp, grind =]
theorem setBatchRateMatrix_diag_apply (c b : ℕ) (lam mu alpha : ℝ) (i : Fin (c + 1)) :
    setBatchRateMatrix c b lam mu alpha i i = setBatchDiagRoot c b i.1 lam mu alpha := by
  rw [setBatchRateMatrix_def,
    setBatchRateMatrixStep_eq_of_le c b lam mu alpha (Nat.zero_le c) (by omega)]
  simp [setBatchRateMatrixStep]
private lemma setBatchOffDiagDenom_diagRoots_pos {c b : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b : ℝ) * mu) {i j : Fin (c + 1)} (hij : i < j) :
    0 < setBatchOffDiagDenom c b lam mu alpha (setBatchDiagRoot c b i.1 lam mu alpha)
      (setBatchDiagRoot c b j.1 lam mu alpha) j.1 :=
  setBatchOffDiagDenom_pos (by have : i.1 < j.1 := hij; omega) hb hmu (le_of_lt halpha)
    (le_of_lt (setBatchDiagRoot_pos hc hb (Nat.le_of_lt_succ i.2) hlam hmu halpha hstab))
    (setBatchDiagRoot_lt_one hc hb (Nat.le_of_lt_succ i.2) hlam hmu halpha hstab)
    (le_of_lt (setBatchDiagRoot_pos hc hb (Nat.le_of_lt_succ j.2) hlam hmu halpha hstab))
    (setBatchDiagRoot_lt_one hc hb (Nat.le_of_lt_succ j.2) hlam hmu halpha hstab)
    (setBatchCharPoly_setBatchDiagRoot hc hb (Nat.le_of_lt_succ j.2) hlam hmu halpha hstab)
/-- For every $i < j$, `setBatchRateMatrix` satisfies the repaired off-diagonal recursion. -/
theorem setBatchRateMatrix_offDiag_apply (c b : ℕ) (lam mu alpha : ℝ)
    {i j : Fin (c + 1)} (hij : i < j) :
    setBatchRateMatrix c b lam mu alpha i j =
      (((c - j.1 + 1 : ℕ) : ℝ) * alpha * setBatchRateMatrix c b lam mu alpha i ⟨j.1 - 1, by omega⟩ +
        (j.1 : ℝ) * mu *
          setBatchIntermediatePathSum c (setBatchRateMatrix c b lam mu alpha) b i j) /
        setBatchOffDiagDenom c b lam mu alpha (setBatchRateMatrix c b lam mu alpha i i)
          (setBatchRateMatrix c b lam mu alpha j j) j.1 := by
  let d := j.1 - i.1 - 1; have hij_val : i.1 < j.1 := hij
  have hdc : d + 1 ≤ c := by have := Nat.le_of_lt_succ j.2; omega
  have hjd : j.1 = i.1 + (d + 1) := by omega
  rw [show setBatchRateMatrix c b lam mu alpha i j =
      setBatchRateMatrixStep c b lam mu alpha (d + 1) i j from
    setBatchRateMatrixStep_eq_of_le c b lam mu alpha hdc (by omega)]
  simp only [setBatchRateMatrixStep, Matrix.of_apply, eq_true hjd, ↓reduceDIte]
  have hAg : ∀ u v : Fin (c + 1), i ≤ u → u ≤ v → v ≤ j → (u, v) ≠ (i, j) →
      setBatchRateMatrixStep c b lam mu alpha d u v = setBatchRateMatrix c b lam mu alpha u v :=
    fun u v hiu _ hvj hne ↦ by
      have hdiff : v.1 - u.1 ≤ d := by
        have h1 : i.1 ≤ u.1 := hiu; have h2 : v.1 ≤ j.1 := hvj
        have : ¬(u.1 = i.1 ∧ v.1 = j.1) := fun ⟨hu, hv⟩ ↦ hne (Prod.ext (Fin.ext hu) (Fin.ext hv))
        omega
      rw [setBatchRateMatrix_def]
      exact (setBatchRateMatrixStep_eq_of_le c b lam mu alpha (Nat.le_of_succ_le hdc) hdiff).symm
  rw [hAg i ⟨j.1 - 1, by omega⟩ le_rfl (by change i.1 ≤ j.1 - 1; omega)
      (by change j.1 - 1 ≤ j.1; omega)
      (fun h ↦ by have : j.1 - 1 = j.1 := congrArg Fin.val (Prod.mk.inj h).2; omega),
    hAg i i le_rfl le_rfl (le_of_lt hij) (fun h ↦ ne_of_lt hij (Prod.mk.inj h).2),
    hAg j j (le_of_lt hij) le_rfl le_rfl (fun h ↦ ne_of_gt hij (Prod.mk.inj h).1),
    setBatchIntermediatePathSum_congr (setBatchRateMatrixStep_upperTriangular c b lam mu alpha d)
      (blockTriangular_setBatchRateMatrix c b lam mu alpha) b hij hAg]
/-- Under the standing hypotheses ($c, b \ge 1, \lambda, \mu, \alpha > 0, \lambda < c b \mu$),
`setBatchRateMatrix c b lam mu alpha` satisfies $Q_1 + R Q_0 + R^{b+1} Q_{-b} = O$. -/
theorem isSetBatchRateMatrix_setBatchRateMatrix {c b : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b : ℝ) * mu) :
    IsSetBatchRateMatrix c b lam mu alpha (setBatchRateMatrix c b lam mu alpha) := by
  rw [isSetBatchRateMatrix_iff_entries_of_upperTriangular
    (blockTriangular_setBatchRateMatrix c b lam mu alpha) fun i j hij ↦ by
      rw [setBatchRateMatrix_diag_apply, setBatchRateMatrix_diag_apply]
      exact ne_of_gt (setBatchOffDiagDenom_diagRoots_pos hc hb hlam hmu halpha hstab hij)]
  exact ⟨fun i ↦ by
    rw [setBatchRateMatrix_diag_apply]
    exact setBatchCharPoly_setBatchDiagRoot hc hb (Nat.le_of_lt_succ i.2) hlam hmu halpha hstab,
    fun i j hij ↦ setBatchRateMatrix_offDiag_apply c b lam mu alpha hij⟩
/-- Under the standing hypotheses, every entry of `setBatchRateMatrix` on or above the diagonal
($i \le j$) is strictly positive. -/
theorem setBatchRateMatrix_pos_of_le {c b : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b : ℝ) * mu) {i j : Fin (c + 1)} (hij : i ≤ j) :
    0 < setBatchRateMatrix c b lam mu alpha i j := by
  let S := setBatchRateMatrixStep c b lam mu alpha
  have hStep : ∀ d, d ≤ c → (∀ u v, 0 ≤ S d u v) ∧ (∀ u v, u ≤ v → v.1 - u.1 ≤ d → 0 < S d u v) :=
    fun d ↦ by
      induction d with
      | zero =>
        intro _; refine ⟨fun u v ↦ ?_, fun u v huv hdiff ↦ ?_⟩
        · by_cases h : u = v
          · subst h; simp only [S, setBatchRateMatrixStep, Matrix.diagonal_apply_eq]
            exact le_of_lt (setBatchDiagRoot_pos hc hb (Nat.le_of_lt_succ u.2)
              hlam hmu halpha hstab)
          · simp [S, setBatchRateMatrixStep, Matrix.diagonal_apply_ne _ h]
        · have h : u = v := Fin.ext (by have : u.1 ≤ v.1 := huv; omega); subst h
          simp only [S, setBatchRateMatrixStep, Matrix.diagonal_apply_eq]
          exact setBatchDiagRoot_pos hc hb (Nat.le_of_lt_succ u.2) hlam hmu halpha hstab
      | succ d ih =>
        intro hdc; obtain ⟨hNN, hPosD⟩ := ih (Nat.le_of_succ_le hdc)
        have hPos : ∀ u v : Fin (c + 1), v.1 = u.1 + (d + 1) → 0 < S (d + 1) u v := fun u v huv ↦ by
          simp only [S, setBatchRateMatrixStep, Matrix.of_apply, eq_true huv, ↓reduceDIte]
          have hlt : u < v := by change u.1 < v.1; omega
          have hA : 0 < ((c - v.1 + 1 : ℕ) : ℝ) * alpha * S d u ⟨v.1 - 1, by omega⟩ :=
            mul_pos (mul_pos (Nat.cast_pos.mpr (by have := Nat.le_of_lt_succ v.2; omega)) halpha)
              (hPosD u ⟨v.1 - 1, by omega⟩ (by change u.1 ≤ v.1 - 1; omega) (by dsimp; omega))
          have hP : 0 ≤ (v.1 : ℝ) * mu * setBatchIntermediatePathSum c (S d) b u v :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hmu))
              (setBatchIntermediatePathSum_nonneg
                (setBatchRateMatrixStep_upperTriangular c b lam mu alpha d) hNN b hlt)
          have hdg : ∀ w : Fin (c + 1), setBatchRateMatrixStep c b lam mu alpha d w w =
              setBatchDiagRoot c b w.1 lam mu alpha := fun w ↦ by
            rw [setBatchRateMatrixStep_eq_of_le c b lam mu alpha (Nat.zero_le d) (by omega)]
            simp [setBatchRateMatrixStep]
          rw [hdg u, hdg v]
          exact div_pos (by linarith)
            (setBatchOffDiagDenom_diagRoots_pos hc hb hlam hmu halpha hstab hlt)
        refine ⟨fun u v ↦ ?_, fun u v huv hdiff ↦ ?_⟩ <;> by_cases h : v.1 = u.1 + (d + 1)
        · exact le_of_lt (hPos u v h)
        · simp only [S, setBatchRateMatrixStep, Matrix.of_apply, eq_false h, ↓reduceDIte]
          exact hNN u v
        · exact hPos u v h
        · simp only [S, setBatchRateMatrixStep, Matrix.of_apply, eq_false h, ↓reduceDIte]
          exact hPosD u v huv (by have : u.1 ≤ v.1 := huv; omega)
  exact (hStep c le_rfl).2 i j hij (by have := Nat.le_of_lt_succ j.2; omega)
/-- Under the standing hypotheses, every entry of `setBatchRateMatrix` is nonnegative. -/
theorem setBatchRateMatrix_nonneg {c b : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b : ℝ) * mu) (i j : Fin (c + 1)) :
    0 ≤ setBatchRateMatrix c b lam mu alpha i j := by
  by_cases hij : i ≤ j
  · exact le_of_lt (setBatchRateMatrix_pos_of_le hc hb hlam hmu halpha hstab hij)
  · rw [blockTriangular_setBatchRateMatrix c b lam mu alpha (lt_of_not_ge hij)]
/-- Concrete $3 \times 3$ test matrix on `Fin 3` for $c = 2, b = 1, \lambda = 1, \mu = 2,
\alpha = 1$ whose $(0, 2)$ entry uses the denominator with $r_{1, 1}^k$ in place of $r_{2, 2}^k$. -/
noncomputable def setBatchLiteralLine325Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  let R := setBatchRateMatrix 2 1 1 2 1
  Matrix.of fun i j : Fin 3 ↦
    if i = 0 ∧ j = 2 then
      (((2 - 2 + 1 : ℕ) : ℝ) * 1 * R 0 1 + (2 : ℝ) * 2 * setBatchIntermediatePathSum 2 R 1 0 2) /
        setBatchOffDiagDenom 2 1 1 2 1 (R 0 0) (R 1 1) 2
    else R i j
/-- Concrete counterexample for the off-diagonal denominator typo ($c = 2, b = 1, \lambda = 1,
\mu = 2, \alpha = 1$): `setBatchRateMatrix 2 1 1 2 1` solves $Q_1 + R Q_0 + R^2 Q_{-1} = O$,
whereas `setBatchLiteralLine325Matrix` has a nonzero $(0, 2)$ residual and fails
`IsSetBatchRateMatrix 2 1 1 2 1`. -/
theorem setBatch_line325_literal_denom_counterexample :
    IsSetBatchRateMatrix 2 1 1 2 1 (setBatchRateMatrix 2 1 1 2 1) ∧
    (setBatchHomQ1 2 1 + setBatchLiteralLine325Matrix * setBatchHomQ0 2 1 2 1 +
      setBatchLiteralLine325Matrix ^ 2 * setBatchHomQDown 2 2) 0 2 ≠ 0 ∧
    ¬ IsSetBatchRateMatrix 2 1 1 2 1 setBatchLiteralLine325Matrix := by
  have hc := Nat.two_pos; have hb := Nat.one_pos
  have h1 : (0 : ℝ) < 1 := zero_lt_one; have h2 : (0 : ℝ) < 2 := zero_lt_two
  have hstab : (1 : ℝ) < ((2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * 2 := by norm_num
  let R := setBatchRateMatrix 2 1 1 2 1
  let num := ((2 - 2 + 1 : ℕ) : ℝ) * 1 * R 0 1 + (2 : ℝ) * 2 * setBatchIntermediatePathSum 2 R 1 0 2
  let den2 := setBatchOffDiagDenom 2 1 1 2 1 (R 0 0) (R 2 2) 2
  let den1 := setBatchOffDiagDenom 2 1 1 2 1 (R 0 0) (R 1 1) 2
  have hTri : ∀ u v : Fin 3, v < u → setBatchLiteralLine325Matrix u v = 0 := fun u v huv ↦ by
    have hn : ¬(u = 0 ∧ v = 2) := by rintro ⟨rfl, rfl⟩; exact absurd huv (by decide)
    simp only [setBatchLiteralLine325Matrix, Matrix.of_apply, hn, ↓reduceIte]
    exact blockTriangular_setBatchRateMatrix 2 1 1 2 1 huv
  have hEq : ∀ u v : Fin 3, (0 : Fin 3) ≤ u → u ≤ v → v ≤ (2 : Fin 3) →
      (u, v) ≠ ((0 : Fin 3), (2 : Fin 3)) → setBatchLiteralLine325Matrix u v = R u v :=
    fun u v _ _ _ hne ↦ by
      have hn : ¬(u = 0 ∧ v = 2) := fun h ↦ hne (Prod.ext h.1 h.2)
      simp [setBatchLiteralLine325Matrix, R, hn]
  have hRes : (setBatchHomQ1 2 1 + setBatchLiteralLine325Matrix * setBatchHomQ0 2 1 2 1 +
      setBatchLiteralLine325Matrix ^ 2 * setBatchHomQDown 2 2) 0 2 = num - den2 * (num / den1) := by
    change (setBatchHomQ1 2 1 + setBatchLiteralLine325Matrix * setBatchHomQ0 2 1 2 1 +
      setBatchLiteralLine325Matrix ^ (1 + 1) * setBatchHomQDown 2 2) 0 2 = _
    rw [setBatchRateEq_offDiag_apply setBatchLiteralLine325Matrix (i := (0 : Fin 3))
      (j := (2 : Fin 3)) (by decide), show (⟨(2 : Fin 3).1 - 1, by omega⟩ : Fin 3) = 1 from rfl,
      hEq 0 1 le_rfl (by decide) (by decide) (by decide),
      setBatchIntermediatePathSum_congr hTri (blockTriangular_setBatchRateMatrix 2 1 1 2 1) 1
        (by decide) hEq, hEq 0 0 le_rfl le_rfl (by decide) (by decide),
      hEq 2 2 (by decide) le_rfl le_rfl (by decide),
      show setBatchLiteralLine325Matrix 0 2 = num / den1 by
        simp [setBatchLiteralLine325Matrix, num, den1, R]]
    dsimp only [num, den2, R]; norm_num
  have hNum_pos : 0 < num := by
    have h01 := setBatchRateMatrix_pos_of_le hc hb h1 h2 h1 hstab (i := 0) (j := 1) (by decide)
    have hP := setBatchIntermediatePathSum_nonneg (blockTriangular_setBatchRateMatrix 2 1 1 2 1)
      (setBatchRateMatrix_nonneg hc hb h1 h2 h1 hstab) 1 (i := (0 : Fin 3)) (j := 2) (by decide)
    dsimp only [num, R]; rw [show ((2 - 2 + 1 : ℕ) : ℝ) * 1 = 1 by norm_num]; linarith
  have hr00 : setBatchDiagRoot 2 1 0 1 2 1 = 1 / 3 := Eq.symm <| eq_setBatchDiagRoot_of_mem_Ioo
    hc hb (by decide) h1 h2 h1 hstab ⟨by norm_num, by norm_num⟩
    (by rw [setBatchCharPoly_def]; norm_num)
  have hr22 : setBatchDiagRoot 2 1 2 1 2 1 = 1 / 4 := Eq.symm <| eq_setBatchDiagRoot_of_mem_Ioo
    hc hb (by decide) h1 h2 h1 hstab ⟨by norm_num, by norm_num⟩
    (by rw [setBatchCharPoly_def]; norm_num)
  have hchar1 := setBatchCharPoly_setBatchDiagRoot (i := 1) hc hb (by decide) h1 h2 h1 hstab
  have hDen1_pos : 0 < den1 := by
    have h1_lt : setBatchDiagRoot 2 1 1 1 2 1 < 3 / 4 := by
      have := setBatchDiagRoot_lt_one (i := 1) hc hb (by decide) h1 h2 h1 hstab
      rw [setBatchCharPoly_def] at hchar1; norm_num at hchar1; nlinarith
    dsimp only [den1, R]; rw [setBatchOffDiagDenom_def, show (1 + 1 : ℕ) = 2 from rfl,
      Finset.sum_range_succ, Finset.sum_range_one]; norm_num [hr00]; linarith
  have hRes_ne : (setBatchHomQ1 2 1 + setBatchLiteralLine325Matrix * setBatchHomQ0 2 1 2 1 +
      setBatchLiteralLine325Matrix ^ 2 * setBatchHomQDown 2 2) 0 2 ≠ 0 := fun hZ ↦ by
    rw [hRes] at hZ; have hS : den2 * (num / den1) = num := by linarith
    rw [← mul_div_assoc, div_eq_iff (ne_of_gt hDen1_pos), mul_comm num den1] at hS
    have hD := mul_right_cancel₀ (ne_of_gt hNum_pos) hS
    dsimp only [den2, den1, R] at hD; rw [setBatchOffDiagDenom_def, setBatchOffDiagDenom_def] at hD
    simp only [show (1 + 1 : ℕ) = 2 from rfl, Finset.sum_range_succ] at hD; norm_num at hD
    rw [← hD, hr22, setBatchCharPoly_def] at hchar1; norm_num at hchar1
  exact ⟨isSetBatchRateMatrix_setBatchRateMatrix hc hb h1 h2 h1 hstab, hRes_ne, fun hR ↦
    hRes_ne (by rw [(isSetBatchRateMatrix_iff ..).mp hR, Matrix.zero_apply])⟩

/-! ### 4. Explicit Upper-Triangular Inverse $(I - R)^{-1}$, Spectral Radius, and Neumann Series -/

/-- Step-$d$ diagonal-band approximation building the upper-triangular inverse $(I - R)^{-1}$
superdiagonal by superdiagonal from $d = 0$ up to offset $n$. -/
noncomputable def upperTriOneSubInvStep {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => Matrix.diagonal fun i : Fin n ↦ (1 - R i i)⁻¹
  | d + 1 =>
      let Ud := upperTriOneSubInvStep R d
      Matrix.of fun i j : Fin n ↦
        if j.1 = i.1 + (d + 1) then
          (1 - R i i)⁻¹ * ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k ≤ j), R i k * Ud k j
        else Ud i j
/-- Explicit upper-triangular inverse $(I - R)^{-1}$ for an upper-triangular real matrix $R$
whose diagonal entries are strictly less than $1$. -/
noncomputable def upperTriOneSubInv {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := upperTriOneSubInvStep R n
theorem upperTriOneSubInv_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    upperTriOneSubInv R = upperTriOneSubInvStep R n := by rfl
private lemma upperTriOneSubInvStep_eq_of_le {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {u v : Fin n} (huv : v.1 - u.1 ≤ d₁) :
    upperTriOneSubInvStep R d₂ u v = upperTriOneSubInvStep R d₁ u v :=
  upperTriStep_eq_of_le (fun _ _ _ hne ↦ by simp [upperTriOneSubInvStep, hne]) hd huv
/-- `upperTriOneSubInv R` is upper-triangular. -/
theorem blockTriangular_upperTriOneSubInv {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    (upperTriOneSubInv R).BlockTriangular id := fun u v huv ↦ by
  rw [upperTriOneSubInv_def, upperTriOneSubInvStep_eq_of_le R (Nat.zero_le n)
    (by have : v.1 < u.1 := huv; omega)]
  exact Matrix.diagonal_apply_ne _ (ne_of_gt (show v < u from huv))
/-- The $(i, i)$ diagonal entry of `upperTriOneSubInv R` is $(1 - R_{i, i})^{-1}$. -/
@[simp, grind =]
theorem upperTriOneSubInv_diag_apply {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    upperTriOneSubInv R i i = (1 - R i i)⁻¹ := by
  rw [upperTriOneSubInv_def, upperTriOneSubInvStep_eq_of_le R (Nat.zero_le n) (by omega)]
  simp [upperTriOneSubInvStep]
/-- For $i < j$, `upperTriOneSubInv R i j` satisfies
$(1 - R_{i, i})^{-1} \sum_{i < k \le j} R_{i, k} U_{k, j}$. -/
theorem upperTriOneSubInv_offDiag_apply {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    {i j : Fin n} (hij : i < j) :
    upperTriOneSubInv R i j = (1 - R i i)⁻¹ *
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k ≤ j),
        R i k * upperTriOneSubInv R k j := by
  let d := j.1 - i.1 - 1; have hij_val : i.1 < j.1 := hij
  have hdn : d + 1 ≤ n := by have : j.1 < n := j.2; omega
  rw [upperTriOneSubInv_def, upperTriOneSubInvStep_eq_of_le R hdn (by omega)]
  simp only [upperTriOneSubInvStep, Matrix.of_apply, eq_true (by omega : j.1 = i.1 + (d + 1)),
    ↓reduceIte]
  congr 1; exact Finset.sum_congr rfl fun k hk ↦ by
    rw [Finset.mem_filter] at hk
    have : i.1 < k.1 := hk.2.1; have : k.1 ≤ j.1 := hk.2.2
    rw [upperTriOneSubInvStep_eq_of_le R (Nat.le_of_succ_le hdn) (by omega)]
/-- If $R$ is entrywise nonnegative with all diagonal entries $< 1$, then `upperTriOneSubInv R` is
entrywise nonnegative. -/
theorem upperTriOneSubInv_nonneg {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hNonneg : ∀ i j : Fin n, 0 ≤ R i j) (hDiag : ∀ i : Fin n, R i i < 1) (i j : Fin n) :
    0 ≤ upperTriOneSubInv R i j := by
  have hStep : ∀ d : ℕ, ∀ u v : Fin n, 0 ≤ upperTriOneSubInvStep R d u v := fun d ↦ by
    induction d with
    | zero =>
      intro u v; by_cases huv : u = v
      · subst huv; simp only [upperTriOneSubInvStep, Matrix.diagonal_apply_eq]
        exact inv_nonneg.mpr (sub_nonneg.mpr (le_of_lt (hDiag u)))
      · simp [upperTriOneSubInvStep, Matrix.diagonal_apply_ne _ huv]
    | succ d ih =>
      intro u v; by_cases huv : v.1 = u.1 + (d + 1)
      · simp only [upperTriOneSubInvStep, Matrix.of_apply, eq_true huv, ↓reduceIte]
        exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (le_of_lt (hDiag u))))
          (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hNonneg u k) (ih k v))
      · simp only [upperTriOneSubInvStep, Matrix.of_apply, eq_false huv, ↓reduceIte]; exact ih u v
  exact hStep n i j
/-- If $R$ is upper-triangular with all diagonal entries $< 1$, then
$(I - R) \cdot \mathrm{upperTriOneSubInv}(R) = I$. -/
theorem one_sub_mul_upperTriOneSubInv {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hTri : ∀ u v : Fin n, v < u → R u v = 0) (hDiag : ∀ i : Fin n, R i i < 1) :
    (1 - R) * upperTriOneSubInv R = 1 := by
  set U := upperTriOneSubInv R
  have hUTri : ∀ u v : Fin n, v < u → U u v = 0 := blockTriangular_upperTriOneSubInv R
  ext i j; rw [sub_mul, one_mul, Matrix.sub_apply, upperTriangular_mul_apply_of_le hTri hUTri]
  rcases lt_trichotomy j i with hji | rfl | hij
  · rw [Matrix.one_apply_ne (ne_of_gt hji), hUTri i j hji, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_filter] at hk; exact absurd (le_trans hk.2.1 hk.2.2) (not_le_of_gt hji)
  · rw [Matrix.one_apply_eq, show Finset.univ.filter (fun k : Fin n ↦ j ≤ k ∧ k ≤ j) = {j} by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩,
      Finset.sum_singleton, show U j j - R j j * U j j = (1 - R j j) * (1 - R j j)⁻¹ by
        rw [show U j j = (1 - R j j)⁻¹ from upperTriOneSubInv_diag_apply R j]; ring,
      mul_inv_cancel₀ (sub_ne_zero.mpr (ne_of_gt (hDiag j)))]
  · rw [Matrix.one_apply_ne (ne_of_lt hij),
      ← Finset.add_sum_erase _ _ (by simp [le_of_lt hij] : i ∈ _),
      show (Finset.univ.filter (fun k : Fin n ↦ i ≤ k ∧ k ≤ j)).erase i =
          Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k ≤ j) by
        ext k; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hki, hik, hkj⟩ ↦ ⟨lt_of_le_of_ne hik (Ne.symm hki), hkj⟩,
          fun ⟨hik, hkj⟩ ↦ ⟨ne_of_gt hik, le_of_lt hik, hkj⟩⟩]
    set S := ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k ≤ j), R i k * U k j
    rw [show U i j - (R i i * U i j + S) = ((1 - R i i) * (1 - R i i)⁻¹) * S - S by
        rw [show U i j = (1 - R i i)⁻¹ * S from upperTriOneSubInv_offDiag_apply R hij]; ring,
      mul_inv_cancel₀ (sub_ne_zero.mpr (ne_of_gt (hDiag i))), one_mul, sub_self]
private lemma setBatchRateMatrix_diag_lt_one {c b : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b : ℝ) * mu) (i : Fin (c + 1)) :
    setBatchRateMatrix c b lam mu alpha i i < 1 := by
  rw [setBatchRateMatrix_diag_apply]
  exact setBatchDiagRoot_lt_one hc hb (Nat.le_of_lt_succ i.2) hlam hmu halpha hstab
private lemma setBatchRateMatrix_one_sub_inv_spec {c b : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b : ℝ) * mu) :
    (1 - setBatchRateMatrix c b lam mu alpha) *
        upperTriOneSubInv (setBatchRateMatrix c b lam mu alpha) = 1 ∧
      ∀ i j, 0 ≤ upperTriOneSubInv (setBatchRateMatrix c b lam mu alpha) i j :=
  ⟨one_sub_mul_upperTriOneSubInv (blockTriangular_setBatchRateMatrix c b lam mu alpha)
      (setBatchRateMatrix_diag_lt_one hc hb hlam hmu halpha hstab),
    upperTriOneSubInv_nonneg (setBatchRateMatrix_nonneg hc hb hlam hmu halpha hstab)
      (setBatchRateMatrix_diag_lt_one hc hb hlam hmu halpha hstab)⟩
/-- Under the standing hypotheses, $(I - R)^{-1} = \mathrm{upperTriOneSubInv}(R)$. -/
theorem inv_one_sub_setBatchRateMatrix {c b : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b : ℝ) * mu) :
    (1 - setBatchRateMatrix c b lam mu alpha)⁻¹ =
      upperTriOneSubInv (setBatchRateMatrix c b lam mu alpha) :=
  Matrix.inv_eq_right_inv (setBatchRateMatrix_one_sub_inv_spec hc hb hlam hmu halpha hstab).1
/-- Under the standing hypotheses, the real spectral radius of `setBatchRateMatrix` is $< 1$. -/
theorem realSpectralRadius_setBatchRateMatrix_lt_one {c b : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b : ℝ) * mu) :
    (setBatchRateMatrix c b lam mu alpha).realSpectralRadius < 1 :=
  let h := setBatchRateMatrix_one_sub_inv_spec hc hb hlam hmu halpha hstab
  Matrix.realSpectralRadius_lt_one_of_one_sub_mul_eq_one_of_nonneg
    (setBatchRateMatrix_nonneg hc hb hlam hmu halpha hstab) h.1 h.2
/-- Under the standing hypotheses, $\sum_{k=0}^\infty R^k = (I - R)^{-1}$. -/
theorem hasSum_setBatchRateMatrix_pow {c b : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b : ℝ) * mu) :
    HasSum (fun k : ℕ ↦ (setBatchRateMatrix c b lam mu alpha) ^ k)
      (1 - setBatchRateMatrix c b lam mu alpha)⁻¹ := by
  have h := setBatchRateMatrix_one_sub_inv_spec hc hb hlam hmu halpha hstab
  rw [inv_one_sub_setBatchRateMatrix hc hb hlam hmu halpha hstab]
  exact Matrix.hasSum_pow_of_one_sub_mul_eq_one_of_nonneg
    (setBatchRateMatrix_nonneg hc hb hlam hmu halpha hstab) h.1 h.2
/-- Under the standing hypotheses, every entry of $(I - R)^{-1}$ is nonnegative. -/
theorem one_sub_setBatchRateMatrix_inv_nonneg {c b : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b : ℝ) * mu) (i j : Fin (c + 1)) :
    0 ≤ (1 - setBatchRateMatrix c b lam mu alpha)⁻¹ i j := by
  rw [inv_one_sub_setBatchRateMatrix hc hb hlam hmu halpha hstab]
  exact (setBatchRateMatrix_one_sub_inv_spec hc hb hlam hmu halpha hstab).2 i j

/-! ### 5. Probabilistic Flow-Balance Identity -/

private lemma one_sub_mul_sum_pow_succ {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (b : ℕ) :
    (1 - R) * ∑ k ∈ Finset.range b, R ^ (k + 1) = R - R ^ (b + 1) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']; abel
/-- Probabilistic flow-balance identity:
$(\sum_{k=1}^b R^k) Q_{-b} \mathbf{1} = \lambda \mathbf{1}$. -/
theorem sum_pow_mul_setBatchHomQDown_mulVec_one {c b : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b : ℝ) * mu) :
    ((∑ k ∈ Finset.range b, (setBatchRateMatrix c b lam mu alpha) ^ (k + 1)) *
        setBatchHomQDown c mu) *ᵥ (1 : Fin (c + 1) → ℝ) = lam • (1 : Fin (c + 1) → ℝ) := by
  set R := setBatchRateMatrix c b lam mu alpha; set Q1 := setBatchHomQ1 c lam
  set Q0 := setBatchHomQ0 c lam mu alpha; set Qd := setBatchHomQDown c mu
  let e : Fin (c + 1) → ℝ := 1
  have hGen : Q0 *ᵥ e = -(Q1 *ᵥ e + Qd *ᵥ e) := by
    have h0 := mulVec_one_setBatchHomGenerator c lam mu alpha
    change (Q1 + Q0 + Qd) *ᵥ e = 0 at h0; rw [Matrix.add_mulVec, Matrix.add_mulVec] at h0
    ext i; have hi := congr_fun h0 i; simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at hi ⊢
    linarith
  have hRate_e : (Q1 + R * Q0 + R ^ (b + 1) * Qd) *ᵥ e = 0 := by
    rw [(isSetBatchRateMatrix_iff ..).mp
      (isSetBatchRateMatrix_setBatchRateMatrix hc hb hlam hmu halpha hstab), Matrix.zero_mulVec]
  rw [Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hGen, Matrix.mulVec_neg, Matrix.mulVec_add] at hRate_e
  have hTel : (1 - R) *ᵥ (((∑ k ∈ Finset.range b, R ^ (k + 1)) * Qd) *ᵥ e) =
      (1 - R) *ᵥ (Q1 *ᵥ e) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, one_sub_mul_sum_pow_succ, ← Matrix.mulVec_mulVec,
      Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    ext i; have hi := congr_fun hRate_e i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Pi.sub_apply] at hi ⊢; linarith
  have hF := congr_arg (fun v ↦ upperTriOneSubInv R *ᵥ v) hTel
  rwa [Matrix.mulVec_mulVec (v := ((∑ k ∈ Finset.range b, R ^ (k + 1)) * Qd) *ᵥ e),
    Matrix.mulVec_mulVec (v := Q1 *ᵥ e),
    mul_eq_one_comm.mp (setBatchRateMatrix_one_sub_inv_spec hc hb hlam hmu halpha hstab).1,
    Matrix.one_mulVec, Matrix.one_mulVec, show Q1 *ᵥ e = lam • e by
      rw [show Q1 = lam • (1 : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) from setBatchHomQ1_def c lam,
        Matrix.smul_mulVec, Matrix.one_mulVec]] at hF

/-! ### 6. Minimality of `setBatchRateMatrix` Among Nonnegative Solutions -/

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
      (pow_apply_nonneg_of_nonneg (fun u v ↦ le_trans (hA0 u v) (hAB u v)) k) hAB ih i j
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
private noncomputable def negQ0Shift (c : ℕ) (lam mu alpha : ℝ) :
    Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ := Matrix.of fun j k : Fin (c + 1) ↦
  if k.1 = j.1 + 1 then ((c - j.1 : ℕ) : ℝ) * alpha / setBatchHomDiagLoss c lam mu alpha j else 0
private noncomputable def negSetBatchHomQ0Inv (c : ℕ) (lam mu alpha : ℝ) :
    Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ := upperTriOneSubInv (negQ0Shift c lam mu alpha) *
  Matrix.diagonal fun j : Fin (c + 1) ↦ (setBatchHomDiagLoss c lam mu alpha j)⁻¹
private lemma neg_setBatchHomQ0_mul_inv {c : ℕ} {lam mu alpha : ℝ}
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) :
    (-setBatchHomQ0 c lam mu alpha) * negSetBatchHomQ0Inv c lam mu alpha = 1 := by
  let q := setBatchHomDiagLoss c lam mu alpha
  have hq : ∀ j, 0 < q j := setBatchHomDiagLoss_pos hlam hmu halpha
  have hFac : -setBatchHomQ0 c lam mu alpha =
      Matrix.diagonal q * (1 - negQ0Shift c lam mu alpha) := by
    ext j k; rw [Matrix.neg_apply, setBatchHomQ0_apply, Matrix.diagonal_mul, Matrix.sub_apply]
    by_cases hjk : k.1 = j.1
    · have heq : j = k := Fin.ext hjk.symm; subst heq; simp [negQ0Shift, q]
    · rw [Matrix.one_apply_ne (fun h ↦ hjk (congrArg Fin.val h.symm)),
        ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
      by_cases hs : k.1 = j.1 + 1
      · simp only [hs, ↓reduceIte, negQ0Shift, Matrix.of_apply, zero_sub, mul_neg]
        rw [mul_div_cancel₀ _ (ne_of_gt (hq j))]
      · simp [hs, negQ0Shift]
  change (-setBatchHomQ0 c lam mu alpha) *
      (upperTriOneSubInv (negQ0Shift c lam mu alpha) * Matrix.diagonal fun j ↦ (q j)⁻¹) = 1
  rw [hFac, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - negQ0Shift c lam mu alpha),
    one_sub_mul_upperTriOneSubInv (fun u v huv ↦ by
      have : v.1 ≠ u.1 + 1 := by have : v.1 < u.1 := huv; omega
      simp [negQ0Shift, this]) (fun _ ↦ by simp [negQ0Shift]),
    one_mul, Matrix.diagonal_mul_diagonal]
  ext j k; by_cases hjk : j = k
  · subst hjk; simp [mul_inv_cancel₀ (ne_of_gt (hq j))]
  · simp [hjk]
private lemma negSetBatchHomQ0Inv_nonneg {c : ℕ} {lam mu alpha : ℝ}
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (i j : Fin (c + 1)) :
    0 ≤ negSetBatchHomQ0Inv c lam mu alpha i j := by
  change 0 ≤ (upperTriOneSubInv (negQ0Shift c lam mu alpha) *
    Matrix.diagonal fun k ↦ (setBatchHomDiagLoss c lam mu alpha k)⁻¹) i j
  rw [Matrix.mul_diagonal]
  exact mul_nonneg (upperTriOneSubInv_nonneg (fun u v ↦ by
    by_cases h : v.1 = u.1 + 1
    · simp only [negQ0Shift, Matrix.of_apply, eq_true h, ↓reduceIte]
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) halpha)
        (le_of_lt (setBatchHomDiagLoss_pos hlam hmu halpha u))
    · simp [negQ0Shift, h]) (fun _ ↦ by simp [negQ0Shift]) i j)
    (inv_nonneg.mpr (le_of_lt (setBatchHomDiagLoss_pos hlam hmu halpha j)))
private noncomputable def setBatchPicardSeq (c b : ℕ) (lam mu alpha : ℝ) :
    ℕ → Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ
  | 0 => 0
  | n + 1 => (setBatchHomQ1 c lam + (setBatchPicardSeq c b lam mu alpha n) ^ (b + 1) *
      setBatchHomQDown c mu) * negSetBatchHomQ0Inv c lam mu alpha
/-- Entrywise minimality of `setBatchRateMatrix`: under the standing hypotheses, any entrywise
nonnegative matrix $S$ solving $Q_1 + S Q_0 + S^{b+1} Q_{-b} = O$ dominates
`setBatchRateMatrix c b lam mu alpha` entrywise. -/
theorem setBatchRateMatrix_le_of_nonneg {c b : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b : ℝ) * mu) {S : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ}
    (hS_nonneg : ∀ i j : Fin (c + 1), 0 ≤ S i j)
    (hS_rate : IsSetBatchRateMatrix c b lam mu alpha S) :
    ∀ i j : Fin (c + 1), setBatchRateMatrix c b lam mu alpha i j ≤ S i j := by
  set Q1 := setBatchHomQ1 c lam; set Q0 := setBatchHomQ0 c lam mu alpha
  set Qd := setBatchHomQDown c mu; set V := negSetBatchHomQ0Inv c lam mu alpha
  set T := setBatchPicardSeq c b lam mu alpha; set R := setBatchRateMatrix c b lam mu alpha
  have hQ0V : (-Q0) * V = 1 := neg_setBatchHomQ0_mul_inv hlam (le_of_lt hmu) (le_of_lt halpha)
  have hVQ0 : V * (-Q0) = 1 := mul_eq_one_comm.mp hQ0V
  have hV_nn := negSetBatchHomQ0Inv_nonneg (c := c) hlam (le_of_lt hmu) (le_of_lt halpha)
  have hV_tri : ∀ u v : Fin (c + 1), v < u → V u v = 0 :=
    upperTriangular_mul (blockTriangular_upperTriOneSubInv (negQ0Shift c lam mu alpha))
      (fun _ _ huv ↦ Matrix.diagonal_apply_ne _ (ne_of_gt huv))
  have hQ1_nn : ∀ i j, 0 ≤ Q1 i j := fun i j ↦ by
    rw [show Q1 i j = setBatchHomQ1 c lam i j from rfl, setBatchHomQ1_apply]; split_ifs <;> linarith
  have hQd_nn : ∀ i j, 0 ≤ Qd i j := fun i j ↦ by
    rw [show Qd i j = setBatchHomQDown c mu i j from rfl, setBatchHomQDown_apply]
    split_ifs <;> [exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt hmu); exact le_rfl]
  have hFix : ∀ X, IsSetBatchRateMatrix c b lam mu alpha X ↔ X = (Q1 + X ^ (b + 1) * Qd) * V :=
    fun X ↦ by
      have hNeg : IsSetBatchRateMatrix c b lam mu alpha X ↔ X * (-Q0) = Q1 + X ^ (b + 1) * Qd := by
        rw [isSetBatchRateMatrix_iff, Matrix.mul_neg]; constructor <;> intro h
        all_goals ext i j; have hij := congr_fun (congr_fun h i) j
        all_goals simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.neg_apply] at hij ⊢
        all_goals linarith
      rw [hNeg]; exact ⟨fun h ↦ by rw [← h, Matrix.mul_assoc, hQ0V, Matrix.mul_one],
        fun h ↦ by have h' := congr_arg (· * (-Q0)) h; rwa [Matrix.mul_assoc, hVQ0,
          Matrix.mul_one] at h'⟩
  have hMono : ∀ {A B : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ}, (∀ i j, 0 ≤ A i j) →
      (∀ i j, A i j ≤ B i j) → ∀ i j,
      ((Q1 + A ^ (b + 1) * Qd) * V) i j ≤ ((Q1 + B ^ (b + 1) * Qd) * V) i j :=
    fun {A _} hA0 hAB ↦ matrix_mul_le_mul_of_nonneg
      (fun u v ↦ add_nonneg (hQ1_nn u v) (by
        rw [Matrix.mul_apply]
        exact Finset.sum_nonneg fun k _ ↦
          mul_nonneg (pow_apply_nonneg_of_nonneg hA0 (b + 1) u k) (hQd_nn k v))) hV_nn
      (fun u v ↦ add_le_add le_rfl (matrix_mul_le_mul_of_nonneg
        (pow_apply_nonneg_of_nonneg hA0 (b + 1)) hQd_nn
        (matrix_pow_le_pow_of_nonneg hA0 hAB (b + 1)) (fun _ _ ↦ le_rfl) u v)) (fun _ _ ↦ le_rfl)
  have hT1 : T 1 = lam • V := by
    change (Q1 + (0 : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) ^ (b + 1) * Qd) * V = lam • V
    rw [zero_pow (Nat.succ_ne_zero b), Matrix.zero_mul, add_zero,
      show Q1 = lam • (1 : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) from setBatchHomQ1_def c lam,
      Matrix.smul_mul, Matrix.one_mul]
  have hT_nm : ∀ n, (∀ i j, 0 ≤ T n i j) ∧ (∀ i j, T n i j ≤ T (n + 1) i j) := fun n ↦ by
    induction n with
    | zero => exact ⟨fun _ _ ↦ le_rfl, fun i j ↦ by
        rw [hT1]; exact mul_nonneg (le_of_lt hlam) (hV_nn i j)⟩
    | succ n ih => exact ⟨fun i j ↦ le_trans (ih.1 i j) (ih.2 i j), hMono ih.1 ih.2⟩
  have hT_tri : ∀ n, ∀ u v : Fin (c + 1), v < u → T n u v = 0 := fun n ↦ by
    induction n with
    | zero => intro u v _; simp [T, setBatchPicardSeq]
    | succ n ih =>
      refine upperTriangular_mul (fun u v huv ↦ ?_) hV_tri
      rw [Matrix.add_apply, setBatchHomQ1_apply_of_ne (ne_of_gt huv),
        upperTriangular_mul (upperTriangular_pow ih (b + 1))
          (blockTriangular_setBatchHomQDown c mu) u v huv, add_zero]
  have hT_le : ∀ {X : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ}, (∀ i j, 0 ≤ X i j) →
      IsSetBatchRateMatrix c b lam mu alpha X → ∀ n i j, T n i j ≤ X i j := by
    intro X hX0 hX n; induction n with
    | zero => intro i j; simpa [T, setBatchPicardSeq] using hX0 i j
    | succ n ih =>
      intro i j
      exact (hMono (hT_nm n).1 ih i j).trans_eq (congr_fun (congr_fun ((hFix X).mp hX).symm i) j)
  have hR_rate : IsSetBatchRateMatrix c b lam mu alpha R :=
    isSetBatchRateMatrix_setBatchRateMatrix hc hb hlam hmu halpha hstab
  have hT_le_R := hT_le (setBatchRateMatrix_nonneg hc hb hlam hmu halpha hstab) hR_rate
  let Rinf : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ := Matrix.of fun i j ↦ ⨆ n : ℕ, T n i j
  have hBdd : ∀ i j, BddAbove (Set.range fun n : ℕ ↦ T n i j) :=
    fun i j ↦ ⟨R i j, by rintro _ ⟨n, rfl⟩; exact hT_le_R n i j⟩
  have hTend : ∀ i j, Filter.Tendsto (fun n ↦ T n i j) Filter.atTop (nhds (Rinf i j)) := fun i j ↦
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n ↦ (hT_nm n).2 i j) (hBdd i j)
  have hRinf_tri : ∀ u v : Fin (c + 1), v < u → Rinf u v = 0 := fun u v huv ↦
    tendsto_nhds_unique (hTend u v) (by simp_rw [hT_tri _ u v huv]; exact tendsto_const_nhds)
  have hRinf_rate : IsSetBatchRateMatrix c b lam mu alpha Rinf := (hFix Rinf).mpr <| by
    ext i j; refine tendsto_nhds_unique ((Filter.tendsto_add_atTop_iff_nat 1).mpr (hTend i j))
      (tendsto_matrix_mul_entry (A := fun n ↦ Q1 + (T n) ^ (b + 1) * Qd) (B := fun _ ↦ V)
        (A₀ := Q1 + Rinf ^ (b + 1) * Qd) (B₀ := V)
        (fun u v ↦ tendsto_const_nhds.add (tendsto_matrix_mul_entry (A := fun n ↦ (T n) ^ (b + 1))
          (B := fun _ ↦ Qd) (A₀ := Rinf ^ (b + 1)) (B₀ := Qd)
          (tendsto_matrix_pow_entry hTend (b + 1)) (fun _ _ ↦ tendsto_const_nhds) u v))
        (fun _ _ ↦ tendsto_const_nhds) i j)
  have hRinf_diag : ∀ i : Fin (c + 1), Rinf i i = R i i := fun i ↦ by
    have hT1p : 0 < T 1 i i := by
      rw [hT1, Matrix.smul_apply, smul_eq_mul, show V i i = (setBatchHomDiagLoss c lam mu alpha i)⁻¹
        by change (upperTriOneSubInv (negQ0Shift c lam mu alpha) * Matrix.diagonal fun k ↦
            (setBatchHomDiagLoss c lam mu alpha k)⁻¹) i i = _
           rw [Matrix.mul_diagonal, upperTriOneSubInv_diag_apply]; simp [negQ0Shift]]
      exact mul_pos hlam (inv_pos.mpr (setBatchHomDiagLoss_pos hlam (le_of_lt hmu)
        (le_of_lt halpha) i))
    rw [show R i i = _ from setBatchRateMatrix_diag_apply c b lam mu alpha i]
    exact eq_setBatchDiagRoot_of_mem_Ioo hc hb (Nat.le_of_lt_succ i.2) hlam hmu halpha hstab
      ⟨lt_of_lt_of_le hT1p (le_ciSup (hBdd i i) 1), lt_of_le_of_lt (ciSup_le fun n ↦ hT_le_R n i i)
        (setBatchRateMatrix_diag_lt_one hc hb hlam hmu halpha hstab i)⟩
      (setBatchCharPoly_diag_eq_zero_of_isSetBatchRateMatrix hRinf_rate hRinf_tri i)
  have hRinf_eq : ∀ d u v, u ≤ v → v.1 - u.1 ≤ d → Rinf u v = R u v := fun d ↦ by
    induction d with
    | zero => intro u v huv hdiff; have h : u = v := Fin.ext (by have : u.1 ≤ v.1 := huv; omega)
              subst h; exact hRinf_diag u
    | succ d ih =>
      intro u v huv hdiff; by_cases hle : v.1 - u.1 ≤ d
      · exact ih u v huv hle
      · have hlt : u < v := by change u.1 < v.1; omega
        have hD : setBatchOffDiagDenom c b lam mu alpha (R u u) (R v v) v.1 ≠ 0 := by
          rw [show R u u = _ from setBatchRateMatrix_diag_apply c b lam mu alpha u,
            show R v v = _ from setBatchRateMatrix_diag_apply c b lam mu alpha v]
          exact ne_of_gt (setBatchOffDiagDenom_diagRoots_pos hc hb hlam hmu halpha hstab hlt)
        rw [offDiag_apply_of_isSetBatchRateMatrix hRinf_rate hlt (by rwa [hRinf_diag, hRinf_diag]),
          offDiag_apply_of_isSetBatchRateMatrix hR_rate hlt hD, hRinf_diag u, hRinf_diag v,
          ih u ⟨v.1 - 1, by omega⟩ (by change u.1 ≤ v.1 - 1; omega) (by dsimp; omega)]
        congr 2; congr 1
        refine setBatchIntermediatePathSum_congr hRinf_tri
          (blockTriangular_setBatchRateMatrix c b lam mu alpha) b hlt fun x y hux hxy hyv hne ↦
            ih x y hxy ?_
        have h1 : u.1 ≤ x.1 := hux; have h2 : y.1 ≤ v.1 := hyv
        have : ¬(x.1 = u.1 ∧ y.1 = v.1) := fun ⟨hx, hy⟩ ↦ hne (Prod.ext (Fin.ext hx) (Fin.ext hy))
        omega
  intro i j
  suffices R i j = Rinf i j from this.symm ▸ ciSup_le fun n ↦ hT_le hS_nonneg hS_rate n i j
  by_cases hij : i ≤ j
  · exact (hRinf_eq c i j hij (by have := Nat.le_of_lt_succ j.2; omega)).symm
  · rw [show R i j = 0 from blockTriangular_setBatchRateMatrix c b lam mu alpha (lt_of_not_ge hij),
      hRinf_tri i j (lt_of_not_ge hij)]
end Papers.arxiv_2610_04881
