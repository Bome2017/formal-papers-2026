module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shida Cao, Bin Zhou, Guang-Ren Duan,
   "Determination of the output injection of invertible linear systems for guaranteeing a
   regular relative degree", arXiv:2609.20018, https://arxiv.org/abs/2609.20018. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Backward Differences and Matrix Block-Slice Operations

This module formalizes the first- and second-order backward difference operators `∇` and `∇²`,
partition prefix and range sums, extraction matrices `Φ_{p ~ q}`, `Ψ_{q₁ ~ q₂}`, `Φ_p`, `Ψ_q`,
and the block-slice operation `X|_{p₁ ~ p₂}^{q₁ ~ q₂}` from Sections 1, 3.3, and 5.1.3 of
Cao, Zhou, and Duan (*Determination of the output injection of invertible linear systems for
guaranteeing a regular relative degree*).

All declarations live in `namespace Papers.arxiv_2609_20018` and rely only on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2609_20018

open scoped Matrix BigOperators

@[expose] public section

/-! ### 1. Backward Differences -/

/-- First-order backward difference `∇ a_i` of a natural-number sequence `a` (Section 1):
`∇ a_0 = 0`, `∇ a_1 = a_1 - a_0`, and `∇ a_{k+1} = a_{k+1} - a_k`. -/
def backwardDiff (a : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 0 else a i - a (i - 1)

theorem backwardDiff_def (a : ℕ → ℕ) (i : ℕ) :
    backwardDiff a i = if i = 0 then 0 else a i - a (i - 1) :=
  rfl

@[simp]
theorem backwardDiff_zero (a : ℕ → ℕ) : backwardDiff a 0 = 0 :=
  rfl

@[simp]
theorem backwardDiff_one (a : ℕ → ℕ) : backwardDiff a 1 = a 1 - a 0 :=
  rfl

@[simp]
theorem backwardDiff_succ (a : ℕ → ℕ) (k : ℕ) : backwardDiff a (k + 1) = a (k + 1) - a k :=
  rfl

theorem backwardDiff_one_of_zero {a : ℕ → ℕ} (ha : a 0 = 0) : backwardDiff a 1 = a 1 := by
  simp [ha]

theorem sum_Icc_backwardDiff {a : ℕ → ℕ} (ha : Monotone a) {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    ∑ r ∈ Finset.Icc p q, backwardDiff a r = a q - a (p - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
  induction d with
  | zero =>
    simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
    rcases p with _ | p'
    · omega
    · rfl
  | succ d ih =>
    have h1 : p ≤ p + d := Nat.le_add_right p d
    rw [← add_assoc, Finset.sum_Icc_succ_top (by omega), ih h1, backwardDiff_succ]
    have hle1 : a (p - 1) ≤ a (p + d) := ha (by omega)
    have hle2 : a (p + d) ≤ a (p + d + 1) := ha (by omega)
    omega

/-- Second-order backward difference `∇² a_i = ∇(∇ a)_i` (Section 1). -/
def backwardDiff2 (a : ℕ → ℕ) (i : ℕ) : ℕ :=
  backwardDiff (backwardDiff a) i

theorem backwardDiff2_def (a : ℕ → ℕ) (i : ℕ) :
    backwardDiff2 a i = backwardDiff (backwardDiff a) i :=
  rfl

@[simp]
theorem backwardDiff2_zero (a : ℕ → ℕ) : backwardDiff2 a 0 = 0 :=
  rfl

@[simp]
theorem backwardDiff2_one (a : ℕ → ℕ) : backwardDiff2 a 1 = a 1 - a 0 :=
  rfl

@[simp]
theorem backwardDiff2_succ (a : ℕ → ℕ) (k : ℕ) :
    backwardDiff2 a (k + 1) = backwardDiff a (k + 1) - backwardDiff a k :=
  rfl

@[simp]
theorem backwardDiff2_succ_succ (a : ℕ → ℕ) (k : ℕ) :
    backwardDiff2 a (k + 2) = (a (k + 2) - a (k + 1)) - (a (k + 1) - a k) :=
  rfl

/-! ### 2. Partition Prefix Sums and Contiguous Range Sums -/

/-- Strict prefix sum `∑_{r < p} ψ_r` used as the starting row/column offset of block `p`. -/
def psiPrefixSum {k : ℕ} (ψ : Fin k → ℕ) (p : ℕ) : ℕ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin k => r.1 < p), ψ r

theorem psiPrefixSum_def {k : ℕ} (ψ : Fin k → ℕ) (p : ℕ) :
    psiPrefixSum ψ p = ∑ r ∈ Finset.univ.filter (fun r : Fin k => r.1 < p), ψ r :=
  rfl

@[simp]
theorem psiPrefixSum_zero {k : ℕ} (ψ : Fin k → ℕ) : psiPrefixSum ψ 0 = 0 := by
  simp [psiPrefixSum]

theorem psiPrefixSum_succ {k : ℕ} (ψ : Fin k → ℕ) (p : Fin k) :
    psiPrefixSum ψ (p.1 + 1) = psiPrefixSum ψ p.1 + ψ p := by
  have hfilter :
      Finset.univ.filter (fun r : Fin k => r.1 < p.1 + 1) =
        insert p (Finset.univ.filter (fun r : Fin k => r.1 < p.1)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hp : p ∉ Finset.univ.filter (fun r : Fin k => r.1 < p.1) := by
    simp
  rw [psiPrefixSum_def, hfilter, Finset.sum_insert hp, psiPrefixSum_def, add_comm]

theorem psiPrefixSum_mono {k : ℕ} (ψ : Fin k → ℕ) : Monotone (psiPrefixSum ψ) := by
  intro p q hpq
  rw [psiPrefixSum_def, psiPrefixSum_def]
  exact Finset.sum_le_sum_of_subset fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    omega

theorem psiPrefixSum_le_sum {k : ℕ} (ψ : Fin k → ℕ) (p : ℕ) :
    psiPrefixSum ψ p ≤ ∑ r : Fin k, ψ r :=
  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- Contiguous block-dimension sum `ψ_{p ~ q} = ∑_{r = p}^q ψ_r` (Sections 3.3 and 5.1.3).
When `q < p`, `Finset.Icc p q = ∅` so the range sum is `0`. -/
def psiRangeSum {k : ℕ} (ψ : Fin k → ℕ) (p q : Fin k) : ℕ :=
  ∑ r ∈ Finset.Icc p q, ψ r

theorem psiRangeSum_def {k : ℕ} (ψ : Fin k → ℕ) (p q : Fin k) :
    psiRangeSum ψ p q = ∑ r ∈ Finset.Icc p q, ψ r :=
  rfl

@[simp]
theorem psiRangeSum_self {k : ℕ} (ψ : Fin k → ℕ) (p : Fin k) : psiRangeSum ψ p p = ψ p := by
  simp [psiRangeSum]

theorem psiRangeSum_eq_zero_of_lt {k : ℕ} (ψ : Fin k → ℕ) {p q : Fin k} (h : q < p) :
    psiRangeSum ψ p q = 0 := by
  rw [psiRangeSum_def, Finset.Icc_eq_empty_of_lt h, Finset.sum_empty]

theorem psiPrefixSum_add_psiRangeSum_le {k : ℕ} (ψ : Fin k → ℕ) (p q : Fin k) :
    psiPrefixSum ψ p.1 + psiRangeSum ψ p q ≤ ∑ r : Fin k, ψ r := by
  rw [psiPrefixSum_def, psiRangeSum_def, ← Finset.sum_union]
  · exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  · rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr1
    simp only [Finset.mem_Icc, Fin.le_def] at hr2
    omega

theorem psiPrefixSum_add_psiRangeSum_eq_succ {k : ℕ} (ψ : Fin k → ℕ) {p q : Fin k} (hpq : p ≤ q) :
    psiPrefixSum ψ p.1 + psiRangeSum ψ p q = psiPrefixSum ψ (q.1 + 1) := by
  rw [psiPrefixSum_def, psiRangeSum_def, psiPrefixSum_def, ← Finset.sum_union]
  · congr 1
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc,
      Fin.le_def]
    have hpq' : p.1 ≤ q.1 := hpq
    omega
  · rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr1
    simp only [Finset.mem_Icc, Fin.le_def] at hr2
    omega

theorem psiRangeSum_split {k : ℕ} (ψ : Fin k → ℕ) {p r q : Fin k} (hpr : p ≤ r)
    (hr : r.1 + 1 < k) (hrq : (⟨r.1 + 1, hr⟩ : Fin k) ≤ q) :
    psiRangeSum ψ p q = psiRangeSum ψ p r + psiRangeSum ψ ⟨r.1 + 1, hr⟩ q := by
  rw [psiRangeSum_def, psiRangeSum_def, psiRangeSum_def, ← Finset.sum_union]
  · congr 1
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union, Fin.le_def]
    have hpr' : p.1 ≤ r.1 := hpr
    have hrq' : r.1 + 1 ≤ q.1 := hrq
    omega
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc, Fin.le_def] at hx1 hx2
    omega

theorem psiRangeSum_univ {k : ℕ} [NeZero k] (ψ : Fin k → ℕ) :
    psiRangeSum ψ 0 ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.zero_lt_one⟩ = ∑ r : Fin k, ψ r := by
  rw [psiRangeSum_def]
  congr 1
  ext r
  simp only [Finset.mem_Icc, Finset.mem_univ, iff_true]
  refine ⟨Fin.zero_le r, ?_⟩
  change r.1 ≤ k - 1
  omega

theorem psiOffsetLt {k m : ℕ} {ψ : Fin k → ℕ} (hψ : ∑ r, ψ r = m)
    (p q : Fin k) (a : Fin (psiRangeSum ψ p q)) :
    psiPrefixSum ψ p.1 + a.1 < m := by
  have h1 := a.2
  have h2 := psiPrefixSum_add_psiRangeSum_le ψ p q
  omega

theorem psiSingleOffsetLt {k m : ℕ} {ψ : Fin k → ℕ} (hψ : ∑ r, ψ r = m)
    (p : Fin k) (a : Fin (ψ p)) :
    psiPrefixSum ψ p.1 + a.1 < m := by
  have h1 : a.1 < psiRangeSum ψ p p := by simp
  exact psiOffsetLt hψ p p ⟨a.1, h1⟩

/-! ### 3. Extraction Matrices `Φ_{p ~ q}`, `Ψ_{q₁ ~ q₂}`, `Φ_p`, `Ψ_q` -/

/-- Block-row extraction matrix `Φ_{p ~ q} ∈ K^{ψ_{p ~ q} × m}` (Section 3.3). -/
def phiExtract {k m : ℕ} (K : Type*) [Zero K] [One K]
    (ψ : Fin k → ℕ) (_hψ : ∑ r, ψ r = m) (p q : Fin k) :
    Matrix (Fin (psiRangeSum ψ p q)) (Fin m) K :=
  Matrix.of fun a b => if psiPrefixSum ψ p.1 + a.1 = b.1 then 1 else 0

theorem phiExtract_def {k m : ℕ} (K : Type*) [Zero K] [One K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (p q : Fin k) :
    phiExtract K ψ hψ p q =
      Matrix.of fun a b => if psiPrefixSum ψ p.1 + a.1 = b.1 then 1 else 0 :=
  rfl

@[simp]
theorem phiExtract_apply {k m : ℕ} (K : Type*) [Zero K] [One K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (p q : Fin k)
    (a : Fin (psiRangeSum ψ p q)) (b : Fin m) :
    phiExtract K ψ hψ p q a b = if psiPrefixSum ψ p.1 + a.1 = b.1 then 1 else 0 :=
  rfl

/-- Block-column range extraction matrix `Ψ_{q₁ ~ q₂} ∈ K^{m × ψ_{q₁ ~ q₂}}`. -/
def psiRangeExtract {k m : ℕ} (K : Type*) [Zero K] [One K]
    (ψ : Fin k → ℕ) (_hψ : ∑ r, ψ r = m) (q₁ q₂ : Fin k) :
    Matrix (Fin m) (Fin (psiRangeSum ψ q₁ q₂)) K :=
  Matrix.of fun b c => if b.1 = psiPrefixSum ψ q₁.1 + c.1 then 1 else 0

theorem psiRangeExtract_def {k m : ℕ} (K : Type*) [Zero K] [One K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (q₁ q₂ : Fin k) :
    psiRangeExtract K ψ hψ q₁ q₂ =
      Matrix.of fun b c => if b.1 = psiPrefixSum ψ q₁.1 + c.1 then 1 else 0 :=
  rfl

@[simp]
theorem psiRangeExtract_apply {k m : ℕ} (K : Type*) [Zero K] [One K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (q₁ q₂ : Fin k)
    (b : Fin m) (c : Fin (psiRangeSum ψ q₁ q₂)) :
    psiRangeExtract K ψ hψ q₁ q₂ b c =
      if b.1 = psiPrefixSum ψ q₁.1 + c.1 then 1 else 0 :=
  rfl

@[simp]
theorem transpose_phiExtract {k m : ℕ} (K : Type*) [Zero K] [One K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (p q : Fin k) :
    (phiExtract K ψ hψ p q)ᵀ = psiRangeExtract K ψ hψ p q := by
  ext b c
  simp [eq_comm]

@[simp]
theorem transpose_psiRangeExtract {k m : ℕ} (K : Type*) [Zero K] [One K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (q₁ q₂ : Fin k) :
    (psiRangeExtract K ψ hψ q₁ q₂)ᵀ = phiExtract K ψ hψ q₁ q₂ := by
  ext c b
  simp [eq_comm]

/-- Single-block row extraction matrix `Φ_p ∈ K^{ψ_p × m}`. -/
def phiSingleExtract {k m : ℕ} (K : Type*) [Zero K] [One K]
    (ψ : Fin k → ℕ) (_hψ : ∑ r, ψ r = m) (p : Fin k) :
    Matrix (Fin (ψ p)) (Fin m) K :=
  Matrix.of fun a b => if psiPrefixSum ψ p.1 + a.1 = b.1 then 1 else 0

theorem phiSingleExtract_def {k m : ℕ} (K : Type*) [Zero K] [One K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (p : Fin k) :
    phiSingleExtract K ψ hψ p =
      Matrix.of fun a b => if psiPrefixSum ψ p.1 + a.1 = b.1 then 1 else 0 :=
  rfl

@[simp]
theorem phiSingleExtract_apply {k m : ℕ} (K : Type*) [Zero K] [One K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (p : Fin k) (a : Fin (ψ p)) (b : Fin m) :
    phiSingleExtract K ψ hψ p a b = if psiPrefixSum ψ p.1 + a.1 = b.1 then 1 else 0 :=
  rfl

/-- Single-block column extraction matrix `Ψ_q ∈ K^{m × ψ_q}` (Section 3.3). -/
def psiExtract {k m : ℕ} (K : Type*) [Zero K] [One K]
    (ψ : Fin k → ℕ) (_hψ : ∑ r, ψ r = m) (q : Fin k) :
    Matrix (Fin m) (Fin (ψ q)) K :=
  Matrix.of fun b c => if b.1 = psiPrefixSum ψ q.1 + c.1 then 1 else 0

theorem psiExtract_def {k m : ℕ} (K : Type*) [Zero K] [One K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (q : Fin k) :
    psiExtract K ψ hψ q =
      Matrix.of fun b c => if b.1 = psiPrefixSum ψ q.1 + c.1 then 1 else 0 :=
  rfl

@[simp]
theorem psiExtract_apply {k m : ℕ} (K : Type*) [Zero K] [One K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (q : Fin k) (b : Fin m) (c : Fin (ψ q)) :
    psiExtract K ψ hψ q b c = if b.1 = psiPrefixSum ψ q.1 + c.1 then 1 else 0 :=
  rfl

@[simp]
theorem transpose_phiSingleExtract {k m : ℕ} (K : Type*) [Zero K] [One K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (p : Fin k) :
    (phiSingleExtract K ψ hψ p)ᵀ = psiExtract K ψ hψ p := by
  ext b c
  simp [eq_comm]

@[simp]
theorem transpose_psiExtract {k m : ℕ} (K : Type*) [Zero K] [One K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (q : Fin k) :
    (psiExtract K ψ hψ q)ᵀ = phiSingleExtract K ψ hψ q := by
  ext c b
  simp [eq_comm]

theorem phiExtract_mul_apply {k m l : ℕ} {K : Type*} [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (p q : Fin k)
    (X : Matrix (Fin m) (Fin l) K) (a : Fin (psiRangeSum ψ p q)) (c : Fin l) :
    (phiExtract K ψ hψ p q * X) a c = X ⟨psiPrefixSum ψ p.1 + a.1, psiOffsetLt hψ p q a⟩ c := by
  rw [Matrix.mul_apply]
  let idx : Fin m := ⟨psiPrefixSum ψ p.1 + a.1, psiOffsetLt hψ p q a⟩
  rw [Finset.sum_eq_single idx]
  · simp [idx]
  · intro b _ hb
    have hne : psiPrefixSum ψ p.1 + a.1 ≠ b.1 := fun h => hb (Fin.ext h.symm)
    simp [hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ idx))

theorem mul_psiRangeExtract_apply {k m l : ℕ} {K : Type*} [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (q₁ q₂ : Fin k)
    (X : Matrix (Fin l) (Fin m) K) (a : Fin l) (c : Fin (psiRangeSum ψ q₁ q₂)) :
    (X * psiRangeExtract K ψ hψ q₁ q₂) a c =
      X a ⟨psiPrefixSum ψ q₁.1 + c.1, psiOffsetLt hψ q₁ q₂ c⟩ := by
  rw [Matrix.mul_apply]
  let idx : Fin m := ⟨psiPrefixSum ψ q₁.1 + c.1, psiOffsetLt hψ q₁ q₂ c⟩
  rw [Finset.sum_eq_single idx]
  · simp [idx]
  · intro b _ hb
    have hne : b.1 ≠ psiPrefixSum ψ q₁.1 + c.1 := fun h => hb (Fin.ext h)
    simp [hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ idx))

theorem phiSingleExtract_mul_apply {k m l : ℕ} {K : Type*} [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (p : Fin k)
    (X : Matrix (Fin m) (Fin l) K) (a : Fin (ψ p)) (c : Fin l) :
    (phiSingleExtract K ψ hψ p * X) a c =
      X ⟨psiPrefixSum ψ p.1 + a.1, psiSingleOffsetLt hψ p a⟩ c := by
  rw [Matrix.mul_apply]
  let idx : Fin m := ⟨psiPrefixSum ψ p.1 + a.1, psiSingleOffsetLt hψ p a⟩
  rw [Finset.sum_eq_single idx]
  · simp [idx]
  · intro b _ hb
    have hne : psiPrefixSum ψ p.1 + a.1 ≠ b.1 := fun h => hb (Fin.ext h.symm)
    simp [hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ idx))

theorem mul_psiExtract_apply {k m l : ℕ} {K : Type*} [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (q : Fin k)
    (X : Matrix (Fin l) (Fin m) K) (a : Fin l) (c : Fin (ψ q)) :
    (X * psiExtract K ψ hψ q) a c =
      X a ⟨psiPrefixSum ψ q.1 + c.1, psiSingleOffsetLt hψ q c⟩ := by
  rw [Matrix.mul_apply]
  let idx : Fin m := ⟨psiPrefixSum ψ q.1 + c.1, psiSingleOffsetLt hψ q c⟩
  rw [Finset.sum_eq_single idx]
  · simp [idx]
  · intro b _ hb
    have hne : b.1 ≠ psiPrefixSum ψ q.1 + c.1 := fun h => hb (Fin.ext h)
    simp [hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ idx))

private theorem psi_range_eq_imp_mem {k : ℕ} {ψ : Fin k → ℕ} {p₁ p₂ q₁ q₂ : Fin k}
    {a : Fin (psiRangeSum ψ p₁ p₂)} {c : Fin (psiRangeSum ψ q₁ q₂)}
    (heq : psiPrefixSum ψ p₁.1 + a.1 = psiPrefixSum ψ q₁.1 + c.1) :
    ∃ r : Fin k, r ∈ Finset.Icc p₁ p₂ ∧ r ∈ Finset.Icc q₁ q₂ := by
  have hp12 : p₁ ≤ p₂ := by
    by_contra hlt
    have h0 := psiRangeSum_eq_zero_of_lt ψ (lt_of_not_ge hlt)
    have ha := a.2
    omega
  have hq12 : q₁ ≤ q₂ := by
    by_contra hlt
    have h0 := psiRangeSum_eq_zero_of_lt ψ (lt_of_not_ge hlt)
    have hc := c.2
    omega
  have hbound1 : psiPrefixSum ψ p₁.1 + a.1 < psiPrefixSum ψ (p₂.1 + 1) := by
    rw [← psiPrefixSum_add_psiRangeSum_eq_succ ψ hp12]
    exact Nat.add_lt_add_left a.2 _
  have hbound2 : psiPrefixSum ψ q₁.1 + c.1 < psiPrefixSum ψ (q₂.1 + 1) := by
    rw [← psiPrefixSum_add_psiRangeSum_eq_succ ψ hq12]
    exact Nat.add_lt_add_left c.2 _
  by_cases hpq : p₁ ≤ q₁
  · refine ⟨q₁, Finset.mem_Icc.mpr ⟨hpq, ?_⟩, Finset.left_mem_Icc.mpr hq12⟩
    by_contra hnot
    have hp2_lt : p₂.1 + 1 ≤ q₁.1 := by
      have : p₂ < q₁ := lt_of_not_ge hnot
      exact this
    have hmono : psiPrefixSum ψ (p₂.1 + 1) ≤ psiPrefixSum ψ q₁.1 :=
      psiPrefixSum_mono ψ hp2_lt
    omega
  · have hqp : q₁ ≤ p₁ := le_of_not_ge hpq
    refine ⟨p₁, Finset.left_mem_Icc.mpr hp12, Finset.mem_Icc.mpr ⟨hqp, ?_⟩⟩
    by_contra hnot
    have hq2_lt : q₂.1 + 1 ≤ p₁.1 := by
      have : q₂ < p₁ := lt_of_not_ge hnot
      exact this
    have hmono : psiPrefixSum ψ (q₂.1 + 1) ≤ psiPrefixSum ψ p₁.1 :=
      psiPrefixSum_mono ψ hq2_lt
    omega

theorem phiExtract_mul_psiRangeExtract_eq_zero {k m : ℕ} (K : Type*) [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) {p₁ p₂ q₁ q₂ : Fin k}
    (hdisj : Disjoint (Finset.Icc p₁ p₂) (Finset.Icc q₁ q₂)) :
    phiExtract K ψ hψ p₁ p₂ * psiRangeExtract K ψ hψ q₁ q₂ = 0 := by
  ext a c
  rw [phiExtract_mul_apply, psiRangeExtract_apply, Matrix.zero_apply]
  simp only [ite_eq_right_iff]
  intro heq
  obtain ⟨r, hr1, hr2⟩ := psi_range_eq_imp_mem heq
  exact False.elim (Finset.disjoint_left.mp hdisj hr1 hr2)

theorem phiExtract_mul_psiRangeExtract_self {k m : ℕ} (K : Type*) [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (p₁ p₂ : Fin k) :
    phiExtract K ψ hψ p₁ p₂ * psiRangeExtract K ψ hψ p₁ p₂ = 1 := by
  ext a c
  rw [phiExtract_mul_apply, psiRangeExtract_apply, Matrix.one_apply]
  by_cases hac : a = c
  · subst hac
    simp
  · simp only [hac, ↓reduceIte, ite_eq_right_iff]
    intro h
    exact False.elim (hac (Fin.ext (Nat.add_left_cancel h)))

@[simp]
theorem phiSingleExtract_mul_psiExtract_self {k m : ℕ} (K : Type*) [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (q : Fin k) :
    phiSingleExtract K ψ hψ q * psiExtract K ψ hψ q = 1 := by
  ext a c
  rw [phiSingleExtract_mul_apply, psiExtract_apply, Matrix.one_apply]
  by_cases hac : a = c
  · subst hac; simp
  · simp only [hac, ↓reduceIte, ite_eq_right_iff]
    intro h
    exact False.elim (hac (Fin.ext (Nat.add_left_cancel h)))

theorem phiSingleExtract_mul_psiExtract_of_ne {k m : ℕ} (K : Type*) [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) {p q : Fin k} (hpq : p ≠ q) :
    phiSingleExtract K ψ hψ p * psiExtract K ψ hψ q = 0 := by
  ext a c
  rw [phiSingleExtract_mul_apply, psiExtract_apply, Matrix.zero_apply]
  simp only [ite_eq_right_iff]
  intro heq
  have ha' : a.1 < psiRangeSum ψ p p := by simp
  have hc' : c.1 < psiRangeSum ψ q q := by simp
  obtain ⟨r, hr1, hr2⟩ :=
    psi_range_eq_imp_mem (a := ⟨a.1, ha'⟩) (c := ⟨c.1, hc'⟩) heq
  rw [Finset.Icc_self, Finset.mem_singleton] at hr1 hr2
  exact False.elim (hpq (hr1.symm.trans hr2))

theorem phiSingleExtract_mul_psiExtract {k m : ℕ} (K : Type*) [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (p q : Fin k) :
    phiSingleExtract K ψ hψ p * psiExtract K ψ hψ q =
      if h : p = q then h ▸ (1 : Matrix (Fin (ψ p)) (Fin (ψ p)) K) else 0 := by
  split_ifs with hpq
  · subst hpq
    exact phiSingleExtract_mul_psiExtract_self K ψ hψ p
  · exact phiSingleExtract_mul_psiExtract_of_ne K ψ hψ hpq

private theorem exists_unique_block_offset {k m : ℕ} {ψ : Fin k → ℕ} (hψ : ∑ r, ψ r = m)
    (b : Fin m) :
    ∃! q : Fin k, psiPrefixSum ψ q.1 ≤ b.1 ∧ b.1 < psiPrefixSum ψ q.1 + ψ q := by
  have hb : b.1 < psiPrefixSum ψ k := by
    have : psiPrefixSum ψ k = ∑ r : Fin k, ψ r := by
      rw [psiPrefixSum_def]
      congr 1
      ext r
      simp
    omega
  have hex : ∃ n : ℕ, n ≤ k ∧ b.1 < psiPrefixSum ψ n := ⟨k, le_rfl, hb⟩
  classical
  let n₀ := Nat.find hex
  have hn₀_spec : n₀ ≤ k ∧ b.1 < psiPrefixSum ψ n₀ := Nat.find_spec hex
  have hn₀_pos : 0 < n₀ := by
    by_contra h0
    have hz : n₀ = 0 := by omega
    have hlt := hn₀_spec.2
    rw [hz, psiPrefixSum_zero] at hlt
    omega
  have hprev : ¬ b.1 < psiPrefixSum ψ (n₀ - 1) := by
    intro hlt
    have hmin := Nat.find_min hex (m := n₀ - 1) (by omega)
    exact hmin ⟨by omega, hlt⟩
  let q₀ : Fin k := ⟨n₀ - 1, by omega⟩
  have hq₀_succ : n₀ = q₀.1 + 1 := by simp [q₀]; omega
  refine ⟨q₀, ⟨?_, ?_⟩, ?_⟩
  · change psiPrefixSum ψ (n₀ - 1) ≤ b.1
    omega
  · have hlt := hn₀_spec.2
    rw [hq₀_succ, psiPrefixSum_succ] at hlt
    exact hlt
  · intro q ⟨hq1, hq2⟩
    by_contra hne
    have hlt_or_gt : q < q₀ ∨ q₀ < q := lt_or_gt_of_ne hne
    rcases hlt_or_gt with hlt | hgt
    · have hle : psiPrefixSum ψ (q.1 + 1) ≤ psiPrefixSum ψ q₀.1 :=
        psiPrefixSum_mono ψ hlt
      rw [psiPrefixSum_succ] at hle
      have hq₀1 : psiPrefixSum ψ q₀.1 ≤ b.1 := by change psiPrefixSum ψ (n₀ - 1) ≤ b.1; omega
      omega
    · have hle : psiPrefixSum ψ (q₀.1 + 1) ≤ psiPrefixSum ψ q.1 :=
        psiPrefixSum_mono ψ hgt
      rw [psiPrefixSum_succ] at hle
      have hlt := hn₀_spec.2
      rw [hq₀_succ, psiPrefixSum_succ] at hlt
      omega

theorem sum_psiExtract_mul_phiSingleExtract {k m : ℕ} (K : Type*) [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) :
    ∑ q : Fin k, psiExtract K ψ hψ q * phiSingleExtract K ψ hψ q = 1 := by
  ext a b
  rw [Matrix.sum_apply, Matrix.one_apply]
  obtain ⟨q₀, ⟨hq₀_lo, hq₀_hi⟩, hq₀_uniq⟩ := exists_unique_block_offset hψ a
  rw [Finset.sum_eq_single q₀]
  · rw [Matrix.mul_apply]
    let c₀ : Fin (ψ q₀) := ⟨a.1 - psiPrefixSum ψ q₀.1, by omega⟩
    rw [Finset.sum_eq_single c₀]
    · simp only [psiExtract_apply, phiSingleExtract_apply, c₀]
      have ha : a.1 = psiPrefixSum ψ q₀.1 + (a.1 - psiPrefixSum ψ q₀.1) := by omega
      simp only [← ha, ↓reduceIte, one_mul]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
        simp [hab, hne]
    · intro c _ hc
      have hne : a.1 ≠ psiPrefixSum ψ q₀.1 + c.1 := by
        intro h
        apply hc
        ext
        simp only [c₀]
        omega
      simp [hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ c₀))
  · intro q _ hq
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro c _
    have hne : a.1 ≠ psiPrefixSum ψ q.1 + c.1 := by
      intro heq
      apply hq
      apply hq₀_uniq
      refine ⟨by omega, ?_⟩
      have hc := c.2
      omega
    simp [hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ q₀))

/-! ### 4. Block-Slice Operator `X|_{p₁ ~ p₂}^{q₁ ~ q₂}` -/

/-- Block slice `X|_{p₁ ~ p₂}^{q₁ ~ q₂} = Φ_{p₁ ~ p₂} X Ψ_{q₁ ~ q₂}` (Section 5.1.3). -/
def blockSlice {k m : ℕ} {K : Type*} [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m)
    (X : Matrix (Fin m) (Fin m) K) (p₁ p₂ q₁ q₂ : Fin k) :
    Matrix (Fin (psiRangeSum ψ p₁ p₂)) (Fin (psiRangeSum ψ q₁ q₂)) K :=
  phiExtract K ψ hψ p₁ p₂ * X * psiRangeExtract K ψ hψ q₁ q₂

theorem blockSlice_def {k m : ℕ} {K : Type*} [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m)
    (X : Matrix (Fin m) (Fin m) K) (p₁ p₂ q₁ q₂ : Fin k) :
    blockSlice ψ hψ X p₁ p₂ q₁ q₂ =
      phiExtract K ψ hψ p₁ p₂ * X * psiRangeExtract K ψ hψ q₁ q₂ :=
  rfl

@[simp]
theorem blockSlice_apply {k m : ℕ} {K : Type*} [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m)
    (X : Matrix (Fin m) (Fin m) K) (p₁ p₂ q₁ q₂ : Fin k)
    (a : Fin (psiRangeSum ψ p₁ p₂)) (c : Fin (psiRangeSum ψ q₁ q₂)) :
    blockSlice ψ hψ X p₁ p₂ q₁ q₂ a c =
      X ⟨psiPrefixSum ψ p₁.1 + a.1, psiOffsetLt hψ p₁ p₂ a⟩
        ⟨psiPrefixSum ψ q₁.1 + c.1, psiOffsetLt hψ q₁ q₂ c⟩ := by
  rw [blockSlice_def, Matrix.mul_assoc, phiExtract_mul_apply, mul_psiRangeExtract_apply]

theorem blockSlice_zero {k m : ℕ} {K : Type*} [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (p₁ p₂ q₁ q₂ : Fin k) :
    blockSlice (K := K) ψ hψ 0 p₁ p₂ q₁ q₂ = 0 := by
  ext a c
  simp

theorem blockSlice_add {k m : ℕ} {K : Type*} [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (X Y : Matrix (Fin m) (Fin m) K)
    (p₁ p₂ q₁ q₂ : Fin k) :
    blockSlice ψ hψ (X + Y) p₁ p₂ q₁ q₂ =
      blockSlice ψ hψ X p₁ p₂ q₁ q₂ + blockSlice ψ hψ Y p₁ p₂ q₁ q₂ := by
  ext a c
  simp

theorem blockSlice_sub {k m : ℕ} {K : Type*} [Ring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (X Y : Matrix (Fin m) (Fin m) K)
    (p₁ p₂ q₁ q₂ : Fin k) :
    blockSlice ψ hψ (X - Y) p₁ p₂ q₁ q₂ =
      blockSlice ψ hψ X p₁ p₂ q₁ q₂ - blockSlice ψ hψ Y p₁ p₂ q₁ q₂ := by
  ext a c
  simp

theorem blockSlice_smul {k m : ℕ} {K : Type*} [CommSemiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (c : K) (X : Matrix (Fin m) (Fin m) K)
    (p₁ p₂ q₁ q₂ : Fin k) :
    blockSlice ψ hψ (c • X) p₁ p₂ q₁ q₂ = c • blockSlice ψ hψ X p₁ p₂ q₁ q₂ := by
  ext a d
  simp

theorem blockSlice_single_col {k m : ℕ} {K : Type*} [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (X : Matrix (Fin m) (Fin m) K)
    (p₁ p₂ q : Fin k) (a : Fin (psiRangeSum ψ p₁ p₂)) (c : Fin (ψ q)) :
    (phiExtract K ψ hψ p₁ p₂ * X * psiExtract K ψ hψ q) a c =
      blockSlice ψ hψ X p₁ p₂ q q a ⟨c.1, by simp⟩ := by
  rw [Matrix.mul_assoc, phiExtract_mul_apply, mul_psiExtract_apply, blockSlice_apply]

theorem blockSlice_single {k m : ℕ} {K : Type*} [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (X : Matrix (Fin m) (Fin m) K)
    (p q : Fin k) (a : Fin (ψ p)) (c : Fin (ψ q)) :
    (phiSingleExtract K ψ hψ p * X * psiExtract K ψ hψ q) a c =
      blockSlice ψ hψ X p p q q ⟨a.1, by simp⟩ ⟨c.1, by simp⟩ := by
  rw [Matrix.mul_assoc, phiSingleExtract_mul_apply, mul_psiExtract_apply, blockSlice_apply]

theorem blockSlice_mul_vector_partition {k m l : ℕ} {K : Type*} [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (X : Matrix (Fin m) (Fin m) K)
    (Y : Matrix (Fin m) (Fin l) K) (p₁ p₂ : Fin k) :
    phiExtract K ψ hψ p₁ p₂ * X * Y =
      ∑ q : Fin k,
        (phiExtract K ψ hψ p₁ p₂ * X * psiExtract K ψ hψ q) * (phiSingleExtract K ψ hψ q * Y) := by
  calc
    phiExtract K ψ hψ p₁ p₂ * X * Y
        = phiExtract K ψ hψ p₁ p₂ * X * ((1 : Matrix (Fin m) (Fin m) K) * Y) := by
          rw [Matrix.one_mul]
    _ = phiExtract K ψ hψ p₁ p₂ * X *
          ((∑ q : Fin k, psiExtract K ψ hψ q * phiSingleExtract K ψ hψ q) * Y) := by
          rw [sum_psiExtract_mul_phiSingleExtract]
    _ = ∑ q : Fin k,
          (phiExtract K ψ hψ p₁ p₂ * X * psiExtract K ψ hψ q) *
            (phiSingleExtract K ψ hψ q * Y) := by
          simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]

theorem blockSlice_split_rows_inl {k m : ℕ} {K : Type*} [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (X : Matrix (Fin m) (Fin m) K)
    {p₁ r p₂ q₁ q₂ : Fin k} (hp₁r : p₁ ≤ r) (hr : r.1 + 1 < k)
    (hrp₂ : (⟨r.1 + 1, hr⟩ : Fin k) ≤ p₂)
    (a : Fin (psiRangeSum ψ p₁ r)) (c : Fin (psiRangeSum ψ q₁ q₂)) :
    blockSlice ψ hψ X p₁ p₂ q₁ q₂
        (Fin.cast (psiRangeSum_split ψ hp₁r hr hrp₂).symm (finSumFinEquiv (Sum.inl a))) c =
      blockSlice ψ hψ X p₁ r q₁ q₂ a c := by
  simp [finSumFinEquiv]

theorem blockSlice_split_rows_inr {k m : ℕ} {K : Type*} [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (X : Matrix (Fin m) (Fin m) K)
    {p₁ r p₂ q₁ q₂ : Fin k} (hp₁r : p₁ ≤ r) (hr : r.1 + 1 < k)
    (hrp₂ : (⟨r.1 + 1, hr⟩ : Fin k) ≤ p₂)
    (b : Fin (psiRangeSum ψ ⟨r.1 + 1, hr⟩ p₂)) (c : Fin (psiRangeSum ψ q₁ q₂)) :
    blockSlice ψ hψ X p₁ p₂ q₁ q₂
        (Fin.cast (psiRangeSum_split ψ hp₁r hr hrp₂).symm (finSumFinEquiv (Sum.inr b))) c =
      blockSlice ψ hψ X ⟨r.1 + 1, hr⟩ p₂ q₁ q₂ b c := by
  simp only [blockSlice_apply, Fin.val_cast, finSumFinEquiv_apply_right, Fin.val_natAdd,
    ← add_assoc, psiPrefixSum_add_psiRangeSum_eq_succ ψ hp₁r]

theorem blockSlice_split_rows_eq_zero_iff {k m : ℕ} {K : Type*} [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (X : Matrix (Fin m) (Fin m) K)
    {p₁ r p₂ q₁ q₂ : Fin k} (hp₁r : p₁ ≤ r) (hr : r.1 + 1 < k)
    (hrp₂ : (⟨r.1 + 1, hr⟩ : Fin k) ≤ p₂) :
    blockSlice ψ hψ X p₁ p₂ q₁ q₂ = 0 ↔
      blockSlice ψ hψ X p₁ r q₁ q₂ = 0 ∧
        blockSlice ψ hψ X ⟨r.1 + 1, hr⟩ p₂ q₁ q₂ = 0 := by
  constructor
  · intro h0
    refine ⟨?_, ?_⟩
    · ext a c
      rw [← blockSlice_split_rows_inl ψ hψ X hp₁r hr hrp₂ a c, h0, Matrix.zero_apply,
        Matrix.zero_apply]
    · ext b c
      rw [← blockSlice_split_rows_inr ψ hψ X hp₁r hr hrp₂ b c, h0, Matrix.zero_apply,
        Matrix.zero_apply]
  · rintro ⟨h1, h2⟩
    ext row c
    let e := (finSumFinEquiv.trans (finCongr (psiRangeSum_split ψ hp₁r hr hrp₂).symm))
    obtain ⟨s, rfl⟩ := e.surjective row
    rcases s with a | b
    · change blockSlice ψ hψ X p₁ p₂ q₁ q₂
        (Fin.cast (psiRangeSum_split ψ hp₁r hr hrp₂).symm (finSumFinEquiv (Sum.inl a))) c = 0
      rw [blockSlice_split_rows_inl ψ hψ X hp₁r hr hrp₂, h1, Matrix.zero_apply]
    · change blockSlice ψ hψ X p₁ p₂ q₁ q₂
        (Fin.cast (psiRangeSum_split ψ hp₁r hr hrp₂).symm (finSumFinEquiv (Sum.inr b))) c = 0
      rw [blockSlice_split_rows_inr ψ hψ X hp₁r hr hrp₂, h2, Matrix.zero_apply]

theorem blockSlice_split_cols_inl {k m : ℕ} {K : Type*} [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (X : Matrix (Fin m) (Fin m) K)
    {p₁ p₂ q₁ r q₂ : Fin k} (hq₁r : q₁ ≤ r) (hr : r.1 + 1 < k)
    (hrq₂ : (⟨r.1 + 1, hr⟩ : Fin k) ≤ q₂)
    (a : Fin (psiRangeSum ψ p₁ p₂)) (c : Fin (psiRangeSum ψ q₁ r)) :
    blockSlice ψ hψ X p₁ p₂ q₁ q₂ a
        (Fin.cast (psiRangeSum_split ψ hq₁r hr hrq₂).symm (finSumFinEquiv (Sum.inl c))) =
      blockSlice ψ hψ X p₁ p₂ q₁ r a c := by
  simp [finSumFinEquiv]

theorem blockSlice_split_cols_inr {k m : ℕ} {K : Type*} [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (X : Matrix (Fin m) (Fin m) K)
    {p₁ p₂ q₁ r q₂ : Fin k} (hq₁r : q₁ ≤ r) (hr : r.1 + 1 < k)
    (hrq₂ : (⟨r.1 + 1, hr⟩ : Fin k) ≤ q₂)
    (a : Fin (psiRangeSum ψ p₁ p₂)) (d : Fin (psiRangeSum ψ ⟨r.1 + 1, hr⟩ q₂)) :
    blockSlice ψ hψ X p₁ p₂ q₁ q₂ a
        (Fin.cast (psiRangeSum_split ψ hq₁r hr hrq₂).symm (finSumFinEquiv (Sum.inr d))) =
      blockSlice ψ hψ X p₁ p₂ ⟨r.1 + 1, hr⟩ q₂ a d := by
  simp only [blockSlice_apply, Fin.val_cast, finSumFinEquiv_apply_right, Fin.val_natAdd,
    ← add_assoc, psiPrefixSum_add_psiRangeSum_eq_succ ψ hq₁r]

theorem blockSlice_split_cols_eq_zero_iff {k m : ℕ} {K : Type*} [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (X : Matrix (Fin m) (Fin m) K)
    {p₁ p₂ q₁ r q₂ : Fin k} (hq₁r : q₁ ≤ r) (hr : r.1 + 1 < k)
    (hrq₂ : (⟨r.1 + 1, hr⟩ : Fin k) ≤ q₂) :
    blockSlice ψ hψ X p₁ p₂ q₁ q₂ = 0 ↔
      blockSlice ψ hψ X p₁ p₂ q₁ r = 0 ∧
        blockSlice ψ hψ X p₁ p₂ ⟨r.1 + 1, hr⟩ q₂ = 0 := by
  constructor
  · intro h0
    refine ⟨?_, ?_⟩
    · ext a c
      rw [← blockSlice_split_cols_inl ψ hψ X hq₁r hr hrq₂ a c, h0, Matrix.zero_apply,
        Matrix.zero_apply]
    · ext a d
      rw [← blockSlice_split_cols_inr ψ hψ X hq₁r hr hrq₂ a d, h0, Matrix.zero_apply,
        Matrix.zero_apply]
  · rintro ⟨h1, h2⟩
    ext a col
    let e := (finSumFinEquiv.trans (finCongr (psiRangeSum_split ψ hq₁r hr hrq₂).symm))
    obtain ⟨s, rfl⟩ := e.surjective col
    rcases s with c | d
    · change blockSlice ψ hψ X p₁ p₂ q₁ q₂ a
        (Fin.cast (psiRangeSum_split ψ hq₁r hr hrq₂).symm (finSumFinEquiv (Sum.inl c))) = 0
      rw [blockSlice_split_cols_inl ψ hψ X hq₁r hr hrq₂, h1, Matrix.zero_apply]
    · change blockSlice ψ hψ X p₁ p₂ q₁ q₂ a
        (Fin.cast (psiRangeSum_split ψ hq₁r hr hrq₂).symm (finSumFinEquiv (Sum.inr d))) = 0
      rw [blockSlice_split_cols_inr ψ hψ X hq₁r hr hrq₂, h2, Matrix.zero_apply]

theorem eq_zero_of_forall_phiSingle_psiExtract_eq_zero {k m : ℕ} {K : Type*} [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (X : Matrix (Fin m) (Fin m) K)
    (h : ∀ p q : Fin k, phiSingleExtract K ψ hψ p * X * psiExtract K ψ hψ q = 0) :
    X = 0 := by
  calc
    X = (1 : Matrix (Fin m) (Fin m) K) * X * (1 : Matrix (Fin m) (Fin m) K) := by
          rw [Matrix.one_mul, Matrix.mul_one]
    _ = (∑ p : Fin k, psiExtract K ψ hψ p * phiSingleExtract K ψ hψ p) * X *
          (∑ q : Fin k, psiExtract K ψ hψ q * phiSingleExtract K ψ hψ q) := by
          rw [sum_psiExtract_mul_phiSingleExtract]
    _ = ∑ p : Fin k, ∑ q : Fin k,
          psiExtract K ψ hψ p *
            (phiSingleExtract K ψ hψ p * X * psiExtract K ψ hψ q) *
            phiSingleExtract K ψ hψ q := by
          simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]
          exact Finset.sum_comm
    _ = 0 := by
          simp [h]

theorem eq_zero_of_forall_blockSlice_eq_zero {k m : ℕ} {K : Type*} [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (X : Matrix (Fin m) (Fin m) K)
    (h : ∀ p q : Fin k, blockSlice ψ hψ X p p q q = 0) :
    X = 0 := by
  apply eq_zero_of_forall_phiSingle_psiExtract_eq_zero ψ hψ X
  intro p q
  ext a c
  rw [blockSlice_single, h p q, Matrix.zero_apply, Matrix.zero_apply]

end

end Papers.arxiv_2609_20018
