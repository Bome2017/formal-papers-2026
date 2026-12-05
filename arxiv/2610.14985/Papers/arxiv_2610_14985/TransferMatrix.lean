module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Snellman, "Hilbert functions over the
   exterior algebra and f-vectors in higher rank II: Generalizing Linusson's count to sumsets of
   f-vectors", arXiv:2610.14985, https://arxiv.org/abs/2610.14985. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14985.Basic
public import Papers.arxiv_2610_14985.DualityInverse
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Transfer Matrices, Proper Blocks, Support, and Normal Form

This module defines the joint-distribution matrices $A_n^{(p)}$, $A_n$, initial vectors
$\boldsymbol{u}_n^{(p)}$, $\boldsymbol{u}_n$, transfer matrices $T_n^{(p)}(\delta)$,
$T_n(\delta)$, their proper variants $A'^{(p)}_n$, $\boldsymbol{u}'^{(p)}_n$,
$T'^{(p)}_n(\delta)$, and their principal blocks on $\{1, \dots, n\}$, and proves the support
characterization (`lem-transfer-support`) and shift-matrix normal form (`prop-normalform`) for
Jan Snellman's paper *"Hilbert functions over the exterior algebra and $f$-vectors in higher rank
II: Generalizing Linusson's count to sumsets of f-vectors"* (`arXiv:2610.14985`).

## Main declarations

- `rowTau`, `tauToFin`, `properIdx`: index maps for $\tau \in \{-1, \dots, n\}$ on `Fin (n + 2)`
  and the proper principal block $\{1, \dots, n\}$ on `Fin n`.
- `jointDistMatGen`, `jointDistMat`, `uVecGen`, `uVec`, `onesVec`, `transferMatGen`, `transferMat`:
  the improper joint-distribution matrix, initial vector, and transfer matrix (`def-uT`).
- `jointDistProperMatGen`, `jointDistProperMat`, `uProperVecGen`, `uProperVec`,
  `transferProperMatGen`, `transferProperMat`, `onesBlock`, `uProperBlockGen`, `uProperBlock`,
  `transferProperBlockGen`, `transferProperBlock`: the proper analogues and principal-block
  reductions (`thm-proper`).
- `transferMatGen_pos_iff`, `transferMat_pos_iff`, `transferProperMatGen_pos_iff`,
  `transferProperMat_pos_iff`, `transferProperBlock_pos_iff`: support of $T_n(\delta)$ and
  $T'_n(\delta)$ (`lem-transfer-support`).
- `baseMatGen`, `baseMat`, `shiftMat`, `transferMatGen_eq_shiftMat_pow_mul_baseMatGen`,
  `transferMat_eq_shiftMat_pow_mul_baseMat`, `uVec_eq_single_vecMul_baseMat`,
  `shiftMat_pow_eq_of_ge`, `transferMatGen_eq_of_ge`, `transferMatGen_eq_min`,
  `transferProperBlockGen_eq_of_ge`: normal form $T_n(\delta) = P_n^\delta B_n$ and saturation
  above the threshold (`prop-normalform`, `rem-normalform`).

## Source correspondence

- Compiled TeX: `exterior-convex_article2_arxiv.tex`
  (`arXiv:2610.14985`).
-  (`eq:def-u`, `eq:def-T`, `eq:def-uT-range`): `rowTau`, `jointDistMat`,
  `uVec`, `onesVec`, `transferMat`, `transferMat_mono`.
- , , , :
  `jointDistMatGen_diag_eq_one`, `jointDistMatGen_subdiag`, `jointDistMat_persymmetry`,
  `jointDistMatGen_eq_sub_linussonE`.
-  (`eq:transfer-support`): `transferMat_pos_iff`,
  `transferProperMat_col_zero`, `transferProperMat_col_one`, `transferProperMat_pos_iff`,
  `transferProperBlock_pos_iff`.
-  (`eq:def-B`, `eq:def-P`, `eq:normalform`, `eq:normalform-u`):
  `baseMat`, `shiftMat`, `transferMat_eq_shiftMat_pow_mul_baseMat`,
  `uVec_eq_single_vecMul_baseMat`.
- : `shiftMat_pow_eq_of_ge`, `transferMatGen_eq_of_ge`,
  `transferMatGen_eq_min`.
-/

namespace Papers.arxiv_2610_14985

open Matrix

public section

/-! ### Section 1: Index Conventions and Improper Matrices (`def-uT`) -/

/-- The integer top-degree value $\tau = i - 1 \in \{-1, 0, \dots, n\}$ associated with
$i \in \mathrm{Fin}(n + 2)$ (`eq:def-uT-range`). -/
def rowTau {n : ℕ} (i : Fin (n + 2)) : ℤ := (i.val : ℤ) - 1

/-- Evaluation of `rowTau`. -/
@[simp]
lemma rowTau_apply {n : ℕ} (i : Fin (n + 2)) : rowTau i = (i.val : ℤ) - 1 := by rfl

/-- Bounds $-1 \le \mathrm{rowTau}(i) \le n$. -/
lemma rowTau_bounds {n : ℕ} (i : Fin (n + 2)) : -1 ≤ rowTau i ∧ rowTau i ≤ (n : ℤ) := by
  rw [rowTau_apply]; omega

/-- `rowTau` is injective. -/
lemma rowTau_injective (n : ℕ) : Function.Injective (rowTau (n := n)) := by
  intro i j h; simp only [rowTau_apply] at h; exact Fin.ext (by omega)

/-- Convert an integer $\tau \le n$ into its `Fin (n + 2)` index $(\tau + 1)_+$. -/
def tauToFin (n : ℕ) {τ : ℤ} (h2 : τ ≤ (n : ℤ)) : Fin (n + 2) :=
  ⟨(τ + 1).toNat, by omega⟩

/-- Left inverse `rowTau (tauToFin n h2) = τ` when $-1 \le \tau \le n$. -/
lemma rowTau_tauToFin (n : ℕ) {τ : ℤ} (h1 : -1 ≤ τ) (h2 : τ ≤ (n : ℤ)) :
    rowTau (tauToFin n h2) = τ := by
  simp only [rowTau_apply, tauToFin]; omega

/-- Right inverse `tauToFin n _ = i` at `rowTau i`. -/
@[simp]
lemma tauToFin_rowTau {n : ℕ} (i : Fin (n + 2)) :
    tauToFin n (rowTau_bounds i).2 = i :=
  rowTau_injective n (rowTau_tauToFin n (rowTau_bounds i).1 (rowTau_bounds i).2)

/-- Embedding of the proper principal-block index `k : Fin n` ($\tau = k + 1 \in \{1, \dots, n\}$)
into `Fin (n + 2)` via $k \mapsto k + 2$. -/
def properIdx {n : ℕ} (k : Fin n) : Fin (n + 2) := ⟨k.val + 2, by omega⟩

/-- Value of `properIdx`. -/
@[simp]
lemma properIdx_val {n : ℕ} (k : Fin n) : (properIdx k).val = k.val + 2 := by rfl

/-- Top-degree value of `properIdx k`: $\tau = k + 1$. -/
lemma rowTau_properIdx {n : ℕ} (k : Fin n) : rowTau (properIdx k) = (k.val : ℤ) + 1 := by
  simp only [rowTau_apply, properIdx_val]; omega

/-- `properIdx` is injective. -/
lemma properIdx_injective (n : ℕ) : Function.Injective (properIdx (n := n)) := by
  intro k₁ k₂ h; exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

/-- The $(n + 2) \times (n + 2)$ joint-distribution matrix $A_n^{(p)}$ (`def-A`, `eq:Ap`), with row
`i` representing $\tau = i - 1$ and column `j` representing $\rho = j$. -/
noncomputable def jointDistMatGen (n p : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ :=
  Matrix.of fun i j ↦ jointDistGen n p (rowTau i) (j.val : ℤ)

/-- Entry evaluation of `jointDistMatGen`. -/
@[simp]
lemma jointDistMatGen_apply (n p : ℕ) (i j : Fin (n + 2)) :
    jointDistMatGen n p i j = jointDistGen n p (rowTau i) (j.val : ℤ) := by rfl

/-- The $(n + 2) \times (n + 2)$ joint-distribution matrix $A_n = A_n^{(n)}$ (`def-A`). -/
noncomputable def jointDistMat (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ :=
  jointDistMatGen n n

/-- Definitional relation `jointDistMat n = jointDistMatGen n n`. -/
lemma jointDistMat_def (n : ℕ) : jointDistMat n = jointDistMatGen n n := by rfl

/-- Entry evaluation of `jointDistMat`. -/
@[simp]
lemma jointDistMat_apply (n : ℕ) (i j : Fin (n + 2)) :
    jointDistMat n i j = jointDist n (rowTau i) (j.val : ℤ) := by
  rw [jointDistMat_def, jointDistMatGen_apply, jointDist_def]

/-- Support of $A_n^{(p)}$: entries with $i < j$ (i.e., $\rho > \tau + 1$) vanish. -/
lemma jointDistMatGen_eq_zero_of_lt {n p : ℕ} {i j : Fin (n + 2)} (h : i.val < j.val) :
    jointDistMatGen n p i j = 0 := by
  rw [jointDistMatGen_apply]
  exact jointDistGen_eq_zero_of_not_support (by
    rw [rowTau_apply]; intro h5; omega)

/-- Diagonal entries of $A_n^{(p)}$ (representing $\rho = \tau + 1$) equal $1$ when $n \le p$
(`lem-A-structure`). -/
lemma jointDistMatGen_diag_eq_one {n p : ℕ} (hnp : n ≤ p) (i : Fin (n + 2)) :
    jointDistMatGen n p i i = 1 := by
  rw [jointDistMatGen_apply, rowTau_apply]
  rcases Nat.eq_zero_or_pos i.val with h0 | hpos
  · rw [h0]; simpa using jointDistGen_neg_one n p 0
  · set m : ℕ := i.val - 1
    have hm1 : (i.val : ℤ) - 1 = (m : ℤ) := by omega
    have hm2 : (i.val : ℤ) = ((m + 1 : ℕ) : ℤ) := by omega
    rw [hm1, hm2]
    exact jointDistGen_superdiag hnp (by omega)

/-- Subdiagonal entries of $A_n^{(p)}$ (representing $\tau = \rho = j$) equal $\binom{p}{j} - 1$
when $n \le p$ (`lem-A-structure`). -/
lemma jointDistMatGen_subdiag {n p : ℕ} (hnp : n ≤ p) {i j : Fin (n + 2)}
    (h : i.val = j.val + 1) :
    jointDistMatGen n p i j = p.choose j.val - 1 := by
  rw [jointDistMatGen_apply, rowTau_apply, show (i.val : ℤ) - 1 = (j.val : ℤ) by omega]
  exact jointDistGen_diag hnp (by omega)

/-- Persymmetry of $A_n$ in matrix coordinates (`cor-persymmetry`). -/
theorem jointDistMat_persymmetry (n : ℕ) (i j : Fin (n + 2)) :
    jointDistMat n i j = jointDistMat n j.rev i.rev := by
  rw [jointDistMat_apply, jointDistMat_apply, jointDist_persymmetry]
  congr 1 <;> simp only [rowTau_apply, Fin.val_rev] <;> omega

/-- Difference identity $A_n^{(p)}[i, j] = E^p(\tau, j - 1) - E^p(\tau - 1, j - 1)$
(`lem-joint`, `eq:Ap`). -/
theorem jointDistMatGen_eq_sub_linussonE (n p : ℕ) (i j : Fin (n + 2)) :
    jointDistMatGen n p i j =
      linussonE p (rowTau i) ((j.val : ℤ) - 1) -
        linussonE p (rowTau i - 1) ((j.val : ℤ) - 1) := by
  rw [jointDistMatGen_apply]
  exact jointDistGen_eq_sub_linussonE (rowTau_bounds i).1 (rowTau_bounds i).2 (Nat.cast_nonneg _)

/-- All-ones vector $\boldsymbol{1}_n$ of length $n + 2$ (`def-uT`). -/
def onesVec (n : ℕ) : Fin (n + 2) → ℕ := fun _ ↦ 1

/-- Entry evaluation of `onesVec`. -/
@[simp]
lemma onesVec_apply (n : ℕ) (i : Fin (n + 2)) : onesVec n i = 1 := by rfl

/-- Dot product against `onesVec` sums all entries. -/
@[simp]
lemma dotProduct_onesVec {n : ℕ} (v : Fin (n + 2) → ℕ) :
    v ⬝ᵥ onesVec n = ∑ i : Fin (n + 2), v i := by
  simp [dotProduct]

/-- The initial row vector $\boldsymbol{u}_n^{(p)}$ of row sums of $A_n^{(p)}$ (`eq:def-u`,
`thm-poly-p`). -/
noncomputable def uVecGen (n p : ℕ) : Fin (n + 2) → ℕ :=
  fun i ↦ ∑ j : Fin (n + 2), jointDistMatGen n p i j

/-- Entry evaluation of `uVecGen`. -/
lemma uVecGen_apply (n p : ℕ) (i : Fin (n + 2)) :
    uVecGen n p i = ∑ j : Fin (n + 2), jointDistMatGen n p i j := by rfl

/-- Combinatorial count interpretation: `uVecGen n p i` counts `s ∈ FSetGen n p` with
`topStat s = rowTau i`. -/
lemma uVecGen_eq_card (n p : ℕ) (i : Fin (n + 2)) :
    uVecGen n p i = ((FSetGen n p).filter (fun s ↦ topStat s = rowTau i)).card := by
  classical
  rw [uVecGen_apply, ← sum_jointDistGen_rho_eq_card n p (rowTau i)]
  refine Finset.sum_bij (fun j _ ↦ (j.val : ℤ))
    (fun j _ ↦ by rw [Finset.mem_Icc]; omega) (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun ρ hρ ↦ ⟨⟨ρ.toNat, by rw [Finset.mem_Icc] at hρ; omega⟩, Finset.mem_univ _, by
      rw [Finset.mem_Icc] at hρ; dsimp only; omega⟩)
    (fun j _ ↦ jointDistMatGen_apply n p i j)

/-- Positivity of every entry of $\boldsymbol{u}_n^{(p)}$ when $n \le p$. -/
lemma uVecGen_pos {n p : ℕ} (hnp : n ≤ p) (i : Fin (n + 2)) : 0 < uVecGen n p i := by
  rw [uVecGen_apply]
  exact lt_of_lt_of_le (by rw [jointDistMatGen_diag_eq_one hnp i]; norm_num)
    (Finset.single_le_sum (f := fun j ↦ jointDistMatGen n p i j) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i))

/-- Entry $0$ ($\tau = -1$) of $\boldsymbol{u}_n^{(p)}$ is $1$ (the void family). -/
lemma uVecGen_zero (n p : ℕ) : uVecGen n p 0 = 1 := by
  rw [uVecGen_apply, Finset.sum_eq_single (0 : Fin (n + 2))]
  · rw [jointDistMatGen_apply, rowTau_apply]; simpa using jointDistGen_neg_one n p 0
  · intro j _ hj
    have hpos : 0 < j.val := Nat.pos_of_ne_zero (fun h ↦ hj (Fin.ext h))
    exact jointDistMatGen_eq_zero_of_lt (by simpa only [Fin.val_zero] using hpos)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Sum of entries of $\boldsymbol{u}_n^{(p)}$ equals $|\mathcal{F}_n^{(p)}|$. -/
lemma sum_uVecGen (n p : ℕ) : ∑ i : Fin (n + 2), uVecGen n p i = (FSetGen n p).card := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun s : ℤ →₀ ℤ ↦
      if h : s ∈ FSetGen n p then tauToFin n (topStat_le_of_mem_FSetGen h) else 0)
    (s := FSetGen n p) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [uVecGen_eq_card]
  congr 1; ext s
  simp only [Finset.mem_filter]
  refine ⟨fun ⟨hs, ht⟩ ↦ ⟨hs, by
      simp only [hs, ↓reduceDIte]
      exact rowTau_injective n (by rw [rowTau_tauToFin n (neg_one_le_topStat s), ht])⟩,
    fun ⟨hs, ht⟩ ↦ ⟨hs, by
      simp only [hs, ↓reduceDIte] at ht
      have h' := congrArg rowTau ht
      rwa [rowTau_tauToFin n (neg_one_le_topStat s)] at h'⟩⟩

/-- The initial row vector $\boldsymbol{u}_n = \boldsymbol{u}_n^{(n)}$ (`eq:def-u`). -/
noncomputable def uVec (n : ℕ) : Fin (n + 2) → ℕ := uVecGen n n

/-- Definitional relation `uVec n = uVecGen n n`. -/
lemma uVec_def (n : ℕ) : uVec n = uVecGen n n := by rfl

/-- Entry evaluation of `uVec`. -/
lemma uVec_apply (n : ℕ) (i : Fin (n + 2)) :
    uVec n i = ∑ j : Fin (n + 2), jointDistMat n i j := by
  rw [uVec_def, uVecGen_apply]; rfl

/-- Every entry of $\boldsymbol{u}_n$ is strictly positive. -/
lemma uVec_pos (n : ℕ) (i : Fin (n + 2)) : 0 < uVec n i :=
  uVecGen_pos le_rfl i

/-- Entry $0$ ($\tau = -1$) of $\boldsymbol{u}_n$ is $1$. -/
lemma uVec_zero (n : ℕ) : uVec n 0 = 1 := uVecGen_zero n n

/-- Sum of entries of $\boldsymbol{u}_n$ equals $|\mathcal{F}_n|$. -/
lemma sum_uVec (n : ℕ) : ∑ i : Fin (n + 2), uVec n i = (FSet n).card := by
  rw [uVec_def, sum_uVecGen, FSetGen_self]

/-- Arithmetic equivalence between $\rho > \tau - \delta$ and $i \le j + \delta$ on
`Fin (n + 2)`. -/
lemma rowTau_sub_lt_iff {n : ℕ} (i j : Fin (n + 2)) (δ : ℕ) :
    rowTau i - (δ : ℤ) < (j.val : ℤ) ↔ i.val ≤ j.val + δ := by
  rw [rowTau_apply]; omega

/-- The $(n + 2) \times (n + 2)$ transfer matrix $T_n^{(p)}(\delta)$
(`eq:def-T`, `thm-poly-p`). -/
noncomputable def transferMatGen (n p δ : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ :=
  Matrix.of fun i i' ↦
    ∑ j : Fin (n + 2),
      if rowTau i - (δ : ℤ) < (j.val : ℤ) then jointDistMatGen n p i' j else 0

/-- Entry evaluation of `transferMatGen`. -/
@[simp]
lemma transferMatGen_apply (n p δ : ℕ) (i i' : Fin (n + 2)) :
    transferMatGen n p δ i i' =
      ∑ j : Fin (n + 2),
        if rowTau i - (δ : ℤ) < (j.val : ℤ) then jointDistMatGen n p i' j else 0 := by rfl

/-- Combinatorial count interpretation of `transferMatGen n p δ i i'`: counts `s ∈ FSetGen n p`
with `topStat s = rowTau i'` and `rowTau i < indegStat p s + δ`. -/
lemma transferMatGen_eq_card (n p δ : ℕ) (i i' : Fin (n + 2)) :
    transferMatGen n p δ i i' =
      ((FSetGen n p).filter
        (fun s ↦ topStat s = rowTau i' ∧ rowTau i < (indegStat p s : ℤ) + (δ : ℤ))).card := by
  classical
  let indFin : (ℤ →₀ ℤ) → Fin (n + 2) := fun s ↦
    if h : s ∈ FSetGen n p then ⟨indegStat p s, by have := indegStat_le_of_mem_FSetGen h; omega⟩
    else 0
  rw [Finset.card_eq_sum_card_fiberwise (f := indFin) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _), transferMatGen_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hlt
  · rw [jointDistMatGen_apply, jointDistGen_def]
    congr 1; ext s
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hs, ht, hi⟩ ↦ ⟨⟨hs, ht, by omega⟩, by
        simp only [indFin, hs, ↓reduceDIte]; exact Fin.ext (by dsimp only; omega)⟩,
      fun ⟨⟨hs, ht, _⟩, hfj⟩ ↦ ?_⟩
    simp only [indFin, hs, ↓reduceDIte] at hfj
    have hval : indegStat p s = j.val := congrArg Fin.val hfj
    exact ⟨hs, ht, by omega⟩
  · symm; rw [Finset.card_eq_zero]; ext s
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨hs, _, hind⟩ hfj
    simp only [indFin, hs, ↓reduceDIte] at hfj
    have hval : indegStat p s = j.val := congrArg Fin.val hfj
    omega

/-- Entrywise monotonicity of $T_n^{(p)}(\delta)$ in $\delta$ (`def-uT`). -/
lemma transferMatGen_mono {n p δ₁ δ₂ : ℕ} (h : δ₁ ≤ δ₂) (i i' : Fin (n + 2)) :
    transferMatGen n p δ₁ i i' ≤ transferMatGen n p δ₂ i i' := by
  rw [transferMatGen_apply, transferMatGen_apply]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs <;> omega

/-- The $(n + 2) \times (n + 2)$ transfer matrix $T_n(\delta) = T_n^{(n)}(\delta)$ (`def-uT`). -/
noncomputable def transferMat (n δ : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ :=
  transferMatGen n n δ

/-- Definitional relation `transferMat n δ = transferMatGen n n δ`. -/
lemma transferMat_def (n δ : ℕ) : transferMat n δ = transferMatGen n n δ := by rfl

/-- Entry evaluation of `transferMat`. -/
@[simp]
lemma transferMat_apply (n δ : ℕ) (i i' : Fin (n + 2)) :
    transferMat n δ i i' =
      ∑ j : Fin (n + 2),
        if rowTau i - (δ : ℤ) < (j.val : ℤ) then jointDistMat n i' j else 0 := by
  rw [transferMat_def, transferMatGen_apply]; rfl

/-- Entrywise monotonicity of $T_n(\delta)$ in $\delta$ (`def-uT`). -/
lemma transferMat_mono {n δ₁ δ₂ : ℕ} (h : δ₁ ≤ δ₂) (i i' : Fin (n + 2)) :
    transferMat n δ₁ i i' ≤ transferMat n δ₂ i i' :=
  transferMatGen_mono h i i'

/-! ### Section 2: Proper Matrices and Principal Block on $\{1, \dots, n\}$ -/

/-- The proper joint-distribution matrix $A'^{(p)}_n$ obtained from $A^{(p)}_n$ by zeroing columns
$\rho = 0$ and $\rho = 1$ (`thm-proper`, `thm-asymptotics-p-proper`). -/
noncomputable def jointDistProperMatGen (n p : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ :=
  Matrix.of fun i j ↦ if 2 ≤ j.val then jointDistMatGen n p i j else 0

/-- Entry evaluation of `jointDistProperMatGen`. -/
@[simp]
lemma jointDistProperMatGen_apply (n p : ℕ) (i j : Fin (n + 2)) :
    jointDistProperMatGen n p i j = if 2 ≤ j.val then jointDistMatGen n p i j else 0 := by rfl

/-- The proper joint-distribution matrix $A'_n = A'^{(n)}_n$ (`thm-proper`). -/
noncomputable def jointDistProperMat (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ :=
  jointDistProperMatGen n n

/-- Definitional relation `jointDistProperMat n = jointDistProperMatGen n n`. -/
lemma jointDistProperMat_def (n : ℕ) : jointDistProperMat n = jointDistProperMatGen n n := by rfl

/-- Entry evaluation of `jointDistProperMat`. -/
@[simp]
lemma jointDistProperMat_apply (n : ℕ) (i j : Fin (n + 2)) :
    jointDistProperMat n i j = if 2 ≤ j.val then jointDistMat n i j else 0 := by
  rw [jointDistProperMat_def, jointDistProperMatGen_apply]; rfl

/-- The proper initial row vector $\boldsymbol{u}'^{(p)}_n$ of row sums of $A'^{(p)}_n$. -/
noncomputable def uProperVecGen (n p : ℕ) : Fin (n + 2) → ℕ :=
  fun i ↦ ∑ j : Fin (n + 2), jointDistProperMatGen n p i j

/-- Entry evaluation of `uProperVecGen`. -/
lemma uProperVecGen_apply (n p : ℕ) (i : Fin (n + 2)) :
    uProperVecGen n p i = ∑ j : Fin (n + 2), jointDistProperMatGen n p i j := by rfl

/-- Row $\tau = -1$ ($i = 0$) of $\boldsymbol{u}'^{(p)}_n$ vanishes identically. -/
@[simp]
lemma uProperVecGen_zero (n p : ℕ) : uProperVecGen n p 0 = 0 := by
  rw [uProperVecGen_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [jointDistProperMatGen_apply]
  split_ifs with hj
  · exact jointDistMatGen_eq_zero_of_lt (by simp only [Fin.val_zero]; omega)
  · rfl

/-- Row $\tau = 0$ ($i = 1$) of $\boldsymbol{u}'^{(p)}_n$ vanishes identically. -/
@[simp]
lemma uProperVecGen_one (n p : ℕ) : uProperVecGen n p 1 = 0 := by
  rw [uProperVecGen_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [jointDistProperMatGen_apply]
  split_ifs with hj
  · exact jointDistMatGen_eq_zero_of_lt (by
      have h1 : (1 : Fin (n + 2)).val = 1 := Fin.val_one' (n + 2)
      omega)
  · rfl

/-- Combinatorial count interpretation: for $p \ge 1$, `uProperVecGen n p i` counts
`s ∈ SProperGen n p` with `topStat s = rowTau i`. -/
lemma uProperVecGen_eq_card {n p : ℕ} (hp : 1 ≤ p) (i : Fin (n + 2)) :
    uProperVecGen n p i = ((SProperGen n p).filter (fun s ↦ topStat s = rowTau i)).card := by
  classical
  let indFin : (ℤ →₀ ℤ) → Fin (n + 2) := fun s ↦
    if h : s ∈ FSetGen n p then ⟨indegStat p s, by have := indegStat_le_of_mem_FSetGen h; omega⟩
    else 0
  rw [Finset.card_eq_sum_card_fiberwise (f := indFin) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _), uProperVecGen_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [jointDistProperMatGen_apply]
  split_ifs with hj
  · rw [jointDistMatGen_apply, jointDistGen_def]
    congr 1; ext s
    simp only [Finset.mem_filter, mem_SProperGen_iff_two_le_indeg hp]
    refine ⟨fun ⟨hs, ht, hi⟩ ↦ ⟨⟨⟨hs, by omega⟩, ht⟩, by
        simp only [indFin, hs, ↓reduceDIte]; exact Fin.ext (by dsimp only; omega)⟩,
      fun ⟨⟨⟨hs, _⟩, ht⟩, hfj⟩ ↦ ?_⟩
    simp only [indFin, hs, ↓reduceDIte] at hfj
    have hval : indegStat p s = j.val := congrArg Fin.val hfj
    exact ⟨hs, ht, by omega⟩
  · symm; rw [Finset.card_eq_zero]; ext s
    simp only [Finset.mem_filter, mem_SProperGen_iff_two_le_indeg hp, Finset.notMem_empty,
      iff_false, not_and]
    rintro ⟨⟨hs, h2⟩, _⟩ hfj
    simp only [indFin, hs, ↓reduceDIte] at hfj
    have hval : indegStat p s = j.val := congrArg Fin.val hfj
    omega

/-- Sum of entries of $\boldsymbol{u}'^{(p)}_n$ equals $|S_n^{(p)}|$ for $p \ge 1$. -/
lemma sum_uProperVecGen {n p : ℕ} (hp : 1 ≤ p) :
    ∑ i : Fin (n + 2), uProperVecGen n p i = (SProperGen n p).card := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun s : ℤ →₀ ℤ ↦
      if h : s ∈ FSetGen n p then tauToFin n (topStat_le_of_mem_FSetGen h) else 0)
    (s := SProperGen n p) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [uProperVecGen_eq_card hp]
  congr 1; ext s
  simp only [Finset.mem_filter]
  refine ⟨fun ⟨hs, ht⟩ ↦ ⟨hs, by
      have hfg : s ∈ FSetGen n p := SProperGen_subset_FSetGen n p hs
      simp only [hfg, ↓reduceDIte]
      exact rowTau_injective n (by rw [rowTau_tauToFin n (neg_one_le_topStat s), ht])⟩,
    fun ⟨hs, ht⟩ ↦ ⟨hs, by
      have hfg : s ∈ FSetGen n p := SProperGen_subset_FSetGen n p hs
      simp only [hfg, ↓reduceDIte] at ht
      have h' := congrArg rowTau ht
      rwa [rowTau_tauToFin n (neg_one_le_topStat s)] at h'⟩⟩

/-- The proper initial row vector $\boldsymbol{u}'_n = \boldsymbol{u}'^{(n)}_n$ (`thm-proper`). -/
noncomputable def uProperVec (n : ℕ) : Fin (n + 2) → ℕ := uProperVecGen n n

/-- Definitional relation `uProperVec n = uProperVecGen n n`. -/
lemma uProperVec_def (n : ℕ) : uProperVec n = uProperVecGen n n := by rfl

/-- Entry evaluation of `uProperVec`. -/
lemma uProperVec_apply (n : ℕ) (i : Fin (n + 2)) :
    uProperVec n i = ∑ j : Fin (n + 2), jointDistProperMat n i j := by
  rw [uProperVec_def, uProperVecGen_apply]; rfl

/-- Sum of entries of $\boldsymbol{u}'_n$ equals $|S_n|$ for $n \ge 1$. -/
lemma sum_uProperVec {n : ℕ} (hn : 1 ≤ n) :
    ∑ i : Fin (n + 2), uProperVec n i = (SProper n).card := by
  rw [uProperVec_def, sum_uProperVecGen hn, SProper_def]

/-- The proper transfer matrix $T'^{(p)}_n(\delta)$ built from $A'^{(p)}_n$ (`thm-proper`,
`thm-asymptotics-p-proper`). -/
noncomputable def transferProperMatGen (n p δ : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ :=
  Matrix.of fun i i' ↦
    ∑ j : Fin (n + 2),
      if rowTau i - (δ : ℤ) < (j.val : ℤ) then jointDistProperMatGen n p i' j else 0

/-- Entry evaluation of `transferProperMatGen`. -/
@[simp]
lemma transferProperMatGen_apply (n p δ : ℕ) (i i' : Fin (n + 2)) :
    transferProperMatGen n p δ i i' =
      ∑ j : Fin (n + 2),
        if rowTau i - (δ : ℤ) < (j.val : ℤ) then jointDistProperMatGen n p i' j else 0 := by rfl

/-- Column $\tau' = -1$ ($i' = 0$) of $T'^{(p)}_n(\delta)$ vanishes identically
(`lem-transfer-support`). -/
lemma transferProperMatGen_col_zero (n p δ : ℕ) (i : Fin (n + 2)) :
    transferProperMatGen n p δ i 0 = 0 := by
  rw [transferProperMatGen_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs with h1
  · rw [jointDistProperMatGen_apply]
    split_ifs with h2
    · exact jointDistMatGen_eq_zero_of_lt (by simp only [Fin.val_zero]; omega)
    · rfl
  · rfl

/-- Column $\tau' = 0$ ($i' = 1$) of $T'^{(p)}_n(\delta)$ vanishes identically
(`lem-transfer-support`). -/
lemma transferProperMatGen_col_one (n p δ : ℕ) (i : Fin (n + 2)) :
    transferProperMatGen n p δ i 1 = 0 := by
  rw [transferProperMatGen_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs with h1
  · rw [jointDistProperMatGen_apply]
    split_ifs with h2
    · exact jointDistMatGen_eq_zero_of_lt (by
        have h1v : (1 : Fin (n + 2)).val = 1 := Fin.val_one' (n + 2)
        omega)
    · rfl
  · rfl

/-- Combinatorial count interpretation of `transferProperMatGen n p δ i i'` for $p \ge 1$. -/
lemma transferProperMatGen_eq_card {n p : ℕ} (hp : 1 ≤ p) (δ : ℕ) (i i' : Fin (n + 2)) :
    transferProperMatGen n p δ i i' =
      ((SProperGen n p).filter
        (fun s ↦ topStat s = rowTau i' ∧ rowTau i < (indegStat p s : ℤ) + (δ : ℤ))).card := by
  classical
  let indFin : (ℤ →₀ ℤ) → Fin (n + 2) := fun s ↦
    if h : s ∈ FSetGen n p then ⟨indegStat p s, by have := indegStat_le_of_mem_FSetGen h; omega⟩
    else 0
  rw [Finset.card_eq_sum_card_fiberwise (f := indFin) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _), transferProperMatGen_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hlt
  · rw [jointDistProperMatGen_apply]
    split_ifs with h2
    · rw [jointDistMatGen_apply, jointDistGen_def]
      congr 1; ext s
      simp only [Finset.mem_filter, mem_SProperGen_iff_two_le_indeg hp]
      refine ⟨fun ⟨hs, ht, hi⟩ ↦ ⟨⟨⟨hs, by omega⟩, ht, by omega⟩, by
          simp only [indFin, hs, ↓reduceDIte]; exact Fin.ext (by dsimp only; omega)⟩,
        fun ⟨⟨⟨hs, _⟩, ht, _⟩, hfj⟩ ↦ ?_⟩
      simp only [indFin, hs, ↓reduceDIte] at hfj
      have hval : indegStat p s = j.val := congrArg Fin.val hfj
      exact ⟨hs, ht, by omega⟩
    · symm; rw [Finset.card_eq_zero]; ext s
      simp only [Finset.mem_filter, mem_SProperGen_iff_two_le_indeg hp, Finset.notMem_empty,
        iff_false, not_and]
      rintro ⟨⟨hs, hge⟩, _, _⟩ hfj
      simp only [indFin, hs, ↓reduceDIte] at hfj
      have hval : indegStat p s = j.val := congrArg Fin.val hfj
      omega
  · symm; rw [Finset.card_eq_zero]; ext s
    simp only [Finset.mem_filter, mem_SProperGen_iff_two_le_indeg hp, Finset.notMem_empty,
      iff_false, not_and]
    rintro ⟨⟨hs, _⟩, _, hind⟩ hfj
    simp only [indFin, hs, ↓reduceDIte] at hfj
    have hval : indegStat p s = j.val := congrArg Fin.val hfj
    omega

/-- Entrywise monotonicity of $T'^{(p)}_n(\delta)$ in $\delta$. -/
lemma transferProperMatGen_mono {n p δ₁ δ₂ : ℕ} (h : δ₁ ≤ δ₂) (i i' : Fin (n + 2)) :
    transferProperMatGen n p δ₁ i i' ≤ transferProperMatGen n p δ₂ i i' := by
  rw [transferProperMatGen_apply, transferProperMatGen_apply]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs <;> omega

/-- The proper transfer matrix $T'_n(\delta) = T'^{(n)}_n(\delta)$ (`thm-proper`). -/
noncomputable def transferProperMat (n δ : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ :=
  transferProperMatGen n n δ

/-- Definitional relation `transferProperMat n δ = transferProperMatGen n n δ`. -/
lemma transferProperMat_def (n δ : ℕ) : transferProperMat n δ = transferProperMatGen n n δ := by
  rfl

/-- Entry evaluation of `transferProperMat`. -/
@[simp]
lemma transferProperMat_apply (n δ : ℕ) (i i' : Fin (n + 2)) :
    transferProperMat n δ i i' =
      ∑ j : Fin (n + 2),
        if rowTau i - (δ : ℤ) < (j.val : ℤ) then jointDistProperMat n i' j else 0 := by
  rw [transferProperMat_def, transferProperMatGen_apply]; rfl

/-- Column $\tau' = -1$ ($i' = 0$) of $T'_n(\delta)$ vanishes identically. -/
lemma transferProperMat_col_zero (n δ : ℕ) (i : Fin (n + 2)) :
    transferProperMat n δ i 0 = 0 := transferProperMatGen_col_zero n n δ i

/-- Column $\tau' = 0$ ($i' = 1$) of $T'_n(\delta)$ vanishes identically. -/
lemma transferProperMat_col_one (n δ : ℕ) (i : Fin (n + 2)) :
    transferProperMat n δ i 1 = 0 := transferProperMatGen_col_one n n δ i

/-- All-ones vector on the proper principal block `Fin n`. -/
def onesBlock (n : ℕ) : Fin n → ℕ := fun _ ↦ 1

/-- Entry evaluation of `onesBlock`. -/
@[simp]
lemma onesBlock_apply (n : ℕ) (k : Fin n) : onesBlock n k = 1 := by rfl

/-- Dot product against `onesBlock` sums all entries. -/
@[simp]
lemma dotProduct_onesBlock {n : ℕ} (v : Fin n → ℕ) :
    v ⬝ᵥ onesBlock n = ∑ k : Fin n, v k := by
  simp [dotProduct]

/-- Restriction of $\boldsymbol{u}'^{(p)}_n$ to the principal block $\{1, \dots, n\}$. -/
noncomputable def uProperBlockGen (n p : ℕ) : Fin n → ℕ :=
  fun k ↦ uProperVecGen n p (properIdx k)

/-- Entry evaluation of `uProperBlockGen`. -/
@[simp]
lemma uProperBlockGen_apply (n p : ℕ) (k : Fin n) :
    uProperBlockGen n p k = uProperVecGen n p (properIdx k) := by rfl

/-- Restriction of $\boldsymbol{u}'_n$ to the principal block $\{1, \dots, n\}$. -/
noncomputable def uProperBlock (n : ℕ) : Fin n → ℕ := uProperBlockGen n n

/-- Entry evaluation of `uProperBlock`. -/
@[simp]
lemma uProperBlock_apply (n : ℕ) (k : Fin n) :
    uProperBlock n k = uProperVec n (properIdx k) := by rfl

/-- Positivity of every entry of $\boldsymbol{u}'^{(p)}_n$ on the principal block $\{1, \dots, n\}$
when $n \le p$. -/
lemma uProperBlockGen_pos {n p : ℕ} (hnp : n ≤ p) (k : Fin n) : 0 < uProperBlockGen n p k := by
  rw [uProperBlockGen_apply, uProperVecGen_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun j ↦ jointDistProperMatGen n p (properIdx k) j) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ (properIdx k)))
  rw [jointDistProperMatGen_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (by simp) h),
    jointDistMatGen_diag_eq_one hnp (properIdx k)]
  norm_num

/-- Positivity of every entry of $\boldsymbol{u}'_n$ on the principal block $\{1, \dots, n\}$. -/
lemma uProperBlock_pos (n : ℕ) (k : Fin n) : 0 < uProperBlock n k :=
  uProperBlockGen_pos le_rfl k

/-- Principal block of $T'^{(p)}_n(\delta)$ on $\{1, \dots, n\}$ indexed by `Fin n`. -/
noncomputable def transferProperBlockGen (n p δ : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun k k' ↦ transferProperMatGen n p δ (properIdx k) (properIdx k')

/-- Entry evaluation of `transferProperBlockGen`. -/
@[simp]
lemma transferProperBlockGen_apply (n p δ : ℕ) (k k' : Fin n) :
    transferProperBlockGen n p δ k k' =
      transferProperMatGen n p δ (properIdx k) (properIdx k') := by rfl

/-- Principal block of $T'_n(\delta)$ on $\{1, \dots, n\}$ indexed by `Fin n`. -/
noncomputable def transferProperBlock (n δ : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  transferProperBlockGen n n δ

/-- Definitional relation `transferProperBlock n δ = transferProperBlockGen n n δ`. -/
lemma transferProperBlock_def (n δ : ℕ) :
    transferProperBlock n δ = transferProperBlockGen n n δ := by rfl

/-- Entry evaluation of `transferProperBlock`. -/
@[simp]
lemma transferProperBlock_apply (n δ : ℕ) (k k' : Fin n) :
    transferProperBlock n δ k k' = transferProperMat n δ (properIdx k) (properIdx k') := by rfl

/-- Summing a function on `Fin (n + 2)` that vanishes at $0$ and $1$ reduces to `Fin n` via
`properIdx`. -/
lemma sum_fin_add_two_eq_sum_properIdx {n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin (n + 2) → M) (h0 : f 0 = 0) (h1 : f 1 = 0) :
    ∑ i : Fin (n + 2), f i = ∑ k : Fin n, f (properIdx k) := by
  rw [Fin.sum_univ_succ, h0, zero_add, Fin.sum_univ_succ,
    show (0 : Fin (n + 1)).succ = (1 : Fin (n + 2)) from Fin.ext (by
      rw [Fin.val_succ, Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega)]),
    h1, zero_add]
  exact Finset.sum_congr rfl fun k _ ↦ congrArg f (Fin.ext (by simp))

/-- Left multiplication by a vector supported on $\{1, \dots, n\}$ reduces to the principal block.
-/
lemma vecMul_transferProperMatGen_properIdx {n p δ : ℕ} {v : Fin (n + 2) → ℕ}
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) (k' : Fin n) :
    (v ᵥ* transferProperMatGen n p δ) (properIdx k') =
      ((fun k ↦ v (properIdx k)) ᵥ* transferProperBlockGen n p δ) k' := by
  simp only [vecMul, dotProduct]
  exact sum_fin_add_two_eq_sum_properIdx
    (fun i ↦ v i * transferProperMatGen n p δ i (properIdx k'))
    (by simp [hv0]) (by simp [hv1])

/-- Left multiplication by `transferProperMatGen` always vanishes at indices $0$ and $1$. -/
lemma vecMul_transferProperMatGen_zero_one (n p δ : ℕ) (v : Fin (n + 2) → ℕ) :
    (v ᵥ* transferProperMatGen n p δ) 0 = 0 ∧
      (v ᵥ* transferProperMatGen n p δ) 1 = 0 := by
  constructor
  · simp only [vecMul, dotProduct, transferProperMatGen_col_zero, mul_zero, Finset.sum_const_zero]
  · simp only [vecMul, dotProduct, transferProperMatGen_col_one, mul_zero, Finset.sum_const_zero]

/-- List-product reduction from `transferProperMatGen` to `transferProperBlockGen` when starting
from `uProperVecGen`. -/
lemma uProperVecGen_vecMul_list_prod_eq_block (n p : ℕ) (gs : List ℕ) :
    (uProperVecGen n p ᵥ* (gs.map (transferProperMatGen n p)).prod) 0 = 0 ∧
    (uProperVecGen n p ᵥ* (gs.map (transferProperMatGen n p)).prod) 1 = 0 ∧
    ∀ k : Fin n,
      (uProperVecGen n p ᵥ* (gs.map (transferProperMatGen n p)).prod) (properIdx k) =
        (uProperBlockGen n p ᵥ* (gs.map (transferProperBlockGen n p)).prod) k := by
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs δ ih =>
    rcases ih with ⟨h0, h1, hblk⟩
    simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      ← Matrix.vecMul_vecMul]
    refine ⟨(vecMul_transferProperMatGen_zero_one n p δ _).1,
      (vecMul_transferProperMatGen_zero_one n p δ _).2, fun k ↦ ?_⟩
    rw [vecMul_transferProperMatGen_properIdx h0 h1]
    congr 1; ext j; exact hblk j

/-- Scalar product reduction from `transferProperMatGen` to `transferProperBlockGen`. -/
lemma uProperVecGen_vecMul_list_prod_dot_ones (n p : ℕ) (gs : List ℕ) :
    (uProperVecGen n p ᵥ* (gs.map (transferProperMatGen n p)).prod) ⬝ᵥ onesVec n =
      (uProperBlockGen n p ᵥ* (gs.map (transferProperBlockGen n p)).prod) ⬝ᵥ onesBlock n := by
  have ⟨h0, h1, hblk⟩ := uProperVecGen_vecMul_list_prod_eq_block n p gs
  rw [dotProduct_onesVec, dotProduct_onesBlock, sum_fin_add_two_eq_sum_properIdx _ h0 h1]
  exact Finset.sum_congr rfl fun k _ ↦ hblk k

/-- Power reduction from `transferProperMatGen` to `transferProperBlockGen`. -/
lemma uProperVecGen_vecMul_pow_dot_ones (n p δ k : ℕ) :
    (uProperVecGen n p ᵥ* transferProperMatGen n p δ ^ k) ⬝ᵥ onesVec n =
      (uProperBlockGen n p ᵥ* transferProperBlockGen n p δ ^ k) ⬝ᵥ onesBlock n := by
  have h := uProperVecGen_vecMul_list_prod_dot_ones n p (List.replicate k δ)
  simpa [List.map_replicate, List.prod_replicate] using h

/-! ### Section 3: Support of the Transfer Matrix (`lem-transfer-support`) -/

/-- Support of $T_n^{(p)}(\delta)$ for $n \le p$: $T_n^{(p)}(\delta)[i, i'] > 0 \iff
\tau' \ge \tau - \delta$ (`lem-transfer-support`, `eq:transfer-support`). -/
theorem transferMatGen_pos_iff {n p : ℕ} (hnp : n ≤ p) (δ : ℕ) (i i' : Fin (n + 2)) :
    0 < transferMatGen n p δ i i' ↔ rowTau i - (δ : ℤ) ≤ rowTau i' := by
  rw [transferMatGen_apply, Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  constructor
  · rintro ⟨j, _, hj⟩
    split_ifs at hj with hlt
    · have hji' : j.val ≤ i'.val := by
        by_contra hgt
        have := jointDistMatGen_eq_zero_of_lt (n := n) (p := p) (i := i') (j := j) (by omega)
        omega
      simp only [rowTau_apply] at hlt ⊢; omega
    · omega
  · intro hle
    refine ⟨i', Finset.mem_univ i', ?_⟩
    have hlt : rowTau i - (δ : ℤ) < (i'.val : ℤ) := by
      simp only [rowTau_apply] at hle ⊢; omega
    simp only [hlt, ↓reduceIte, jointDistMatGen_diag_eq_one hnp i']
    norm_num

/-- **Lemma `lem-transfer-support`** (improper part):
$T_n(\delta)[\tau][\tau'] > 0 \iff \tau' \ge \tau - \delta$. -/
theorem transferMat_pos_iff (n δ : ℕ) (i i' : Fin (n + 2)) :
    0 < transferMat n δ i i' ↔ rowTau i - (δ : ℤ) ≤ rowTau i' :=
  transferMatGen_pos_iff le_rfl δ i i'

/-- Support of $T'^{(p)}_n(\delta)$ on columns $\tau' \ge 1$ ($i' \ge 2$) when $n \le p$
(`lem-transfer-support`). -/
theorem transferProperMatGen_pos_iff {n p : ℕ} (hnp : n ≤ p) (δ : ℕ) (i i' : Fin (n + 2))
    (hi' : 2 ≤ i'.val) :
    0 < transferProperMatGen n p δ i i' ↔ rowTau i - (δ : ℤ) ≤ rowTau i' := by
  rw [transferProperMatGen_apply, Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  constructor
  · rintro ⟨j, _, hj⟩
    split_ifs at hj with hlt
    · rw [jointDistProperMatGen_apply] at hj
      split_ifs at hj with h2
      · have hji' : j.val ≤ i'.val := by
          by_contra hgt
          have := jointDistMatGen_eq_zero_of_lt (n := n) (p := p) (i := i') (j := j) (by omega)
          omega
        simp only [rowTau_apply] at hlt ⊢; omega
      · omega
    · omega
  · intro hle
    refine ⟨i', Finset.mem_univ i', ?_⟩
    have hlt : rowTau i - (δ : ℤ) < (i'.val : ℤ) := by
      simp only [rowTau_apply] at hle ⊢; omega
    simp only [hlt, ↓reduceIte, jointDistProperMatGen_apply, hi',
      jointDistMatGen_diag_eq_one hnp i']
    norm_num

/-- **Lemma `lem-transfer-support`** (proper part): on columns $\tau' \in \{1, \dots, n\}$,
$T'_n(\delta)[\tau][\tau'] > 0 \iff \tau' \ge \tau - \delta$. -/
theorem transferProperMat_pos_iff (n δ : ℕ) (i i' : Fin (n + 2)) (hi' : 2 ≤ i'.val) :
    0 < transferProperMat n δ i i' ↔ rowTau i - (δ : ℤ) ≤ rowTau i' :=
  transferProperMatGen_pos_iff le_rfl δ i i' hi'

/-- Support of the proper principal block on `Fin n`:
$T'_n(\delta)[k, k'] > 0 \iff k' \ge k - \delta$. -/
theorem transferProperBlock_pos_iff (n δ : ℕ) (k k' : Fin n) :
    0 < transferProperBlock n δ k k' ↔ (k.val : ℤ) - (δ : ℤ) ≤ (k'.val : ℤ) := by
  rw [transferProperBlock_apply,
    transferProperMat_pos_iff n δ (properIdx k) (properIdx k') (by simp)]
  simp only [rowTau_properIdx]; omega

/-! ### Section 4: Normal Form and Threshold Saturation (`prop-normalform`, `rem-normalform`) -/

/-- The base matrix $B_n^{(p)} = T_n^{(p)}(0)$ (`eq:def-B`). -/
noncomputable def baseMatGen (n p : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ :=
  transferMatGen n p 0

/-- Definitional formula for `baseMatGen`. -/
lemma baseMatGen_def (n p : ℕ) : baseMatGen n p = transferMatGen n p 0 := by rfl

/-- The base matrix $B_n = T_n(0)$ (`eq:def-B`). -/
noncomputable def baseMat (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ := transferMat n 0

/-- Definitional formula for `baseMat`. -/
lemma baseMat_def (n : ℕ) : baseMat n = transferMat n 0 := by rfl

/-- The saturating one-step shift matrix $P_n$ on `Fin (n + 2)`:
$P_n[\tau][\tau'] = 1$ iff $\tau' = \max(\tau - 1, -1)$ (`eq:def-P`). -/
def shiftMat (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ :=
  Matrix.of fun i j ↦ if j.val = i.val - 1 then 1 else 0

/-- Entry evaluation of `shiftMat`. -/
@[simp]
lemma shiftMat_apply (n : ℕ) (i j : Fin (n + 2)) :
    shiftMat n i j = if j.val = i.val - 1 then 1 else 0 := by rfl

/-- Powers of the saturating shift matrix: $(P_n^\delta)[i, j] = 1$ iff $j = i - \delta$ (in
`ℕ`, clamping at $0$, i.e. $\tau = -1$). -/
lemma shiftMat_pow_apply (n δ : ℕ) (i j : Fin (n + 2)) :
    (shiftMat n ^ δ) i j = if j.val = i.val - δ then 1 else 0 := by
  induction δ generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    simp only [Nat.sub_zero, Fin.ext_iff, eq_comm]
  | succ δ ih =>
    rw [pow_succ, Matrix.mul_apply]
    let k₀ : Fin (n + 2) := ⟨i.val - δ, by omega⟩
    rw [Finset.sum_eq_single k₀]
    · rw [ih, shiftMat_apply]
      simp only [k₀, ↓reduceIte, one_mul, Nat.sub_sub]
    · intro k _ hk
      have hne : k.val ≠ i.val - δ := fun h ↦ hk (Fin.ext h)
      rw [ih]; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Normal form for general $p$: $T_n^{(p)}(\delta) = P_n^\delta B_n^{(p)}$ (`eq:normalform`). -/
theorem transferMatGen_eq_shiftMat_pow_mul_baseMatGen (n p δ : ℕ) :
    transferMatGen n p δ = shiftMat n ^ δ * baseMatGen n p := by
  ext i i'
  rw [Matrix.mul_apply]
  let k₀ : Fin (n + 2) := ⟨i.val - δ, by omega⟩
  rw [Finset.sum_eq_single k₀]
  · rw [shiftMat_pow_apply]
    simp only [k₀, ↓reduceIte, one_mul, baseMatGen_def, transferMatGen_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : (rowTau i - (δ : ℤ) < (j.val : ℤ)) ↔
        (rowTau k₀ - ((0 : ℕ) : ℤ) < (j.val : ℤ)) := by
      rw [rowTau_sub_lt_iff, rowTau_sub_lt_iff]; dsimp only [k₀]; omega
    exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · intro k _ hk
    have hne : k.val ≠ i.val - δ := fun h ↦ hk (Fin.ext h)
    rw [shiftMat_pow_apply]; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Proposition `prop-normalform` (`eq:normalform`)**: $T_n(\delta) = P_n^\delta B_n$. -/
theorem transferMat_eq_shiftMat_pow_mul_baseMat (n δ : ℕ) :
    transferMat n δ = shiftMat n ^ δ * baseMat n :=
  transferMatGen_eq_shiftMat_pow_mul_baseMatGen n n δ

/-- Initial vector identity for general $p$: $\boldsymbol{u}_n^{(p)} = e_{-1}^\top B_n^{(p)}$
(`eq:normalform-u`). -/
theorem uVecGen_eq_single_vecMul_baseMatGen (n p : ℕ) :
    uVecGen n p = Pi.single (0 : Fin (n + 2)) (1 : ℕ) ᵥ* baseMatGen n p := by
  ext i'
  simp only [vecMul, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, baseMatGen_def, transferMatGen_apply,
    uVecGen_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  symm; rw [ite_eq_left_iff]; intro h; exfalso; apply h
  simp only [rowTau_apply, Fin.val_zero]; omega

/-- **Proposition `prop-normalform` (`eq:normalform-u`)**: $\boldsymbol{u}_n = e_{-1}^\top B_n$. -/
theorem uVec_eq_single_vecMul_baseMat (n : ℕ) :
    uVec n = Pi.single (0 : Fin (n + 2)) (1 : ℕ) ᵥ* baseMat n :=
  uVecGen_eq_single_vecMul_baseMatGen n n

/-- Saturation of $P_n$ (`rem-normalform`): $P_n^\delta = \boldsymbol{1}_n e_{-1}^\top$ for every
$\delta \ge n + 1$. -/
theorem shiftMat_pow_eq_of_ge {n δ : ℕ} (hδ : n + 1 ≤ δ) :
    shiftMat n ^ δ = Matrix.vecMulVec (onesVec n) (Pi.single (0 : Fin (n + 2)) (1 : ℕ)) := by
  ext i j
  rw [shiftMat_pow_apply, Matrix.vecMulVec_apply, onesVec_apply, one_mul, Pi.single_apply]
  have h0 : i.val - δ = 0 := by omega
  rw [h0]
  by_cases hj : j = 0
  · subst hj; simp
  · have hne : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp [hj, hne]

/-- Rank-one saturation of $T_n^{(p)}(\delta)$ above the threshold $\delta \ge n + 1$
(`rem-normalform`, `prop-perron-threshold`). -/
theorem transferMatGen_eq_of_ge {n p δ : ℕ} (hδ : n + 1 ≤ δ) :
    transferMatGen n p δ = Matrix.vecMulVec (onesVec n) (uVecGen n p) := by
  ext i i'
  rw [transferMatGen_apply, Matrix.vecMulVec_apply, onesVec_apply, one_mul, uVecGen_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ite_eq_left_iff]; intro h; exfalso; apply h
  rw [rowTau_sub_lt_iff]; omega

/-- Gap clamping (`rem-normalform`): $T_n^{(p)}(\delta) = T_n^{(p)}(\min(\delta, n + 1))$. -/
theorem transferMatGen_eq_min (n p δ : ℕ) :
    transferMatGen n p δ = transferMatGen n p (min δ (n + 1)) := by
  by_cases h : δ ≤ n + 1
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega), transferMatGen_eq_of_ge (by omega : n + 1 ≤ δ),
      transferMatGen_eq_of_ge le_rfl]

/-- Rank-one saturation of the proper principal block above the threshold $\delta \ge n - 1$
(`prop-perron-threshold`). -/
theorem transferProperBlockGen_eq_of_ge {n p δ : ℕ} (hδ : n - 1 ≤ δ) :
    transferProperBlockGen n p δ = Matrix.vecMulVec (onesBlock n) (uProperBlockGen n p) := by
  ext k k'
  rw [transferProperBlockGen_apply, transferProperMatGen_apply, Matrix.vecMulVec_apply,
    onesBlock_apply, one_mul, uProperBlockGen_apply, uProperVecGen_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [jointDistProperMatGen_apply]
  split_ifs with hlt h2
  · rfl
  · rfl
  · exfalso; apply hlt; rw [rowTau_sub_lt_iff, properIdx_val]; omega
  · rfl

end

end Papers.arxiv_2610_14985
