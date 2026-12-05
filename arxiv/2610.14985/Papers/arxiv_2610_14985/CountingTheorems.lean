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
public import Papers.arxiv_2610_14985.ExteriorModules
public import Papers.arxiv_2610_14985.Linusson
public import Papers.arxiv_2610_14985.TransferMatrix
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Main Transfer-Matrix Counting Theorems and Exact Product Thresholds

This module proves the main transfer-matrix counting theorems (`thm-main`, `thm-proper`,
`thm-poly-p` matrix formula, `eq:proper-p-product`), the rank-1 specialization (`cor-r1`),
gap-reversal symmetry (`rem-gap-reversal`), the normal-form product identity (`prop-normalform`)
and gap-clamping invariance (`rem-normalform`), and the exact product-regime threshold
characterizations (`prop-threshold`, `prop-proper-threshold`) for Jan Snellman's paper *"Hilbert
functions over the exterior algebra and $f$-vectors in higher rank II: Generalizing Linusson's
count to sumsets of f-vectors"* (`arXiv:2610.14985`).

## Main declarations

- `gapList`, `gapList_def`, `gapList_getElem`, `constShift`, `zeroShift`, `transferProdGen`,
  `transferProd`, `transferProperProdGen`, `transferProperProd`: ordered gap lists and
  transfer-matrix products.
- `uVecGen_vecMul_transferProdGen`, `card_CTSetGen_eq_transferProdGen`,
  `card_FFSetGen_eq_transferProdGen`, `card_FFSet_eq_transferProd`: the improper transfer-matrix
  counting theorems (`thm-main`, `eq:auto-15`, `eq:auto-20`).
- `card_FFSet_one`, `card_FFSet_reflectShifts`, `linussonF_sub_eq_linussonF_pred`,
  `card_FFSet_eq_normalForm`, `card_FFSetGen_eq_of_min_gap_eq`, `card_FFSet_eq_of_min_gap_eq`:
  rank-1 corollary (`cor-r1`), gap-reversal invariance (`rem-gap-reversal`), equivalent form of
  Proposition `prop-fnn2` (`eq:Fnn2-equivalent`), normal-form product identity
  (`eq:normalform-product`), and gap clamping (`rem-normalform`).
- `uProperVecGen_vecMul_transferProperProdGen`, `card_FFProperGen_eq_transferProperProdGen`,
  `card_FFProper_eq_transferProperProd`, `card_FFProperGen_eq_of_min_gap_eq`,
  `card_FFProper_eq_of_min_gap_eq`, `card_FFProper_zero_ne_transferProperProd`: the proper
  counting theorems (`thm-proper`, `eq:auto-16`, `eq:proper-p-product`), proper gap clamping
  (`rem-normalform`, `rem-proper-p`), and $n = 0$ sharpness.
- `card_FFSet_eq_pow_iff`, `violating_pair_at_gap_n`, `card_FFSet_two_at_gap_n`,
  `card_FFProperGen_eq_pow_iff`, `card_FFProper_eq_pow_iff`: exact thresholds $\delta_i \ge n + 1$
  and $\delta_i \ge n - 1$ (`prop-threshold`, `prop-proper-threshold`).

## Source correspondence

- Compiled TeX: `exterior-convex_article2_arxiv.tex`
  (`arXiv:2610.14985`).
-  (`obs-fnn2`): `linussonF_sub_eq_linussonF_pred`.
- : `card_FFSet_reflectShifts`.
-  (`eq:auto-15`): `card_FFSet_eq_transferProd`.
- : `card_FFSet_one`.
- : `card_FFSet_eq_pow_iff`, `violating_pair_at_gap_n`,
  `card_FFSet_two_at_gap_n`.
-  (`eq:auto-16`): `card_FFProper_eq_transferProperProd`,
  `card_FFProper_zero_ne_transferProperProd`.
- : `card_FFProper_eq_pow_iff`, `card_FFProperGen_eq_pow_iff`.
-  (`prop-normalform`): `card_FFSet_eq_normalForm`.
- , : `card_FFSetGen_eq_of_min_gap_eq`,
  `card_FFSet_eq_of_min_gap_eq`, `card_FFProperGen_eq_of_min_gap_eq`,
  `card_FFProper_eq_of_min_gap_eq`.
-  (`thm-poly-p`),
  (`thm-asymptotics-p-proper`): `card_FFSetGen_eq_transferProdGen`,
  `card_FFProperGen_eq_transferProperProdGen`.
-/

namespace Papers.arxiv_2610_14985

open Matrix

public section

/-! ### Section 1: Gap Lists and Ordered Transfer-Matrix Products -/

/-- The list of consecutive non-negative gaps $\delta_i = (d_i - d_{i-1})_+$ of a shift vector
`d : Fin r → ℤ`. -/
def gapList {r : ℕ} (d : Fin r → ℤ) : List ℕ :=
  List.ofFn fun i : Fin (r - 1) ↦ (d ⟨i.val + 1, by omega⟩ - d ⟨i.val, by omega⟩).toNat

/-- Definitional formula for `gapList`. -/
lemma gapList_def {r : ℕ} (d : Fin r → ℤ) :
    gapList d =
      List.ofFn fun i : Fin (r - 1) ↦ (d ⟨i.val + 1, by omega⟩ - d ⟨i.val, by omega⟩).toNat := by
  rfl

/-- Length of `gapList d` is `r - 1`. -/
@[simp]
lemma gapList_length {r : ℕ} (d : Fin r → ℤ) : (gapList d).length = r - 1 := by
  simp [gapList]

/-- Element lookup for `gapList d`. -/
@[simp]
lemma gapList_getElem {r : ℕ} (d : Fin r → ℤ) (i : ℕ) (hi : i < (gapList d).length) :
    (gapList d)[i] =
      (d ⟨i + 1, by rw [gapList_length] at hi; omega⟩ -
        d ⟨i, by rw [gapList_length] at hi; omega⟩).toNat := by
  simp only [gapList, List.getElem_ofFn]

/-- For $r = 1$, `gapList d` is empty. -/
@[simp]
lemma gapList_one (d : Fin 1 → ℤ) : gapList d = [] := by
  simp [gapList]

/-- Peeling the last element off `gapList` for `r + 2` shifts. -/
lemma gapList_succ_succ {r : ℕ} (d : Fin (r + 2) → ℤ) :
    gapList d =
      gapList (Fin.init d) ++ [(d (Fin.last (r + 1)) - d (Fin.castSucc (Fin.last r))).toNat] := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [gapList, List.length_ofFn] at hi1
    by_cases hlt : i < r
    · rw [List.getElem_append_left (by simp only [gapList, List.length_ofFn]; omega)]
      simp only [gapList, List.getElem_ofFn, Fin.init, Fin.castSucc, Fin.castAdd_mk]
    · have hieq : i = r := by omega
      subst hieq
      rw [List.getElem_append_right (by simp only [gapList, List.length_ofFn]; omega)]
      simp only [gapList, List.length_ofFn, List.getElem_singleton,
        List.getElem_ofFn, Fin.last, Fin.castSucc, Fin.castAdd_mk]

/-- Constant-gap shift vector $(0, \delta, 2\delta, \dots, (r - 1)\delta)$ (`eq:def-ar`). -/
def constShift (r δ : ℕ) : Fin r → ℤ := fun i ↦ ((i.val * δ : ℕ) : ℤ)

/-- Evaluation of `constShift`. -/
@[simp]
lemma constShift_apply (r δ : ℕ) (i : Fin r) :
    constShift r δ i = ((i.val * δ : ℕ) : ℤ) := by rfl

/-- `constShift r δ` is monotone. -/
lemma constShift_monotone (r δ : ℕ) : Monotone (constShift r δ) := by
  intro i j hij; simp only [constShift_apply, Nat.cast_le]
  exact Nat.mul_le_mul_right δ (Fin.le_iff_val_le_val.mp hij)

/-- `gapList` of `constShift r δ` is `List.replicate (r - 1) δ`. -/
@[simp]
lemma gapList_constShift (r δ : ℕ) : gapList (constShift r δ) = List.replicate (r - 1) δ := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [gapList, List.getElem_ofFn, constShift_apply, List.getElem_replicate]
    have : (((i + 1) * δ : ℕ) : ℤ) - ((i * δ : ℕ) : ℤ) = (δ : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]

/-- All-zero shift vector $0^r = (0, \dots, 0)$ (`prop-delta0`, `thm-delta0-degrees`). -/
def zeroShift (r : ℕ) : Fin r → ℤ := fun _ ↦ 0

/-- Evaluation of `zeroShift`. -/
@[simp]
lemma zeroShift_apply (r : ℕ) (i : Fin r) : zeroShift r i = 0 := by rfl

/-- `zeroShift r` agrees with `constShift r 0`. -/
lemma zeroShift_eq_constShift (r : ℕ) : zeroShift r = constShift r 0 := by
  ext i; simp

/-- `zeroShift r` is monotone. -/
lemma zeroShift_monotone (r : ℕ) : Monotone (zeroShift r) := by
  intro _ _ _; simp

/-- Ordered product $T_n^{(p)}(\delta_2) \cdots T_n^{(p)}(\delta_r)$ (`thm-main`, `thm-poly-p`). -/
noncomputable def transferProdGen (n p : ℕ) {r : ℕ} (d : Fin r → ℤ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ :=
  ((gapList d).map (transferMatGen n p)).prod

/-- Definitional formula for `transferProdGen`. -/
lemma transferProdGen_def (n p : ℕ) {r : ℕ} (d : Fin r → ℤ) :
    transferProdGen n p d = ((gapList d).map (transferMatGen n p)).prod := by rfl

/-- At $r = 1$, `transferProdGen` is the identity matrix. -/
@[simp]
lemma transferProdGen_one (n p : ℕ) (d : Fin 1 → ℤ) : transferProdGen n p d = 1 := by
  simp [transferProdGen]

/-- For constant gap $\delta$, `transferProdGen` is $T_n^{(p)}(\delta)^{r - 1}$. -/
@[simp]
lemma transferProdGen_constShift (n p r δ : ℕ) :
    transferProdGen n p (constShift r δ) = transferMatGen n p δ ^ (r - 1) := by
  simp [transferProdGen]

/-- Ordered product $T_n(\delta_2) \cdots T_n(\delta_r)$ (`thm-main`). -/
noncomputable def transferProd (n : ℕ) {r : ℕ} (d : Fin r → ℤ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ :=
  transferProdGen n n d

/-- Definitional relation `transferProd n d = transferProdGen n n d`. -/
lemma transferProd_def (n : ℕ) {r : ℕ} (d : Fin r → ℤ) :
    transferProd n d = transferProdGen n n d := by rfl

/-- For constant gap $\delta$, `transferProd` is $T_n(\delta)^{r - 1}$. -/
@[simp]
lemma transferProd_constShift (n r δ : ℕ) :
    transferProd n (constShift r δ) = transferMat n δ ^ (r - 1) := by
  rw [transferProd_def, transferProdGen_constShift, transferMat_def]

/-- Ordered product $T'^{(p)}_n(\delta_2) \cdots T'^{(p)}_n(\delta_r)$ (`thm-proper`,
`thm-asymptotics-p-proper`). -/
noncomputable def transferProperProdGen (n p : ℕ) {r : ℕ} (d : Fin r → ℤ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ :=
  ((gapList d).map (transferProperMatGen n p)).prod

/-- Definitional formula for `transferProperProdGen`. -/
lemma transferProperProdGen_def (n p : ℕ) {r : ℕ} (d : Fin r → ℤ) :
    transferProperProdGen n p d = ((gapList d).map (transferProperMatGen n p)).prod := by rfl

/-- For constant gap $\delta$, `transferProperProdGen` is $T'^{(p)}_n(\delta)^{r - 1}$. -/
@[simp]
lemma transferProperProdGen_constShift (n p r δ : ℕ) :
    transferProperProdGen n p (constShift r δ) = transferProperMatGen n p δ ^ (r - 1) := by
  simp [transferProperProdGen]

/-- Ordered product $T'_n(\delta_2) \cdots T'_n(\delta_r)$ (`thm-proper`). -/
noncomputable def transferProperProd (n : ℕ) {r : ℕ} (d : Fin r → ℤ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ :=
  transferProperProdGen n n d

/-- Definitional relation `transferProperProd n d = transferProperProdGen n n d`. -/
lemma transferProperProd_def (n : ℕ) {r : ℕ} (d : Fin r → ℤ) :
    transferProperProd n d = transferProperProdGen n n d := by rfl

/-- For constant gap $\delta$, `transferProperProd` is $T'_n(\delta)^{r - 1}$. -/
@[simp]
lemma transferProperProd_constShift (n r δ : ℕ) :
    transferProperProd n (constShift r δ) = transferProperMat n δ ^ (r - 1) := by
  rw [transferProperProd_def, transferProperProdGen_constShift, transferProperMat_def]

/-! ### Section 2: Main Counting Theorems (`thm-main`, `cor-r1`, `thm-proper`) -/

private lemma isChainedGen_snoc_iff {p r : ℕ} (d : Fin (r + 2) → ℤ) (t : Fin (r + 2) → (ℤ →₀ ℤ)) :
    IsChainedGen p d t ↔
      IsChainedGen p (Fin.init d) (Fin.init t) ∧
        topStat (t (Fin.castSucc (Fin.last r))) <
          (indegStat p (t (Fin.last (r + 1))) : ℤ) +
            (d (Fin.last (r + 1)) - d (Fin.castSucc (Fin.last r))) := by
  rw [isChainedGen_def, isChainedGen_def]
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · simpa [Fin.init, Fin.castSucc] using h (Fin.castSucc i) (by simp; omega)
    · have h1 := h (Fin.castSucc (Fin.last r)) (by simp)
      have hlast : (⟨(Fin.castSucc (Fin.last r)).val + 1, by simp⟩ : Fin (r + 2)) =
          Fin.last (r + 1) := Fin.ext (by simp)
      rw [hlast] at h1
      omega
  · rintro ⟨hinit, hlast⟩ i hi
    by_cases hlt : i.val + 1 < r + 1
    · have h1 := hinit ⟨i.val, by omega⟩ hlt
      have heq1 : Fin.castSucc (⟨i.val, by omega⟩ : Fin (r + 1)) = i := Fin.ext rfl
      have heq2 : Fin.castSucc (⟨i.val + 1, hlt⟩ : Fin (r + 1)) = ⟨i.val + 1, hi⟩ := Fin.ext rfl
      simpa only [Fin.init, heq1, heq2] using h1
    · have heq : i.val = r := by omega
      have hi1 : i = Fin.castSucc (Fin.last r) := Fin.ext (by simp [heq])
      have hi2 : (⟨i.val + 1, hi⟩ : Fin (r + 2)) = Fin.last (r + 1) := Fin.ext (by simp [heq])
      rw [congrArg t hi1, congrArg d hi1, congrArg t hi2, congrArg d hi2]
      omega

/-- Layer-by-layer transfer-matrix identity for chained tuples: entry `i` of
$\boldsymbol{u}_n^{(p)} T_n^{(p)}(\delta_2) \cdots T_n^{(p)}(\delta_r)$ counts the chained tuples
in $\mathrm{CT}^{(p)}(n; \boldsymbol{d})$ whose last component has
$\mathrm{top} = \mathrm{rowTau}(i)$. -/
theorem uVecGen_vecMul_transferProdGen (n p : ℕ) {r : ℕ} (hr : 1 ≤ r) {d : Fin r → ℤ}
    (hd : Monotone d) (i : Fin (n + 2)) :
    (uVecGen n p ᵥ* transferProdGen n p d) i =
      ((CTSetGen n p d).filter (fun t ↦ topStat (t ⟨r - 1, by omega⟩) = rowTau i)).card := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  induction m generalizing i with
  | zero =>
    simp only [transferProdGen_one, Matrix.vecMul_one, uVecGen_eq_card, Nat.add_sub_cancel]
    refine Finset.card_bij (fun s _ ↦ fun _ : Fin 1 ↦ s) ?_ ?_ ?_
    · intro s hs; rw [Finset.mem_filter] at hs ⊢
      exact ⟨mem_CTSetGen_iff.mpr ⟨fun _ ↦ hs.1, by
        rw [isChainedGen_def]; intro j hj; omega⟩, hs.2⟩
    · intro s₁ _ s₂ _ h; exact congrFun h 0
    · intro t ht; rw [Finset.mem_filter, mem_CTSetGen_iff] at ht
      exact ⟨t 0, Finset.mem_filter.mpr ⟨ht.1.1 0, ht.2⟩, funext fun j ↦ by fin_cases j; rfl⟩
  | succ m ih =>
    set δ : ℕ := (d (Fin.last (m + 1)) - d (Fin.castSucc (Fin.last m))).toNat
    have hδ_eq : (δ : ℤ) = d (Fin.last (m + 1)) - d (Fin.castSucc (Fin.last m)) := by
      have := hd (show Fin.castSucc (Fin.last m) ≤ Fin.last (m + 1) by simp [Fin.le_def])
      exact Int.toNat_of_nonneg (by omega)
    rw [transferProdGen_def, gapList_succ_succ, List.map_append, List.map_singleton,
      List.prod_append, List.prod_singleton, ← Matrix.vecMul_vecMul]
    change ∑ k : Fin (n + 2),
        (uVecGen n p ᵥ* transferProdGen n p (Fin.init d)) k * transferMatGen n p δ k i = _
    have hinit_mono : Monotone (Fin.init d) := fun a b hab ↦
      hd (Fin.castSucc_le_castSucc_iff.mpr hab)
    have hsum : ∑ k : Fin (n + 2),
        (uVecGen n p ᵥ* transferProdGen n p (Fin.init d)) k * transferMatGen n p δ k i =
        ∑ k : Fin (n + 2),
          (((CTSetGen n p (Fin.init d)).filter
              (fun t ↦ topStat (t (Fin.last m)) = rowTau k)) ×ˢ
            ((FSetGen n p).filter
              (fun s ↦ topStat s = rowTau i ∧
                rowTau k < (indegStat p s : ℤ) + (δ : ℤ)))).card := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ih k (Nat.succ_pos m) hinit_mono, transferMatGen_eq_card, Finset.card_product]
      rfl
    rw [hsum, ← Finset.card_biUnion]
    · refine Finset.card_bij (fun ts _ ↦ Fin.snoc ts.1 ts.2) ?_ ?_ ?_
      · intro ts hts
        rw [Finset.mem_biUnion] at hts
        obtain ⟨k, _, hts⟩ := hts
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter, mem_CTSetGen_iff] at hts
        rw [Finset.mem_filter, mem_CTSetGen_iff]
        refine ⟨⟨fun j ↦ Fin.lastCases (by simpa using hts.2.1)
            (fun q ↦ by simpa using hts.1.1.1 q) j, ?_⟩, ?_⟩
        · rw [isChainedGen_snoc_iff]
          refine ⟨by simpa [Fin.init_snoc] using hts.1.1.2, ?_⟩
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          rw [hts.1.2, ← hδ_eq]; exact hts.2.2.2
        · have hlast : (⟨m + 1 + 1 - 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
            Fin.ext (by simp)
          rw [hlast, Fin.snoc_last]; exact hts.2.2.1
      · intro ts₁ _ ts₂ _ h
        apply Prod.ext
        · simpa [Fin.init_snoc] using congrArg Fin.init h
        · simpa using congrFun h (Fin.last (m + 1))
      · intro t ht
        rw [Finset.mem_filter, mem_CTSetGen_iff] at ht
        have hch := (isChainedGen_snoc_iff d t).mp ht.1.2
        let k : Fin (n + 2) := tauToFin n
          (topStat_le_of_mem_FSetGen (ht.1.1 (Fin.castSucc (Fin.last m))))
        have hk_tau : rowTau k = topStat (t (Fin.castSucc (Fin.last m))) :=
          rowTau_tauToFin n (neg_one_le_topStat _) _
        refine ⟨(Fin.init t, t (Fin.last (m + 1))), ?_, Fin.snoc_init_self t⟩
        rw [Finset.mem_biUnion]
        refine ⟨k, Finset.mem_univ k, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
        · rw [Finset.mem_filter, mem_CTSetGen_iff]
          exact ⟨⟨fun q ↦ ht.1.1 (Fin.castSucc q), hch.1⟩, hk_tau.symm⟩
        · rw [Finset.mem_filter]
          have hlast : (⟨m + 1 + 1 - 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
            Fin.ext (by simp)
          exact ⟨ht.1.1 (Fin.last (m + 1)), by rw [← hlast]; exact ht.2, by
            rw [hk_tau, hδ_eq]; exact hch.2⟩
    · intro k₁ _ k₂ _ hne
      exact Finset.disjoint_left.mpr fun ts h1 h2 ↦ by
        rw [Finset.mem_product, Finset.mem_filter] at h1 h2
        exact hne (rowTau_injective n (h1.1.2.symm.trans h2.1.2))

/-- General-$p$ counting theorem on chained tuples:
$|\mathrm{CT}^{(p)}(n; \boldsymbol{d})| =
\boldsymbol{u}_n^{(p)} T_n^{(p)}(\delta_2) \cdots T_n^{(p)}(\delta_r) \boldsymbol{1}_n$. -/
theorem card_CTSetGen_eq_transferProdGen (n p : ℕ) {r : ℕ} (hr : 1 ≤ r) {d : Fin r → ℤ}
    (hd : Monotone d) :
    (CTSetGen n p d).card = (uVecGen n p ᵥ* transferProdGen n p d) ⬝ᵥ onesVec n := by
  classical
  rw [dotProduct_onesVec]
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun t : Fin r → (ℤ →₀ ℤ) ↦
      if ht : t ∈ CTSetGen n p d then
        tauToFin n (topStat_le_of_mem_FSetGen ((mem_CTSetGen_iff.mp ht).1 ⟨r - 1, by omega⟩))
      else 0)
    (s := CTSetGen n p d) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [uVecGen_vecMul_transferProdGen n p hr hd i]
  congr 1; ext t; simp only [Finset.mem_filter]
  refine ⟨fun ⟨ht, htop⟩ ↦ ⟨ht, by
      simp only [ht, ↓reduceDIte] at htop
      have h' := congrArg rowTau htop
      rwa [rowTau_tauToFin n (neg_one_le_topStat _)] at h'⟩,
    fun ⟨ht, htop⟩ ↦ ⟨ht, by
      simp only [ht, ↓reduceDIte]
      exact rowTau_injective n (by rw [rowTau_tauToFin n (neg_one_le_topStat _), htop])⟩⟩

/-- **General-$p$ transfer-matrix counting theorem (`thm-poly-p`, `eq:auto-20`)**:
for $r \ge 1$ and sorted $\boldsymbol{d}$,
$|\mathrm{FF}^{(p)}(n; \boldsymbol{d})| =
\boldsymbol{u}_n^{(p)} T_n^{(p)}(\delta_2) \cdots T_n^{(p)}(\delta_r) \boldsymbol{1}_n$. -/
theorem card_FFSetGen_eq_transferProdGen (n p : ℕ) {r : ℕ} (hr : 1 ≤ r) {d : Fin r → ℤ}
    (hd : Monotone d) :
    (FFSetGen n p d).card = (uVecGen n p ᵥ* transferProdGen n p d) ⬝ᵥ onesVec n :=
  (card_FFSetGen_eq_card_CTSetGen hd).trans (card_CTSetGen_eq_transferProdGen n p hr hd)

/-- **Main counting theorem (`thm-main`, `eq:auto-15`)**: for $r \ge 1$ and sorted $\boldsymbol{d}$,
$|\mathrm{FF}(n; \boldsymbol{d})| =
\boldsymbol{u}_n T_n(\delta_2) \cdots T_n(\delta_r) \boldsymbol{1}_n$. -/
theorem card_FFSet_eq_transferProd (n : ℕ) {r : ℕ} (hr : 1 ≤ r) {d : Fin r → ℤ} (hd : Monotone d) :
    (FFSet n d).card = (uVec n ᵥ* transferProd n d) ⬝ᵥ onesVec n := by
  rw [FFSet_def, uVec_def, transferProd_def]
  exact card_FFSetGen_eq_transferProdGen n n hr hd

/-- **Corollary `cor-r1`**: for $r = 1$,
$|\mathrm{FF}(n; \boldsymbol{d})| = \sum_\tau u_n[\tau] = F^n(n) = |\mathcal{F}_n|$. -/
theorem card_FFSet_one (n : ℕ) (d : Fin 1 → ℤ) :
    (FFSet n d).card = ∑ i : Fin (n + 2), uVec n i ∧
    ∑ i : Fin (n + 2), uVec n i = linussonF n (n : ℤ) ∧
    linussonF n (n : ℤ) = (FSet n).card := by
  have hd : Monotone d := fun i j _ ↦ by fin_cases i; fin_cases j; exact le_rfl
  refine ⟨?_, ?_, linussonF_self n⟩
  · simpa [transferProd_def] using card_FFSet_eq_transferProd n le_rfl hd
  · rw [sum_uVec, linussonF_self]

/-- **Gap-reversal symmetry (`rem-gap-reversal`)**: $|\mathrm{FF}(n; \boldsymbol{d})|$ is invariant
under reversing the gaps of a sorted shift vector $\boldsymbol{d}$. -/
theorem card_FFSet_reflectShifts {n r : ℕ} (hr : 1 ≤ r) {d : Fin r → ℤ} (hd : Monotone d) :
    (FFSet n (reflectShifts hr d)).card = (FFSet n d).card := by
  rw [card_FFSet_eq_card_CTSet (reflectShifts_monotone hr hd), card_FFSet_eq_card_CTSet hd]
  exact card_CTSet_reflectShifts hr d

/-- Equivalent form of Proposition `prop-fnn2` (`eq:Fnn2-equivalent`, `obs-fnn2`):
$F^n(n - 1) - F^n(n - 2) = F^{n - 1}(n - 1) - 1$ for $n \ge 1$. -/
theorem linussonF_sub_eq_linussonF_pred {n : ℕ} (hn : 1 ≤ n) :
    linussonF n ((n : ℤ) - 1) - linussonF n ((n : ℤ) - 2) =
      linussonF (n - 1) ((n - 1 : ℕ) : ℤ) - 1 := by
  have h1 := card_SProper_eq_linussonF hn
  have h2 := card_SProper_eq_sub_linussonF hn
  have h3 := linussonF_self_eq_one_add hn
  have hpos : 1 ≤ linussonF (n - 1) ((n - 1 : ℕ) : ℤ) := by
    rw [linussonF_self]
    exact Finset.card_pos.mpr ⟨0, mem_FSet_iff.mpr ⟨⊥, fVec_bot (n - 1)⟩⟩
  have hle : linussonF (n - 1) ((n - 1 : ℕ) : ℤ) ≤ linussonF n (n : ℤ) := by
    rw [linussonF_self, linussonF_self]
    exact Finset.card_le_card (FSet_mono (Nat.sub_le n 1))
  have hsub1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  rw [hsub1] at h3
  omega

/-- **Proposition `prop-normalform` (`eq:normalform-product`)**:
$|\mathrm{FF}(n; \boldsymbol{d})| =
e_{-1}^\top B_n P_n^{\delta_2} B_n \cdots P_n^{\delta_r} B_n \boldsymbol{1}_n$. -/
theorem card_FFSet_eq_normalForm (n : ℕ) {r : ℕ} (hr : 1 ≤ r) {d : Fin r → ℤ} (hd : Monotone d) :
    (FFSet n d).card =
      (Pi.single (0 : Fin (n + 2)) (1 : ℕ) ᵥ*
        (baseMat n * ((gapList d).map (fun δ ↦ shiftMat n ^ δ * baseMat n)).prod)) ⬝ᵥ
          onesVec n := by
  rw [card_FFSet_eq_transferProd n hr hd, uVec_eq_single_vecMul_baseMat, Matrix.vecMul_vecMul,
    transferProd_def, transferProdGen_def]
  have hmap : (gapList d).map (transferMatGen n n) =
      (gapList d).map (fun δ ↦ shiftMat n ^ δ * baseMat n) :=
    List.map_congr_left fun δ _ ↦ by
      rw [← transferMat_def]; exact transferMat_eq_shiftMat_pow_mul_baseMat n δ
  rw [hmap]

/-- **Remark `rem-normalform`** (general $p$): $|\mathrm{FF}^{(p)}(n; \boldsymbol{d})|$
depends on the consecutive gaps only through $\min(\delta_i, n + 1)$. -/
theorem card_FFSetGen_eq_of_min_gap_eq (n p : ℕ) {r : ℕ} (hr : 1 ≤ r)
    {d₁ d₂ : Fin r → ℤ} (hd₁ : Monotone d₁) (hd₂ : Monotone d₂)
    (hmin : (gapList d₁).map (fun δ ↦ min δ (n + 1)) =
      (gapList d₂).map (fun δ ↦ min δ (n + 1))) :
    (FFSetGen n p d₁).card = (FFSetGen n p d₂).card := by
  rw [card_FFSetGen_eq_transferProdGen n p hr hd₁,
    card_FFSetGen_eq_transferProdGen n p hr hd₂,
    transferProdGen_def, transferProdGen_def]
  have h1 : (gapList d₁).map (transferMatGen n p) =
      ((gapList d₁).map (fun δ ↦ min δ (n + 1))).map (transferMatGen n p) := by
    rw [List.map_map]
    exact List.map_congr_left fun δ _ ↦ transferMatGen_eq_min n p δ
  have h2 : (gapList d₂).map (transferMatGen n p) =
      ((gapList d₂).map (fun δ ↦ min δ (n + 1))).map (transferMatGen n p) := by
    rw [List.map_map]
    exact List.map_congr_left fun δ _ ↦ transferMatGen_eq_min n p δ
  rw [h1, h2, hmin]

/-- **Remark `rem-normalform`**: $|\mathrm{FF}(n; \boldsymbol{d})|$ depends on each consecutive
gap $\delta_i$ only through $\min(\delta_i, n + 1)$. -/
theorem card_FFSet_eq_of_min_gap_eq (n : ℕ) {r : ℕ} (hr : 1 ≤ r)
    {d₁ d₂ : Fin r → ℤ} (hd₁ : Monotone d₁) (hd₂ : Monotone d₂)
    (hmin : (gapList d₁).map (fun δ ↦ min δ (n + 1)) =
      (gapList d₂).map (fun δ ↦ min δ (n + 1))) :
    (FFSet n d₁).card = (FFSet n d₂).card := by
  rw [FFSet_def, FFSet_def]
  exact card_FFSetGen_eq_of_min_gap_eq n n hr hd₁ hd₂ hmin

/-- Layer-by-layer transfer-matrix identity for proper-chained tuples ($p \ge 1$). -/
theorem uProperVecGen_vecMul_transferProperProdGen {n p : ℕ} (hp : 1 ≤ p) {r : ℕ} (hr : 1 ≤ r)
    {d : Fin r → ℤ} (hd : Monotone d) (i : Fin (n + 2)) :
    (uProperVecGen n p ᵥ* transferProperProdGen n p d) i =
      ((CTProperGen n p d).filter (fun t ↦ topStat (t ⟨r - 1, by omega⟩) = rowTau i)).card := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  induction m generalizing i with
  | zero =>
    simp only [transferProperProdGen_def, gapList_one, List.map_nil, List.prod_nil,
      Matrix.vecMul_one, uProperVecGen_eq_card hp, Nat.add_sub_cancel]
    refine Finset.card_bij (fun s _ ↦ fun _ : Fin 1 ↦ s) ?_ ?_ ?_
    · intro s hs; rw [Finset.mem_filter] at hs ⊢
      exact ⟨mem_CTProperGen_iff.mpr ⟨fun _ ↦ hs.1, by
        rw [isChainedGen_def]; intro j hj; omega⟩, hs.2⟩
    · intro s₁ _ s₂ _ h; exact congrFun h 0
    · intro t ht; rw [Finset.mem_filter, mem_CTProperGen_iff] at ht
      exact ⟨t 0, Finset.mem_filter.mpr ⟨ht.1.1 0, ht.2⟩, funext fun j ↦ by fin_cases j; rfl⟩
  | succ m ih =>
    set δ : ℕ := (d (Fin.last (m + 1)) - d (Fin.castSucc (Fin.last m))).toNat
    have hδ_eq : (δ : ℤ) = d (Fin.last (m + 1)) - d (Fin.castSucc (Fin.last m)) := by
      have := hd (show Fin.castSucc (Fin.last m) ≤ Fin.last (m + 1) by simp [Fin.le_def])
      exact Int.toNat_of_nonneg (by omega)
    rw [transferProperProdGen_def, gapList_succ_succ, List.map_append, List.map_singleton,
      List.prod_append, List.prod_singleton, ← Matrix.vecMul_vecMul]
    change ∑ k : Fin (n + 2),
        (uProperVecGen n p ᵥ* transferProperProdGen n p (Fin.init d)) k *
          transferProperMatGen n p δ k i = _
    have hinit_mono : Monotone (Fin.init d) := fun a b hab ↦
      hd (Fin.castSucc_le_castSucc_iff.mpr hab)
    have hsum : ∑ k : Fin (n + 2),
        (uProperVecGen n p ᵥ* transferProperProdGen n p (Fin.init d)) k *
          transferProperMatGen n p δ k i =
        ∑ k : Fin (n + 2),
          (((CTProperGen n p (Fin.init d)).filter
              (fun t ↦ topStat (t (Fin.last m)) = rowTau k)) ×ˢ
            ((SProperGen n p).filter
              (fun s ↦ topStat s = rowTau i ∧
                rowTau k < (indegStat p s : ℤ) + (δ : ℤ)))).card := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ih k (Nat.succ_pos m) hinit_mono, transferProperMatGen_eq_card hp, Finset.card_product]
      rfl
    rw [hsum, ← Finset.card_biUnion]
    · refine Finset.card_bij (fun ts _ ↦ Fin.snoc ts.1 ts.2) ?_ ?_ ?_
      · intro ts hts
        rw [Finset.mem_biUnion] at hts
        obtain ⟨k, _, hts⟩ := hts
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter, mem_CTProperGen_iff] at hts
        rw [Finset.mem_filter, mem_CTProperGen_iff]
        refine ⟨⟨fun j ↦ Fin.lastCases (by simpa using hts.2.1)
            (fun q ↦ by simpa using hts.1.1.1 q) j, ?_⟩, ?_⟩
        · rw [isChainedGen_snoc_iff]
          refine ⟨by simpa [Fin.init_snoc] using hts.1.1.2, ?_⟩
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          rw [hts.1.2, ← hδ_eq]; exact hts.2.2.2
        · have hlast : (⟨m + 1 + 1 - 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
            Fin.ext (by simp)
          rw [hlast, Fin.snoc_last]; exact hts.2.2.1
      · intro ts₁ _ ts₂ _ h
        apply Prod.ext
        · simpa [Fin.init_snoc] using congrArg Fin.init h
        · simpa using congrFun h (Fin.last (m + 1))
      · intro t ht
        rw [Finset.mem_filter, mem_CTProperGen_iff] at ht
        have hch := (isChainedGen_snoc_iff d t).mp ht.1.2
        let k : Fin (n + 2) := tauToFin n
          (topStat_le_of_mem_FSetGen
            (SProperGen_subset_FSetGen n p (ht.1.1 (Fin.castSucc (Fin.last m)))))
        have hk_tau : rowTau k = topStat (t (Fin.castSucc (Fin.last m))) :=
          rowTau_tauToFin n (neg_one_le_topStat _) _
        refine ⟨(Fin.init t, t (Fin.last (m + 1))), ?_, Fin.snoc_init_self t⟩
        rw [Finset.mem_biUnion]
        refine ⟨k, Finset.mem_univ k, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
        · rw [Finset.mem_filter, mem_CTProperGen_iff]
          exact ⟨⟨fun q ↦ ht.1.1 (Fin.castSucc q), hch.1⟩, hk_tau.symm⟩
        · rw [Finset.mem_filter]
          have hlast : (⟨m + 1 + 1 - 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
            Fin.ext (by simp)
          exact ⟨ht.1.1 (Fin.last (m + 1)), by rw [← hlast]; exact ht.2, by
            rw [hk_tau, hδ_eq]; exact hch.2⟩
    · intro k₁ _ k₂ _ hne
      exact Finset.disjoint_left.mpr fun ts h1 h2 ↦ by
        rw [Finset.mem_product, Finset.mem_filter] at h1 h2
        exact hne (rowTau_injective n (h1.1.2.symm.trans h2.1.2))

/-- **General-$p$ proper transfer-matrix counting theorem (`eq:proper-p-product`,
`thm-asymptotics-p-proper`)**: for $p \ge 1$, $r \ge 1$, and sorted $\boldsymbol{d}$,
$|\mathrm{FF}_{\mathrm{pr}}^{(p)}(n; \boldsymbol{d})| =
|\mathrm{CT}_{\mathrm{pr}}^{(p)}(n; \boldsymbol{d})| =
\boldsymbol{u}'^{(p)}_n T'^{(p)}_n(\delta_2) \cdots T'^{(p)}_n(\delta_r) \boldsymbol{1}_n$. -/
theorem card_FFProperGen_eq_transferProperProdGen {n p : ℕ} (hp : 1 ≤ p) {r : ℕ} (hr : 1 ≤ r)
    {d : Fin r → ℤ} (hd : Monotone d) :
    (FFProperGen n p d).card = (CTProperGen n p d).card ∧
    (CTProperGen n p d).card =
      (uProperVecGen n p ᵥ* transferProperProdGen n p d) ⬝ᵥ onesVec n := by
  classical
  refine ⟨card_FFProperGen_eq_card_CTProperGen hd, ?_⟩
  rw [dotProduct_onesVec]
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun t : Fin r → (ℤ →₀ ℤ) ↦
      if ht : t ∈ CTProperGen n p d then
        tauToFin n
          (topStat_le_of_mem_FSetGen
            (SProperGen_subset_FSetGen n p ((mem_CTProperGen_iff.mp ht).1 ⟨r - 1, by omega⟩)))
      else 0)
    (s := CTProperGen n p d) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [uProperVecGen_vecMul_transferProperProdGen hp hr hd i]
  congr 1; ext t; simp only [Finset.mem_filter]
  refine ⟨fun ⟨ht, htop⟩ ↦ ⟨ht, by
      simp only [ht, ↓reduceDIte] at htop
      have h' := congrArg rowTau htop
      rwa [rowTau_tauToFin n (neg_one_le_topStat _)] at h'⟩,
    fun ⟨ht, htop⟩ ↦ ⟨ht, by
      simp only [ht, ↓reduceDIte]
      exact rowTau_injective n (by rw [rowTau_tauToFin n (neg_one_le_topStat _), htop])⟩⟩

/-- **Theorem `thm-proper` (`eq:auto-16`)**: for $n \ge 1$, $r \ge 1$, and sorted $\boldsymbol{d}$,
$|\mathrm{FF}_{\mathrm{pr}}(n; \boldsymbol{d})| =
|\mathrm{CT}_{\mathrm{pr}}(n; \boldsymbol{d})| =
\boldsymbol{u}'_n T'_n(\delta_2) \cdots T'_n(\delta_r) \boldsymbol{1}_n$. -/
theorem card_FFProper_eq_transferProperProd {n : ℕ} (hn : 1 ≤ n) {r : ℕ} (hr : 1 ≤ r)
    {d : Fin r → ℤ} (hd : Monotone d) :
    (FFProper n d).card = (CTProper n d).card ∧
    (CTProper n d).card = (uProperVec n ᵥ* transferProperProd n d) ⬝ᵥ onesVec n := by
  rw [FFProper_def, CTProper_def, uProperVec_def, transferProperProd_def]
  exact card_FFProperGen_eq_transferProperProdGen hn hr hd

/-- Sharpness of $n \ge 1$ in Theorem `thm-proper` (Section `sec-verification`): at $n = 0$,
$|\mathrm{FF}_{\mathrm{pr}}(0; \boldsymbol{d})| = 1$ while the proper matrix product vanishes. -/
theorem card_FFProper_zero_ne_transferProperProd {r : ℕ} (d : Fin r → ℤ) :
    (FFProper 0 d).card = 1 ∧ (uProperVec 0 ᵥ* transferProperProd 0 d) ⬝ᵥ onesVec 0 = 0 := by
  constructor
  · have hS0 : SProper 0 = {fVec (⊤ : LowerSet (Finset (Fin 0)))} := by
      ext s; simp only [mem_SProper_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hs, h0, _⟩
        ext j
        by_cases hj : j = 0
        · subst hj; rw [h0]; simpa using (fVec_top_apply_natCast 0 0).symm
        · have hbox := isInBinomialBox_of_mem_FSet hs
          rw [((isInBinomialBox_def 0 s).mp hbox).1 j (by omega),
            ((isInBinomialBox_def 0 _).mp
              (isInBinomialBox_of_mem_FSet (mem_FSet_iff.mpr ⟨⊤, rfl⟩))).1 j (by omega)]
      · rintro rfl
        refine ⟨mem_FSet_iff.mpr ⟨⊤, rfl⟩, by simpa using fVec_top_apply_natCast 0 0, ?_⟩
        rw [fVec_apply_of_gt _ (by omega)]; simp
    have hFF : FFProper 0 d = {sumsetMap d (fun _ ↦ fVec (⊤ : LowerSet (Finset (Fin 0))))} := by
      ext x; simp only [mem_FFProper_iff, hS0, Finset.mem_singleton]
      refine ⟨fun ⟨s, hs, hx⟩ ↦ hx.symm ▸ congrArg (sumsetMap d) (funext hs),
        fun hx ↦ ⟨fun _ ↦ fVec ⊤, fun _ ↦ rfl, hx.symm⟩⟩
    rw [hFF, Finset.card_singleton]
  · have hu0 : uProperVec 0 = 0 := by
      ext i; fin_cases i
      · rw [uProperVec_def]; exact uProperVecGen_zero 0 0
      · rw [uProperVec_def]; exact uProperVecGen_one 0 0
    simp [hu0]

/-- Proper gap clamping (`rem-normalform`, `rem-proper-p`): the proper principal block
$T'^{(p)}_n(\delta)$ depends on $\delta$ only through $\min(\delta, n - 1)$. -/
theorem transferProperBlockGen_eq_min (n p δ : ℕ) :
    transferProperBlockGen n p δ = transferProperBlockGen n p (min δ (n - 1)) := by
  by_cases h : δ ≤ n - 1
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega), transferProperBlockGen_eq_of_ge (by omega : n - 1 ≤ δ),
      transferProperBlockGen_eq_of_ge le_rfl]

/-- **Remarks `rem-normalform` and `rem-proper-p`** (general $p$): for $p \ge 1$ and $r \ge 1$,
$|\mathrm{FF}_{\mathrm{pr}}^{(p)}(n; \boldsymbol{d})|$ depends on the consecutive gaps only through
$\min(\delta_i, n - 1)$. -/
theorem card_FFProperGen_eq_of_min_gap_eq {n p : ℕ} (hp : 1 ≤ p) {r : ℕ} (hr : 1 ≤ r)
    {d₁ d₂ : Fin r → ℤ} (hd₁ : Monotone d₁) (hd₂ : Monotone d₂)
    (hmin : (gapList d₁).map (fun δ ↦ min δ (n - 1)) =
      (gapList d₂).map (fun δ ↦ min δ (n - 1))) :
    (FFProperGen n p d₁).card = (FFProperGen n p d₂).card := by
  rw [(card_FFProperGen_eq_transferProperProdGen hp hr hd₁).1,
    (card_FFProperGen_eq_transferProperProdGen hp hr hd₁).2,
    (card_FFProperGen_eq_transferProperProdGen hp hr hd₂).1,
    (card_FFProperGen_eq_transferProperProdGen hp hr hd₂).2,
    transferProperProdGen_def, transferProperProdGen_def,
    uProperVecGen_vecMul_list_prod_dot_ones, uProperVecGen_vecMul_list_prod_dot_ones]
  have h1 : (gapList d₁).map (transferProperBlockGen n p) =
      ((gapList d₁).map (fun δ ↦ min δ (n - 1))).map (transferProperBlockGen n p) := by
    rw [List.map_map]
    exact List.map_congr_left fun δ _ ↦ transferProperBlockGen_eq_min n p δ
  have h2 : (gapList d₂).map (transferProperBlockGen n p) =
      ((gapList d₂).map (fun δ ↦ min δ (n - 1))).map (transferProperBlockGen n p) := by
    rw [List.map_map]
    exact List.map_congr_left fun δ _ ↦ transferProperBlockGen_eq_min n p δ
  rw [h1, h2, hmin]

/-- **Remarks `rem-normalform` and `rem-proper-p`**: for $n \ge 1$ and $r \ge 1$,
$|\mathrm{FF}_{\mathrm{pr}}(n; \boldsymbol{d})|$ depends on the consecutive gaps only through
$\min(\delta_i, n - 1)$. -/
theorem card_FFProper_eq_of_min_gap_eq {n : ℕ} (hn : 1 ≤ n) {r : ℕ} (hr : 1 ≤ r)
    {d₁ d₂ : Fin r → ℤ} (hd₁ : Monotone d₁) (hd₂ : Monotone d₂)
    (hmin : (gapList d₁).map (fun δ ↦ min δ (n - 1)) =
      (gapList d₂).map (fun δ ↦ min δ (n - 1))) :
    (FFProper n d₁).card = (FFProper n d₂).card := by
  rw [FFProper_def, FFProper_def]
  exact card_FFProperGen_eq_of_min_gap_eq hn hr hd₁ hd₂ hmin

/-! ### Section 3: Exact Product Thresholds (`prop-threshold`, `prop-proper-threshold`) -/

/-- **Proposition `prop-threshold`** (equivalence): for sorted $\boldsymbol{d}$,
$|\mathrm{FF}(n; \boldsymbol{d})| = |\mathcal{F}_n|^r$ if and only if every consecutive gap
satisfies $\delta_i \ge n + 1$. -/
theorem card_FFSet_eq_pow_iff {n r : ℕ} {d : Fin r → ℤ} (hd : Monotone d) :
    (FFSet n d).card = (FSet n).card ^ r ↔
      ∀ i : Fin r, (h : i.val + 1 < r) → (n + 1 : ℤ) ≤ d ⟨i.val + 1, h⟩ - d i := by
  classical
  rw [card_FFSet_eq_card_CTSet hd]
  have hsub : CTSet n d ⊆ Fintype.piFinset (fun _ : Fin r ↦ FSet n) := fun t ht ↦
    Fintype.mem_piFinset.mpr (mem_CTSet_iff.mp ht).1
  have hcard : (Fintype.piFinset (fun _ : Fin r ↦ FSet n)).card = (FSet n).card ^ r := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  have hiff : (CTSet n d).card = (Fintype.piFinset (fun _ : Fin r ↦ FSet n)).card ↔
      CTSet n d = Fintype.piFinset (fun _ : Fin r ↦ FSet n) :=
    ⟨fun h ↦ Finset.eq_of_subset_of_card_le hsub h.ge, fun h ↦ congrArg Finset.card h⟩
  rw [hiff]
  constructor
  · intro heq i h
    by_contra hlt
    let t : Fin r → (ℤ →₀ ℤ) := fun k ↦
      if k = i then fVec (⊤ : LowerSet (Finset (Fin n))) else 0
    have ht_pi : t ∈ Fintype.piFinset (fun _ : Fin r ↦ FSet n) :=
      Fintype.mem_piFinset.mpr fun k ↦ by
        dsimp only [t]; split_ifs
        · exact mem_FSet_iff.mpr ⟨⊤, rfl⟩
        · exact mem_FSet_iff.mpr ⟨⊥, fVec_bot n⟩
    have ht_ch := (mem_CTSet_iff.mp (heq ▸ ht_pi)).2
    have hstep := (isChainedGen_def n d t).mp ht_ch i h
    have hne : (⟨i.val + 1, h⟩ : Fin r) ≠ i := by
      intro h'; have hv := congrArg Fin.val h'; dsimp at hv; omega
    simp only [t, ↓reduceIte, hne, indegStat_zero, Nat.cast_zero, zero_add] at hstep
    have htop_top : topStat (fVec (⊤ : LowerSet (Finset (Fin n)))) = (n : ℤ) := by
      have : fullSkeleton n n = ⊤ := by
        ext σ
        exact iff_of_true (mem_fullSkeleton_iff.mpr (by simpa using Finset.card_le_univ σ)) trivial
      rw [← this]; exact topStat_fVec_fullSkeleton le_rfl
    rw [htop_top] at hstep; omega
  · intro hgap
    refine Finset.Subset.antisymm hsub fun t ht ↦ ?_
    have htF := Fintype.mem_piFinset.mp ht
    rw [mem_CTSet_iff, isChainedGen_def]
    refine ⟨htF, fun i h ↦ ?_⟩
    have htop := topStat_le_of_mem_FSet (htF i)
    have hg := hgap i h
    omega

/-- **Proposition `prop-threshold`** (unique violating pair at $\delta = n$): the sole pair in
$\mathcal{F}_n \times \mathcal{F}_n$ failing the chaining condition at gap $\delta = n$ is
(full simplex, void family). -/
theorem violating_pair_at_gap_n (n : ℕ) :
    (FSet n ×ˢ FSet n).filter
        (fun q ↦ ¬(topStat q.1 < (indegStat n q.2 : ℤ) + (n : ℤ))) =
      {(fVec (⊤ : LowerSet (Finset (Fin n))), (0 : ℤ →₀ ℤ))} := by
  ext ⟨s₁, s₂⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq]
  have htop_top : topStat (fVec (⊤ : LowerSet (Finset (Fin n)))) = (n : ℤ) := by
    have : fullSkeleton n n = ⊤ := by
      ext σ
      exact iff_of_true (mem_fullSkeleton_iff.mpr (by simpa using Finset.card_le_univ σ)) trivial
    rw [← this]; exact topStat_fVec_fullSkeleton le_rfl
  constructor
  · rintro ⟨⟨hs₁, hs₂⟩, hfail⟩
    have ht1 : topStat s₁ ≤ (n : ℤ) := topStat_le_of_mem_FSet hs₁
    have htop_eq : topStat s₁ = (n : ℤ) := by omega
    have hind_eq : indegStat n s₂ = 0 := by omega
    refine ⟨?_, (indegStat_eq_zero_iff_eq_zero hs₂).mp hind_eq⟩
    obtain ⟨Δ, rfl⟩ := mem_FSet_iff.mp hs₁
    have hpos := ((topStat_eq_iff (Nat.cast_nonneg n)).mp htop_eq).1
    rw [fVec_apply_natCast, Nat.cast_pos, LowerSet.faceCount_def, Finset.card_pos] at hpos
    obtain ⟨σ, hσ⟩ := hpos
    rw [LowerSet.mem_facesOfCard] at hσ
    have hσ_univ : σ = Finset.univ :=
      Finset.eq_univ_of_card σ (by rw [Fintype.card_fin]; exact hσ.2)
    have hΔ_top : Δ = ⊤ := by
      ext τ; exact iff_of_true (Δ.lower (hσ_univ ▸ Finset.subset_univ τ) hσ.1) trivial
    rw [hΔ_top]
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨mem_FSet_iff.mpr ⟨⊤, rfl⟩, mem_FSet_iff.mpr ⟨⊥, fVec_bot n⟩⟩, ?_⟩
    rw [htop_top, indegStat_zero]; omega

/-- For $r = 2$ and gap $\delta = n$, $|\mathrm{FF}(n; 0, n)| = |\mathcal{F}_n|^2 - 1$
(`prop-threshold`). -/
theorem card_FFSet_two_at_gap_n (n : ℕ) :
    (FFSet n ![0, (n : ℤ)]).card = (FSet n).card ^ 2 - 1 := by
  classical
  have hd : Monotone (![0, (n : ℤ)] : Fin 2 → ℤ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  rw [card_FFSet_eq_card_CTSet hd]
  have hbij : (CTSet n ![0, (n : ℤ)]).card =
      ((FSet n ×ˢ FSet n).filter
        (fun q ↦ topStat q.1 < (indegStat n q.2 : ℤ) + (n : ℤ))).card := by
    refine Finset.card_bij (fun t _ ↦ (t 0, t 1)) ?_ ?_ ?_
    · intro t ht; rw [mem_CTSet_iff, isChainedGen_def] at ht
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨ht.1 0, ht.1 1⟩, by simpa using ht.2 0 (by simp)⟩
    · intro t₁ _ t₂ _ h; funext i; fin_cases i
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    · intro q hq; rw [Finset.mem_filter, Finset.mem_product] at hq
      refine ⟨![q.1, q.2], ?_, by simp⟩
      rw [mem_CTSet_iff, isChainedGen_def]
      refine ⟨fun i ↦ by fin_cases i <;> [exact hq.1.1; exact hq.1.2], fun i hi ↦ ?_⟩
      have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      subst hi0; simpa using hq.2
  rw [hbij]
  have hcompl := Finset.card_filter_add_card_filter_not (s := FSet n ×ˢ FSet n)
    (p := fun q : (ℤ →₀ ℤ) × (ℤ →₀ ℤ) ↦ topStat q.1 < (indegStat n q.2 : ℤ) + (n : ℤ))
  rw [violating_pair_at_gap_n n, Finset.card_singleton, Finset.card_product, ← sq] at hcompl
  omega

/-- **General-$p$ proper threshold (`prop-proper-threshold`, `rem-proper-p`)**: for
$1 \le n \le p$ and sorted $\boldsymbol{d}$,
$|\mathrm{FF}_{\mathrm{pr}}^{(p)}(n; \boldsymbol{d})| = |S_n^{(p)}|^r$ if and only if every
consecutive gap satisfies $\delta_i \ge n - 1$. -/
theorem card_FFProperGen_eq_pow_iff {n p r : ℕ} (hn : 1 ≤ n) (hnp : n ≤ p) {d : Fin r → ℤ}
    (hd : Monotone d) :
    (FFProperGen n p d).card = (SProperGen n p).card ^ r ↔
      ∀ i : Fin r, (h : i.val + 1 < r) → (n - 1 : ℤ) ≤ d ⟨i.val + 1, h⟩ - d i := by
  classical
  have hp : 1 ≤ p := hn.trans hnp
  rw [card_FFProperGen_eq_card_CTProperGen hd]
  have hsub : CTProperGen n p d ⊆ Fintype.piFinset (fun _ : Fin r ↦ SProperGen n p) := fun t ht ↦
    Fintype.mem_piFinset.mpr (mem_CTProperGen_iff.mp ht).1
  have hcard : (Fintype.piFinset (fun _ : Fin r ↦ SProperGen n p)).card =
      (SProperGen n p).card ^ r := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  have hiff : (CTProperGen n p d).card = (Fintype.piFinset (fun _ : Fin r ↦ SProperGen n p)).card ↔
      CTProperGen n p d = Fintype.piFinset (fun _ : Fin r ↦ SProperGen n p) :=
    ⟨fun h ↦ Finset.eq_of_subset_of_card_le hsub h.ge, fun h ↦ congrArg Finset.card h⟩
  rw [hiff]
  constructor
  · intro heq i h
    by_contra hlt
    have hn2 : 2 ≤ n := by
      have := hd (show i ≤ ⟨i.val + 1, h⟩ by simp [Fin.le_def]); omega
    let sTop : ℤ →₀ ℤ := fVec (fullSkeleton p n)
    let sLow : ℤ →₀ ℤ := fVec (fullSkeleton p 1)
    have hsTop : sTop ∈ SProperGen n p := by
      rw [mem_SProperGen_iff, mem_FSetGen_iff]
      refine ⟨⟨mem_FSet_iff.mpr ⟨fullSkeleton p n, rfl⟩, fun j hj ↦ by
        rw [← Int.toNat_of_nonneg (by omega : 0 ≤ j), fVec_fullSkeleton_apply_natCast]
        simp [show ¬(j.toNat ≤ n) by omega]⟩, ?_, ?_⟩
      · simpa [sTop] using fVec_fullSkeleton_apply_natCast p n 0
      · have h1 := fVec_fullSkeleton_apply_natCast p n 1
        simp only [hn, ↓reduceIte, Nat.choose_one_right] at h1; exact h1
    have hsLow : sLow ∈ SProperGen n p := by
      rw [mem_SProperGen_iff, mem_FSetGen_iff]
      refine ⟨⟨mem_FSet_iff.mpr ⟨fullSkeleton p 1, rfl⟩, fun j hj ↦ by
        rw [← Int.toNat_of_nonneg (by omega : 0 ≤ j), fVec_fullSkeleton_apply_natCast]
        simp [show ¬(j.toNat ≤ 1) by omega]⟩, ?_, ?_⟩
      · simpa [sLow] using fVec_fullSkeleton_apply_natCast p 1 0
      · have h1 := fVec_fullSkeleton_apply_natCast p 1 1
        simp only [le_rfl, ↓reduceIte, Nat.choose_one_right] at h1; exact h1
    let t : Fin r → (ℤ →₀ ℤ) := fun k ↦ if k = i then sTop else sLow
    have ht_pi : t ∈ Fintype.piFinset (fun _ : Fin r ↦ SProperGen n p) :=
      Fintype.mem_piFinset.mpr fun k ↦ by dsimp only [t]; split_ifs <;> assumption
    have ht_ch := (mem_CTProperGen_iff.mp (heq ▸ ht_pi)).2
    have hstep := (isChainedGen_def p d t).mp ht_ch i h
    have hne : (⟨i.val + 1, h⟩ : Fin r) ≠ i := by
      intro h'; have hv := congrArg Fin.val h'; dsimp at hv; omega
    simp only [t, ↓reduceIte, hne, sTop, sLow, topStat_fVec_fullSkeleton hnp,
      indegStat_fVec_fullSkeleton hp] at hstep
    omega
  · intro hgap
    refine Finset.Subset.antisymm hsub fun t ht ↦ ?_
    have htS := Fintype.mem_piFinset.mp ht
    rw [mem_CTProperGen_iff, isChainedGen_def]
    refine ⟨htS, fun i h ↦ ?_⟩
    have htop := topStat_le_of_mem_FSetGen (SProperGen_subset_FSetGen n p (htS i))
    have hind := ((mem_SProperGen_iff_two_le_indeg hp).mp (htS ⟨i.val + 1, h⟩)).2
    have hg := hgap i h
    omega

/-- **Proposition `prop-proper-threshold`**: for $n \ge 1$ and sorted $\boldsymbol{d}$,
$|\mathrm{FF}_{\mathrm{pr}}(n; \boldsymbol{d})| = |S_n|^r$ if and only if every consecutive gap
satisfies $\delta_i \ge n - 1$. -/
theorem card_FFProper_eq_pow_iff {n r : ℕ} (hn : 1 ≤ n) {d : Fin r → ℤ} (hd : Monotone d) :
    (FFProper n d).card = (SProper n).card ^ r ↔
      ∀ i : Fin r, (h : i.val + 1 < r) → (n - 1 : ℤ) ≤ d ⟨i.val + 1, h⟩ - d i := by
  rw [FFProper_def, SProper_def]
  exact card_FFProperGen_eq_pow_iff hn le_rfl hd

end

end Papers.arxiv_2610_14985
