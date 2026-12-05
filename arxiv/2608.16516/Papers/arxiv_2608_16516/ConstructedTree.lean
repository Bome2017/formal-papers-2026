module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Lukomskii, "Construction of step
   scaling functions in the Vilenkin group", arXiv:2608.16516, https://arxiv.org/abs/2608.16516v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2608_16516.MaskTree

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Constructed Mask Tree Weights and Conditions A1), A2)

This module formalizes the rooted $p$-ary mask tree weights `constructedTreeVal` and
`constructedTreeNode` generated from a digit vector $\alpha = (\alpha_{-N}, \dots, \alpha_M)$
with distinct length-$N$ sliding windows, proving:

- periodicity modulo $p^{N+1}$ (`constructedTreeNode_periodic`),
- exact node and sibling weights along the path (`constructedTreeNode_path`,
  `constructedTreeNode_leaf_sibling`, `constructedTreeNode_path_sibling`,
  `constructedTreeNode_top_zero_sibling`),
- Condition A1 (`constructedTreeNode_branch_vanish`), and
- Condition A2 (`constructedTreeNode_surviving_path`).

## Main declarations

- `Papers.arxiv_2608_16516.onConstructedPath`,
  `Papers.arxiv_2608_16516.constructedTreeVal`,
  `Papers.arxiv_2608_16516.constructedTreeNode`,
  `Papers.arxiv_2608_16516.constructedTreeNode_zero`,
  `Papers.arxiv_2608_16516.constructedTreeNode_periodic`,
  `Papers.arxiv_2608_16516.constructedTreeNode_leaf_sibling`,
  `Papers.arxiv_2608_16516.constructedTreeNode_pathLeafNat`,
  `Papers.arxiv_2608_16516.constructedTreeNode_path`,
  `Papers.arxiv_2608_16516.constructedTreeNode_path_sibling`,
  `Papers.arxiv_2608_16516.constructedTreeNode_top_zero_sibling`,
  `Papers.arxiv_2608_16516.constructedTreeNode_branch_vanish`,
  `Papers.arxiv_2608_16516.constructedTreeNode_surviving_path`.

## Source correspondence

Corresponds to `arXiv:2608.16516` (`VilenkStepRefFunc.tex`,
Section 3, lines 402--440 and 486--668).

## Formalization Notes

- In Section 3 (lines 436--438 vs. lines 664--665), the sibling vanishing rule
  $\lambda_{(n\,\mathrm{div}\,p^\nu) \dot+ j} = 0$ ($j = 1, \dots, p-1$) excludes the root child
  $\tilde{\alpha}_M = 0$ at $\nu = N + M$, where $\lambda_0 = 1$ as noted in line 665.
-/

public section

namespace Papers.arxiv_2608_16516

/-- Boolean indicator testing whether an `(N + 1)`-tuple `v` is `0` or `pathTuple p M N α ν`
for some `1 ≤ ν ≤ N + M`. -/
@[expose] def onConstructedPath (p M N : ℕ) (α : Fin (N + M + 1) → ℕ)
    (v : Fin (N + 1) → ℕ) : Bool :=
  decide (∀ j, v j = 0) ||
    (List.range (N + M + 1)).any fun ν ↦
      decide (1 ≤ ν) && decide (∀ j, v j = pathTuple p M N α ν j)

theorem onConstructedPath_eq_true_iff (p M N : ℕ) (α : Fin (N + M + 1) → ℕ)
    (v : Fin (N + 1) → ℕ) :
    onConstructedPath p M N α v = true ↔
      (v = 0 ∨ ∃ ν ∈ Finset.Icc 1 (N + M), v = pathTuple p M N α ν) := by
  simp only [onConstructedPath, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range, Bool.and_eq_true, Finset.mem_Icc, funext_iff, Pi.zero_apply]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨ν, hlt, h1, hv⟩
    exact ⟨ν, ⟨h1, by omega⟩, hv⟩
  · rintro ⟨ν, ⟨h1, h2⟩, hv⟩
    exact ⟨ν, by omega, h1, hv⟩

/-- Indicator value on `(N + 1)`-digit tuples assigning `1` to `0` and all path tuples,
and `0` elsewhere. -/
@[expose] noncomputable def constructedTreeVal (p M N : ℕ) (α : Fin (N + M + 1) → ℕ)
    (v : Fin (N + 1) → ℕ) : ℂ :=
  if onConstructedPath p M N α v then 1 else 0

theorem constructedTreeVal_def (p M N : ℕ) (α : Fin (N + M + 1) → ℕ)
    (v : Fin (N + 1) → ℕ) :
    constructedTreeVal p M N α v = if onConstructedPath p M N α v then 1 else 0 :=
  rfl

/-- The constructed mask tree node weight `λ_k` indexed by `k : ℕ`. -/
@[expose] noncomputable def constructedTreeNode (p M N : ℕ) (α : Fin (N + M + 1) → ℕ)
    (k : ℕ) : ℂ :=
  constructedTreeVal p M N α (bottomTuple p (N + 1) k)

theorem constructedTreeNode_def (p M N : ℕ) (α : Fin (N + M + 1) → ℕ) (k : ℕ) :
    constructedTreeNode p M N α k = constructedTreeVal p M N α (bottomTuple p (N + 1) k) :=
  rfl

/-- Evaluates `constructedTreeNode p M N α k` from `onConstructedPath`. -/
theorem constructedTreeNode_eq_of_bool {p M N : ℕ} {α : Fin (N + M + 1) → ℕ}
    {k : ℕ} {b : Bool} (hb : onConstructedPath p M N α (bottomTuple p (N + 1) k) = b) :
    constructedTreeNode p M N α k = if b then 1 else 0 := by
  rw [constructedTreeNode_def, constructedTreeVal_def, hb]

private lemma constructedTreeNode_eq_one_of_mem {p M N : ℕ} {α : Fin (N + M + 1) → ℕ}
    {k : ℕ} (hk : bottomTuple p (N + 1) k = 0 ∨
      ∃ ν ∈ Finset.Icc 1 (N + M), bottomTuple p (N + 1) k = pathTuple p M N α ν) :
    constructedTreeNode p M N α k = 1 := by
  rw [constructedTreeNode_def, constructedTreeVal_def,
    ite_eq_left ((onConstructedPath_eq_true_iff p M N α _).2 hk)]

private lemma constructedTreeNode_eq_zero_of_not_mem {p M N : ℕ} {α : Fin (N + M + 1) → ℕ}
    {k : ℕ} (hk : bottomTuple p (N + 1) k ≠ 0 ∧
      ∀ ν ∈ Finset.Icc 1 (N + M), bottomTuple p (N + 1) k ≠ pathTuple p M N α ν) :
    constructedTreeNode p M N α k = 0 := by
  have hneg : ¬ onConstructedPath p M N α (bottomTuple p (N + 1) k) = true := by
    rw [onConstructedPath_eq_true_iff]
    rintro (h0 | ⟨ν, hν, hEq⟩)
    · exact hk.1 h0
    · exact hk.2 ν hν hEq
  rw [constructedTreeNode_def, constructedTreeVal_def, ite_eq_right hneg]

/-- The root weight `λ_0` equals `1`. -/
@[simp]
theorem constructedTreeNode_zero (p M N : ℕ) (α : Fin (N + M + 1) → ℕ) :
    constructedTreeNode p M N α 0 = 1 :=
  constructedTreeNode_eq_one_of_mem (Or.inl (bottomTuple_zero p (N + 1)))

/-- The node weight `λ_k` is periodic with period `p ^ (N + 1)`. -/
theorem constructedTreeNode_periodic (p M N : ℕ) (α : Fin (N + M + 1) → ℕ) (k q : ℕ) :
    constructedTreeNode p M N α (k + q * p ^ (N + 1)) = constructedTreeNode p M N α k := by
  rw [constructedTreeNode_def, constructedTreeNode_def, ← bottomTuple_mod p (N + 1),
    Nat.add_mul_mod_self_right, bottomTuple_mod]

/-- Every child of `pathLeafNat p M N α / p` (including the leaf itself and all `p - 1`
siblings) receives weight `0`. -/
theorem constructedTreeNode_leaf_sibling {p M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {α : Fin (N + M + 1) → ℕ} (hα : ∀ i, 0 < α i ∧ α i < p)
    (hinj : Function.Injective (slidingWindow N M α)) {r : ℕ} (hr : r < p) :
    constructedTreeNode p M N α (p * (pathLeafNat p M N α / p) + r) = 0 := by
  have hbt : bottomTuple p (N + 1) (p * (pathLeafNat p M N α / p) + r) =
      Fin.cons r (fun i : Fin N => α ⟨i.1 + 1, by omega⟩) := by
    rw [bottomTuple_mul_add p N _ r hr]
    ext j
    refine Fin.cases ?_ ?_ j
    · simp
    · intro i
      simp only [Fin.cons_succ, bottomTuple_apply]
      have h1 := pathTuple_apply_of_lt hα 1 i.castSucc (by simp; omega)
      rw [pathTuple_def, bottomTuple_apply] at h1
      simpa [pow_one, add_comm] using h1
  apply constructedTreeNode_eq_zero_of_not_mem
  rw [hbt]
  exact leafSibling_ne_pathTuple hM hN hα hinj r

/-- The leaf node `pathLeafNat p M N α` itself receives weight `0`. -/
theorem constructedTreeNode_pathLeafNat {p M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {α : Fin (N + M + 1) → ℕ} (hα : ∀ i, 0 < α i ∧ α i < p)
    (hinj : Function.Injective (slidingWindow N M α)) :
    constructedTreeNode p M N α (pathLeafNat p M N α) = 0 := by
  have hp : 0 < p := pos_base_of_digits hα
  have h := constructedTreeNode_leaf_sibling hM hN hα hinj (Nat.mod_lt (pathLeafNat p M N α) hp)
  rwa [Nat.div_add_mod] at h

/-- Every internal path node `pathLeafNat p M N α / p ^ ν` (`1 ≤ ν ≤ N + M`) receives weight `1`. -/
theorem constructedTreeNode_path (p M N : ℕ) (α : Fin (N + M + 1) → ℕ)
    {ν : ℕ} (hν : ν ∈ Finset.Icc 1 (N + M)) :
    constructedTreeNode p M N α (pathLeafNat p M N α / p ^ ν) = 1 :=
  constructedTreeNode_eq_one_of_mem (Or.inr ⟨ν, hν, (pathTuple_def p M N α ν).symm⟩)

/-- Every non-root sibling of an internal path node `pathLeafNat p M N α / p ^ ν`
(`1 ≤ ν ≤ N + M`) receives weight `0`. -/
theorem constructedTreeNode_path_sibling {p M N : ℕ} (hN : 1 ≤ N)
    {α : Fin (N + M + 1) → ℕ} (hα : ∀ i, 0 < α i ∧ α i < p)
    (hinj : Function.Injective (slidingWindow N M α))
    {ν : ℕ} (hν : ν ∈ Finset.Icc 1 (N + M)) {r : ℕ} (hr : r < p)
    (hr_ne : r ≠ (pathLeafNat p M N α / p ^ ν) % p) (hr0 : ν = N + M → r ≠ 0) :
    constructedTreeNode p M N α (p * ((pathLeafNat p M N α / p ^ ν) / p) + r) = 0 := by
  have hbt : bottomTuple p (N + 1) (p * ((pathLeafNat p M N α / p ^ ν) / p) + r) =
      Fin.cons r (fun i : Fin N => pathTuple p M N α ν i.succ) := by
    rw [bottomTuple_mul_add p N _ r hr]
    ext j
    refine Fin.cases ?_ ?_ j
    · simp
    · intro i
      simp only [Fin.cons_succ, bottomTuple_apply, pathTuple_def, Fin.val_succ]
      have hdiv : radixDigit p ((pathLeafNat p M N α / p ^ ν) / p) i.1 =
          radixDigit p (pathLeafNat p M N α / p ^ ν) (1 + i.1) := by
        simpa using radixDigit_div_pow p (pathLeafNat p M N α / p ^ ν) 1 i.1
      simpa [add_comm] using hdiv
  have hne0 : r ≠ pathTuple p M N α ν 0 := by
    simpa [pathTuple_def, radixDigit_def] using hr_ne
  apply constructedTreeNode_eq_zero_of_not_mem
  rw [hbt]
  exact nodeSibling_ne_pathTuple hN hα hinj hν hne0 hr0

/-- At the top internal level `ν = N + M`, the `r = 0` sibling of `pathLeafNat / p ^ (N + M)`
is the root `0` and therefore receives weight `1`. -/
theorem constructedTreeNode_top_zero_sibling {p M N : ℕ} {α : Fin (N + M + 1) → ℕ}
    (hα : ∀ i, 0 < α i ∧ α i < p) :
    p * ((pathLeafNat p M N α / p ^ (N + M)) / p) + 0 = 0 ∧
      constructedTreeNode p M N α (p * ((pathLeafNat p M N α / p ^ (N + M)) / p) + 0) = 1 := by
  have hn : pathLeafNat p M N α < p ^ (N + M + 1) :=
    tupleToNat_lt p (N + M + 1) α (fun i => (hα i).2)
  have hdiv : pathLeafNat p M N α / p ^ (N + M + 1) = 0 := Nat.div_eq_of_lt hn
  have h0 : p * ((pathLeafNat p M N α / p ^ (N + M)) / p) + 0 = 0 := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ, hdiv]
    simp
  exact ⟨h0, by rw [h0, constructedTreeNode_zero]⟩

private lemma branch_ancestor_eq_of_nonzero {p M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {α : Fin (N + M + 1) → ℕ} (hα : ∀ i, 0 < α i ∧ α i < p)
    (hinj : Function.Injective (slidingWindow N M α))
    {m : ℕ} (hm : m ∈ Finset.Ico (p ^ (N + M)) (p ^ (N + M + 1)))
    (hprod : ∀ ν ∈ Finset.range (N + M + 1), constructedTreeNode p M N α (m / p ^ ν) ≠ 0) :
    ∀ k ≤ N + M - 1, m / p ^ (N + M - k) = pathLeafNat p M N α / p ^ (N + M - k) := by
  have hp0 : 0 < p := pos_base_of_digits hα
  rw [Finset.mem_Ico] at hm
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.sub_zero]
    let q := m / p ^ (N + M)
    have hq_ge : 1 ≤ q := by
      have : p ^ (N + M) / p ^ (N + M) ≤ m / p ^ (N + M) := Nat.div_le_div_right hm.1
      rwa [Nat.div_self (Nat.pow_pos hp0)] at this
    have hq_lt : q < p := by
      apply Nat.div_lt_of_lt_mul
      simpa [pow_succ] using hm.2
    have hq_nz : constructedTreeNode p M N α q ≠ 0 :=
      hprod (N + M) (Finset.mem_range.mpr (by omega))
    have hq_mem : bottomTuple p (N + 1) q = 0 ∨
        ∃ μ ∈ Finset.Icc 1 (N + M), bottomTuple p (N + 1) q = pathTuple p M N α μ := by
      by_contra hneg
      rw [constructedTreeNode_def, constructedTreeVal_def,
        ite_eq_right (fun h => hneg ((onConstructedPath_eq_true_iff p M N α _).1 h))] at hq_nz
      exact hq_nz rfl
    have hbt0 : bottomTuple p (N + 1) q 0 = q := by
      simp [radixDigit_def, Nat.mod_eq_of_lt hq_lt]
    have hbt1 : bottomTuple p (N + 1) q (⟨0, hN⟩ : Fin N).succ = 0 := by
      simp [radixDigit_def, pow_one, Nat.div_eq_of_lt hq_lt]
    rcases hq_mem with h0 | ⟨μ, hμ, hEq⟩
    · have h0' := congrFun h0 0
      rw [hbt0] at h0'
      simp only [Pi.zero_apply] at h0'
      omega
    · have hμ' := Finset.mem_Icc.mp hμ
      have hμ_eq : μ = N + M := by
        by_contra hne
        have h1 := congrFun hEq (⟨0, hN⟩ : Fin N).succ
        rw [hbt1, pathTuple_apply_of_lt hα μ (⟨0, hN⟩ : Fin N).succ (by simp; omega)] at h1
        exact Nat.ne_of_gt (hα _).1 h1.symm
      subst hμ_eq
      have h0 := congrFun hEq 0
      rw [hbt0, pathTuple_apply_of_lt hα (N + M) 0 (by simp)] at h0
      have hn_split : pathLeafNat p M N α =
          tupleToNat p (N + M) (fun i => α i.castSucc) + α (Fin.last (N + M)) * p ^ (N + M) := by
        rw [pathLeafNat_def, tupleToNat_def, Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [← tupleToNat_def]
      have hn_head_lt : tupleToNat p (N + M) (fun i => α i.castSucc) < p ^ (N + M) :=
        tupleToNat_lt p (N + M) _ (fun i => (hα i.castSucc).2)
      have hn_div : pathLeafNat p M N α / p ^ (N + M) = α (Fin.last (N + M)) := by
        rw [hn_split, Nat.add_mul_div_right _ _ (Nat.pow_pos hp0),
          Nat.div_eq_of_lt hn_head_lt, zero_add]
      have hlast : (⟨N + M + (0 : Fin (N + 1)).1, by simp⟩ : Fin (N + M + 1)) =
          Fin.last (N + M) := by
        ext
        simp
      rw [hlast] at h0
      simpa [q, hn_div] using h0
  | succ k ih =>
    intro hk
    have hk' : k ≤ N + M - 1 := by omega
    have hprev := ih hk'
    let ν := N + M - (k + 1)
    have hν_eq : N + M - k = ν + 1 := by omega
    rw [hν_eq] at hprev
    have hν_mem : ν ∈ Finset.Icc 1 (N + M) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    let x := m / p ^ ν
    let y := pathLeafNat p M N α / p ^ ν
    have hxy_div : x / p = y / p := by
      simp only [x, y, Nat.div_div_eq_div_mul, ← pow_succ]
      exact hprev
    have hx_split : x = p * (y / p) + x % p := by
      rw [← hxy_div]
      exact (Nat.div_add_mod x p).symm
    have hbt_x : bottomTuple p (N + 1) x =
        Fin.cons (x % p) (fun i : Fin N => pathTuple p M N α ν i.succ) := by
      rw [hx_split, bottomTuple_mul_add p N _ _ (Nat.mod_lt x hp0)]
      ext j
      refine Fin.cases ?_ ?_ j
      · simp
      · intro i
        simp only [Fin.cons_succ, bottomTuple_apply, pathTuple_def, Fin.val_succ]
        have hdiv : radixDigit p (y / p) i.1 = radixDigit p y (1 + i.1) := by
          simpa using radixDigit_div_pow p y 1 i.1
        rw [hdiv]
        simp only [y, radixDigit_div_pow]
        congr 1
        omega
    have hx_mod : x % p = pathTuple p M N α ν 0 := by
      by_contra hne
      have hlt : ν ≠ N + M := by omega
      have hnot := nodeSibling_ne_pathTuple hN hα hinj hν_mem hne (fun h => absurd h hlt)
      have hzero : constructedTreeNode p M N α x = 0 := by
        apply constructedTreeNode_eq_zero_of_not_mem
        rw [hbt_x]
        exact hnot
      exact hprod ν (Finset.mem_range.mpr (by omega)) hzero
    have hy_mod : y % p = pathTuple p M N α ν 0 := by
      simp [pathTuple_def, radixDigit_def, y]
    calc
      x = p * (x / p) + x % p := (Nat.div_add_mod x p).symm
      _ = p * (y / p) + y % p := by rw [hxy_div, hx_mod, hy_mod]
      _ = y := Nat.div_add_mod y p

/-- Condition A1: for every `m ∈ [p ^ (N + M), p ^ (N + M + 1))`, the product of node weights
along the path from `m` to the root vanishes. -/
theorem constructedTreeNode_branch_vanish {p M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {α : Fin (N + M + 1) → ℕ} (hα : ∀ i, 0 < α i ∧ α i < p)
    (hinj : Function.Injective (slidingWindow N M α)) :
    ∀ m ∈ Finset.Ico (p ^ (N + M)) (p ^ (N + M + 1)),
      ∏ ν ∈ Finset.range (N + M + 1), constructedTreeNode p M N α (m / p ^ ν) = 0 := by
  intro m hm
  by_contra hprod
  rw [Finset.prod_eq_zero_iff, not_exists] at hprod
  have hnz : ∀ ν ∈ Finset.range (N + M + 1), constructedTreeNode p M N α (m / p ^ ν) ≠ 0 :=
    fun ν hν h0 => hprod ν ⟨hν, h0⟩
  have h1 := branch_ancestor_eq_of_nonzero hM hN hα hinj hm hnz (N + M - 1) le_rfl
  have hsub : N + M - (N + M - 1) = 1 := by omega
  rw [hsub, pow_one] at h1
  have hp0 : 0 < p := pos_base_of_digits hα
  have hm_eq : m = p * (pathLeafNat p M N α / p) + m % p := by
    rw [← h1]
    exact (Nat.div_add_mod m p).symm
  have hm0 : constructedTreeNode p M N α m = 0 := by
    rw [hm_eq]
    exact constructedTreeNode_leaf_sibling hM hN hα hinj (Nat.mod_lt m hp0)
  have h0_mem : 0 ∈ Finset.range (N + M + 1) := Finset.mem_range.mpr (by omega)
  exact hnz 0 h0_mem (by simpa using hm0)

/-- Condition A2: `m₀ := pathLeafNat p M N α / p` lies in `[p ^ (N + M - 1), p ^ (N + M))` and
every node along the path from `m₀` to the root has weight `1`. -/
theorem constructedTreeNode_surviving_path {p M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {α : Fin (N + M + 1) → ℕ} (hα : ∀ i, 0 < α i ∧ α i < p) :
    let m₀ := pathLeafNat p M N α / p
    m₀ ∈ Finset.Ico (p ^ (N + M - 1)) (p ^ (N + M)) ∧
      ∀ ν ∈ Finset.range (N + M), constructedTreeNode p M N α (m₀ / p ^ ν) = 1 := by
  have hp0 : 0 < p := pos_base_of_digits hα
  have hn := Finset.mem_Ico.mp (pathLeafNat_mem_Ico p M N α hα)
  have hnm : N + M = (N + M - 1) + 1 := by omega
  refine ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩
  · have hle : p ^ (N + M) / p ≤ pathLeafNat p M N α / p := Nat.div_le_div_right hn.1
    rw [hnm, pow_succ, Nat.mul_div_cancel _ hp0] at hle
    exact hle
  · apply Nat.div_lt_of_lt_mul
    simpa [pow_succ'] using hn.2
  · intro ν hν
    rw [Finset.mem_range] at hν
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
    exact constructedTreeNode_path p M N α (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

end Papers.arxiv_2608_16516
