module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zicheng Han, Xiande Zhang, and Yuhao Zhao,
   "Supersaturation for Eventown via Generator Switching", arXiv:2608.16321 (v1),
   https://arxiv.org/abs/2608.16321v1. Original paper copyright (c) 2026 Zicheng Han, Xiande Zhang,
   and Yuhao Zhao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md.
-/

public import Papers.arxiv_2608_16321.SwitchingFourier

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-Core and Small-Edge Stability and Removal for Eventown Families

This module formalizes the stability and edge-removal results in the large-core and small-edge
regimes for families of extremal eventown cardinality `2 ^ ⌊n / 2⌋`:

1. **Large-core stability and removal**: let `ℱ` be a family of `2 ^ ⌊n / 2⌋` even-weight vectors
   in `Fin n → ZMod 2` (or even-sized subsets of `Fin n`), and let `W` (or `𝒲`) be a generator
   maximizing `#(ℱ ∩ W)`. Then `ℰ = ℱ ∩ W` is a maximum eventown subfamily of `ℱ`, so the
   switching–Fourier remainder estimate bounds `#(ℱ \ W)` by
   `2 e(ℱ) / #(ℱ ∩ W) + √(2 ^ (⌊n / 2⌋ + 1) e(ℱ) / #(ℱ ∩ W))`. Whenever
   `#(ℱ ∩ W) ≥ 2 ^ (⌊n / 2⌋ - 1)`, combining this bound with
   `e(ℱ) ≤ (#ℱ).choose 2 ≤ 2 ^ (2 ⌊n / 2⌋)` and `#ℱ = #W` yields `#(ℱ \ W) ≤ 6 √e(ℱ)`,
   `#(symmDiff ℱ W) ≤ 12 √e(ℱ)`, and eventown removal after deleting at most `6 √e(ℱ)` members.
2. **Small-edge stability and removal**: when `#ℱ = 2 ^ ⌊n / 2⌋` and `e(ℱ) < 2 ^ (⌊n / 2⌋ - 1)`,
   every vector outside a maximum eventown subfamily `ℰ` of `ℱ` has an odd-intersection neighbor in
   `ℰ`, forcing `#ℰ > 2 ^ (⌊n / 2⌋ - 1)`. Embedding `ℰ` into a generator automatically supplies the
   large-core hypothesis, yielding a generator within symmetric-difference distance `12 √e(ℱ)` and
   an eventown subfamily obtained by deleting at most `6 √e(ℱ)` members.
3. **Concrete `Fin 6` witness with positive defect**: `stabilityWitnessFinSix` replaces `{0, 1}` in
   `Finset.pairedEventownFamily 6` by `{1, 2}`, producing an `8`-set family of even-sized subsets
   of `Fin 6` with `3` odd-intersection pairs (`0 < 3 < 4 = 2 ^ (6 / 2 - 1)`) and intersection `7`
   with the maximizing generator `Finset.pairedEventownFamily 6`.

## Main declarations

* `Papers.arxiv_2608_16321.vec_sdiff_card_le_exact_of_isGenerator_max`,
  `Papers.arxiv_2608_16321.vec_sdiff_card_le_six_mul_sqrt`,
  `Papers.arxiv_2608_16321.vec_symmDiff_card_le_twelve_mul_sqrt`,
  `Papers.arxiv_2608_16321.exists_vec_eventown_removal_of_large_core`,
  `Papers.arxiv_2608_16321.large_core_vec_stability`,
  `Papers.arxiv_2608_16321.large_core_vec_stability_nat`: vector-space large-core stability and
  removal bounds.
* `Papers.arxiv_2608_16321.sdiff_card_le_exact_of_isSetGenerator_max`,
  `Papers.arxiv_2608_16321.sdiff_card_le_six_mul_sqrt`,
  `Papers.arxiv_2608_16321.symmDiff_card_le_twelve_mul_sqrt`,
  `Papers.arxiv_2608_16321.exists_eventown_removal_of_large_core`,
  `Papers.arxiv_2608_16321.large_core_stability`,
  `Papers.arxiv_2608_16321.large_core_stability_nat`: set-family large-core stability and removal
  bounds.
* `Papers.arxiv_2608_16321.IsMaxVecEventownSubfamily.card_sdiff_le_oddVecCrossEdges`,
  `Papers.arxiv_2608_16321.exists_isGenerator_max_and_large_core_of_small_edge`,
  `Papers.arxiv_2608_16321.small_edge_vec_stability`,
  `Papers.arxiv_2608_16321.exists_vec_eventown_removal_of_small_edge`,
  `Papers.arxiv_2608_16321.small_edge_vec_stability_nat`: vector-space small-edge stability and
  removal bounds.
* `Papers.arxiv_2608_16321.exists_isSetGenerator_max_and_large_core_of_small_edge`,
  `Papers.arxiv_2608_16321.small_edge_stability`,
  `Papers.arxiv_2608_16321.exists_eventown_removal_of_small_edge`,
  `Papers.arxiv_2608_16321.small_edge_stability_nat`,
  `Papers.arxiv_2608_16321.exists_eventown_removal_of_small_edge_nat`: set-family small-edge
  stability and removal bounds.
* `Papers.arxiv_2608_16321.stabilityWitnessFinSix`,
  `Papers.arxiv_2608_16321.oddInterPairs_stabilityWitnessFinSix`,
  `Papers.arxiv_2608_16321.stabilityWitnessFinSix_joint_nonvacuity`: explicit `8`-member witness
  on `Fin 6` with positive defect `e(ℱ) = 3`.

## Source correspondence

Corresponds to `eventown.tex` (`arXiv:2608.16321v1`), Section
`\label{sec:stability}` ("Stability and removal in the large-core regime", lines 858–976):
* `\label{thm:stability}` and `\label{eq:stability-exact}` (lines 863–932):
  `vec_sdiff_card_le_exact_of_isGenerator_max`, `vec_sdiff_card_le_six_mul_sqrt`,
  `vec_symmDiff_card_le_twelve_mul_sqrt`, `exists_vec_eventown_removal_of_large_core`,
  `large_core_vec_stability`, `large_core_vec_stability_nat`,
  `sdiff_card_le_exact_of_isSetGenerator_max`, `sdiff_card_le_six_mul_sqrt`,
  `symmDiff_card_le_twelve_mul_sqrt`, `exists_eventown_removal_of_large_core`,
  `large_core_stability`, `large_core_stability_nat`.
* `\label{cor:small-edge}` and concluding remark (lines 934–975):
  `IsMaxVecEventownSubfamily.card_sdiff_le_oddVecCrossEdges`,
  `exists_isGenerator_max_and_large_core_of_small_edge`, `small_edge_vec_stability`,
  `exists_vec_eventown_removal_of_small_edge`, `small_edge_vec_stability_nat`,
  `exists_isSetGenerator_max_and_large_core_of_small_edge`, `small_edge_stability`,
  `exists_eventown_removal_of_small_edge`, `small_edge_stability_nat`,
  `exists_eventown_removal_of_small_edge_nat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_16321

open Finset

/-! ### Part 1: Large-core stability and removal -/

private lemma card_symmDiff_eq_two_mul_card_sdiff {α : Type*} [DecidableEq α] {A B : Finset α}
    (hcard : #A = #B) : #(symmDiff A B) = 2 * #(A \ B) := by
  have hAB : #(A \ B) + #(A ∩ B) = #A := card_sdiff_add_card_inter A B
  have hBA : #(B \ A) + #(B ∩ A) = #B := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at hBA
  have hdisj : Disjoint (A \ B) (B \ A) :=
    disjoint_left.mpr fun _ hx hy ↦ (mem_sdiff.mp hy).2 (mem_sdiff.mp hx).1
  rw [symmDiff_def, card_union_of_disjoint hdisj]
  omega

private lemma sdiff_inter_self_eq_sdiff {α : Type*} [DecidableEq α] (A B : Finset α) :
    A \ (A ∩ B) = A \ B := by
  ext x
  simp only [mem_sdiff, mem_inter]
  tauto

private lemma sdiff_sdiff_self_eq_inter {α : Type*} [DecidableEq α] (A B : Finset α) :
    A \ (A \ B) = A ∩ B := by
  ext x
  simp only [mem_sdiff, mem_inter]
  tauto

private lemma choose_two_lt_sq_of_pos {m : ℕ} (hm : 0 < m) : m.choose 2 < m ^ 2 := by
  rw [Nat.choose_two_right, sq]
  have hdiv : m * (m - 1) / 2 ≤ m * (m - 1) := Nat.div_le_self _ _
  have hlt : m * (m - 1) < m * m := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hm zero_lt_one) hm
  omega

private lemma two_zpow_div_two_sub_one_eq_half (n : ℕ) :
    (2 : ℝ) ^ ((n / 2 : ℤ) - 1) = (2 : ℝ) ^ (n / 2) / 2 := by
  have hdiv : (n : ℤ) / 2 = ((n / 2 : ℕ) : ℤ) := by omega
  rw [zpow_sub₀ (by norm_num), hdiv, zpow_natCast, zpow_one]

private lemma two_zpow_div_two_sub_one_le_nat_pow {n k : ℕ} (h : 2 ^ (n / 2 - 1) ≤ k) :
    (2 : ℝ) ^ ((n / 2 : ℤ) - 1) ≤ (k : ℝ) := by
  rw [two_zpow_div_two_sub_one_eq_half]
  rcases Nat.eq_zero_or_pos (n / 2) with h0 | hpos
  · rw [h0] at h ⊢
    norm_num at h ⊢
    have hk : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
    linarith
  · have hpow : (2 : ℝ) ^ (n / 2) / 2 = ((2 ^ (n / 2 - 1) : ℕ) : ℝ) := by
      have hexp : n / 2 = (n / 2 - 1) + 1 := by omega
      conv_lhs => rw [hexp, pow_succ]
      rw [Nat.cast_pow, Nat.cast_ofNat]
      ring
    rw [hpow]
    exact_mod_cast h

private lemma card_toVecFamily_inter_eq {n : ℕ} (ℱ : Finset (Finset (Fin n)))
    (𝒜 : Finset (Fin n → ZMod 2)) :
    #(toVecFamily ℱ ∩ 𝒜) = #(ℱ ∩ ofVecFamily 𝒜) := by
  rw [← card_toVecFamily (ℱ ∩ ofVecFamily 𝒜), toVecFamily_inter, toVecFamily_ofVecFamily]

private lemma card_toVecFamily_sdiff_eq {n : ℕ} (ℱ : Finset (Finset (Fin n)))
    (𝒜 : Finset (Fin n → ZMod 2)) :
    #(toVecFamily ℱ \ 𝒜) = #(ℱ \ ofVecFamily 𝒜) := by
  rw [← card_toVecFamily (ℱ \ ofVecFamily 𝒜), toVecFamily_sdiff, toVecFamily_ofVecFamily]

private lemma card_symmDiff_toVecFamily_eq {n : ℕ} (ℱ : Finset (Finset (Fin n)))
    (𝒜 : Finset (Fin n → ZMod 2)) :
    #(symmDiff (toVecFamily ℱ) 𝒜) = #(symmDiff ℱ (ofVecFamily 𝒜)) := by
  rw [← card_toVecFamily (symmDiff ℱ (ofVecFamily 𝒜)), toVecFamily_symmDiff,
    toVecFamily_ofVecFamily]

private lemma forall_vec_inter_le_of_set_inter_le {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hmax : ∀ 𝒲', IsSetGenerator n 𝒲' →
      #(ℱ ∩ 𝒲') ≤ #(ℱ ∩ ofVecFamily (subspaceFinset W))) :
    ∀ W', IsGenerator n W' →
      #(toVecFamily ℱ ∩ subspaceFinset W') ≤ #(toVecFamily ℱ ∩ subspaceFinset W) := by
  intro W' hW'
  rw [card_toVecFamily_inter_eq, card_toVecFamily_inter_eq]
  exact hmax (ofVecFamily (subspaceFinset W')) ⟨W', hW', rfl⟩

/-- **Exact Large-Core Remainder Bound (vector form)**: if `ℱ` is a subset of `evenVecSubspace n`
of extremal size `#ℱ = 2 ^ (n / 2)` and `W` is a generator maximizing `#(ℱ ∩ subspaceFinset W)`
across all generators, then `#(ℱ \ subspaceFinset W)` is at most
`2 e(ℱ) / #(ℱ ∩ W) + √(2 ^ (n / 2 + 1) e(ℱ) / #(ℱ ∩ W))`. -/
theorem vec_sdiff_card_le_exact_of_isGenerator_max {n : ℕ} {ℱ : Finset (Fin n → ZMod 2)}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} (hℱ : ∀ x ∈ ℱ, x ∈ evenVecSubspace n)
    (hcard : #ℱ = 2 ^ (n / 2)) (hW : IsGenerator n W)
    (hmax : ∀ W', IsGenerator n W' → #(ℱ ∩ subspaceFinset W') ≤ #(ℱ ∩ subspaceFinset W)) :
    (#(ℱ \ subspaceFinset W) : ℝ) ≤
      2 * (oddVecEdges ℱ : ℝ) / (#(ℱ ∩ subspaceFinset W) : ℝ) +
        Real.sqrt
          ((2 : ℝ) ^ (n / 2 + 1) * (oddVecEdges ℱ : ℝ) / (#(ℱ ∩ subspaceFinset W) : ℝ)) := by
  have hne : ℱ.Nonempty := card_pos.mp (by rw [hcard]; positivity)
  let ℰ := ℱ ∩ subspaceFinset W
  have hℰ : IsMaxVecEventownSubfamily ℰ ℱ :=
    isMaxVecEventownSubfamily_inter_of_forall_card_inter_le hW hmax
  have hE_pos : (0 : ℝ) < (#ℰ : ℝ) := by exact_mod_cast hℰ.one_le_card hℱ hne
  have hrem := remainder_card_le hℱ hne hℰ
  have hsdiff : ℱ \ ℰ = ℱ \ subspaceFinset W := sdiff_inter_self_eq_sdiff ℱ (subspaceFinset W)
  have hcross_le : (oddVecCrossEdges ℰ (ℱ \ ℰ) : ℝ) ≤ (oddVecEdges ℱ : ℝ) := by
    exact_mod_cast oddVecCrossEdges_le_oddVecEdges hℰ.subset sdiff_subset disjoint_sdiff_self_right
  have hterm1 :
      2 * (oddVecCrossEdges ℰ (ℱ \ ℰ) : ℝ) / (#ℰ : ℝ) ≤
        2 * (oddVecEdges ℱ : ℝ) / (#ℰ : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hE_pos.le
  have hterm2 :
      Real.sqrt ((2 : ℝ) ^ (n / 2 + 1) * (oddVecCrossEdges ℰ (ℱ \ ℰ) : ℝ) / (#ℰ : ℝ)) ≤
        Real.sqrt ((2 : ℝ) ^ (n / 2 + 1) * (oddVecEdges ℱ : ℝ) / (#ℰ : ℝ)) := by
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hE_pos.le)
    exact mul_le_mul_of_nonneg_left hcross_le (by positivity)
  rw [← hsdiff]
  linarith

/-- **Large-Core Outside-Generator Bound (vector form)**: if `ℱ ⊆ evenVecSubspace n` has size
`#ℱ = 2 ^ (n / 2)` and `W` is a generator maximizing `#(ℱ ∩ subspaceFinset W)` with
`2 ^ (⌊n / 2⌋ - 1) ≤ #(ℱ ∩ subspaceFinset W)`, then `#(ℱ \ subspaceFinset W) ≤ 6 √e(ℱ)`. -/
theorem vec_sdiff_card_le_six_mul_sqrt {n : ℕ} {ℱ : Finset (Fin n → ZMod 2)}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} (hℱ : ∀ x ∈ ℱ, x ∈ evenVecSubspace n)
    (hcard : #ℱ = 2 ^ (n / 2)) (hW : IsGenerator n W)
    (hmax : ∀ W', IsGenerator n W' → #(ℱ ∩ subspaceFinset W') ≤ #(ℱ ∩ subspaceFinset W))
    (hcore : (2 : ℝ) ^ ((n / 2 : ℤ) - 1) ≤ (#(ℱ ∩ subspaceFinset W) : ℝ)) :
    (#(ℱ \ subspaceFinset W) : ℝ) ≤ 6 * Real.sqrt (oddVecEdges ℱ : ℝ) := by
  have hexact := vec_sdiff_card_le_exact_of_isGenerator_max hℱ hcard hW hmax
  let P : ℝ := (2 : ℝ) ^ (n / 2)
  let e : ℝ := (oddVecEdges ℱ : ℝ)
  let E : ℝ := (#(ℱ ∩ subspaceFinset W) : ℝ)
  have hP_pos : 0 < P := by positivity
  have he_nonneg : 0 ≤ e := Nat.cast_nonneg _
  have hE_ge : P / 2 ≤ E := by
    rwa [← two_zpow_div_two_sub_one_eq_half n]
  have he_lt_sq : oddVecEdges ℱ < (2 ^ (n / 2)) ^ 2 :=
    (oddVecEdges_le_choose_two ℱ).trans_lt
      (by rw [hcard]; exact choose_two_lt_sq_of_pos (by positivity))
  have he_le_sq : e ≤ P ^ 2 := by
    dsimp [e, P]
    exact_mod_cast he_lt_sq.le
  have hsqrt_le_P : Real.sqrt e ≤ P :=
    (Real.sqrt_le_sqrt he_le_sq).trans_eq (Real.sqrt_sq hP_pos.le)
  have hterm1 : 2 * e / E ≤ 4 * Real.sqrt e := by
    have hdiv1 : 2 * e / E ≤ 2 * e / (P / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hE_ge
    have hdiv2 : 2 * e / (P / 2) = 4 * e / P := by ring
    have h4e : 4 * e / P ≤ 4 * Real.sqrt e := by
      rw [div_le_iff₀ hP_pos]
      have h4sqrt_nonneg : 0 ≤ 4 * Real.sqrt e := by positivity
      calc 4 * e = 4 * Real.sqrt e ^ 2 := by rw [Real.sq_sqrt he_nonneg]
        _ = 4 * Real.sqrt e * Real.sqrt e := by ring
        _ ≤ 4 * Real.sqrt e * P := mul_le_mul_of_nonneg_left hsqrt_le_P h4sqrt_nonneg
    linarith
  have hterm2 : Real.sqrt ((2 : ℝ) ^ (n / 2 + 1) * e / E) ≤ 2 * Real.sqrt e := by
    have hpow : (2 : ℝ) ^ (n / 2 + 1) = 2 * P := by dsimp [P]; rw [pow_succ]; ring
    have hrad : (2 : ℝ) ^ (n / 2 + 1) * e / E ≤ (2 * Real.sqrt e) ^ 2 := by
      rw [hpow]
      have h1 : 2 * P * e / E ≤ 2 * P * e / (P / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hE_ge
      have h2 : 2 * P * e / (P / 2) = (2 * Real.sqrt e) ^ 2 := by
        have hP_ne : P ≠ 0 := hP_pos.ne'
        rw [mul_pow, Real.sq_sqrt he_nonneg]
        field_simp
      exact h1.trans_eq h2
    exact (Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq (by positivity))
  change (#(ℱ \ subspaceFinset W) : ℝ) ≤ 6 * Real.sqrt e
  linarith

/-- **Large-Core Symmetric-Difference Bound (vector form)**: if `ℱ ⊆ evenVecSubspace n` has size
`#ℱ = 2 ^ (n / 2)` and `W` is a generator maximizing `#(ℱ ∩ subspaceFinset W)` with
`2 ^ (⌊n / 2⌋ - 1) ≤ #(ℱ ∩ subspaceFinset W)`, then
`#(symmDiff ℱ (subspaceFinset W)) ≤ 12 √e(ℱ)`. -/
theorem vec_symmDiff_card_le_twelve_mul_sqrt {n : ℕ} {ℱ : Finset (Fin n → ZMod 2)}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} (hℱ : ∀ x ∈ ℱ, x ∈ evenVecSubspace n)
    (hcard : #ℱ = 2 ^ (n / 2)) (hW : IsGenerator n W)
    (hmax : ∀ W', IsGenerator n W' → #(ℱ ∩ subspaceFinset W') ≤ #(ℱ ∩ subspaceFinset W))
    (hcore : (2 : ℝ) ^ ((n / 2 : ℤ) - 1) ≤ (#(ℱ ∩ subspaceFinset W) : ℝ)) :
    (#(symmDiff ℱ (subspaceFinset W)) : ℝ) ≤ 12 * Real.sqrt (oddVecEdges ℱ : ℝ) := by
  have hsdiff := vec_sdiff_card_le_six_mul_sqrt hℱ hcard hW hmax hcore
  have hsymm : #(symmDiff ℱ (subspaceFinset W)) = 2 * #(ℱ \ subspaceFinset W) :=
    card_symmDiff_eq_two_mul_card_sdiff (hcard.trans hW.card_subspaceFinset.symm)
  rw [hsymm, Nat.cast_mul, Nat.cast_ofNat]
  linarith

/-- **Large-Core Eventown Removal (vector form)**: if `ℱ ⊆ evenVecSubspace n` has size
`#ℱ = 2 ^ (n / 2)` and `W` is a generator maximizing `#(ℱ ∩ subspaceFinset W)` with
`2 ^ (⌊n / 2⌋ - 1) ≤ #(ℱ ∩ subspaceFinset W)`, then deleting at most `6 √e(ℱ)` vectors from `ℱ`
leaves an eventown subfamily. -/
theorem exists_vec_eventown_removal_of_large_core {n : ℕ} {ℱ : Finset (Fin n → ZMod 2)}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} (hℱ : ∀ x ∈ ℱ, x ∈ evenVecSubspace n)
    (hcard : #ℱ = 2 ^ (n / 2)) (hW : IsGenerator n W)
    (hmax : ∀ W', IsGenerator n W' → #(ℱ ∩ subspaceFinset W') ≤ #(ℱ ∩ subspaceFinset W))
    (hcore : (2 : ℝ) ^ ((n / 2 : ℤ) - 1) ≤ (#(ℱ ∩ subspaceFinset W) : ℝ)) :
    ∃ 𝒟 ⊆ ℱ, (#𝒟 : ℝ) ≤ 6 * Real.sqrt (oddVecEdges ℱ : ℝ) ∧ IsVecEventown (ℱ \ 𝒟) := by
  refine ⟨ℱ \ subspaceFinset W, sdiff_subset,
    vec_sdiff_card_le_six_mul_sqrt hℱ hcard hW hmax hcore, ?_⟩
  rw [sdiff_sdiff_self_eq_inter]
  exact hW.isTotallyIsotropicInEven.isVecEventown_subspaceFinset.subset inter_subset_right

/-- **Large-Core Stability and Removal (vector form)**: if `ℱ ⊆ evenVecSubspace n` has size
`#ℱ = 2 ^ (n / 2)` and `W` is a generator maximizing `#(ℱ ∩ subspaceFinset W)` with
`2 ^ (⌊n / 2⌋ - 1) ≤ #(ℱ ∩ subspaceFinset W)`, then the exact switching–Fourier remainder bound,
the `6 √e(ℱ)` outside-generator bound, the `12 √e(ℱ)` symmetric-difference bound, and the
`6 √e(ℱ)` eventown removal bound all hold. -/
theorem large_core_vec_stability {n : ℕ} {ℱ : Finset (Fin n → ZMod 2)}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} (hℱ : ∀ x ∈ ℱ, x ∈ evenVecSubspace n)
    (hcard : #ℱ = 2 ^ (n / 2)) (hW : IsGenerator n W)
    (hmax : ∀ W', IsGenerator n W' → #(ℱ ∩ subspaceFinset W') ≤ #(ℱ ∩ subspaceFinset W))
    (hcore : (2 : ℝ) ^ ((n / 2 : ℤ) - 1) ≤ (#(ℱ ∩ subspaceFinset W) : ℝ)) :
    (#(ℱ \ subspaceFinset W) : ℝ) ≤
        2 * (oddVecEdges ℱ : ℝ) / (#(ℱ ∩ subspaceFinset W) : ℝ) +
          Real.sqrt
            ((2 : ℝ) ^ (n / 2 + 1) * (oddVecEdges ℱ : ℝ) / (#(ℱ ∩ subspaceFinset W) : ℝ)) ∧
      (#(ℱ \ subspaceFinset W) : ℝ) ≤ 6 * Real.sqrt (oddVecEdges ℱ : ℝ) ∧
      (#(symmDiff ℱ (subspaceFinset W)) : ℝ) ≤ 12 * Real.sqrt (oddVecEdges ℱ : ℝ) ∧
      ∃ 𝒟 ⊆ ℱ, (#𝒟 : ℝ) ≤ 6 * Real.sqrt (oddVecEdges ℱ : ℝ) ∧ IsVecEventown (ℱ \ 𝒟) :=
  ⟨vec_sdiff_card_le_exact_of_isGenerator_max hℱ hcard hW hmax,
    vec_sdiff_card_le_six_mul_sqrt hℱ hcard hW hmax hcore,
    vec_symmDiff_card_le_twelve_mul_sqrt hℱ hcard hW hmax hcore,
    exists_vec_eventown_removal_of_large_core hℱ hcard hW hmax hcore⟩

/-- Natural-number large-core formulation of `large_core_vec_stability` under
`2 ^ (n / 2 - 1) ≤ #(ℱ ∩ subspaceFinset W)` (which is equivalent on `ℕ` to
`(2 : ℝ) ^ ((n / 2 : ℤ) - 1) ≤ (#(ℱ ∩ subspaceFinset W) : ℝ)` for every `n : ℕ`, including
`n ≤ 1` where `1 / 2 ≤ k ↔ 1 ≤ k`). -/
theorem large_core_vec_stability_nat {n : ℕ} {ℱ : Finset (Fin n → ZMod 2)}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} (hℱ : ∀ x ∈ ℱ, x ∈ evenVecSubspace n)
    (hcard : #ℱ = 2 ^ (n / 2)) (hW : IsGenerator n W)
    (hmax : ∀ W', IsGenerator n W' → #(ℱ ∩ subspaceFinset W') ≤ #(ℱ ∩ subspaceFinset W))
    (hcore : 2 ^ (n / 2 - 1) ≤ #(ℱ ∩ subspaceFinset W)) :
    (#(ℱ \ subspaceFinset W) : ℝ) ≤
        2 * (oddVecEdges ℱ : ℝ) / (#(ℱ ∩ subspaceFinset W) : ℝ) +
          Real.sqrt
            ((2 : ℝ) ^ (n / 2 + 1) * (oddVecEdges ℱ : ℝ) / (#(ℱ ∩ subspaceFinset W) : ℝ)) ∧
      (#(ℱ \ subspaceFinset W) : ℝ) ≤ 6 * Real.sqrt (oddVecEdges ℱ : ℝ) ∧
      (#(symmDiff ℱ (subspaceFinset W)) : ℝ) ≤ 12 * Real.sqrt (oddVecEdges ℱ : ℝ) ∧
      ∃ 𝒟 ⊆ ℱ, (#𝒟 : ℝ) ≤ 6 * Real.sqrt (oddVecEdges ℱ : ℝ) ∧ IsVecEventown (ℱ \ 𝒟) :=
  large_core_vec_stability hℱ hcard hW hmax (two_zpow_div_two_sub_one_le_nat_pow hcore)

/-- **Exact Large-Core Remainder Bound (set-family form)**: if `ℱ` is a family of `2 ^ (n / 2)`
even-sized subsets of `Fin n` and `𝒲` is a set-family generator maximizing `#(ℱ ∩ 𝒲)` across all
set-family generators, then `#(ℱ \ 𝒲)` is at most
`2 e(ℱ) / #(ℱ ∩ 𝒲) + √(2 ^ (n / 2 + 1) e(ℱ) / #(ℱ ∩ 𝒲))`. -/
theorem sdiff_card_le_exact_of_isSetGenerator_max {n : ℕ} {ℱ 𝒲 : Finset (Finset (Fin n))}
    (hEven : ∀ A ∈ ℱ, Even #A) (hcard : #ℱ = 2 ^ (n / 2)) (h𝒲 : IsSetGenerator n 𝒲)
    (hmax : ∀ 𝒲', IsSetGenerator n 𝒲' → #(ℱ ∩ 𝒲') ≤ #(ℱ ∩ 𝒲)) :
    (#(ℱ \ 𝒲) : ℝ) ≤
      2 * (Finset.oddInterPairs ℱ : ℝ) / (#(ℱ ∩ 𝒲) : ℝ) +
        Real.sqrt
          ((2 : ℝ) ^ (n / 2 + 1) * (Finset.oddInterPairs ℱ : ℝ) / (#(ℱ ∩ 𝒲) : ℝ)) := by
  obtain ⟨W, hW, rfl⟩ := h𝒲
  have hvec := vec_sdiff_card_le_exact_of_isGenerator_max
    ((forall_mem_toVecFamily_evenVecSubspace_iff ℱ).mpr hEven)
    (by rw [card_toVecFamily, hcard]) hW (forall_vec_inter_le_of_set_inter_le hmax)
  simpa only [card_toVecFamily_sdiff_eq, card_toVecFamily_inter_eq, oddVecEdges_toVecFamily]
    using hvec

/-- **Large-Core Outside-Generator Bound (set-family form)**: if `ℱ` is a family of `2 ^ (n / 2)`
even-sized subsets of `Fin n` and `𝒲` is a set-family generator maximizing `#(ℱ ∩ 𝒲)` with
`2 ^ (⌊n / 2⌋ - 1) ≤ #(ℱ ∩ 𝒲)`, then `#(ℱ \ 𝒲) ≤ 6 √e(ℱ)`. -/
theorem sdiff_card_le_six_mul_sqrt {n : ℕ} {ℱ 𝒲 : Finset (Finset (Fin n))}
    (hEven : ∀ A ∈ ℱ, Even #A) (hcard : #ℱ = 2 ^ (n / 2)) (h𝒲 : IsSetGenerator n 𝒲)
    (hmax : ∀ 𝒲', IsSetGenerator n 𝒲' → #(ℱ ∩ 𝒲') ≤ #(ℱ ∩ 𝒲))
    (hcore : (2 : ℝ) ^ ((n / 2 : ℤ) - 1) ≤ (#(ℱ ∩ 𝒲) : ℝ)) :
    (#(ℱ \ 𝒲) : ℝ) ≤ 6 * Real.sqrt (Finset.oddInterPairs ℱ : ℝ) := by
  obtain ⟨W, hW, rfl⟩ := h𝒲
  have hvec := vec_sdiff_card_le_six_mul_sqrt
    ((forall_mem_toVecFamily_evenVecSubspace_iff ℱ).mpr hEven)
    (by rw [card_toVecFamily, hcard]) hW (forall_vec_inter_le_of_set_inter_le hmax)
    (by rwa [card_toVecFamily_inter_eq])
  simpa only [card_toVecFamily_sdiff_eq, oddVecEdges_toVecFamily] using hvec

/-- **Large-Core Symmetric-Difference Bound (set-family form)**: if `ℱ` is a family of
`2 ^ (n / 2)` even-sized subsets of `Fin n` and `𝒲` is a set-family generator maximizing `#(ℱ ∩ 𝒲)`
with `2 ^ (⌊n / 2⌋ - 1) ≤ #(ℱ ∩ 𝒲)`, then `#(symmDiff ℱ 𝒲) ≤ 12 √e(ℱ)`. -/
theorem symmDiff_card_le_twelve_mul_sqrt {n : ℕ} {ℱ 𝒲 : Finset (Finset (Fin n))}
    (hEven : ∀ A ∈ ℱ, Even #A) (hcard : #ℱ = 2 ^ (n / 2)) (h𝒲 : IsSetGenerator n 𝒲)
    (hmax : ∀ 𝒲', IsSetGenerator n 𝒲' → #(ℱ ∩ 𝒲') ≤ #(ℱ ∩ 𝒲))
    (hcore : (2 : ℝ) ^ ((n / 2 : ℤ) - 1) ≤ (#(ℱ ∩ 𝒲) : ℝ)) :
    (#(symmDiff ℱ 𝒲) : ℝ) ≤ 12 * Real.sqrt (Finset.oddInterPairs ℱ : ℝ) := by
  obtain ⟨W, hW, rfl⟩ := h𝒲
  have hvec := vec_symmDiff_card_le_twelve_mul_sqrt
    ((forall_mem_toVecFamily_evenVecSubspace_iff ℱ).mpr hEven)
    (by rw [card_toVecFamily, hcard]) hW (forall_vec_inter_le_of_set_inter_le hmax)
    (by rwa [card_toVecFamily_inter_eq])
  simpa only [card_symmDiff_toVecFamily_eq, oddVecEdges_toVecFamily] using hvec

/-- **Large-Core Eventown Removal (set-family form)**: if `ℱ` is a family of `2 ^ (n / 2)`
even-sized subsets of `Fin n` and `𝒲` is a set-family generator maximizing `#(ℱ ∩ 𝒲)` with
`2 ^ (⌊n / 2⌋ - 1) ≤ #(ℱ ∩ 𝒲)`, then deleting at most `6 √e(ℱ)` members of `ℱ` leaves an eventown
family. -/
theorem exists_eventown_removal_of_large_core {n : ℕ} {ℱ 𝒲 : Finset (Finset (Fin n))}
    (hEven : ∀ A ∈ ℱ, Even #A) (hcard : #ℱ = 2 ^ (n / 2)) (h𝒲 : IsSetGenerator n 𝒲)
    (hmax : ∀ 𝒲', IsSetGenerator n 𝒲' → #(ℱ ∩ 𝒲') ≤ #(ℱ ∩ 𝒲))
    (hcore : (2 : ℝ) ^ ((n / 2 : ℤ) - 1) ≤ (#(ℱ ∩ 𝒲) : ℝ)) :
    ∃ 𝒟 ⊆ ℱ, (#𝒟 : ℝ) ≤ 6 * Real.sqrt (Finset.oddInterPairs ℱ : ℝ) ∧ (ℱ \ 𝒟).IsEventown := by
  refine ⟨ℱ \ 𝒲, sdiff_subset, sdiff_card_le_six_mul_sqrt hEven hcard h𝒲 hmax hcore, ?_⟩
  rw [sdiff_sdiff_self_eq_inter]
  exact h𝒲.isEventown.subset inter_subset_right

/-- **Large-Core Stability and Removal (set-family form)**: if `ℱ` is a family of `2 ^ (n / 2)`
even-sized subsets of `Fin n` and `𝒲` is a set-family generator maximizing `#(ℱ ∩ 𝒲)` with
`2 ^ (⌊n / 2⌋ - 1) ≤ #(ℱ ∩ 𝒲)`, then the exact remainder bound, `#(ℱ \ 𝒲) ≤ 6 √e(ℱ)`,
`#(symmDiff ℱ 𝒲) ≤ 12 √e(ℱ)`, and eventown removal after deleting at most `6 √e(ℱ)` members all
hold. -/
theorem large_core_stability {n : ℕ} {ℱ 𝒲 : Finset (Finset (Fin n))}
    (hEven : ∀ A ∈ ℱ, Even #A) (hcard : #ℱ = 2 ^ (n / 2)) (h𝒲 : IsSetGenerator n 𝒲)
    (hmax : ∀ 𝒲', IsSetGenerator n 𝒲' → #(ℱ ∩ 𝒲') ≤ #(ℱ ∩ 𝒲))
    (hcore : (2 : ℝ) ^ ((n / 2 : ℤ) - 1) ≤ (#(ℱ ∩ 𝒲) : ℝ)) :
    (#(ℱ \ 𝒲) : ℝ) ≤
        2 * (Finset.oddInterPairs ℱ : ℝ) / (#(ℱ ∩ 𝒲) : ℝ) +
          Real.sqrt
            ((2 : ℝ) ^ (n / 2 + 1) * (Finset.oddInterPairs ℱ : ℝ) / (#(ℱ ∩ 𝒲) : ℝ)) ∧
      (#(ℱ \ 𝒲) : ℝ) ≤ 6 * Real.sqrt (Finset.oddInterPairs ℱ : ℝ) ∧
      (#(symmDiff ℱ 𝒲) : ℝ) ≤ 12 * Real.sqrt (Finset.oddInterPairs ℱ : ℝ) ∧
      ∃ 𝒟 ⊆ ℱ, (#𝒟 : ℝ) ≤ 6 * Real.sqrt (Finset.oddInterPairs ℱ : ℝ) ∧ (ℱ \ 𝒟).IsEventown :=
  ⟨sdiff_card_le_exact_of_isSetGenerator_max hEven hcard h𝒲 hmax,
    sdiff_card_le_six_mul_sqrt hEven hcard h𝒲 hmax hcore,
    symmDiff_card_le_twelve_mul_sqrt hEven hcard h𝒲 hmax hcore,
    exists_eventown_removal_of_large_core hEven hcard h𝒲 hmax hcore⟩

/-- Natural-number large-core formulation of `large_core_stability` under
`2 ^ (n / 2 - 1) ≤ #(ℱ ∩ 𝒲)` (which is equivalent on `ℕ` to
`(2 : ℝ) ^ ((n / 2 : ℤ) - 1) ≤ (#(ℱ ∩ 𝒲) : ℝ)` for every `n : ℕ`, including `n ≤ 1` where
`1 / 2 ≤ k ↔ 1 ≤ k`). -/
theorem large_core_stability_nat {n : ℕ} {ℱ 𝒲 : Finset (Finset (Fin n))}
    (hEven : ∀ A ∈ ℱ, Even #A) (hcard : #ℱ = 2 ^ (n / 2)) (h𝒲 : IsSetGenerator n 𝒲)
    (hmax : ∀ 𝒲', IsSetGenerator n 𝒲' → #(ℱ ∩ 𝒲') ≤ #(ℱ ∩ 𝒲))
    (hcore : 2 ^ (n / 2 - 1) ≤ #(ℱ ∩ 𝒲)) :
    (#(ℱ \ 𝒲) : ℝ) ≤
        2 * (Finset.oddInterPairs ℱ : ℝ) / (#(ℱ ∩ 𝒲) : ℝ) +
          Real.sqrt
            ((2 : ℝ) ^ (n / 2 + 1) * (Finset.oddInterPairs ℱ : ℝ) / (#(ℱ ∩ 𝒲) : ℝ)) ∧
      (#(ℱ \ 𝒲) : ℝ) ≤ 6 * Real.sqrt (Finset.oddInterPairs ℱ : ℝ) ∧
      (#(symmDiff ℱ 𝒲) : ℝ) ≤ 12 * Real.sqrt (Finset.oddInterPairs ℱ : ℝ) ∧
      ∃ 𝒟 ⊆ ℱ, (#𝒟 : ℝ) ≤ 6 * Real.sqrt (Finset.oddInterPairs ℱ : ℝ) ∧ (ℱ \ 𝒟).IsEventown :=
  large_core_stability hEven hcard h𝒲 hmax (two_zpow_div_two_sub_one_le_nat_pow hcore)

/-! ### Part 2: Small-edge stability and removal -/

/-- For any maximum eventown subfamily `ℰ` of `ℱ ⊆ evenVecSubspace n`, every member of `ℱ \ ℰ` has
an odd-intersection neighbor in `ℰ`, so `#(ℱ \ ℰ) ≤ oddVecCrossEdges ℰ (ℱ \ ℰ)`. -/
theorem IsMaxVecEventownSubfamily.card_sdiff_le_oddVecCrossEdges {n : ℕ}
    {ℰ ℱ : Finset (Fin n → ZMod 2)} (hℱ : ∀ x ∈ ℱ, x ∈ evenVecSubspace n)
    (hℰ : IsMaxVecEventownSubfamily ℰ ℱ) :
    #(ℱ \ ℰ) ≤ oddVecCrossEdges ℰ (ℱ \ ℰ) := by
  rw [oddVecCrossEdges_eq_sum_right disjoint_sdiff_self_right]
  calc #(ℱ \ ℰ) = ∑ _y ∈ ℱ \ ℰ, 1 := by simp
    _ ≤ ∑ y ∈ ℱ \ ℰ, #{x ∈ ℰ | x ⬝ᵥ y = 1} := by
        refine sum_le_sum fun y hy ↦ ?_
        obtain ⟨x, hx, hyx⟩ := hℰ.exists_dotProduct_eq_one_of_mem_sdiff hℱ hy
        exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, by rwa [dotProduct_comm]⟩⟩

/-- Automatic large-core property under small defect (vector form): if `ℱ ⊆ evenVecSubspace n`
satisfies `#ℱ = 2 ^ (n / 2)` and `e(ℱ) < 2 ^ (⌊n / 2⌋ - 1)`, then there exists a generator `W`
maximizing `#(ℱ ∩ subspaceFinset W)` over all generators with
`2 ^ (⌊n / 2⌋ - 1) < #(ℱ ∩ subspaceFinset W)`. -/
theorem exists_isGenerator_max_and_large_core_of_small_edge {n : ℕ}
    {ℱ : Finset (Fin n → ZMod 2)} (hℱ : ∀ x ∈ ℱ, x ∈ evenVecSubspace n)
    (hcard : #ℱ = 2 ^ (n / 2)) (hedge : (oddVecEdges ℱ : ℝ) < (2 : ℝ) ^ ((n / 2 : ℤ) - 1)) :
    ∃ W, IsGenerator n W ∧
      (∀ W', IsGenerator n W' → #(ℱ ∩ subspaceFinset W') ≤ #(ℱ ∩ subspaceFinset W)) ∧
      (2 : ℝ) ^ ((n / 2 : ℤ) - 1) < (#(ℱ ∩ subspaceFinset W) : ℝ) := by
  obtain ⟨ℰ, hℰ⟩ := exists_isMaxVecEventownSubfamily ℱ
  have hsdiff_le_edges : #(ℱ \ ℰ) ≤ oddVecEdges ℱ :=
    (hℰ.card_sdiff_le_oddVecCrossEdges hℱ).trans
      (oddVecCrossEdges_le_oddVecEdges hℰ.subset sdiff_subset disjoint_sdiff_self_right)
  have hsdiff_real : (#(ℱ \ ℰ) : ℝ) ≤ (oddVecEdges ℱ : ℝ) := by exact_mod_cast hsdiff_le_edges
  have hsum_nat : #(ℱ \ ℰ) + #ℰ = 2 ^ (n / 2) :=
    (card_sdiff_add_card_eq_card hℰ.subset).trans hcard
  have hsum_real : (#(ℱ \ ℰ) : ℝ) + (#ℰ : ℝ) = (2 : ℝ) ^ (n / 2) := by exact_mod_cast hsum_nat
  have hhalf := two_zpow_div_two_sub_one_eq_half n
  have hE_gt : (2 : ℝ) ^ ((n / 2 : ℤ) - 1) < (#ℰ : ℝ) := by linarith
  obtain ⟨W, hW, hℰW⟩ := hℰ.isVecEventown.exists_isGenerator_subset
  have hFW : ℱ ∩ subspaceFinset W = ℰ := hℰ.inter_subspaceFinset_eq hW hℰW
  refine ⟨W, hW, fun W' hW' ↦ hℰ.card_inter_subspaceFinset_le hW hℰW hW', ?_⟩
  rwa [hFW]

/-- **Small-Edge Stability (vector form)**: if `ℱ ⊆ evenVecSubspace n` satisfies
`#ℱ = 2 ^ (n / 2)` and `e(ℱ) < 2 ^ (⌊n / 2⌋ - 1)`, then there exists a generator `W` with
`#(symmDiff ℱ (subspaceFinset W)) ≤ 12 √e(ℱ)` and `#(ℱ \ subspaceFinset W) ≤ 6 √e(ℱ)`. -/
theorem small_edge_vec_stability {n : ℕ} {ℱ : Finset (Fin n → ZMod 2)}
    (hℱ : ∀ x ∈ ℱ, x ∈ evenVecSubspace n) (hcard : #ℱ = 2 ^ (n / 2))
    (hedge : (oddVecEdges ℱ : ℝ) < (2 : ℝ) ^ ((n / 2 : ℤ) - 1)) :
    ∃ W, IsGenerator n W ∧
      (#(symmDiff ℱ (subspaceFinset W)) : ℝ) ≤ 12 * Real.sqrt (oddVecEdges ℱ : ℝ) ∧
      (#(ℱ \ subspaceFinset W) : ℝ) ≤ 6 * Real.sqrt (oddVecEdges ℱ : ℝ) := by
  obtain ⟨W, hW, hmax, hcore⟩ := exists_isGenerator_max_and_large_core_of_small_edge hℱ hcard hedge
  exact ⟨W, hW, vec_symmDiff_card_le_twelve_mul_sqrt hℱ hcard hW hmax hcore.le,
    vec_sdiff_card_le_six_mul_sqrt hℱ hcard hW hmax hcore.le⟩

/-- **Small-Edge Eventown Removal (vector form)**: if `ℱ ⊆ evenVecSubspace n` satisfies
`#ℱ = 2 ^ (n / 2)` and `e(ℱ) < 2 ^ (⌊n / 2⌋ - 1)`, then deleting at most `6 √e(ℱ)` vectors from
`ℱ` leaves an eventown family. -/
theorem exists_vec_eventown_removal_of_small_edge {n : ℕ} {ℱ : Finset (Fin n → ZMod 2)}
    (hℱ : ∀ x ∈ ℱ, x ∈ evenVecSubspace n) (hcard : #ℱ = 2 ^ (n / 2))
    (hedge : (oddVecEdges ℱ : ℝ) < (2 : ℝ) ^ ((n / 2 : ℤ) - 1)) :
    ∃ 𝒟 ⊆ ℱ, (#𝒟 : ℝ) ≤ 6 * Real.sqrt (oddVecEdges ℱ : ℝ) ∧ IsVecEventown (ℱ \ 𝒟) := by
  obtain ⟨W, hW, hmax, hcore⟩ := exists_isGenerator_max_and_large_core_of_small_edge hℱ hcard hedge
  exact exists_vec_eventown_removal_of_large_core hℱ hcard hW hmax hcore.le

/-- Natural-number-exponent specialization of `small_edge_vec_stability` for `1 ≤ n / 2` under
`oddVecEdges ℱ < 2 ^ (n / 2 - 1)`. -/
theorem small_edge_vec_stability_nat {n : ℕ} (hn : 1 ≤ n / 2) {ℱ : Finset (Fin n → ZMod 2)}
    (hℱ : ∀ x ∈ ℱ, x ∈ evenVecSubspace n) (hcard : #ℱ = 2 ^ (n / 2))
    (hedge : oddVecEdges ℱ < 2 ^ (n / 2 - 1)) :
    ∃ W, IsGenerator n W ∧
      (#(symmDiff ℱ (subspaceFinset W)) : ℝ) ≤ 12 * Real.sqrt (oddVecEdges ℱ : ℝ) ∧
      (#(ℱ \ subspaceFinset W) : ℝ) ≤ 6 * Real.sqrt (oddVecEdges ℱ : ℝ) := by
  refine small_edge_vec_stability hℱ hcard ?_
  have hpow : ((2 ^ (n / 2 - 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((n / 2 : ℤ) - 1) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast]
    congr 1
    omega
  rw [← hpow]
  exact_mod_cast hedge

/-- Automatic large-core property under small defect (set-family form): if `ℱ` is a family of
`2 ^ (n / 2)` even-sized subsets of `Fin n` with `e(ℱ) < 2 ^ (⌊n / 2⌋ - 1)`, then there exists a
set-family generator `𝒲` maximizing `#(ℱ ∩ 𝒲)` across all set-family generators such that
`2 ^ (⌊n / 2⌋ - 1) < #(ℱ ∩ 𝒲)`. -/
theorem exists_isSetGenerator_max_and_large_core_of_small_edge {n : ℕ}
    {ℱ : Finset (Finset (Fin n))} (hEven : ∀ A ∈ ℱ, Even #A) (hcard : #ℱ = 2 ^ (n / 2))
    (hedge : (Finset.oddInterPairs ℱ : ℝ) < (2 : ℝ) ^ ((n / 2 : ℤ) - 1)) :
    ∃ 𝒲, IsSetGenerator n 𝒲 ∧
      (∀ 𝒲', IsSetGenerator n 𝒲' → #(ℱ ∩ 𝒲') ≤ #(ℱ ∩ 𝒲)) ∧
      (2 : ℝ) ^ ((n / 2 : ℤ) - 1) < (#(ℱ ∩ 𝒲) : ℝ) := by
  obtain ⟨W, hW, hmaxW, hcoreW⟩ := exists_isGenerator_max_and_large_core_of_small_edge
    ((forall_mem_toVecFamily_evenVecSubspace_iff ℱ).mpr hEven)
    (by rw [card_toVecFamily, hcard]) (by rwa [oddVecEdges_toVecFamily])
  refine ⟨ofVecFamily (subspaceFinset W), ⟨W, hW, rfl⟩, fun 𝒲' h𝒲' ↦ ?_, ?_⟩
  · obtain ⟨W', hW', rfl⟩ := h𝒲'
    rw [← card_toVecFamily_inter_eq, ← card_toVecFamily_inter_eq]
    exact hmaxW W' hW'
  · rwa [← card_toVecFamily_inter_eq]

/-- **Small-Edge Stability (set-family form)**: if `ℱ` is a family of `2 ^ (n / 2)` even-sized
subsets of `Fin n` satisfying `e(ℱ) < 2 ^ (⌊n / 2⌋ - 1)`, then there exists a set-family generator
`𝒲` with `#(symmDiff ℱ 𝒲) ≤ 12 √e(ℱ)` and `#(ℱ \ 𝒲) ≤ 6 √e(ℱ)`. -/
theorem small_edge_stability {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hEven : ∀ A ∈ ℱ, Even #A) (hcard : #ℱ = 2 ^ (n / 2))
    (hedge : (Finset.oddInterPairs ℱ : ℝ) < (2 : ℝ) ^ ((n / 2 : ℤ) - 1)) :
    ∃ 𝒲, IsSetGenerator n 𝒲 ∧
      (#(symmDiff ℱ 𝒲) : ℝ) ≤ 12 * Real.sqrt (Finset.oddInterPairs ℱ : ℝ) ∧
      (#(ℱ \ 𝒲) : ℝ) ≤ 6 * Real.sqrt (Finset.oddInterPairs ℱ : ℝ) := by
  obtain ⟨𝒲, h𝒲, hmax, hcore⟩ :=
    exists_isSetGenerator_max_and_large_core_of_small_edge hEven hcard hedge
  exact ⟨𝒲, h𝒲, symmDiff_card_le_twelve_mul_sqrt hEven hcard h𝒲 hmax hcore.le,
    sdiff_card_le_six_mul_sqrt hEven hcard h𝒲 hmax hcore.le⟩

/-- **Small-Edge Eventown Removal (set-family form)**: if `ℱ` is a family of `2 ^ (n / 2)`
even-sized subsets of `Fin n` satisfying `e(ℱ) < 2 ^ (⌊n / 2⌋ - 1)`, then deleting at most
`6 √e(ℱ)` members of `ℱ` leaves an eventown family. -/
theorem exists_eventown_removal_of_small_edge {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hEven : ∀ A ∈ ℱ, Even #A) (hcard : #ℱ = 2 ^ (n / 2))
    (hedge : (Finset.oddInterPairs ℱ : ℝ) < (2 : ℝ) ^ ((n / 2 : ℤ) - 1)) :
    ∃ 𝒟 ⊆ ℱ, (#𝒟 : ℝ) ≤ 6 * Real.sqrt (Finset.oddInterPairs ℱ : ℝ) ∧ (ℱ \ 𝒟).IsEventown := by
  obtain ⟨𝒲, h𝒲, hmax, hcore⟩ :=
    exists_isSetGenerator_max_and_large_core_of_small_edge hEven hcard hedge
  exact exists_eventown_removal_of_large_core hEven hcard h𝒲 hmax hcore.le

/-- Natural-number-exponent specialization of `small_edge_stability` for `1 ≤ n / 2` under
`Finset.oddInterPairs ℱ < 2 ^ (n / 2 - 1)`. -/
theorem small_edge_stability_nat {n : ℕ} (hn : 1 ≤ n / 2) {ℱ : Finset (Finset (Fin n))}
    (hEven : ∀ A ∈ ℱ, Even #A) (hcard : #ℱ = 2 ^ (n / 2))
    (hedge : Finset.oddInterPairs ℱ < 2 ^ (n / 2 - 1)) :
    ∃ 𝒲, IsSetGenerator n 𝒲 ∧
      (#(symmDiff ℱ 𝒲) : ℝ) ≤ 12 * Real.sqrt (Finset.oddInterPairs ℱ : ℝ) ∧
      (#(ℱ \ 𝒲) : ℝ) ≤ 6 * Real.sqrt (Finset.oddInterPairs ℱ : ℝ) := by
  refine small_edge_stability hEven hcard ?_
  have hpow : ((2 ^ (n / 2 - 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((n / 2 : ℤ) - 1) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast]
    congr 1
    omega
  rw [← hpow]
  exact_mod_cast hedge

/-- Natural-number-exponent specialization of `exists_eventown_removal_of_small_edge` for
`1 ≤ n / 2` under `Finset.oddInterPairs ℱ < 2 ^ (n / 2 - 1)`. -/
theorem exists_eventown_removal_of_small_edge_nat {n : ℕ} (hn : 1 ≤ n / 2)
    {ℱ : Finset (Finset (Fin n))} (hEven : ∀ A ∈ ℱ, Even #A) (hcard : #ℱ = 2 ^ (n / 2))
    (hedge : Finset.oddInterPairs ℱ < 2 ^ (n / 2 - 1)) :
    ∃ 𝒟 ⊆ ℱ, (#𝒟 : ℝ) ≤ 6 * Real.sqrt (Finset.oddInterPairs ℱ : ℝ) ∧ (ℱ \ 𝒟).IsEventown := by
  obtain ⟨𝒲, h𝒲, -, hsdiff⟩ := small_edge_stability_nat hn hEven hcard hedge
  refine ⟨ℱ \ 𝒲, sdiff_subset, hsdiff, ?_⟩
  rw [sdiff_sdiff_self_eq_inter]
  exact h𝒲.isEventown.subset inter_subset_right

/-! ### Part 3: Explicit `Fin 6` witness with positive odd-intersection defect -/

private lemma pair_zero_one_mem_pairedEventownFamily :
    ({0, 1} : Finset (Fin 6)) ∈ Finset.pairedEventownFamily 6 := by
  rw [Finset.pairedEventownFamily_def, mem_image]
  exact ⟨{0}, mem_powerset.mpr (subset_univ _), by decide⟩

private lemma pair_one_two_notMem_pairedEventownFamily :
    ({1, 2} : Finset (Fin 6)) ∉ Finset.pairedEventownFamily 6 := by
  intro hmem
  have hev := (Finset.isEventown_pairedEventownFamily 6).even_card_inter hmem
    pair_zero_one_mem_pairedEventownFamily
  have hnot : ¬ Even #(({1, 2} : Finset (Fin 6)) ∩ {0, 1}) := by decide
  exact hnot hev

/-- Concrete extremal-size family of `8` even-sized subsets of `Fin 6`, constructed from
`Finset.pairedEventownFamily 6` by replacing `{0, 1}` with `{1, 2}`. -/
def stabilityWitnessFinSix : Finset (Finset (Fin 6)) :=
  insert ({1, 2} : Finset (Fin 6))
    ((Finset.pairedEventownFamily 6).erase ({0, 1} : Finset (Fin 6)))

/-- Explicit definition of `stabilityWitnessFinSix`. -/
theorem stabilityWitnessFinSix_def :
    stabilityWitnessFinSix =
      insert ({1, 2} : Finset (Fin 6))
        ((Finset.pairedEventownFamily 6).erase ({0, 1} : Finset (Fin 6))) :=
  rfl

/-- Every member of `stabilityWitnessFinSix` has even cardinality. -/
theorem even_card_of_mem_stabilityWitnessFinSix :
    ∀ A ∈ stabilityWitnessFinSix, Even #A := by
  intro A hA
  rw [stabilityWitnessFinSix_def, mem_insert] at hA
  rcases hA with rfl | hA'
  · decide
  · exact (Finset.isEventown_pairedEventownFamily 6).even_card (mem_of_mem_erase hA')

/-- `stabilityWitnessFinSix` has extremal cardinality `8 = 2 ^ (6 / 2)`. -/
theorem card_stabilityWitnessFinSix : #stabilityWitnessFinSix = 2 ^ (6 / 2) := by
  have hnot : ({1, 2} : Finset (Fin 6)) ∉
      (Finset.pairedEventownFamily 6).erase ({0, 1} : Finset (Fin 6)) :=
    fun h ↦ pair_one_two_notMem_pairedEventownFamily (mem_of_mem_erase h)
  rw [stabilityWitnessFinSix_def, card_insert_of_notMem hnot,
    card_erase_of_mem pair_zero_one_mem_pairedEventownFamily,
    Finset.card_pairedEventownFamily 6]
  norm_num

/-- `stabilityWitnessFinSix` shares exactly `7` members with `Finset.pairedEventownFamily 6`. -/
theorem card_stabilityWitnessFinSix_inter_pairedEventownFamily :
    #(stabilityWitnessFinSix ∩ Finset.pairedEventownFamily 6) = 7 := by
  have hinter : stabilityWitnessFinSix ∩ Finset.pairedEventownFamily 6 =
      (Finset.pairedEventownFamily 6).erase ({0, 1} : Finset (Fin 6)) := by
    ext A
    simp only [stabilityWitnessFinSix_def, mem_inter, mem_insert, mem_erase]
    constructor
    · rintro ⟨rfl | ⟨hne, -⟩, hmem⟩
      · exact False.elim (pair_one_two_notMem_pairedEventownFamily hmem)
      · exact ⟨hne, hmem⟩
    · rintro ⟨hne, hmem⟩
      exact ⟨Or.inr ⟨hne, hmem⟩, hmem⟩
  rw [hinter, card_erase_of_mem pair_zero_one_mem_pairedEventownFamily,
    Finset.card_pairedEventownFamily 6]
  norm_num

/-- `stabilityWitnessFinSix` induces exactly `3` odd-intersection pairs (`0 < 3 < 4`). -/
theorem oddInterPairs_stabilityWitnessFinSix :
    Finset.oddInterPairs stabilityWitnessFinSix = 3 := by
  obtain ⟨W, hW, hW_eq⟩ := isSetGenerator_pairedEventownFamily 6
  have htoW : toVecFamily (Finset.pairedEventownFamily 6) = subspaceFinset W := by
    rw [hW_eq, toVecFamily_ofVecFamily]
  let a : Fin 6 → ZMod 2 := Finset.zmodTwoIndicator ({0, 1} : Finset (Fin 6))
  let b : Fin 6 → ZMod 2 := Finset.zmodTwoIndicator ({1, 2} : Finset (Fin 6))
  have ha_mem : a ∈ subspaceFinset W := by
    rw [← htoW, mem_toVecFamily]
    exact ⟨{0, 1}, pair_zero_one_mem_pairedEventownFamily, rfl⟩
  have hb_notMem : b ∉ subspaceFinset W := by
    intro hb
    rw [← htoW, mem_toVecFamily] at hb
    rcases hb with ⟨A, hA, hAb⟩
    exact pair_one_two_notMem_pairedEventownFamily (Finset.zmodTwoIndicator_injective hAb ▸ hA)
  have hb_notW : b ∉ W := fun hbW ↦ hb_notMem ((mem_subspaceFinset W).mpr hbW)
  have hb_even : b ∈ evenVecSubspace 6 :=
    (zmodTwoIndicator_mem_evenVecSubspace_iff ({1, 2} : Finset (Fin 6))).mpr (by decide)
  have hto_witness :
      toVecFamily stabilityWitnessFinSix = {b} ∪ (subspaceFinset W).erase a := by
    rw [stabilityWitnessFinSix_def, toVecFamily_def, map_insert, map_erase, ← toVecFamily_def,
      htoW, singleton_union]
    rfl
  have hdisj : Disjoint {b} ((subspaceFinset W).erase a) :=
    disjoint_singleton_left.mpr fun h ↦ hb_notMem (mem_of_mem_erase h)
  have hev_erase : oddVecEdges ((subspaceFinset W).erase a) = 0 :=
    (hW.isTotallyIsotropicInEven.isVecEventown_subspaceFinset.subset
      (erase_subset a (subspaceFinset W))).oddVecEdges_eq_zero
  have hba : b ⬝ᵥ a = 1 :=
    Finset.odd_card_inter_iff_dotProduct_eq_one.mp
      (by decide : Odd #(({1, 2} : Finset (Fin 6)) ∩ {0, 1}))
  have ha_filt : a ∈ {w ∈ subspaceFinset W | b ⬝ᵥ w = 1} := mem_filter.mpr ⟨ha_mem, hba⟩
  rw [← oddVecEdges_toVecFamily, hto_witness, oddVecEdges_union_of_disjoint hdisj,
    oddVecEdges_singleton, hev_erase, zero_add, add_zero, oddVecCrossEdges_eq_sum_left hdisj,
    sum_singleton, filter_erase, card_erase_of_mem ha_filt,
    hW.card_filter_dotProduct_eq_one hb_even hb_notW]
  norm_num

/-- `stabilityWitnessFinSix` is not an eventown family. -/
theorem not_isEventown_stabilityWitnessFinSix : ¬ stabilityWitnessFinSix.IsEventown := by
  rw [← Finset.oddInterPairs_eq_zero_iff_isEventown even_card_of_mem_stabilityWitnessFinSix,
    oddInterPairs_stabilityWitnessFinSix]
  decide

/-- `Finset.pairedEventownFamily 6` maximizes intersection size with `stabilityWitnessFinSix`
across all set-family generators on `Fin 6`. -/
theorem card_stabilityWitnessFinSix_inter_le_of_isSetGenerator
    {𝒲' : Finset (Finset (Fin 6))} (h𝒲' : IsSetGenerator 6 𝒲') :
    #(stabilityWitnessFinSix ∩ 𝒲') ≤
      #(stabilityWitnessFinSix ∩ Finset.pairedEventownFamily 6) := by
  rw [card_stabilityWitnessFinSix_inter_pairedEventownFamily]
  have hle8 : #(stabilityWitnessFinSix ∩ 𝒲') ≤ 8 :=
    (card_le_card inter_subset_left).trans_eq card_stabilityWitnessFinSix
  have hne8 : #(stabilityWitnessFinSix ∩ 𝒲') ≠ 8 := by
    intro heq8
    have hsub : stabilityWitnessFinSix ⊆ 𝒲' := by
      have heq := eq_of_subset_of_card_le inter_subset_left
        (by rw [card_stabilityWitnessFinSix, heq8]; norm_num)
      exact heq ▸ inter_subset_right
    exact not_isEventown_stabilityWitnessFinSix (h𝒲'.isEventown.subset hsub)
  omega

/-- `stabilityWitnessFinSix` and `Finset.pairedEventownFamily 6` jointly satisfy all hypotheses of
both `large_core_stability` and `small_edge_stability` with positive odd-intersection count
`Finset.oddInterPairs stabilityWitnessFinSix = 3`. -/
theorem stabilityWitnessFinSix_joint_nonvacuity :
    (∀ A ∈ stabilityWitnessFinSix, Even #A) ∧
      #stabilityWitnessFinSix = 2 ^ (6 / 2) ∧
      0 < Finset.oddInterPairs stabilityWitnessFinSix ∧
      (Finset.oddInterPairs stabilityWitnessFinSix : ℝ) < (2 : ℝ) ^ ((6 / 2 : ℤ) - 1) ∧
      IsSetGenerator 6 (Finset.pairedEventownFamily 6) ∧
      (∀ 𝒲', IsSetGenerator 6 𝒲' →
        #(stabilityWitnessFinSix ∩ 𝒲') ≤
          #(stabilityWitnessFinSix ∩ Finset.pairedEventownFamily 6)) ∧
      (2 : ℝ) ^ ((6 / 2 : ℤ) - 1) ≤
        (#(stabilityWitnessFinSix ∩ Finset.pairedEventownFamily 6) : ℝ) := by
  refine ⟨even_card_of_mem_stabilityWitnessFinSix, card_stabilityWitnessFinSix,
    by rw [oddInterPairs_stabilityWitnessFinSix]; decide,
    by rw [oddInterPairs_stabilityWitnessFinSix]; norm_num,
    isSetGenerator_pairedEventownFamily 6,
    fun 𝒲' h𝒲' ↦ card_stabilityWitnessFinSix_inter_le_of_isSetGenerator h𝒲',
    by rw [card_stabilityWitnessFinSix_inter_pairedEventownFamily]; norm_num⟩

end Papers.arxiv_2608_16321
