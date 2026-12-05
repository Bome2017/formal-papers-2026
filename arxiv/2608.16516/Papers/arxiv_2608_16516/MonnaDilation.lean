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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Papers.arxiv_2608_16516.VilenkinGroup

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Monna Mapping, Half-Line Index Sets, and Dilation Operator

This module formalizes the Monna mapping $\lambda : G \to [0, \infty)$, the half-line index sets
$H_0$ and $H_0^{(s)}$, and the dilation automorphism $\mathcal{A} : G \simeqₜ+ G$ on the
locally compact $p$-adic Vilenkin group `VilenkinGroup p`.

## Main declarations

- `Papers.arxiv_2608_16516.monnaMap`, `Papers.arxiv_2608_16516.summable_monnaMap`,
  `Papers.arxiv_2608_16516.monnaMap_nonneg`,
  `Papers.arxiv_2608_16516.monnaMap_mem_Icc_of_mem_filtrationSubgroup`,
  `Papers.arxiv_2608_16516.monnaMap_image_filtrationSubgroup`: Monna mapping $\lambda$ and
  the image identity $\lambda(G_n) = [0, p^{-n}]$.
- `Papers.arxiv_2608_16516.halfLineIndexSet`,
  `Papers.arxiv_2608_16516.halfLineIndexSet_eq_setOf_exists_sum`,
  `Papers.arxiv_2608_16516.halfLineIndexFinset`,
  `Papers.arxiv_2608_16516.card_halfLineIndexFinset`,
  `Papers.arxiv_2608_16516.mem_halfLineIndexFinset_iff`,
  `Papers.arxiv_2608_16516.halfLineIndexSet_eq_iUnion_halfLineIndexFinset`,
  `Papers.arxiv_2608_16516.monnaMap_image_halfLineIndexFinset`,
  `Papers.arxiv_2608_16516.monnaMap_image_halfLineIndexSet`: half-line index sets $H_0$
  and $H_0^{(s)}$ and their Monna images.
- `Papers.arxiv_2608_16516.dilate`, `Papers.arxiv_2608_16516.dilate_apply`,
  `Papers.arxiv_2608_16516.dilate_symm_apply`, `Papers.arxiv_2608_16516.dilate_basicElem`,
  `Papers.arxiv_2608_16516.dilate_symm_basicElem`,
  `Papers.arxiv_2608_16516.image_dilate_filtrationSubgroup`,
  `Papers.arxiv_2608_16516.image_dilate_symm_filtrationSubgroup`: topological group dilation
  automorphism $\mathcal{A}$.

## Source correspondence

Corresponds to `VilenkStepRefFunc.tex` (Section 2, lines 112--135
and 212--233).

## Formalization Notes

- In `VilenkStepRefFunc.tex` (Section 2, line 221), the image of
  $H_0^{(s)}$ under the Monna mapping $\lambda$ is printed as $\mathbb{N}_0 \cap [0, p^{s-1}]$
  rather than $\mathbb{N}_0 \cap [0, p^s - 1]$; `monnaMap_image_halfLineIndexFinset` establishes
  the exact image $\mathbb{N}_0 \cap [0, p^s - 1]$.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators RestrictedProduct

namespace Papers.arxiv_2608_16516

/-! ### Monna Mapping -/

/-- The Monna mapping $\lambda : G \to \mathbb{R}$, sending $x$ to
$\sum_{n \in \mathbb{Z}} x_n p^{-n-1}$. -/
noncomputable def monnaMap (p : ℕ) (x : VilenkinGroup p) : ℝ :=
  ∑' n : ℤ, ((x n).val : ℝ) * (p : ℝ) ^ (-n - 1)

/-- Definitional unfolding of `monnaMap`. -/
theorem monnaMap_def (p : ℕ) (x : VilenkinGroup p) :
    monnaMap p x = ∑' n : ℤ, ((x n).val : ℝ) * (p : ℝ) ^ (-n - 1) :=
  rfl

private lemma monnaMap_eq_tsum_nat (p : ℕ) {x : VilenkinGroup p} {m : ℤ}
    (hm : ∀ k < m, x k = 0) :
    monnaMap p x = ∑' k : ℕ, ((x (m + k)).val : ℝ) * (p : ℝ) ^ (-m - 1 - (k : ℤ)) := by
  rw [monnaMap_def]
  refine tsum_eq_tsum_of_ne_zero_bij (fun k ↦ m + (k.1 : ℤ))
    (fun _ _ h ↦ Subtype.ext (Int.ofNat.inj (add_left_cancel h))) ?_ ?_
  · rintro n hn
    simp only [Function.mem_support, ne_eq] at hn
    have hmn : m ≤ n := by
      by_contra hlt
      push Not at hlt
      rw [hm n hlt, ZMod.val_zero, Nat.cast_zero, zero_mul] at hn
      exact hn rfl
    have hmem : (n - m).toNat ∈ Function.support
        (fun k : ℕ ↦ ((x (m + (k : ℤ))).val : ℝ) * (p : ℝ) ^ (-m - 1 - (k : ℤ))) := by
      simp only [Function.mem_support, ne_eq] at hn ⊢
      have heq : m + ((n - m).toNat : ℤ) = n := by omega
      have hexp : -m - 1 - ((n - m).toNat : ℤ) = -n - 1 := by omega
      rwa [heq, hexp]
    exact ⟨⟨(n - m).toNat, hmem⟩, by dsimp only; omega⟩
  · intro k
    congr 2
    ring

/-- For `1 < p`, the defining series of `monnaMap p x` is summable for every
`x : VilenkinGroup p`. -/
theorem summable_monnaMap (p : ℕ) (hp : 1 < p) (x : VilenkinGroup p) :
    Summable (fun n : ℤ ↦ ((x n).val : ℝ) * (p : ℝ) ^ (-n - 1)) := by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨m, hm⟩ := exists_lower_bound x
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hinv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp_pos.le
  have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp)
  have hgeom : Summable (fun k : ℕ ↦ ((p : ℝ) * (p : ℝ) ^ (-m - 1)) * ((p : ℝ)⁻¹) ^ k) :=
    (summable_geometric_of_lt_one hinv_nonneg hinv_lt).mul_left _
  have hnat : Summable (fun k : ℕ ↦ ((x (m + k)).val : ℝ) * (p : ℝ) ^ (-(m + (k : ℤ)) - 1)) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg hp_pos.le _)) (fun k ↦ ?_) hgeom
    have hval : ((x (m + k)).val : ℝ) ≤ p := Nat.cast_le.mpr (ZMod.val_le _)
    have hzpow : (p : ℝ) ^ (-(m + (k : ℤ)) - 1) = (p : ℝ) ^ (-m - 1) * ((p : ℝ)⁻¹) ^ k := by
      have hexp : -(m + (k : ℤ)) - 1 = (-m - 1) + -(k : ℤ) := by ring
      rw [hexp, zpow_add₀ hp_pos.ne', zpow_neg, zpow_natCast, inv_pow]
    rw [hzpow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hval (zpow_nonneg hp_pos.le _))
      (pow_nonneg hinv_nonneg _)
  have hinj : Function.Injective (fun k : ℕ ↦ m + (k : ℤ)) :=
    fun (a b : ℕ) h ↦ Int.ofNat.inj (add_left_cancel h)
  rw [← hinj.summable_iff]
  · exact hnat
  · intro n hn
    have hlt : n < m := by
      by_contra hge
      push Not at hge
      exact hn ⟨(n - m).toNat, by dsimp only; omega⟩
    rw [hm n hlt, ZMod.val_zero, Nat.cast_zero, zero_mul]

/-- The Monna mapping takes nonnegative values. -/
theorem monnaMap_nonneg (p : ℕ) (x : VilenkinGroup p) :
    0 ≤ monnaMap p x :=
  tsum_nonneg fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg (Nat.cast_nonneg p) _)

/-- For `1 < p`, `monnaMap p` maps `filtrationSubgroup p n` into `Set.Icc 0 (p ^ (-n))`. -/
theorem monnaMap_mem_Icc_of_mem_filtrationSubgroup (p : ℕ) (hp : 1 < p) {n : ℤ}
    {x : VilenkinGroup p} (hx : x ∈ filtrationSubgroup p n) :
    monnaMap p x ∈ Set.Icc (0 : ℝ) ((p : ℝ) ^ (-n)) := by
  refine ⟨monnaMap_nonneg p x, ?_⟩
  have : NeZero p := ⟨by omega⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hinv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp_pos.le
  have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp)
  have hgeom : Summable (fun k : ℕ ↦ (((p : ℝ) - 1) * (p : ℝ) ^ (-n - 1)) * ((p : ℝ)⁻¹) ^ k) :=
    (summable_geometric_of_lt_one hinv_nonneg hinv_lt).mul_left _
  have hnat : Summable (fun k : ℕ ↦ ((x (n + k)).val : ℝ) * (p : ℝ) ^ (-n - 1 - (k : ℤ))) := by
    have hinj : Function.Injective (fun k : ℕ ↦ n + (k : ℤ)) :=
      fun (a b : ℕ) h ↦ Int.ofNat.inj (add_left_cancel h)
    have hsub := (summable_monnaMap p hp x).comp_injective hinj
    have heq :
        (fun k : ℕ ↦ ((x (n + k)).val : ℝ) * (p : ℝ) ^ (-n - 1 - (k : ℤ))) =
          ((fun m : ℤ ↦ ((x m).val : ℝ) * (p : ℝ) ^ (-m - 1)) ∘ fun k : ℕ ↦ n + (k : ℤ)) := by
      ext k
      dsimp only [Function.comp_apply]
      congr 2
      ring
    rw [heq]
    exact hsub
  rw [monnaMap_eq_tsum_nat p hx]
  calc
    ∑' k : ℕ, ((x (n + k)).val : ℝ) * (p : ℝ) ^ (-n - 1 - (k : ℤ))
      ≤ ∑' k : ℕ, (((p : ℝ) - 1) * (p : ℝ) ^ (-n - 1)) * ((p : ℝ)⁻¹) ^ k := by
        refine hnat.tsum_le_tsum (fun k ↦ ?_) hgeom
        have hlt : (x (n + k)).val + 1 ≤ p := ZMod.val_lt _
        have hval : ((x (n + k)).val : ℝ) ≤ (p : ℝ) - 1 := by
          have : ((x (n + k)).val : ℝ) + 1 ≤ p := by exact_mod_cast hlt
          linarith
        have hzpow : (p : ℝ) ^ (-n - 1 - (k : ℤ)) = (p : ℝ) ^ (-n - 1) * ((p : ℝ)⁻¹) ^ k := by
          rw [sub_eq_add_neg, zpow_add₀ hp_pos.ne', zpow_neg, zpow_natCast, inv_pow]
        rw [hzpow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hval (zpow_nonneg hp_pos.le _))
          (pow_nonneg hinv_nonneg _)
    _ = ((p : ℝ) - 1) * (p : ℝ) ^ (-n - 1) * (1 - (p : ℝ)⁻¹)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hinv_nonneg hinv_lt]
    _ = (p : ℝ) ^ (-n) := by
        have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.one_lt_cast.mpr hp).ne'
        have hz : (p : ℝ) ^ (-n - 1) = (p : ℝ) ^ (-n) * (p : ℝ)⁻¹ := by
          rw [sub_eq_add_neg, zpow_add₀ hp_pos.ne', zpow_neg_one]
        rw [hz]
        field_simp [hp_pos.ne', hp1]

private noncomputable def greedyRem (p : ℕ) (y₀ : ℝ) : ℕ → ℝ
  | 0 => y₀
  | k + 1 => (p : ℝ) * greedyRem p y₀ k - (Nat.floor ((p : ℝ) * greedyRem p y₀ k) : ℝ)

private lemma greedyRem_mem_Ico {p : ℕ} (hp : 1 < p) {y₀ : ℝ} (hy₀ : 0 ≤ y₀) (hy₁ : y₀ < 1) :
    ∀ k : ℕ, 0 ≤ greedyRem p y₀ k ∧ greedyRem p y₀ k < 1
  | 0 => ⟨hy₀, hy₁⟩
  | k + 1 => by
    obtain ⟨hk0, hk1⟩ := greedyRem_mem_Ico hp hy₀ hy₁ k
    have hprod_nonneg : 0 ≤ (p : ℝ) * greedyRem p y₀ k := by positivity
    have hprod_lt : (p : ℝ) * greedyRem p y₀ k < p := by
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
      nlinarith
    refine ⟨sub_nonneg.mpr (Nat.floor_le hprod_nonneg), ?_⟩
    have := Nat.lt_floor_add_one ((p : ℝ) * greedyRem p y₀ k)
    dsimp only [greedyRem]
    linarith

private lemma greedyRem_telescope {p : ℕ} (hp : 1 < p) (y₀ : ℝ) (N : ℕ) :
    y₀ = (∑ k ∈ Finset.range N,
      (Nat.floor ((p : ℝ) * greedyRem p y₀ k) : ℝ) * (p : ℝ) ^ (-(k : ℤ) - 1)) +
      greedyRem p y₀ N * (p : ℝ) ^ (-(N : ℤ)) := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction N with
  | zero => simp [greedyRem]
  | succ N ih =>
    conv_lhs => rw [ih]
    rw [Finset.sum_range_succ, add_assoc]
    congr 1
    have hgr : greedyRem p y₀ (N + 1) =
        (p : ℝ) * greedyRem p y₀ N - (Nat.floor ((p : ℝ) * greedyRem p y₀ N) : ℝ) := rfl
    rw [hgr]
    have h1 : (p : ℝ) ^ (-(N : ℤ)) = (p : ℝ) * (p : ℝ) ^ (-(N : ℤ) - 1) := by
      have : -(N : ℤ) = 1 + (-(N : ℤ) - 1) := by ring
      conv_lhs => rw [this]
      rw [zpow_add₀ hp_ne, zpow_one]
    have h2 : (p : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) = (p : ℝ) ^ (-(N : ℤ) - 1) := by
      congr 1
      push_cast
      ring
    rw [h1, h2]
    ring

/-- For `1 < p`, the image of `filtrationSubgroup p n` under `monnaMap p` is
`Set.Icc 0 (p ^ (-n))`. -/
theorem monnaMap_image_filtrationSubgroup (p : ℕ) (hp : 1 < p) (n : ℤ) :
    monnaMap p '' (filtrationSubgroup p n : Set (VilenkinGroup p)) =
      Set.Icc (0 : ℝ) ((p : ℝ) ^ (-n)) := by
  refine Set.Subset.antisymm
    (Set.image_subset_iff.mpr fun x hx ↦ monnaMap_mem_Icc_of_mem_filtrationSubgroup p hp hx)
    fun y ⟨hy0, hyn⟩ ↦ ?_
  have : NeZero p := ⟨by omega⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hinv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp_pos.le
  have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp)
  rcases eq_or_lt_of_le hyn with rfl | hlt
  · let x : VilenkinGroup p :=
      ⟨fun k ↦ if k < n then 0 else ((p - 1 : ℕ) : ZMod p), by
        rw [Filter.eventually_cofinite]
        refine (Set.finite_Icc (min n 0) (max n 0)).subset fun k hk ↦ ?_
        simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hk ⊢
        have hkn : n ≤ k := by
          by_contra hlt'
          push Not at hlt'
          simp [hlt'] at hk
        have hk0 : k < 0 := by
          by_contra hge
          push Not at hge
          simp [hge] at hk
        exact ⟨le_trans (min_le_left _ _) hkn, le_trans hk0.le (le_max_right _ _)⟩⟩
    have hx_mem : x ∈ filtrationSubgroup p n := fun k hk ↦ ite_eq_left hk
    refine ⟨x, hx_mem, ?_⟩
    rw [monnaMap_eq_tsum_nat p hx_mem]
    have hgeom :
        Summable (fun k : ℕ ↦ (((p : ℝ) - 1) * (p : ℝ) ^ (-n - 1)) * ((p : ℝ)⁻¹) ^ k) :=
      (summable_geometric_of_lt_one hinv_nonneg hinv_lt).mul_left _
    have hterm : ∀ k : ℕ,
        ((x (n + k)).val : ℝ) * (p : ℝ) ^ (-n - 1 - (k : ℤ)) =
          (((p : ℝ) - 1) * (p : ℝ) ^ (-n - 1)) * ((p : ℝ)⁻¹) ^ k := fun k ↦ by
      have hn_not_lt : ¬ n + (k : ℤ) < n := by linarith
      have hsub_lt : p - 1 < p := Nat.sub_lt (by omega) zero_lt_one
      have hval : (x (n + k)).val = p - 1 := by
        change (if n + (k : ℤ) < n then (0 : ZMod p) else ((p - 1 : ℕ) : ZMod p)).val = p - 1
        rw [ite_eq_right hn_not_lt]
        exact ZMod.val_natCast_of_lt hsub_lt
      have hzpow : (p : ℝ) ^ (-n - 1 - (k : ℤ)) = (p : ℝ) ^ (-n - 1) * ((p : ℝ)⁻¹) ^ k := by
        rw [sub_eq_add_neg, zpow_add₀ hp_pos.ne', zpow_neg, zpow_natCast, inv_pow]
      have hp1_le : 1 ≤ p := by omega
      have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by simpa using Nat.cast_sub hp1_le
      rw [hval, hcast, hzpow, ← mul_assoc]
    simp_rw [hterm]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hinv_nonneg hinv_lt]
    have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.one_lt_cast.mpr hp).ne'
    have hz : (p : ℝ) ^ (-n - 1) = (p : ℝ) ^ (-n) * (p : ℝ)⁻¹ := by
      rw [sub_eq_add_neg, zpow_add₀ hp_pos.ne', zpow_neg_one]
    rw [hz]
    field_simp [hp_pos.ne', hp1]
  · let y₀ : ℝ := y * (p : ℝ) ^ n
    have hy₀0 : 0 ≤ y₀ := mul_nonneg hy0 (zpow_nonneg hp_pos.le n)
    have hy₀1 : y₀ < 1 := by
      calc
        y * (p : ℝ) ^ n < (p : ℝ) ^ (-n) * (p : ℝ) ^ n :=
          mul_lt_mul_of_pos_right hlt (zpow_pos hp_pos n)
        _ = 1 := by rw [← zpow_add₀ hp_pos.ne', neg_add_cancel, zpow_zero]
    let d : ℕ → ℕ := fun k ↦ Nat.floor ((p : ℝ) * greedyRem p y₀ k)
    have hd_lt : ∀ k : ℕ, d k < p := fun k ↦ by
      obtain ⟨_, hk1⟩ := greedyRem_mem_Ico hp hy₀0 hy₀1 k
      have hfl : (d k : ℝ) ≤ (p : ℝ) * greedyRem p y₀ k :=
        Nat.floor_le (by have := (greedyRem_mem_Ico hp hy₀0 hy₀1 k).1; positivity)
      exact Nat.cast_lt.mp (lt_of_le_of_lt hfl (by nlinarith))
    let x : VilenkinGroup p :=
      ⟨fun k ↦ if k < n then 0 else (d (k - n).toNat : ZMod p), by
        rw [Filter.eventually_cofinite]
        refine (Set.finite_Icc (min n 0) (max n 0)).subset fun k hk ↦ ?_
        simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hk ⊢
        have hkn : n ≤ k := by
          by_contra hlt'
          push Not at hlt'
          simp [hlt'] at hk
        have hk0 : k < 0 := by
          by_contra hge
          push Not at hge
          simp [hge] at hk
        exact ⟨le_trans (min_le_left _ _) hkn, le_trans hk0.le (le_max_right _ _)⟩⟩
    have hx_mem : x ∈ filtrationSubgroup p n := fun k hk ↦ ite_eq_left hk
    refine ⟨x, hx_mem, ?_⟩
    have hsum_y₀ :
        HasSum (fun k : ℕ ↦ (d k : ℝ) * (p : ℝ) ^ (-(k : ℤ) - 1)) y₀ := by
      rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦
        mul_nonneg (Nat.cast_nonneg (d k)) (zpow_nonneg hp_pos.le _)]
      have h0 : Tendsto (fun _ : ℕ ↦ y₀) atTop (𝓝 y₀) := tendsto_const_nhds
      have hpow : Tendsto (fun N : ℕ ↦ ((p : ℝ)⁻¹) ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nonneg hinv_lt
      have hlow : Tendsto (fun N : ℕ ↦ y₀ - ((p : ℝ)⁻¹) ^ N) atTop (𝓝 y₀) := by
        simpa using h0.sub hpow
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow h0 (fun N ↦ ?_) (fun N ↦ ?_)
      · have htel := greedyRem_telescope hp y₀ N
        have hrem1 := (greedyRem_mem_Ico hp hy₀0 hy₀1 N).2
        have hpow_eq : (p : ℝ) ^ (-(N : ℤ)) = ((p : ℝ)⁻¹) ^ N := by
          rw [zpow_neg, zpow_natCast, inv_pow]
        have hle : greedyRem p y₀ N * (p : ℝ) ^ (-(N : ℤ)) ≤ ((p : ℝ)⁻¹) ^ N := by
          rw [hpow_eq]
          nlinarith [pow_nonneg hinv_nonneg N]
        linarith
      · have htel := greedyRem_telescope hp y₀ N
        have hrem0 := (greedyRem_mem_Ico hp hy₀0 hy₀1 N).1
        have hnonneg : 0 ≤ greedyRem p y₀ N * (p : ℝ) ^ (-(N : ℤ)) :=
          mul_nonneg hrem0 (zpow_nonneg hp_pos.le _)
        linarith
    rw [monnaMap_eq_tsum_nat p hx_mem]
    have hterm : ∀ k : ℕ,
        ((x (n + k)).val : ℝ) * (p : ℝ) ^ (-n - 1 - (k : ℤ)) =
          (p : ℝ) ^ (-n) * ((d k : ℝ) * (p : ℝ) ^ (-(k : ℤ) - 1)) := fun k ↦ by
      have hn_not_lt : ¬ n + (k : ℤ) < n := by linarith
      have hval : (x (n + k)).val = d k := by
        simp [x, hn_not_lt, ZMod.val_natCast_of_lt (hd_lt k)]
      have hzpow : (p : ℝ) ^ (-n - 1 - (k : ℤ)) = (p : ℝ) ^ (-n) * (p : ℝ) ^ (-(k : ℤ) - 1) := by
        rw [← zpow_add₀ hp_pos.ne']
        congr 1
        ring
      rw [hval, hzpow]
      ring
    simp_rw [hterm]
    rw [tsum_mul_left, hsum_y₀.tsum_eq]
    dsimp only [y₀]
    rw [mul_left_comm, ← zpow_add₀ hp_pos.ne', neg_add_cancel, zpow_zero, mul_one]

/-! ### Half-Line Index Sets $H_0$ and $H_0^{(s)}$ -/

/-- The index set $H_0 = \{x \in G : \forall k \ge 0,\, x_k = 0\}$ representing nonnegative integers
in the Vilenkin group. -/
def halfLineIndexSet (p : ℕ) : Set (VilenkinGroup p) :=
  {x | ∀ k : ℤ, 0 ≤ k → x k = 0}

/-- Definitional unfolding of `halfLineIndexSet`. -/
theorem halfLineIndexSet_def (p : ℕ) :
    halfLineIndexSet p = {x | ∀ k : ℤ, 0 ≤ k → x k = 0} :=
  rfl

/-- Membership characterization for `halfLineIndexSet`. -/
@[simp, grind =]
theorem mem_halfLineIndexSet_iff (p : ℕ) (x : VilenkinGroup p) :
    x ∈ halfLineIndexSet p ↔ ∀ k : ℤ, 0 ≤ k → x k = 0 :=
  Iff.rfl

/-- Characterization of `halfLineIndexSet p` as finite base-$p$ combinations of
`basicElem p (-i-1)`. -/
theorem halfLineIndexSet_eq_setOf_exists_sum (p : ℕ) (hp : 0 < p) :
    halfLineIndexSet p =
      {h | ∃ s : ℕ, ∃ a : Fin s → ℕ, (∀ i, a i < p) ∧
        h = ∑ i : Fin s, a i • basicElem p (-(i.1 : ℤ) - 1)} := by
  have : NeZero p := ⟨hp.ne'⟩
  ext h
  simp only [mem_halfLineIndexSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun hh ↦ ?_, ?_⟩
  · obtain ⟨m, hm⟩ := exists_lower_bound h
    let s : ℕ := (-m).toNat
    have hsm : -(s : ℤ) ≤ m := by
      dsimp only [s]
      omega
    refine ⟨s, fun i ↦ (h (-(i.1 : ℤ) - 1)).val, fun _ ↦ ZMod.val_lt _, ?_⟩
    ext k
    have heval :
        (∑ i : Fin s, (h (-(i.1 : ℤ) - 1)).val • basicElem p (-(i.1 : ℤ) - 1)) k =
          ∑ i : Fin s, ((h (-(i.1 : ℤ) - 1)).val • basicElem p (-(i.1 : ℤ) - 1)) k :=
      map_sum (RestrictedProduct.evalAddMonoidHom (fun _ : ℤ ↦ ZMod p) k) _ Finset.univ
    rw [heval]
    by_cases hk0 : 0 ≤ k
    · rw [hh k hk0]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi0 : (0 : ℤ) ≤ i.1 := Nat.cast_nonneg _
      exact nsmul_basicElem_apply_of_ne p _ (by omega)
    · push Not at hk0
      by_cases hkm : k < -(s : ℤ)
      · rw [hm k (lt_of_lt_of_le hkm hsm)]
        symm
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi : (i.1 : ℤ) < s := Nat.cast_lt.mpr i.2
        exact nsmul_basicElem_apply_of_ne p _ (by omega)
      · push Not at hkm
        have hj_lt : (-k - 1).toNat < s := by omega
        let j : Fin s := ⟨(-k - 1).toNat, hj_lt⟩
        have hjk : -(j.1 : ℤ) - 1 = k := by
          dsimp only [j]
          omega
        rw [Finset.sum_eq_single j]
        · rw [hjk]
          simp
        · intro i _ hij
          refine nsmul_basicElem_apply_of_ne p _ fun hki ↦ hij (Fin.ext ?_)
          have : -(i.1 : ℤ) - 1 = -(j.1 : ℤ) - 1 := hki.symm.trans hjk.symm
          have hi0 : (0 : ℤ) ≤ i.1 := Nat.cast_nonneg _
          have hj0 : (0 : ℤ) ≤ j.1 := Nat.cast_nonneg _
          omega
        · intro hj_not
          exact absurd (Finset.mem_univ j) hj_not
  · rintro ⟨s, a, -, rfl⟩ k hk
    have heval :
        (∑ i : Fin s, a i • basicElem p (-(i.1 : ℤ) - 1)) k =
          ∑ i : Fin s, (a i • basicElem p (-(i.1 : ℤ) - 1)) k :=
      map_sum (RestrictedProduct.evalAddMonoidHom (fun _ : ℤ ↦ ZMod p) k) _ Finset.univ
    rw [heval]
    exact Finset.sum_eq_zero fun i _ ↦ by
      have hi0 : (0 : ℤ) ≤ i.1 := Nat.cast_nonneg _
      exact nsmul_basicElem_apply_of_ne p _ (by omega)

/-- Injectivity of finite base-$p$ combinations of `basicElem p (-i-1)`. -/
theorem halfLineSum_injective (p : ℕ) [NeZero p] (s : ℕ) :
    Function.Injective (fun a : Fin s → ZMod p ↦
      ∑ i : Fin s, (a i).val • basicElem p (-(i.1 : ℤ) - 1)) := by
  intro a b hab
  ext j
  have hcoord := DFunLike.congr_fun hab (-(j.1 : ℤ) - 1)
  have heval : ∀ c : Fin s → ZMod p,
      (∑ i : Fin s, (c i).val • basicElem p (-(i.1 : ℤ) - 1)) (-(j.1 : ℤ) - 1) = c j := by
    intro c
    change (RestrictedProduct.evalAddMonoidHom (fun _ : ℤ ↦ ZMod p) (-(j.1 : ℤ) - 1))
      (∑ i : Fin s, (c i).val • basicElem p (-(i.1 : ℤ) - 1)) = c j
    rw [map_sum (RestrictedProduct.evalAddMonoidHom (fun _ : ℤ ↦ ZMod p) (-(j.1 : ℤ) - 1))
      (fun i : Fin s ↦ (c i).val • basicElem p (-(i.1 : ℤ) - 1)) Finset.univ]
    rw [Finset.sum_eq_single j]
    · change (c j).val • basicElem p (-(j.1 : ℤ) - 1) (-(j.1 : ℤ) - 1) = c j
      simp
    · intro i _ hij
      refine nsmul_basicElem_apply_of_ne p _ fun hki ↦ hij (Fin.ext ?_)
      have hi0 : (0 : ℤ) ≤ i.1 := Nat.cast_nonneg _
      have hj0 : (0 : ℤ) ≤ j.1 := Nat.cast_nonneg _
      omega
    · intro hj_not
      exact absurd (Finset.mem_univ j) hj_not
  rw [heval a, heval b] at hcoord
  exact hcoord

/-- The finite index set $H_0^{(s)}$ of $p^s$ elements $\sum_{i=0}^{s-1} a_i g_{-i-1}$. -/
def halfLineIndexFinset (p : ℕ) [NeZero p] (s : ℕ) : Finset (VilenkinGroup p) :=
  Finset.univ.map ⟨fun a : Fin s → ZMod p ↦
    ∑ i : Fin s, (a i).val • basicElem p (-(i.1 : ℤ) - 1), halfLineSum_injective p s⟩

/-- The cardinality of `halfLineIndexFinset p s` is `p ^ s`. -/
theorem card_halfLineIndexFinset (p : ℕ) [NeZero p] (s : ℕ) :
    (halfLineIndexFinset p s).card = p ^ s := by
  simp [halfLineIndexFinset, ZMod.card, Fintype.card_fin]

/-- Membership characterization for `halfLineIndexFinset p s`. -/
theorem mem_halfLineIndexFinset_iff (p : ℕ) [NeZero p] (s : ℕ) (h : VilenkinGroup p) :
    h ∈ halfLineIndexFinset p s ↔
      ∃ a : Fin s → ZMod p, ∑ i : Fin s, (a i).val • basicElem p (-(i.1 : ℤ) - 1) = h := by
  simp [halfLineIndexFinset]

/-- The set $H_0$ is the union $\bigcup_{s \in \mathbb{N}} H_0^{(s)}$. -/
theorem halfLineIndexSet_eq_iUnion_halfLineIndexFinset (p : ℕ) [NeZero p] :
    halfLineIndexSet p = ⋃ s : ℕ, (halfLineIndexFinset p s : Set (VilenkinGroup p)) := by
  rw [halfLineIndexSet_eq_setOf_exists_sum p (NeZero.pos p)]
  ext h
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, mem_halfLineIndexFinset_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨s, a, ha, rfl⟩
    refine ⟨s, fun i ↦ (a i : ZMod p), Finset.sum_congr rfl fun i _ ↦ ?_⟩
    rw [ZMod.val_natCast_of_lt (ha i)]
  · rintro ⟨s, a, rfl⟩
    exact ⟨s, fun i ↦ (a i).val, fun i ↦ ZMod.val_lt (a i), rfl⟩

private lemma monnaMap_halfLineSum (p : ℕ) [NeZero p] (s : ℕ) (a : Fin s → ZMod p) :
    monnaMap p (∑ i : Fin s, (a i).val • basicElem p (-(i.1 : ℤ) - 1)) =
      ((∑ i : Fin s, (a i).val * p ^ i.1 : ℕ) : ℝ) := by
  let h : VilenkinGroup p := ∑ i : Fin s, (a i).val • basicElem p (-(i.1 : ℤ) - 1)
  let ev (k : ℤ) : VilenkinGroup p →+ ZMod p :=
    RestrictedProduct.evalAddMonoidHom (fun _ : ℤ ↦ ZMod p) k
  have hcoord : ∀ i : Fin s, h (-(i.1 : ℤ) - 1) = a i := fun i ↦ by
    change ev (-(i.1 : ℤ) - 1) (∑ j : Fin s, (a j).val • basicElem p (-(j.1 : ℤ) - 1)) = a i
    rw [map_sum (ev (-(i.1 : ℤ) - 1))]
    rw [Finset.sum_eq_single i]
    · change (a i).val • basicElem p (-(i.1 : ℤ) - 1) (-(i.1 : ℤ) - 1) = a i
      simp
    · intro j _ hji
      refine nsmul_basicElem_apply_of_ne p _ fun hkj ↦ hji (Fin.ext ?_)
      have hi0 : (0 : ℤ) ≤ i.1 := Nat.cast_nonneg _
      have hj0 : (0 : ℤ) ≤ j.1 := Nat.cast_nonneg _
      omega
    · intro hi_not
      exact absurd (Finset.mem_univ i) hi_not
  have hsupp : ∀ n ∉ (Finset.univ.image fun i : Fin s ↦ -(i.1 : ℤ) - 1),
      ((h n).val : ℝ) * (p : ℝ) ^ (-n - 1) = 0 := by
    intro n hn
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hn
    have hn0 : h n = 0 := by
      change ev n (∑ i : Fin s, (a i).val • basicElem p (-(i.1 : ℤ) - 1)) = 0
      rw [map_sum (ev n)]
      exact Finset.sum_eq_zero fun i _ ↦ nsmul_basicElem_apply_of_ne p _ (fun h ↦ hn i h.symm)
    simp [hn0]
  rw [monnaMap_def, tsum_eq_sum hsupp, Finset.sum_image]
  · rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hexp : -(-(i.1 : ℤ) - 1) - 1 = (i.1 : ℤ) := by ring
    rw [hcoord i, hexp, zpow_natCast, Nat.cast_mul, Nat.cast_pow]
  · intro i _ j _ hij
    have heq : (i.1 : ℤ) = (j.1 : ℤ) := by linarith
    exact Fin.ext (Int.ofNat.inj heq)

private lemma base_p_sum_lt (p : ℕ) [NeZero p] :
    ∀ (s : ℕ) (a : Fin s → ZMod p), ∑ i : Fin s, (a i).val * p ^ i.1 < p ^ s
  | 0, _ => by simp
  | s + 1, a => by
    rw [Fin.sum_univ_castSucc]
    have hih := base_p_sum_lt p s (fun i ↦ a i.castSucc)
    have hlast : (a (Fin.last s)).val + 1 ≤ p := ZMod.val_lt _
    have hmul : (a (Fin.last s)).val * p ^ s + p ^ s ≤ p * p ^ s := by
      have := Nat.mul_le_mul_right (p ^ s) hlast
      linarith
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ']
    omega

private lemma exists_base_p_digits (p : ℕ) [NeZero p] :
    ∀ (s m : ℕ), m < p ^ s →
      ∃ a : Fin s → ZMod p, ∑ i : Fin s, (a i).val * p ^ i.1 = m
  | 0, m, hm => by
    simp only [pow_zero, Nat.lt_one_iff] at hm
    subst hm
    exact ⟨Fin.elim0, by simp⟩
  | s + 1, m, hm => by
    have hp_pos : 0 < p := NeZero.pos p
    have hm_div : m / p < p ^ s := by
      rw [pow_succ'] at hm
      exact (Nat.div_lt_iff_lt_mul hp_pos).mpr (by rwa [mul_comm])
    obtain ⟨b, hb⟩ := exists_base_p_digits p s (m / p) hm_div
    let a : Fin (s + 1) → ZMod p := Fin.cons ((m % p : ℕ) : ZMod p) b
    refine ⟨a, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [a, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
      ZMod.val_natCast_of_lt (Nat.mod_lt m hp_pos)]
    have hpow : ∑ i : Fin s, (b i).val * p ^ (i.1 + 1) =
        p * ∑ i : Fin s, (b i).val * p ^ i.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ']
      ring
    rw [hpow, hb]
    exact Nat.mod_add_div m p

/-- The Monna image of `halfLineIndexFinset p s` is `{0, 1, ..., p ^ s - 1}` cast to `ℝ`. -/
theorem monnaMap_image_halfLineIndexFinset (p : ℕ) [NeZero p] (s : ℕ) :
    monnaMap p '' (halfLineIndexFinset p s : Set (VilenkinGroup p)) =
      Nat.cast '' Set.Icc 0 (p ^ s - 1) := by
  have hp_pos : 0 < p ^ s := pow_pos (NeZero.pos p) s
  ext r
  simp only [Set.mem_image, Finset.mem_coe, mem_halfLineIndexFinset_iff, Set.mem_Icc, zero_le,
    true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨h, ⟨a, rfl⟩, rfl⟩
    refine ⟨∑ i : Fin s, (a i).val * p ^ i.1, ?_, (monnaMap_halfLineSum p s a).symm⟩
    have := base_p_sum_lt p s a
    omega
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨a, ha⟩ := exists_base_p_digits p s m (by omega)
    refine ⟨∑ i : Fin s, (a i).val • basicElem p (-(i.1 : ℤ) - 1), ⟨a, rfl⟩, ?_⟩
    rw [monnaMap_halfLineSum, ha]

/-- For `1 < p`, the Monna image of `halfLineIndexSet p` is `Set.range (Nat.cast : ℕ → ℝ)`. -/
theorem monnaMap_image_halfLineIndexSet (p : ℕ) (hp : 1 < p) :
    monnaMap p '' halfLineIndexSet p = Set.range Nat.cast := by
  have : NeZero p := ⟨by omega⟩
  ext r
  simp only [Set.mem_image, halfLineIndexSet_eq_iUnion_halfLineIndexFinset, Set.mem_iUnion,
    Finset.mem_coe, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨h, ⟨s, hs⟩, rfl⟩
    have hmem : monnaMap p h ∈ monnaMap p '' (halfLineIndexFinset p s : Set (VilenkinGroup p)) :=
      Set.mem_image_of_mem _ hs
    rw [monnaMap_image_halfLineIndexFinset] at hmem
    obtain ⟨m, -, hm⟩ := hmem
    exact ⟨m, hm⟩
  · rintro ⟨m, rfl⟩
    have hm_lt : m < p ^ m := Nat.lt_pow_self hp
    have hmem : (m : ℝ) ∈ Nat.cast '' Set.Icc 0 (p ^ m - 1) :=
      ⟨m, ⟨Nat.zero_le m, by omega⟩, rfl⟩
    rw [← monnaMap_image_halfLineIndexFinset p m] at hmem
    obtain ⟨h, hh, hmr⟩ := hmem
    exact ⟨h, ⟨m, hh⟩, hmr⟩

/-! ### Dilation Operator -/

/-- The dilation automorphism $\mathcal{A} : G \simeqₜ+ G$, shifting coordinates by
$k \mapsto k + 1$. -/
noncomputable def dilate (p : ℕ) : VilenkinGroup p ≃ₜ+ VilenkinGroup p where
  toHomeomorph := shiftHomeomorph p 1
  map_add' _ _ := by
    ext k
    rfl

/-- Forward evaluation of `dilate p`. -/
@[simp]
theorem dilate_apply (p : ℕ) (x : VilenkinGroup p) (k : ℤ) :
    dilate p x k = x (k + 1) :=
  rfl

/-- Inverse evaluation of `dilate p`. -/
@[simp]
theorem dilate_symm_apply (p : ℕ) (x : VilenkinGroup p) (k : ℤ) :
    (dilate p).symm x k = x (k - 1) :=
  rfl

/-- Dilation shifts each basic element downward:
`dilate p (basicElem p n) = basicElem p (n - 1)`. -/
theorem dilate_basicElem (p : ℕ) (n : ℤ) :
    dilate p (basicElem p n) = basicElem p (n - 1) := by
  ext k
  rcases eq_or_ne k (n - 1) with rfl | hkn
  · simp [sub_add_cancel]
  · have hk1 : k + 1 ≠ n := fun h ↦ hkn (eq_sub_of_add_eq h)
    simp [hkn, hk1]

/-- Inverse dilation shifts each basic element upward:
`(dilate p).symm (basicElem p n) = basicElem p (n + 1)`. -/
theorem dilate_symm_basicElem (p : ℕ) (n : ℤ) :
    (dilate p).symm (basicElem p n) = basicElem p (n + 1) := by
  ext k
  rcases eq_or_ne k (n + 1) with rfl | hkn
  · simp [add_sub_cancel_right]
  · have hk1 : k - 1 ≠ n := fun h ↦ hkn (eq_add_of_sub_eq h)
    simp [hkn, hk1]

/-- Dilation maps `filtrationSubgroup p n` onto `filtrationSubgroup p (n - 1)`. -/
theorem image_dilate_filtrationSubgroup (p : ℕ) (n : ℤ) :
    dilate p '' (filtrationSubgroup p n : Set (VilenkinGroup p)) =
      filtrationSubgroup p (n - 1) := by
  ext y
  simp only [Set.mem_image, SetLike.mem_coe, mem_filtrationSubgroup_iff]
  refine ⟨?_, fun hy ↦ ⟨(dilate p).symm y, fun k hk ↦ hy (k - 1) (by linarith), ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩ k hk
    exact hx (k + 1) (by linarith)
  · exact (dilate p).apply_symm_apply y

/-- Inverse dilation maps `filtrationSubgroup p n` onto `filtrationSubgroup p (n + 1)`. -/
theorem image_dilate_symm_filtrationSubgroup (p : ℕ) (n : ℤ) :
    (dilate p).symm '' (filtrationSubgroup p n : Set (VilenkinGroup p)) =
      filtrationSubgroup p (n + 1) := by
  ext y
  simp only [Set.mem_image, SetLike.mem_coe, mem_filtrationSubgroup_iff]
  refine ⟨?_, fun hy ↦ ⟨dilate p y, fun k hk ↦ hy (k + 1) (by linarith), ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩ k hk
    exact hx (k - 1) (by linarith)
  · exact (dilate p).symm_apply_apply y

end Papers.arxiv_2608_16516
