module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Chen, Kang-Yu Wang, Yi-ning Wang,
   "Two-colored generalized Frobenius partitions and minimal-excludant sums over bipartitions",
   arXiv:2606.19696, https://arxiv.org/abs/2606.19696. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.FrobeniusSymbol
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Rat.Cast.Order

/-!
# Definitions for Colored Generalized Frobenius Partitions and Bipartition Minimal Excludants

This module formalizes Section 2 of *Two-colored generalized Frobenius partitions and
minimal-excludant sums over bipartitions* (`arXiv:2606.19696`):

- `(k, a)`-colored generalized Frobenius partitions (`ColoredFrobeniusPartition`), their counting
  functions `cpsi` ($c\psi_{k,a}(n)$) and `cphi` ($c\phi_k(n)$), and formal generating series
  `CPsi` ($C\Psi_{k,a}(q)$) and `CPhi` ($C\Phi_k(q)$), together with the canonical equivalence
  between strictly decreasing colored rows and finite sets of colored non-negative integers.
- Integer-indexed partition and bipartition counts `pInt` ($p(m)$ with $p(m)=0$ for $m<0$) and
  `p2Int` ($p_2(m)$ with $p_2(m)=0$ for $m<0$), bipartitions `Bipartition`, minimal excludant
  sums `sigmaMex` ($\sigma\mathrm{mex}(n)$) and `sigmaMex2` ($\sigma\mathrm{mex}_2(n)$),
  bipartition minimal excludant `mex2` ($\mathrm{mex}_2(\pi)$), and the equal-mex count `E2`
  ($E_2(n)$).

## Main declarations
- `ColoredFrobeniusPartition`, `ColoredFrobeniusPartition.equivFinsetPair`,
  `ColoredFrobeniusPartition.instFintype`
- `cpsi`, `CPsi`, `cphi`, `CPhi`
- `pInt`, `sigmaMex`, `Bipartition`, `p2`, `p2Int`, `mex2`, `sigmaMex2`, `E2`

## Source correspondence
Compiled source: `cpsi2_mex2_paper_revised_v14.tex`
(`arXiv:2606.19696`).
- `\label{def:kaF}`: `ColoredFrobeniusPartition`, `cpsi`, `CPsi`, `cphi`, `CPhi`.
- `\label{def.equal.mex2}`: `E2`, together with Section 2.2 definitions `pInt`, `sigmaMex`,
  `Bipartition`, `p2`, `p2Int`, `mex2`, `sigmaMex2`.

## Formalization Notes
None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2606_19696

/-! ### Section 2.1: `(k, a)`-colored generalized Frobenius partitions -/

/-- A `(k, a)`-colored generalized Frobenius partition of weight `n`: a two-rowed array of colored
non-negative integers `(value, color)` in `ℕ ×ₗ Fin k`, with each row strictly decreasing in the
lexicographic order (usual order on `ℕ` and `0 < 1 < ... < k - 1` on colors), row lengths
satisfying `r - s = a - k / 2`, and weight `r + ∑ aᵢ + ∑ bⱼ = n` (ignoring colors). -/
@[ext]
structure ColoredFrobeniusPartition (k : ℕ) (a : ℚ) (n : ℕ) where
  /-- Top row of colored non-negative integers, strictly decreasing lexicographically. -/
  top : List (ℕ ×ₗ Fin k)
  /-- Bottom row of colored non-negative integers, strictly decreasing lexicographically. -/
  bot : List (ℕ ×ₗ Fin k)
  /-- The top row is strictly decreasing with respect to the lexicographic order. -/
  top_sorted : top.Pairwise (· > ·)
  /-- The bottom row is strictly decreasing with respect to the lexicographic order. -/
  bot_sorted : bot.Pairwise (· > ·)
  /-- Prescribed row-length difference `r - s = a - k / 2`. -/
  length_diff : (top.length : ℚ) - (bot.length : ℚ) = a - (k : ℚ) / 2
  /-- Total weight `r + ∑ aᵢ + ∑ bⱼ = n`, ignoring colors. -/
  weight_eq : top.length + (top.map (fun x ↦ (ofLex x).1)).sum +
      (bot.map (fun x ↦ (ofLex x).1)).sum = n
deriving DecidableEq

/-- Sort a finite set of colored non-negative integers into a strictly decreasing list under the
lexicographic order on `ℕ ×ₗ Fin k`. -/
def sortColoredDesc {k : ℕ} (S : Finset (ℕ × Fin k)) : List (ℕ ×ₗ Fin k) :=
  (S.image toLex).sort (· ≥ ·)

/-- Definitional expansion of `sortColoredDesc`. -/
theorem sortColoredDesc_def {k : ℕ} (S : Finset (ℕ × Fin k)) :
    sortColoredDesc S = (S.image toLex).sort (· ≥ ·) := by rfl

/-- `sortColoredDesc S` is strictly decreasing in the lexicographic order. -/
theorem pairwise_gt_sortColoredDesc {k : ℕ} (S : Finset (ℕ × Fin k)) :
    (sortColoredDesc S).Pairwise (· > ·) := by
  rw [sortColoredDesc_def]
  have hge : ((S.image toLex).sort (· ≥ ·)).Pairwise (· ≥ ·) :=
    Finset.pairwise_sort (S.image toLex) (· ≥ ·)
  have hnd : ((S.image toLex).sort (· ≥ ·)).Pairwise (· ≠ ·) :=
    List.nodup_iff_pairwise_ne.mp (Finset.sort_nodup (S.image toLex) (· ≥ ·))
  exact (hge.and hnd).imp fun h ↦ lt_of_le_of_ne h.1 h.2.symm

/-- Membership characterization for `sortColoredDesc S`. -/
@[simp]
theorem mem_sortColoredDesc {k : ℕ} (S : Finset (ℕ × Fin k)) (x : ℕ ×ₗ Fin k) :
    x ∈ sortColoredDesc S ↔ ofLex x ∈ S := by
  rw [sortColoredDesc_def, Finset.mem_sort, Finset.mem_image]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ hy, fun hx ↦ ⟨ofLex x, hx, rfl⟩⟩

/-- The length of `sortColoredDesc S` equals `S.card`. -/
@[simp]
theorem length_sortColoredDesc {k : ℕ} (S : Finset (ℕ × Fin k)) :
    (sortColoredDesc S).length = S.card := by
  rw [sortColoredDesc_def, Finset.length_sort, Finset.card_image_of_injective _ toLex.injective]

/-- Summing numerical values along `sortColoredDesc S` equals `∑ x ∈ S, x.1`. -/
@[simp]
theorem sum_fst_sortColoredDesc {k : ℕ} (S : Finset (ℕ × Fin k)) :
    ((sortColoredDesc S).map (fun x ↦ (ofLex x).1)).sum = ∑ x ∈ S, x.1 := by
  rw [sortColoredDesc_def, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq,
    Finset.image_val_of_injOn toLex.injective.injOn, Multiset.map_map]
  rfl

/-- Recovering the underlying finite set from `sortColoredDesc S`. -/
@[simp]
theorem toFinset_map_ofLex_sortColoredDesc {k : ℕ} (S : Finset (ℕ × Fin k)) :
    ((sortColoredDesc S).map ofLex).toFinset = S := by
  ext x
  simp only [List.mem_toFinset, List.mem_map, mem_sortColoredDesc]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨toLex x, hx, rfl⟩⟩

private theorem list_eq_of_pairwise_gt_of_mem_iff {α : Type*} [LinearOrder α]
    {L₁ L₂ : List α} (h₁ : L₁.Pairwise (· > ·)) (h₂ : L₂.Pairwise (· > ·))
    (hmem : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : L₁ = L₂ := by
  have hnd₁ : L₁.Nodup := List.nodup_iff_pairwise_ne.mpr (h₁.imp fun h ↦ ne_of_gt h)
  have hnd₂ : L₂.Nodup := List.nodup_iff_pairwise_ne.mpr (h₂.imp fun h ↦ ne_of_gt h)
  have hperm : L₁.Perm L₂ := (List.perm_ext_iff_of_nodup hnd₁ hnd₂).mpr hmem
  exact hperm.eq_of_pairwise (fun _ _ _ _ hlt hgt ↦ (lt_asymm hlt hgt).elim) h₁ h₂

/-- Sorting the finite set extracted from a strictly decreasing list recovers the original list. -/
theorem sortColoredDesc_toFinset_map_ofLex {k : ℕ} {L : List (ℕ ×ₗ Fin k)}
    (hL : L.Pairwise (· > ·)) :
    sortColoredDesc (L.map ofLex).toFinset = L := by
  refine list_eq_of_pairwise_gt_of_mem_iff (pairwise_gt_sortColoredDesc _) hL fun x ↦ ?_
  rw [mem_sortColoredDesc, List.mem_toFinset, List.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [← ofLex.injective hyx], fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- The finite set of colored entries in the top row of a colored Frobenius partition. -/
def ColoredFrobeniusPartition.topFinset {k : ℕ} {a : ℚ} {n : ℕ}
    (P : ColoredFrobeniusPartition k a n) : Finset (ℕ × Fin k) :=
  (P.top.map ofLex).toFinset

/-- Definitional expansion of `ColoredFrobeniusPartition.topFinset`. -/
theorem ColoredFrobeniusPartition.topFinset_def {k : ℕ} {a : ℚ} {n : ℕ}
    (P : ColoredFrobeniusPartition k a n) :
    P.topFinset = (P.top.map ofLex).toFinset := by rfl

/-- The finite set of colored entries in the bottom row of a colored Frobenius partition. -/
def ColoredFrobeniusPartition.botFinset {k : ℕ} {a : ℚ} {n : ℕ}
    (P : ColoredFrobeniusPartition k a n) : Finset (ℕ × Fin k) :=
  (P.bot.map ofLex).toFinset

/-- Definitional expansion of `ColoredFrobeniusPartition.botFinset`. -/
theorem ColoredFrobeniusPartition.botFinset_def {k : ℕ} {a : ℚ} {n : ℕ}
    (P : ColoredFrobeniusPartition k a n) :
    P.botFinset = (P.bot.map ofLex).toFinset := by rfl

@[simp]
theorem ColoredFrobeniusPartition.sortColoredDesc_topFinset {k : ℕ} {a : ℚ} {n : ℕ}
    (P : ColoredFrobeniusPartition k a n) :
    sortColoredDesc P.topFinset = P.top :=
  sortColoredDesc_toFinset_map_ofLex P.top_sorted

@[simp]
theorem ColoredFrobeniusPartition.sortColoredDesc_botFinset {k : ℕ} {a : ℚ} {n : ℕ}
    (P : ColoredFrobeniusPartition k a n) :
    sortColoredDesc P.botFinset = P.bot :=
  sortColoredDesc_toFinset_map_ofLex P.bot_sorted

@[simp]
theorem ColoredFrobeniusPartition.card_topFinset {k : ℕ} {a : ℚ} {n : ℕ}
    (P : ColoredFrobeniusPartition k a n) :
    P.topFinset.card = P.top.length := by
  rw [← length_sortColoredDesc, P.sortColoredDesc_topFinset]

@[simp]
theorem ColoredFrobeniusPartition.card_botFinset {k : ℕ} {a : ℚ} {n : ℕ}
    (P : ColoredFrobeniusPartition k a n) :
    P.botFinset.card = P.bot.length := by
  rw [← length_sortColoredDesc, P.sortColoredDesc_botFinset]

/-- Sum of numerical values in `topFinset` equals the list sum of numerical values in `top`. -/
theorem ColoredFrobeniusPartition.sum_topFinset {k : ℕ} {a : ℚ} {n : ℕ}
    (P : ColoredFrobeniusPartition k a n) :
    ∑ x ∈ P.topFinset, x.1 = (P.top.map (fun x ↦ (ofLex x).1)).sum := by
  rw [← sum_fst_sortColoredDesc, P.sortColoredDesc_topFinset]

/-- Sum of numerical values in `botFinset` equals the list sum of numerical values in `bot`. -/
theorem ColoredFrobeniusPartition.sum_botFinset {k : ℕ} {a : ℚ} {n : ℕ}
    (P : ColoredFrobeniusPartition k a n) :
    ∑ y ∈ P.botFinset, y.1 = (P.bot.map (fun x ↦ (ofLex x).1)).sum := by
  rw [← sum_fst_sortColoredDesc, P.sortColoredDesc_botFinset]

/-- Canonical equivalence between `(k, a)`-colored Frobenius partitions of weight `n` and pairs of
finite sets of colored non-negative integers with matching length difference and weight. -/
def ColoredFrobeniusPartition.equivFinsetPair (k : ℕ) (a : ℚ) (n : ℕ) :
    ColoredFrobeniusPartition k a n ≃
      {p : Finset (ℕ × Fin k) × Finset (ℕ × Fin k) //
        (p.1.card : ℚ) - (p.2.card : ℚ) = a - (k : ℚ) / 2 ∧
        p.1.card + (∑ x ∈ p.1, x.1) + ∑ y ∈ p.2, y.1 = n} where
  toFun P := ⟨(P.topFinset, P.botFinset),
    by rw [P.card_topFinset, P.card_botFinset]; exact P.length_diff,
    by rw [P.card_topFinset, P.sum_topFinset, P.sum_botFinset]; exact P.weight_eq⟩
  invFun p :=
    { top := sortColoredDesc p.1.1
      bot := sortColoredDesc p.1.2
      top_sorted := pairwise_gt_sortColoredDesc p.1.1
      bot_sorted := pairwise_gt_sortColoredDesc p.1.2
      length_diff := by rw [length_sortColoredDesc, length_sortColoredDesc]; exact p.2.1
      weight_eq := by
        rw [length_sortColoredDesc, sum_fst_sortColoredDesc, sum_fst_sortColoredDesc]
        exact p.2.2 }
  left_inv P := by
    ext1
    · exact P.sortColoredDesc_topFinset
    · exact P.sortColoredDesc_botFinset
  right_inv p := by
    ext1
    exact Prod.ext (toFinset_map_ofLex_sortColoredDesc p.1.1)
      (toFinset_map_ofLex_sortColoredDesc p.1.2)

@[simp]
theorem ColoredFrobeniusPartition.equivFinsetPair_apply (k : ℕ) (a : ℚ) (n : ℕ)
    (P : ColoredFrobeniusPartition k a n) :
    (ColoredFrobeniusPartition.equivFinsetPair k a n P).1 = (P.topFinset, P.botFinset) := by rfl

@[simp]
theorem ColoredFrobeniusPartition.equivFinsetPair_symm_top (k : ℕ) (a : ℚ) (n : ℕ)
    (p : {p : Finset (ℕ × Fin k) × Finset (ℕ × Fin k) //
      (p.1.card : ℚ) - (p.2.card : ℚ) = a - (k : ℚ) / 2 ∧
      p.1.card + (∑ x ∈ p.1, x.1) + ∑ y ∈ p.2, y.1 = n}) :
    ((ColoredFrobeniusPartition.equivFinsetPair k a n).symm p).top = sortColoredDesc p.1.1 := by
  rfl

@[simp]
theorem ColoredFrobeniusPartition.equivFinsetPair_symm_bot (k : ℕ) (a : ℚ) (n : ℕ)
    (p : {p : Finset (ℕ × Fin k) × Finset (ℕ × Fin k) //
      (p.1.card : ℚ) - (p.2.card : ℚ) = a - (k : ℚ) / 2 ∧
      p.1.card + (∑ x ∈ p.1, x.1) + ∑ y ∈ p.2, y.1 = n}) :
    ((ColoredFrobeniusPartition.equivFinsetPair k a n).symm p).bot = sortColoredDesc p.1.2 := by
  rfl

/-- Every `(k, a)`-colored Frobenius partition of weight `n` has all numerical entries at most `n`,
yielding finiteness (`Fintype`). -/
instance ColoredFrobeniusPartition.instFintype (k : ℕ) (a : ℚ) (n : ℕ) :
    Fintype (ColoredFrobeniusPartition k a n) := by
  let box :=
    (Finset.range (n + 1) ×ˢ (Finset.univ : Finset (Fin k))).powerset ×ˢ
      (Finset.range (n + 1) ×ˢ (Finset.univ : Finset (Fin k))).powerset
  let S := box.filter fun p ↦
    (p.1.card : ℚ) - (p.2.card : ℚ) = a - (k : ℚ) / 2 ∧
    p.1.card + (∑ x ∈ p.1, x.1) + ∑ y ∈ p.2, y.1 = n
  refine Fintype.ofEquiv (S : Type)
    (Equiv.trans ?_ (ColoredFrobeniusPartition.equivFinsetPair k a n).symm)
  exact
    { toFun := fun ⟨p, hp⟩ ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩
      invFun := fun ⟨p, hp⟩ ↦ ⟨p, Finset.mem_filter.mpr ⟨by
        simp only [box, Finset.mem_product, Finset.mem_powerset]
        refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
        · have hxle : x.1 ≤ ∑ z ∈ p.1, z.1 :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_univ _⟩
        · have hyle : y.1 ≤ ∑ z ∈ p.2, z.1 :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hy
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_univ _⟩, hp⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- The number `cψ_{k,a}(n)` of `(k, a)`-colored generalized Frobenius partitions of weight `n`. -/
def cpsi (k : ℕ) (a : ℚ) (n : ℕ) : ℕ :=
  Fintype.card (ColoredFrobeniusPartition k a n)

/-- Definitional expansion of `cpsi`. -/
theorem cpsi_def (k : ℕ) (a : ℚ) (n : ℕ) :
    cpsi k a n = Fintype.card (ColoredFrobeniusPartition k a n) := by rfl

/-- Formal generating series `CΨ_{k,a}(q) = ∑_{n ≥ 0} cψ_{k,a}(n) q^n` over any semiring `R`. -/
noncomputable def CPsi (R : Type*) [Semiring R] (k : ℕ) (a : ℚ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (cpsi k a n : R)

/-- Definitional expansion of `CPsi`. -/
theorem CPsi_def (R : Type*) [Semiring R] (k : ℕ) (a : ℚ) :
    CPsi R k a = PowerSeries.mk fun n ↦ (cpsi k a n : R) := by rfl

/-- The `n`-th coefficient of `CPsi R k a` is `cpsi k a n`. -/
@[simp]
theorem coeff_CPsi (R : Type*) [Semiring R] (k : ℕ) (a : ℚ) (n : ℕ) :
    PowerSeries.coeff n (CPsi R k a) = (cpsi k a n : R) := by
  rw [CPsi_def, PowerSeries.coeff_mk]

/-- Andrews's `k`-colored generalized Frobenius partition count `cφ_k(n) = cψ_{k, k/2}(n)`
counting equal-row-length `k`-colored Frobenius partitions of weight `n`. -/
def cphi (k n : ℕ) : ℕ :=
  cpsi k ((k : ℚ) / 2) n

/-- Definitional expansion of `cphi`. -/
theorem cphi_def (k n : ℕ) : cphi k n = cpsi k ((k : ℚ) / 2) n := by rfl

/-- Formal generating series `CΦ_k(q) = ∑_{n ≥ 0} cφ_k(n) q^n` over any semiring `R`. -/
noncomputable def CPhi (R : Type*) [Semiring R] (k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (cphi k n : R)

/-- Definitional expansion of `CPhi`. -/
theorem CPhi_def (R : Type*) [Semiring R] (k : ℕ) :
    CPhi R k = PowerSeries.mk fun n ↦ (cphi k n : R) := by rfl

/-- The `n`-th coefficient of `CPhi R k` is `cphi k n`. -/
@[simp]
theorem coeff_CPhi (R : Type*) [Semiring R] (k n : ℕ) :
    PowerSeries.coeff n (CPhi R k) = (cphi k n : R) := by
  rw [CPhi_def, PowerSeries.coeff_mk]

/-- When `a = k / 2`, a `(k, a)`-colored Frobenius partition has equal row lengths `r = s`. -/
theorem ColoredFrobeniusPartition.top_length_eq_bot_length_of_half {k n : ℕ}
    (P : ColoredFrobeniusPartition k ((k : ℚ) / 2) n) :
    P.top.length = P.bot.length := by
  have h := P.length_diff
  rw [sub_self] at h
  exact_mod_cast sub_eq_zero.mp h

/-- A `(2, 0)`-colored Frobenius partition satisfies `r - s = -1`, i.e.,
`top.length + 1 = bot.length`. -/
theorem ColoredFrobeniusPartition.length_eq_of_two_zero {n : ℕ}
    (P : ColoredFrobeniusPartition 2 0 n) :
    P.top.length + 1 = P.bot.length := by
  have h := P.length_diff
  have hq : (P.top.length : ℚ) + 1 = (P.bot.length : ℚ) := by linarith
  exact_mod_cast hq

/-- A `(2, 1)`-colored Frobenius partition has equal row lengths `top.length = bot.length`. -/
theorem ColoredFrobeniusPartition.length_eq_of_two_one {n : ℕ}
    (P : ColoredFrobeniusPartition 2 1 n) :
    P.top.length = P.bot.length := by
  have h := P.length_diff
  have hq : (P.top.length : ℚ) = (P.bot.length : ℚ) := by linarith
  exact_mod_cast hq

/-- The `(2, 1)`-colored Frobenius partition count agrees with `cphi 2`. -/
theorem cpsi_two_one_eq_cphi_two (n : ℕ) : cpsi 2 1 n = cphi 2 n := by
  rw [cphi_def]; norm_num

/-! ### Section 2.2: Partition and bipartition minimal excludants -/

/-- Integer-indexed partition count `p(m)` with the convention `p(m) = 0` for `m < 0`. -/
def pInt (m : ℤ) : ℕ :=
  if 0 ≤ m then Fintype.card m.toNat.Partition else 0

/-- Definitional expansion of `pInt`. -/
theorem pInt_def (m : ℤ) :
    pInt m = if 0 ≤ m then Fintype.card m.toNat.Partition else 0 := by rfl

/-- On non-negative integers `n : ℕ`, `pInt n` equals the ordinary partition count `p(n)`. -/
@[simp]
theorem pInt_ofNat (n : ℕ) : pInt (n : ℤ) = Fintype.card n.Partition := by
  simp [pInt_def]

/-- For negative integers `m < 0`, `pInt m = 0`. -/
@[simp]
theorem pInt_of_neg {m : ℤ} (hm : m < 0) : pInt m = 0 := by
  simp [pInt_def, not_le.mpr hm]

/-- On non-negative `m : ℤ`, `pInt m = Fintype.card m.toNat.Partition`. -/
theorem pInt_of_nonneg {m : ℤ} (hm : 0 ≤ m) : pInt m = Fintype.card m.toNat.Partition := by
  simp [pInt_def, hm]

/-- Andrews--Newman minimal-excludant sum `σmex(n) = ∑_{λ ⊢ n} mex(λ)`. -/
noncomputable def sigmaMex (n : ℕ) : ℕ :=
  ∑ lam : n.Partition, lam.mex

/-- Definitional expansion of `sigmaMex`. -/
theorem sigmaMex_def (n : ℕ) : sigmaMex n = ∑ lam : n.Partition, lam.mex := by rfl

/-- A bipartition of `n`: an ordered pair `(π₁, π₂)` of integer partitions with `|π₁| + |π₂| = n`,
represented identically to `TauCeti.SymmetricFunction.Bipartition`. -/
abbrev Bipartition (n : ℕ) := Σ k : Fin (n + 1), k.1.Partition × (n - k.1).Partition

/-- The number `p_2(n)` of bipartitions of `n`. -/
def p2 (n : ℕ) : ℕ :=
  Fintype.card (Bipartition n)

/-- Definitional expansion of `p2`. -/
theorem p2_def (n : ℕ) : p2 n = Fintype.card (Bipartition n) := by rfl

/-- Explicit convolution formula `p_2(n) = ∑_{k=0}^n p(k) p(n - k)`. -/
theorem p2_eq_sum_card_partition (n : ℕ) :
    p2 n = ∑ k : Fin (n + 1), Fintype.card k.1.Partition * Fintype.card (n - k.1).Partition := by
  rw [p2_def, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ Fintype.card_prod _ _

/-- Integer-indexed bipartition count `p_2(m)` with the convention `p_2(m) = 0` for `m < 0`. -/
def p2Int (m : ℤ) : ℕ :=
  if 0 ≤ m then p2 m.toNat else 0

/-- Definitional expansion of `p2Int`. -/
theorem p2Int_def (m : ℤ) : p2Int m = if 0 ≤ m then p2 m.toNat else 0 := by rfl

/-- On non-negative integers `n : ℕ`, `p2Int n` equals `p2 n`. -/
@[simp]
theorem p2Int_ofNat (n : ℕ) : p2Int (n : ℤ) = p2 n := by
  simp [p2Int_def]

/-- For negative integers `m < 0`, `p2Int m = 0`. -/
@[simp]
theorem p2Int_of_neg {m : ℤ} (hm : m < 0) : p2Int m = 0 := by
  simp [p2Int_def, not_le.mpr hm]

/-- On non-negative `m : ℤ`, `p2Int m = p2 m.toNat`. -/
theorem p2Int_of_nonneg {m : ℤ} (hm : 0 ≤ m) : p2Int m = p2 m.toNat := by
  simp [p2Int_def, hm]

/-- Lin--Liu minimal excludant `mex_2(π) = min {mex(π₁), mex(π₂)}` of a bipartition `π`. -/
noncomputable def mex2 {n : ℕ} (π : Bipartition n) : ℕ :=
  min π.2.1.mex π.2.2.mex

/-- Definitional expansion of `mex2`. -/
theorem mex2_def {n : ℕ} (π : Bipartition n) :
    mex2 π = min π.2.1.mex π.2.2.mex := by rfl

/-- Every bipartition has strictly positive minimal excludant `1 ≤ mex_2(π)`. -/
theorem mex2_pos {n : ℕ} (π : Bipartition n) : 0 < mex2 π := by
  rw [mex2_def, lt_min_iff]
  exact ⟨YoungDiagram.mex_pos _, YoungDiagram.mex_pos _⟩

/-- Lin--Liu minimal-excludant sum `σmex_2(n) = ∑_{π ⊢₂ n} mex_2(π)`. -/
noncomputable def sigmaMex2 (n : ℕ) : ℕ :=
  ∑ π : Bipartition n, mex2 π

/-- Definitional expansion of `sigmaMex2`. -/
theorem sigmaMex2_def (n : ℕ) : sigmaMex2 n = ∑ π : Bipartition n, mex2 π := by rfl

/-- The equal-mex bipartition count `E_2(n) = #{π = (π₁, π₂) ⊢₂ n : mex(π₁) = mex(π₂)}`. -/
noncomputable def E2 (n : ℕ) : ℕ :=
  (Finset.univ.filter fun π : Bipartition n ↦ π.2.1.mex = π.2.2.mex).card

/-- Definitional expansion of `E2`. -/
theorem E2_def (n : ℕ) :
    E2 n = (Finset.univ.filter fun π : Bipartition n ↦ π.2.1.mex = π.2.2.mex).card := by rfl

/-- Since `mex_2(π) ≥ 1` for every bipartition `π`, we have `E_2(n) ≤ p_2(n) ≤ σmex_2(n)`. -/
theorem E2_le_p2 (n : ℕ) : E2 n ≤ p2 n := by
  rw [E2_def, p2_def]
  exact Finset.card_filter_le (Finset.univ : Finset (Bipartition n)) _

/-- `p_2(n) ≤ σmex_2(n)`, since each bipartition contributes at least `1` to `σmex_2(n)`. -/
theorem p2_le_sigmaMex2 (n : ℕ) : p2 n ≤ sigmaMex2 n := by
  rw [p2_def, sigmaMex2_def, ← Finset.card_univ, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun π _ ↦ mex2_pos π

/-- `E_2(n) ≤ σmex_2(n)`, guaranteeing `2 * σmex_2(n) - E_2(n)` has no natural-number underflow. -/
theorem E2_le_sigmaMex2 (n : ℕ) : E2 n ≤ sigmaMex2 n :=
  (E2_le_p2 n).trans (p2_le_sigmaMex2 n)

end Papers.arxiv_2606_19696
