module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Guterman, Shib Sankar Saha,
   "Characterizing uniform hypergraphs via Seidel matrix and Seidel energy", arXiv:2606.17817 (v1),
   https://arxiv.org/abs/2606.17817v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_17817/README.md.
-/

public import Papers.arxiv_2606_17817.Defs

import PaperLib.Combinatorics.WeightedSpectrum.Equitable

/-!
# Extremal Frobenius Norms of Uniform Hypergraph Seidel Matrices

This module formalizes Subsections 3.1 and 3.2 (`DM.tex` lines 202–359) of *Characterizing uniform
hypergraphs via Seidel matrix and Seidel energy* by Alexander Guterman and Shib Sankar Saha
(`arXiv:2606.17817v1`, `DM.tex`) under standard Lean axioms.

## Main declarations

- **Frobenius norm co-degree expansion and double-counting identities**:
  `frobenius_norm_sq_seidelMatrix_eq_sum_offDiag`, `frobenius_norm_sq_seidelMatrix_eq`,
  `frobenius_norm_seidelMatrix_eq`, `frobenius_norm_seidelMatrix_eq_sqrt`,
  `sum_codegree_powersetCard_two_eq`, `sum_codegree_lt_eq`, `sum_offDiag_codegree_eq`.
- **Minimum Frobenius norm and linear uniform hypergraphs**:
  `sqrt_card_mul_sub_one_le_frobenius_norm_seidelMatrix`,
  `frobenius_norm_seidelMatrix_eq_sqrt_iff_isLinearUniform`, `isLinearUniform_two`,
  `frobenius_norm_seidelMatrix_two_eq_sqrt`.
- **Complete uniform hypergraph Seidel spectrum and maximum Frobenius norm**:
  `codegree_pair_complete`, `seidelMatrix_complete_eq_smul_onesSubOne`,
  `charpoly_seidelMatrix_complete`, `seidelSpec_complete`, `frobenius_norm_seidelMatrix_complete`,
  `frobenius_norm_seidelMatrix_le_max`, `frobenius_norm_seidelMatrix_le_max_sqrt`,
  `frobenius_norm_seidelMatrix_eq_max_iff`,
  `exists_two_uniform_fin_three_frobenius_eq_max_and_ne_complete`,
  `empty_three_fin_three_frobenius_eq_max_and_ne_complete`.

## Source correspondence

- Lemma 3.1 (`\label{lem:Frob}`, `DM.tex` lines 212–247):
  `frobenius_norm_sq_seidelMatrix_eq_sum_offDiag`, `frobenius_norm_sq_seidelMatrix_eq`,
  `frobenius_norm_seidelMatrix_eq`, `frobenius_norm_seidelMatrix_eq_sqrt`,
  `sum_codegree_powersetCard_two_eq`, `sum_codegree_lt_eq`, `sum_offDiag_codegree_eq`.
- Definition 3.2 (`\label{D:linear}`, `DM.tex` lines 253–255, defined as `IsLinearUniform` in
  `Defs.lean`) & Theorem 3.3 (`\label{lem:lin}`, lines 261–284):
  `sqrt_card_mul_sub_one_le_frobenius_norm_seidelMatrix`,
  `frobenius_norm_seidelMatrix_eq_sqrt_iff_isLinearUniform`.
- Definition 3.4 (`\label{Complete}`, `DM.tex` lines 289–291, `TauCeti.UniformHypergraph.complete`)
  & Lemma 3.5 (`\label{HY1}`, lines 296–299):
  `codegree_pair_complete`, `seidelMatrix_complete_eq_smul_onesSubOne`,
  `charpoly_seidelMatrix_complete`, `seidelSpec_complete`.
- Theorem 3.6 (`\label{lem:frobmax}`, `DM.tex` lines 303–358):
  `isLinearUniform_two`, `frobenius_norm_seidelMatrix_two_eq_sqrt`,
  `frobenius_norm_seidelMatrix_complete`, `frobenius_norm_seidelMatrix_le_max`,
  `frobenius_norm_seidelMatrix_le_max_sqrt`, `frobenius_norm_seidelMatrix_eq_max_iff`,
  `exists_two_uniform_fin_three_frobenius_eq_max_and_ne_complete`,
  `empty_three_fin_three_frobenius_eq_max_and_ne_complete`.

## Formalization Notes

- **Theorem 3.6 (`\label{lem:frobmax}`, `DM.tex` lines 303–329, `arXiv:2606.17817v1`)**: The upper
  bound $\|\mathcal{S}(\mathcal{H})\|_F \le (n(n - 1)(2\binom{n-2}{k-2} - 1)^2)^{1/2}$ and equality
  at $\mathcal{H} = \mathcal{C}_n^k$ hold for all $n > 2$ and $k \ge 2$
  (`frobenius_norm_seidelMatrix_le_max`, `frobenius_norm_seidelMatrix_complete`). However, in the
  boundary regime $\binom{n-2}{k-2} = 1$ ($k = 2$ or $k = n$, Case (i) in `DM.tex` lines 313–328),
  the upper bound equals $\sqrt{n(n - 1)}$ and is also attained by non-complete uniform hypergraphs:
  for $k = 2$, every simple $2$-uniform hypergraph on $n$ vertices has Frobenius norm
  $\sqrt{n(n - 1)}$ (`frobenius_norm_seidelMatrix_two_eq_sqrt`, witnessed on `Fin 3` by the
  connected simple path hypergraph in
  `exists_two_uniform_fin_three_frobenius_eq_max_and_ne_complete`), and for $k = n = 3$, the simple
  edgeless $3$-uniform hypergraph on `Fin 3` also attains $\sqrt{6}$
  (`empty_three_fin_three_frobenius_eq_max_and_ne_complete`). Equality characterizes
  $\mathcal{C}_n^k$ uniquely in the strict Case (ii) regime $\binom{n-2}{k-2} > 1$, i.e.,
  $2 < k < n$ (`frobenius_norm_seidelMatrix_eq_max_iff`).
-/

public section

namespace Papers.arxiv_2606_17817

open Finset TauCeti
open scoped Matrix Polynomial ENNReal Matrix.Norms.Frobenius Hypergraph

/-! ### 1. Minimum Frobenius Norm and Linear Uniform Hypergraphs -/

section MinimumFrobeniusNorm

variable {k : ℕ} {V : Type*}

private lemma card_mul_sub_one_nonneg (n : ℕ) : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
  rcases n with _ | n
  · simp
  · simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    positivity

private lemma sum_const_offDiag_univ [Fintype V] (c : ℝ) :
    ∑ _p ∈ (Finset.univ : Finset V).offDiag, c =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * c := by
  classical
  rw [Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card, Finset.card_univ]
  rcases eq_or_ne (Fintype.card V) 0 with h0 | _
  · simp [h0]
  · rw [Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]; ring

/-- Off-diagonal entry expansion of the squared Frobenius norm of the Seidel matrix of a finite
`k`-uniform hypergraph:
$\|\mathcal{S}(\mathcal{H})\|_F^2 = \sum_{i \neq j} (1 - 2 c_{ij})^2$. -/
theorem frobenius_norm_sq_seidelMatrix_eq_sum_offDiag [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) :
    ‖seidelMatrix H ℝ‖ ^ 2 =
      ∑ p ∈ (Finset.univ : Finset V).offDiag, (1 - 2 * (H.codegree {p.1, p.2} : ℝ)) ^ 2 := by
  rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_apply,
    ← Finset.sum_product', ← Finset.sum_subset (s₁ := (Finset.univ : Finset V).offDiag)
      (fun p _ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [seidelMatrix_apply_ne H ℝ (Finset.mem_offDiag.mp hp).2.2, sq]
  · intro p _ hp
    have heq : p.1 = p.2 := by
      by_contra hne
      exact hp (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩)
    rw [heq, seidelMatrix_apply_self, mul_zero]

/-- Exact squared Frobenius norm identity for the Seidel matrix of a finite `k`-uniform hypergraph
in terms of its off-diagonal pair co-degrees:
$\|\mathcal{S}(\mathcal{H})\|_F^2 = n(n - 1) + 4 \sum_{i \neq j} c_{ij}^2 -
4 \sum_{i \neq j} c_{ij}$. -/
theorem frobenius_norm_sq_seidelMatrix_eq [Fintype V] [DecidableEq V] (H : UniformHypergraph k V) :
    ‖seidelMatrix H ℝ‖ ^ 2 =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) +
        4 * ∑ p ∈ (Finset.univ : Finset V).offDiag, (H.codegree {p.1, p.2} : ℝ) ^ 2 -
        4 * ∑ p ∈ (Finset.univ : Finset V).offDiag, (H.codegree {p.1, p.2} : ℝ) := by
  rw [frobenius_norm_sq_seidelMatrix_eq_sum_offDiag H]
  have h1 : ∀ p ∈ (Finset.univ : Finset V).offDiag,
      (1 - 2 * (H.codegree {p.1, p.2} : ℝ)) ^ 2 =
        (1 + 4 * (H.codegree {p.1, p.2} : ℝ) ^ 2) - 4 * (H.codegree {p.1, p.2} : ℝ) :=
    fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_const_offDiag_univ 1, mul_one]

/-- Frobenius norm formula for the Seidel matrix of a finite `k`-uniform hypergraph expressed with
exponent `1 / 2`:
$\|\mathcal{S}(\mathcal{H})\|_F = (n(n - 1) + 4 \sum_{i \neq j} c_{ij}^2 -
4 \sum_{i \neq j} c_{ij})^{1/2}$. -/
theorem frobenius_norm_seidelMatrix_eq [Fintype V] [DecidableEq V] (H : UniformHypergraph k V) :
    ‖seidelMatrix H ℝ‖ =
      ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) +
        4 * ∑ p ∈ (Finset.univ : Finset V).offDiag, (H.codegree {p.1, p.2} : ℝ) ^ 2 -
        4 * ∑ p ∈ (Finset.univ : Finset V).offDiag, (H.codegree {p.1, p.2} : ℝ)) ^
        ((1 : ℝ) / 2) := by
  rw [← frobenius_norm_sq_seidelMatrix_eq H, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]

/-- Square-root formulation of `frobenius_norm_seidelMatrix_eq`. -/
theorem frobenius_norm_seidelMatrix_eq_sqrt [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) :
    ‖seidelMatrix H ℝ‖ =
      Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) +
        4 * ∑ p ∈ (Finset.univ : Finset V).offDiag, (H.codegree {p.1, p.2} : ℝ) ^ 2 -
        4 * ∑ p ∈ (Finset.univ : Finset V).offDiag, (H.codegree {p.1, p.2} : ℝ)) := by
  rw [frobenius_norm_seidelMatrix_eq H, Real.sqrt_eq_rpow]

/-- Unordered-pair co-degree double-counting identity: summing `H.codegree s` over all `2`-element
subsets `s ⊆ V` equals `#H.edges * k.choose 2`. -/
theorem sum_codegree_powersetCard_two_eq [Fintype V] [DecidableEq V] (H : UniformHypergraph k V) :
    ∑ s ∈ (Finset.univ : Finset V).powersetCard 2, H.codegree s = #H.edges * k.choose 2 := by
  have hc : ∀ s : Finset V, H.codegree s = ∑ e ∈ H.edges, if s ⊆ e then 1 else 0 := fun s ↦ by
    rw [UniformHypergraph.codegree_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp_rw [hc]
  rw [Finset.sum_comm]
  have he : ∀ e ∈ H.edges,
      (∑ s ∈ (Finset.univ : Finset V).powersetCard 2, if s ⊆ e then 1 else 0) = k.choose 2 := by
    intro e heH
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    have hfilt : ((Finset.univ : Finset V).powersetCard 2).filter (· ⊆ e) = e.powersetCard 2 := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact and_comm
    rw [hfilt, Finset.card_powersetCard, H.edge_card e heH]
  rw [Finset.sum_congr rfl he, Finset.sum_const, smul_eq_mul]

/-- Strictly ordered pair co-degree double-counting identity: summing `H.codegree {p.1, p.2}` over
all pairs `p.1 < p.2` in a linearly ordered finite vertex type equals `#H.edges * k.choose 2`. -/
theorem sum_codegree_lt_eq [Fintype V] [LinearOrder V] (H : UniformHypergraph k V) :
    ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ p.1 < p.2),
      H.codegree {p.1, p.2} = #H.edges * k.choose 2 := by
  rw [← sum_codegree_powersetCard_two_eq H]
  refine Finset.sum_bij (fun p _ ↦ {p.1, p.2}) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      Finset.card_pair (Finset.mem_filter.mp hp).2.ne⟩
  · intro p₁ hp₁ p₂ hp₂ hEq
    have hlt₁ : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
    have hlt₂ : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
    have hm₁ : p₁.1 ∈ ({p₂.1, p₂.2} : Finset V) := hEq ▸ by simp
    have hm₂ : p₁.2 ∈ ({p₂.1, p₂.2} : Finset V) := hEq ▸ by simp
    rw [Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂
    rcases hm₁ with h1 | h1 <;> rcases hm₂ with h2 | h2
    · rw [h1, h2] at hlt₁; exact absurd hlt₁ (lt_irrefl _)
    · exact Prod.ext h1 h2
    · rw [h1, h2] at hlt₁; exact absurd hlt₁ (lt_asymm hlt₂)
    · rw [h1, h2] at hlt₁; exact absurd hlt₁ (lt_irrefl _)
  · intro s hs
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact ⟨(x, y), Finset.mem_filter.mpr ⟨by simp, hlt⟩, rfl⟩
    · exact ⟨(y, x), Finset.mem_filter.mpr ⟨by simp, hgt⟩, Finset.pair_comm y x⟩

/-- Off-diagonal pair co-degree double-counting identity: summing `H.codegree {p.1, p.2}` over all
ordered distinct pairs `(i, j)` (`i ≠ j`) equals `2 * #H.edges * k.choose 2`. -/
theorem sum_offDiag_codegree_eq [Fintype V] [DecidableEq V] (H : UniformHypergraph k V) :
    ∑ p ∈ (Finset.univ : Finset V).offDiag, H.codegree {p.1, p.2} =
      2 * #H.edges * k.choose 2 := by
  have hmaps : ∀ p ∈ (Finset.univ : Finset V).offDiag,
      ({p.1, p.2} : Finset V) ∈ (Finset.univ : Finset V).powersetCard 2 := fun p hp ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      Finset.card_pair (Finset.mem_offDiag.mp hp).2.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ s ∈ (Finset.univ : Finset V).powersetCard 2,
      (∑ p ∈ (Finset.univ : Finset V).offDiag.filter (fun p ↦ ({p.1, p.2} : Finset V) = s),
        H.codegree {p.1, p.2}) = 2 * H.codegree s := by
    intro s hs
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
    have hset : (Finset.univ : Finset V).offDiag.filter
        (fun p ↦ ({p.1, p.2} : Finset V) = {x, y}) = {(x, y), (y, x)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hab, hpair⟩
        have ha : a ∈ ({x, y} : Finset V) := hpair ▸ by simp
        have hb : b ∈ ({x, y} : Finset V) := hpair ▸ by simp
        rw [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact absurd (ha.trans hb.symm) hab
        · exact Or.inl ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hb⟩
        · exact absurd (ha.trans hb.symm) hab
      · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
        · rw [ha, hb]; exact ⟨hxy, rfl⟩
        · rw [ha, hb]; exact ⟨hxy.symm, Finset.pair_comm y x⟩
    have hne_pair : ((x, y) : V × V) ≠ (y, x) := fun h ↦ hxy (Prod.mk.inj h).1
    rw [hset, Finset.sum_pair hne_pair, Finset.pair_comm y x, two_mul]
  rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum, sum_codegree_powersetCard_two_eq H, mul_assoc]

private lemma codegree_sq_sub_nonneg (c : ℕ) : 0 ≤ (c : ℝ) ^ 2 - (c : ℝ) := by
  rcases c with _ | c
  · simp
  · have hc : (1 : ℝ) ≤ (c + 1 : ℕ) := by exact_mod_cast Nat.succ_pos c
    nlinarith

private lemma codegree_sq_sub_eq_zero_iff (c : ℕ) : (c : ℝ) ^ 2 - (c : ℝ) = 0 ↔ c ≤ 1 := by
  constructor
  · intro h
    by_contra hgt
    have hc : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (show 2 ≤ c by omega)
    nlinarith
  · intro h
    interval_cases c <;> norm_num

/-- **Minimum Frobenius norm of the Seidel matrix**: for every `k`-uniform hypergraph `H` on a
finite vertex type `V`, $\sqrt{n(n - 1)} \le \|\mathcal{S}(\mathcal{H})\|_F$. -/
theorem sqrt_card_mul_sub_one_le_frobenius_norm_seidelMatrix [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) :
    Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) ≤ ‖seidelMatrix H ℝ‖ := by
  rw [frobenius_norm_seidelMatrix_eq_sqrt H]
  refine Real.sqrt_le_sqrt ?_
  have hdiff : 0 ≤ ∑ p ∈ (Finset.univ : Finset V).offDiag,
      ((H.codegree {p.1, p.2} : ℝ) ^ 2 - (H.codegree {p.1, p.2} : ℝ)) :=
    Finset.sum_nonneg fun p _ ↦ codegree_sq_sub_nonneg _
  rw [Finset.sum_sub_distrib] at hdiff
  linarith

/-- **Linear hypergraph characterization of minimum Frobenius norm**: for every `k`-uniform
hypergraph `H` on a finite vertex type `V`, $\|\mathcal{S}(\mathcal{H})\|_F = \sqrt{n(n - 1)}$
if and only if `H` is linear (`IsLinearUniform H`). -/
theorem frobenius_norm_seidelMatrix_eq_sqrt_iff_isLinearUniform [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) :
    ‖seidelMatrix H ℝ‖ = Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) ↔
      IsLinearUniform H := by
  have hsum_nonneg : 0 ≤ ∑ p ∈ (Finset.univ : Finset V).offDiag,
      ((H.codegree {p.1, p.2} : ℝ) ^ 2 - (H.codegree {p.1, p.2} : ℝ)) :=
    Finset.sum_nonneg fun p _ ↦ codegree_sq_sub_nonneg _
  have hrew : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) +
        4 * ∑ p ∈ (Finset.univ : Finset V).offDiag, (H.codegree {p.1, p.2} : ℝ) ^ 2 -
        4 * ∑ p ∈ (Finset.univ : Finset V).offDiag, (H.codegree {p.1, p.2} : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) +
        4 * ∑ p ∈ (Finset.univ : Finset V).offDiag,
          ((H.codegree {p.1, p.2} : ℝ) ^ 2 - (H.codegree {p.1, p.2} : ℝ)) := by
    rw [Finset.sum_sub_distrib]; ring
  have hbase : 0 ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) :=
    card_mul_sub_one_nonneg (Fintype.card V)
  rw [frobenius_norm_seidelMatrix_eq_sqrt H, hrew,
    Real.sqrt_inj (by linarith) hbase, isLinearUniform_iff_codegree_le_one]
  constructor
  · intro hEq i j hij
    have hzero : ∑ p ∈ (Finset.univ : Finset V).offDiag,
        ((H.codegree {p.1, p.2} : ℝ) ^ 2 - (H.codegree {p.1, p.2} : ℝ)) = 0 := by linarith
    have hp := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ codegree_sq_sub_nonneg _).mp hzero
      (i, j) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩)
    exact (codegree_sq_sub_eq_zero_iff _).mp hp
  · intro hlin
    have hzero : ∑ p ∈ (Finset.univ : Finset V).offDiag,
        ((H.codegree {p.1, p.2} : ℝ) ^ 2 - (H.codegree {p.1, p.2} : ℝ)) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ (codegree_sq_sub_eq_zero_iff _).mpr
        (hlin p.1 p.2 (Finset.mem_offDiag.mp hp).2.2)
    linarith

/-- Every `2`-uniform hypergraph is linear, since distinct `2`-element hyperedges intersect in at
most one vertex. -/
theorem isLinearUniform_two (H : UniformHypergraph 2 V) : IsLinearUniform H := by
  classical
  rw [isLinearUniform_iff_card_inter_le_one]
  intro e₁ he₁ e₂ he₂ hne
  by_contra hgt
  have hle : #(e₁ ∩ e₂) ≤ #e₁ := Finset.card_le_card Finset.inter_subset_left
  have hcard₁ : #e₁ = 2 := H.edge_card e₁ he₁
  have hcard₂ : #e₂ = 2 := H.edge_card e₂ he₂
  have hEq_inter : #(e₁ ∩ e₂) = 2 := by omega
  have hsub₁ : e₁ ∩ e₂ = e₁ :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have hsub₂ : e₁ ∩ e₂ = e₂ :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact hne (hsub₁.symm.trans hsub₂)

/-- For every `2`-uniform hypergraph `H` on a finite vertex type `V`, the Frobenius norm of its
Seidel matrix equals $\sqrt{n(n - 1)}$, independent of the edge structure of `H`. -/
theorem frobenius_norm_seidelMatrix_two_eq_sqrt [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 2 V) :
    ‖seidelMatrix H ℝ‖ = Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) :=
  (frobenius_norm_seidelMatrix_eq_sqrt_iff_isLinearUniform H).mpr (isLinearUniform_two H)

end MinimumFrobeniusNorm

/-! ### 2. Complete Uniform Hypergraph Spectrum and Maximum Frobenius Norm -/

section MaximumFrobeniusNorm

variable {k : ℕ} {V : Type*}

/-- In the complete `k`-uniform hypergraph (`2 ≤ k`), every pair of distinct vertices `i ≠ j` has
pair co-degree `(|V| - 2).choose (k - 2)`. -/
theorem codegree_pair_complete [Fintype V] [DecidableEq V] (hk : 2 ≤ k) {i j : V} (hij : i ≠ j) :
    (UniformHypergraph.complete k V).codegree {i, j} = (Fintype.card V - 2).choose (k - 2) := by
  apply le_antisymm ((UniformHypergraph.complete k V).codegree_pair_le_choose hk hij)
  rw [← (UniformHypergraph.complete k V).card_pairLink_eq_codegree]
  have hsub : (Finset.univ \ {i, j}).powersetCard (k - 2) ⊆
      (UniformHypergraph.complete k V).pairLink i j := by
    intro f hf
    rcases Finset.mem_powersetCard.mp hf with ⟨hfsub, hfcard⟩
    have hdisj : Disjoint f {i, j} := Disjoint.mono_left hfsub disjoint_sdiff_self_left
    refine UniformHypergraph.mem_pairLink_iff.mpr ⟨f ∪ {i, j}, ?_, Finset.subset_union_right,
      Finset.union_sdiff_cancel_right hdisj⟩
    rw [UniformHypergraph.mem_edges_complete, Finset.card_union_of_disjoint hdisj, hfcard,
      Finset.card_pair hij]
    omega
  calc (Fintype.card V - 2).choose (k - 2)
      = (#(Finset.univ \ ({i, j} : Finset V))).choose (k - 2) := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Finset.card_pair hij]
    _ = #((Finset.univ \ ({i, j} : Finset V)).powersetCard (k - 2)) :=
          (Finset.card_powersetCard _ _).symm
    _ ≤ #((UniformHypergraph.complete k V).pairLink i j) := Finset.card_le_card hsub

/-- For `2 ≤ k`, the Seidel matrix of `UniformHypergraph.complete k V` over `R` equals
`(1 - 2 * ((|V| - 2).choose (k - 2) : R)) • Matrix.onesSubOne V R`. -/
theorem seidelMatrix_complete_eq_smul_onesSubOne [Fintype V] [DecidableEq V] (hk : 2 ≤ k)
    (R : Type*) [Ring R] :
    seidelMatrix (UniformHypergraph.complete k V) R =
      (1 - 2 * ((Fintype.card V - 2).choose (k - 2) : R)) • Matrix.onesSubOne V R := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, codegree_pair_complete hk hij]

/-- Characteristic polynomial of the real Seidel matrix of `UniformHypergraph.complete k V` when
`1 ≤ Fintype.card V` and `2 ≤ k`. -/
theorem charpoly_seidelMatrix_complete [Fintype V] [DecidableEq V] (hn : 1 ≤ Fintype.card V)
    (hk : 2 ≤ k) :
    (seidelMatrix (UniformHypergraph.complete k V) ℝ).charpoly =
      (Polynomial.X - Polynomial.C (((Fintype.card V : ℝ) - 1) *
        (1 - 2 * ((Fintype.card V - 2).choose (k - 2) : ℝ)))) *
      (Polynomial.X - Polynomial.C
        (2 * ((Fintype.card V - 2).choose (k - 2) : ℝ) - 1)) ^ (Fintype.card V - 1) := by
  let c : ℝ := 1 - 2 * ((Fintype.card V - 2).choose (k - 2) : ℝ)
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hre : Matrix.reindex e e (c • Matrix.onesSubOne V ℝ) =
      c • Matrix.onesSubOne (Fin (Fintype.card V)) ℝ := by
    ext i j; simp [Matrix.reindex_apply, Matrix.onesSubOne_apply]
  rw [seidelMatrix_complete_eq_smul_onesSubOne hk ℝ, ← Matrix.charpoly_reindex e, hre,
    Matrix.charpoly_smul_onesSubOne hn c, Nat.cast_sub hn, Nat.cast_one]
  have hlin : Polynomial.X + Polynomial.C c =
      Polynomial.X - Polynomial.C (2 * ((Fintype.card V - 2).choose (k - 2) : ℝ) - 1) := by
    have hc : c = -(2 * ((Fintype.card V - 2).choose (k - 2) : ℝ) - 1) := by dsimp only [c]; ring
    rw [hc, map_neg, ← sub_eq_add_neg]
  rw [hlin]

/-- **Seidel spectrum of the complete `k`-uniform hypergraph**: for `2 < Fintype.card V` and
`2 ≤ k`, $\mathrm{Spec}(\mathcal{S}(\mathcal{C}_n^k))$ consists of $2\binom{n-2}{k-2} - 1$ with
multiplicity $n - 1$ and $(n - 1)(1 - 2\binom{n-2}{k-2})$ with multiplicity $1$. -/
theorem seidelSpec_complete [Fintype V] [DecidableEq V] (hn : 2 < Fintype.card V) (hk : 2 ≤ k) :
    seidelSpec (UniformHypergraph.complete k V) =
      Multiset.replicate (Fintype.card V - 1)
        (2 * ((Fintype.card V - 2).choose (k - 2) : ℝ) - 1) +
      {((Fintype.card V : ℝ) - 1) * (1 - 2 * ((Fintype.card V - 2).choose (k - 2) : ℝ))} := by
  let a : ℝ := 2 * ((Fintype.card V - 2).choose (k - 2) : ℝ) - 1
  let b : ℝ := ((Fintype.card V : ℝ) - 1) * (1 - 2 * ((Fintype.card V - 2).choose (k - 2) : ℝ))
  have hp₁ : Polynomial.X - Polynomial.C b ≠ 0 := Polynomial.X_sub_C_ne_zero b
  have hp₂ : (Polynomial.X - Polynomial.C a) ^ (Fintype.card V - 1) ≠ 0 :=
    ((Polynomial.monic_X_sub_C a).pow _).ne_zero
  rw [seidelSpec_eq_charpoly_roots, charpoly_seidelMatrix_complete (by omega) hk,
    Polynomial.roots_mul (mul_ne_zero hp₁ hp₂), Polynomial.roots_X_sub_C, Polynomial.roots_pow,
    Polynomial.roots_X_sub_C, Multiset.nsmul_singleton, add_comm]

private lemma seidel_entry_sq_sub_nonneg {c B : ℕ} (hcB : c ≤ B) :
    0 ≤ (2 * (B : ℝ) - 1) ^ 2 - (1 - 2 * (c : ℝ)) ^ 2 := by
  have hfac : (2 * (B : ℝ) - 1) ^ 2 - (1 - 2 * (c : ℝ)) ^ 2 =
      4 * ((B : ℝ) - (c : ℝ)) * ((B : ℝ) + (c : ℝ) - 1) := by ring
  rw [hfac]
  rcases eq_or_lt_of_le hcB with rfl | hlt
  · simp
  · have hBc : (1 : ℝ) ≤ (B : ℝ) - (c : ℝ) := by
      have : (c : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast hlt
      linarith
    have hsum : 0 ≤ (B : ℝ) + (c : ℝ) - 1 := by
      have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      linarith
    exact mul_nonneg (by linarith) hsum

private lemma one_lt_choose_sub_two {k n : ℕ} (hk : 2 < k) (hkn : k < n) :
    1 < (n - 2).choose (k - 2) := by
  have hn2 : n - 2 = (n - 3) + 1 := by omega
  have hk2 : k - 2 = (k - 3) + 1 := by omega
  have h1 : 0 < (n - 3).choose (k - 3) := Nat.choose_pos (by omega)
  have h2 : 0 < (n - 3).choose (k - 3).succ := Nat.choose_pos (by omega)
  rw [hn2, hk2, Nat.choose_succ_succ]
  omega

/-- The complete `k`-uniform hypergraph `UniformHypergraph.complete k V` attains the maximum
Frobenius norm bound for all `2 < Fintype.card V` and `2 ≤ k`. -/
theorem frobenius_norm_seidelMatrix_complete [Fintype V] [DecidableEq V] (hn : 2 < Fintype.card V)
    (hk : 2 ≤ k) :
    ‖seidelMatrix (UniformHypergraph.complete k V) ℝ‖ =
      ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
        (2 * ((Fintype.card V - 2).choose (k - 2) : ℝ) - 1) ^ 2) ^ ((1 : ℝ) / 2) := by
  have hn_pos : 0 ≤ (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  have hsq : ‖seidelMatrix (UniformHypergraph.complete k V) ℝ‖ ^ 2 =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
        (2 * ((Fintype.card V - 2).choose (k - 2) : ℝ) - 1) ^ 2 := by
    rw [frobenius_norm_sq_seidelMatrix_eq_sum_offDiag (UniformHypergraph.complete k V),
      ← sum_const_offDiag_univ]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [codegree_pair_complete hk (Finset.mem_offDiag.mp hp).2.2]; ring
  have hnonneg : 0 ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
      (2 * ((Fintype.card V - 2).choose (k - 2) : ℝ) - 1) ^ 2 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hn_pos) (sq_nonneg _)
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_inj (sq_nonneg _) hnonneg]
  exact hsq

/-- **Maximum Frobenius norm upper bound**: for every `k`-uniform hypergraph `H` (`2 ≤ k`) on a
finite vertex type `V` with `2 < Fintype.card V`,
$\|\mathcal{S}(\mathcal{H})\|_F \le (n(n - 1)(2\binom{n-2}{k-2} - 1)^2)^{1/2}$. -/
theorem frobenius_norm_seidelMatrix_le_max [Fintype V] [DecidableEq V] (hn : 2 < Fintype.card V)
    (hk : 2 ≤ k) (H : UniformHypergraph k V) :
    ‖seidelMatrix H ℝ‖ ≤
      ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
        (2 * ((Fintype.card V - 2).choose (k - 2) : ℝ) - 1) ^ 2) ^ ((1 : ℝ) / 2) := by
  rw [← frobenius_norm_seidelMatrix_complete hn hk]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [frobenius_norm_sq_seidelMatrix_eq_sum_offDiag H,
    frobenius_norm_sq_seidelMatrix_eq_sum_offDiag (UniformHypergraph.complete k V)]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hij := (Finset.mem_offDiag.mp hp).2.2
  have hc := seidel_entry_sq_sub_nonneg (H.codegree_pair_le_choose hk hij)
  rw [codegree_pair_complete hk hij]
  linarith

/-- Square-root formulation of `frobenius_norm_seidelMatrix_le_max`. -/
theorem frobenius_norm_seidelMatrix_le_max_sqrt [Fintype V] [DecidableEq V]
    (hn : 2 < Fintype.card V) (hk : 2 ≤ k) (H : UniformHypergraph k V) :
    ‖seidelMatrix H ℝ‖ ≤
      Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
        (2 * ((Fintype.card V - 2).choose (k - 2) : ℝ) - 1) ^ 2) := by
  rw [Real.sqrt_eq_rpow]
  exact frobenius_norm_seidelMatrix_le_max hn hk H

/-- **Sharp characterization of maximum Frobenius norm**: when `2 < k` and `k < Fintype.card V`
(so that $\binom{n-2}{k-2} > 1$), a `k`-uniform hypergraph `H` attains the maximum Frobenius norm
$((n(n - 1))(2\binom{n-2}{k-2} - 1)^2)^{1/2}$ if and only if
`H = UniformHypergraph.complete k V`. -/
theorem frobenius_norm_seidelMatrix_eq_max_iff [Fintype V] [DecidableEq V] (hk : 2 < k)
    (hkn : k < Fintype.card V) (H : UniformHypergraph k V) :
    ‖seidelMatrix H ℝ‖ =
      ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
        (2 * ((Fintype.card V - 2).choose (k - 2) : ℝ) - 1) ^ 2) ^ ((1 : ℝ) / 2) ↔
      H = UniformHypergraph.complete k V := by
  have hn : 2 < Fintype.card V := by omega
  have hk2 : 2 ≤ k := by omega
  refine ⟨fun hEq ↦ ?_, fun hH ↦ hH ▸ frobenius_norm_seidelMatrix_complete hn hk2⟩
  let B : ℕ := (Fintype.card V - 2).choose (k - 2)
  have hB : 1 < B := one_lt_choose_sub_two hk hkn
  have hsq_eq : ‖seidelMatrix H ℝ‖ ^ 2 =
      ‖seidelMatrix (UniformHypergraph.complete k V) ℝ‖ ^ 2 := by
    rw [hEq, frobenius_norm_seidelMatrix_complete hn hk2]
  rw [frobenius_norm_sq_seidelMatrix_eq_sum_offDiag H,
    frobenius_norm_sq_seidelMatrix_eq_sum_offDiag (UniformHypergraph.complete k V)] at hsq_eq
  have hsum_eq : (∑ p ∈ (Finset.univ : Finset V).offDiag,
        (1 - 2 * (H.codegree {p.1, p.2} : ℝ)) ^ 2) =
      ∑ _p ∈ (Finset.univ : Finset V).offDiag, (2 * (B : ℝ) - 1) ^ 2 := by
    refine hsq_eq.trans (Finset.sum_congr rfl fun p hp ↦ ?_)
    rw [codegree_pair_complete hk2 (Finset.mem_offDiag.mp hp).2.2]
    ring
  have hdiff_zero : ∑ p ∈ (Finset.univ : Finset V).offDiag,
      ((2 * (B : ℝ) - 1) ^ 2 - (1 - 2 * (H.codegree {p.1, p.2} : ℝ)) ^ 2) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun p hp ↦
    seidel_entry_sq_sub_nonneg (H.codegree_pair_le_choose hk2 (Finset.mem_offDiag.mp hp).2.2)).mp
    hdiff_zero
  have hcodeg_eq : ∀ p ∈ (Finset.univ : Finset V).offDiag,
      H.codegree {p.1, p.2} = (UniformHypergraph.complete k V).codegree {p.1, p.2} := by
    intro p hp
    have hp0 := hall p hp
    have hfac : (2 * (B : ℝ) - 1) ^ 2 - (1 - 2 * (H.codegree {p.1, p.2} : ℝ)) ^ 2 =
        4 * ((B : ℝ) - (H.codegree {p.1, p.2} : ℝ)) *
          ((B : ℝ) + (H.codegree {p.1, p.2} : ℝ) - 1) := by ring
    rw [hfac] at hp0
    have hpos : 0 < (B : ℝ) + (H.codegree {p.1, p.2} : ℝ) - 1 := by
      have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      have hc0 : (0 : ℝ) ≤ (H.codegree {p.1, p.2} : ℝ) := Nat.cast_nonneg _
      linarith
    have hBc : (H.codegree {p.1, p.2} : ℝ) = (B : ℝ) := by nlinarith
    rw [codegree_pair_complete hk2 (Finset.mem_offDiag.mp hp).2.2]
    exact_mod_cast hBc
  have hsum_nat := Finset.sum_congr rfl hcodeg_eq
  rw [sum_offDiag_codegree_eq H, sum_offDiag_codegree_eq (UniformHypergraph.complete k V)]
    at hsum_nat
  have hkchoose : 0 < k.choose 2 := Nat.choose_pos hk2
  have hcard_eq : #H.edges = #(UniformHypergraph.complete k V).edges := by
    have hmul : #H.edges * (2 * k.choose 2) =
        #(UniformHypergraph.complete k V).edges * (2 * k.choose 2) := by linarith
    exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
  exact UniformHypergraph.ext (Finset.eq_of_subset_of_card_le
    (fun e he ↦ UniformHypergraph.mem_edges_complete.mpr (H.edge_card e he)) hcard_eq.ge)

/-- **Boundary counterexample at `k = 2` on `Fin 3`**: the connected simple `2`-uniform path with
hyperedges `{{0, 1}, {1, 2}}` attains the upper bound
$((n(n - 1))(2\binom{n-2}{k-2} - 1)^2)^{1/2}$ on `n = 3 > 2` vertices while not equal to
`UniformHypergraph.complete 2 (Fin 3)`. -/
theorem exists_two_uniform_fin_three_frobenius_eq_max_and_ne_complete :
    ∃ H : UniformHypergraph 2 (Fin 3),
      IsSimpleHypergraph H.toHypergraph ∧
      H.toHypergraph.IsConnected ∧
      H.edges.Nonempty ∧
      2 < Fintype.card (Fin 3) ∧
      ‖seidelMatrix H ℝ‖ =
        ((Fintype.card (Fin 3) : ℝ) * ((Fintype.card (Fin 3) : ℝ) - 1) *
          (2 * ((Fintype.card (Fin 3) - 2).choose (2 - 2) : ℝ) - 1) ^ 2) ^ ((1 : ℝ) / 2) ∧
      H ≠ UniformHypergraph.complete 2 (Fin 3) := by
  let P₃ : UniformHypergraph 2 (Fin 3) :=
    { edges := {{0, 1}, {1, 2}}
      edge_card := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he
        · decide
        · rw [Finset.mem_singleton.mp he]; decide }
  refine ⟨P₃, isSimpleHypergraph_toHypergraph P₃ (by decide), ?_, ⟨{0, 1}, by simp [P₃]⟩,
    by decide, ?_, ?_⟩
  · rw [Hypergraph.isConnected_def]
    refine ⟨⟨0, by simp⟩, fun u _ v _ ↦ ?_⟩
    have he01 : (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) ∈ P₃.toHypergraph.edgeSet := by
      rw [UniformHypergraph.coe_mem_toHypergraph_edgeSet]; simp [P₃]
    have he12 : (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) ∈ P₃.toHypergraph.edgeSet := by
      rw [UniformHypergraph.coe_mem_toHypergraph_edgeSet]; simp [P₃]
    have h01 := Hypergraph.VertReachable.of_mem_edgeSet he01 (by simp) (u := 0) (v := 1) (by simp)
    have h12 := Hypergraph.VertReachable.of_mem_edgeSet he12 (by simp) (u := 1) (v := 2) (by simp)
    fin_cases u <;> fin_cases v
    · exact Hypergraph.VertReachable.refl (by simp)
    · exact h01
    · exact h01.trans h12
    · exact h01.symm
    · exact Hypergraph.VertReachable.refl (by simp)
    · exact h12
    · exact (h01.trans h12).symm
    · exact h12.symm
    · exact Hypergraph.VertReachable.refl (by simp)
  · rw [frobenius_norm_seidelMatrix_two_eq_sqrt P₃, Real.sqrt_eq_rpow]
    congr 1; norm_num [Fintype.card_fin]
  · intro hEq
    have hmem : ({0, 2} : Finset (Fin 3)) ∈ P₃.edges := by
      rw [hEq, UniformHypergraph.mem_edges_complete]; decide
    revert hmem; decide

/-- **Boundary counterexample at `k = n = 3` on `Fin 3`**: the simple `3`-uniform empty hypergraph
`UniformHypergraph.empty 3 (Fin 3)` attains the upper bound
$((n(n - 1))(2\binom{n-2}{k-2} - 1)^2)^{1/2}$ while not equal to
`UniformHypergraph.complete 3 (Fin 3)`. -/
theorem empty_three_fin_three_frobenius_eq_max_and_ne_complete :
    IsSimpleHypergraph (UniformHypergraph.empty 3 (Fin 3)).toHypergraph ∧
      ‖seidelMatrix (UniformHypergraph.empty 3 (Fin 3)) ℝ‖ =
        ((Fintype.card (Fin 3) : ℝ) * ((Fintype.card (Fin 3) : ℝ) - 1) *
          (2 * ((Fintype.card (Fin 3) - 2).choose (3 - 2) : ℝ) - 1) ^ 2) ^ ((1 : ℝ) / 2) ∧
      UniformHypergraph.empty 3 (Fin 3) ≠ UniformHypergraph.complete 3 (Fin 3) := by
  refine ⟨isSimpleHypergraph_toHypergraph (UniformHypergraph.empty 3 (Fin 3)) (by decide), ?_, ?_⟩
  · have hlin : IsLinearUniform (UniformHypergraph.empty 3 (Fin 3)) := by
      rw [isLinearUniform_iff_card_inter_le_one]; simp
    rw [(frobenius_norm_seidelMatrix_eq_sqrt_iff_isLinearUniform
      (UniformHypergraph.empty 3 (Fin 3))).mpr hlin, Real.sqrt_eq_rpow]
    congr 1; norm_num [Fintype.card_fin]
  · intro hEq
    have hmem : (Finset.univ : Finset (Fin 3)) ∈ (UniformHypergraph.empty 3 (Fin 3)).edges := by
      rw [hEq, UniformHypergraph.mem_edges_complete]; decide
    simp at hmem

end MaximumFrobeniusNorm

end Papers.arxiv_2606_17817
