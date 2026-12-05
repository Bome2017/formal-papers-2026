module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dömötör Pálvölgyi, "Note on
   polychromatic coloring of hereditary hypergraph families II", arXiv:2604.24412v1,
   https://arxiv.org/abs/2604.24412v1. Original paper copyright (c) 2026 Dömötör Pálvölgyi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Kneser
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2604_24412.Defs

import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Covering-Design Barrier Beyond `2h` and the `2h`-Uniformity Problem

This module formalizes the barrier analysis against pushing the complement-covering method beyond
uniformity `2 * h`, together with the open `2h`-uniformity problem, from Section 3 of
*"Note on polychromatic coloring of hereditary hypergraph families II"* (`arXiv:2604.24412v1`):

1. **Covering-design block counts**: for `m = 2 * h + c`, `n = 3 * h + 3 * c + 2`, and auxiliary
   block size `n - m = h + 2 * c + 2`:
   - `card_blocks_containing_fixed_subset`: the number of blocks containing a fixed `(h + c)`-set
     equals `(2 * h + 2 * c + 2).choose (c + 2)`.
   - `card_blocks_inter_eq`: for `1 ≤ h`, a `(2 * h - 1)`-set `X`, and an `(h - 1)`-subset
     `U ⊆ X`, the number of blocks `B` with `B ∩ X = U` equals
     `(h + 3 * c + 3).choose (2 * c + 3)`.
2. **Asymptotic rates (`Asymptotics.IsTheta`)**:
   - `isTheta_blocks_ratio`: the expected-realization ratio
     `(h + 3 * c + 3).choose (2 * c + 3) / (2 * h + 2 * c + 2).choose (c + 2)` is `Θ_c(h^(c+1))`
     as `h → ∞`.
   - `isTheta_log_central_choices`: `Real.log ((2 * h - 1).choose (h - 1))` is `Θ(h)` as `h → ∞`,
     giving `(2 * h - 1).choose (h - 1) = exp(Θ(h))`.
3. **Complete hypergraph `K_{2h-1}^{(h)}` and hole-free traces**:
   Using `(Hypergraph.completeUniform V h).induce X` from `PaperLib`:
   - `not_isPolychromaticColorable_two_completeUniform_induce`: `K_{2h-1}^{(h)}` is not
     polychromatic `2`-colorable (`1 ≤ h`).
   - `completeUniform_induce_sub_trace_of_all_inter_realized`: if every `(h - 1)`-subset of a
     `(2 * h - 1)`-set `X` is realized as `B ∩ X` by an auxiliary block `B ∈ G`, then the
     complement hypergraph's trace on `X` contains `(Hypergraph.completeUniform V h).induce X`, so
     neither `trace H X` nor `heavyPart (trace H X) h` is `2`-colorable.
4. **Open `2h`-uniformity problem (`Problem2hProp`)**:
   - `Problem2hProp`: existence of `h : ℕ` and a `2 * h`-uniform hypergraph with no polychromatic
     `3`-coloring whose `h`-heavy restricted subhypergraphs are all `2`-colorable.
   - `problem2h_no_witness_zero`, `problem2h_no_witness_one`, and `problem2hProp_iff_exists_ge_two`:
     no witness exists for `h = 0` or `h = 1`, so `Problem2hProp` is equivalent to existence of a
     witness with `2 ≤ h`.

## Main declarations

- `Papers.arxiv_2604_24412.card_blocks_containing_fixed_subset`,
  `Papers.arxiv_2604_24412.card_blocks_inter_eq`.
- `Papers.arxiv_2604_24412.isTheta_blocks_ratio`,
  `Papers.arxiv_2604_24412.isTheta_log_central_choices`.
- `Papers.arxiv_2604_24412.not_isPolychromaticColorable_two_completeUniform_induce`,
  `Papers.arxiv_2604_24412.completeUniform_induce_sub_trace_of_all_inter_realized`,
  `Papers.arxiv_2604_24412.not_isPolychromaticColorable_two_trace_of_all_inter_realized`.
- `Papers.arxiv_2604_24412.Problem2hProp`,
  `Papers.arxiv_2604_24412.problem2h_no_witness_zero`,
  `Papers.arxiv_2604_24412.problem2h_no_witness_one`,
  `Papers.arxiv_2604_24412.problem2hProp_iff_exists_ge_two`.

## Source correspondence

- `h_heavy_polychromatic_paper_final_v11.tex`, Section 3
  (`\label{sec:barrier}` and `\label{prob:2h}`): all covering-design counts, asymptotic estimates,
  hole-free trace non-`2`-colorability, and `Problem2hProp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_24412

open Hypergraph
open scoped Finset

section CoveringCounts

/-- On a vertex set `V` of size `3 * h + 3 * c + 2`, the number of `(h + 2 * c + 2)`-element
blocks containing a fixed `(h + c)`-element subset `S` equals
`(2 * h + 2 * c + 2).choose (c + 2)`. -/
theorem card_blocks_containing_fixed_subset {V : Type*} [Fintype V] [DecidableEq V]
    {h c : ℕ} (hV : Fintype.card V = 3 * h + 3 * c + 2)
    {S : Finset V} (hS : S.card = h + c) :
    #((Finset.univ.powersetCard (h + 2 * c + 2)).filter (S ⊆ ·)) =
      (2 * h + 2 * c + 2).choose (c + 2) := by
  rw [Finset.card_filter_powersetCard_subset S Finset.univ (h + 2 * c + 2)
    (Finset.subset_univ S) (by omega), Finset.card_univ, hV, hS]
  congr 1 <;> omega

private lemma filter_powersetCard_inter_eq {V : Type*} [Fintype V] [DecidableEq V]
    {h c : ℕ} (hh : 1 ≤ h) {X U : Finset V} (hUX : U ⊆ X) (hU : U.card = h - 1) :
    (Finset.univ.powersetCard (h + 2 * c + 2)).filter (fun B ↦ B ∩ X = U) =
      ((Finset.univ \ X).powersetCard (2 * c + 3)).image (· ∪ U) := by
  ext B
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
  constructor
  · rintro ⟨⟨_, hBcard⟩, hBX⟩
    refine ⟨B \ X, ⟨?_, ?_⟩, ?_⟩
    · intro v hv
      rw [Finset.mem_sdiff] at hv ⊢
      exact ⟨Finset.mem_univ v, hv.2⟩
    · have hsdiff : B \ X = B \ U := by
        ext v
        simp only [Finset.mem_sdiff]
        constructor
        · rintro ⟨hvB, hvX⟩
          exact ⟨hvB, fun hvU ↦ hvX (hUX hvU)⟩
        · rintro ⟨hvB, hvU⟩
          refine ⟨hvB, fun hvX ↦ hvU ?_⟩
          rw [← hBX, Finset.mem_inter]
          exact ⟨hvB, hvX⟩
      have hUB : U ⊆ B := by
        rw [← hBX]
        exact Finset.inter_subset_left
      rw [hsdiff, Finset.card_sdiff_of_subset hUB, hBcard, hU]
      omega
    · rw [← hBX, Finset.sdiff_union_inter]
  · rintro ⟨Y, ⟨hYX, hYcard⟩, rfl⟩
    have hdisjX : Disjoint Y X :=
      Finset.disjoint_left.mpr fun v hv hvX ↦ (Finset.mem_sdiff.mp (hYX hv)).2 hvX
    have hdisjU : Disjoint Y U := Finset.disjoint_of_subset_right hUX hdisjX
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisjU, hYcard, hU]
      omega
    · rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisjX,
        Finset.empty_union, Finset.inter_eq_left.mpr hUX]

/-- On a vertex set `V` of size `3 * h + 3 * c + 2` with `1 ≤ h`, given a `(2 * h - 1)`-set `X`
and an `(h - 1)`-subset `U ⊆ X`, the number of `(h + 2 * c + 2)`-element blocks `B` satisfying
`B ∩ X = U` equals `(h + 3 * c + 3).choose (2 * c + 3)`. -/
theorem card_blocks_inter_eq {V : Type*} [Fintype V] [DecidableEq V] {h c : ℕ} (hh : 1 ≤ h)
    (hV : Fintype.card V = 3 * h + 3 * c + 2) {X U : Finset V} (hX : X.card = 2 * h - 1)
    (hUX : U ⊆ X) (hU : U.card = h - 1) :
    #((Finset.univ.powersetCard (h + 2 * c + 2)).filter (fun B ↦ B ∩ X = U)) =
      (h + 3 * c + 3).choose (2 * c + 3) := by
  rw [filter_powersetCard_inter_eq hh hUX hU]
  have hinj : Set.InjOn (· ∪ U) ↑((Finset.univ \ X).powersetCard (2 * c + 3)) := by
    intro Y₁ hY₁ Y₂ hY₂ hEq
    dsimp only at hEq
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hY₁ hY₂
    have hdisj₁ : Disjoint Y₁ U := Finset.disjoint_left.mpr fun v hv hvU ↦
      (Finset.mem_sdiff.mp (hY₁.1 hv)).2 (hUX hvU)
    have hdisj₂ : Disjoint Y₂ U := Finset.disjoint_left.mpr fun v hv hvU ↦
      (Finset.mem_sdiff.mp (hY₂.1 hv)).2 (hUX hvU)
    rw [← Finset.union_sdiff_cancel_right hdisj₁, hEq, Finset.union_sdiff_cancel_right hdisj₂]
  rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, hV, hX]
  congr 1
  omega

/-- Complementing a family `G` of `(h + 2 * c + 2)`-element blocks in a
`(3 * h + 3 * c + 2)`-element vertex set produces a `(2 * h + c)`-uniform hypergraph. -/
theorem isUniform_of_eq_complement_image {V : Type*} [Fintype V] [DecidableEq V] {h c : ℕ}
    (hV : Fintype.card V = 3 * h + 3 * c + 2) {G : Finset (Finset V)}
    (hG : ∀ B ∈ G, B.card = h + 2 * c + 2) {H : Hypergraph V}
    (hE : E(H) = {((Finset.univ \ B : Finset V) : Set V) | B ∈ G}) :
    H.IsUniform (2 * h + c) := by
  intro e he
  rw [hE] at he
  obtain ⟨B, hBG, rfl⟩ := he
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [Set.ncard_coe_finset, Finset.card_sdiff_of_subset (Finset.subset_univ B),
    Finset.card_univ, hV, hG B hBG]
  omega

end CoveringCounts

section Asymptotics

private lemma isTheta_linear_nat_sub (a b i : ℕ) (ha : 1 ≤ a) :
    Asymptotics.IsTheta Filter.atTop
      (fun h : ℕ ↦ ((a * h + b - i : ℕ) : ℝ))
      (fun h : ℕ ↦ (h : ℝ)) := by
  refine ⟨?_, ?_⟩
  · refine Asymptotics.isBigO_iff.mpr ⟨((a + b : ℕ) : ℝ), ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with h hh
    have hnat : a * h + b - i ≤ (a + b) * h := by
      have hb : b ≤ b * h := Nat.le_mul_of_pos_right b hh
      calc
        a * h + b - i ≤ a * h + b := Nat.sub_le _ _
        _ ≤ a * h + b * h := Nat.add_le_add_left hb _
        _ = (a + b) * h := by rw [Nat.add_mul]
    have hnonneg : (0 : ℝ) ≤ ((a * h + b - i : ℕ) : ℝ) := Nat.cast_nonneg _
    have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg _
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hh0]
    exact_mod_cast hnat
  · refine Asymptotics.isBigO_iff.mpr ⟨(2 : ℝ), ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (2 * i + 1)] with h hh
    have hnat : h ≤ 2 * (a * h + b - i) := by
      have h1 : h ≤ a * h := Nat.le_mul_of_pos_left h ha
      omega
    have hnonneg : (0 : ℝ) ≤ ((a * h + b - i : ℕ) : ℝ) := Nat.cast_nonneg _
    have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg _
    rw [Real.norm_of_nonneg hh0, Real.norm_of_nonneg hnonneg]
    exact_mod_cast hnat

private lemma isTheta_choose_linear (a b k : ℕ) (ha : 1 ≤ a) :
    Asymptotics.IsTheta Filter.atTop
      (fun h : ℕ ↦ (((a * h + b).choose k : ℝ)))
      (fun h : ℕ ↦ (h : ℝ) ^ k) := by
  have hprod : Asymptotics.IsTheta Filter.atTop
      (fun h : ℕ ↦ ∏ i ∈ Finset.range k, ((a * h + b - i : ℕ) : ℝ))
      (fun h : ℕ ↦ ∏ _i ∈ Finset.range k, (h : ℝ)) :=
    Asymptotics.IsTheta.finsetProd fun i _ ↦ isTheta_linear_nat_sub a b i ha
  have hprod_eq : (fun h : ℕ ↦ ∏ _i ∈ Finset.range k, (h : ℝ)) = fun h : ℕ ↦ (h : ℝ) ^ k := by
    ext h
    simp
  rw [hprod_eq] at hprod
  have hconst : (fun _ : ℕ ↦ (k.factorial : ℝ)) =Θ[Filter.atTop] fun _ : ℕ ↦ (1 : ℝ) :=
    Asymptotics.isTheta_const_const (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) one_ne_zero
  have hdiv := hprod.div hconst
  have hcongr : (fun h : ℕ ↦ (∏ i ∈ Finset.range k, ((a * h + b - i : ℕ) : ℝ)) /
      (k.factorial : ℝ)) = fun h : ℕ ↦ (((a * h + b).choose k : ℝ)) := by
    ext h
    have hdesc : (a * h + b).descFactorial k = k.factorial * (a * h + b).choose k :=
      Nat.descFactorial_eq_factorial_mul_choose (a * h + b) k
    rw [Nat.descFactorial_eq_prod_range] at hdesc
    have hdescR : (∏ i ∈ Finset.range k, ((a * h + b - i : ℕ) : ℝ)) =
        (k.factorial : ℝ) * ((a * h + b).choose k : ℝ) := by
      exact_mod_cast hdesc
    have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [hdescR, mul_div_cancel_left₀ _ hk0]
  simpa [hcongr] using hdiv

/-- For every fixed `c : ℕ`, the expected-realization ratio
`(h + 3 * c + 3).choose (2 * c + 3) / (2 * h + 2 * c + 2).choose (c + 2)` is `Θ_c(h^(c+1))`
as `h → ∞`. -/
theorem isTheta_blocks_ratio (c : ℕ) :
    Asymptotics.IsTheta Filter.atTop
      (fun h : ℕ ↦ ((h + 3 * c + 3).choose (2 * c + 3) : ℝ) /
        ((2 * h + 2 * c + 2).choose (c + 2) : ℝ))
      (fun h : ℕ ↦ (h : ℝ) ^ (c + 1)) := by
  have hnum : Asymptotics.IsTheta Filter.atTop
      (fun h : ℕ ↦ ((h + 3 * c + 3).choose (2 * c + 3) : ℝ))
      (fun h : ℕ ↦ (h : ℝ) ^ (2 * c + 3)) := by
    simpa [one_mul, add_assoc] using isTheta_choose_linear 1 (3 * c + 3) (2 * c + 3) le_rfl
  have hden : Asymptotics.IsTheta Filter.atTop
      (fun h : ℕ ↦ ((2 * h + 2 * c + 2).choose (c + 2) : ℝ))
      (fun h : ℕ ↦ (h : ℝ) ^ (c + 2)) := by
    simpa [add_assoc] using isTheta_choose_linear 2 (2 * c + 2) (c + 2) (by decide)
  refine (hnum.div hden).trans_eventuallyEq ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with h hh
  have hh0 : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : 2 * c + 3 = (c + 1) + (c + 2) := by omega
  rw [hexp, pow_add, mul_div_cancel_right₀ _ (pow_ne_zero _ hh0)]

private lemma two_mul_central_choice_eq (h : ℕ) (hh : 1 ≤ h) :
    2 * (2 * h - 1).choose (h - 1) = Nat.centralBinom h := by
  cases h with
  | zero => omega
  | succ k =>
    change 2 * (2 * k + 1).choose k = (2 * (k + 1)).choose (k + 1)
    have hsymm : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
      have h := Nat.choose_symm (show k + 1 ≤ 2 * k + 1 by omega)
      rw [show 2 * k + 1 - (k + 1) = k by omega] at h
      exact h.symm
    have hsucc : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hsucc, Nat.choose_succ_succ, hsymm, two_mul]

private lemma two_mul_two_mul_add_one_le_two_pow :
    ∀ h : ℕ, 5 ≤ h → 2 * (2 * h + 1) ≤ 2 ^ h
  | 0, hh => by omega
  | 1, hh => by omega
  | 2, hh => by omega
  | 3, hh => by omega
  | 4, hh => by omega
  | 5, _ => by decide
  | n + 6, _ => by
    have ih := two_mul_two_mul_add_one_le_two_pow (n + 5) (by omega)
    have hpow : 4 ≤ 2 ^ (n + 5) := by
      have : 2 ^ 5 ≤ 2 ^ (n + 5) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    calc
      2 * (2 * (n + 6) + 1) = 2 * (2 * (n + 5) + 1) + 4 := by omega
      _ ≤ 2 ^ (n + 5) + 2 ^ (n + 5) := Nat.add_le_add ih hpow
      _ = 2 ^ (n + 6) := by conv_rhs => rw [pow_succ, mul_two]

/-- The logarithm `Real.log ((2 * h - 1).choose (h - 1))` is `Θ(h)` as `h → ∞`, corresponding to
`(2 * h - 1).choose (h - 1) = exp(Θ(h))`. -/
theorem isTheta_log_central_choices :
    Asymptotics.IsTheta Filter.atTop
      (fun h : ℕ ↦ Real.log (((2 * h - 1).choose (h - 1) : ℝ)))
      (fun h : ℕ ↦ (h : ℝ)) := by
  refine ⟨?_, ?_⟩
  · refine Asymptotics.isBigO_iff.mpr ⟨Real.log 4, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with h hh
    have hpos_nat : 1 ≤ (2 * h - 1).choose (h - 1) := Nat.choose_pos (by omega)
    have hpos : (0 : ℝ) < ((2 * h - 1).choose (h - 1) : ℝ) := by exact_mod_cast hpos_nat
    have hnonneg : (0 : ℝ) ≤ Real.log (((2 * h - 1).choose (h - 1) : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast hpos_nat)
    have hle_nat : (2 * h - 1).choose (h - 1) ≤ 4 ^ h := by
      calc
        (2 * h - 1).choose (h - 1) ≤ 2 * (2 * h - 1).choose (h - 1) := by omega
        _ = Nat.centralBinom h := two_mul_central_choice_eq h hh
        _ ≤ 4 ^ h := Nat.centralBinom_le_four_pow h
    have hle : Real.log (((2 * h - 1).choose (h - 1) : ℝ)) ≤ (h : ℝ) * Real.log 4 := by
      calc
        Real.log (((2 * h - 1).choose (h - 1) : ℝ)) ≤ Real.log ((4 : ℝ) ^ h) :=
          Real.log_le_log hpos (by exact_mod_cast hle_nat)
        _ = (h : ℝ) * Real.log 4 := Real.log_pow 4 h
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (Nat.cast_nonneg h)]
    linarith
  · refine Asymptotics.isBigO_iff.mpr ⟨(Real.log 2)⁻¹, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (5 : ℕ)] with h hh
    have hh1 : 1 ≤ h := by omega
    have hcentral := Nat.four_pow_le_two_mul_add_one_mul_centralBinom h
    rw [← two_mul_central_choice_eq h hh1] at hcentral
    have hlin := two_mul_two_mul_add_one_le_two_pow h hh
    have hmul : 2 ^ h * 2 ^ h ≤ 2 ^ h * (2 * h - 1).choose (h - 1) := by
      calc
        2 ^ h * 2 ^ h = 4 ^ h := by rw [← mul_pow]; norm_num
        _ ≤ (2 * (2 * h + 1)) * (2 * h - 1).choose (h - 1) := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using hcentral
        _ ≤ 2 ^ h * (2 * h - 1).choose (h - 1) := Nat.mul_le_mul_right _ hlin
    have hpow_le : 2 ^ h ≤ (2 * h - 1).choose (h - 1) :=
      Nat.le_of_mul_le_mul_left hmul (by positivity)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ h := by positivity
    have hlog_le : (h : ℝ) * Real.log 2 ≤ Real.log (((2 * h - 1).choose (h - 1) : ℝ)) := by
      calc
        (h : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ h) := (Real.log_pow 2 h).symm
        _ ≤ Real.log (((2 * h - 1).choose (h - 1) : ℝ)) :=
          Real.log_le_log h2pos (by exact_mod_cast hpow_le)
    have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hpos_nat : 1 ≤ (2 * h - 1).choose (h - 1) := Nat.choose_pos (by omega)
    have hnonneg : (0 : ℝ) ≤ Real.log (((2 * h - 1).choose (h - 1) : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast hpos_nat)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg h), Real.norm_of_nonneg hnonneg]
    exact (le_inv_mul_iff₀ hlog2pos).mpr (by linarith)

end Asymptotics

section CompleteTraceBarrier

/-- For `1 ≤ h` and a finite `(2 * h - 1)`-element set `X : Set V`, the complete `h`-uniform
hypergraph `(Hypergraph.completeUniform V h).induce X` admits no polychromatic `2`-coloring. -/
theorem not_isPolychromaticColorable_two_completeUniform_induce {V : Type*} {h : ℕ} {X : Set V}
    (hh : 1 ≤ h) (hfin : X.Finite) (hcard : X.ncard = 2 * h - 1) :
    ¬ IsPolychromaticColorable ((Hypergraph.completeUniform V h).induce X) 2 := by
  classical
  rintro ⟨c, hc⟩
  let Xf : Finset V := hfin.toFinset
  let A₀ : Finset V := Xf.filter (fun v ↦ c v = 0)
  let A₁ : Finset V := Xf.filter (fun v ↦ c v = 1)
  have hdisj : Disjoint A₀ A₁ := Finset.disjoint_left.mpr fun v hv0 hv1 ↦ by
    simp only [A₀, A₁, Finset.mem_filter] at hv0 hv1
    exact absurd (hv0.2.symm.trans hv1.2) (by decide)
  have hunion : A₀ ∪ A₁ = Xf := by
    ext v
    simp only [A₀, A₁, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (hv | hv) <;> exact hv.1
    · intro hv
      have hc01 : c v = 0 ∨ c v = 1 := by omega
      exact hc01.imp (fun h0 ↦ ⟨hv, h0⟩) (fun h1 ↦ ⟨hv, h1⟩)
  have hsum : A₀.card + A₁.card = 2 * h - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, ← Set.ncard_eq_toFinset_card X hfin]
    exact hcard
  rcases le_or_gt h A₀.card with hA₀ | hA₀
  · obtain ⟨e₀, he₀A, he₀card⟩ := Finset.exists_subset_card_eq hA₀
    have he₀_mem : (e₀ : Set V) ∈ E((Hypergraph.completeUniform V h).induce X) := by
      rw [Hypergraph.mem_induce_edgeSet_iff, Hypergraph.mem_completeUniform_edgeSet_iff]
      refine ⟨⟨Finset.finite_toSet e₀, ?_⟩, ?_⟩
      · rwa [Set.ncard_coe_finset]
      · intro v hv
        exact hfin.mem_toFinset.mp (Finset.filter_subset _ _ (he₀A hv))
    obtain ⟨v, hv, hcv⟩ := hc (e₀ : Set V) he₀_mem 1
    have hv0 := (Finset.mem_filter.mp (he₀A hv)).2
    exact absurd (hv0.symm.trans hcv) (by decide)
  · have hA₁ : h ≤ A₁.card := by omega
    obtain ⟨e₁, he₁A, he₁card⟩ := Finset.exists_subset_card_eq hA₁
    have he₁_mem : (e₁ : Set V) ∈ E((Hypergraph.completeUniform V h).induce X) := by
      rw [Hypergraph.mem_induce_edgeSet_iff, Hypergraph.mem_completeUniform_edgeSet_iff]
      refine ⟨⟨Finset.finite_toSet e₁, ?_⟩, ?_⟩
      · rwa [Set.ncard_coe_finset]
      · intro v hv
        exact hfin.mem_toFinset.mp (Finset.filter_subset _ _ (he₁A hv))
    obtain ⟨v, hv, hcv⟩ := hc (e₁ : Set V) he₁_mem 0
    have hv1 := (Finset.mem_filter.mp (he₁A hv)).2
    exact absurd (hv1.symm.trans hcv) (by decide)

/-- For `1 ≤ h` and a finite `(2 * h - 1)`-element set `X : Set V`,
`(Hypergraph.completeUniform V h).induce X` is not `2`-colorable (`¬ IsTwoColorable`). -/
theorem not_isTwoColorable_completeUniform_induce {V : Type*} {h : ℕ} {X : Set V}
    (hh : 1 ≤ h) (hfin : X.Finite) (hcard : X.ncard = 2 * h - 1) :
    ¬ ((Hypergraph.completeUniform V h).induce X).IsTwoColorable := by
  rw [← isPolychromaticColorable_two_iff_isTwoColorable]
  exact not_isPolychromaticColorable_two_completeUniform_induce hh hfin hcard

/-- If `1 ≤ h`, `X` is a `(2 * h - 1)`-element subset of a finite type `V`, every `(h - 1)`-subset
`U ⊆ X` is realized as `B ∩ X = U` by some block `B ∈ G`, and `H` contains all complements
`Finset.univ \ B` for `B ∈ G`, then `trace H (X : Set V)` contains
`(Hypergraph.completeUniform V h).induce (X : Set V)` as a subhypergraph. -/
theorem completeUniform_induce_sub_trace_of_all_inter_realized {V : Type*} [Fintype V]
    [DecidableEq V] {h : ℕ} (hh : 1 ≤ h) {X : Finset V} (hX : X.card = 2 * h - 1)
    {G : Finset (Finset V)} (hreal : ∀ U ∈ X.powersetCard (h - 1), ∃ B ∈ G, B ∩ X = U)
    {H : Hypergraph V} (hH : {((Finset.univ \ B : Finset V) : Set V) | B ∈ G} ⊆ E(H)) :
    ((Hypergraph.completeUniform V h).induce (X : Set V)).IsSubhypergraph
      (trace H (X : Set V)) := by
  constructor
  · intro x hx
    rw [Hypergraph.induce_vertexSet, Hypergraph.completeUniform_vertexSet, Set.univ_inter,
      Finset.mem_coe] at hx
    rw [trace_vertexSet, Set.mem_inter_iff]
    refine ⟨?_, hx⟩
    have hcard_sdiff : h - 1 ≤ (X \ {x}).card := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx), Finset.card_singleton,
        hX]
      omega
    obtain ⟨U, hUX', hUcard⟩ := Finset.exists_subset_card_eq hcard_sdiff
    have hUmem : U ∈ X.powersetCard (h - 1) :=
      Finset.mem_powersetCard.mpr ⟨hUX'.trans Finset.sdiff_subset, hUcard⟩
    obtain ⟨B, hBG, hBX⟩ := hreal U hUmem
    have hxB : x ∉ B := by
      intro hxB
      have hxU : x ∈ U := by
        rw [← hBX, Finset.mem_inter]
        exact ⟨hxB, hx⟩
      exact (Finset.mem_sdiff.mp (hUX' hxU)).2 (Finset.mem_singleton_self x)
    have hmemH : ((Finset.univ \ B : Finset V) : Set V) ∈ E(H) := hH ⟨B, hBG, rfl⟩
    exact H.subset_vertexSet_of_mem_edgeSet hmemH
      (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxB⟩))
  · intro e he
    rw [Hypergraph.mem_induce_edgeSet_iff, Hypergraph.mem_completeUniform_edgeSet_iff] at he
    obtain ⟨⟨heFin, heCard⟩, heX⟩ := he
    let ef : Finset V := heFin.toFinset
    have hefX : ef ⊆ X := fun v hv ↦ Finset.mem_coe.mp (heX (heFin.mem_toFinset.mp hv))
    have hefCard : ef.card = h := by
      rw [← Set.ncard_eq_toFinset_card e heFin]
      exact heCard
    have hUmem : X \ ef ∈ X.powersetCard (h - 1) := by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset, ?_⟩
      rw [Finset.card_sdiff_of_subset hefX, hX, hefCard]
      omega
    obtain ⟨B, hBG, hBX⟩ := hreal (X \ ef) hUmem
    refine ⟨((Finset.univ \ B : Finset V) : Set V), hH ⟨B, hBG, rfl⟩, ?_⟩
    ext v
    simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hvB, hvX⟩
      have hv_not_U : v ∉ X \ ef := by
        rw [← hBX, Finset.mem_inter]
        exact fun h ↦ hvB h.1
      rw [Finset.mem_sdiff] at hv_not_U
      by_contra hv_not_e
      exact hv_not_U ⟨hvX, fun hvef ↦ hv_not_e (heFin.mem_toFinset.mp hvef)⟩
    · intro hve
      have hvX : v ∈ X := Finset.mem_coe.mp (heX hve)
      have hv_not_U : v ∉ X \ ef := by
        rw [Finset.mem_sdiff]
        exact fun h ↦ h.2 (heFin.mem_toFinset.mpr hve)
      refine ⟨fun hvB ↦ hv_not_U ?_, hvX⟩
      rw [← hBX, Finset.mem_inter]
      exact ⟨hvB, hvX⟩

/-- Under the hypotheses of `completeUniform_induce_sub_trace_of_all_inter_realized`,
`(Hypergraph.completeUniform V h).induce (X : Set V)` is also a subhypergraph of
`heavyPart (trace H X) h`. -/
theorem completeUniform_induce_sub_heavyPart_trace_of_all_inter_realized {V : Type*} [Fintype V]
    [DecidableEq V] {h : ℕ} (hh : 1 ≤ h) {X : Finset V} (hX : X.card = 2 * h - 1)
    {G : Finset (Finset V)} (hreal : ∀ U ∈ X.powersetCard (h - 1), ∃ B ∈ G, B ∩ X = U)
    {H : Hypergraph V} (hH : {((Finset.univ \ B : Finset V) : Set V) | B ∈ G} ⊆ E(H)) :
    ((Hypergraph.completeUniform V h).induce (X : Set V)).IsSubhypergraph
      (heavyPart (trace H (X : Set V)) h) := by
  have hsub := completeUniform_induce_sub_trace_of_all_inter_realized hh hX hreal hH
  refine ⟨?_, fun e he ↦ ?_⟩
  · simpa [heavyPart_vertexSet] using hsub.1
  · rw [mem_heavyPart_edgeSet_iff]
    refine ⟨hsub.2 he, ?_⟩
    rw [Hypergraph.mem_induce_edgeSet_iff, Hypergraph.mem_completeUniform_edgeSet_iff] at he
    rw [← he.1.1.cast_ncard_eq, he.1.2]

/-- Under a hole-free realization of all `(h - 1)`-subsets of `X`, the `h`-heavy part of
`trace H (X : Set V)` is not polychromatic `2`-colorable. -/
theorem not_isPolychromaticColorable_two_heavyPart_trace_of_all_inter_realized {V : Type*}
    [Fintype V] [DecidableEq V] {h : ℕ} (hh : 1 ≤ h) {X : Finset V} (hX : X.card = 2 * h - 1)
    {G : Finset (Finset V)} (hreal : ∀ U ∈ X.powersetCard (h - 1), ∃ B ∈ G, B ∩ X = U)
    {H : Hypergraph V} (hH : {((Finset.univ \ B : Finset V) : Set V) | B ∈ G} ⊆ E(H)) :
    ¬ IsPolychromaticColorable (heavyPart (trace H (X : Set V)) h) 2 := by
  intro hcol
  have hsub := completeUniform_induce_sub_heavyPart_trace_of_all_inter_realized hh hX hreal hH
  have hcard : ((X : Set V)).ncard = 2 * h - 1 := by
    rw [Set.ncard_coe_finset]
    exact hX
  exact not_isPolychromaticColorable_two_completeUniform_induce hh (Finset.finite_toSet X) hcard
    (hcol.of_isSubhypergraph hsub)

/-- Under a hole-free realization of all `(h - 1)`-subsets of `X`, `trace H (X : Set V)` is not
polychromatic `2`-colorable. -/
theorem not_isPolychromaticColorable_two_trace_of_all_inter_realized {V : Type*} [Fintype V]
    [DecidableEq V] {h : ℕ} (hh : 1 ≤ h) {X : Finset V} (hX : X.card = 2 * h - 1)
    {G : Finset (Finset V)} (hreal : ∀ U ∈ X.powersetCard (h - 1), ∃ B ∈ G, B ∩ X = U)
    {H : Hypergraph V} (hH : {((Finset.univ \ B : Finset V) : Set V) | B ∈ G} ⊆ E(H)) :
    ¬ IsPolychromaticColorable (trace H (X : Set V)) 2 := by
  intro hcol
  exact not_isPolychromaticColorable_two_heavyPart_trace_of_all_inter_realized hh hX hreal hH
    (hcol.of_isSubhypergraph (isSubhypergraph_heavyPart _ _))

end CompleteTraceBarrier

section Problem2h

universe u

/-- Open problem asking whether uniformity `2 * h - 1` is best possible: does there exist
`h : ℕ` and a `2 * h`-uniform hypergraph `H` admitting no polychromatic `3`-coloring while every
`h`-heavy restricted subhypergraph of `H` is polychromatic `2`-colorable? -/
def Problem2hProp : Prop :=
  ∃ (h : ℕ) (V : Type u) (H : Hypergraph V),
    H.IsUniform (2 * h) ∧
    ¬ IsPolychromaticColorable H 3 ∧
    ∀ H' : Hypergraph V, IsRestrictedSubhypergraph H' H → IsHeavy H' h →
      IsPolychromaticColorable H' 2

/-- Definitional unfolding of `Problem2hProp`. -/
lemma problem2hProp_def :
    Problem2hProp.{u} ↔
      ∃ (h : ℕ) (V : Type u) (H : Hypergraph V),
        H.IsUniform (2 * h) ∧
        ¬ IsPolychromaticColorable H 3 ∧
        ∀ H' : Hypergraph V, IsRestrictedSubhypergraph H' H → IsHeavy H' h →
          IsPolychromaticColorable H' 2 := Iff.rfl

/-- No `0`-uniform hypergraph can satisfy the `2h`-problem conditions at `h = 0`: if every
`0`-heavy restricted subhypergraph is `2`-colorable, `H` itself is `2`-colorable, which forces
`E(H) = ∅` and hence `3`-colorability. -/
theorem problem2h_no_witness_zero {V : Type*} (H : Hypergraph V)
    (hu : H.IsUniform (2 * 0)) (hno3 : ¬ IsPolychromaticColorable H 3) :
    ¬ ∀ H' : Hypergraph V, IsRestrictedSubhypergraph H' H → IsHeavy H' 0 →
      IsPolychromaticColorable H' 2 := by
  intro h2
  obtain ⟨c, hc⟩ := h2 H (IsRestrictedSubhypergraph.refl H) (isHeavy_zero H)
  have hE : E(H) = ∅ := by
    ext e
    simp only [Set.mem_empty_iff_false, iff_false]
    intro he
    have he_card := hu.ncard_eq he
    rw [mul_zero] at he_card
    have he_emp : e = ∅ := ((Set.ncard_eq_zero (hu.finite_of_mem he)).mp he_card)
    subst he_emp
    obtain ⟨v, hv, _⟩ := hc ∅ he 0
    exact hv
  exact hno3 (isPolychromaticColorable_of_empty_edges (by decide) hE)

/-- No `2`-uniform hypergraph can satisfy the `2h`-problem conditions at `h = 1`: if `H` has no
polychromatic `3`-coloring, then `E(H)` is nonempty, and restricting to `{u}` for any vertex `u`
in an edge yields a `1`-heavy singleton edge that cannot be `2`-colored. -/
theorem problem2h_no_witness_one {V : Type*} (H : Hypergraph V)
    (hu : H.IsUniform (2 * 1)) (hno3 : ¬ IsPolychromaticColorable H 3) :
    ¬ ∀ H' : Hypergraph V, IsRestrictedSubhypergraph H' H → IsHeavy H' 1 →
      IsPolychromaticColorable H' 2 := by
  intro h2
  have hne : E(H).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hE
    exact hno3 (isPolychromaticColorable_of_empty_edges (by decide) hE)
  obtain ⟨e, he⟩ := hne
  have he_ne : e.Nonempty := (hu.hasNonemptyEdges (by decide)) e he
  obtain ⟨u, hu_e⟩ := he_ne
  let H' : Hypergraph V := heavyPart (trace H {u}) 1
  have hrest : IsRestrictedSubhypergraph H' H := by
    refine ⟨{u}, Set.singleton_subset_iff.mpr (H.subset_vertexSet_of_mem_edgeSet he hu_e), ?_⟩
    exact isSubhypergraph_heavyPart (trace H {u}) 1
  obtain ⟨c, hc⟩ := h2 H' hrest (isHeavy_heavyPart (trace H {u}) 1)
  have hmem : ({u} : Set V) ∈ E(H') := by
    rw [mem_heavyPart_edgeSet_iff]
    refine ⟨⟨e, he, ?_⟩, ?_⟩
    · ext v
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      exact ⟨fun hv ↦ hv.2, fun hv ↦ ⟨hv ▸ hu_e, hv⟩⟩
    · rw [Set.encard_singleton]
      exact le_rfl
  obtain ⟨v₀, hv₀, hc₀⟩ := hc {u} hmem 0
  obtain ⟨v₁, hv₁, hc₁⟩ := hc {u} hmem 1
  rw [Set.mem_singleton_iff] at hv₀ hv₁
  subst hv₀ hv₁
  exact absurd (hc₀.symm.trans hc₁) (by decide)

/-- `Problem2hProp` is equivalent to the existence of a witness with `2 ≤ h`. -/
theorem problem2hProp_iff_exists_ge_two :
    Problem2hProp.{u} ↔
      ∃ (h : ℕ), 2 ≤ h ∧ ∃ (V : Type u) (H : Hypergraph V),
        H.IsUniform (2 * h) ∧
        ¬ IsPolychromaticColorable H 3 ∧
        ∀ H' : Hypergraph V, IsRestrictedSubhypergraph H' H → IsHeavy H' h →
          IsPolychromaticColorable H' 2 := by
  constructor
  · rintro ⟨h, V, H, hu, hno3, h2⟩
    rcases h with _ | _ | k
    · exact absurd h2 (problem2h_no_witness_zero H hu hno3)
    · exact absurd h2 (problem2h_no_witness_one H hu hno3)
    · exact ⟨k + 2, by omega, V, H, hu, hno3, h2⟩
  · rintro ⟨h, -, V, H, hu, hno3, h2⟩
    exact ⟨h, V, H, hu, hno3, h2⟩

end Problem2h

section NonVacuityWitnesses

/-- Concrete barrier benchmark on `Fin 8` (`h = 2`, `c = 0`, `n = 8`, `m = 4`, block size `4`):
the complement hypergraph of all `4`-subsets of `Fin 8` is `4`-uniform, and on the `3`-element
subset `X = {0, 1, 2}` every `1`-subset is realized by a `4`-block, so `trace H X` contains
`(Hypergraph.completeUniform (Fin 8) 2).induce X` and is not polychromatic `2`-colorable. -/
theorem exists_complement_barrier_witness :
    ∃ H : Hypergraph (Fin 8),
      H.IsUniform 4 ∧
      ¬ IsPolychromaticColorable (heavyPart (trace H ({0, 1, 2} : Set (Fin 8))) 2) 2 ∧
      ¬ IsPolychromaticColorable (trace H ({0, 1, 2} : Set (Fin 8))) 2 := by
  let G : Finset (Finset (Fin 8)) := Finset.univ.powersetCard 4
  let X : Finset (Fin 8) := {0, 1, 2}
  let H : Hypergraph (Fin 8) :=
    { vertexSet := Set.univ
      edgeSet := {((Finset.univ \ B : Finset (Fin 8)) : Set (Fin 8)) | B ∈ G}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  have hV : Fintype.card (Fin 8) = 3 * 2 + 3 * 0 + 2 := by decide
  have hX : X.card = 2 * 2 - 1 := by decide
  have hu : H.IsUniform 4 := by
    refine isUniform_of_eq_complement_image (h := 2) (c := 0) hV (fun B hB ↦ ?_) rfl
    exact (Finset.mem_powersetCard.mp hB).2
  have hreal : ∀ U ∈ X.powersetCard (2 - 1), ∃ B ∈ G, B ∩ X = U := by
    intro U hU
    rw [Finset.mem_powersetCard] at hU
    have hcard := card_blocks_inter_eq (h := 2) (c := 0) (by decide) hV hX hU.1 hU.2
    have hpos : 0 < #((Finset.univ.powersetCard (2 + 2 * 0 + 2)).filter (fun B ↦ B ∩ X = U)) := by
      rw [hcard]
      decide
    obtain ⟨B, hB⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hB
    exact ⟨B, hB.1, hB.2⟩
  refine ⟨H, hu, ?_, ?_⟩
  · simpa [X] using not_isPolychromaticColorable_two_heavyPart_trace_of_all_inter_realized
      (h := 2) (by decide) hX hreal Set.Subset.rfl
  · simpa [X] using not_isPolychromaticColorable_two_trace_of_all_inter_realized
      (h := 2) (by decide) hX hreal Set.Subset.rfl

end NonVacuityWitnesses

end Papers.arxiv_2604_24412

end
