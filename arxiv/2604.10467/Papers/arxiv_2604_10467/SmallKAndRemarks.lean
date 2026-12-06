module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, "An Upper Bound on the Linear
   Turán Number of $k$-Crowns", arXiv:2604.10467, https://arxiv.org/abs/2604.10467. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_10467.CrownBound
public import Mathlib.Data.ZMod.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Remarks, Threshold Counterexamples, Figure 1, and Small-`k` Cases (`arXiv:2604.10467`)

This module formalizes Remarks 6 and 7 of Section 2, Figure 1 of Section 1, the `PG(2, 5)`
counterexample to the literal degree threshold `6` in Remark 7, the `n = 0` boundary check for
the strict inequality in Remark 6, and all results of Section 4 (`k ∈ {1, 2}`, corresponding to
loose paths `P_2^r` and `P_3^r`) of `arXiv:2604.10467`:

1. **Figure 1 (`main.tex:34-61`)**: `C_{1,3}^5` (`17` vertices, `4` edges, linear).
2. **Remark 6 (`main.tex:97-125`)**: algebra and strict comparison for `k = r ≥ 4` against the
   Zhang–Broersma–Wang `{C_{1,r}^r, C_{1,r}^*}` bound, monotonicity under adding `C_{1,r}^*`,
   non-strict chain for all `n : ℕ`, strict non-saturation `s < n` and strict chain for `1 ≤ n`
   (together with the `n = 0` counterexample `remark1_strict_lt_false_zero`), and the `r = 3`
   comparison.
3. **Remark 7 and `PG(2, 5)` counterexample (`main.tex:127-131`)**: repaired `k = 3` bound with
   threshold `2 * r` recovering Theorem 4 (`remark2_repaired`,
   `linearExtremalNumber_crown_three_repaired`, `linearExtremalNumber_crown_three_le`), and
   `pg25Hypergraph` on `ZMod 31` falsifying the literal threshold `6` stated at `main.tex:130`.
4. **Section 4 (`main.tex:262-320`)**: exact extremal formula `ex_r^{lin}(n, P_2^r) = ⌊n / r⌋` via
   `matchingHypergraph`, the `P_3^r` bound `ex_r^{lin}(n, P_3^r) ≤ n - s`, and the Claim that
   equality `#H.edges = n - s` cannot hold when `r ≥ 3` and `s > 0`.

## Main declarations

- `Papers.arxiv_2604_10467.figure1_card_vertices`,
  `Papers.arxiv_2604_10467.figure1_card_edges`,
  `Papers.arxiv_2604_10467.figure1_isLinear`
- `Papers.arxiv_2604_10467.highDegCount_lt_card_of_not_embeds`,
  `Papers.arxiv_2604_10467.remark1_diff_identity`,
  `Papers.arxiv_2604_10467.remark1_strict_lt_false_zero`,
  `Papers.arxiv_2604_10467.remark1_strict_lt`,
  `Papers.arxiv_2604_10467.linearTuranNumber_crown_auxStarCrown_le`,
  `Papers.arxiv_2604_10467.remark1_chain_le`,
  `Papers.arxiv_2604_10467.remark1_chain`,
  `Papers.arxiv_2604_10467.remark1_three_strict_lt`
- `Papers.arxiv_2604_10467.remark2_repaired`,
  `Papers.arxiv_2604_10467.linearExtremalNumber_crown_three_repaired`,
  `Papers.arxiv_2604_10467.linearExtremalNumber_crown_three_le`,
  `Papers.arxiv_2604_10467.pg25Hypergraph`,
  `Papers.arxiv_2604_10467.remark2_literal_threshold_six_false`,
  `Papers.arxiv_2604_10467.linearExtremalNumber_crown_six_three_31`,
  `Papers.arxiv_2604_10467.remark2_literal_threshold_six_false_extremal`
- `Papers.arxiv_2604_10467.matchingHypergraph`,
  `Papers.arxiv_2604_10467.linearExtremalNumber_loosePath_two_eq_div`,
  `Papers.arxiv_2604_10467.card_edges_le_sub_of_not_embeds_loosePath_three`,
  `Papers.arxiv_2604_10467.mem_of_mem_incEdges_of_mem_edge_of_not_embeds_loosePath_three`,
  `Papers.arxiv_2604_10467.card_edges_lt_sub_of_not_embeds_loosePath_three`,
  `Papers.arxiv_2604_10467.starHypergraph`,
  `Papers.arxiv_2604_10467.not_embeds_loosePath_three_starHypergraph`

## Source correspondence

- `main.tex`:
  - Section 1 Figure 1 (`main.tex:34-61`): `figure1_card_vertices`, `figure1_card_edges`,
    `figure1_isLinear`.
  - Section 2 Remark 6 (`main.tex:97-125`): `remark1_diff_identity`, `remark1_le`,
    `remark1_strict_lt_false_zero`, `remark1_strict_lt`,
    `linearTuranNumber_crown_auxStarCrown_le`, `remark1_chain_le`, `remark1_chain`,
    `remark1_three_strict_lt`.
  - Section 2 Remark 7 (`main.tex:127-131`): `remark2_repaired`,
    `linearExtremalNumber_crown_three_repaired`, `linearExtremalNumber_crown_three_le`.
  - Section 4 Remark 12 (`main.tex:262-277`): `linearExtremalNumber_loosePath_two_eq_crown`,
    `highDegCount_two_eq_zero_of_not_embeds_loosePath_two`, `matchingHypergraph`,
    `linearExtremalNumber_loosePath_two_eq_div`.
  - Section 4 Remark 13 (`main.tex:279-320`): `linearExtremalNumber_loosePath_three_eq_crown`,
    `card_edges_le_sub_of_not_embeds_loosePath_three`,
    `card_edges_lt_sub_of_not_embeds_loosePath_three`.

## Formalization Notes

- `main.tex:107-120` (Remark 6) states the strict inequality
  `((r - 1)^2 + 1)(n - s)/r < r(r - 2)(n - s)/(r - 1)` for `r ≥ 4` without writing `1 ≤ n`.
  At `n = 0`, `s = 0` and both sides equal `0`, so the strict inequality fails
  (`remark1_strict_lt_false_zero`), while the non-strict chain holds for all `n : ℕ`
  (`remark1_chain_le`). Under the standard nonempty-vertex-set hypothesis `1 ≤ n`, we have
  `s < n` (`highDegCount_lt_card_of_not_embeds`) and the strict inequality chain holds
  (`remark1_chain`).
- `main.tex:130` (Remark 7) writes "degree at least $6$" when specializing Theorem 5 to `k = 3`;
  the true threshold is `(3 - 1)(r - 1) + 2 = 2r` (which equals `6` only at `r = 3`).
  `pg25Hypergraph` (`PG(2, 5)`, `r = 6`, `n = 31`, `31` lines) is linear and `C_{1,3}^6`-free
  with every vertex of degree `6`, falsifying the literal threshold-`6` bound
  (`remark2_literal_threshold_six_false`), whereas `remark2_repaired` and
  `linearExtremalNumber_crown_three_repaired` prove the intended bound using `2 * r`.
-/

public section

open Finset TauCeti UniformHypergraph

namespace Papers.arxiv_2604_10467

section Figure1

/-- The `5`-uniform `3`-crown `C_{1,3}^5` has `17` vertices. -/
theorem figure1_card_vertices : Fintype.card (CrownVertex 5 3) = 17 := by
  rw [card_crownVertex]

/-- The `5`-uniform `3`-crown `C_{1,3}^5` has `4` hyperedges. -/
theorem figure1_card_edges : #(crownHypergraph 5 3 (by omega) (by omega)).edges = 4 := by
  rw [card_edges_crownHypergraph]

/-- The `5`-uniform `3`-crown `C_{1,3}^5` is a linear `5`-uniform hypergraph. -/
theorem figure1_isLinear : (crownHypergraph 5 3 (by omega) (by omega)).IsLinear :=
  isLinear_crownHypergraph 5 3 (by omega) (by omega)

end Figure1

section Remark1

/-- For any nonempty finite vertex type `V` (`1 ≤ |V|`), `2 ≤ r`, and `1 ≤ k ≤ r`, any
`C_{1,k}^r`-free linear `r`-uniform hypergraph `H` satisfies `s < |V|`, where
`s = highDegCount H ((k - 1) * (r - 1) + 2)`. -/
theorem highDegCount_lt_card_of_not_embeds {V : Type*} [Fintype V] [DecidableEq V] {r k : ℕ}
    (hr : 2 ≤ r) (hk1 : 1 ≤ k) (hk : k ≤ r) (hV : 1 ≤ Fintype.card V)
    {H : UniformHypergraph r V} (hH : H.IsLinear)
    (hfree : ¬ (crownHypergraph r k hr hk).Embeds H) :
    highDegCount H ((k - 1) * (r - 1) + 2) < Fintype.card V := by
  by_contra hge
  have hle : Fintype.card V ≤ highDegCount H ((k - 1) * (r - 1) + 2) := by omega
  have hmul := card_edges_mul_le_crown_bound hr hk1 hk hH hfree
  have hsub : Fintype.card V - highDegCount H ((k - 1) * (r - 1) + 2) = 0 := by omega
  rw [hsub, mul_zero] at hmul
  have hedges0 : #H.edges = 0 := by
    rcases Nat.mul_eq_zero.mp (Nat.le_zero.mp hmul) with h0 | h0
    · omega
    · exact h0
  have hemp : H.edges = ∅ := card_eq_zero.mp hedges0
  have hzero : ∀ v : V, H.degree v = 0 := fun v ↦ by
    simp [degree_def, incEdges_def, hemp]
  have hs0 : highDegCount H ((k - 1) * (r - 1) + 2) = 0 := by
    rw [highDegCount_def, card_eq_zero, filter_eq_empty_iff]
    intro v _
    rw [hzero v]
    omega
  omega

/-- Algebraic difference identity comparing `r * (r - 2) * (n - s) / (r - 1)` against
`((r - 1)^2 + 1) * (n - s) / r` for `2 ≤ r`. -/
theorem remark1_diff_identity {r n s : ℕ} (hr : 2 ≤ r) :
    (r : ℝ) * ((r : ℝ) - 2) * ((n - s : ℕ) : ℝ) / ((r : ℝ) - 1) -
        (((r - 1) ^ 2 + 1 : ℕ) : ℝ) * ((n - s : ℕ) : ℝ) / (r : ℝ) =
      ((n - s : ℕ) : ℝ) * ((r : ℝ) ^ 2 - 4 * (r : ℝ) + 2) / ((r : ℝ) * ((r : ℝ) - 1)) := by
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hr1 : (r : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hcast : (((r - 1) ^ 2 + 1 : ℕ) : ℝ) = ((r : ℝ) - 1) ^ 2 + 1 := by
    push_cast [show 1 ≤ r by omega]
    ring
  rw [hcast]
  field_simp [hr0, hr1]
  ring

/-- Non-strict comparison of `((r - 1)^2 + 1) * (n - s) / r` and `r * (r - 2) * (n - s) / (r - 1)`
for all `4 ≤ r` and all `n, s : ℕ`. -/
theorem remark1_le {r n s : ℕ} (hr : 4 ≤ r) :
    (((r - 1) ^ 2 + 1 : ℕ) : ℝ) * ((n - s : ℕ) : ℝ) / (r : ℝ) ≤
      (r : ℝ) * ((r : ℝ) - 2) * ((n - s : ℕ) : ℝ) / ((r : ℝ) - 1) := by
  have hdiff := remark1_diff_identity (n := n) (s := s) (by omega : 2 ≤ r)
  have hpoly : 0 ≤ (r : ℝ) ^ 2 - 4 * (r : ℝ) + 2 := by
    have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hden : 0 < (r : ℝ) * ((r : ℝ) - 1) := by
    have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hnonneg : 0 ≤ ((n - s : ℕ) : ℝ) * ((r : ℝ) ^ 2 - 4 * (r : ℝ) + 2) /
      ((r : ℝ) * ((r : ℝ) - 1)) := by
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hpoly) hden.le
  linarith

/-- At `n = 0`, both sides of the Remark 6 comparison equal `0`, so the strict inequality `<`
fails without `1 ≤ n` (or `s < n`). -/
theorem remark1_strict_lt_false_zero {r s : ℕ} :
    ¬ ((((r - 1) ^ 2 + 1 : ℕ) : ℝ) * ((0 - s : ℕ) : ℝ) / (r : ℝ) <
      (r : ℝ) * ((r : ℝ) - 2) * ((0 - s : ℕ) : ℝ) / ((r : ℝ) - 1)) := by
  simp

/-- Strict comparison `((r - 1)^2 + 1) * (n - s) / r < r * (r - 2) * (n - s) / (r - 1)` for
`4 ≤ r` and `s < n`. -/
theorem remark1_strict_lt {r n s : ℕ} (hr : 4 ≤ r) (hsn : s < n) :
    (((r - 1) ^ 2 + 1 : ℕ) : ℝ) * ((n - s : ℕ) : ℝ) / (r : ℝ) <
      (r : ℝ) * ((r : ℝ) - 2) * ((n - s : ℕ) : ℝ) / ((r : ℝ) - 1) := by
  have hdiff := remark1_diff_identity (n := n) (s := s) (by omega : 2 ≤ r)
  have hpoly : 0 < (r : ℝ) ^ 2 - 4 * (r : ℝ) + 2 := by
    have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hden : 0 < (r : ℝ) * ((r : ℝ) - 1) := by
    have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hns : (0 : ℝ) < ((n - s : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hsn
  have hpos : 0 < ((n - s : ℕ) : ℝ) * ((r : ℝ) ^ 2 - 4 * (r : ℝ) + 2) /
      ((r : ℝ) * ((r : ℝ) - 1)) :=
    div_pos (mul_pos hns hpoly) hden
  linarith

/-- Every `{C_{1,r}^r, C_{1,r}^*}`-free linear `r`-uniform hypergraph is `C_{1,r}^r`-free. -/
theorem remark1_free_pair_implies_free_crown {V : Type*} [DecidableEq V] {r : ℕ} (hr : 3 ≤ r)
    {H : UniformHypergraph r V}
    (hfree : ¬ (crownHypergraph r r (by omega) le_rfl).Embeds H ∧
      ¬ (auxStarCrownHypergraph r hr).Embeds H) :
    ¬ (crownHypergraph r r (by omega) le_rfl).Embeds H :=
  hfree.1

/-- Monotonicity of the linear Turán number under omitting the auxiliary configuration `C_{1,r}^*`:
`ex_r^{lin}(n, {C_{1,r}^r, C_{1,r}^*}) ≤ ex_r^{lin}(n, C_{1,r}^r)` for `3 ≤ r`. -/
theorem linearTuranNumber_crown_auxStarCrown_le {r : ℕ} (hr : 3 ≤ r) (n : ℕ) :
    linearTuranNumber r
        (singletonFamily (crownHypergraph r r (by omega) le_rfl) ∪
          singletonFamily (auxStarCrownHypergraph r hr)) n ≤
      linearExtremalNumber (crownHypergraph r r (by omega) le_rfl) n := by
  rw [linearExtremalNumber_def]
  exact linearTuranNumber_mono_family Set.subset_union_left n

/-- Non-strict improvement chain for `k = r ≥ 4` and all `n : ℕ` (including `n = 0`): an extremal
`C_{1,r}^r`-free linear hypergraph `H` on `Fin n` satisfies
`ex_r^{lin}(n, {C_{1,r}^r, C_{1,r}^*}) ≤ ex_r^{lin}(n, C_{1,r}^r) ≤
((r - 1)^2 + 1)(n - s)/r ≤ r(r - 2)(n - s)/(r - 1)`, where `s = highDegCount H ((r - 1)^2 + 2)`. -/
theorem remark1_chain_le {r : ℕ} (hr : 4 ≤ r) (n : ℕ) :
    ∃ H : UniformHypergraph r (Fin n),
      H.IsLinear ∧ ¬ (crownHypergraph r r (by omega) le_rfl).Embeds H ∧
      #H.edges = linearExtremalNumber (crownHypergraph r r (by omega) le_rfl) n ∧
      (linearTuranNumber r
          (singletonFamily (crownHypergraph r r (by omega) le_rfl) ∪
            singletonFamily (auxStarCrownHypergraph r (by omega : 3 ≤ r))) n : ℝ) ≤
        (linearExtremalNumber (crownHypergraph r r (by omega) le_rfl) n : ℝ) ∧
      (linearExtremalNumber (crownHypergraph r r (by omega) le_rfl) n : ℝ) ≤
        (((r - 1) ^ 2 + 1 : ℕ) : ℝ) *
          ((n - highDegCount H ((r - 1) ^ 2 + 2) : ℕ) : ℝ) / (r : ℝ) ∧
      (((r - 1) ^ 2 + 1 : ℕ) : ℝ) *
          ((n - highDegCount H ((r - 1) ^ 2 + 2) : ℕ) : ℝ) / (r : ℝ) ≤
        (r : ℝ) * ((r : ℝ) - 2) *
          ((n - highDegCount H ((r - 1) ^ 2 + 2) : ℕ) : ℝ) / ((r : ℝ) - 1) := by
  obtain ⟨H, hH, hfree, hatt, hbound⟩ :=
    linearExtremalNumber_crown_le (r := r) (k := r) (by omega) (by omega) le_rfl n
  have hmono :
      (linearTuranNumber r
          (singletonFamily (crownHypergraph r r (by omega) le_rfl) ∪
            singletonFamily (auxStarCrownHypergraph r (by omega : 3 ≤ r))) n : ℝ) ≤
        (linearExtremalNumber (crownHypergraph r r (by omega) le_rfl) n : ℝ) := by
    exact_mod_cast linearTuranNumber_crown_auxStarCrown_le (by omega : 3 ≤ r) n
  have hbound' :
      (linearExtremalNumber (crownHypergraph r r (by omega) le_rfl) n : ℝ) ≤
        (((r - 1) ^ 2 + 1 : ℕ) : ℝ) *
          ((n - highDegCount H ((r - 1) ^ 2 + 2) : ℕ) : ℝ) / (r : ℝ) := by
    simpa only [show (r - 1) * (r - 1) + 1 = (r - 1) ^ 2 + 1 by ring,
      show (r - 1) * (r - 1) + 2 = (r - 1) ^ 2 + 2 by ring] using hbound
  exact ⟨H, hH, hfree, hatt, hmono, hbound', remark1_le hr⟩

/-- Full improvement chain for `k = r ≥ 4` and `1 ≤ n`: an extremal `C_{1,r}^r`-free linear
hypergraph `H` on `Fin n` satisfies `ex_r^{lin}(n, {C_{1,r}^r, C_{1,r}^*}) ≤
ex_r^{lin}(n, C_{1,r}^r) ≤ ((r - 1)^2 + 1)(n - s)/r < r(r - 2)(n - s)/(r - 1)`, where
`s = highDegCount H ((r - 1)^2 + 2)`. -/
theorem remark1_chain {r n : ℕ} (hr : 4 ≤ r) (hn : 1 ≤ n) :
    ∃ H : UniformHypergraph r (Fin n),
      H.IsLinear ∧ ¬ (crownHypergraph r r (by omega) le_rfl).Embeds H ∧
      #H.edges = linearExtremalNumber (crownHypergraph r r (by omega) le_rfl) n ∧
      (linearTuranNumber r
          (singletonFamily (crownHypergraph r r (by omega) le_rfl) ∪
            singletonFamily (auxStarCrownHypergraph r (by omega : 3 ≤ r))) n : ℝ) ≤
        (linearExtremalNumber (crownHypergraph r r (by omega) le_rfl) n : ℝ) ∧
      (linearExtremalNumber (crownHypergraph r r (by omega) le_rfl) n : ℝ) ≤
        (((r - 1) ^ 2 + 1 : ℕ) : ℝ) *
          ((n - highDegCount H ((r - 1) ^ 2 + 2) : ℕ) : ℝ) / (r : ℝ) ∧
      (((r - 1) ^ 2 + 1 : ℕ) : ℝ) *
          ((n - highDegCount H ((r - 1) ^ 2 + 2) : ℕ) : ℝ) / (r : ℝ) <
        (r : ℝ) * ((r : ℝ) - 2) *
          ((n - highDegCount H ((r - 1) ^ 2 + 2) : ℕ) : ℝ) / ((r : ℝ) - 1) := by
  obtain ⟨H, hH, hfree, hatt, hbound⟩ :=
    linearExtremalNumber_crown_le (r := r) (k := r) (by omega) (by omega) le_rfl n
  have hmono :
      (linearTuranNumber r
          (singletonFamily (crownHypergraph r r (by omega) le_rfl) ∪
            singletonFamily (auxStarCrownHypergraph r (by omega : 3 ≤ r))) n : ℝ) ≤
        (linearExtremalNumber (crownHypergraph r r (by omega) le_rfl) n : ℝ) := by
    exact_mod_cast linearTuranNumber_crown_auxStarCrown_le (by omega : 3 ≤ r) n
  have hlt_n : highDegCount H ((r - 1) ^ 2 + 2) < n := by
    have hlt := highDegCount_lt_card_of_not_embeds (by omega : 2 ≤ r) (by omega : 1 ≤ r) le_rfl
      (by simpa using hn) hH hfree
    simpa only [Fintype.card_fin, show (r - 1) * (r - 1) + 2 = (r - 1) ^ 2 + 2 by ring] using hlt
  have hbound' :
      (linearExtremalNumber (crownHypergraph r r (by omega) le_rfl) n : ℝ) ≤
        (((r - 1) ^ 2 + 1 : ℕ) : ℝ) *
          ((n - highDegCount H ((r - 1) ^ 2 + 2) : ℕ) : ℝ) / (r : ℝ) := by
    simpa only [show (r - 1) * (r - 1) + 1 = (r - 1) ^ 2 + 1 by ring,
      show (r - 1) * (r - 1) + 2 = (r - 1) ^ 2 + 2 by ring] using hbound
  exact ⟨H, hH, hfree, hatt, hmono, hbound', remark1_strict_lt hr hlt_n⟩

/-- Strict comparison `3 * (n - s) / 2 < ((3 - 1)^2 + 1) * (n - s) / 3` at `r = 3` whenever
`s < n`. -/
theorem remark1_three_strict_lt {n s : ℕ} (hsn : s < n) :
    (3 : ℝ) * ((n - s : ℕ) : ℝ) / 2 <
      (((3 - 1) ^ 2 + 1 : ℕ) : ℝ) * ((n - s : ℕ) : ℝ) / 3 := by
  have hns : (0 : ℝ) < ((n - s : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hsn
  norm_num
  linarith

end Remark1

section Remark2

/-- Corrected `k = 3` specialization for `3 ≤ r`: using the exact degree threshold `2 * r`, every
`C_{1,3}^r`-free linear `r`-uniform hypergraph `H` satisfies
`#H.edges ≤ (2 * r - 1) * (|V| - highDegCount H (2 * r)) / r ≤ (2 * r - 1) * |V| / r`. -/
theorem remark2_repaired {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (hr : 3 ≤ r)
    {H : UniformHypergraph r V} (hH : H.IsLinear)
    (hfree : ¬ (crownHypergraph r 3 (by omega) hr).Embeds H) :
    (#H.edges : ℝ) ≤
        ((2 * r - 1 : ℕ) : ℝ) * ((Fintype.card V - highDegCount H (2 * r) : ℕ) : ℝ) / (r : ℝ) ∧
      ((2 * r - 1 : ℕ) : ℝ) * ((Fintype.card V - highDegCount H (2 * r) : ℕ) : ℝ) / (r : ℝ) ≤
        ((2 * r - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) / (r : ℝ) := by
  have hbound := card_edges_le_crown_bound (by omega : 2 ≤ r) (by omega : 1 ≤ 3) hr hH hfree
  have h1 : (3 - 1) * (r - 1) + 1 = 2 * r - 1 := by omega
  have h2 : (3 - 1) * (r - 1) + 2 = 2 * r := by omega
  rw [h1, h2] at hbound
  refine ⟨hbound, ?_⟩
  have hsub : ((Fintype.card V - highDegCount H (2 * r) : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Nat.sub_le (Fintype.card V) _
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- Corrected `k = 3` extremal-number chain for `3 ≤ r`: there exists an extremal `C_{1,3}^r`-free
linear `r`-uniform hypergraph `H` on `Fin n` attaining `ex_r^{lin}(n, C_{1,3}^r)` such that
`ex_r^{lin}(n, C_{1,3}^r) ≤ (2 * r - 1) * (n - highDegCount H (2 * r)) / r ≤
(2 * r - 1) * n / r`. -/
theorem linearExtremalNumber_crown_three_repaired {r : ℕ} (hr : 3 ≤ r) (n : ℕ) :
    ∃ H : UniformHypergraph r (Fin n),
      H.IsLinear ∧ ¬ (crownHypergraph r 3 (by omega) hr).Embeds H ∧
      #H.edges = linearExtremalNumber (crownHypergraph r 3 (by omega) hr) n ∧
      (linearExtremalNumber (crownHypergraph r 3 (by omega) hr) n : ℝ) ≤
        ((2 * r - 1 : ℕ) : ℝ) * ((n - highDegCount H (2 * r) : ℕ) : ℝ) / (r : ℝ) ∧
      ((2 * r - 1 : ℕ) : ℝ) * ((n - highDegCount H (2 * r) : ℕ) : ℝ) / (r : ℝ) ≤
        ((2 * r - 1 : ℕ) : ℝ) * (n : ℝ) / (r : ℝ) := by
  obtain ⟨H, hH, hfree, hatt, _⟩ :=
    linearExtremalNumber_crown_le (r := r) (k := 3) (by omega) (by omega) hr n
  have hr2 := remark2_repaired hr hH hfree
  rw [hatt, Fintype.card_fin] at hr2
  exact ⟨H, hH, hfree, hatt, hr2.1, hr2.2⟩

/-- Upper bound `ex_r^{lin}(n, C_{1,3}^r) ≤ (2 * r - 1) * n / r` for `3 ≤ r`. -/
theorem linearExtremalNumber_crown_three_le {r : ℕ} (hr : 3 ≤ r) (n : ℕ) :
    (linearExtremalNumber (crownHypergraph r 3 (by omega) hr) n : ℝ) ≤
      ((2 * r - 1 : ℕ) : ℝ) * (n : ℝ) / (r : ℝ) := by
  have h := linearExtremalNumber_crown_le_pure_n (r := r) (k := 3) (by omega) (by omega) hr n
  rwa [show (3 - 1) * (r - 1) + 1 = 2 * r - 1 by omega] at h

private def pg25Base : Finset (ZMod 31) := {0, 1, 3, 8, 12, 18}

private def pg25Edge (i : ZMod 31) : Finset (ZMod 31) :=
  pg25Base.map (Equiv.addRight i).toEmbedding

private lemma pg25Edge_def (i : ZMod 31) :
    pg25Edge i = pg25Base.map (Equiv.addRight i).toEmbedding := rfl

private lemma card_pg25Base : #pg25Base = 6 := by decide

private lemma card_pg25Edge (i : ZMod 31) : #(pg25Edge i) = 6 := by
  rw [pg25Edge_def, card_map, card_pg25Base]

private lemma card_inter_pg25Base_pg25Edge :
    ∀ d : ZMod 31, d ≠ 0 → #(pg25Base ∩ pg25Edge d) = 1 := by
  decide

private lemma card_inter_pg25Edge (i₁ i₂ : ZMod 31) (hne : i₁ ≠ i₂) :
    #(pg25Edge i₁ ∩ pg25Edge i₂) = 1 := by
  let σ : ZMod 31 ≃ ZMod 31 := Equiv.addRight (-i₁)
  have h1 : (pg25Edge i₁).map σ.toEmbedding = pg25Base := by
    rw [pg25Edge_def, Finset.map_map]
    convert Finset.map_refl (s := pg25Base)
    ext x
    simp [σ]
  have h2 : (pg25Edge i₂).map σ.toEmbedding = pg25Edge (i₂ - i₁) := by
    rw [pg25Edge_def, pg25Edge_def, Finset.map_map]
    congr 1
    ext x
    simp [σ, sub_eq_add_neg, add_assoc]
  have hmap : (pg25Edge i₁ ∩ pg25Edge i₂).map σ.toEmbedding =
      pg25Base ∩ pg25Edge (i₂ - i₁) := by
    rw [Finset.map_inter, h1, h2]
  have hd : i₂ - i₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [← card_map σ.toEmbedding, hmap, card_inter_pg25Base_pg25Edge _ hd]

private lemma pg25Edge_injective : Function.Injective pg25Edge := by
  intro i₁ i₂ hEq
  by_contra hne
  have h1 := card_inter_pg25Edge i₁ i₂ hne
  rw [hEq, inter_self, card_pg25Edge] at h1
  omega

/-- Projective plane `PG(2, 5)` on `ZMod 31` generated by the cyclic difference set
`{0, 1, 3, 8, 12, 18} (mod 31)`: a `6`-regular, `6`-uniform linear hypergraph on `31` vertices
with `31` pairwise-intersecting hyperedges. -/
def pg25Hypergraph : UniformHypergraph 6 (ZMod 31) where
  edges := univ.image pg25Edge
  edge_card _ he := by
    rcases mem_image.mp he with ⟨i, _, rfl⟩
    exact card_pg25Edge i

private lemma edges_pg25Hypergraph : pg25Hypergraph.edges = univ.image pg25Edge := rfl

private lemma mem_edges_pg25Hypergraph_iff {e : Finset (ZMod 31)} :
    e ∈ pg25Hypergraph.edges ↔ ∃ i : ZMod 31, pg25Edge i = e := by
  simp [edges_pg25Hypergraph]

/-- The projective plane `pg25Hypergraph` (`PG(2, 5)`) has `31` hyperedges. -/
theorem card_edges_pg25Hypergraph : #pg25Hypergraph.edges = 31 := by
  rw [edges_pg25Hypergraph, card_image_of_injective _ pg25Edge_injective, card_univ, ZMod.card]

/-- The projective plane `pg25Hypergraph` (`PG(2, 5)`) is a linear `6`-uniform hypergraph. -/
theorem isLinear_pg25Hypergraph : pg25Hypergraph.IsLinear := by
  rw [isLinear_iff_card_inter_le_one]
  intro e₁ he₁ e₂ he₂ hne
  rcases mem_edges_pg25Hypergraph_iff.mp he₁ with ⟨i₁, rfl⟩
  rcases mem_edges_pg25Hypergraph_iff.mp he₂ with ⟨i₂, rfl⟩
  have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg pg25Edge h)
  rw [card_inter_pg25Edge i₁ i₂ hi]

/-- Any two hyperedges of `pg25Hypergraph` intersect nonemptily. -/
theorem pg25Hypergraph_edges_intersect :
    ∀ e₁ ∈ pg25Hypergraph.edges, ∀ e₂ ∈ pg25Hypergraph.edges, (e₁ ∩ e₂).Nonempty := by
  intro e₁ he₁ e₂ he₂
  rcases mem_edges_pg25Hypergraph_iff.mp he₁ with ⟨i₁, rfl⟩
  rcases mem_edges_pg25Hypergraph_iff.mp he₂ with ⟨i₂, rfl⟩
  by_cases hi : i₁ = i₂
  · subst hi
    rw [inter_self]
    exact card_pos.mp (by rw [card_pg25Edge]; omega)
  · exact card_pos.mp (by rw [card_inter_pg25Edge i₁ i₂ hi]; omega)

/-- Because all hyperedges of `pg25Hypergraph` pairwise intersect, `C_{1,3}^6` does not embed into
`pg25Hypergraph`. -/
theorem not_embeds_crown_six_three_pg25 :
    ¬ (crownHypergraph 6 3 (by omega) (by omega)).Embeds pg25Hypergraph := by
  intro hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  have he0 : (crownLeafEdge 6 3 (by omega) 0).image f ∈ pg25Hypergraph.edges :=
    hfhom.image_mem ((mem_edges_crownHypergraph_iff (by omega) (by omega)).mpr (Or.inr ⟨0, rfl⟩))
  have he1 : (crownLeafEdge 6 3 (by omega) 1).image f ∈ pg25Hypergraph.edges :=
    hfhom.image_mem ((mem_edges_crownHypergraph_iff (by omega) (by omega)).mpr (Or.inr ⟨1, rfl⟩))
  have hdisj : Disjoint
      ((crownLeafEdge 6 3 (by omega) 0).image f)
      ((crownLeafEdge 6 3 (by omega) 1).image f) := by
    rw [Finset.disjoint_left]
    intro y hy₀ hy₁
    rcases mem_image.mp hy₀ with ⟨x₀, hx₀, rfl⟩
    rcases mem_image.mp hy₁ with ⟨x₁, hx₁, hEq⟩
    obtain rfl := hfinj hEq.symm
    exact Finset.disjoint_left.mp
      (disjoint_crownLeafEdge (r := 6) (k := 3) (by omega) (by decide : (0 : Fin 3) ≠ 1))
      hx₀ hx₁
  obtain ⟨y, hy⟩ := pg25Hypergraph_edges_intersect _ he0 _ he1
  rcases mem_inter.mp hy with ⟨hy₀, hy₁⟩
  exact Finset.disjoint_left.mp hdisj hy₀ hy₁

/-- Every vertex of `pg25Hypergraph` has degree `6`. -/
theorem degree_pg25Hypergraph (v : ZMod 31) : pg25Hypergraph.degree v = 6 := by
  rw [degree_def, incEdges_def]
  have heq : pg25Hypergraph.edges.filter (v ∈ ·) =
      (pg25Base.image (fun b : ZMod 31 ↦ v - b)).image pg25Edge := by
    ext e
    simp only [mem_filter, mem_edges_pg25Hypergraph_iff, mem_image]
    constructor
    · rintro ⟨⟨i, rfl⟩, hvi⟩
      rw [pg25Edge_def, mem_map] at hvi
      rcases hvi with ⟨b, hb, hbi⟩
      change b + i = v at hbi
      refine ⟨i, ⟨b, hb, ?_⟩, rfl⟩
      rw [← hbi]
      ring
    · rintro ⟨i, ⟨b, hb, hbi⟩, rfl⟩
      refine ⟨⟨i, rfl⟩, ?_⟩
      rw [pg25Edge_def, mem_map]
      refine ⟨b, hb, ?_⟩
      change b + i = v
      rw [← hbi]
      ring
  rw [heq, card_image_of_injective _ pg25Edge_injective,
    card_image_of_injective _ (fun _ _ h ↦ sub_right_injective h), card_pg25Base]

/-- All `31` vertices of `pg25Hypergraph` have degree at least `6`. -/
theorem highDegCount_pg25Hypergraph_six : highDegCount pg25Hypergraph 6 = 31 := by
  rw [highDegCount_def]
  have hall : univ.filter (fun v : ZMod 31 ↦ 6 ≤ pg25Hypergraph.degree v) = univ := by
    ext v
    simp [degree_pg25Hypergraph v]
  rw [hall, card_univ, ZMod.card]

/-- Counterexample showing that at `r = 6`, replacing the degree threshold `2 * r = 12` by `6`
in the `k = 3` edge bound yields `31 ≤ 0`, which is false for `pg25Hypergraph`. -/
theorem remark2_literal_threshold_six_false :
    ¬ (#pg25Hypergraph.edges : ℝ) ≤
      ((2 * 6 - 1 : ℕ) : ℝ) *
        ((Fintype.card (ZMod 31) - highDegCount pg25Hypergraph 6 : ℕ) : ℝ) / (6 : ℝ) := by
  rw [card_edges_pg25Hypergraph, ZMod.card, highDegCount_pg25Hypergraph_six]
  norm_num

private lemma not_embeds_crown_six_three_pg25_mapEquiv (e : ZMod 31 ≃ Fin 31) :
    ¬ (crownHypergraph 6 3 (by omega) (by omega)).Embeds (pg25Hypergraph.mapEquiv e) := by
  intro hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  exact not_embeds_crown_six_three_pg25
    ((pg25Hypergraph.isoMapEquiv e).symm.isInducedEmbed.isEmbed.comp hf).embeds

/-- Exact extremal number `ex_6^{lin}(31, C_{1,3}^6) = 31`, attained by `pg25Hypergraph`. -/
theorem linearExtremalNumber_crown_six_three_31 :
    linearExtremalNumber (crownHypergraph 6 3 (by omega) (by omega)) 31 = 31 := by
  apply le_antisymm
  · have hmul := linearExtremalNumber_mul_choose_two_le
      (crownHypergraph 6 3 (by omega) (by omega)) 31
    norm_num [Nat.choose] at hmul
    omega
  · let e : ZMod 31 ≃ Fin 31 := Fintype.equivFin (ZMod 31)
    let H : UniformHypergraph 6 (Fin 31) := pg25Hypergraph.mapEquiv e
    have hH : H.IsLinear := (isLinear_mapEquiv e pg25Hypergraph).mpr isLinear_pg25Hypergraph
    have hfree := not_embeds_crown_six_three_pg25_mapEquiv e
    have hcard : 31 ≤ #H.edges := by
      rw [card_edges_mapEquiv, card_edges_pg25Hypergraph]
    exact le_linearExtremalNumber_of_exists ⟨H, hH, hfree, hcard⟩

/-- Any linear `6`-uniform hypergraph `H` on `Fin 31` attaining
`linearExtremalNumber (crownHypergraph 6 3 _ _) 31` forms a Steiner `2`-design `S(2, 6, 31)`,
hence is `6`-regular with `highDegCount H 6 = 31`, so the literal threshold `6` bound fails for
every extremal `H` at `r = 6, n = 31` (and such an extremal `H` exists via `pg25Hypergraph`). -/
theorem remark2_literal_threshold_six_false_extremal :
    (∃ H : UniformHypergraph 6 (Fin 31),
      H.IsLinear ∧ ¬ (crownHypergraph 6 3 (by omega) (by omega)).Embeds H ∧
      #H.edges = linearExtremalNumber (crownHypergraph 6 3 (by omega) (by omega)) 31) ∧
    ∀ H : UniformHypergraph 6 (Fin 31),
      H.IsLinear →
      #H.edges = linearExtremalNumber (crownHypergraph 6 3 (by omega) (by omega)) 31 →
      ¬ (linearExtremalNumber (crownHypergraph 6 3 (by omega) (by omega)) 31 : ℝ) ≤
        ((2 * 6 - 1 : ℕ) : ℝ) * ((31 - highDegCount H 6 : ℕ) : ℝ) / (6 : ℝ) := by
  refine ⟨?_, ?_⟩
  · let e : ZMod 31 ≃ Fin 31 := Fintype.equivFin (ZMod 31)
    let H : UniformHypergraph 6 (Fin 31) := pg25Hypergraph.mapEquiv e
    refine ⟨H, (isLinear_mapEquiv e pg25Hypergraph).mpr isLinear_pg25Hypergraph,
      not_embeds_crown_six_three_pg25_mapEquiv e, ?_⟩
    rw [linearExtremalNumber_crown_six_three_31, card_edges_mapEquiv, card_edges_pg25Hypergraph]
  · intro H hH hatt hbound
    rw [linearExtremalNumber_crown_six_three_31] at hatt hbound
    have hbibd_eq : #H.edges * (6 : ℕ).choose 2 = (Fintype.card (Fin 31)).choose 2 := by
      rw [hatt, Fintype.card_fin]
      decide
    have hB : H.edges.IsBIBD (Fintype.card (Fin 31)) 6 1 :=
      (hH.card_edges_mul_choose_eq_iff_isBIBD (by omega) (by rw [Fintype.card_fin]; omega)).mp
        hbibd_eq
    have hdeg : ∀ v : Fin 31, H.degree v = 6 := fun v ↦ by
      have hd := degree_mul_sub_one_of_isBIBD hB v
      rw [Fintype.card_fin] at hd
      omega
    have hs : highDegCount H 6 = 31 := by
      rw [highDegCount_def]
      have hall : univ.filter (fun v : Fin 31 ↦ 6 ≤ H.degree v) = univ := by
        ext v
        simp [hdeg v]
      rw [hall, card_univ, Fintype.card_fin]
    rw [hs] at hbound
    norm_num at hbound

end Remark2

section SmallKSection4

/-- Equality `ex_r^{lin}(n, P_2^r) = ex_r^{lin}(n, C_{1,1}^r)` for `2 ≤ r`. -/
theorem linearExtremalNumber_loosePath_two_eq_crown {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    linearExtremalNumber (loosePath r 2) n =
      linearExtremalNumber (crownHypergraph r 1 hr (by omega)) n :=
  linearExtremalNumber_congr (crownHypergraph_one_iso_loosePath_two hr).symm n

/-- Equality `ex_r^{lin}(n, P_3^r) = ex_r^{lin}(n, C_{1,2}^r)` for `2 ≤ r`. -/
theorem linearExtremalNumber_loosePath_three_eq_crown {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    linearExtremalNumber (loosePath r 3) n =
      linearExtremalNumber (crownHypergraph r 2 hr (by omega)) n :=
  linearExtremalNumber_congr (crownHypergraph_two_iso_loosePath_three hr).symm n

private lemma embeds_crown_of_iso {r k : ℕ} (hr : 2 ≤ r) (hk : k ≤ r) {U V : Type*}
    [DecidableEq V] {F : UniformHypergraph r U}
    (hiso : (crownHypergraph r k hr hk).IsIso F) {H : UniformHypergraph r V} :
    (crownHypergraph r k hr hk).Embeds H ↔ F.Embeds H := by
  classical
  rcases isIso_iff.mp hiso with ⟨φ⟩
  constructor
  · intro h
    rcases embeds_iff.mp h with ⟨f, hf⟩
    exact (hf.comp φ.symm.isInducedEmbed.isEmbed).embeds
  · intro h
    rcases embeds_iff.mp h with ⟨f, hf⟩
    exact (hf.comp φ.isInducedEmbed.isEmbed).embeds

/-- Any `P_2^r`-free linear `r`-uniform hypergraph (`2 ≤ r`) has maximum degree at most `1`, and
hence `highDegCount H 2 = 0`. -/
theorem highDegCount_two_eq_zero_of_not_embeds_loosePath_two {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 2 ≤ r) {H : UniformHypergraph r V} (hH : H.IsLinear)
    (hfree : ¬ (loosePath r 2).Embeds H) :
    highDegCount H 2 = 0 ∧ ∀ v : V, H.degree v ≤ 1 := by
  have hfreeC : ¬ (crownHypergraph r 1 hr (by omega)).Embeds H := by
    rwa [embeds_crown_of_iso hr (by omega) (crownHypergraph_one_iso_loosePath_two hr)]
  have hdeg : ∀ v : V, H.degree v ≤ 1 := by
    intro v
    by_contra hgt
    have hv : 2 ≤ H.degree v := by omega
    rw [degree_def] at hv
    obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < #(H.incEdges v))
    have heH : e ∈ H.edges := (mem_incEdges_iff.mp he).1
    have hve : v ∈ e := (mem_incEdges_iff.mp he).2
    let u : Fin 1 ↪ V := ⟨fun _ ↦ v, fun a b _ ↦ Subsingleton.elim a b⟩
    have hbase := exists_crownWithBase_of_degree_ge hr (by omega : 1 ≤ r) hH heH u
      (fun _ ↦ hve) (fun i ↦ by
        have hu : u i = v := rfl
        have hi : i.1 = 0 := by omega
        rw [hu, degree_def, hi, zero_mul]
        omega)
    exact hfreeC (hbase.embeds hr (by omega))
  refine ⟨?_, hdeg⟩
  rw [highDegCount_def, card_eq_zero, filter_eq_empty_iff]
  intro v _
  have := hdeg v
  omega

/-- Every `P_2^r`-free linear `r`-uniform hypergraph (`2 ≤ r`) on `V` has at most `|V| / r`
hyperedges. -/
theorem card_edges_le_div_of_not_embeds_loosePath_two {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 2 ≤ r) {H : UniformHypergraph r V} (hH : H.IsLinear)
    (hfree : ¬ (loosePath r 2).Embeds H) :
    #H.edges ≤ Fintype.card V / r := by
  have hfreeC : ¬ (crownHypergraph r 1 hr (by omega)).Embeds H := by
    rwa [embeds_crown_of_iso hr (by omega) (crownHypergraph_one_iso_loosePath_two hr)]
  have hmul := card_edges_mul_le_crown_bound hr (by omega : 1 ≤ 1) (by omega : 1 ≤ r) hH hfreeC
  have hs := (highDegCount_two_eq_zero_of_not_embeds_loosePath_two hr hH hfree).1
  rw [show (1 - 1) * (r - 1) + 2 = 2 by omega, hs, Nat.sub_zero,
    show (1 - 1) * (r - 1) + 1 = 1 by omega, one_mul, mul_comm] at hmul
  exact (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr hmul

private def matchingBlock (r n : ℕ) (j : Fin (n / r)) : Fin r ↪ Fin n :=
  ⟨fun i ↦ ⟨r * j.1 + i.1, by
      have hj : j.1 + 1 ≤ n / r := j.2
      have hmul : r * (j.1 + 1) ≤ r * (n / r) := Nat.mul_le_mul_left r hj
      have hdiv : r * (n / r) ≤ n := Nat.mul_div_le n r
      have hadd : r * j.1 + r = r * (j.1 + 1) := by ring
      omega⟩,
    fun _ _ hEq ↦ Fin.ext (by have hv := congrArg Fin.val hEq; dsimp only at hv; omega)⟩

private def matchingEdge (r n : ℕ) (j : Fin (n / r)) : Finset (Fin n) :=
  univ.map (matchingBlock r n j)

private lemma mem_matchingEdge_iff {r n : ℕ} {j : Fin (n / r)} {v : Fin n} :
    v ∈ matchingEdge r n j ↔ r * j.1 ≤ v.1 ∧ v.1 < r * j.1 + r := by
  rw [matchingEdge, mem_map]
  simp only [mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    have hv : r * j.1 + i.1 = v.1 := congrArg Fin.val hi
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨⟨v.1 - r * j.1, by omega⟩, Fin.ext ?_⟩
    change r * j.1 + (v.1 - r * j.1) = v.1
    omega

private lemma card_matchingEdge (r n : ℕ) (j : Fin (n / r)) : #(matchingEdge r n j) = r := by
  rw [matchingEdge, card_map, card_univ, Fintype.card_fin]

private lemma disjoint_matchingEdge {r n : ℕ} {j₁ j₂ : Fin (n / r)} (hne : j₁ ≠ j₂) :
    Disjoint (matchingEdge r n j₁) (matchingEdge r n j₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨a₁, a₂⟩ := mem_matchingEdge_iff.mp hv₁
  obtain ⟨b₁, b₂⟩ := mem_matchingEdge_iff.mp hv₂
  rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne) with hlt | hlt
  · have hmul : r * (j₁.1 + 1) ≤ r * j₂.1 := Nat.mul_le_mul_left r hlt
    have : r * j₁.1 + r = r * (j₁.1 + 1) := by ring
    omega
  · have hmul : r * (j₂.1 + 1) ≤ r * j₁.1 := Nat.mul_le_mul_left r hlt
    have : r * j₂.1 + r = r * (j₂.1 + 1) := by ring
    omega

private lemma matchingEdge_injective {r n : ℕ} (hr : 1 ≤ r) :
    Function.Injective (matchingEdge r n) := by
  intro j₁ j₂ hEq
  by_contra hne
  have hdisj := disjoint_matchingEdge hne
  rw [hEq, Finset.disjoint_self_iff_empty] at hdisj
  have hc := card_matchingEdge r n j₂
  rw [hdisj, card_empty] at hc
  omega

/-- Canonical maximum matching of `⌊n / r⌋` pairwise disjoint `r`-element edges on `Fin n`,
attaining `ex_r^{lin}(n, P_2^r) = ⌊n / r⌋`. -/
def matchingHypergraph (r n : ℕ) : UniformHypergraph r (Fin n) where
  edges := univ.image (matchingEdge r n)
  edge_card _ he := by
    rcases mem_image.mp he with ⟨j, _, rfl⟩
    exact card_matchingEdge r n j

private lemma edges_matchingHypergraph (r n : ℕ) :
    (matchingHypergraph r n).edges = univ.image (matchingEdge r n) := rfl

/-- The canonical hypergraph `matchingHypergraph r n` is an edge matching. -/
theorem isEdgeMatching_matchingHypergraph (r n : ℕ) : (matchingHypergraph r n).IsEdgeMatching := by
  rw [isEdgeMatching_iff]
  intro e₁ he₁ e₂ he₂ hne
  rw [edges_matchingHypergraph] at he₁ he₂
  rcases mem_image.mp he₁ with ⟨j₁, _, rfl⟩
  rcases mem_image.mp he₂ with ⟨j₂, _, rfl⟩
  exact disjoint_matchingEdge fun h ↦ hne (congrArg _ h)

/-- The canonical hypergraph `matchingHypergraph r n` is linear. -/
theorem isLinear_matchingHypergraph (r n : ℕ) : (matchingHypergraph r n).IsLinear := by
  rw [isLinear_iff_card_inter_le_one]
  intro e₁ he₁ e₂ he₂ hne
  rw [Finset.disjoint_iff_inter_eq_empty.mp
    (isEdgeMatching_iff.mp (isEdgeMatching_matchingHypergraph r n) he₁ he₂ hne)]
  simp

/-- When `1 ≤ r`, `matchingHypergraph r n` has `n / r` hyperedges. -/
theorem card_edges_matchingHypergraph {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    #(matchingHypergraph r n).edges = n / r := by
  rw [edges_matchingHypergraph, card_image_of_injective _ (matchingEdge_injective hr),
    card_univ, Fintype.card_fin]

/-- For `2 ≤ r`, the `2`-edge loose path `P_2^r` does not embed into `matchingHypergraph r n`. -/
theorem not_embeds_loosePath_two_matchingHypergraph {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    ¬ (loosePath r 2).Embeds (matchingHypergraph r n) := by
  intro hemb
  rw [← embeds_crown_of_iso hr (by omega : 1 ≤ r)
    (crownHypergraph_one_iso_loosePath_two hr)] at hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  have h1 : (crownBaseEdge r 1).image f ∈ (matchingHypergraph r n).edges :=
    hfhom.image_mem ((mem_edges_crownHypergraph_iff hr (by omega)).mpr (Or.inl rfl))
  have h2 : (crownLeafEdge r 1 (by omega) 0).image f ∈ (matchingHypergraph r n).edges :=
    hfhom.image_mem ((mem_edges_crownHypergraph_iff hr (by omega)).mpr (Or.inr ⟨0, rfl⟩))
  have hne : (crownBaseEdge r 1).image f ≠ (crownLeafEdge r 1 (by omega) 0).image f := by
    intro hEq
    exact (crownLeafEdge_ne_crownBaseEdge hr (by omega) 0).symm (image_injective hfinj hEq)
  have hdisj := isEdgeMatching_iff.mp (isEdgeMatching_matchingHypergraph r n) h1 h2 hne
  have hv : f (Sum.inl (Fin.castLE (by omega : 1 ≤ r) 0)) ∈
      (crownBaseEdge r 1).image f ∩ (crownLeafEdge r 1 (by omega) 0).image f :=
    mem_inter.mpr
      ⟨mem_image_of_mem f (mem_crownBaseEdge_iff.mpr ⟨Fin.castLE (by omega : 1 ≤ r) 0, rfl⟩),
       mem_image_of_mem f (mem_crownLeafEdge_iff.mpr (Or.inl rfl))⟩
  exact Finset.disjoint_left.mp hdisj (mem_inter.mp hv).1 (mem_inter.mp hv).2

/-- Exact linear Turán number `ex_r^{lin}(n, P_2^r) = n / r` for `2 ≤ r`, attained by
`matchingHypergraph r n`. -/
theorem linearExtremalNumber_loosePath_two_eq_div {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    linearExtremalNumber (loosePath r 2) n = n / r := by
  apply le_antisymm
  · have hnot : ¬ (loosePath r 2).Embeds (empty r (Fin n)) := by
      rw [← embeds_crown_of_iso hr (by omega : 1 ≤ r) (crownHypergraph_one_iso_loosePath_two hr)]
      exact not_embeds_crownHypergraph_empty hr (by omega) (Fin n)
    obtain ⟨H, hH, hfree, hatt⟩ :=
      exists_isLinear_not_embeds_card_edges_eq_linearExtremalNumber hnot
    rw [← hatt]
    simpa only [Fintype.card_fin] using card_edges_le_div_of_not_embeds_loosePath_two hr hH hfree
  · exact le_linearExtremalNumber_of_exists
      ⟨matchingHypergraph r n, isLinear_matchingHypergraph r n,
        not_embeds_loosePath_two_matchingHypergraph hr n,
        (card_edges_matchingHypergraph (by omega : 1 ≤ r) n).ge⟩

/-- Upper bound `#H.edges ≤ |V| - highDegCount H (r + 1)` for every `P_3^r`-free linear
`r`-uniform hypergraph (`2 ≤ r`). -/
theorem card_edges_le_sub_of_not_embeds_loosePath_three {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 2 ≤ r) {H : UniformHypergraph r V} (hH : H.IsLinear)
    (hfree : ¬ (loosePath r 3).Embeds H) :
    #H.edges ≤ Fintype.card V - highDegCount H (r + 1) := by
  have hfreeC : ¬ (crownHypergraph r 2 hr (by omega)).Embeds H := by
    rwa [embeds_crown_of_iso hr (by omega) (crownHypergraph_two_iso_loosePath_three hr)]
  have hmul := card_edges_mul_le_crown_bound hr (by omega : 1 ≤ 2) (by omega : 2 ≤ r) hH hfreeC
  rw [show (2 - 1) * (r - 1) + 1 = r by omega,
    show (2 - 1) * (r - 1) + 2 = r + 1 by omega] at hmul
  exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < r)

/-- Extremal-witness upper bound `ex_r^{lin}(n, P_3^r) ≤ n - highDegCount H (r + 1)` for
`2 ≤ r`. -/
theorem linearExtremalNumber_loosePath_three_le {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    ∃ H : UniformHypergraph r (Fin n),
      H.IsLinear ∧ ¬ (loosePath r 3).Embeds H ∧
      #H.edges = linearExtremalNumber (loosePath r 3) n ∧
      linearExtremalNumber (loosePath r 3) n ≤ n - highDegCount H (r + 1) := by
  have hnot : ¬ (loosePath r 3).Embeds (empty r (Fin n)) := by
    rw [← embeds_crown_of_iso hr (by omega : 2 ≤ r) (crownHypergraph_two_iso_loosePath_three hr)]
    exact not_embeds_crownHypergraph_empty hr (by omega) (Fin n)
  obtain ⟨H, hH, hfree, hatt⟩ :=
    exists_isLinear_not_embeds_card_edges_eq_linearExtremalNumber hnot
  refine ⟨H, hH, hfree, hatt, ?_⟩
  rw [← hatt]
  simpa only [Fintype.card_fin] using card_edges_le_sub_of_not_embeds_loosePath_three hr hH hfree

/-- Star-component isolation in a `P_3^r`-free linear `r`-uniform hypergraph (`2 ≤ r`): if a
vertex `v` has degree at least `r + 1`, then every hyperedge meeting `e₁ \ {v}` for some
`e₁ ∈ H.incEdges v` must also contain `v`. -/
theorem mem_of_mem_incEdges_of_mem_edge_of_not_embeds_loosePath_three {V : Type*}
    [DecidableEq V] {r : ℕ} (hr : 2 ≤ r) {H : UniformHypergraph r V} (hH : H.IsLinear)
    (hfree : ¬ (loosePath r 3).Embeds H) {v : V} (hdeg_v : r + 1 ≤ H.degree v)
    {e₁ : Finset V} (he₁ : e₁ ∈ H.incEdges v) {x : V} (hxe₁ : x ∈ e₁) (hxv : x ≠ v)
    {f : Finset V} (hf : f ∈ H.edges) (hx_f : x ∈ f) : v ∈ f := by
  have hfreeC : ¬ (crownHypergraph r 2 hr (by omega)).Embeds H := by
    rwa [embeds_crown_of_iso hr (by omega) (crownHypergraph_two_iso_loosePath_three hr)]
  by_contra hv_not_f
  have he₁H := (mem_incEdges_iff.mp he₁).1
  have hv_e₁ := (mem_incEdges_iff.mp he₁).2
  let A : Finset (Finset V) := (H.incEdges v).erase e₁
  have hA_card : r ≤ #A := by
    rw [degree_def] at hdeg_v
    rw [card_erase_of_mem he₁]
    omega
  let bad : Finset (Finset V) := A.filter (fun e₂ ↦ ¬ Disjoint f e₂)
  have hbad_sub : bad ⊆ (f.erase x).biUnion (fun y ↦ A.filter (y ∈ ·)) := by
    intro e₂ he₂
    rcases mem_filter.mp he₂ with ⟨he₂A, hnd⟩
    obtain ⟨y, hy⟩ := not_disjoint_iff_nonempty_inter.mp hnd
    rcases mem_inter.mp hy with ⟨hyf, hye₂⟩
    have he₂_inc := mem_incEdges_iff.mp (mem_of_mem_erase he₂A)
    have he₂_ne : e₂ ≠ e₁ := (mem_erase.mp he₂A).1
    have hyx : y ≠ x := by
      intro hEq
      subst hEq
      exact he₂_ne (hH.eq_of_pair_subset he₂_inc.1 he₁H hxv hye₂ he₂_inc.2 hxe₁ hv_e₁)
    exact mem_biUnion.mpr ⟨y, mem_erase.mpr ⟨hyx, hyf⟩, mem_filter.mpr ⟨he₂A, hye₂⟩⟩
  have hpt : ∀ y ∈ f.erase x, #(A.filter (y ∈ ·)) ≤ 1 := by
    intro y hy
    have hyf : y ∈ f := mem_of_mem_erase hy
    have hyv : y ≠ v := fun hEq ↦ hv_not_f (hEq ▸ hyf)
    refine card_le_one.mpr fun g₁ hg₁ g₂ hg₂ ↦ ?_
    have hg₁_inc := mem_incEdges_iff.mp (mem_of_mem_erase (mem_filter.mp hg₁).1)
    have hg₂_inc := mem_incEdges_iff.mp (mem_of_mem_erase (mem_filter.mp hg₂).1)
    exact hH.eq_of_pair_subset hg₁_inc.1 hg₂_inc.1 hyv
      (mem_filter.mp hg₁).2 hg₁_inc.2 (mem_filter.mp hg₂).2 hg₂_inc.2
  have hbad_le : #bad ≤ r - 1 := by
    calc #bad
        ≤ #((f.erase x).biUnion (fun y ↦ A.filter (y ∈ ·))) := card_le_card hbad_sub
      _ ≤ ∑ y ∈ f.erase x, #(A.filter (y ∈ ·)) := card_biUnion_le
      _ ≤ ∑ _y ∈ f.erase x, 1 := sum_le_sum hpt
      _ = #(f.erase x) := by rw [sum_const, smul_eq_mul, mul_one]
      _ = r - 1 := by rw [card_erase_of_mem hx_f, H.edge_card f hf]
  have hpos : 0 < #(A \ bad) := by
    have := card_sdiff_add_card_inter A bad
    have : #(A ∩ bad) ≤ #bad := card_le_card inter_subset_right
    omega
  obtain ⟨e₂, he₂⟩ := card_pos.mp hpos
  rcases mem_sdiff.mp he₂ with ⟨he₂A, he₂_nb⟩
  have he₂_inc := mem_incEdges_iff.mp (mem_of_mem_erase he₂A)
  have he₂_ne : e₂ ≠ e₁ := (mem_erase.mp he₂A).1
  have hdisj : Disjoint f e₂ := by
    by_contra hnd
    exact he₂_nb (mem_filter.mpr ⟨he₂A, hnd⟩)
  let w : Fin 2 ↪ V :=
    ⟨fun i ↦ if i.1 = 0 then x else v, by
      intro i₁ i₂ hEq
      fin_cases i₁ <;> fin_cases i₂ <;> dsimp only at hEq
      · rfl
      · exact absurd hEq hxv
      · exact absurd hEq.symm hxv
      · rfl⟩
  let g : Fin 2 → Finset V := fun i ↦ if i.1 = 0 then f else e₂
  have hbase : IsCrownWithBase H e₁ 2 := by
    refine (isCrownWithBase_iff_of_isLinear hr (by omega : 2 ≤ r) hH).mpr
      ⟨he₁H, w, g, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · simpa [w] using hxe₁
      · simpa [w] using hv_e₁
    · intro i
      fin_cases i
      · refine ⟨hf, fun hEq ↦ hv_not_f ?_, ?_⟩
        · have hf_eq : f = e₁ := by simpa [g] using hEq
          exact hf_eq ▸ hv_e₁
        · simpa [w, g] using hx_f
      · refine ⟨he₂_inc.1, he₂_ne, ?_⟩
        simpa [w, g] using he₂_inc.2
    · intro i₁ i₂ hne
      fin_cases i₁ <;> fin_cases i₂
      · exact absurd rfl hne
      · simpa [g] using hdisj
      · simpa [g] using hdisj.symm
      · exact absurd rfl hne
  exact hfreeC (hbase.embeds hr (by omega))

/-- Non-tightness for `k = 2` (`P_3^r`): for `3 ≤ r`, if a `P_3^r`-free linear `r`-uniform
hypergraph `H` on `V` has `0 < highDegCount H (r + 1)` vertices of degree at least `r + 1`, then
`#H.edges < |V| - highDegCount H (r + 1)`. -/
theorem card_edges_lt_sub_of_not_embeds_loosePath_three {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 3 ≤ r) {H : UniformHypergraph r V} (hH : H.IsLinear)
    (hfree : ¬ (loosePath r 3).Embeds H) (hs : 0 < highDegCount H (r + 1)) :
    #H.edges < Fintype.card V - highDegCount H (r + 1) := by
  let S : Finset V := univ.filter (fun v : V ↦ r + 1 ≤ H.degree v)
  have hS_card : #S = highDegCount H (r + 1) := by rw [highDegCount_def]
  have hstar_edge : ∀ {v : V}, v ∈ S → ∀ {e₁ : Finset V}, e₁ ∈ H.incEdges v →
      ∀ {x : V}, x ∈ e₁ → x ≠ v → ∀ {f : Finset V}, f ∈ H.edges → x ∈ f → v ∈ f :=
    fun {_v} hvS {_e₁} he₁ {_x} hxe₁ hxv {_f} hf hx_f ↦
      mem_of_mem_incEdges_of_mem_edge_of_not_embeds_loosePath_three (by omega : 2 ≤ r) hH hfree
        (mem_filter.mp hvS).2 he₁ hxe₁ hxv hf hx_f
  let starV : V → Finset V := fun v ↦ insert v ((H.incEdges v).biUnion (fun e ↦ e.erase v))
  have hstar_card : ∀ {v : V}, v ∈ S → #(starV v) = 1 + H.degree v * (r - 1) := fun {v} hvS ↦ by
    have hv_not : v ∉ (H.incEdges v).biUnion (fun e ↦ e.erase v) := by
      simp [mem_biUnion, mem_erase]
    have hdisj : ((H.incEdges v) : Set (Finset V)).PairwiseDisjoint (fun e ↦ e.erase v) := by
      intro e₁ he₁ e₂ he₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      rcases mem_erase.mp hy₁ with ⟨hyv, hye₁⟩
      rcases mem_erase.mp hy₂ with ⟨_, hye₂⟩
      have he₁_inc := mem_incEdges_iff.mp he₁
      have he₂_inc := mem_incEdges_iff.mp he₂
      exact hne (hH.eq_of_pair_subset he₁_inc.1 he₂_inc.1 hyv.symm
        he₁_inc.2 hye₁ he₂_inc.2 hye₂)
    dsimp only [starV]
    rw [card_insert_of_notMem hv_not, card_biUnion hdisj]
    have hsum : ∑ e ∈ H.incEdges v, #(e.erase v) = H.degree v * (r - 1) := by
      calc ∑ e ∈ H.incEdges v, #(e.erase v)
          = ∑ _e ∈ H.incEdges v, (r - 1) := by
              refine sum_congr rfl fun e he ↦ ?_
              have hinc := mem_incEdges_iff.mp he
              rw [card_erase_of_mem hinc.2, H.edge_card e hinc.1]
        _ = H.degree v * (r - 1) := by rw [sum_const, ← degree_def, smul_eq_mul]
    rw [hsum, add_comm]
  have hnot_mem_star : ∀ {v₁ v₂ : V}, v₁ ∈ S → v₂ ∈ S → v₁ ≠ v₂ → v₁ ∉ starV v₂ := by
    intro v₁ v₂ hv₁ hv₂ hne hm
    rcases mem_insert.mp hm with rfl | hbu
    · exact hne rfl
    · rcases mem_biUnion.mp hbu with ⟨e, he_inc, hv₁_er⟩
      rcases mem_erase.mp hv₁_er with ⟨_, hv₁e⟩
      have hdeg_v₁ : r + 1 ≤ H.degree v₁ := (mem_filter.mp hv₁).2
      rw [degree_def] at hdeg_v₁
      have hsub : H.incEdges v₁ ⊆ {e} := fun f hf ↦ by
        rw [mem_singleton]
        have hf_inc := mem_incEdges_iff.mp hf
        have hv₂f : v₂ ∈ f := hstar_edge hv₂ he_inc hv₁e hne hf_inc.1 hf_inc.2
        have he_i := mem_incEdges_iff.mp he_inc
        exact hH.eq_of_pair_subset hf_inc.1 he_i.1 hne hf_inc.2 hv₂f hv₁e he_i.2
      have hle := (card_le_card hsub).trans_eq (card_singleton e)
      omega
  have hstar_disj : (S : Set V).PairwiseDisjoint starV := by
    intro v₁ hv₁ v₂ hv₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rcases mem_insert.mp hz₁ with rfl | hbu₁
    · exact hnot_mem_star hv₁ hv₂ hne hz₂
    · rcases mem_insert.mp hz₂ with rfl | hbu₂
      · exact hnot_mem_star hv₂ hv₁ hne.symm (mem_insert_of_mem hbu₁)
      · rcases mem_biUnion.mp hbu₁ with ⟨e₁, he₁, hz_er₁⟩
        rcases mem_biUnion.mp hbu₂ with ⟨e₂, he₂, hz_er₂⟩
        rcases mem_erase.mp hz_er₁ with ⟨hzv₁, hze₁⟩
        rcases mem_erase.mp hz_er₂ with ⟨hzv₂, hze₂⟩
        have hv₁_e₂ : v₁ ∈ e₂ :=
          hstar_edge hv₁ he₁ hze₁ hzv₁ (mem_incEdges_iff.mp he₂).1 hze₂
        exact hnot_mem_star hv₁ hv₂ hne
          (mem_insert_of_mem (mem_biUnion.mpr ⟨e₂, he₂, mem_erase.mpr ⟨hne, hv₁_e₂⟩⟩))
  have hedge_disj : (S : Set V).PairwiseDisjoint H.incEdges := by
    intro v₁ hv₁ v₂ hv₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    exact hnot_mem_star hv₂ hv₁ hne.symm
      (mem_insert_of_mem (mem_biUnion.mpr
        ⟨e, he₁, mem_erase.mpr ⟨hne.symm, (mem_incEdges_iff.mp he₂).2⟩⟩))
  let U := S.biUnion starV
  let V' : Finset V := univ \ U
  let E_S := S.biUnion H.incEdges
  have hE_S_sub : E_S ⊆ H.edges := by
    intro e he
    rcases mem_biUnion.mp he with ⟨v, _, hv⟩
    exact (mem_incEdges_iff.mp hv).1
  have hE'_sub : H.edges \ E_S ⊆ (H.induce V').edges := by
    intro f hf
    rcases mem_sdiff.mp hf with ⟨hfH, hf_not_ES⟩
    refine mem_induce_edges_iff.mpr ⟨hfH, fun x hxf ↦ ?_⟩
    refine mem_sdiff.mpr ⟨mem_univ x, fun hxU ↦ ?_⟩
    rcases mem_biUnion.mp hxU with ⟨v, hvS, hxv⟩
    have hvf : v ∈ f := by
      rcases mem_insert.mp hxv with rfl | hbu
      · exact hxf
      · rcases mem_biUnion.mp hbu with ⟨e₁, he₁, hxer⟩
        rcases mem_erase.mp hxer with ⟨hxv_ne, hxe₁⟩
        exact hstar_edge hvS he₁ hxe₁ hxv_ne hfH hxf
    exact hf_not_ES (mem_biUnion.mpr ⟨v, hvS, mem_incEdges_iff.mpr ⟨hfH, hvf⟩⟩)
  have hV'_bound : #(H.edges \ E_S) ≤ #V' := by
    have hsum := (H.restrict V').sum_degree_eq_mul_card_edges
    have hdeg_le : ∀ u : ↥V', (H.restrict V').degree u ≤ r := fun u ↦ by
      have hu_not_S : u.1 ∉ S := fun huS ↦
        (mem_sdiff.mp u.2).2 (mem_biUnion.mpr ⟨u.1, huS, mem_insert_self _ _⟩)
      have hu_deg_le : H.degree u.1 ≤ r := by
        have hmem : ¬ (u.1 ∈ univ ∧ r + 1 ≤ H.degree u.1) :=
          fun hm ↦ hu_not_S (mem_filter.mpr hm)
        simp only [mem_univ, true_and, not_le] at hmem
        omega
      have hinj : Function.Injective (fun e : Finset ↥V' ↦ e.map (Function.Embedding.subtype _)) :=
        (Finset.mapEmbedding (Function.Embedding.subtype _)).injective
      have hsub : ((H.restrict V').incEdges u).image
          (fun e ↦ e.map (Function.Embedding.subtype _)) ⊆ H.incEdges u.1 := by
        intro g hg
        rcases mem_image.mp hg with ⟨e, he, rfl⟩
        rcases mem_incEdges_iff.mp he with ⟨heR, hue⟩
        exact mem_incEdges_iff.mpr
          ⟨(mem_edges_restrict_iff.mp heR), mem_map.mpr ⟨u, hue, rfl⟩⟩
      have hcard_le : (H.restrict V').degree u ≤ H.degree u.1 := by
        rw [degree_def, degree_def, ← card_image_of_injective _ hinj]
        exact card_le_card hsub
      exact hcard_le.trans hu_deg_le
    have hle_sum : ∑ u : ↥V', (H.restrict V').degree u ≤ r * #V' := by
      calc ∑ u : ↥V', (H.restrict V').degree u
          ≤ ∑ _u : ↥V', r := sum_le_sum fun u _ ↦ hdeg_le u
        _ = Fintype.card ↥V' * r := by rw [sum_const, card_univ, smul_eq_mul]
        _ = r * #V' := by rw [Fintype.card_coe, mul_comm]
    rw [hsum, card_edges_restrict] at hle_sum
    have hind_le : #(H.edges \ E_S) ≤ #(H.induce V').edges := card_le_card hE'_sub
    have hdiv : #(H.induce V').edges ≤ #V' := Nat.le_of_mul_le_mul_left hle_sum (by omega : 0 < r)
    exact hind_le.trans hdiv
  have hcard_V : Fintype.card V = #V' + ∑ v ∈ S, #(starV v) := by
    have hU_sub : U ⊆ univ := subset_univ U
    have h1 := card_sdiff_add_card_eq_card hU_sub
    rw [card_univ] at h1
    change #V' + #U = Fintype.card V at h1
    rw [← h1, card_biUnion hstar_disj]
  have hcard_E : #H.edges = #(H.edges \ E_S) + ∑ v ∈ S, H.degree v := by
    have h1 := card_sdiff_add_card_eq_card hE_S_sub
    have h2 : #E_S = ∑ v ∈ S, H.degree v := by
      rw [card_biUnion hedge_disj]
      refine sum_congr rfl fun v _ ↦ (degree_def H v).symm
    omega
  have hgap_sum : 5 * #S ≤ ∑ v ∈ S, (#(starV v) - H.degree v) := by
    have hpt : ∀ v ∈ S, 5 ≤ #(starV v) - H.degree v := fun v hvS ↦ by
      have hsc := hstar_card hvS
      have hdv : r + 1 ≤ H.degree v := (mem_filter.mp hvS).2
      have hmul : (r + 1) * (r - 2) ≤ H.degree v * (r - 2) := Nat.mul_le_mul_right (r - 2) hdv
      have h4 : 4 ≤ (r + 1) * (r - 2) :=
        Nat.mul_le_mul (by omega : 4 ≤ r + 1) (by omega : 1 ≤ r - 2)
      have hd_prod : H.degree v * (r - 1) = H.degree v * (r - 2) + H.degree v := by
        rw [show r - 1 = (r - 2) + 1 by omega, Nat.mul_add, Nat.mul_one]
      omega
    calc 5 * #S
        = ∑ _v ∈ S, 5 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ S, (#(starV v) - H.degree v) := sum_le_sum hpt
  have hle_star : ∀ v ∈ S, H.degree v ≤ #(starV v) := fun v hvS ↦ by
    rw [hstar_card hvS]
    have : H.degree v ≤ H.degree v * (r - 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hsum_add : ∑ v ∈ S, (#(starV v) - H.degree v) + ∑ v ∈ S, H.degree v =
      ∑ v ∈ S, #(starV v) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v hv ↦ Nat.sub_add_cancel (hle_star v hv)
  omega

/-- Canonical vertex type `Unit ⊕ Fin d × Fin (r - 1)` of an `r`-uniform `d`-edge star. -/
abbrev StarVertex (r d : ℕ) : Type :=
  Unit ⊕ Fin d × Fin (r - 1)

private def starLeafInj (r d : ℕ) (i : Fin d) : Fin (r - 1) ↪ StarVertex r d :=
  ⟨fun j ↦ Sum.inr (i, j), fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩

@[simp]
private lemma starLeafInj_apply (r d : ℕ) (i : Fin d) (j : Fin (r - 1)) :
    starLeafInj r d i j = Sum.inr (i, j) := rfl

private def starEdge (r d : ℕ) (i : Fin d) : Finset (StarVertex r d) :=
  insert (Sum.inl ()) (univ.map (starLeafInj r d i))

private lemma mem_starEdge_iff {r d : ℕ} {i : Fin d} {x : StarVertex r d} :
    x ∈ starEdge r d i ↔ x = Sum.inl () ∨ ∃ j : Fin (r - 1), Sum.inr (i, j) = x := by
  simp [starEdge]

private lemma card_starEdge {r d : ℕ} (hr : 1 ≤ r) (i : Fin d) : #(starEdge r d i) = r := by
  have hnot : (Sum.inl () : StarVertex r d) ∉ univ.map (starLeafInj r d i) := by
    simp
  rw [starEdge, card_insert_of_notMem hnot, card_map, card_univ, Fintype.card_fin]
  omega

private lemma starEdge_injective {r d : ℕ} (hr : 2 ≤ r) : Function.Injective (starEdge r d) := by
  intro i₁ i₂ hEq
  let j₀ : Fin (r - 1) := ⟨0, by omega⟩
  have hmem : (Sum.inr (i₁, j₀) : StarVertex r d) ∈ starEdge r d i₂ := by
    rw [← hEq]
    exact mem_starEdge_iff.mpr (Or.inr ⟨j₀, rfl⟩)
  rcases mem_starEdge_iff.mp hmem with h | ⟨_, h⟩
  · exact absurd h Sum.inr_ne_inl
  · exact (Prod.ext_iff.mp (Sum.inr.inj h)).1.symm

/-- Canonical `r`-uniform `d`-edge star hypergraph on `StarVertex r d` (`1 ≤ r`). -/
def starHypergraph (r d : ℕ) (hr : 1 ≤ r) : UniformHypergraph r (StarVertex r d) where
  edges := univ.image (starEdge r d)
  edge_card _ he := by
    rcases mem_image.mp he with ⟨i, _, rfl⟩
    exact card_starEdge hr i

private lemma edges_starHypergraph {r d : ℕ} (hr : 1 ≤ r) :
    (starHypergraph r d hr).edges = univ.image (starEdge r d) := rfl

/-- Every `r`-uniform star `starHypergraph r d` (`2 ≤ r`) is linear. -/
theorem isLinear_starHypergraph (r d : ℕ) (hr : 2 ≤ r) :
    (starHypergraph r d (by omega)).IsLinear := by
  rw [isLinear_iff_card_inter_le_one]
  intro e₁ he₁ e₂ he₂ hne
  rw [edges_starHypergraph] at he₁ he₂
  rcases mem_image.mp he₁ with ⟨i₁, _, rfl⟩
  rcases mem_image.mp he₂ with ⟨i₂, _, rfl⟩
  have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg _ h)
  refine card_le_one.mpr fun x hx y hy ↦ ?_
  rcases mem_inter.mp hx with ⟨hx₁, hx₂⟩
  rcases mem_inter.mp hy with ⟨hy₁, hy₂⟩
  have hx_inl : x = Sum.inl () := by
    rcases mem_starEdge_iff.mp hx₁ with rfl | ⟨j₁, rfl⟩
    · rfl
    · rcases mem_starEdge_iff.mp hx₂ with h | ⟨_, h⟩
      · exact absurd h Sum.inr_ne_inl
      · exact absurd (Prod.ext_iff.mp (Sum.inr.inj h)).1.symm hi
  have hy_inl : y = Sum.inl () := by
    rcases mem_starEdge_iff.mp hy₁ with rfl | ⟨j₂, rfl⟩
    · rfl
    · rcases mem_starEdge_iff.mp hy₂ with h | ⟨_, h⟩
      · exact absurd h Sum.inr_ne_inl
      · exact absurd (Prod.ext_iff.mp (Sum.inr.inj h)).1.symm hi
  exact hx_inl.trans hy_inl.symm

/-- For `2 ≤ r`, `starHypergraph r d` has `d` hyperedges. -/
theorem card_edges_starHypergraph (r d : ℕ) (hr : 2 ≤ r) :
    #(starHypergraph r d (by omega)).edges = d := by
  rw [edges_starHypergraph, card_image_of_injective _ (starEdge_injective hr),
    card_univ, Fintype.card_fin]

/-- For `2 ≤ r`, the center `Sum.inl ()` of `starHypergraph r d` has degree `d`. -/
theorem degree_starHypergraph_inl {r d : ℕ} (hr : 2 ≤ r) :
    (starHypergraph r d (by omega)).degree (Sum.inl ()) = d := by
  rw [degree_def, incEdges_def]
  have hall : (starHypergraph r d (by omega)).edges.filter (Sum.inl () ∈ ·) =
      (starHypergraph r d (by omega)).edges := by
    rw [filter_eq_self]
    intro e he
    rw [edges_starHypergraph] at he
    rcases mem_image.mp he with ⟨i, _, rfl⟩
    exact mem_starEdge_iff.mpr (Or.inl rfl)
  rw [hall, card_edges_starHypergraph r d hr]

/-- For `2 ≤ r`, every leaf vertex `Sum.inr (i, j)` of `starHypergraph r d` has degree `1`. -/
theorem degree_starHypergraph_inr {r d : ℕ} (hr : 2 ≤ r) (i : Fin d) (j : Fin (r - 1)) :
    (starHypergraph r d (by omega)).degree (Sum.inr (i, j)) = 1 := by
  rw [degree_def, incEdges_def]
  have hs : (starHypergraph r d (by omega)).edges.filter (Sum.inr (i, j) ∈ ·) =
      {starEdge r d i} := by
    ext e
    simp only [mem_filter, edges_starHypergraph, mem_image, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨i', rfl⟩, hm⟩
      rcases mem_starEdge_iff.mp hm with h | ⟨_, h⟩
      · exact absurd h Sum.inr_ne_inl
      · obtain rfl := (Prod.ext_iff.mp (Sum.inr.inj h)).1
        rfl
    · rintro rfl
      exact ⟨⟨i, rfl⟩, mem_starEdge_iff.mpr (Or.inr ⟨j, rfl⟩)⟩
  rw [hs, card_singleton]

/-- For `3 ≤ r`, `starHypergraph r (r + 1)` has `highDegCount _ (r + 1) = 1 > 0`
(jointly witnessing the non-vacuity of `card_edges_lt_sub_of_not_embeds_loosePath_three`). -/
theorem highDegCount_starHypergraph {r : ℕ} (hr : 3 ≤ r) :
    highDegCount (starHypergraph r (r + 1) (by omega)) (r + 1) = 1 := by
  rw [highDegCount_def]
  have hs : univ.filter (fun v : StarVertex r (r + 1) ↦
      r + 1 ≤ (starHypergraph r (r + 1) (by omega)).degree v) = {Sum.inl ()} := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    rcases v with ⟨⟩ | ⟨i, j⟩
    · simp [degree_starHypergraph_inl (by omega : 2 ≤ r)]
    · simp [degree_starHypergraph_inr (by omega : 2 ≤ r) i j]
      omega
  rw [hs, card_singleton]

/-- For `2 ≤ r`, the `3`-edge loose path `P_3^r` (`loosePath r 3`) never embeds into
`starHypergraph r d`. -/
theorem not_embeds_loosePath_three_starHypergraph {r d : ℕ} (hr : 2 ≤ r) :
    ¬ (loosePath r 3).Embeds (starHypergraph r d (by omega)) := by
  intro hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  have he0 : (loosePathEdge r 3 0).image f ∈ (starHypergraph r d (by omega)).edges :=
    hfhom.image_mem (mem_edges_loosePath_iff.mpr ⟨0, rfl⟩)
  have he2 : (loosePathEdge r 3 2).image f ∈ (starHypergraph r d (by omega)).edges :=
    hfhom.image_mem (mem_edges_loosePath_iff.mpr ⟨2, rfl⟩)
  rw [edges_starHypergraph] at he0 he2
  rcases mem_image.mp he0 with ⟨i₀, _, hi₀⟩
  rcases mem_image.mp he2 with ⟨i₂, _, hi₂⟩
  have hc0 : Sum.inl () ∈ (loosePathEdge r 3 0).image f := by
    rw [← hi₀]; exact mem_starEdge_iff.mpr (Or.inl rfl)
  have hc2 : Sum.inl () ∈ (loosePathEdge r 3 2).image f := by
    rw [← hi₂]; exact mem_starEdge_iff.mpr (Or.inl rfl)
  rcases mem_image.mp hc0 with ⟨a, ha, hfa⟩
  rcases mem_image.mp hc2 with ⟨b, hb, hfb⟩
  obtain rfl := hfinj (hfa.trans hfb.symm)
  obtain ⟨ha1, ha2⟩ := mem_loosePathEdge_iff.mp ha
  obtain ⟨hb1, hb2⟩ := mem_loosePathEdge_iff.mp hb
  dsimp at ha2 hb1
  omega

end SmallKSection4

end Papers.arxiv_2604_10467
