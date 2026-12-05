module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nika Salia, Casey Tompkins, "A note on the
   extremal number of Berge-$C_4$", arXiv:2606.07126 (v1), https://arxiv.org/abs/2606.07126.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07126.BlockClassification
public import Papers.arxiv_2606_07126.PathCounting
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Main Extremal Bound for Berge-$C_4$ in 3-Uniform Hypergraphs

This module completes the proof of Theorem 1 of N. Salia and C. Tompkins,
*"A note on the extremal number of Berge-$C_4$"* (`arXiv:2606.07126v1`) under standard Lean axioms.

Combining the vertex-wise cross-block lower bound (`vertex_crossBlock_sum_ge`,
`vertex_lower_bound`), Cauchy–Schwarz over vertices, the block-inequality degree sum lower bounds
`\eqref{eq:sums_low}`, and the path-counting upper bound `\eqref{eq:upperPQ}` yields
$(2 + \sqrt{2})^2 m^2 \le n^3 + 46 m n$, and hence both an explicit bound for every $n$ and the
asymptotic upper bound $\mathrm{ex}_3(n, \mathrm{BC}_4) \le n^{3/2} / (2 + \sqrt{2}) + O(n)$.

## Main declarations

- `Papers.arxiv_2606_07126.vertex_crossBlock_sum_ge`:
  $\sum_{\{B_1, B_2\} \in \binom{\mathcal{B}(v)}{2}} a_{B_1}(v) a_{B_2}(v) \ge
  2(d_b(v) - 1)(d_s(v) - d_b(v))$.
- `Papers.arxiv_2606_07126.vertex_lower_bound`:
  $\binom{d_s(v)}{2} + \sum_{\{B_1, B_2\}} a_{B_1}(v) a_{B_2}(v) \ge
  (d_s(v) / \sqrt{2} + (2 - \sqrt{2}) d_b(v))^2 - \frac{5}{2} d_s(v) + 2 d_b(v)$.
- `Papers.arxiv_2606_07126.sum_weighted_sq_le_pathCount_add_crossBlockPathCount`:
  summing the vertex lower bound yields
  $\sum_v (d_s(v)/\sqrt{2} + (2-\sqrt{2})d_b(v))^2 \le P + Q + 13m$.
- `Papers.arxiv_2606_07126.sq_coeff_mul_card_edges_le`:
  $(2 + \sqrt{2})^2 m^2 \le n^3 + 46 m n$.
- `Papers.arxiv_2606_07126.card_edges_le_of_isBergeFree_cycleGraph_four`:
  explicit edge bound for any Berge-$C_4$-free `3`-uniform hypergraph on a finite vertex type.
- `Papers.arxiv_2606_07126.bergeExtremalNumber_three_cycleGraph_four_le`,
  `Papers.arxiv_2606_07126.bergeExtremalNumber_three_cycleGraph_four_le_isBigO`:
  Theorem 1, in explicit and `Asymptotics.IsBigO` $O(n)$ forms.

## Source correspondence

- `main.tex` (`arXiv:2606.07126v1`):
  - Lines 242–247 (vertex-wise cross-block lower bound): `vertex_crossBlock_sum_ge`.
  - Lines 248–253 (vertex-wise quadratic completion): `vertex_lower_bound`.
  - Lines 253–257 (summing over vertices and Cauchy–Schwarz):
    `sum_weighted_sq_le_pathCount_add_crossBlockPathCount`, `sq_coeff_mul_card_edges_le`.
  - Lines 258–262 and Theorem `\ref{thm:main}` (lines 79–84):
    `card_edges_le_of_isBergeFree_cycleGraph_four`,
    `bergeExtremalNumber_three_cycleGraph_four_le`,
    `bergeExtremalNumber_three_cycleGraph_four_le_isBigO`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph TauCeti
open TauCeti.UniformHypergraph

namespace Papers.arxiv_2606_07126

/-! ### Private algebraic and combinatorial helpers -/

section Helpers

private lemma sum_powersetCard_two_sum {α : Type*} (S : Finset α) (a : α → ℝ) :
    ∑ pair ∈ S.powersetCard 2, ∑ B ∈ pair, a B = ((#S : ℝ) - 1) * ∑ B ∈ S, a B := by
  classical
  have hrew : ∑ pair ∈ S.powersetCard 2, ∑ B ∈ pair, a B =
      ∑ pair ∈ S.powersetCard 2, ∑ B ∈ S, if B ∈ pair then a B else 0 := by
    refine sum_congr rfl fun pair hpair ↦ ?_
    have hsub : pair ⊆ S := (mem_powersetCard.mp hpair).1
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub]
  rw [hrew, sum_comm]
  have hinner : ∀ B ∈ S,
      (∑ pair ∈ S.powersetCard 2, if B ∈ pair then a B else 0) = ((#S : ℝ) - 1) * a B := by
    intro B hB
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hcard : #((S.powersetCard 2).filter (fun pair ↦ B ∈ pair)) = #(S.erase B) := by
      refine (card_bij (fun x _ ↦ ({B, x} : Finset α)) ?_ ?_ ?_).symm
      · intro x hx
        rcases mem_erase.mp hx with ⟨hxB, hxS⟩
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair hxB.symm⟩, mem_insert_self B {x}⟩
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hB
        · rwa [mem_singleton.mp hz]
      · intro x₁ hx₁ x₂ hx₂ hEq
        have hx1_ne : x₁ ≠ B := (mem_erase.mp hx₁).1
        have hx1_in : x₁ ∈ ({B, x₂} : Finset α) := hEq ▸ mem_insert_of_mem (mem_singleton_self x₁)
        rcases mem_insert.mp hx1_in with h | h
        · exact absurd h hx1_ne
        · exact mem_singleton.mp h
      · intro pair hpair
        rcases mem_filter.mp hpair with ⟨hp2, hBp⟩
        rcases mem_powersetCard.mp hp2 with ⟨hpS, hpc2⟩
        have hce : #(pair.erase B) = 1 := by rw [card_erase_of_mem hBp, hpc2]
        rcases card_eq_one.mp hce with ⟨x, hx_eq⟩
        have hx_er : x ∈ pair.erase B := hx_eq ▸ mem_singleton_self x
        have hxB : x ≠ B := (mem_erase.mp hx_er).1
        have hxP : x ∈ pair := (mem_erase.mp hx_er).2
        refine ⟨x, mem_erase.mpr ⟨hxB, hpS hxP⟩, ?_⟩
        ext z
        simp only [mem_insert, mem_singleton]
        constructor
        · rintro (rfl | rfl) <;> assumption
        · intro hz
          by_cases hzB : z = B
          · exact Or.inl hzB
          · have : z ∈ pair.erase B := mem_erase.mpr ⟨hzB, hz⟩
            exact Or.inr (mem_singleton.mp (hx_eq ▸ this))
    rw [hcard, card_erase_of_mem hB]
    have hpos : 1 ≤ #S := card_pos.mpr ⟨B, hB⟩
    rw [Nat.cast_sub hpos, Nat.cast_one]
  rw [sum_congr rfl hinner, ← mul_sum]

private lemma two_mul_choose_two_cast (k : ℕ) :
    2 * ((k.choose 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [Nat.choose_two_right]
    have hdvd : 2 ∣ k * (k - 1) := by
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · cases t with
        | zero => simp
        | succ t =>
          have hsub : t + 1 + (t + 1) - 1 = 2 * t + 1 := by omega
          rw [hsub]
          exact ⟨(t + 1) * (2 * t + 1), by ring⟩
      · have hsub : 2 * t + 1 - 1 = 2 * t := by omega
        rw [hsub]
        exact ⟨(2 * t + 1) * t, by ring⟩
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd, Nat.cast_mul,
      Nat.cast_sub hk, Nat.cast_one]

private lemma choose_two_cast (k : ℕ) :
    ((k.choose 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  linarith [two_mul_choose_two_cast k]

private lemma rpow_three_halves_sq (x : ℝ) (hx : 0 ≤ x) :
    (x ^ ((3 : ℝ) / 2)) ^ 2 = x ^ 3 := by
  rw [← Real.rpow_natCast (x ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hx,
    show ((3 : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

end Helpers

/-! ### Vertex-wise lower bound and Cauchy–Schwarz summation (`main.tex` lines 242–262) -/

section LowerBoundAndCauchySchwarz

/-- Vertex-wise cross-block lower bound (`main.tex` lines 244–247):
$\sum_{\{B_1, B_2\} \in \binom{\mathcal{B}(v)}{2}} a_{B_1}(v) a_{B_2}(v) \ge
2(d_b(v) - 1)(d_s(v) - d_b(v))$. -/
theorem vertex_crossBlock_sum_ge {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (v : V) :
    2 * ((blockDegree H v : ℝ) - 1) * ((shadowDegree H v : ℝ) - (blockDegree H v : ℝ)) ≤
      ∑ pair ∈ (blocksContaining H v).powersetCard 2, ∏ B ∈ pair, (B.neighborCard v : ℝ) := by
  let S := blocksContaining H v
  let a : Block H → ℝ := fun B ↦ (B.neighborCard v : ℝ)
  have hpair_ge : ∀ pair ∈ S.powersetCard 2,
      2 * (∑ B ∈ pair, a B) - 4 ≤ ∏ B ∈ pair, a B := by
    intro pair hpair
    rcases mem_powersetCard.mp hpair with ⟨hpS, hpc⟩
    rcases card_eq_two.mp hpc with ⟨B₁, B₂, hne, rfl⟩
    have ha₁ : 2 ≤ a B₁ := by
      have h2 := two_le_neighborCard_of_mem_blocksContaining (hpS (mem_insert_self B₁ {B₂}))
      dsimp only [a]
      exact_mod_cast h2
    have ha₂ : 2 ≤ a B₂ := by
      have h2 := two_le_neighborCard_of_mem_blocksContaining
        (hpS (mem_insert_of_mem (mem_singleton_self B₂)))
      dsimp only [a]
      exact_mod_cast h2
    rw [sum_pair hne, prod_pair hne]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha₁) (sub_nonneg.mpr ha₂)]
  have hsum_le : ∑ pair ∈ S.powersetCard 2, (2 * (∑ B ∈ pair, a B) - 4) ≤
      ∑ pair ∈ S.powersetCard 2, ∏ B ∈ pair, a B :=
    sum_le_sum hpair_ge
  have hsum_eq : ∑ pair ∈ S.powersetCard 2, (2 * (∑ B ∈ pair, a B) - 4) =
      2 * ((#S : ℝ) - 1) * ((∑ B ∈ S, a B) - (#S : ℝ)) := by
    rw [sum_sub_distrib, ← mul_sum, sum_powersetCard_two_sum, sum_const, nsmul_eq_mul,
      card_powersetCard]
    have hch := two_mul_choose_two_cast (#S)
    linarith
  have hS_card : (#S : ℝ) = (blockDegree H v : ℝ) := by rw [blockDegree_def]
  have hS_sum : ∑ B ∈ S, a B = (shadowDegree H v : ℝ) := by
    have hnat : ∑ B ∈ S, B.neighborCard v = shadowDegree H v :=
      sum_neighborCard_eq_shadowDegree H v
    dsimp only [a]
    exact_mod_cast hnat
  rw [hsum_eq, hS_card, hS_sum] at hsum_le
  exact hsum_le

/-- Vertex-wise quadratic lower bound (`main.tex` lines 248–253):
$\binom{d_s(v)}{2} + \sum_{\{B_1, B_2\} \in \binom{\mathcal{B}(v)}{2}} a_{B_1}(v) a_{B_2}(v) \ge
\left(\frac{d_s(v)}{\sqrt{2}} + (2 - \sqrt{2}) d_b(v)\right)^2 - \frac{5}{2} d_s(v) + 2 d_b(v)$. -/
theorem vertex_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (v : V) :
    ((shadowDegree H v : ℝ) / Real.sqrt 2 + (2 - Real.sqrt 2) * (blockDegree H v : ℝ)) ^ 2 -
        (5 / 2 : ℝ) * (shadowDegree H v : ℝ) + 2 * (blockDegree H v : ℝ) ≤
      ((shadowDegree H v).choose 2 : ℝ) +
        ∑ pair ∈ (blocksContaining H v).powersetCard 2, ∏ B ∈ pair, (B.neighborCard v : ℝ) := by
  have hcb := vertex_crossBlock_sum_ge H v
  have hchoose := choose_two_cast (shadowDegree H v)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hds_ge : 2 * (blockDegree H v : ℝ) ≤ (shadowDegree H v : ℝ) := by
    exact_mod_cast two_mul_blockDegree_le_shadowDegree H v
  have hdb_nonneg : (0 : ℝ) ≤ (blockDegree H v : ℝ) := Nat.cast_nonneg _
  have hrem_nonneg : 0 ≤ (4 - 2 * Real.sqrt 2) * (blockDegree H v : ℝ) *
      ((shadowDegree H v : ℝ) - 2 * (blockDegree H v : ℝ)) :=
    mul_nonneg (mul_nonneg (by linarith) hdb_nonneg) (sub_nonneg.mpr hds_ge)
  let ds : ℝ := (shadowDegree H v : ℝ)
  let db : ℝ := (blockDegree H v : ℝ)
  have hinv : ds / Real.sqrt 2 = ds * Real.sqrt 2 / 2 := by
    field_simp
    rw [hsqrt2_sq]
  have halg : (ds * (ds - 1) / 2 + 2 * (db - 1) * (ds - db)) -
      ((ds / Real.sqrt 2 + (2 - Real.sqrt 2) * db) ^ 2 - (5 / 2 : ℝ) * ds + 2 * db) =
      (4 - 2 * Real.sqrt 2) * db * (ds - 2 * db) := by
    rw [hinv]
    linear_combination
      (-(ds ^ 2 / 4 + db ^ 2 - ds * db)) * hsqrt2_sq
  change (ds / Real.sqrt 2 + (2 - Real.sqrt 2) * db) ^ 2 - (5 / 2 : ℝ) * ds + 2 * db ≤
      ((shadowDegree H v).choose 2 : ℝ) +
        ∑ pair ∈ (blocksContaining H v).powersetCard 2, ∏ B ∈ pair, (B.neighborCard v : ℝ)
  linarith

/-- Summing the vertex lower bound over all vertices of a Berge-$C_4$-free `3`-uniform hypergraph
gives $\sum_v (d_s(v)/\sqrt{2} + (2-\sqrt{2}) d_b(v))^2 \le P + Q + 13m$
(`main.tex` lines 253–256). -/
theorem sum_weighted_sq_le_pathCount_add_crossBlockPathCount {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : H.IsBergeFree (SimpleGraph.cycleGraph 4)) :
    ∑ v : V, ((shadowDegree H v : ℝ) / Real.sqrt 2 +
        (2 - Real.sqrt 2) * (blockDegree H v : ℝ)) ^ 2 ≤
      (pathCount H : ℝ) + (crossBlockPathCount H : ℝ) + 13 * (#H.edges : ℝ) := by
  have hsum_v : ∑ v : V, (((shadowDegree H v : ℝ) / Real.sqrt 2 +
        (2 - Real.sqrt 2) * (blockDegree H v : ℝ)) ^ 2 -
        (5 / 2 : ℝ) * (shadowDegree H v : ℝ) + 2 * (blockDegree H v : ℝ)) ≤
      ∑ v : V, (((shadowDegree H v).choose 2 : ℝ) +
        ∑ pair ∈ (blocksContaining H v).powersetCard 2, ∏ B ∈ pair, (B.neighborCard v : ℝ)) :=
    sum_le_sum fun v _ ↦ vertex_lower_bound H v
  have hlhs : ∑ v : V, (((shadowDegree H v : ℝ) / Real.sqrt 2 +
        (2 - Real.sqrt 2) * (blockDegree H v : ℝ)) ^ 2 -
        (5 / 2 : ℝ) * (shadowDegree H v : ℝ) + 2 * (blockDegree H v : ℝ)) =
      (∑ v : V, ((shadowDegree H v : ℝ) / Real.sqrt 2 +
        (2 - Real.sqrt 2) * (blockDegree H v : ℝ)) ^ 2) -
        (5 / 2 : ℝ) * (∑ v : V, (shadowDegree H v : ℝ)) +
        2 * (∑ v : V, (blockDegree H v : ℝ)) := by
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  have hrhs : ∑ v : V, (((shadowDegree H v).choose 2 : ℝ) +
        ∑ pair ∈ (blocksContaining H v).powersetCard 2, ∏ B ∈ pair, (B.neighborCard v : ℝ)) =
      (pathCount H : ℝ) + (crossBlockPathCount H : ℝ) := by
    rw [sum_add_distrib, pathCount_def, crossBlockPathCount_def]
    push_cast
    rfl
  have hds_sum : ∑ v : V, (shadowDegree H v : ℝ) ≤ 6 * (#H.edges : ℝ) := by
    exact_mod_cast sum_shadowDegree_le_six_mul H
  have hdb_sum : (#H.edges : ℝ) ≤ ∑ v : V, (blockDegree H v : ℝ) := by
    exact_mod_cast card_edges_le_sum_blockDegree hfree
  rw [hlhs, hrhs] at hsum_v
  linarith

/-- Key quadratic inequality (`main.tex` lines 258–261):
$(2 + \sqrt{2})^2 m^2 \le n^3 + 46 m n$ for every Berge-$C_4$-free `3`-uniform hypergraph on `n`
vertices with `m` hyperedges. -/
theorem sq_coeff_mul_card_edges_le {V : Type*} [Fintype V]
    {H : UniformHypergraph 3 V} (hfree : H.IsBergeFree (SimpleGraph.cycleGraph 4)) :
    (2 + Real.sqrt 2) ^ 2 * (#H.edges : ℝ) ^ 2 ≤
      (Fintype.card V : ℝ) ^ 3 + 46 * (#H.edges : ℝ) * (Fintype.card V : ℝ) := by
  classical
  let n : ℝ := (Fintype.card V : ℝ)
  let m : ℝ := (#H.edges : ℝ)
  let f : V → ℝ := fun v ↦
    (shadowDegree H v : ℝ) / Real.sqrt 2 + (2 - Real.sqrt 2) * (blockDegree H v : ℝ)
  have hPQ_up : (pathCount H : ℝ) + (crossBlockPathCount H : ℝ) ≤ n ^ 2 + 33 * m := by
    have hnat := pathCount_add_crossBlockPathCount_le hfree
    dsimp only [n, m]
    exact_mod_cast hnat
  have hsum_sq : ∑ v : V, f v ^ 2 ≤ n ^ 2 + 46 * m :=
    (sum_weighted_sq_le_pathCount_add_crossBlockPathCount hfree).trans (by linarith)
  have hn_nonneg : 0 ≤ n := Nat.cast_nonneg _
  have hm_nonneg : 0 ≤ m := Nat.cast_nonneg _
  have hcs : (∑ v : V, f v) ^ 2 ≤ n * ∑ v : V, f v ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun _ ↦ (1 : ℝ)) f
    simpa [n] using h
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hds_low : 4 * m ≤ ∑ v : V, (shadowDegree H v : ℝ) := by
    have hnat := four_mul_card_edges_le_sum_shadowDegree hfree
    dsimp only [m]
    exact_mod_cast hnat
  have hdb_low : m ≤ ∑ v : V, (blockDegree H v : ℝ) := by
    have hnat := card_edges_le_sum_blockDegree hfree
    dsimp only [m]
    exact_mod_cast hnat
  have hsum_f_eq : ∑ v : V, f v =
      (∑ v : V, (shadowDegree H v : ℝ)) / Real.sqrt 2 +
        (2 - Real.sqrt 2) * ∑ v : V, (blockDegree H v : ℝ) := by
    simp only [f, sum_add_distrib, div_eq_mul_inv, ← sum_mul, ← mul_sum]
  have hsum_f_ge : (2 + Real.sqrt 2) * m ≤ ∑ v : V, f v := by
    have hdiv_ge : (4 * m) / Real.sqrt 2 ≤ (∑ v : V, (shadowDegree H v : ℝ)) / Real.sqrt 2 :=
      div_le_div_of_nonneg_right hds_low hsqrt2_pos.le
    have hmul_ge : (2 - Real.sqrt 2) * m ≤
        (2 - Real.sqrt 2) * ∑ v : V, (blockDegree H v : ℝ) :=
      mul_le_mul_of_nonneg_left hdb_low (sub_nonneg.mpr hsqrt2_lt.le)
    have hid : (4 * m) / Real.sqrt 2 + (2 - Real.sqrt 2) * m = (2 + Real.sqrt 2) * m := by
      have hne : Real.sqrt 2 ≠ 0 := hsqrt2_pos.ne'
      field_simp
      nlinarith [hsqrt2_sq]
    linarith
  have hc_nonneg : 0 ≤ (2 + Real.sqrt 2) * m :=
    mul_nonneg (by linarith [hsqrt2_pos]) hm_nonneg
  have hsq_le : ((2 + Real.sqrt 2) * m) ^ 2 ≤ (∑ v : V, f v) ^ 2 :=
    pow_le_pow_left₀ hc_nonneg hsum_f_ge 2
  calc (2 + Real.sqrt 2) ^ 2 * m ^ 2
      = ((2 + Real.sqrt 2) * m) ^ 2 := by ring
    _ ≤ (∑ v : V, f v) ^ 2 := hsq_le
    _ ≤ n * ∑ v : V, f v ^ 2 := hcs
    _ ≤ n * (n ^ 2 + 46 * m) := mul_le_mul_of_nonneg_left hsum_sq hn_nonneg
    _ = n ^ 3 + 46 * m * n := by ring

end LowerBoundAndCauchySchwarz

/-! ### Main Theorem (`thm:main`, `main.tex` lines 79–84) -/

section MainTheorem

/-- Explicit quantitative upper bound for every Berge-$C_4$-free `3`-uniform hypergraph on a finite
vertex type `V`:
$|E(H)| \le \frac{|V|^{3/2}}{2 + \sqrt{2}} + \frac{46}{(2 + \sqrt{2})^2} |V|$. -/
theorem card_edges_le_of_isBergeFree_cycleGraph_four {V : Type*} [Fintype V]
    (H : UniformHypergraph 3 V) (hfree : H.IsBergeFree (SimpleGraph.cycleGraph 4)) :
    (#H.edges : ℝ) ≤
      (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2) / (2 + Real.sqrt 2) +
        (46 / (2 + Real.sqrt 2) ^ 2) * (Fintype.card V : ℝ) := by
  classical
  have hquad := sq_coeff_mul_card_edges_le hfree
  let c : ℝ := 2 + Real.sqrt 2
  let n : ℝ := (Fintype.card V : ℝ)
  let m : ℝ := (#H.edges : ℝ)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hn_nonneg : 0 ≤ n := Nat.cast_nonneg _
  let A : ℝ := n ^ ((3 : ℝ) / 2)
  let B : ℝ := 23 * n / c
  have hA_nonneg : 0 ≤ A := Real.rpow_nonneg hn_nonneg _
  have hB_nonneg : 0 ≤ B := div_nonneg (mul_nonneg (by norm_num) hn_nonneg) hc_pos.le
  have hA_sq : A ^ 2 = n ^ 3 := rpow_three_halves_sq n hn_nonneg
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hcomp_sq : (c * m - B) ^ 2 ≤ (A + B) ^ 2 := by
    have hdiff : (c * m - B) ^ 2 = c ^ 2 * m ^ 2 - 46 * m * n + B ^ 2 := by
      dsimp [B]
      field_simp
      ring
    have hle1 : c ^ 2 * m ^ 2 - 46 * m * n + B ^ 2 ≤ A ^ 2 + B ^ 2 := by
      rw [hA_sq]
      linarith [hquad]
    have hle2 : A ^ 2 + B ^ 2 ≤ (A + B) ^ 2 := by
      nlinarith [mul_nonneg hA_nonneg hB_nonneg]
    linarith
  have hlin : c * m - B ≤ A + B := by
    by_contra hlt
    push Not at hlt
    have hpos_rhs : 0 ≤ A + B := add_nonneg hA_nonneg hB_nonneg
    have hlt_sq : (A + B) ^ 2 < (c * m - B) ^ 2 :=
      pow_lt_pow_left₀ hlt hpos_rhs (by norm_num)
    linarith
  have hcm : c * m ≤ A + 2 * B := by linarith
  have hdiv : m ≤ (A + 2 * B) / c := (le_div_iff₀' hc_pos).mpr hcm
  have hrew : (A + 2 * B) / c = A / c + (46 / c ^ 2) * n := by
    dsimp [B]
    field_simp
    ring
  exact hdiv.trans_eq hrew

/-- Explicit quantitative upper bound for the Berge-$C_4$ extremal number $\mathrm{ex}_3(n,
\mathrm{BC}_4)$ holding for every `n : ℕ`. -/
theorem bergeExtremalNumber_three_cycleGraph_four_le (n : ℕ) :
    (bergeExtremalNumber 3 n (SimpleGraph.cycleGraph 4) : ℝ) ≤
      (n : ℝ) ^ ((3 : ℝ) / 2) / (2 + Real.sqrt 2) +
        (46 / (2 + Real.sqrt 2) ^ 2) * (n : ℝ) := by
  rcases exists_isBergeFree_card_edges_eq_bergeExtremalNumber 3 n with ⟨H, hfree, hcard⟩
  have hbound := card_edges_le_of_isBergeFree_cycleGraph_four H hfree
  simpa [hcard] using hbound

/-- **Theorem 1** (`\ref{thm:main}`): for every `n`, $\mathrm{ex}_3(n, \mathrm{BC}_4) \le
\frac{n^{3/2}}{2 + \sqrt{2}} + O(n)$. -/
theorem bergeExtremalNumber_three_cycleGraph_four_le_isBigO :
    ∃ g : ℕ → ℝ, g =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ, (bergeExtremalNumber 3 n (SimpleGraph.cycleGraph 4) : ℝ) ≤
        (n : ℝ) ^ ((3 : ℝ) / 2) / (2 + Real.sqrt 2) + g n := by
  let C : ℝ := 46 / (2 + Real.sqrt 2) ^ 2
  have hC_nonneg : 0 ≤ C := by positivity
  refine ⟨fun n : ℕ ↦ C * (n : ℝ), Asymptotics.IsBigO.of_bound C ?_, fun n ↦
    bergeExtremalNumber_three_cycleGraph_four_le n⟩
  filter_upwards with n
  rw [norm_mul, Real.norm_of_nonneg hC_nonneg]

end MainTheorem

end Papers.arxiv_2606_07126
