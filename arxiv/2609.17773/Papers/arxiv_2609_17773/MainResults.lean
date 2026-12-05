module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sammy Luo, Zixuan Xu, "Generalized short
   monochromatic odd cycles", arXiv:2609.17773, https://arxiv.org/abs/2609.17773. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17773.DayJohnsonLowerBound
public import Papers.arxiv_2609_17773.SpectralUpperBound

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Main Theorems, $r = 2$ Equivalence, and Non-Vacuity Witnesses

This module proves the exact $r = 2$ correspondence `L(k) = 2 * L_2(k) + 1`, the $r = 2$ odd-cycle
specialization of the general upper bound, the combined two-sided bounds on `L_r(k)`, and
intended-domain non-vacuity and concrete graph witnesses for Sammy Luo and Zixuan Xu,
"Generalized Short Monochromatic Odd Cycles" (`arXiv:2609.17773`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_17773.three_le_oddCycleRamseyLen`,
  `Papers.arxiv_2609_17773.odd_oddCycleRamseyLen`,
  `Papers.arxiv_2609_17773.oddCycleRamseyLen_eq_two_mul_add_one`:
  exact parity and identity `L(k) = 2 * L_2(k) + 1` for all `k ≥ 1`.
- `Papers.arxiv_2609_17773.exists_oddCycleAtMost_of_edgeLabeling`,
  `Papers.arxiv_2609_17773.oddCycleRamseyLen_upper_bound`:
  recovery of the $O(k^{3/2} \delta^{-1/2})$ and $O(k^{3/2} 2^{k/2})$ odd-cycle bounds at `r = 2`.
- `Papers.arxiv_2609_17773.chromaticDiamRamsey_two_sided_bounds`:
  combined uniform upper and lower bounds on `L_r(k)` for `r ≥ 2` and `k ≥ 1`.
- `Papers.arxiv_2609_17773.exists_highChromatic_smallDiam_nonvacuity`,
  `Papers.arxiv_2609_17773.chromaticDiamRamsey_two_one`,
  `Papers.arxiv_2609_17773.oddCycleRamseyLen_one`,
  `Papers.arxiv_2609_17773.braceletGraph_three_three_witness`:
  intended-domain joint-satisfiability, base evaluations `L_2(1) = 1` and `L(1) = 3`, and
  concrete witness for $B_{3,3}$.
-/

public section

namespace Papers.arxiv_2609_17773

/-! ### 1. Exact Correspondence at $r = 2$ -/

section CaseTwoEquivalence

/-- For every `k ≥ 1`, `3 ≤ L(k)`. -/
theorem three_le_oddCycleRamseyLen {k : ℕ} (hk : 1 ≤ k) : 3 ≤ oddCycleRamseyLen k := by
  rw [le_oddCycleRamseyLen_iff]
  intro m hm
  let C : SimpleGraph.TopEdgeLabeling (Fin (2 ^ k + 1)) (Fin k) := fun _ ↦ ⟨0, hk⟩
  refine ⟨C, fun i hcyc ↦ ?_⟩
  rw [hasOddCycleAtMost_iff] at hcyc
  obtain ⟨u, c, hc, _, hlen⟩ := hcyc
  have h3 := hc.three_le_length
  omega

/-- For every `k ≥ 1`, `L(k)` is odd. -/
theorem odd_oddCycleRamseyLen {k : ℕ} (hk : 1 ≤ k) : Odd (oddCycleRamseyLen k) := by
  by_contra heven
  rw [Nat.not_odd_iff_even] at heven
  have h3 := three_le_oddCycleRamseyLen hk
  let L := oddCycleRamseyLen k
  have hle : L ≤ L - 1 := by
    rw [oddCycleRamseyLen_le_iff]
    intro C
    obtain ⟨i, hi⟩ := oddCycleRamseyLen_spec k C
    refine ⟨i, ?_⟩
    rw [hasOddCycleAtMost_iff] at hi ⊢
    obtain ⟨u, c, hc, hodd, hlen⟩ := hi
    have hne : c.length ≠ L := fun heq ↦ by
      have hceven : Even c.length := heq ▸ heven
      exact (Nat.not_even_iff_odd.mpr hodd) hceven
    exact ⟨u, c, hc, hodd, by omega⟩
  omega

/-- Exact correspondence between Erdős–Graham's `L(k)` and `L_2(k)`: for every `k ≥ 1`,
`L(k) = 2 * L_2(k) + 1`. -/
theorem oddCycleRamseyLen_eq_two_mul_add_one {k : ℕ} (hk : 1 ≤ k) :
    oddCycleRamseyLen k = 2 * chromaticDiamRamsey 2 k + 1 := by
  refine le_antisymm (oddCycleRamseyLen_le_two_mul_add_one k) ?_
  have h3 := three_le_oddCycleRamseyLen hk
  obtain ⟨d, hd⟩ := odd_oddCycleRamseyLen hk
  have hd_le : chromaticDiamRamsey 2 k ≤ d := by
    rw [chromaticDiamRamsey_le_iff]
    intro C
    obtain ⟨i, hi⟩ := oddCycleRamseyLen_spec k C
    rw [hd] at hi
    exact ⟨i, (hasSmallHighChromaticSubgraph_two_iff_hasOddCycleAtMost _ _).mpr hi⟩
  omega

/-- Specialization of `exists_highChromatic_smallDiam_of_edgeLabeling` to `r = 2`: in every
`k`-edge-coloring of `K_n` with `n = (1 + δ) * 2^k` and `0 < δ ≤ 1`, some color contains an odd
cycle of length at most `15 * k^(3/2) * δ^(-1/2)`. -/
theorem exists_oddCycleAtMost_of_edgeLabeling {k n : ℕ} {δ : ℝ}
    (hk : 1 ≤ k) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hn : (n : ℝ) = (1 + δ) * (2 : ℝ) ^ k)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)) :
    ∃ i : Fin k, ∃ l : ℕ,
      (l : ℝ) ≤ 15 * (k : ℝ) ^ (3 / 2 : ℝ) * δ ^ (-1 / 2 : ℝ) ∧
        HasOddCycleAtMost (C.labelGraph i) l := by
  obtain ⟨i, d, hd, hsub⟩ :=
    exists_highChromatic_smallDiam_of_edgeLabeling (r := 2) le_rfl hk hδ_pos hδ_le hn C
  refine ⟨i, 2 * d + 1, ?_, (hasSmallHighChromaticSubgraph_two_iff_hasOddCycleAtMost _ _).mp hsub⟩
  have hk_rpow : 1 ≤ (k : ℝ) ^ (3 / 2 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)
  have hδ_rpow : 1 ≤ δ ^ (-1 / 2 : ℝ) := by
    have h1 : δ ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hδ_pos.le hδ_le (by norm_num)
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hδ_pos.le]
    exact one_le_inv_iff₀.mpr ⟨Real.rpow_pos_of_pos hδ_pos _, h1⟩
  have hprod : 1 ≤ (k : ℝ) ^ (3 / 2 : ℝ) * δ ^ (-1 / 2 : ℝ) :=
    one_le_mul_of_one_le_of_one_le hk_rpow hδ_rpow
  have hlog2 : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hmul : 20 * Real.log 2 * ((k : ℝ) ^ (3 / 2 : ℝ) * δ ^ (-1 / 2 : ℝ)) ≤
      20 * (7 / 10) * ((k : ℝ) ^ (3 / 2 : ℝ) * δ ^ (-1 / 2 : ℝ)) := by gcongr
  push_cast
  calc 2 * (d : ℝ) + 1
    _ ≤ 2 * (10 * (k : ℝ) ^ (3 / 2 : ℝ) * δ ^ (-1 / 2 : ℝ) * Real.log 2) + 1 := by linarith
    _ = 20 * Real.log 2 * ((k : ℝ) ^ (3 / 2 : ℝ) * δ ^ (-1 / 2 : ℝ)) + 1 := by ring
    _ ≤ 20 * (7 / 10) * ((k : ℝ) ^ (3 / 2 : ℝ) * δ ^ (-1 / 2 : ℝ)) +
          ((k : ℝ) ^ (3 / 2 : ℝ) * δ ^ (-1 / 2 : ℝ)) := by linarith
    _ = 15 * (k : ℝ) ^ (3 / 2 : ℝ) * δ ^ (-1 / 2 : ℝ) := by ring

/-- Upper bound on Erdős–Graham's `L(k)` deduced from `L(k) = 2 * L_2(k) + 1` and `thm:ub`:
for all `k ≥ 1`, `L(k) ≤ 15 * k^(3/2) * 2^(k/2)`. -/
theorem oddCycleRamseyLen_upper_bound {k : ℕ} (hk : 1 ≤ k) :
    (oddCycleRamseyLen k : ℝ) ≤ 15 * (k : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2) := by
  rw [oddCycleRamseyLen_eq_two_mul_add_one hk]
  have hub := chromaticDiamRamsey_upper_bound (r := 2) le_rfl hk
  have hk_rpow : 1 ≤ (k : ℝ) ^ (3 / 2 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)
  have h2_rpow : 1 ≤ (2 : ℝ) ^ ((k : ℝ) / 2) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hprod : 1 ≤ (k : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2) :=
    one_le_mul_of_one_le_of_one_le hk_rpow h2_rpow
  have hlog2 : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hmul : 20 * Real.log 2 * ((k : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)) ≤
      20 * (7 / 10) * ((k : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)) := by gcongr
  push_cast
  calc 2 * (chromaticDiamRamsey 2 k : ℝ) + 1
    _ ≤ 2 * (10 * (k : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2) * Real.log 2) + 1 := by linarith
    _ = 20 * Real.log 2 * ((k : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)) + 1 := by ring
    _ ≤ 20 * (7 / 10) * ((k : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)) +
          ((k : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)) := by linarith
    _ = 15 * (k : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2) := by ring

end CaseTwoEquivalence

/-! ### 2. Combined Two-Sided Bounds on $L_r(k)$ -/

section TwoSided

/-- Combined uniform lower and upper bounds on `L_r(k)` (`thm:ub` and `thm:lb`): there exist
constants `c > 0` and `C₀ > 0` such that for all integers `r ≥ 2` and `k ≥ 1`,
`2^(c * √(log k)) ≤ L_r(k) ≤ C₀ * k^(3/2) * r^(k/2) * log r`. -/
theorem chromaticDiamRamsey_two_sided_bounds :
    ∃ c C₀ : ℝ, 0 < c ∧ 0 < C₀ ∧
      ∀ r : ℕ, 2 ≤ r → ∀ k : ℕ, 1 ≤ k →
        (2 : ℝ) ^ (c * Real.sqrt (Real.log k)) ≤ (chromaticDiamRamsey r k : ℝ) ∧
          (chromaticDiamRamsey r k : ℝ) ≤
            C₀ * (k : ℝ) ^ (3 / 2 : ℝ) * (r : ℝ) ^ ((k : ℝ) / 2) * Real.log r := by
  obtain ⟨c, hc, hlb, _⟩ := chromaticDiamRamsey_lower_bound_omega
  obtain ⟨C₀, hC₀, hub⟩ := chromaticDiamRamsey_upper_bound_exists
  exact ⟨c, C₀, hc, hC₀, fun r hr k hk ↦ ⟨hlb r hr k hk, hub r hr k hk⟩⟩

end TwoSided

/-! ### 3. Intended-Domain Non-Vacuity and Concrete Witnesses -/

section Witnesses

/-- Intended-domain joint satisfiability witness for
`exists_highChromatic_smallDiam_of_edgeLabeling` at `r = 3`, `k = 2`, `δ = 1/3`, `n = 12`, together
with a concrete `2`-edge-coloring of `K₁₂`. -/
theorem exists_highChromatic_smallDiam_nonvacuity :
    ∃ (r k n : ℕ) (δ : ℝ) (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)),
      2 ≤ r ∧ 1 ≤ k ∧ 0 < δ ∧ δ ≤ 1 ∧ (n : ℝ) = (1 + δ) * (r : ℝ) ^ k ∧
        ∃ i : Fin k, ∃ d : ℕ,
          (d : ℝ) ≤ 10 * (k : ℝ) ^ (3 / 2 : ℝ) * δ ^ (-1 / 2 : ℝ) * Real.log r ∧
            HasSmallHighChromaticSubgraph (C.labelGraph i) r d := by
  let C : SimpleGraph.TopEdgeLabeling (Fin 12) (Fin 2) := fun _ ↦ 0
  have hn : ((12 : ℕ) : ℝ) = (1 + (1 / 3 : ℝ)) * (3 : ℝ) ^ 2 := by norm_num
  obtain ⟨i, d, hd, hsub⟩ := exists_highChromatic_smallDiam_of_edgeLabeling
    (r := 3) (k := 2) (n := 12) (δ := 1 / 3)
    (by decide) (by decide) (by norm_num) (by norm_num) hn C
  exact ⟨3, 2, 12, 1 / 3, C, by decide, by decide, by norm_num, by norm_num, hn, i, d, hd, hsub⟩

/-- Exact evaluation at `r = 2, k = 1`: `L_2(1) = 1`. -/
theorem chromaticDiamRamsey_two_one : chromaticDiamRamsey 2 1 = 1 := by
  refine le_antisymm ?_
    (chromaticDiamRamsey_ge_two_pow_of_le (k := 1) (t := 0) (by decide) (by norm_num))
  rw [chromaticDiamRamsey_le_iff]
  intro C
  refine ⟨0, ?_⟩
  rw [hasSmallHighChromaticSubgraph_iff_ediam]
  let H : (C.labelGraph 0).Subgraph := ⊤
  have htop : C.labelGraph 0 = ⊤ := by
    ext u v
    rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Fin.eq_zero _⟩⟩
  have htop_adj : ∀ a b : Fin (2 ^ 1 + 1), (C.labelGraph 0).Adj a b ↔ a ≠ b := fun a b ↦ by
    rw [htop, SimpleGraph.top_adj]
  have hcoe_top : ∀ x y : H.verts, H.coe.Adj x y ↔ x ≠ y := fun x y ↦
    (htop_adj x.1 y.1).trans Subtype.coe_ne_coe
  refine ⟨H, ⟨0, trivial⟩, ?_, ?_⟩
  · refine SimpleGraph.ediam_le_of_edist_le fun x y ↦ ?_
    by_cases hxy : x = y
    · subst hxy; simp
    · have hadj : H.coe.Adj x y := (hcoe_top x y).mpr hxy
      simpa using SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj .nil)
  · have hnc : ¬ H.coe.Colorable 2 := fun hcol ↦ by
      obtain ⟨col⟩ := hcol
      have hadj01 : H.coe.Adj ⟨0, trivial⟩ ⟨1, trivial⟩ :=
        (hcoe_top _ _).mpr (mt (congrArg Subtype.val) (show (0 : Fin (2 ^ 1 + 1)) ≠ 1 by decide))
      have hadj02 : H.coe.Adj ⟨0, trivial⟩ ⟨2, trivial⟩ :=
        (hcoe_top _ _).mpr (mt (congrArg Subtype.val) (show (0 : Fin (2 ^ 1 + 1)) ≠ 2 by decide))
      have hadj12 : H.coe.Adj ⟨1, trivial⟩ ⟨2, trivial⟩ :=
        (hcoe_top _ _).mpr (mt (congrArg Subtype.val) (show (1 : Fin (2 ^ 1 + 1)) ≠ 2 by decide))
      have h01 := col.valid hadj01
      have h02 := col.valid hadj02
      have h12 := col.valid hadj12
      omega
    have hlt : ((2 : ℕ) : ℕ∞) < H.coe.chromaticNumber := by
      by_contra! hle
      exact hnc (SimpleGraph.chromaticNumber_le_iff_colorable.mp hle)
    exact Order.add_one_le_of_lt hlt

/-- Exact evaluation at `k = 1`: `L(1) = 3`. -/
theorem oddCycleRamseyLen_one : oddCycleRamseyLen 1 = 3 := by
  rw [oddCycleRamseyLen_eq_two_mul_add_one le_rfl, chromaticDiamRamsey_two_one]

/-- Concrete witness for the bracelet graph $B_{3,3}$ on 10 vertices: $\chi(B_{3,3}) = 4$, the
endpoint pair `{0, 9}` and the big-bead pair `{1, 2}` are adjacent, while consecutive little
beads `0` and `3` are non-adjacent. -/
theorem braceletGraph_three_three_witness :
    (braceletGraph 3 3).chromaticNumber = 4 ∧
      (braceletGraph 3 3).Adj 0 9 ∧
      (braceletGraph 3 3).Adj 1 2 ∧
      ¬ (braceletGraph 3 3).Adj 0 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using chromaticNumber_braceletGraph (r := 3) (n := 3) (by decide) (by decide)
  · exact braceletGraph_adj_of_ends (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩)
  · exact braceletGraph_adj_of_block (m := 0) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hadj
    rw [braceletGraph_adj_zero_iff (by decide) (by decide)] at hadj
    norm_num at hadj

end Witnesses

end Papers.arxiv_2609_17773
