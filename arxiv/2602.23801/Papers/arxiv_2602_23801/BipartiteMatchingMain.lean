module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbu Cheng, Xinqi Huang, Hong Liu, Bin
   Wang, Zhifei Yan, "Colour diversity in spanning structures under Dirac-type conditions",
   arXiv:2602.23801 (v1), https://arxiv.org/abs/2602.23801v1. Original paper copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2602_23801.ColoringDefs
public import Papers.arxiv_2602_23801.ForestDefs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2602_23801.BipartiteDiracMatching
import Papers.arxiv_2602_23801.NearPerfectMatching

/-!
# Colourful Bipartite Perfect Matchings and Latin Square Transversals

Main Section 1.2 and Section 3 results of `arXiv:2602.23801v1` (*Colour diversity in spanning
structures under Dirac-type conditions* by Xinbu Cheng, Xinqi Huang, Hong Liu, Bin Wang, and
Zhifei Yan): colourful near-perfect matchings, colourful perfect
matchings in Dirac balanced bipartite graphs, the Latin square symbol
diversity corollary, and a concrete non-vacuity witness on `K_{3,3}` colored by `LatinSquare.add`.

## Main declarations

- **Near-perfect matching diversity**:
  `exists_isMatching_colorCount_ge`.
- **Perfect matching diversity**:
  `exists_isPerfectMatching_colorCount_ge`.
- **Latin square symbol diversity (Section 1.2)**:
  `exists_perm_latinSquare_distinct_symbols`.
- **Non-vacuity witness**: `completeBipartite_zmodThree_rainbow_matching_witness`.

## Source correspondence

- Section 3.1: `exists_isMatching_colorCount_ge`.
- Section 1.2 & Section 3.2: `exists_isPerfectMatching_colorCount_ge`.
- Section 1.2 (Latin square transversal remark): `exists_perm_latinSquare_distinct_symbols`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_23801

open SimpleGraph

/-! ### 1. Colourful Near-Perfect Matchings (`prop:matching`) -/

private lemma le_mul_sqrt_of_rpow_le_main {n t : ℕ} (ht : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (t : ℝ)) :
    (n : ℝ) ≤ (t : ℝ) * Real.sqrt (t : ℝ) := by
  have hPow3 := pow_le_pow_left₀ (by positivity) ht 3
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n), show ((2 : ℝ) / 3) * (3 : ℕ) = (2 : ℕ) by
    norm_num, Real.rpow_natCast] at hPow3
  have hSq : (n : ℝ) ^ 2 ≤ ((t : ℝ) * Real.sqrt (t : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg t)]
    linarith [show (t : ℝ) ^ 3 = (t : ℝ) ^ 2 * t by ring]
  by_contra hLt; push Not at hLt
  nlinarith [mul_nonneg (Nat.cast_nonneg t) (Real.sqrt_nonneg t)]

private lemma sixtyFour_le_of_rpow_le {n t : ℕ} (hn : 512 ≤ n)
    (ht : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (t : ℝ)) : 64 ≤ t := by
  have hPow3 := pow_le_pow_left₀ (by positivity) ht 3
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n), show ((2 : ℝ) / 3) * (3 : ℕ) = (2 : ℕ) by
    norm_num, Real.rpow_natCast] at hPow3
  have hNat : 64 ^ 3 ≤ t ^ 3 := by
    have hNatPow : n ^ 2 ≤ t ^ 3 := by exact_mod_cast hPow3
    exact (show 64 ^ 3 ≤ n ^ 2 by nlinarith).trans hNatPow
  by_contra hLt; push Not at hLt
  exact absurd hNat (not_le_of_gt
    ((Nat.pow_le_pow_left (by omega : t ≤ 63) 3).trans_lt (by norm_num)))

/-- Proposition `\label{prop:matching}`: for `1 / 2 < c ≤ 1`, any sufficiently large balanced
bipartite graph of part size `n` with minimum degree at least `c * n` and proper edge coloring `χ`
contains a matching `M` of size at least `n - t` with at least `c * n - 8 * t` colors whenever
`t ≥ n ^ (2 / 3)`. -/
theorem exists_isMatching_colorCount_ge {c : ℝ} (hc₁ : 1 / 2 < c) (hc₂ : c ≤ 1) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {α : Type*} {χ : G.EdgeLabeling α}, G.IsProperEdgeColoring χ →
      ∀ {n t : ℕ}, n₀ ≤ n → (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (t : ℝ) →
      IsBalancedBipartite G n → (∀ v : V, c * (n : ℝ) ≤ (G.degree v : ℝ)) →
      ∃ M : G.Subgraph, M.IsMatching ∧ n - t ≤ M.edgeSet.ncard ∧
        c * (n : ℝ) - 8 * (t : ℝ) ≤ (subgraphColorCount M χ : ℝ) := by
  classical
  refine ⟨512, fun {V} _ G _ {α} {χ} hχ {n t} hn htPow hBal hDeg ↦ ?_⟩
  have hDirac : ∀ v : V, n ≤ 2 * G.degree v := fun v ↦ by
    exact_mod_cast (by nlinarith [hDeg v] : (n : ℝ) ≤ 2 * (G.degree v : ℝ))
  by_cases hnt : n ≤ t
  · refine ⟨⊥, fun _ h ↦ False.elim h, by simp [Nat.sub_eq_zero_of_le hnt], ?_⟩
    have hntR : (n : ℝ) ≤ (t : ℝ) := by exact_mod_cast hnt
    rw [subgraphColorCount_bot, Nat.cast_zero]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · have htn : t < n := lt_of_not_ge hnt
    have ht64 : 64 ≤ t := sixtyFour_le_of_rpow_le hn htPow
    have ht1 : 1 ≤ t := by omega
    obtain ⟨M₀, hM₀m, hM₀card⟩ :=
      exists_isMatching_ncard_eq_of_isBalancedBipartite_dirac G hBal hDirac (Nat.sub_le n t)
    have hSubFin : Finite G.Subgraph := Finite.of_injective
      (fun H : G.Subgraph ↦ (H.verts, H.edgeSet)) fun H₁ H₂ h ↦ by
      have hE : H₁.edgeSet = H₂.edgeSet := congrArg Prod.snd h
      exact Subgraph.ext (congrArg Prod.fst h) (funext fun u ↦ funext fun v ↦ propext (by
        rw [← Subgraph.mem_edgeSet, hE, Subgraph.mem_edgeSet]))
    let S : Set G.Subgraph := {M : G.Subgraph | M.IsMatching ∧ M.edgeSet.ncard = n - t}
    let Sfin := (Set.toFinite S).toFinset
    have hSnon : Sfin.Nonempty := ⟨M₀, (Set.Finite.mem_toFinset _).mpr ⟨hM₀m, hM₀card⟩⟩
    obtain ⟨M, hMS, hMmax⟩ := Finset.exists_max_image Sfin (fun M ↦ subgraphColorCount M χ) hSnon
    obtain ⟨hMm, hMcard⟩ := (Set.Finite.mem_toFinset _).mp hMS
    have hMax : IsMaxColorMatching G χ (n - t) M := isMaxColorMatching_iff.mpr ⟨hMm, hMcard,
      fun M' hM'm hM'card ↦ hMmax M' ((Set.Finite.mem_toFinset _).mpr ⟨hM'm, hM'card⟩)⟩
    by_cases hColGe : c * (n : ℝ) - 8 * (t : ℝ) ≤ (subgraphColorCount M χ : ℝ)
    · exact ⟨M, hMm, hMcard.ge, hColGe⟩
    · have hColLt : (subgraphColorCount M χ : ℝ) ≤ c * (n : ℝ) - 8 * (t : ℝ) :=
        le_of_not_ge hColGe
      let ℓ : ℕ := Nat.floor (c * (n : ℝ) / (4 * (t : ℝ))) + 1
      have htPos : (0 : ℝ) < 4 * (t : ℝ) := by positivity
      have hEllGt : c * (n : ℝ) < 4 * (ℓ : ℝ) * (t : ℝ) := by
        have hFl : c * (n : ℝ) / (4 * (t : ℝ)) < (ℓ : ℝ) := by
          simpa [ℓ] using Nat.lt_floor_add_one (c * (n : ℝ) / (4 * (t : ℝ)))
        linarith [(div_lt_iff₀ htPos).mp hFl]
      have hSqrt8 : (8 : ℝ) ≤ Real.sqrt (t : ℝ) :=
        Real.le_sqrt_of_sq_le (by exact_mod_cast (by nlinarith : 8 ^ 2 ≤ t))
      have hEllLt : (ℓ : ℝ) < Real.sqrt (t : ℝ) / 2 := by
        have hFlLe : (Nat.floor (c * (n : ℝ) / (4 * (t : ℝ))) : ℝ) ≤
            c * (n : ℝ) / (4 * (t : ℝ)) := Nat.floor_le (by positivity)
        have hDivLe : c * (n : ℝ) / (4 * (t : ℝ)) ≤ Real.sqrt (t : ℝ) / 4 := by
          rw [div_le_div_iff₀ htPos (by positivity)]
          have hcn : c * (n : ℝ) ≤ (t : ℝ) * Real.sqrt (t : ℝ) :=
            (mul_le_of_le_one_left (Nat.cast_nonneg n) hc₂).trans
              (le_mul_sqrt_of_rpow_le_main htPow)
          linarith
        have hCast : (ℓ : ℝ) = (Nat.floor (c * (n : ℝ) / (4 * (t : ℝ))) : ℝ) + 1 := by
          simp [ℓ]
        linarith
      obtain ⟨H, hHier, hHM⟩ := exists_matchingHierarchy_of_color_lt hχ hc₂ ht1 htn htPow hBal
        hDeg hEllLt hMax hColLt
      have hCardH : subgraphColorCount (H ℓ) χ = 4 * ℓ * t :=
        (hHier.isRainbow le_rfl).colorCount_eq.trans (hHier.edgeSet_ncard le_rfl)
      have hMono : (4 * (ℓ : ℝ) * (t : ℝ)) ≤ (subgraphColorCount M χ : ℝ) := by
        exact_mod_cast hCardH ▸ subgraphColorCount_mono_le χ hHM
      have htPos1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
      linarith

/-! ### 2. Colourful Perfect Matchings (`thm:bipartite`) -/

/-- Theorem `\label{thm:bipartite}`: for `1 / 2 < c ≤ 1`, there exist `C > 0` and `n₀` such that
every balanced bipartite graph of part size `n ≥ n₀` with minimum degree at least `c * n` and
proper edge coloring `χ` contains a perfect matching with at least `c * n - C * n ^ (2 / 3)`
distinct colors. -/
theorem exists_isPerfectMatching_colorCount_ge {c : ℝ} (hc₁ : 1 / 2 < c) (hc₂ : c ≤ 1) :
    ∃ C > (0 : ℝ), ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {α : Type*} {χ : G.EdgeLabeling α}, G.IsProperEdgeColoring χ →
      ∀ {n : ℕ}, n₀ ≤ n → IsBalancedBipartite G n →
      (∀ v : V, c * (n : ℝ) ≤ (G.degree v : ℝ)) →
      ∃ M : G.Subgraph, M.IsPerfectMatching ∧
        c * (n : ℝ) - C * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (subgraphColorCount M χ : ℝ) := by
  obtain ⟨n₁, hProp⟩ := exists_isMatching_colorCount_ge hc₁ hc₂
  set ε : ℝ := c - 1 / 2 with hε
  have hEps : 0 < ε := by linarith [hε]
  refine ⟨20, by norm_num, max (max n₁ 1) (Nat.ceil (8 / ε ^ 3) + 1),
    fun {V} _ G _ {α} {χ} hχ {n} hn hBal hDeg ↦ ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have h1n : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnCeil : Nat.ceil (8 / ε ^ 3) + 1 ≤ n := le_trans (le_max_right _ _) hn
  let t : ℕ := Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 3))
  have htPow : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (t : ℝ) := Nat.le_ceil _
  have hRpowGe1 : 1 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) :=
    Real.one_le_rpow (by exact_mod_cast h1n) (by positivity)
  have htLt2 : (t : ℝ) < 2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have hLt1 : (t : ℝ) < (n : ℝ) ^ ((2 : ℝ) / 3) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have htEps : (t : ℝ) < ε * (n : ℝ) := by
    have h8Lt : 8 / ε ^ 3 < (n : ℝ) := by
      have hC1 : ((Nat.ceil (8 / ε ^ 3) : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hnCeil
      linarith [Nat.le_ceil (8 / ε ^ 3)]
    have hPowLt : (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 < (ε * (n : ℝ)) ^ 3 := by
      have hLHS : (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = 8 * (n : ℝ) ^ 2 := by
        rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n),
          show ((2 : ℝ) / 3) * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
        norm_num
      have hRHS : (ε * (n : ℝ)) ^ 3 = (ε ^ 3 * (n : ℝ)) * (n : ℝ) ^ 2 := by ring
      have h8Mul : 8 < ε ^ 3 * (n : ℝ) := (div_lt_iff₀' (pow_pos hEps 3)).mp h8Lt
      have hn2Pos : 0 < (n : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1n
        positivity
      rw [hLHS, hRHS]
      exact mul_lt_mul_of_pos_right h8Mul hn2Pos
    have h2Lt : 2 * (n : ℝ) ^ ((2 : ℝ) / 3) < ε * (n : ℝ) := by
      by_contra hNot; push Not at hNot
      exact not_le_of_gt hPowLt (pow_le_pow_left₀ (by positivity) hNot 3)
    exact htLt2.trans h2Lt
  obtain ⟨M, hMm, hMsize, hMcol⟩ := hProp G hχ hn1 htPow hBal hDeg
  obtain ⟨X, Y, hUnion, hBip, hX, hY⟩ := isBalancedBipartite_iff.mp hBal
  have hDegEps : ∀ v : V, (1 / 2 + ε) * (n : ℝ) ≤ (G.degree v : ℝ) := fun v ↦ by
    simpa [hε] using hDeg v
  obtain ⟨M', hM'p, hInter⟩ := exists_isPerfectMatching_inter_card_ge_nat G hBip hUnion hX hY
    hDegEps hMm hMsize htEps
  refine ⟨M', hM'p, ?_⟩
  have hDiffLe : (M.edgeSet \ M'.edgeSet).ncard ≤ 2 * t := by
    have hEqS : M.edgeSet \ (M'.edgeSet ∩ M.edgeSet) = M.edgeSet \ M'.edgeSet := by
      ext e; simp
    have hSdiff := Set.ncard_sdiff_add_ncard_of_subset
      (Set.inter_subset_right : M'.edgeSet ∩ M.edgeSet ⊆ M.edgeSet) (Set.toFinite M.edgeSet)
    rw [hEqS] at hSdiff
    have hMle := isMatching_edgeSet_ncard_le_of_isBalancedBipartite hMm hBal
    omega
  have hColAdd := subgraphColorCount_le_add_ncard_sdiff M M' χ
  have hColBound : (subgraphColorCount M χ : ℝ) ≤ (subgraphColorCount M' χ : ℝ) + 2 * (t : ℝ) := by
    exact_mod_cast hColAdd.trans (Nat.add_le_add_left hDiffLe _)
  linarith

/-! ### 3. Latin Square Symbol Diversity Corollary (Section 1.2) -/

/-- Section 1.2 Latin square corollary: for `1 / 2 < c ≤ 1`, there exist `C > 0` and `n₀` such
that in any `n × n` Latin square `L` (`n ≥ n₀`) and any subset `S` of cells containing at least
`c * n` cells in every row and every column, there is a permutation `σ` supported on `S` whose
entries `L r (σ r)` attain at least `c * n - C * n ^ (2 / 3)` distinct symbols. -/
theorem exists_perm_latinSquare_distinct_symbols {c : ℝ} (hc₁ : 1 / 2 < c) (hc₂ : c ≤ 1) :
    ∃ C > (0 : ℝ), ∃ n₀ : ℕ, ∀ {β : Type*} [Fintype β] [DecidableEq β]
      (L : LatinSquare β) (S : Set (β × β)),
      let n := Fintype.card β
      n₀ ≤ n → (∀ r : β, c * (n : ℝ) ≤ ({col : β | (r, col) ∈ S}.ncard : ℝ)) →
      (∀ col : β, c * (n : ℝ) ≤ ({r : β | (r, col) ∈ S}.ncard : ℝ)) →
      ∃ σ : Equiv.Perm β, (∀ r : β, (r, σ r) ∈ S) ∧
        c * (n : ℝ) - C * (n : ℝ) ^ ((2 : ℝ) / 3) ≤
          ((Set.range fun r : β ↦ L r (σ r)).ncard : ℝ) := by
  classical
  obtain ⟨C, hC, n₀, hThm⟩ := exists_isPerfectMatching_colorCount_ge hc₁ hc₂
  refine ⟨C, hC, n₀, fun {β} _ _ L S ↦ ?_⟩
  intro n hn hRow hCol
  by_cases hNon : Nonempty β
  · let b₀ : β := Classical.arbitrary β
    let G : SimpleGraph (β ⊕ β) :=
      { Adj := fun u v ↦ match u, v with
          | .inl r, .inr col => (r, col) ∈ S
          | .inr col, .inl r => (r, col) ∈ S
          | _, _ => False
        symm := ⟨by rintro (a | a) (b | b) h <;> exact h⟩
        loopless := ⟨by rintro (a | a) h <;> exact h⟩ }
    let rawColor : β ⊕ β → β ⊕ β → β := fun u v ↦ match u, v with
      | .inl r, .inr col => L r col
      | .inr col, .inl r => L r col
      | _, _ => b₀
    have hRawSym : ∀ u v, rawColor u v = rawColor v u := by
      rintro (a | a) (b | b) <;> rfl
    let χ : G.EdgeLabeling β := fun e ↦ Sym2.lift ⟨rawColor, hRawSym⟩ e.1
    have hProper : G.IsProperEdgeColoring χ := isProperEdgeColoring_iff_forall_adj.mpr (by
      rintro (r | col) (u₁ | u₁) (u₂ | u₂) h₁ h₂ hc
      · exact False.elim h₁
      · exact False.elim h₁
      · exact False.elim h₂
      · exact congrArg Sum.inr (L.row_injective r hc)
      · exact congrArg Sum.inl (L.col_injective col hc)
      · exact False.elim h₂
      · exact False.elim h₁
      · exact False.elim h₁)
    have hBal : IsBalancedBipartite G n := by
      refine isBalancedBipartite_iff.mpr ⟨Set.range Sum.inl, Set.range Sum.inr,
        by ext (a | b) <;> simp, ⟨Set.disjoint_left.mpr (by rintro _ ⟨a, rfl⟩ ⟨b, h⟩; cases h),
         by rintro (a | a) (b | b) h; exacts [False.elim h, .inl ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩,
           .inr ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩, False.elim h]⟩, ?_, ?_⟩
      · rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card]
      · rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card]
    have hDeg : ∀ v : β ⊕ β, c * (n : ℝ) ≤ (G.degree v : ℝ) := by
      rintro (r | col)
      · have hEq : G.neighborSet (.inl r) = Sum.inr '' {col : β | (r, col) ∈ S} := by
          ext (c | c) <;> simp [G]
        rw [← G.ncard_neighborSet, hEq, Set.ncard_image_of_injective _ Sum.inr_injective]
        exact hRow r
      · have hEq : G.neighborSet (.inr col) = Sum.inl '' {r : β | (r, col) ∈ S} := by
          ext (r | r) <;> simp [G]
        rw [← G.ncard_neighborSet, hEq, Set.ncard_image_of_injective _ Sum.inl_injective]
        exact hCol col
    obtain ⟨M, hMp, hMcol⟩ := hThm G hProper hn hBal hDeg
    have hRowM (r : β) : ∃! col : β, M.Adj (.inl r) (.inr col) := by
      obtain ⟨w, hw, hwUniq⟩ := hMp.1 (hMp.2 (.inl r))
      rcases w with r' | col
      · exact False.elim (M.adj_sub hw)
      · exact ⟨col, hw, fun c' hc' ↦ Sum.inr.inj (hwUniq (.inr c') hc')⟩
    have hColM (col : β) : ∃! r : β, M.Adj (.inl r) (.inr col) := by
      obtain ⟨w, hw, hwUniq⟩ := hMp.1 (hMp.2 (.inr col))
      rcases w with r | c'
      · exact ⟨r, hw.symm, fun r' hr' ↦ Sum.inl.inj (hwUniq (.inl r') hr'.symm)⟩
      · exact False.elim (M.adj_sub hw)
    let σ : Equiv.Perm β :=
      ⟨fun r ↦ (hRowM r).choose, fun col ↦ (hColM col).choose,
       fun r ↦ ((hColM (hRowM r).choose).choose_spec.2 r (hRowM r).choose_spec.1).symm,
       fun col ↦ ((hRowM (hColM col).choose).choose_spec.2 col (hColM col).choose_spec.1).symm⟩
    have hRangeEq : subgraphColorSet M χ = Set.range fun r : β ↦ L r (σ r) := by
      ext sym; constructor
      · intro hSym; obtain ⟨⟨e, _⟩, heM, rfl⟩ := mem_subgraphColorSet_iff.mp hSym
        induction e using Sym2.ind with | h u v =>
        have huvM : M.Adj u v := Subgraph.mem_edgeSet.mp heM
        rcases u with r | col <;> rcases v with r' | col'
        · exact False.elim (M.adj_sub huvM)
        · obtain rfl := (hRowM r).choose_spec.2 col' huvM; exact ⟨r, rfl⟩
        · obtain rfl := (hRowM r').choose_spec.2 col huvM.symm; exact ⟨r', rfl⟩
        · exact False.elim (M.adj_sub huvM)
      · rintro ⟨r, rfl⟩
        exact mem_subgraphColorSet_iff.mpr ⟨⟨s(.inl r, .inr (σ r)),
          M.adj_sub (hRowM r).choose_spec.1⟩, Subgraph.mem_edgeSet.mpr (hRowM r).choose_spec.1,
          rfl⟩
    refine ⟨σ, fun r ↦ M.adj_sub (hRowM r).choose_spec.1, ?_⟩
    simpa [subgraphColorCount_def, hRangeEq] using hMcol
  · have hEmpty : IsEmpty β := not_nonempty_iff.mp hNon
    refine ⟨Equiv.refl β, fun r ↦ isEmptyElim r, ?_⟩
    have hn0 : n = 0 := Fintype.card_eq_zero
    simp [hn0, Real.zero_rpow (by positivity : ((2 : ℝ) / 3) ≠ 0)]

/-! ### 4. Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: on `K_{3,3}` (`completeBipartiteGraph (ZMod 3) (ZMod 3)`) with the proper
edge coloring induced by `LatinSquare.add (ZMod 3)`, the graph is balanced bipartite of part size
`3` with minimum degree `3 ≥ (2 / 3) * 3`, and the diagonal matching is a `3`-color rainbow
perfect matching. -/
theorem completeBipartite_zmodThree_rainbow_matching_witness :
    let G := completeBipartiteGraph (ZMod 3) (ZMod 3)
    let rawColor : ZMod 3 ⊕ ZMod 3 → ZMod 3 ⊕ ZMod 3 → ZMod 3 := fun u v ↦ match u, v with
      | .inl r, .inr c => LatinSquare.add (ZMod 3) r c
      | .inr c, .inl r => LatinSquare.add (ZMod 3) r c
      | _, _ => 0
    let χ : G.EdgeLabeling (ZMod 3) :=
      fun e ↦ Sym2.lift ⟨rawColor, by rintro (a | a) (b | b) <;> rfl⟩ e.1
    ∃ M : G.Subgraph, IsBalancedBipartite G 3 ∧ G.IsProperEdgeColoring χ ∧
      (∀ [DecidableRel G.Adj] (v : ZMod 3 ⊕ ZMod 3), ((2 : ℝ) / 3) * 3 ≤ (G.degree v : ℝ)) ∧
      M.IsPerfectMatching ∧ IsRainbowSubgraph M χ ∧ subgraphColorCount M χ = 3 := by
  intro G rawColor χ
  let M : G.Subgraph :=
    { verts := Set.univ
      Adj := fun u v ↦ (∃ r : ZMod 3, u = .inl r ∧ v = .inr r) ∨
        (∃ r : ZMod 3, u = .inr r ∧ v = .inl r)
      adj_sub := by rintro u v (⟨r, rfl, rfl⟩ | ⟨r, rfl, rfl⟩) <;> simp [G]
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨by
        rintro u v (⟨r, rfl, rfl⟩ | ⟨r, rfl, rfl⟩)
        exacts [.inr ⟨r, rfl, rfl⟩, .inl ⟨r, rfl, rfl⟩]⟩ }
  have hBal : IsBalancedBipartite G 3 := by
    refine isBalancedBipartite_iff.mpr ⟨Set.range Sum.inl, Set.range Sum.inr,
      by ext (a | b) <;> simp, IsBipartiteWith.completeBipartiteGraph (ZMod 3) (ZMod 3), ?_, ?_⟩
    · rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card, ZMod.card]
    · rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, ZMod.card]
  have hProper : G.IsProperEdgeColoring χ := isProperEdgeColoring_iff_forall_adj.mpr (by
    rintro (r | c) (u₁ | u₁) (u₂ | u₂) h₁ h₂ hc
    · exact False.elim (by simp [G] at h₁)
    · exact False.elim (by simp [G] at h₁)
    · exact False.elim (by simp [G] at h₂)
    · exact congrArg Sum.inr ((LatinSquare.add (ZMod 3)).row_injective r hc)
    · exact congrArg Sum.inl ((LatinSquare.add (ZMod 3)).col_injective c hc)
    · exact False.elim (by simp [G] at h₂)
    · exact False.elim (by simp [G] at h₁)
    · exact False.elim (by simp [G] at h₁))
  have hDeg : ∀ [DecidableRel G.Adj] (v : ZMod 3 ⊕ ZMod 3),
      ((2 : ℝ) / 3) * 3 ≤ (G.degree v : ℝ) := fun v ↦ by
    have hDeg3 : G.degree v = 3 := by
      rw [← G.ncard_neighborSet]
      rcases v with r | c
      · have hEq : G.neighborSet (.inl r) = Set.range Sum.inr := by ext (x | x) <;> simp [G]
        rw [hEq, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
          ZMod.card]
      · have hEq : G.neighborSet (.inr c) = Set.range Sum.inl := by ext (x | x) <;> simp [G]
        rw [hEq, Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card,
          ZMod.card]
    rw [hDeg3]; norm_num
  have hMp : M.IsPerfectMatching := by
    refine ⟨fun v _ ↦ ?_, Subgraph.isSpanning_iff.mpr rfl⟩
    rcases v with r | r
    · refine ⟨.inr r, .inl ⟨r, rfl, rfl⟩, ?_⟩
      rintro w (⟨r', h1, rfl⟩ | ⟨r', h1, _⟩)
      · exact congrArg Sum.inr (Sum.inl.inj h1).symm
      · cases h1
    · refine ⟨.inl r, .inr ⟨r, rfl, rfl⟩, ?_⟩
      rintro w (⟨r', h1, _⟩ | ⟨r', h1, rfl⟩)
      · cases h1
      · exact congrArg Sum.inl (Sum.inr.inj h1).symm
  have hRain : IsRainbowSubgraph M χ := by
    rw [isRainbowSubgraph_iff]; rintro ⟨e₁, _⟩ ⟨e₂, _⟩ he₁ he₂ hc
    induction e₁ using Sym2.ind with | h u₁ v₁ =>
    induction e₂ using Sym2.ind with | h u₂ v₂ =>
    have hAdj₁ : M.Adj u₁ v₁ := Subgraph.mem_edgeSet.mp he₁
    have hAdj₂ : M.Adj u₂ v₂ := Subgraph.mem_edgeSet.mp he₂
    have hPair : ∀ {u v : ZMod 3 ⊕ ZMod 3} (huv : M.Adj u v),
        ∃ r : ZMod 3, s(u, v) = s(.inl r, .inr r) ∧ χ ⟨s(u, v), M.adj_sub huv⟩ = r + r := by
      rintro u v (⟨r, rfl, rfl⟩ | ⟨r, rfl, rfl⟩)
      · exact ⟨r, rfl, rfl⟩
      · exact ⟨r, Sym2.eq_swap, rfl⟩
    obtain ⟨r₁, hr₁, hc₁⟩ := hPair hAdj₁
    obtain ⟨r₂, hr₂, hc₂⟩ := hPair hAdj₂
    have hEq2 : r₁ + r₁ = r₂ + r₂ := hc₁.symm.trans (hc.trans hc₂)
    have hInj : ∀ a b : ZMod 3, a + a = b + b → a = b := by decide
    exact Subtype.ext (hr₁.trans ((hInj r₁ r₂ hEq2) ▸ hr₂.symm))
  exact ⟨M, hBal, hProper, hDeg, hMp, hRain,
    hRain.colorCount_eq.trans (isPerfectMatching_edgeSet_ncard_eq hMp hBal)⟩

end Papers.arxiv_2602_23801
