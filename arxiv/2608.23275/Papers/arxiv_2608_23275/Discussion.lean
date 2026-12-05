module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Wu, Stefan Grünewald, "On the maximum
   size of 2-weakly compatible split systems", arXiv:2608.23275,
   https://arxiv.org/abs/2608.23275. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23275.MainTheorem
public import Papers.arxiv_2608_23275.TwoLayerGrid

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Discussion, Open Conjecture 1, and Additional Corollaries

This module formalizes the remaining claims from Section 1 ( context) and
Section 5 (Discussion and open problems) of Wu and Grünewald (`arXiv:2608.23275v1`) under
standard Lean axioms:

* `Papers.arxiv_2608_23275.isCompatible_iff_not_exists_four`: Section 1.1 equivalence between
  pairwise compatibility (`SplitSystem.IsCompatible`) and avoiding the forbidden quartet
  configuration `{12|34, 13|24}`.
* `Papers.arxiv_2608_23275.tendsto_arcCount_div_vertexCard_twoLayerGridSplitSystem`,
  `Papers.arxiv_2608_23275.exists_twoLayerGridSplitSystem_lt_arcCount`,
  `Papers.arxiv_2608_23275.choose_two_le_maxTwoWeaklyCompatibleCard`: sharpness of the ratio
  `5 / 2` in Theorem 2 via `twoLayerGridSplitSystem` and quadratic lower bound `C(n, 2) ≤ M_2(n)`.
* `QuadraticErrorConjecture`: Section 5 Conjecture 1, `#E ≤ 2 * #V + c * n^2`.
* `Papers.arxiv_2608_23275.card_le_const_mul_sq_mul_log_of_quadraticErrorConjecture`,
  `Papers.arxiv_2608_23275.isBigO_maxTwoWeaklyCompatibleCard_mul_log_of_quadraticErrorConjecture`,
  `Papers.arxiv_2608_23275.isBigO_twoWeaklyCompatible_card_mul_log_of_quadraticErrorConjecture`,
  `Papers.arxiv_2608_23275.isLittleO_maxTwoWeaklyCompatibleCard_rpow_of_quadraticErrorConjecture`,
  `Papers.arxiv_2608_23275.isLittleO_twoWeaklyCompatible_card_rpow_of_quadraticErrorConjecture`,
  and `maxTwoWeaklyCompatibleCard_le_const_mul_sq_mul_log_of_quadraticErrorConjecture`:
  conditional `M_2(n) = O(n^2 log n)` and `M_2(n) = o(n^(2 + ε))` (`ε > 0`) consequences of
  Conjecture 1.
* `Papers.arxiv_2608_23275.exists_joint_witness_theorem_two`: intended-domain non-vacuity check
  verifying that `twoLayerGridSplitSystem 6` jointly inhabits the hypotheses of Theorem 2 and
  Theorem 1.

## Source correspondence

`2-wc_0726.tex`:

* Section 1.1 (L66): `isCompatible_iff_not_exists_four`.
* Section 1 (L58) and Section 5 (L448–449):
  `tendsto_arcCount_div_vertexCard_twoLayerGridSplitSystem`,
  `exists_twoLayerGridSplitSystem_lt_arcCount`, `choose_two_le_maxTwoWeaklyCompatibleCard`.
* Section 5, Conjecture 1 (, L450–457):
  `QuadraticErrorConjecture`, `card_le_const_mul_sq_mul_log_of_quadraticErrorConjecture`,
  `isBigO_maxTwoWeaklyCompatibleCard_mul_log_of_quadraticErrorConjecture`,
  `isLittleO_maxTwoWeaklyCompatibleCard_rpow_of_quadraticErrorConjecture`.
-/

open Finset

namespace Papers.arxiv_2608_23275

public section

section CompatibilityQuartet

private lemma mem_restrict_four_of_mem_parts {α : Type*} [DecidableEq α]
    {X Y Z : Finset α} (hY : Y ⊆ X) (hZ : Z ⊆ Y) {s : Split X}
    (hmatch : (∃ A ∈ s.parts, ∀ w ∈ Y, w ∈ A ↔ w ∈ Z)) :
    s.restrict hY = Split.ofSubset Y Z hZ := by
  rcases hmatch with ⟨A, hA, hm⟩
  have hAs : s = Split.ofSubset X A (Split.subset_of_mem_parts hA) :=
    Split.eq_ofSubset_of_mem_parts hA
  rw [hAs, Split.restrict_ofSubset]
  congr 1
  ext w
  simp only [mem_inter]
  exact ⟨fun ⟨hwA, hwY⟩ ↦ (hm w hwY).mp hwA,
    fun hwZ ↦ ⟨(hm w (hZ hwZ)).mpr hwZ, hZ hwZ⟩⟩

/-- **Section 1.1 compatibility characterization**: a split system `S` is compatible iff no
4-element subset `Y = {x₁, x₂, y₁, y₂}` of `X` induces both splits `x₁ x₂ | y₁ y₂` and
`x₁ y₁ | x₂ y₂` in `S|_Y`. -/
theorem isCompatible_iff_not_exists_four {α : Type*} [DecidableEq α] {X : Finset α}
    (S : SplitSystem X) :
    S.IsCompatible ↔
      ¬ ∃ (x₁ x₂ y₁ y₂ : α)
        (_ : x₁ ∈ X) (_ : x₂ ∈ X) (_ : y₁ ∈ X) (_ : y₂ ∈ X),
        [x₁, x₂, y₁, y₂].Nodup ∧
        let Y : Finset α := {x₁, x₂, y₁, y₂}
        have hY : Y ⊆ X := by
          intro z hz
          simp only [Y, mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption
        (Split.ofSubset Y {x₁, x₂} (by simp [Y]) ∈ S.restrict hY ∧
         Split.ofSubset Y {x₁, y₁} (by simp [Y]) ∈ S.restrict hY) := by
  classical
  rw [SplitSystem.isCompatible_def]
  constructor
  · intro hcomp ⟨x₁, x₂, y₁, y₂, _, _, _, _, hnd, h1, h2⟩
    let Y : Finset α := {x₁, x₂, y₁, y₂}
    have hY : Y ⊆ X := by
      intro z hz
      simp only [Y, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    rw [SplitSystem.mem_restrict] at h1 h2
    rcases h1 with ⟨s₁, hs₁, hres₁⟩
    rcases h2 with ⟨s₂, hs₂, hres₂⟩
    obtain ⟨A₁, hA₁, A₂, hA₂, hdisj⟩ := hcomp s₁ hs₁ s₂ hs₂
    have hs₁' : s₁ = Split.ofSubset X A₁ (Split.subset_of_mem_parts hA₁) :=
      Split.eq_ofSubset_of_mem_parts hA₁
    have hs₂' : s₂ = Split.ofSubset X A₂ (Split.subset_of_mem_parts hA₂) :=
      Split.eq_ofSubset_of_mem_parts hA₂
    rw [hs₁', Split.restrict_ofSubset, Split.ofSubset_eq_ofSubset_iff] at hres₁
    rw [hs₂', Split.restrict_ofSubset, Split.ofSubset_eq_ofSubset_iff] at hres₂
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnd
    rcases hnd with ⟨⟨h12, h1y1, h1y2⟩, ⟨h2y1, h2y2⟩, hy12⟩
    have hx₁_mem : x₁ ∈ Y := by simp [Y]
    have hx₂_mem : x₂ ∈ Y := by simp [Y]
    have hy₁_mem : y₁ ∈ Y := by simp [Y]
    have hy₂_mem : y₂ ∈ Y := by simp [Y]
    have hcases₁ : (x₁ ∈ A₁ ∧ x₂ ∈ A₁) ∨ (y₁ ∈ A₁ ∧ y₂ ∈ A₁) := by
      rcases hres₁ with h | h
      · left
        exact ⟨(mem_inter.mp (h ▸ (by simp : x₁ ∈ ({x₁, x₂} : Finset α)))).1,
          (mem_inter.mp (h ▸ (by simp : x₂ ∈ ({x₁, x₂} : Finset α)))).1⟩
      · right
        have hy1s : y₁ ∈ Y \ {x₁, x₂} :=
          mem_sdiff.mpr ⟨hy₁_mem, by simp [Ne.symm h1y1, Ne.symm h2y1]⟩
        have hy2s : y₂ ∈ Y \ {x₁, x₂} :=
          mem_sdiff.mpr ⟨hy₂_mem, by simp [Ne.symm h1y2, Ne.symm h2y2]⟩
        exact ⟨(mem_inter.mp (h ▸ hy1s)).1, (mem_inter.mp (h ▸ hy2s)).1⟩
    have hcases₂ : (x₁ ∈ A₂ ∧ y₁ ∈ A₂) ∨ (x₂ ∈ A₂ ∧ y₂ ∈ A₂) := by
      rcases hres₂ with h | h
      · left
        exact ⟨(mem_inter.mp (h ▸ (by simp : x₁ ∈ ({x₁, y₁} : Finset α)))).1,
          (mem_inter.mp (h ▸ (by simp : y₁ ∈ ({x₁, y₁} : Finset α)))).1⟩
      · right
        have hx2s : x₂ ∈ Y \ {x₁, y₁} :=
          mem_sdiff.mpr ⟨hx₂_mem, by simp [Ne.symm h12, h2y1]⟩
        have hy2s : y₂ ∈ Y \ {x₁, y₁} :=
          mem_sdiff.mpr ⟨hy₂_mem, by simp [Ne.symm h1y2, Ne.symm hy12]⟩
        exact ⟨(mem_inter.mp (h ▸ hx2s)).1, (mem_inter.mp (h ▸ hy2s)).1⟩
    rcases hcases₁ with ⟨hx1A1, hx2A1⟩ | ⟨hy1A1, hy2A1⟩ <;>
      rcases hcases₂ with ⟨hx1A2, hy1A2⟩ | ⟨hx2A2, hy2A2⟩
    · exact disjoint_left.mp hdisj hx1A1 hx1A2
    · exact disjoint_left.mp hdisj hx2A1 hx2A2
    · exact disjoint_left.mp hdisj hy1A1 hy1A2
    · exact disjoint_left.mp hdisj hy2A1 hy2A2
  · intro hnot s₁ hs₁ s₂ hs₂
    by_contra hno
    push Not at hno
    rcases s₁.isSplit with ⟨A, hAX, hs₁'⟩
    rcases s₂.isSplit with ⟨B, hBX, hs₂'⟩
    have hA_mem : A ∈ s₁.parts := by simp [hs₁']
    have hAc_mem : X \ A ∈ s₁.parts := by simp [hs₁']
    have hB_mem : B ∈ s₂.parts := by simp [hs₂']
    have hBc_mem : X \ B ∈ s₂.parts := by simp [hs₂']
    obtain ⟨x₁, hx1⟩ := Finset.not_disjoint_iff.mp (hno A hA_mem B hB_mem)
    obtain ⟨x₂, hx2⟩ := Finset.not_disjoint_iff.mp (hno A hA_mem (X \ B) hBc_mem)
    obtain ⟨y₁, hy1⟩ := Finset.not_disjoint_iff.mp (hno (X \ A) hAc_mem B hB_mem)
    obtain ⟨y₂, hy2⟩ := Finset.not_disjoint_iff.mp (hno (X \ A) hAc_mem (X \ B) hBc_mem)
    rcases mem_sdiff.mp hx2.2 with ⟨_, hx2nB⟩
    rcases mem_sdiff.mp hy1.1 with ⟨_, hy1nA⟩
    rcases mem_sdiff.mp hy2.1 with ⟨_, hy2nA⟩
    rcases mem_sdiff.mp hy2.2 with ⟨_, hy2nB⟩
    have hnd : [x₁, x₂, y₁, y₂].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨fun h ↦ hx2nB (h ▸ hx1.2), fun h ↦ hy1nA (h ▸ hx1.1),
          fun h ↦ hy2nA (h ▸ hx1.1)⟩,
        ⟨fun h ↦ hy1nA (h ▸ hx2.1), fun h ↦ hy2nA (h ▸ hx2.1)⟩,
        fun h ↦ hy2nB (h ▸ hy1.2)⟩
    have h12 : x₁ ≠ x₂ := fun h ↦ hx2nB (h ▸ hx1.2)
    have h1y1 : x₁ ≠ y₁ := fun h ↦ hy1nA (h ▸ hx1.1)
    have h1y2 : x₁ ≠ y₂ := fun h ↦ hy2nA (h ▸ hx1.1)
    have h2y1 : x₂ ≠ y₁ := fun h ↦ hy1nA (h ▸ hx2.1)
    have h2y2 : x₂ ≠ y₂ := fun h ↦ hy2nA (h ▸ hx2.1)
    have hy12 : y₁ ≠ y₂ := fun h ↦ hy2nB (h ▸ hy1.2)
    let Y : Finset α := {x₁, x₂, y₁, y₂}
    have hY : Y ⊆ X := by
      intro z hz
      simp only [Y, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hAX hx1.1
      · exact hAX hx2.1
      · exact hBX hy1.2
      · exact (mem_sdiff.mp hy2.1).1
    apply hnot
    refine ⟨x₁, x₂, y₁, y₂, hAX hx1.1, hAX hx2.1, hBX hy1.2, (mem_sdiff.mp hy2.1).1, hnd, ?_, ?_⟩
    · rw [SplitSystem.mem_restrict]
      refine ⟨s₁, hs₁, mem_restrict_four_of_mem_parts hY (by simp [Y]) ⟨A, hA_mem, fun w hw ↦ ?_⟩⟩
      simp only [Y, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact iff_of_true hx1.1 (by simp)
      · exact iff_of_true hx2.1 (by simp)
      · exact iff_of_false hy1nA (by simp [h1y1.symm, h2y1.symm])
      · exact iff_of_false hy2nA (by simp [h1y2.symm, h2y2.symm])
    · rw [SplitSystem.mem_restrict]
      refine ⟨s₂, hs₂, mem_restrict_four_of_mem_parts hY (by simp [Y]) ⟨B, hB_mem, fun w hw ↦ ?_⟩⟩
      simp only [Y, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact iff_of_true hx1.2 (by simp)
      · exact iff_of_false hx2nB (by simp [h12.symm, h2y1])
      · exact iff_of_true hy1.2 (by simp)
      · exact iff_of_false hy2nB (by simp [h1y2.symm, hy12.symm])

end CompatibilityQuartet

section SharpnessAndLowerBounds

/-- The arc-to-vertex ratio `#E / #V` of `G_2(twoLayerGridSplitSystem n)` converges to `5 / 2`
as `n → ∞`. -/
theorem tendsto_arcCount_div_vertexCard_twoLayerGridSplitSystem :
    Filter.Tendsto
      (fun n : ℕ ↦ ((splitDigraph 2 (twoLayerGridSplitSystem n)).arcCount : ℝ) /
        (#(splitVertexSet 2 (twoLayerGridSplitSystem n)) : ℝ))
      Filter.atTop (nhds (5 / 2 : ℝ)) := by
  have h := tendsto_avgDegree_twoLayerGridSplitSystem.div_const (2 : ℝ)
  have heq :
      (fun n : ℕ ↦ (2 * ((splitDigraph 2 (twoLayerGridSplitSystem n)).arcCount : ℝ)) /
        (#(splitVertexSet 2 (twoLayerGridSplitSystem n)) : ℝ) / 2) =
      (fun n : ℕ ↦ ((splitDigraph 2 (twoLayerGridSplitSystem n)).arcCount : ℝ) /
        (#(splitVertexSet 2 (twoLayerGridSplitSystem n)) : ℝ)) := by
    ext n
    ring
  rwa [heq] at h

/-- **Section 5 coefficient sharpness**: for every slope `k < 5 / 2`, there exists `n ≥ 6` for
which the two-layer grid digraph `G_2(twoLayerGridSplitSystem n)` satisfies
`k * #V < #E` (so no linear edge bound `#E ≤ k * #V` can hold). -/
theorem exists_twoLayerGridSplitSystem_lt_arcCount {k : ℝ} (hk : k < 5 / 2) :
    ∃ n : ℕ, 6 ≤ n ∧
      k * (#(splitVertexSet 2 (twoLayerGridSplitSystem n)) : ℝ) <
        ((splitDigraph 2 (twoLayerGridSplitSystem n)).arcCount : ℝ) := by
  have hev := (tendsto_arcCount_div_vertexCard_twoLayerGridSplitSystem.eventually
    (Ioi_mem_nhds hk)).and (Filter.eventually_ge_atTop 6)
  obtain ⟨n, hlt, hn6⟩ := hev.exists
  have h2n : 2 ∈ Icc 1 n := mem_Icc.mpr ⟨by omega, by omega⟩
  have hVpos_nat : 0 < #(splitVertexSet 2 (twoLayerGridSplitSystem n)) := by
    rw [card_splitVertexSet h2n, card_twoLayerGridSplitSystem (by omega)]
    have h3n : 3 * n ≤ n ^ 2 := by nlinarith
    omega
  have hVpos : (0 : ℝ) < (#(splitVertexSet 2 (twoLayerGridSplitSystem n)) : ℝ) := by
    exact_mod_cast hVpos_nat
  exact ⟨n, hn6, (lt_div_iff₀ hVpos).mp hlt⟩

/-- **Section 1 & Section 5 lower bound**: for every `n : ℕ`, the maximum cardinality `M_2(n)` of
a `2`-weakly compatible split system on `n` taxa is at least `Nat.choose n 2`. -/
theorem choose_two_le_maxTwoWeaklyCompatibleCard (n : ℕ) :
    Nat.choose n 2 ≤ maxTwoWeaklyCompatibleCard n := by
  by_cases hn : n ≤ 1
  · have hch : Nat.choose n 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hch]
    exact Nat.zero_le _
  · have hn2 : 2 ≤ n := by omega
    have hcard_le : #(twoLayerGridSplitSystem n) ≤ maxTwoWeaklyCompatibleCard n := by
      refine card_le_maxTwoWeaklyCompatibleCard (isTwoWeaklyCompatible_twoLayerGridSplitSystem n) ?_
      rw [Nat.card_Icc]
      omega
    rw [card_twoLayerGridSplitSystem_of_two_le hn2] at hcard_le
    have hchoose : 2 * Nat.choose n 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      obtain ⟨m, hm⟩ := Nat.even_mul_pred_self n
      omega
    have h3n : 3 * n ≤ n ^ 2 + 4 := by
      rcases Nat.exists_eq_add_of_le hn2 with ⟨k, rfl⟩
      nlinarith
    have hle : Nat.choose n 2 ≤ n ^ 2 + 4 - 3 * n := by
      zify [h3n]
      have hc : 2 * (Nat.choose n 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
        have h1 : 1 ≤ n := by omega
        zify [h1] at hchoose
        exact hchoose
      nlinarith
    exact hle.trans hcard_le

end SharpnessAndLowerBounds

section ConjectureOne

universe u

/-- **Conjecture 1**: there exists an absolute constant `c > 0`
such that, for every `2`-weakly compatible split system `S` on a finite set `X` and every root
`r ∈ X`, the associated digraph `splitDigraph r S` satisfies `#E ≤ 2 * #V + c * (#X)^2`. -/
def QuadraticErrorConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ {α : Type u} [DecidableEq α] {X : Finset α} {r : α},
      r ∈ X → ∀ {S : SplitSystem X}, S.IsTwoWeaklyCompatible →
        ((splitDigraph r S).arcCount : ℝ) ≤
          2 * (#(splitVertexSet r S) : ℝ) + c * (#X : ℝ) ^ 2

/-- Definitional unfolding of `QuadraticErrorConjecture`. -/
lemma quadraticErrorConjecture_def :
    QuadraticErrorConjecture.{u} =
      (∃ c : ℝ, 0 < c ∧
        ∀ {α : Type u} [DecidableEq α] {X : Finset α} {r : α},
          r ∈ X → ∀ {S : SplitSystem X}, S.IsTwoWeaklyCompatible →
            ((splitDigraph r S).arcCount : ℝ) ≤
              2 * (#(splitVertexSet r S) : ℝ) + c * (#X : ℝ) ^ 2) := by
  rfl

private lemma one_div_sub_three_le_log_diff {m : ℕ} (hm : 5 ≤ m) :
    (1 : ℝ) / ((m : ℝ) - 3) ≤ Real.log ((m : ℝ) - 3) - Real.log ((m : ℝ) - 4) := by
  have hm4 : (0 : ℝ) < (m : ℝ) - 4 := by
    have : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hm3 : (0 : ℝ) < (m : ℝ) - 3 := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hm4 hm3)
  rw [Real.log_div hm4.ne' hm3.ne'] at hlog
  have heq : ((m : ℝ) - 4) / ((m : ℝ) - 3) - 1 = -(1 / ((m : ℝ) - 3)) := by
    field_simp
    ring
  linarith

private lemma sum_Icc_four_one_div_sub_three_le (n : ℕ) (hn : 4 ≤ n) :
    ∑ m ∈ Finset.Icc 4 n, (1 : ℝ) / ((m : ℝ) - 3) ≤ 1 + Real.log (n : ℝ) := by
  have hsplit : ∑ m ∈ Finset.Icc 4 n, (1 : ℝ) / ((m : ℝ) - 3) =
      1 + ∑ m ∈ Finset.Icc 5 n, (1 : ℝ) / ((m : ℝ) - 3) := by
    have hIcc : Finset.Icc 4 n = insert 4 (Finset.Icc 5 n) := by
      ext m
      simp only [mem_Icc, mem_insert]
      omega
    have h4 : 4 ∉ Finset.Icc 5 n := by simp
    rw [hIcc, Finset.sum_insert h4]
    norm_num
  have htele : ∀ j : ℕ, 4 ≤ j →
      ∑ m ∈ Finset.Icc 5 j, (1 : ℝ) / ((m : ℝ) - 3) ≤ Real.log ((j : ℝ) - 3) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      have hIcc : Finset.Icc 5 4 = ∅ := by decide
      rw [hIcc, Finset.sum_empty]
      norm_num
    | succ j hj ih =>
      have hIcc : Finset.Icc 5 (j + 1) = insert (j + 1) (Finset.Icc 5 j) := by
        ext m
        simp only [mem_Icc, mem_insert]
        omega
      have hjnot : j + 1 ∉ Finset.Icc 5 j := by simp
      rw [hIcc, Finset.sum_insert hjnot]
      have hstep := one_div_sub_three_le_log_diff (by omega : 5 ≤ j + 1)
      have hj1 : ((j + 1 : ℕ) : ℝ) - 3 = (j : ℝ) - 2 := by push_cast; ring
      have hj2 : ((j + 1 : ℕ) : ℝ) - 4 = (j : ℝ) - 3 := by push_cast; ring
      rw [hj1, hj2] at hstep
      rw [hj1]
      linarith
  have hn3_pos : (0 : ℝ) < (n : ℝ) - 3 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog_le : Real.log ((n : ℝ) - 3) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hn3_pos (by linarith)
  linarith [htele n hn]

/-- **Conjecture 1 consequence (uniform bound)**: assuming `QuadraticErrorConjecture.{u}`, there
exists `C > 0` such that `#S ≤ C * (#X)^2 * log (#X)` for every `2`-weakly compatible split
system `S` on a finite set `X` (`α : Type u`) with `2 ≤ #X`. -/
theorem card_le_const_mul_sq_mul_log_of_quadraticErrorConjecture
    (hconj : QuadraticErrorConjecture.{u}) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type u} [DecidableEq α] {X : Finset α} (S : SplitSystem X),
        2 ≤ #X → S.IsTwoWeaklyCompatible →
        (#S : ℝ) ≤ C * (#X : ℝ) ^ 2 * Real.log (#X : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := hconj
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let C : ℝ := (4 + 4 * c) / Real.log 2 + 4 * c
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun {α} _ {X} S hn2 hS ↦ ?_⟩
  let n : ℕ := #X
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge : Real.log (2 : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
  have hlogn : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2 hlog_ge
  by_cases hn4 : n ≤ 3
  · have hS_le : #S ≤ 4 := by
      have h1 : #S ≤ Fintype.card (Split X) := Finset.card_le_univ S
      have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
      rw [Split.card_split, ite_eq_left_iff.mpr (fun h ↦ absurd hXne h)] at h1
      have h2 : 2 ^ (#X - 1) ≤ 4 := by
        rw [show (4 : ℕ) = 2 ^ 2 from rfl]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      exact h1.trans h2
    have hS_real : (#S : ℝ) ≤ 4 := by exact_mod_cast hS_le
    have h4_le_C : 4 ≤ C * Real.log (n : ℝ) := by
      have hmul : (4 + 4 * c) ≤ ((4 + 4 * c) / Real.log 2) * Real.log (n : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
        exact mul_le_mul_of_nonneg_left hlog_ge (by positivity)
      have h4c : 0 ≤ 4 * c * Real.log (n : ℝ) := by positivity
      dsimp only [C]
      linarith
    have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      nlinarith
    calc (#S : ℝ) ≤ 4 := hS_real
      _ ≤ C * Real.log (n : ℝ) := h4_le_C
      _ = 1 * (C * Real.log (n : ℝ)) := (one_mul _).symm
      _ ≤ (n : ℝ) ^ 2 * (C * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hn_sq (mul_nonneg hC.le hlogn.le)
      _ = C * (#X : ℝ) ^ 2 * Real.log (#X : ℝ) := by dsimp only [n]; ring
  · have hn_ge4 : 4 ≤ n := by omega
    let φ : ℕ → ℝ := fun m ↦ (maxRestrictedCard S m : ℝ) / ((m : ℝ) - 2) ^ 2
    have hstep : ∀ m : ℕ, 4 ≤ m → m ≤ n →
        φ m ≤ φ (m - 1) + 4 * c * ((1 : ℝ) / ((m : ℝ) - 3)) := by
      intro m hm4 hm_hi
      have hrec := recurrence_step_maxRestrictedCard (c := c) (k := 2) (l := 2)
        S hm_hi (by omega) fun Y hY _ r hr ↦ by
          have h := hbound hr (hS.restrict hY)
          have hpow : (#Y : ℝ) ^ (2 : ℝ) = (#Y : ℝ) ^ (2 : ℕ) := Real.rpow_two (#Y : ℝ)
          rw [hpow]
          exact h
      have hm_R : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
      have hden1 : 0 < (m : ℝ) - 3 := by linarith
      have hden2 : 0 < (m : ℝ) - 2 := by linarith
      have hconc := rpow_div_le_rpow_pow (n := (m : ℝ)) (k := 2) (by norm_num) (by linarith)
      have hconc_sub : (m : ℝ) - 1 - 2 = (m : ℝ) - 3 := by ring
      have hconc' : ((m : ℝ) - 1) / ((m : ℝ) - 3) ≤ (((m : ℝ) - 2) / ((m : ℝ) - 3)) ^ 2 := by
        simpa only [Real.rpow_two, hconc_sub] using hconc
      have hrec' : ((m : ℝ) - 3) * (maxRestrictedCard S m : ℝ) ≤
          ((m : ℝ) - 1) * (maxRestrictedCard S (m - 1) : ℝ) + c * (m : ℝ) ^ 2 := by
        have hpow : (m : ℝ) ^ (2 : ℝ) = (m : ℝ) ^ (2 : ℕ) := Real.rpow_two (m : ℝ)
        rw [hpow] at hrec
        linarith
      have ha_nn : 0 ≤ (maxRestrictedCard S (m - 1) : ℝ) := Nat.cast_nonneg _
      have h1 : (maxRestrictedCard S m : ℝ) ≤
          ((m : ℝ) - 1) / ((m : ℝ) - 3) * (maxRestrictedCard S (m - 1) : ℝ) +
            c * (m : ℝ) ^ 2 / ((m : ℝ) - 3) := by
        have hdiv := div_le_div_of_nonneg_right hrec' hden1.le
        rw [mul_div_cancel_left₀ _ hden1.ne'] at hdiv
        linarith [show (((m : ℝ) - 1) * (maxRestrictedCard S (m - 1) : ℝ) + c * (m : ℝ) ^ 2) /
          ((m : ℝ) - 3) = ((m : ℝ) - 1) / ((m : ℝ) - 3) * (maxRestrictedCard S (m - 1) : ℝ) +
            c * (m : ℝ) ^ 2 / ((m : ℝ) - 3) by ring]
      have h2 : (maxRestrictedCard S m : ℝ) ≤
          (((m : ℝ) - 2) / ((m : ℝ) - 3)) ^ 2 * (maxRestrictedCard S (m - 1) : ℝ) +
            c * (m : ℝ) ^ 2 / ((m : ℝ) - 3) := by
        have := mul_le_mul_of_nonneg_right hconc' ha_nn
        linarith
      have hm_sub : ((m - 1 : ℕ) : ℝ) - 2 = (m : ℝ) - 3 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        ring
      have heq_rhs : (((m : ℝ) - 2) / ((m : ℝ) - 3)) ^ 2 *
          (maxRestrictedCard S (m - 1) : ℝ) / ((m : ℝ) - 2) ^ 2 = φ (m - 1) := by
        dsimp only [φ]
        rw [hm_sub, div_pow]
        field_simp [hden2.ne']
      have h3 : φ m ≤ φ (m - 1) + c * (m : ℝ) ^ 2 / (((m : ℝ) - 3) * ((m : ℝ) - 2) ^ 2) := by
        dsimp only [φ]
        have hdiv := div_le_div_of_nonneg_right h2 (sq_nonneg ((m : ℝ) - 2))
        rw [add_div, heq_rhs, div_div] at hdiv
        exact hdiv
      have hm_le_sq : (m : ℝ) ^ 2 ≤ 4 * ((m : ℝ) - 2) ^ 2 := by nlinarith
      have herr : c * (m : ℝ) ^ 2 / (((m : ℝ) - 3) * ((m : ℝ) - 2) ^ 2) ≤
          4 * c * ((1 : ℝ) / ((m : ℝ) - 3)) := by
        have hnum : c * (m : ℝ) ^ 2 ≤ 4 * c * ((m : ℝ) - 2) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hm_le_sq hc.le
          linarith
        have hdiv := div_le_div_of_nonneg_right hnum (mul_pos hden1 (sq_pos_of_pos hden2)).le
        have heq_err : 4 * c * ((m : ℝ) - 2) ^ 2 / (((m : ℝ) - 3) * ((m : ℝ) - 2) ^ 2) =
            4 * c * ((1 : ℝ) / ((m : ℝ) - 3)) := by
          field_simp [hden1.ne', hden2.ne']
        rwa [heq_err] at hdiv
      linarith
    have htele : ∀ j : ℕ, 3 ≤ j → j ≤ n →
        φ j ≤ φ 3 + 4 * c * ∑ m ∈ Finset.Icc 4 j, (1 : ℝ) / ((m : ℝ) - 3) := by
      intro j hj_lo hj_hi
      induction j, hj_lo using Nat.le_induction with
      | base =>
        have hIcc : Finset.Icc 4 3 = ∅ := by decide
        rw [hIcc, Finset.sum_empty, mul_zero, add_zero]
      | succ j hj_lo ih =>
        have hIcc : Finset.Icc 4 (j + 1) = insert (j + 1) (Finset.Icc 4 j) := by
          ext m; simp only [mem_Icc, mem_insert]; omega
        have hjnot : j + 1 ∉ Finset.Icc 4 j := by simp
        rw [hIcc, Finset.sum_insert hjnot, mul_add]
        have hs := hstep (j + 1) (by omega) hj_hi
        rw [Nat.add_sub_cancel] at hs
        have ih' := ih (by omega)
        linarith
    have hφn := htele n (by omega) le_rfl
    have hφ3 : φ 3 ≤ 4 := by
      dsimp only [φ]
      have h3 : maxRestrictedCard S 3 ≤ 4 := maxRestrictedCard_le_two_pow_pred S (by omega)
      norm_num
      exact h3
    have hsum := sum_Icc_four_one_div_sub_three_le n hn_ge4
    have hφn_le : φ n ≤ 4 + 4 * c * (1 + Real.log (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 4 * c)
      linarith
    have hφn_mul : φ n ≤ C * Real.log (n : ℝ) := by
      have h1_le : 1 ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlog_ge
      have hmul : 4 + 4 * c ≤ (4 + 4 * c) * (Real.log (n : ℝ) / Real.log 2) :=
        le_mul_of_one_le_right (by positivity) h1_le
      have heq : (4 + 4 * c) * (Real.log (n : ℝ) / Real.log 2) + 4 * c * Real.log (n : ℝ) =
          C * Real.log (n : ℝ) := by
        dsimp only [C]
        ring
      linarith
    have hn_sub : 0 < (n : ℝ) - 2 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge4
      linarith
    have hn_sq_le : ((n : ℝ) - 2) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
    have hS_eq : (#S : ℝ) = φ n * ((n : ℝ) - 2) ^ 2 := by
      dsimp only [φ, n]
      rw [maxRestrictedCard_card, div_mul_cancel₀ _ (sq_pos_of_pos hn_sub).ne']
    calc (#S : ℝ) = φ n * ((n : ℝ) - 2) ^ 2 := hS_eq
      _ ≤ (C * Real.log (n : ℝ)) * ((n : ℝ) - 2) ^ 2 :=
          mul_le_mul_of_nonneg_right hφn_mul (sq_nonneg _)
      _ ≤ (C * Real.log (n : ℝ)) * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hn_sq_le (mul_nonneg hC.le hlogn.le)
      _ = C * (#X : ℝ) ^ 2 * Real.log (#X : ℝ) := by dsimp only [n]; ring

/-- **Conjecture 1 consequence for `M_2(n)` (explicit constant)**: assuming
`QuadraticErrorConjecture.{u}`, there exists `C > 0` such that `M_2(n) ≤ C * n^2 * log n` for
all `2 ≤ n`. -/
theorem maxTwoWeaklyCompatibleCard_le_const_mul_sq_mul_log_of_quadraticErrorConjecture
    (hconj : QuadraticErrorConjecture.{u}) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 2 ≤ n →
        (maxTwoWeaklyCompatibleCard n : ℝ) ≤ C * (n : ℝ) ^ 2 * Real.log (n : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := card_le_const_mul_sq_mul_log_of_quadraticErrorConjecture hconj
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  obtain ⟨S, hS, hcard⟩ := exists_splitSystem_card_eq_maxTwoWeaklyCompatibleCard n
  let e : ↥(Finset.univ : Finset (Fin n)) ≃ ↥(Finset.univ : Finset (ULift.{u} (Fin n))) :=
    { toFun := fun x ↦ ⟨ULift.up x.1, mem_univ _⟩
      invFun := fun y ↦ ⟨y.1.down, mem_univ _⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let S' : SplitSystem (Finset.univ : Finset (ULift.{u} (Fin n))) := SplitSystem.mapEquiv e S
  have hS' : S'.IsTwoWeaklyCompatible := splitSystem_mapEquiv_isTwoWeaklyCompatible e hS
  have hcardX : #(Finset.univ : Finset (ULift.{u} (Fin n))) = n := by
    rw [Finset.card_univ, Fintype.card_ulift, Fintype.card_fin]
  have hcardS' : #S' = maxTwoWeaklyCompatibleCard n := by
    dsimp only [S']
    rw [SplitSystem.mapEquiv_def, Finset.card_map, hcard]
  have hle := hbound S' (by rw [hcardX]; exact hn) hS'
  rwa [hcardX, hcardS'] at hle

/-- **Conjecture 1 consequence (`M_2(n) = O(n^2 log n)`)**: assuming
`QuadraticErrorConjecture.{u}`, `maxTwoWeaklyCompatibleCard n = O(n^2 * log n)`. -/
theorem isBigO_maxTwoWeaklyCompatibleCard_mul_log_of_quadraticErrorConjecture
    (hconj : QuadraticErrorConjecture.{u}) :
    (fun n : ℕ ↦ (maxTwoWeaklyCompatibleCard n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
  obtain ⟨C, _, hC⟩ :=
    maxTwoWeaklyCompatibleCard_le_const_mul_sq_mul_log_of_quadraticErrorConjecture hconj
  refine Asymptotics.IsBigO.of_bound C ?_
  refine Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hlog)]
  simpa only [mul_assoc] using hC n hn

/-- **Conjecture 1 consequence (`#(S n) = O(n^2 log n)`)**: family form for any sequence of
`n`-element sets `X n` (`α : Type u`) and `2`-weakly compatible split systems `S n`. -/
theorem isBigO_twoWeaklyCompatible_card_mul_log_of_quadraticErrorConjecture
    (hconj : QuadraticErrorConjecture.{u}) {α : Type u} [DecidableEq α]
    (X : ℕ → Finset α) (hcard : ∀ n, #(X n) = n)
    (S : (n : ℕ) → SplitSystem (X n))
    (hS : ∀ n, (S n).IsTwoWeaklyCompatible) :
    (fun n : ℕ ↦ (#(S n) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
  obtain ⟨C, _, hC⟩ := card_le_const_mul_sq_mul_log_of_quadraticErrorConjecture hconj
  refine Asymptotics.IsBigO.of_bound C ?_
  refine Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hle := hC (S n) (by rw [hcard n]; exact hn) (hS n)
  rw [hcard n] at hle
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hlog)]
  simpa only [mul_assoc] using hle

/-- **Conjecture 1 consequence (`M_2(n) = o(n^(2 + ε))`)**: assuming
`QuadraticErrorConjecture.{u}`, for every `ε > 0`, `maxTwoWeaklyCompatibleCard n = o(n^(2 + ε))`.
-/
theorem isLittleO_maxTwoWeaklyCompatibleCard_rpow_of_quadraticErrorConjecture
    (hconj : QuadraticErrorConjecture.{u}) {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ ↦ (maxTwoWeaklyCompatibleCard n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) + ε)) := by
  have hbig := isBigO_maxTwoWeaklyCompatibleCard_mul_log_of_quadraticErrorConjecture hconj
  have hlog : (fun n : ℕ ↦ Real.log (n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ ε) :=
    (isLittleO_log_rpow_atTop hε).comp_tendsto tendsto_natCast_atTop_atTop
  have hsq : (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.log (n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * (n : ℝ) ^ ε) :=
    (Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ 2) Filter.atTop).mul_isLittleO hlog
  have hpow :
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * (n : ℝ) ^ ε) =ᶠ[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) + ε)) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    dsimp only
    rw [Real.rpow_add hn0, Real.rpow_two]
  exact hbig.trans_isLittleO (hsq.congr' Filter.EventuallyEq.rfl hpow)

/-- **Conjecture 1 consequence (`#(S n) = o(n^(2 + ε))`)**: family form for any sequence of
`n`-element sets `X n` (`α : Type u`) and `2`-weakly compatible split systems `S n`. -/
theorem isLittleO_twoWeaklyCompatible_card_rpow_of_quadraticErrorConjecture
    (hconj : QuadraticErrorConjecture.{u}) {ε : ℝ} (hε : 0 < ε)
    {α : Type u} [DecidableEq α] (X : ℕ → Finset α) (hcard : ∀ n, #(X n) = n)
    (S : (n : ℕ) → SplitSystem (X n)) (hS : ∀ n, (S n).IsTwoWeaklyCompatible) :
    (fun n : ℕ ↦ (#(S n) : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) + ε)) := by
  have hbig :=
    isBigO_twoWeaklyCompatible_card_mul_log_of_quadraticErrorConjecture hconj X hcard S hS
  have hlog : (fun n : ℕ ↦ Real.log (n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ ε) :=
    (isLittleO_log_rpow_atTop hε).comp_tendsto tendsto_natCast_atTop_atTop
  have hsq : (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.log (n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * (n : ℝ) ^ ε) :=
    (Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ 2) Filter.atTop).mul_isLittleO hlog
  have hpow :
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * (n : ℝ) ^ ε) =ᶠ[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) + ε)) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    dsimp only
    rw [Real.rpow_add hn0, Real.rpow_two]
  exact hbig.trans_isLittleO (hsq.congr' Filter.EventuallyEq.rfl hpow)

end ConjectureOne

section NonVacuity

/-- Intended-domain non-vacuity witness: `twoLayerGridSplitSystem 6` on `Icc 1 6` with root `2`
jointly satisfies the ambient, cardinality, and `2`-weak compatibility hypotheses of Theorems 1
and 2 (`#X = 6`, `2 ∈ X`, `#S = 22`). -/
theorem exists_joint_witness_theorem_two :
    (2 : ℕ) ∈ Icc 1 6 ∧
      6 ≤ #(Icc 1 6) ∧
      (twoLayerGridSplitSystem 6).IsTwoWeaklyCompatible ∧
      #(twoLayerGridSplitSystem 6) = 22 ∧
      ((splitDigraph 2 (twoLayerGridSplitSystem 6)).arcCount : ℝ) ≤
        (5 / 2 : ℝ) * (#(splitVertexSet 2 (twoLayerGridSplitSystem 6)) : ℝ) +
          (25 / 24 : ℝ) * (#(Icc 1 6) : ℝ) ^ 2 := by
  have h2 : (2 : ℕ) ∈ Icc 1 6 := by decide
  have h6 : 6 ≤ #(Icc 1 6) := by decide
  have hS := isTwoWeaklyCompatible_twoLayerGridSplitSystem 6
  have hcard : #(twoLayerGridSplitSystem 6) = 22 := by
    rw [card_twoLayerGridSplitSystem (by omega)]
    norm_num
  exact ⟨h2, h6, hS, hcard, arcCount_splitDigraph_le_five_halves_add h2 hS h6⟩

end NonVacuity

end

end Papers.arxiv_2608_23275
