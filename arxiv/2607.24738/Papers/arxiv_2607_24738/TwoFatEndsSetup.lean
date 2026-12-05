module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao, Allan Lo, "Long antipaths in
   oriented graphs", arXiv:2607.24738v1, https://arxiv.org/abs/2607.24738. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24738.BlowupProperties

import Mathlib.Tactic.Linarith

/-!
# Setup for the Two-Fat-Ends Lemma: Excess Indices and Heavy Left-Surplus Set

Formalizes under standard Lean axioms the first half of Lemma 2.4 in
Gao–Lo (`arXiv:2607.24738v1`): excess indices (`clm_i0`), the heavy left-surplus lower bound
(`card_heavyLeftSurplusIndices_ge`, `\eqref{eqn:|I|}`), Claim 3.4 (`clm_peven`), non-surplusness
(`not_isLeftSurplus_of_isExcess`), and excess-index structure (`excess_structure`).

## Main declarations

- `Papers.arxiv_2607_24738.phiLeft`, `Papers.arxiv_2607_24738.excessWeight`,
  `Papers.arxiv_2607_24738.IsExcess`, `Papers.arxiv_2607_24738.heavyLeftSurplusIndices`
- `Papers.arxiv_2607_24738.clm_i0`, `Papers.arxiv_2607_24738.clm_i0_of_no_right_two`,
  `Papers.arxiv_2607_24738.heavyLeftSurplusIndices_subset_bounds`,
  `Papers.arxiv_2607_24738.card_heavyLeftSurplusIndices_ge`
- `Papers.arxiv_2607_24738.clm_peven`,
  `Papers.arxiv_2607_24738.not_isLeftSurplus_of_isExcess`,
  `Papers.arxiv_2607_24738.excess_structure`

## Source correspondence & errata

- `antipath_submitted.tex` (`arXiv:2607.24738v1`, Section 3,
  Lemma 2.4, lines 1274–1486): , `\eqref{eqn:|I|}`, , and
  excess index structure (lines 1430–1486). Errata: none.
-/

public section

namespace Papers.arxiv_2607_24738

open Digraph Finset Function

/-! ### Section 1: Pair Weights, Excess Weight, and Heavy Left-Surplus Indices -/

section Definitions

variable {V : Type*}

/-- Left-end pair weight `e(V₀, {v_{2i}, v_{2i+1}})` for `1 ≤ i ≤ ℓ - 1`, and `0` otherwise. -/
noncomputable def phiLeft (D : Digraph V) {ℓ : ℕ} (V₀ : Finset V) (v : Fin (2 * ℓ) → V)
    (i : ℕ) : ℕ := by
  classical exact if hi : 1 ≤ i ∧ i + 1 ≤ ℓ then
    arcCountBetween D V₀ {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩} else 0

/-- Definitional unfolding of `phiLeft`. -/
lemma phiLeft_def (D : Digraph V) {ℓ : ℕ} (V₀ : Finset V) (v : Fin (2 * ℓ) → V) (i : ℕ) :
    phiLeft D V₀ v i = by
      classical exact if hi : 1 ≤ i ∧ i + 1 ≤ ℓ then
        arcCountBetween D V₀ {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩} else 0 := (rfl)

@[simp, grind =] theorem phiLeft_of_mem [DecidableEq V] {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V}
    {v : Fin (2 * ℓ) → V} {i : ℕ} (hi : 1 ≤ i ∧ i + 1 ≤ ℓ) :
    phiLeft D V₀ v i = arcCountBetween D V₀ {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩} := by
  rw [phiLeft_def]; split_ifs; congr!

theorem phiLeft_of_not_mem {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V} {v : Fin (2 * ℓ) → V}
    {i : ℕ} (hi : ¬ (1 ≤ i ∧ i + 1 ≤ ℓ)) : phiLeft D V₀ v i = 0 := by
  rw [phiLeft_def]; split_ifs; rfl

/-- Excess weight `ϕ(i) = e(V₀, {v_{2i}, v_{2i+1}}) + d^+(v_{2ℓ}, {v_{2i-1}, v_{2i}})` for
`1 ≤ i ≤ ℓ - 1`, and `0` otherwise. -/
noncomputable def excessWeight (D : Digraph V) {ℓ : ℕ} (V₀ : Finset V) (v : Fin (2 * ℓ) → V)
    (i : ℕ) : ℕ := by
  classical exact if hi : 1 ≤ i ∧ i + 1 ≤ ℓ then
    (arcCountBetween D V₀ {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩} +
      arcCountBetween D {v ⟨2 * ℓ - 1, by omega⟩}
        {v ⟨2 * i - 2, by omega⟩, v ⟨2 * i - 1, by omega⟩}) else 0

/-- Definitional unfolding of `excessWeight`. -/
lemma excessWeight_def (D : Digraph V) {ℓ : ℕ} (V₀ : Finset V) (v : Fin (2 * ℓ) → V)
    (i : ℕ) : excessWeight D V₀ v i = by
      classical exact if hi : 1 ≤ i ∧ i + 1 ≤ ℓ then
        (arcCountBetween D V₀ {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩} +
          arcCountBetween D {v ⟨2 * ℓ - 1, by omega⟩}
            {v ⟨2 * i - 2, by omega⟩, v ⟨2 * i - 1, by omega⟩}) else 0 := (rfl)

@[simp, grind =] theorem excessWeight_of_mem [DecidableEq V] {D : Digraph V} {ℓ : ℕ}
    {V₀ : Finset V} {v : Fin (2 * ℓ) → V} {i : ℕ} (hi : 1 ≤ i ∧ i + 1 ≤ ℓ) :
    excessWeight D V₀ v i =
      arcCountBetween D V₀ {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩} +
        arcCountBetween D {v ⟨2 * ℓ - 1, by omega⟩}
          {v ⟨2 * i - 2, by omega⟩, v ⟨2 * i - 1, by omega⟩} := by
  rw [excessWeight_def]; split_ifs; congr!

theorem excessWeight_of_not_mem {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V} {v : Fin (2 * ℓ) → V}
    {i : ℕ} (hi : ¬ (1 ≤ i ∧ i + 1 ≤ ℓ)) : excessWeight D V₀ v i = 0 := by
  rw [excessWeight_def]; split_ifs; rfl

/-- `IsExcess D V₀ v i` holds when `1 ≤ i ≤ ℓ - 1` and `#V₀ + 2 ≤ excessWeight D V₀ v i`. -/
def IsExcess (D : Digraph V) {ℓ : ℕ} (V₀ : Finset V) (v : Fin (2 * ℓ) → V) (i : ℕ) : Prop :=
  (1 ≤ i ∧ i + 1 ≤ ℓ) ∧ #V₀ + 2 ≤ excessWeight D V₀ v i

/-- Definitional unfolding of `IsExcess`. -/
lemma isExcess_def (D : Digraph V) {ℓ : ℕ} (V₀ : Finset V) (v : Fin (2 * ℓ) → V) (i : ℕ) :
    IsExcess D V₀ v i = ((1 ≤ i ∧ i + 1 ≤ ℓ) ∧ #V₀ + 2 ≤ excessWeight D V₀ v i) := (rfl)

@[simp, grind =] theorem isExcess_iff {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V}
    {v : Fin (2 * ℓ) → V} {i : ℕ} : IsExcess D V₀ v i ↔
    (1 ≤ i ∧ i + 1 ≤ ℓ) ∧ #V₀ + 2 ≤ excessWeight D V₀ v i := by rw [isExcess_def]

/-- Extract `1 ≤ i ∧ i + 1 ≤ ℓ` from `IsExcess D V₀ v i`. -/
theorem IsExcess.bounds {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V} {v : Fin (2 * ℓ) → V}
    {i : ℕ} (hi : IsExcess D V₀ v i) : 1 ≤ i ∧ i + 1 ≤ ℓ := (isExcess_iff.mp hi).1

/-- The heavy `V₀`-surplus index set `I`: those `i ∈ Finset.Icc 1 (ℓ - 1)` that are
`V₀`-surplus and satisfy `2 * #V₀ + 1 ≤ phiLeft D V₀ v i + phiLeft D V₀ v (i - 1)`. -/
noncomputable def heavyLeftSurplusIndices (D : Digraph V) {ℓ : ℕ} (V₀ : Finset V)
    (v : Fin (2 * ℓ) → V) : Finset ℕ := by
  classical exact (Finset.Icc 1 (ℓ - 1)).filter fun i ↦
    IsLeftSurplus D V₀ v i ∧ 2 * #V₀ + 1 ≤ phiLeft D V₀ v i + phiLeft D V₀ v (i - 1)

/-- Definitional unfolding of `heavyLeftSurplusIndices`. -/
lemma heavyLeftSurplusIndices_def (D : Digraph V) {ℓ : ℕ} (V₀ : Finset V) (v : Fin (2 * ℓ) → V) :
    heavyLeftSurplusIndices D V₀ v = by
      classical exact (Finset.Icc 1 (ℓ - 1)).filter fun i ↦
        IsLeftSurplus D V₀ v i ∧ 2 * #V₀ + 1 ≤ phiLeft D V₀ v i + phiLeft D V₀ v (i - 1) := (rfl)

@[simp, grind =] theorem mem_heavyLeftSurplusIndices {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V}
    {v : Fin (2 * ℓ) → V} {i : ℕ} :
    i ∈ heavyLeftSurplusIndices D V₀ v ↔ 1 ≤ i ∧ i ≤ ℓ - 1 ∧ IsLeftSurplus D V₀ v i ∧
      2 * #V₀ + 1 ≤ phiLeft D V₀ v i + phiLeft D V₀ v (i - 1) := by
  classical simp [heavyLeftSurplusIndices_def, Finset.mem_filter, Finset.mem_Icc, and_assoc]

end Definitions

/-! ### Section 2: Claim 3.3 (Existence of an Excess Index) -/

section ClaimI0

variable {V : Type*} [Fintype V] {D : Digraph V} {k ℓ : ℕ}
  {V₀ : Finset V} {v : Fin (2 * ℓ) → V} {V_last : Finset V}

private lemma left_arcCount_ge (hD : D.IsOriented) (hk : 1 ≤ k)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hlt : 2 * ℓ + 1 < 2 * k - 1) (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) :
    #V₀ * k ≤ arcCountBetween D V₀ (blowupMidFinset v) := by
  obtain ⟨_, hℓ⟩ := two_le_and_one_le_of_isMaxAntipathLength_odd_lt hD hpseudo hmax hlt
  rw [arcCountBetween_eq_sum_outDegree_of_subset
    fun _ hx _ hxw ↦ lem_property_a hD hk hpseudo hmax hlt hblow hx hxw]
  simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum fun x hx ↦
    le_outDegree_of_le_minPseudoSemidegree_of_adj hpseudo (hblow.adj_left_first hℓ hx)

/-- Claim 3.3: if the external out-neighborhood of `v_{2ℓ}` has size at
most `1`, then there exists an excess index `i`. -/
theorem clm_i0 [DecidableEq V] (hD : D.IsOriented) (hk : 1 ≤ k)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hlt : 2 * ℓ + 1 < 2 * k - 1) (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    (hU : #(outNeighborsIn D (v ⟨2 * ℓ - 1,
        by have := two_le_and_one_le_of_isMaxAntipathLength_odd_lt hD hpseudo hmax hlt; omega⟩)
      Finset.univ \ (V₀ ∪ blowupMidFinset v)) ≤ 1) :
    ∃ i, IsExcess D V₀ v i := by
  obtain ⟨_, hℓ⟩ := two_le_and_one_le_of_isMaxAntipathLength_odd_lt hD hpseudo hmax hlt
  have hkl : ℓ + 2 ≤ k := by omega
  by_contra hno; push Not at hno
  let v_last := v ⟨2 * ℓ - 1, by omega⟩
  let U := outNeighborsIn D v_last Finset.univ \ (V₀ ∪ blowupMidFinset v)
  have hsum_le : ∑ i ∈ Finset.Icc 1 (ℓ - 1), excessWeight D V₀ v i ≤ (ℓ - 1) * (#V₀ + 1) := by
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; rfl)
    have hi' := Finset.mem_Icc.mp hi; have hnot := isExcess_iff.not.mp (hno i)
    have hb : 1 ≤ i ∧ i + 1 ≤ ℓ := ⟨hi'.1, by omega⟩; omega
  have hleft_ge := left_arcCount_ge hD hk hpseudo hmax hlt hblow
  obtain ⟨y_last, hy_last⟩ := hblow.right_nonempty
  have hvlast_out : k ≤ D.outDegree v_last :=
    le_outDegree_of_le_minPseudoSemidegree_of_adj hpseudo (hblow.adj_last_right hℓ hy_last)
  have hright_ge : k ≤ arcCountBetween D {v_last} V₀ +
      arcCountBetween D {v_last} (blowupMidFinset v) + 1 := by
    have hcard : #(outNeighborsIn D v_last Finset.univ) ≤
        #(outNeighborsIn D v_last (V₀ ∪ blowupMidFinset v)) + #U :=
      (Finset.card_le_card fun w hw ↦ if hwV : w ∈ V₀ ∪ blowupMidFinset v
        then Finset.mem_union_left _
          (mem_outNeighborsIn.mpr ⟨hwV, (mem_outNeighborsIn.mp hw).2⟩)
        else Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hw, hwV⟩)).trans
        (Finset.card_union_le _ _)
    rw [card_outNeighborsIn_univ, ← arcCountBetween_singleton_left,
      arcCountBetween_union_right D {v_last} hblow.disjoint_left_mid] at hcard
    have hU' : #U ≤ 1 := hU; omega
  have hsum_eq :
      (∑ i ∈ Finset.Icc 1 (ℓ - 1), if hi : 1 ≤ i ∧ i + 1 ≤ ℓ
        then arcCountBetween D V₀ {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩} else 0) +
      (∑ i ∈ Finset.Icc 1 (ℓ - 1), if hi : 1 ≤ i ∧ i + 1 ≤ ℓ
        then arcCountBetween D {v_last} {v ⟨2 * i - 2, by omega⟩, v ⟨2 * i - 1, by omega⟩}
        else 0) = ∑ i ∈ Finset.Icc 1 (ℓ - 1), excessWeight D V₀ v i := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_Icc.mp hi; have hb : 1 ≤ i ∧ i + 1 ≤ ℓ := ⟨hi'.1, by omega⟩
    split_ifs; rw [excessWeight_of_mem hb]
  have hb3 : arcCountBetween D {v_last} {v ⟨2 * ℓ - 2, by omega⟩} ≤ 1 :=
    (arcCountBetween_le_card_right _ _ _).trans_eq (Finset.card_singleton _)
  have hb2 := arcCountBetween_oriented_singleton_add_le hD V₀ v_last
  dsimp only [v_last] at hsum_eq hb3 ⊢
  linarith [arcCountBetween_le_card_left D V₀ (v ⟨0, by omega⟩),
    arcCountBetween_blowupMidFinset (D := D) hℓ V₀ hblow.injective_mid,
    arcCountBetween_blowupMidFinset_last hD.isLoopless hℓ hblow.injective_mid,
    Nat.mul_le_mul_left (#V₀ + 1) hkl, (by ring : (#V₀ + 1) * k = #V₀ * k + k),
    (by zify [hℓ]; ring : (#V₀ + 1) * (ℓ + 2) = (ℓ - 1) * (#V₀ + 1) + 3 * #V₀ + 3)]

/-- Claim 3.3, blow-up-hypothesis form: if no `U` with `2 ≤ #U` extends
`(V₀, v)` to a two-end antipath blow-up, then there exists an excess index `i`. -/
theorem clm_i0_of_no_right_two (hD : D.IsOriented) (hk : 1 ≤ k)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hlt : 2 * ℓ + 1 < 2 * k - 1) (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    (hno_right : ∀ U : Finset V, 2 ≤ #U → ¬ IsTwoEndAntipathBlowup D ℓ V₀ v U) :
    ∃ i, IsExcess D V₀ v i := by
  classical
  obtain ⟨_, hℓ⟩ := two_le_and_one_le_of_isMaxAntipathLength_odd_lt hD hpseudo hmax hlt
  let U := outNeighborsIn D (v ⟨2 * ℓ - 1, by omega⟩) Finset.univ \ (V₀ ∪ blowupMidFinset v)
  by_cases hU : #U ≤ 1
  · exact clm_i0 hD hk hpseudo hmax hlt hblow hU
  · obtain ⟨hV₀, _, _, hinv, hdisj_l, _, hchain, hleft, _⟩ :=
      (isTwoEndAntipathBlowup_iff_of_pos hℓ).mp hblow
    exact absurd ((isTwoEndAntipathBlowup_iff_of_pos hℓ).mpr
      ⟨hV₀, Finset.card_pos.mp (by omega : 0 < #U),
        Finset.disjoint_left.mpr fun _ hxV hxU ↦ (Finset.mem_sdiff.mp hxU).2 (by simp [hxV]),
        hinv, hdisj_l,
        Finset.disjoint_left.mpr fun _ hyU hyM ↦ (Finset.mem_sdiff.mp hyU).2 (by simp [hyM]),
        hchain, hleft, fun _ hyU ↦ (mem_outNeighborsIn.mp (Finset.mem_sdiff.mp hyU).1).2⟩)
      (hno_right U (by omega))

end ClaimI0

/-! ### Section 3: Lower Bound on `|I|` (`\eqref{eqn:|I|}`) -/

section HeavyIndexLowerBound

variable {V : Type*} [Fintype V] {D : Digraph V} {k ℓ : ℕ}
  {V₀ : Finset V} {v : Fin (2 * ℓ) → V} {V_last : Finset V}

/-- Every `i ∈ heavyLeftSurplusIndices D V₀ v` (`2 ≤ #V₀`) satisfies `2 ≤ i ≤ ℓ - 1` and
`phiLeft D V₀ v i + phiLeft D V₀ v (i - 1) = 2 * #V₀ + 1` (`\eqref{eqn:I}`). -/
theorem heavyLeftSurplusIndices_subset_bounds (hD : D.IsOriented)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hlt : 2 * ℓ + 1 < 2 * k - 1) (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    (hV₀ : 2 ≤ #V₀) {i : ℕ} (hi : i ∈ heavyLeftSurplusIndices D V₀ v) :
    2 ≤ i ∧ i ≤ ℓ - 1 ∧ phiLeft D V₀ v i + phiLeft D V₀ v (i - 1) = 2 * #V₀ + 1 := by
  classical
  obtain ⟨_, _, hsurp, hsum⟩ := mem_heavyLeftSurplusIndices.mp hi
  obtain ⟨hi2, hiℓ⟩ := lem_property_c_bounds hD hpseudo hmax hlt hblow hV₀ hsurp
  rw [phiLeft_of_mem ⟨by omega, hiℓ⟩, phiLeft_of_mem ⟨by omega, by omega⟩,
    show (⟨2 * (i - 1) - 1, by omega⟩ : Fin (2 * ℓ)) = ⟨2 * i - 3, by omega⟩ from
      Fin.ext (by dsimp; omega),
    show (⟨2 * (i - 1), by omega⟩ : Fin (2 * ℓ)) = ⟨2 * i - 2, by omega⟩ from
      Fin.ext (by dsimp; omega)] at hsum ⊢
  have := (lem_property_d_add hD hpseudo hmax hlt hblow hV₀ hsurp (by omega)).1
  exact ⟨hi2, by omega, by omega⟩

private lemma surplus_subset_pred_props (hD : D.IsOriented) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hlt : 2 * ℓ + 1 < 2 * k - 1)
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hV₀ : 2 ≤ #V₀) {T : Finset ℕ}
    (hT : ∀ i ∈ T, IsLeftSurplus D V₀ v i) :
    (∀ i ∈ T, 2 ≤ i ∧ i + 1 ≤ ℓ) ∧ T ⊆ Finset.Icc 1 (ℓ - 1) ∧
      T.image (· - 1) ⊆ Finset.Icc 1 (ℓ - 1) ∧
      (∀ j ∈ T.image (· - 1), ¬ IsLeftSurplus D V₀ v j) ∧ #(T.image (· - 1)) = #T ∧
      ∑ j ∈ T.image (· - 1), phiLeft D V₀ v j = ∑ i ∈ T, phiLeft D V₀ v (i - 1) := by
  have hge : ∀ i ∈ T, 2 ≤ i ∧ i + 1 ≤ ℓ :=
    fun _ hi ↦ lem_property_c_bounds hD hpseudo hmax hlt hblow hV₀ (hT _ hi)
  have hinj : Set.InjOn (· - 1) T := fun a ha b hb hab ↦ by
    dsimp only at hab; have := (hge a ha).1; have := (hge b hb).1; omega
  refine ⟨hge, fun _ hi ↦ Finset.mem_Icc.mpr ⟨by have := (hge _ hi).1; omega,
      by have := (hge _ hi).2; omega⟩,
    fun _ hj ↦ by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj; have := hge i hi
                  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    fun _ hj ↦ by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
                  exact lem_property_e_pred hD hpseudo hmax hlt hblow hV₀ (hT i hi),
    Finset.card_image_of_injOn hinj, Finset.sum_image hinj⟩

/-- Lower bound `\eqref{eqn:|I|}`: `#V₀ ≤ #(heavyLeftSurplusIndices D V₀ v)`. -/
theorem card_heavyLeftSurplusIndices_ge (hD : D.IsOriented) (hk : 1 ≤ k)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hlt : 2 * ℓ + 1 < 2 * k - 1) (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    (hV₀ : 2 ≤ #V₀) :
    #V₀ ≤ #(heavyLeftSurplusIndices D V₀ v) := by
  classical
  obtain ⟨_, hℓ⟩ := two_le_and_one_le_of_isMaxAntipathLength_odd_lt hD hpseudo hmax hlt
  let I := heavyLeftSurplusIndices D V₀ v; let I₀ := leftSurplusIndices D V₀ v \ I
  let I_m := I.image (· - 1); let I₀_m := I₀.image (· - 1)
  have hI_surp : ∀ i ∈ I, IsLeftSurplus D V₀ v i :=
    fun _ h ↦ (mem_heavyLeftSurplusIndices.mp h).2.2.1
  have hI₀_surp : ∀ i ∈ I₀, IsLeftSurplus D V₀ v i :=
    fun _ h ↦ (mem_leftSurplusIndices.mp (Finset.mem_sdiff.mp h).1).2.2
  obtain ⟨hI_ge2, hI_sub, hIm_sub, hIm_not, hIm_card, hIm_sum⟩ :=
    surplus_subset_pred_props hD hpseudo hmax hlt hblow hV₀ hI_surp
  obtain ⟨hI₀_ge2, hI₀_sub, hI₀m_sub, hI₀m_not, hI₀m_card, hI₀m_sum⟩ :=
    surplus_subset_pred_props hD hpseudo hmax hlt hblow hV₀ hI₀_surp
  have hd {A B : Finset ℕ} (hA : ∀ i ∈ A, IsLeftSurplus D V₀ v i)
      (hB : ∀ j ∈ B, ¬ IsLeftSurplus D V₀ v j) : Disjoint A B :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ hB j h2 (hA j h1)
  have hd_II₀ : Disjoint I I₀ := disjoint_sdiff_self_right
  have hd_ImI₀m : Disjoint I_m I₀_m := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp h2
    have := (hI_ge2 a ha).1; have := (hI₀_ge2 b hb).1
    exact Finset.disjoint_left.mp hd_II₀ ha ((by omega : a = b) ▸ hb)
  have hd_I_Im : Disjoint I I_m := hd hI_surp hIm_not
  have hd_I₀_I₀m : Disjoint I₀ I₀_m := hd hI₀_surp hI₀m_not
  have hd_pair : Disjoint (I ∪ I_m) (I₀ ∪ I₀_m) := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨hd_II₀, hd hI_surp hI₀m_not⟩,
     Finset.disjoint_union_right.mpr ⟨(hd hI₀_surp hIm_not).symm, hd_ImI₀m⟩⟩
  let S := (I ∪ I_m) ∪ (I₀ ∪ I₀_m); let R := Finset.Icc 1 (ℓ - 1) \ S
  have hS_sub : S ⊆ Finset.Icc 1 (ℓ - 1) :=
    Finset.union_subset (Finset.union_subset hI_sub hIm_sub) (Finset.union_subset hI₀_sub hI₀m_sub)
  have hcard_R : #R + (2 * #I + 2 * #I₀) = ℓ - 1 := by
    have hlen : #(R ∪ S) = #R + #S := Finset.card_union_of_disjoint disjoint_sdiff_self_left
    rw [Finset.sdiff_union_of_subset hS_sub, Nat.card_Icc] at hlen; dsimp only [S] at hlen
    rw [Finset.card_union_of_disjoint hd_pair, Finset.card_union_of_disjoint hd_I_Im,
      Finset.card_union_of_disjoint hd_I₀_I₀m, hIm_card, hI₀m_card] at hlen; omega
  have hsum_I : ∑ i ∈ I, phiLeft D V₀ v i + ∑ j ∈ I_m, phiLeft D V₀ v j = #I * (2 * #V₀ + 1) := by
    rw [hIm_sum, ← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun i hi ↦
      (heavyLeftSurplusIndices_subset_bounds hD hpseudo hmax hlt hblow hV₀ hi).2.2).trans
      (by rw [Finset.sum_const, smul_eq_mul])
  have hsum_I₀ : ∑ i ∈ I₀, phiLeft D V₀ v i + ∑ j ∈ I₀_m, phiLeft D V₀ v j ≤ #I₀ * (2 * #V₀) := by
    rw [hI₀m_sum, ← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
    obtain ⟨hm, hnotI⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hi1, hi_le, hsurp⟩ := mem_leftSurplusIndices.mp hm
    by_contra hgt; exact hnotI (mem_heavyLeftSurplusIndices.mpr ⟨hi1, hi_le, hsurp, by omega⟩)
  have hsum_R : ∑ i ∈ R, phiLeft D V₀ v i ≤ #R * #V₀ := by
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
    obtain ⟨hi_icc, hiS⟩ := Finset.mem_sdiff.mp hi; rw [Finset.mem_Icc] at hi_icc
    have hb : 1 ≤ i ∧ i + 1 ≤ ℓ := ⟨hi_icc.1, by omega⟩
    rw [phiLeft_of_mem hb]; by_contra hgt
    have hm : i ∈ leftSurplusIndices D V₀ v :=
      mem_leftSurplusIndices.mpr ⟨hi_icc.1, hi_icc.2, isLeftSurplus_iff.mpr ⟨hb, by omega⟩⟩
    by_cases hiI : i ∈ I <;> exact hiS (by simp [S, I₀, hiI, hm])
  have hsum_bound : ∑ i ∈ Finset.Icc 1 (ℓ - 1), phiLeft D V₀ v i ≤ (ℓ - 1) * #V₀ + #I := by
    have hpart : ∑ i ∈ Finset.Icc 1 (ℓ - 1), phiLeft D V₀ v i =
        ∑ i ∈ R, phiLeft D V₀ v i + (∑ i ∈ I, phiLeft D V₀ v i + ∑ j ∈ I_m, phiLeft D V₀ v j) +
          (∑ i ∈ I₀, phiLeft D V₀ v i + ∑ j ∈ I₀_m, phiLeft D V₀ v j) := by
      rw [← Finset.sdiff_union_of_subset hS_sub, Finset.sum_union disjoint_sdiff_self_left]
      dsimp only [S]
      rw [Finset.sum_union hd_pair, Finset.sum_union hd_I_Im, Finset.sum_union hd_I₀_I₀m]; ring
    rw [hpart, ← hcard_R, ← show #R * #V₀ + #I * (2 * #V₀ + 1) + #I₀ * (2 * #V₀) =
      (#R + (2 * #I + 2 * #I₀)) * #V₀ + #I by ring]; linarith
  have hleft_ge := left_arcCount_ge hD hk hpseudo hmax hlt hblow
  have hdecomp := arcCountBetween_blowupMidFinset (D := D) hℓ V₀ hblow.injective_mid
  have hsum_phi : (∑ i ∈ Finset.Icc 1 (ℓ - 1), if hi : 1 ≤ i ∧ i + 1 ≤ ℓ then
      arcCountBetween D V₀ {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩} else 0) =
      ∑ i ∈ Finset.Icc 1 (ℓ - 1), phiLeft D V₀ v i := Finset.sum_congr rfl fun i hi ↦ by
    have hi' := Finset.mem_Icc.mp hi; have hb : 1 ≤ i ∧ i + 1 ≤ ℓ := ⟨hi'.1, by omega⟩
    split_ifs; rw [phiLeft_of_mem hb]
  rw [hsum_phi] at hdecomp
  linarith [arcCountBetween_le_card_left D V₀ (v ⟨0, by omega⟩),
    arcCountBetween_le_card_left D V₀ (v ⟨2 * ℓ - 1, by omega⟩),
    (by zify [hℓ]; ring : #V₀ + #V₀ + (ℓ - 1) * #V₀ = (ℓ + 1) * #V₀),
    Nat.mul_le_mul_right #V₀ (by omega : ℓ + 1 ≤ k - 1),
    (by zify [hk]; ring : #V₀ * k = (k - 1) * #V₀ + #V₀)]

end HeavyIndexLowerBound

/-! ### Section 4: Claim 3.4 -/

section ClaimPeven

variable {V : Type*} [Fintype V] {D : Digraph V} {k ℓ : ℕ}
  {V₀ : Finset V} {v : Fin (2 * ℓ) → V} {V_last : Finset V}

/-- Claim 3.4: for every `1 ≤ j ≤ ℓ - 1`, we cannot have both
`v_{2ℓ} → v_{2j}` and `v_{2j+1} ∈ N^+(V₀)`. -/
theorem clm_peven (hD : D.IsOriented) (hk : 1 ≤ k) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hlt : 2 * ℓ + 1 < 2 * k - 1)
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hV₀ : 2 ≤ #V₀)
    (hmaxV₀ : ∀ (V₀' : Finset V) (v' : Fin (2 * ℓ) → V) (V_last' : Finset V),
      IsTwoEndAntipathBlowup D ℓ V₀' v' V_last' → #V₀' ≤ #V₀)
    {j : ℕ} (hj1 : 1 ≤ j) (hjℓ : j + 1 ≤ ℓ) :
    ¬ (D.Adj (v ⟨2 * ℓ - 1, by omega⟩) (v ⟨2 * j - 1, by omega⟩) ∧
      ∃ x ∈ V₀, D.Adj x (v ⟨2 * j, by omega⟩)) := by
  classical
  rintro ⟨h_last_2j, x, hx, hx_next⟩
  obtain ⟨_, hℓ⟩ := two_le_and_one_le_of_isMaxAntipathLength_odd_lt hD hpseudo hmax hlt
  obtain ⟨y_last, hy_last⟩ := hblow.right_nonempty
  let W : Finset V := insert x (blowupMidFinset v)
  have hW_card : #W = 2 * ℓ + 1 := by
    rw [Finset.card_insert_of_notMem (Finset.disjoint_left.mp hblow.disjoint_left_mid hx),
      hblow.card_blowupMidFinset]
  have hout_sub_W : ∀ w, D.Adj (v ⟨2 * j - 1, by omega⟩) w → w ∈ W := by
    have hS1 := hblow.isAlternatingList_midSegRev_even (a := 1) (b := 2 * j) (by omega)
      (by omega) (by omega) (Nat.mul_mod_right 2 j)
    have hP1 := isAlternatingList_append_singleton_of_even hS1
      (by rw [length_midSegRev (by omega) (by omega)]; omega)
      (hblow.notMem_midSegRev_of_mem_left hx (2 * j) 1)
      (by rw [getLast_midSegRev]; simpa using hblow.adj_left_first hℓ hx)
    have hS2 := hblow.isAlternatingList_midSeg_odd (a := 2 * j + 1) (b := 2 * ℓ)
      (by omega) (by omega) le_rfl
    have hT := isAlternatingList_append_singleton_of_even hS2
      (by rw [length_midSeg (by omega) le_rfl]; omega)
      (hblow.notMem_midSeg_of_mem_right hy_last (2 * j + 1) (2 * ℓ))
      (by rw [getLast_midSeg le_rfl]; simpa using hblow.adj_last_right hℓ hy_last)
    have hdisj : List.Disjoint (midSegRev v (2 * j) 1 ++ [x])
        (midSeg v (2 * j + 1) (2 * ℓ) ++ [y_last]) := fun _ hz1 hz2 ↦ by
      rcases List.mem_append.mp hz1 with h1 | h1 <;> rcases List.mem_append.mp hz2 with h2 | h2
      exacts [disjoint_midSegRev_midSeg hblow.injective_mid (by omega) h1 h2,
        hblow.notMem_midSegRev_of_mem_right (List.mem_singleton.mp h2 ▸ hy_last) (2 * j) 1 h1,
        hblow.notMem_midSeg_of_mem_left (List.mem_singleton.mp h1 ▸ hx) (2 * j + 1) (2 * ℓ) h2,
        Finset.disjoint_left.mp hblow.disjoint_ends
          (List.mem_singleton.mp h1 ▸ hx) (List.mem_singleton.mp h2 ▸ hy_last)]
    let L := (midSegRev v (2 * j) 1 ++ [x]) ++ (midSeg v (2 * j + 1) (2 * ℓ) ++ [y_last])
    have hL := isAlternatingList_append_true_of_odd hP1 hT (by rw [List.length_append,
      length_midSegRev (by omega) (by omega), List.length_singleton]; omega) hdisj
      (by rw [List.getLast_append_singleton, List.head_append_of_ne_nil hS2.ne_nil,
        head_midSeg]; exact hx_next)
    have hL_len : L.length = 2 * ℓ + 2 := by
      dsimp only [L]; simp only [List.length_append, List.length_singleton]
      rw [length_midSegRev (by omega) (by omega), length_midSeg (by omega) le_rfl]; omega
    have hL_head : L.head hL.ne_nil = v ⟨2 * j - 1, by omega⟩ := by
      dsimp only [L]; rw [List.head_append_of_ne_nil hP1.ne_nil,
        List.head_append_of_ne_nil hS1.ne_nil, head_midSegRev (by omega)]
    intro w hw
    have hwL : w ∈ L := by
      by_contra hwn; exact hmax.not_containsAntipath_succ
        ((by rw [List.length_cons, hL_len]; simp : (w :: L).length - 1 = 2 * ℓ + 2) ▸
          (hL.cons (b := false) hwn (by rw [hL_head]; simpa using hw)).containsAntipath)
    dsimp only [L] at hwL; simp only [List.mem_append, List.mem_singleton] at hwL
    rcases hwL with (h | rfl) | (h | rfl)
    exacts [Finset.mem_insert_of_mem (mem_blowupMidFinset_of_mem_midSegRev h),
      Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (mem_blowupMidFinset_of_mem_midSeg h),
      absurd (containsAnticycle_of_isAlternatingList (show 2 ≤ ℓ + 1 by omega) hL hL_len (by
        rw [hL_head, List.getLast_append_of_ne_nil _ hT.ne_nil, List.getLast_append_singleton]
        exact hw)) (hmax.not_containsAnticycle_two_mul_add_two hD hk hpseudo hlt)]
  let I := heavyLeftSurplusIndices D V₀ v
  let V₂I : Finset V := I.attach.image fun i ↦
    v ⟨2 * i.1 - 1, by have := (mem_heavyLeftSurplusIndices.mp i.2).2.2.1.bounds; omega⟩
  have hV₂I_sub : V₂I ⊆ W := fun _ hz ↦ let ⟨_, _, h⟩ := Finset.mem_image.mp hz
    h ▸ Finset.mem_insert_of_mem (mem_blowupMidFinset.mpr ⟨_, rfl⟩)
  have hV₂I_card : #V₂I = #I := (Finset.card_image_of_injective _ fun a b hab ↦ Subtype.ext <| by
    have := (mem_heavyLeftSurplusIndices.mp a.2).2.2.1.bounds
    have := (mem_heavyLeftSurplusIndices.mp b.2).2.2.1.bounds
    have hval := congrArg Fin.val (hblow.injective_mid hab); dsimp at hval; omega).trans
    (Finset.card_attach (s := I))
  have hout_V₂I : outNeighborsIn D (v ⟨2 * j - 1, by omega⟩) V₂I = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun _ hz ↦ by
      obtain ⟨hzV, hadj⟩ := mem_outNeighborsIn.mp hz; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzV
      exact lem_property_f_arc hD hpseudo hmax hlt hblow hV₀
        (mem_heavyLeftSurplusIndices.mp i.2).2.2.1 hj1 hjℓ hx hx_next hadj
  have hin_V₂I_le : #(inNeighborsIn D (v ⟨2 * j - 1, by omega⟩) V₂I) ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_; by_contra hab
    obtain ⟨haV, ha_adj⟩ := mem_inNeighborsIn.mp ha; obtain ⟨hbV, hb_adj⟩ := mem_inNeighborsIn.mp hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp haV; obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hbV
    exact lem_property_j hD hpseudo hmax hlt hblow hV₀ (mem_heavyLeftSurplusIndices.mp i.2).2.2.1
      (mem_heavyLeftSurplusIndices.mp i'.2).2.2.1
      (fun h ↦ hab (by congr 1; apply Fin.ext; simp [h])) hj1 hjℓ hx hx_next ⟨ha_adj, hb_adj⟩
  have hout_eq : #(outNeighborsIn D (v ⟨2 * j - 1, by omega⟩) (W \ V₂I)) =
      D.outDegree (v ⟨2 * j - 1, by omega⟩) :=
    card_outNeighborsIn_eq_outDegree_of_subset fun w hw ↦ Finset.mem_sdiff.mpr ⟨hout_sub_W w hw,
      fun hwV ↦ Finset.notMem_empty w (hout_V₂I ▸ mem_outNeighborsIn.mpr ⟨hwV, hw⟩)⟩
  have hk_out : k ≤ D.outDegree (v ⟨2 * j - 1, by omega⟩) :=
    le_outDegree_of_le_minPseudoSemidegree_of_adj hpseudo (hblow.adj_even_next hj1 (by omega))
  have hk_in := le_inDegree_of_le_minPseudoSemidegree_of_adj hpseudo h_last_2j
  let U := inNeighborsIn D (v ⟨2 * j - 1, by omega⟩) Finset.univ \ W
  have hmaster := inDegree_add_card_outNeighborsIn_le hD (v ⟨2 * j - 1, by omega⟩) W V₂I
  rw [hout_eq, Finset.card_sdiff_of_subset hV₂I_sub, hW_card, hV₂I_card] at hmaster
  have hI_le_W : #I ≤ 2 * ℓ + 1 := hV₂I_card ▸ hW_card ▸ Finset.card_le_card hV₂I_sub
  have hV₀_le_I : #V₀ ≤ #I := card_heavyLeftSurplusIndices_ge hD hk hpseudo hmax hlt hblow hV₀
  have hU_card : #V₀ + 2 ≤ #U := by dsimp only [U] at *; omega
  have hS1 := hblow.isAlternatingList_midSegRev_even (a := 2 * j + 1) (b := 2 * ℓ) (by omega)
    (by omega) le_rfl (Nat.mul_mod_right 2 ℓ)
  have hM1 := hS1.cons (b := false) (notMem_midSegRev_of_not_interval hblow.injective_mid
    (c := 2 * j) (by omega) (by omega) (.inl (by omega)))
    (by rw [head_midSegRev le_rfl]; simpa using h_last_2j)
  have hM1_len : (v ⟨2 * j - 1, by omega⟩ :: midSegRev v (2 * ℓ) (2 * j + 1)).length =
      2 * ℓ - 2 * j + 1 := by rw [List.length_cons, length_midSegRev (by omega) le_rfl]; omega
  have hS2 := hblow.isAlternatingList_midSeg_odd (a := 1) (b := 2 * j - 1) rfl (by omega) (by omega)
  have hM2 := hS2.cons (b := true) (hblow.notMem_midSeg_of_mem_left hx 1 (2 * j - 1))
    (by rw [head_midSeg]; simpa using hblow.adj_left_first hℓ hx)
  have hdisjM : List.Disjoint (v ⟨2 * j - 1, by omega⟩ :: midSegRev v (2 * ℓ) (2 * j + 1))
      (x :: midSeg v 1 (2 * j - 1)) := fun _ hz1 hz2 ↦ by
    rcases List.mem_cons.mp hz1 with rfl | hm1 <;> rcases List.mem_cons.mp hz2 with hx_eq | hm2
    exacts [hblow.notMem_left_mid ⟨2 * j - 1, by omega⟩ (hx_eq ▸ hx),
      notMem_midSeg_of_not_interval hblow.injective_mid (by omega) (by omega) (.inr (by omega)) hm2,
      hblow.notMem_midSegRev_of_mem_left (hx_eq ▸ hx) (2 * ℓ) (2 * j + 1) hm1,
      disjoint_midSegRev_midSeg hblow.injective_mid (by omega) hm1 hm2]
  let M := (v ⟨2 * j - 1, by omega⟩ :: midSegRev v (2 * ℓ) (2 * j + 1)) ++
    (x :: midSeg v 1 (2 * j - 1))
  have hM := isAlternatingList_append_false_of_odd hM1 hM2 (by rw [hM1_len]; omega) hdisjM
    (by rw [List.getLast_cons hS1.ne_nil, getLast_midSegRev, List.head_cons]; exact hx_next)
  have hM_len : M.length = 2 * ℓ + 1 := by dsimp only [M]; rw [List.length_append, hM1_len,
    List.length_cons, length_midSeg (by omega) (by omega)]; omega
  have hM_sub : ∀ z ∈ M, z ∈ W := fun _ hz ↦ by
    rcases List.mem_append.mp hz with h | h <;> rcases List.mem_cons.mp h with rfl | hm
    exacts [Finset.mem_insert_of_mem (mem_blowupMidFinset.mpr ⟨_, rfl⟩),
      Finset.mem_insert_of_mem (mem_blowupMidFinset_of_mem_midSegRev hm),
      Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (mem_blowupMidFinset_of_mem_midSeg hm)]
  exact absurd (hmaxV₀ U _ _ (isTwoEndAntipathBlowup_left_of_alternatingList hℓ (Finset.card_pos.mp
    (by omega : 0 < #U)) hM hM_len (fun u hu hm ↦ (Finset.mem_sdiff.mp hu).2 (hM_sub u hm))
    fun u hu ↦ by
      rw [show M.head hM.ne_nil = v ⟨2 * j - 1, by omega⟩ by
        dsimp only [M]; rw [List.head_append_of_ne_nil hM1.ne_nil, List.head_cons]]
      exact (mem_inNeighborsIn.mp (Finset.mem_sdiff.mp hu).1).2)) (by omega)

end ClaimPeven

/-! ### Section 5: Structure of an Excess Index -/

section ExcessStructure

variable {V : Type*} [Fintype V] {D : Digraph V} {k ℓ : ℕ}
  {V₀ : Finset V} {v : Fin (2 * ℓ) → V} {V_last : Finset V}

/-- An excess index `i₀` is never `V₀`-surplus. -/
theorem not_isLeftSurplus_of_isExcess (hD : D.IsOriented) (hk : 1 ≤ k)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hlt : 2 * ℓ + 1 < 2 * k - 1) (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    (hV₀ : 2 ≤ #V₀)
    (hmaxV₀ : ∀ (V₀' : Finset V) (v' : Fin (2 * ℓ) → V) (V_last' : Finset V),
      IsTwoEndAntipathBlowup D ℓ V₀' v' V_last' → #V₀' ≤ #V₀)
    {i₀ : ℕ} (hi₀ : IsExcess D V₀ v i₀) : ¬ IsLeftSurplus D V₀ v i₀ := by
  classical
  intro hsurp
  obtain ⟨_, hℓ⟩ := two_le_and_one_le_of_isMaxAntipathLength_odd_lt hD hpseudo hmax hlt
  obtain ⟨_, hiℓ⟩ := lem_property_c_bounds hD hpseudo hmax hlt hblow hV₀ hsurp
  obtain ⟨x_i, hx_i, hx_i_even⟩ :=
    (lem_property_c_existsUnique_inNeighbor hD hpseudo hmax hlt hblow hsurp).exists
  obtain ⟨x, hx_er⟩ := Finset.card_pos.mp
    (by have := Finset.pred_card_le_card_erase (s := V₀) (a := x_i); omega : 0 < #(V₀.erase x_i))
  obtain ⟨hx_ne_xi, hx⟩ := Finset.mem_erase.mp hx_er
  have hx_next := lem_property_c_adj_next hD hpseudo hmax hlt hblow hsurp x hx
  have := lem_property_h_inNeighbors_ge_four hD hk hpseudo hmax hlt hblow hV₀ hsurp
  obtain ⟨y, hyS⟩ := Finset.card_pos.mp (by omega :
    0 < #(inNeighborsIn D (v ⟨2 * i₀ - 1, by omega⟩) Finset.univ \ (V₀ ∪ blowupMidFinset v)))
  obtain ⟨hy_in, hy_not⟩ := Finset.mem_sdiff.mp hyS
  have hy_notV₀ : y ∉ V₀ := fun h ↦ hy_not (Finset.mem_union_left _ h)
  have hy_notMid : y ∉ blowupMidFinset v := fun h ↦ hy_not (Finset.mem_union_right _ h)
  have h_ex_w := (isExcess_iff.mp hi₀).2
  rw [excessWeight_of_mem hi₀.bounds, lem_property_c_arcCountBetween hD hpseudo hmax hlt hblow
    hsurp, arcCountBetween_singleton_left] at h_ex_w
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < #(outNeighborsIn D (v ⟨2 * ℓ - 1, by omega⟩)
    {v ⟨2 * i₀ - 2, by omega⟩, v ⟨2 * i₀ - 1, by omega⟩}))
  obtain ⟨hw_mem, hw_adj⟩ := mem_outNeighborsIn.mp hw
  have hadj_prev : D.Adj (v ⟨2 * ℓ - 1, by omega⟩) (v ⟨2 * i₀ - 2, by omega⟩) := by
    rcases Finset.mem_insert.mp hw_mem with rfl | hw_s
    · exact hw_adj
    · exact absurd ⟨Finset.mem_singleton.mp hw_s ▸ hw_adj, x, hx, hx_next⟩
        (clm_peven hD hk hpseudo hmax hlt hblow hV₀ hmaxV₀ (by omega) hiℓ)
  have hpair := isAlternatingList_pair (b := false)
    (fun h ↦ hblow.notMem_left_mid ⟨2 * i₀ - 1, by omega⟩ (h ▸ hx_i)) hx_i_even
  have hy_not_pair : y ∉ [v ⟨2 * i₀ - 1, by omega⟩, x_i] := fun h ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl
    exacts [hy_notMid (mem_blowupMidFinset.mpr ⟨_, rfl⟩), hy_notV₀ hx_i]
  have htriple := hpair.cons (b := true) hy_not_pair (by simpa using (mem_inNeighborsIn.mp hy_in).2)
  have hS1 := hblow.isAlternatingList_midSeg_odd
    (a := 1) (b := 2 * i₀ - 1) rfl (by omega) (by omega)
  have hdisj1 : List.Disjoint [y, v ⟨2 * i₀ - 1, by omega⟩, x_i] (midSeg v 1 (2 * i₀ - 1)) :=
    fun _ hz1 hz2 ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1; rcases hz1 with rfl | rfl | rfl
      exacts [hy_notMid (mem_blowupMidFinset_of_mem_midSeg hz2), notMem_midSeg_of_not_interval
        hblow.injective_mid (by omega) (by omega) (.inr (by omega)) hz2,
        hblow.notMem_midSeg_of_mem_left hx_i 1 (2 * i₀ - 1) hz2]
  have hH1 := isAlternatingList_append_true_of_odd htriple hS1 (by simp) hdisj1 (by
    simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton, head_midSeg]
    exact hblow.adj_left_first hℓ hx_i)
  have hH1_len : ([y, v ⟨2 * i₀ - 1, by omega⟩, x_i] ++ midSeg v 1 (2 * i₀ - 1)).length =
      2 * i₀ + 2 := by rw [List.length_append, List.length_cons, List.length_cons,
    List.length_singleton, length_midSeg (by omega) (by omega)]; omega
  have hS2 := hblow.isAlternatingList_midSegRev_even (a := 2 * i₀ + 1) (b := 2 * ℓ)
    (by omega) (by omega) le_rfl (Nat.mul_mod_right 2 ℓ)
  have hH2 := isAlternatingList_append_singleton_of_even hS2
    (by rw [length_midSegRev (by omega) le_rfl]; omega)
    (hblow.notMem_midSegRev_of_mem_left hx (2 * ℓ) (2 * i₀ + 1))
    (by rw [getLast_midSegRev]; simpa using hx_next)
  have hdisj2 : List.Disjoint ([y, v ⟨2 * i₀ - 1, by omega⟩, x_i] ++ midSeg v 1 (2 * i₀ - 1))
      (midSegRev v (2 * ℓ) (2 * i₀ + 1) ++ [x]) := fun _ hz1 hz2 ↦ by
    rcases List.mem_append.mp hz1 with h1 | h1 <;> rcases List.mem_append.mp hz2 with h2 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1; rcases h1 with rfl | rfl | rfl
      exacts [hy_notMid (mem_blowupMidFinset_of_mem_midSegRev h2), notMem_midSegRev_of_not_interval
        hblow.injective_mid (by omega) (by omega) (.inl (by omega)) h2,
        hblow.notMem_midSegRev_of_mem_left hx_i (2 * ℓ) (2 * i₀ + 1) h2]
    · rw [List.mem_singleton.mp h2] at h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1; rcases h1 with rfl | h_eq | h_eq
      exacts [hy_notV₀ hx, hblow.notMem_left_mid ⟨2 * i₀ - 1, by omega⟩ (h_eq ▸ hx), hx_ne_xi h_eq]
    exacts [disjoint_midSeg_midSegRev hblow.injective_mid (by omega) h1 h2,
      hblow.notMem_midSeg_of_mem_left (List.mem_singleton.mp h2 ▸ hx) 1 (2 * i₀ - 1) h1]
  let F := ([y, v ⟨2 * i₀ - 1, by omega⟩, x_i] ++ midSeg v 1 (2 * i₀ - 1)) ++
    (midSegRev v (2 * ℓ) (2 * i₀ + 1) ++ [x])
  have hfinal := isAlternatingList_append_true_of_even hH1 hH2 (by rw [hH1_len]; omega) hdisj2
    (by rw [List.getLast_append_of_ne_nil _ hS1.ne_nil, getLast_midSeg (by omega),
          List.head_append_of_ne_nil hS2.ne_nil, head_midSegRev le_rfl]; exact hadj_prev)
  have hfinal_len : F.length = 2 * ℓ + 3 := by dsimp only [F]; rw [List.length_append, hH1_len,
    List.length_append, length_midSegRev (by omega) le_rfl, List.length_singleton]; omega
  exact hmax.not_containsAntipath_succ
    ((by rw [hfinal_len]; simp : F.length - 1 = 2 * ℓ + 2) ▸ hfinal.containsAntipath)

/-- Structure of an excess index `i₀` (`lines 1478–1485`):
`e(V₀, {v_{2i₀}, v_{2i₀+1}}) = #V₀`, `v_{2ℓ} → v_{2i₀-1}`, `v_{2ℓ} → v_{2i₀}`,
`v_{2i₀+1} ∉ N^+(V₀)`, and `V₀ ⊆ N^-(v_{2i₀})`. -/
theorem excess_structure (hD : D.IsOriented) (hk : 1 ≤ k) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hlt : 2 * ℓ + 1 < 2 * k - 1)
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hV₀ : 2 ≤ #V₀)
    (hmaxV₀ : ∀ (V₀' : Finset V) (v' : Fin (2 * ℓ) → V) (V_last' : Finset V),
      IsTwoEndAntipathBlowup D ℓ V₀' v' V_last' → #V₀' ≤ #V₀)
    {i₀ : ℕ} (hi₀ : IsExcess D V₀ v i₀) :
    phiLeft D V₀ v i₀ = #V₀ ∧
      D.Adj (v ⟨2 * ℓ - 1, by have := hi₀.bounds; omega⟩)
        (v ⟨2 * i₀ - 2, by have := hi₀.bounds; omega⟩) ∧
      D.Adj (v ⟨2 * ℓ - 1, by have := hi₀.bounds; omega⟩)
        (v ⟨2 * i₀ - 1, by have := hi₀.bounds; omega⟩) ∧
      (∀ x ∈ V₀, ¬ D.Adj x (v ⟨2 * i₀, by have := hi₀.bounds; omega⟩)) ∧
      (∀ x ∈ V₀, D.Adj x (v ⟨2 * i₀ - 1, by have := hi₀.bounds; omega⟩)) := by
  classical
  obtain ⟨hi1, hiℓ⟩ := hi₀.bounds
  have hphi_le : phiLeft D V₀ v i₀ ≤ #V₀ := by
    rw [phiLeft_of_mem ⟨hi1, hiℓ⟩]; by_contra hgt
    exact not_isLeftSurplus_of_isExcess hD hk hpseudo hmax hlt hblow hV₀ hmaxV₀ hi₀
      (isLeftSurplus_iff.mpr ⟨⟨hi1, hiℓ⟩, by omega⟩)
  have h_ex := (isExcess_iff.mp hi₀).2
  rw [excessWeight_of_mem ⟨hi1, hiℓ⟩, ← phiLeft_of_mem ⟨hi1, hiℓ⟩] at h_ex
  have hpair_le : arcCountBetween D {v ⟨2 * ℓ - 1, by omega⟩} {v ⟨2 * i₀ - 2, by omega⟩,
    v ⟨2 * i₀ - 1, by omega⟩} ≤ 2 := (arcCountBetween_le_card_right _ _ _).trans Finset.card_le_two
  have hphi_eq : phiLeft D V₀ v i₀ = #V₀ := by omega
  have hne_prev : v ⟨2 * i₀ - 2, by omega⟩ ≠ v ⟨2 * i₀ - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val (hblow.injective_mid h); dsimp at this; omega
  have hpair_eq : #(inNeighborsIn D (v ⟨2 * i₀ - 2, by omega⟩) {v ⟨2 * ℓ - 1, by omega⟩}) +
      #(inNeighborsIn D (v ⟨2 * i₀ - 1, by omega⟩) {v ⟨2 * ℓ - 1, by omega⟩}) = 2 := by
    rw [← arcCountBetween_pair_right _ _ hne_prev]; omega
  have hle (w : V) : #(inNeighborsIn D w {v ⟨2 * ℓ - 1, by omega⟩}) ≤ 1 :=
    card_inNeighborsIn_le.trans_eq (Finset.card_singleton _)
  have h1_le := hle (v ⟨2 * i₀ - 2, by omega⟩); have h2_le := hle (v ⟨2 * i₀ - 1, by omega⟩)
  have hadj (w : V) (hw : 0 < #(inNeighborsIn D w {v ⟨2 * ℓ - 1, by omega⟩})) :
      D.Adj (v ⟨2 * ℓ - 1, by omega⟩) w := by
    obtain ⟨_, hu⟩ := Finset.card_pos.mp hw
    obtain ⟨hs, ha⟩ := mem_inNeighborsIn.mp hu
    exact Finset.mem_singleton.mp hs ▸ ha
  have hadj_even := hadj (v ⟨2 * i₀ - 1, by omega⟩) (by omega)
  have hnot_next : ∀ x ∈ V₀, ¬ D.Adj x (v ⟨2 * i₀, by omega⟩) := fun x hx hnext ↦
    clm_peven hD hk hpseudo hmax hlt hblow hV₀ hmaxV₀ hi1 hiℓ ⟨hadj_even, x, hx, hnext⟩
  have hzero : #(inNeighborsIn D (v ⟨2 * i₀, by omega⟩) V₀) = 0 := Finset.card_eq_zero.mpr
    (Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      hnot_next x (mem_inNeighborsIn.mp hx).1 (mem_inNeighborsIn.mp hx).2)
  have hne_next : v ⟨2 * i₀ - 1, by omega⟩ ≠ v ⟨2 * i₀, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val (hblow.injective_mid h); dsimp at this; omega
  have hphi_copy := hphi_eq; rw [phiLeft_of_mem ⟨hi1, hiℓ⟩,
    arcCountBetween_pair_right _ _ hne_next, hzero, add_zero] at hphi_copy
  have heq_in : inNeighborsIn D (v ⟨2 * i₀ - 1, by omega⟩) V₀ = V₀ :=
    Finset.eq_of_subset_of_card_le inNeighborsIn_subset (by omega)
  exact ⟨hphi_eq, hadj (v ⟨2 * i₀ - 2, by omega⟩) (by omega), hadj_even, hnot_next,
    fun x hx ↦ (mem_inNeighborsIn.mp (heq_in ▸ hx)).2⟩

end ExcessStructure

end Papers.arxiv_2607_24738
