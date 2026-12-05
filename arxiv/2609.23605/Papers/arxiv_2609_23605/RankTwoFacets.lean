module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Snellman, "Hilbert functions over the
   exterior algebra and f-vectors in higher rank I: Amata-Crupi monomial modules, Kozlov
   polytopes, and r-vectors of simplicial complexes", arXiv:2609.23605,
   https://arxiv.org/abs/2609.23605. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23605.RankTwoHRep

/-!
# Kozlov Rank-Two H-Representation, Offsets, Facets, and Worked Example

Formalization and unconditional proofs of the Kozlov rank-two halfspace description, offset
analysis, facet classification, and worked example of `arXiv:2609.23605`
(`exterior-convex_article1_latest.tex`):

1. **Kozlov rank-two offsets and support functions (`rem-hrep2-offsets`)**:
   offset sequence `kozlovOffset`, unified formula `kozlovOffset_eq_unified`, positivity
   `kozlovOffset_pos`, and support-function realization `kozlov_chain_support_offsets` on the
   two summands explaining the asymmetry between the two chains.
2. **Kozlov rank-two H-representation and irredundant facets (`conj-kozlov-hrep2`)**:
   full `(2n + 1)`-inequality description `kozlovRankTwoHRep`, irredundant `2n`-inequality
   description `kozlovRankTwoHRepIrredundant`, unconditional proofs of
   `rightAnglePolytope_kozlovVec_eq_hRep` and `kozlovRankTwoHRep_eq_irredundant`, affine
   dimension `n + d - 1`, exact cardinality `2 * n` of `KozlovFacetIdx n d`, pairwise
   distinctness `kozlovFacet_injective`, and `Convex.IsFacet` status of all `2 * n` inequalities.
3. **Worked Kozlov example (`ex-kozlov-facets`)**:
   exact 10-facet integer-cleared H-representation for `n = 5, d = 2` and affine dimension `6`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_23605.kozlovOffset`,
  `Papers.arxiv_2609_23605.kozlovOffset_eq_unified`,
  `Papers.arxiv_2609_23605.kozlovOffset_pos`,
  `Papers.arxiv_2609_23605.kozlov_chain_support_offsets`
- `Papers.arxiv_2609_23605.kozlovRankTwoHRep`,
  `Papers.arxiv_2609_23605.kozlovRankTwoHRepIrredundant`,
  `Papers.arxiv_2609_23605.mem_kozlovRankTwoHRep_iff`,
  `Papers.arxiv_2609_23605.mem_kozlovRankTwoHRepIrredundant_iff`,
  `Papers.arxiv_2609_23605.rightAnglePolytope_kozlovVec_eq_hRep_and_irredundant`,
  `Papers.arxiv_2609_23605.rightAnglePolytope_kozlovVec_eq_hRep`,
  `Papers.arxiv_2609_23605.kozlovRankTwoHRep_eq_irredundant`
- `Papers.arxiv_2609_23605.KozlovFacetIdx`,
  `Papers.arxiv_2609_23605.card_kozlovFacetIdx`,
  `Papers.arxiv_2609_23605.kozlovFacetLM`,
  `Papers.arxiv_2609_23605.kozlovFacetBound`,
  `Papers.arxiv_2609_23605.affineDim_rightAnglePolytope_kozlovVec`,
  `Papers.arxiv_2609_23605.isFacet_kozlovRankTwoHRepIrredundant`,
  `Papers.arxiv_2609_23605.kozlovFacet_injective`
- `Papers.arxiv_2609_23605.mem_rightAnglePolytope_kozlovVec_five_two_iff`,
  `Papers.arxiv_2609_23605.isFacet_rightAnglePolytope_kozlovVec_five_two`

## Formalization Notes

None.
-/

public section

open Set Finset
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2609_23605

/-! ### 1. Kozlov Rank-Two H-Representation, Offsets, and Facets (`conj-kozlov-hrep2`) -/

section KozlovRankTwo

/-- File-local binomial ratio $\rho_j = \binom{n}{d+j}/\binom{n}{j}$ (`rem-hrep2-offsets`). -/
private noncomputable def kozlovBinomRatio (n d j : ℕ) : ℝ :=
  (n.choose (d + j) : ℝ) / (n.choose j : ℝ)

private lemma kozlovBinomRatio_strict_anti {n d j : ℕ}
    (hd : 1 ≤ d) (hj1 : 1 ≤ j) (hjn : d + j + 1 ≤ n) :
    kozlovBinomRatio n d (j + 1) < kozlovBinomRatio n d j := by
  dsimp [kozlovBinomRatio]
  have hc1 : (0 : ℝ) < (n.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc2 : (0 : ℝ) < (n.choose (j + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc3 : (0 : ℝ) < (n.choose (d + j) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [div_lt_div_iff₀ hc2 hc1, show d + (j + 1) = d + j + 1 by omega]
  have hrec1 : (n.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
      (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq n j
  have hrec2 : (n.choose (d + j + 1) : ℝ) * ((d + j + 1 : ℕ) : ℝ) =
      (n.choose (d + j) : ℝ) * ((n - (d + j) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n (d + j)
  have hlt : ((j + 1 : ℕ) : ℝ) * ((n - (d + j) : ℕ) : ℝ) <
      ((d + j + 1 : ℕ) : ℝ) * ((n - j : ℕ) : ℝ) := by
    have h1 : (j + 1) * (n - (d + j)) ≤ (j + 1) * (n - j) := Nat.mul_le_mul_left _ (by omega)
    have h2 : (j + 1) * (n - j) < (d + j + 1) * (n - j) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    exact_mod_cast lt_of_le_of_lt h1 h2
  have hprod : (n.choose (d + j + 1) : ℝ) * (n.choose j : ℝ) *
      (((j + 1 : ℕ) : ℝ) * ((d + j + 1 : ℕ) : ℝ)) <
      (n.choose (d + j) : ℝ) * (n.choose (j + 1) : ℝ) *
      (((j + 1 : ℕ) : ℝ) * ((d + j + 1 : ℕ) : ℝ)) := by
    have hL : (n.choose (d + j + 1) : ℝ) * (n.choose j : ℝ) *
        (((j + 1 : ℕ) : ℝ) * ((d + j + 1 : ℕ) : ℝ)) =
        ((j + 1 : ℕ) : ℝ) * ((n - (d + j) : ℕ) : ℝ) *
        ((n.choose j : ℝ) * (n.choose (d + j) : ℝ)) := by
      calc _ = ((n.choose (d + j + 1) : ℝ) * ((d + j + 1 : ℕ) : ℝ)) *
            (((j + 1 : ℕ) : ℝ) * (n.choose j : ℝ)) := by ring
        _ = _ := by rw [hrec2]; ring
    have hR : (n.choose (d + j) : ℝ) * (n.choose (j + 1) : ℝ) *
        (((j + 1 : ℕ) : ℝ) * ((d + j + 1 : ℕ) : ℝ)) =
        ((d + j + 1 : ℕ) : ℝ) * ((n - j : ℕ) : ℝ) *
        ((n.choose j : ℝ) * (n.choose (d + j) : ℝ)) := by
      calc _ = ((n.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
            (((d + j + 1 : ℕ) : ℝ) * (n.choose (d + j) : ℝ)) := by ring
        _ = _ := by rw [hrec1]; ring
    rw [hL, hR]; exact mul_lt_mul_of_pos_right hlt (mul_pos hc1 hc3)
  exact lt_of_mul_lt_mul_right hprod (by positivity)

/-- The offset $c_j$ of `eq:kozlov-hrep2` indexed by `1`-based `j` (`1 ≤ j ≤ n - 1`). -/
noncomputable def kozlovOffset (n d j : ℕ) : ℝ :=
  if j < d then 0
  else if j = d then (n.choose 1 : ℝ) / (n.choose (d + 1) : ℝ)
  else (n.choose (j - d + 1) : ℝ) / (n.choose (j + 1) : ℝ) -
    (n.choose (j - d) : ℝ) / (n.choose j : ℝ)

/-- Unified offset formula (`eq:kozlov-hrep2`, `rem-hrep2-offsets`): using the truncated leg entry
`a_s = C(n, s)` for `1 ≤ s ≤ n` and `0` for `s = 0`,
`kozlovOffset n d j = leg(j - d + 1) / C(n, j + 1) - leg(j - d) / C(n, j)` for all `d ≤ j`. -/
theorem kozlovOffset_eq_unified {n d j : ℕ} :
    let leg : ℕ → ℝ := fun s ↦ if s = 0 then 0 else (n.choose s : ℝ)
    kozlovOffset n d j =
      (if j < d then 0 else leg (j - d + 1) / (n.choose (j + 1) : ℝ) -
        leg (j - d) / (n.choose j : ℝ)) := by
  intro leg; dsimp only [kozlovOffset, leg]
  by_cases h1 : j < d
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : j = d
    · rw [ite_eq_left h2, h2, Nat.sub_self, zero_add, ite_eq_right (by omega : ¬ (1 = 0)),
        ite_eq_left rfl, zero_div, sub_zero]
    · rw [ite_eq_right h2, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Strict positivity of the Kozlov offset (`rem-hrep2-offsets`): `0 < kozlovOffset n d j` for
all `1 ≤ d` and `d ≤ j ≤ n - 1`. -/
theorem kozlovOffset_pos {n d j : ℕ} (hd : 1 ≤ d) (hj1 : d ≤ j) (hj2 : j + 1 ≤ n) :
    0 < kozlovOffset n d j := by
  dsimp only [kozlovOffset]; rw [ite_eq_right (by omega : ¬ (j < d))]
  by_cases hjd : j = d
  · rw [ite_eq_left hjd]
    exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  · rw [ite_eq_right hjd, sub_pos]
    have hanti :=
      kozlovBinomRatio_strict_anti (n := n) (d := d) (j := j - d) hd (by omega) (by omega)
    dsimp [kozlovBinomRatio] at hanti
    rw [show d + (j - d) = j by omega, show d + (j - d + 1) = j + 1 by omega] at hanti
    have hc1 : (0 : ℝ) < (n.choose (j - d) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hc2 : (0 : ℝ) < (n.choose (j - d + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hc3 : (0 : ℝ) < (n.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hc4 : (0 : ℝ) < (n.choose (j + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    rw [div_lt_div_iff₀ hc2 hc1] at hanti; rw [div_lt_div_iff₀ hc3 hc4]; linarith

/-- Support-function explanation (`rem-hrep2-offsets`):
1. On `rightAngleSimplex (kozlovVec n)`, the first chain link `y_j/C(n,j+1) - y_{j+1}/C(n,j+2)`
   is `≥ 0` and attains `0`.
2. On `shiftLinearMap d _ '' rightAngleSimplex (kozlovVec n)`, the same first chain link is
   `≥ -kozlovOffset n d (j + 1)` and attains `-kozlovOffset n d (j + 1)`.
3. On `shiftLinearMap 0 _ '' rightAngleSimplex (kozlovVec n)`, the second chain link
   `y_{d+j}/C(n,j+1) - y_{d+j+1}/C(n,j+2)` is `≥ 0` and attains `0` (zero offset). -/
theorem kozlov_chain_support_offsets {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (j : Fin (n - 1)) :
    let c1 : ℝ := (n.choose (j.val + 1) : ℝ)
    let c2 : ℝ := (n.choose (j.val + 2) : ℝ)
    (∀ y ∈ rightAngleSimplex (kozlovVec n),
      0 ≤ y ⟨j.val, by omega⟩ / c1 - y ⟨j.val + 1, by omega⟩ / c2) ∧
    (∃ y ∈ rightAngleSimplex (kozlovVec n),
      y ⟨j.val, by omega⟩ / c1 - y ⟨j.val + 1, by omega⟩ / c2 = 0) ∧
    (∀ z ∈ rightAngleSimplex (kozlovVec n),
      -kozlovOffset n d (j.val + 1) ≤
        shiftLinearMap d (by omega : d + n ≤ n + d) z ⟨j.val, by omega⟩ / c1 -
        shiftLinearMap d (by omega : d + n ≤ n + d) z ⟨j.val + 1, by omega⟩ / c2) ∧
    (∃ z ∈ rightAngleSimplex (kozlovVec n),
      shiftLinearMap d (by omega : d + n ≤ n + d) z ⟨j.val, by omega⟩ / c1 -
        shiftLinearMap d (by omega : d + n ≤ n + d) z ⟨j.val + 1, by omega⟩ / c2 =
      -kozlovOffset n d (j.val + 1)) ∧
    (∀ y ∈ rightAngleSimplex (kozlovVec n),
      0 ≤ shiftLinearMap 0 (by omega : 0 + n ≤ n + d) y ⟨d + j.val, by omega⟩ / c1 -
        shiftLinearMap 0 (by omega : 0 + n ≤ n + d) y ⟨d + j.val + 1, by omega⟩ / c2) ∧
    (∃ y ∈ rightAngleSimplex (kozlovVec n),
      shiftLinearMap 0 (by omega : 0 + n ≤ n + d) y ⟨d + j.val, by omega⟩ / c1 -
        shiftLinearMap 0 (by omega : 0 + n ≤ n + d) y ⟨d + j.val + 1, by omega⟩ / c2 = 0) := by
  intro c1 c2
  have hn1 : 1 ≤ n := by omega
  have hc1 : 0 < c1 := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc2 : 0 < c2 := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hfull : legVertex (kozlovVec n) ⟨n - 1, by omega⟩ ∈ rightAngleSimplex (kozlovVec n) :=
    subset_convexHull ℝ _ ⟨⟨n - 1, by omega⟩, rfl⟩
  have hfirst : legVertex (kozlovVec n) ⟨0, hn1⟩ ∈ rightAngleSimplex (kozlovVec n) :=
    subset_convexHull ℝ _ ⟨⟨0, hn1⟩, rfl⟩
  refine ⟨fun y hy ↦ by
      have := ((mem_rightAngleSimplex_kozlovVec_iff hn1).mp hy).2.1
        ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ rfl
      dsimp [c1, c2]; linarith,
    ⟨_, hfull, by
      simp only [legVertex_apply, kozlovVec_apply, Fin.le_def, show j.val ≤ n - 1 by omega,
        show j.val + 1 ≤ n - 1 by omega, ite_true]
      dsimp [c1, c2]; rw [div_self hc1.ne', div_self hc2.ne', sub_self]⟩,
    fun z hz ↦ ?_, ⟨_, hfull, ?_⟩, fun y hy ↦ ?_, ⟨_, hfirst, ?_⟩⟩
  · rw [shiftd_apply, shiftd_apply]; dsimp only [kozlovOffset]
    by_cases h1 : j.val + 1 < d
    · rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_left h1]; norm_num
    · rw [ite_eq_right h1]
      by_cases h2 : j.val + 1 = d
      · rw [dite_eq_right (by omega), dite_eq_left (by omega), ite_eq_left h2, zero_div, zero_sub]
        have hz0 : z ⟨j.val + 1 - d, by omega⟩ = (n.choose 1 : ℝ) := by
          rw [show (⟨j.val + 1 - d, by omega⟩ : Fin n) = ⟨0, hn1⟩ from
              Fin.ext (by dsimp only; omega),
            ((mem_rightAngleSimplex_kozlovVec_iff hn1).mp hz).1, Nat.choose_one_right]
        dsimp [c2]; rw [hz0, show j.val + 2 = d + 1 by omega]
      · rw [dite_eq_left (by omega), dite_eq_left (by omega), ite_eq_right h2]
        have hzb := rightAngleSimplex_nonneg_and_le hn1 (kozlovVec_pos n) hz
        have hstep := ((mem_rightAngleSimplex_kozlovVec_iff hn1).mp hz).2.1
          ⟨j.val - d, by omega⟩ ⟨j.val + 1 - d, by omega⟩ (by dsimp only; omega)
        set α : ℝ := z ⟨j.val - d, by omega⟩ / (n.choose (j.val - d + 1) : ℝ)
        set β : ℝ := z ⟨j.val + 1 - d, by omega⟩ / (n.choose (j.val + 1 - d + 1) : ℝ)
        have hca : (0 : ℝ) < (n.choose (j.val - d + 1) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have hcb : (0 : ℝ) < (n.choose (j.val + 1 - d + 1) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have hza : z ⟨j.val - d, by omega⟩ = α * (n.choose (j.val - d + 1) : ℝ) :=
          (div_mul_cancel₀ _ hca.ne').symm
        have hzb' : z ⟨j.val + 1 - d, by omega⟩ = β * (n.choose (j.val + 1 - d + 1) : ℝ) :=
          (div_mul_cancel₀ _ hcb.ne').symm
        have hα1 : α ≤ 1 := (div_le_one hca).mpr (hzb ⟨j.val - d, by omega⟩).2
        have hpos_off : 0 < (n.choose (j.val + 1 - d + 1) : ℝ) / c2 -
            (n.choose (j.val - d + 1) : ℝ) / c1 := by
          have ho := kozlovOffset_pos (n := n) (d := d) (j := j.val + 1) hd1 (by omega) (by omega)
          dsimp only [kozlovOffset] at ho; rw [ite_eq_right h1, ite_eq_right h2] at ho
          simpa [c1, c2, show j.val + 1 - d = j.val - d + 1 by omega] using ho
        rw [hza, hzb', mul_div_assoc, mul_div_assoc]
        have h1' : β * ((n.choose (j.val + 1 - d + 1) : ℝ) / c2) ≤
            α * ((n.choose (j.val + 1 - d + 1) : ℝ) / c2) :=
          mul_le_mul_of_nonneg_right hstep (div_nonneg hcb.le hc2.le)
        have h2' : α * ((n.choose (j.val + 1 - d + 1) : ℝ) / c2 -
            (n.choose (j.val - d + 1) : ℝ) / c1) ≤
            1 * ((n.choose (j.val + 1 - d + 1) : ℝ) / c2 -
              (n.choose (j.val - d + 1) : ℝ) / c1) :=
          mul_le_mul_of_nonneg_right hα1 hpos_off.le
        have hs1 : (n.choose (j.val + 1 - d) : ℝ) = (n.choose (j.val - d + 1) : ℝ) := by
          congr 2; omega
        dsimp [c1, c2] at h1' h2' ⊢; rw [hs1, show j.val + 1 + 1 = j.val + 2 by omega]; linarith
  · rw [shiftd_apply, shiftd_apply]; dsimp only [kozlovOffset]
    by_cases h1 : j.val + 1 < d
    · rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_left h1]; norm_num
    · rw [ite_eq_right h1]
      by_cases h2 : j.val + 1 = d
      · rw [dite_eq_right (by omega), dite_eq_left (by omega), ite_eq_left h2, legVertex_apply,
          kozlovVec_apply, ite_eq_left (Fin.le_def.mpr (by dsimp only; omega))]
        dsimp [c2]; rw [show j.val + 1 - d + 1 = 1 by omega, show j.val + 2 = d + 1 by omega]; ring
      · rw [dite_eq_left (by omega), dite_eq_left (by omega), ite_eq_right h2, legVertex_apply,
          legVertex_apply, kozlovVec_apply, kozlovVec_apply,
          ite_eq_left (Fin.le_def.mpr (by dsimp only; omega)),
          ite_eq_left (Fin.le_def.mpr (by dsimp only; omega))]
        dsimp [c1, c2]
        rw [show (⟨j.val + 1 - d, by omega⟩ : Fin n).val + 1 = j.val + 1 - d + 1 from rfl,
          show (⟨j.val - d, by omega⟩ : Fin n).val + 1 = j.val + 1 - d by dsimp only; omega,
          show j.val + 1 + 1 = j.val + 2 by omega]; ring
  · rw [shift0_apply, shift0_apply]
    by_cases h2 : d + j.val + 1 < n
    · have h1 : d + j.val < n := by omega
      rw [dite_eq_left h1, dite_eq_left h2]
      have hstep := ((mem_rightAngleSimplex_kozlovVec_iff hn1).mp hy).2.1
        ⟨d + j.val, h1⟩ ⟨d + j.val + 1, h2⟩ rfl
      have hyb :=
        (rightAngleSimplex_nonneg_and_le hn1 (kozlovVec_pos n) hy ⟨d + j.val + 1, h2⟩).1
      have hratio := kozlovBinomRatio_strict_anti (n := n) (d := d) (j := j.val + 1) hd1
        (by omega) (by omega)
      dsimp [kozlovBinomRatio] at hratio
      have hda : (0 : ℝ) < (n.choose (d + j.val + 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hdb : (0 : ℝ) < (n.choose (d + j.val + 2) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      set u : ℝ := y ⟨d + j.val, h1⟩ / (n.choose (d + j.val + 1) : ℝ)
      set v : ℝ := y ⟨d + j.val + 1, h2⟩ / (n.choose (d + j.val + 2) : ℝ)
      rw [show y ⟨d + j.val, h1⟩ = u * (n.choose (d + j.val + 1) : ℝ) from
          (div_mul_cancel₀ _ hda.ne').symm,
        show y ⟨d + j.val + 1, h2⟩ = v * (n.choose (d + j.val + 2) : ℝ) from
          (div_mul_cancel₀ _ hdb.ne').symm, mul_div_assoc, mul_div_assoc]
      have h1' : v * ((n.choose (d + j.val + 2) : ℝ) / c2) ≤
          v * ((n.choose (d + j.val + 1) : ℝ) / c1) :=
        mul_le_mul_of_nonneg_left (by simpa [c1, c2, Nat.add_assoc] using hratio.le)
          (div_nonneg hyb hdb.le)
      have h2' : v * ((n.choose (d + j.val + 1) : ℝ) / c1) ≤
          u * ((n.choose (d + j.val + 1) : ℝ) / c1) :=
        mul_le_mul_of_nonneg_right hstep (div_nonneg hda.le hc1.le)
      linarith
    · rw [dite_eq_right h2, zero_div, sub_zero]
      by_cases h1 : d + j.val < n
      · rw [dite_eq_left h1]
        exact div_nonneg (rightAngleSimplex_nonneg_and_le hn1 (kozlovVec_pos n) hy
          ⟨d + j.val, h1⟩).1 hc1.le
      · rw [dite_eq_right h1, zero_div]
  · rw [shift0_apply, shift0_apply]
    by_cases h1 : d + j.val < n
    · rw [dite_eq_left h1, legVertex_apply, ite_eq_right (by simp [Fin.le_def]; omega), zero_div]
      by_cases h2 : d + j.val + 1 < n
      · rw [dite_eq_left h2, legVertex_apply, ite_eq_right (by simp [Fin.le_def]), zero_div,
          sub_self]
      · rw [dite_eq_right h2, zero_div, sub_self]
    · rw [dite_eq_right h1, dite_eq_right (by dsimp only; omega), zero_div, zero_div, sub_self]

/-- Full `2n + 1`-inequality H-representation of `rightAnglePolytope (kozlovVec n) ![0, d]`
(`conj-kozlov-hrep2`, `eq:kozlov-hrep2`, `eq:kozlov-hrep2-second`, `eq:kozlov-hrep2-extras`). -/
def kozlovRankTwoHRep (n d : ℕ) : Set (EuclideanSpace ℝ (Fin (n + d))) :=
  {x | (∀ h0 : 0 < n + d, x ⟨0, h0⟩ = n) ∧
    (∀ j : Fin (n - 1),
      -kozlovOffset n d (j.val + 1) ≤
        x ⟨j.val, by omega⟩ / (n.choose (j.val + 1) : ℝ) -
        x ⟨j.val + 1, by omega⟩ / (n.choose (j.val + 2) : ℝ)) ∧
    (∀ j : Fin (n - 1),
      x ⟨d + j.val + 1, by omega⟩ / (n.choose (j.val + 2) : ℝ) ≤
        x ⟨d + j.val, by omega⟩ / (n.choose (j.val + 1) : ℝ)) ∧
    (∀ hd : d < n + d, (n : ℝ) ≤ x ⟨d, hd⟩) ∧
    (∀ hn : n < n + d, x ⟨n, hn⟩ ≤ (n.choose (n - d + 1) : ℝ)) ∧
    (∀ hN : 1 ≤ n + d, 0 ≤ x ⟨n + d - 1, Nat.sub_lt hN zero_lt_one⟩)}

/-- Irredundant `2n`-inequality H-representation of `rightAnglePolytope (kozlovVec n) ![0, d]`,
omitting the redundant second-chain inequality at `1`-based `j = 1` (`0`-based `j.val = 0`). -/
def kozlovRankTwoHRepIrredundant (n d : ℕ) : Set (EuclideanSpace ℝ (Fin (n + d))) :=
  {x | (∀ h0 : 0 < n + d, x ⟨0, h0⟩ = n) ∧
    (∀ j : Fin (n - 1),
      -kozlovOffset n d (j.val + 1) ≤
        x ⟨j.val, by omega⟩ / (n.choose (j.val + 1) : ℝ) -
        x ⟨j.val + 1, by omega⟩ / (n.choose (j.val + 2) : ℝ)) ∧
    (∀ j : Fin (n - 1), 1 ≤ j.val →
      x ⟨d + j.val + 1, by omega⟩ / (n.choose (j.val + 2) : ℝ) ≤
        x ⟨d + j.val, by omega⟩ / (n.choose (j.val + 1) : ℝ)) ∧
    (∀ hd : d < n + d, (n : ℝ) ≤ x ⟨d, hd⟩) ∧
    (∀ hn : n < n + d, x ⟨n, hn⟩ ≤ (n.choose (n - d + 1) : ℝ)) ∧
    (∀ hN : 1 ≤ n + d, 0 ≤ x ⟨n + d - 1, Nat.sub_lt hN zero_lt_one⟩)}

/-- Membership characterization for `kozlovRankTwoHRep n d`. -/
theorem mem_kozlovRankTwoHRep_iff {n d : ℕ} {x : EuclideanSpace ℝ (Fin (n + d))} :
    x ∈ kozlovRankTwoHRep n d ↔
      (∀ h0 : 0 < n + d, x ⟨0, h0⟩ = n) ∧
      (∀ j : Fin (n - 1),
        -kozlovOffset n d (j.val + 1) ≤
          x ⟨j.val, by omega⟩ / (n.choose (j.val + 1) : ℝ) -
          x ⟨j.val + 1, by omega⟩ / (n.choose (j.val + 2) : ℝ)) ∧
      (∀ j : Fin (n - 1),
        x ⟨d + j.val + 1, by omega⟩ / (n.choose (j.val + 2) : ℝ) ≤
          x ⟨d + j.val, by omega⟩ / (n.choose (j.val + 1) : ℝ)) ∧
      (∀ hd : d < n + d, (n : ℝ) ≤ x ⟨d, hd⟩) ∧
      (∀ hn : n < n + d, x ⟨n, hn⟩ ≤ (n.choose (n - d + 1) : ℝ)) ∧
      (∀ hN : 1 ≤ n + d, 0 ≤ x ⟨n + d - 1, Nat.sub_lt hN zero_lt_one⟩) := Iff.rfl

/-- Membership characterization for `kozlovRankTwoHRepIrredundant n d`. -/
theorem mem_kozlovRankTwoHRepIrredundant_iff {n d : ℕ} {x : EuclideanSpace ℝ (Fin (n + d))} :
    x ∈ kozlovRankTwoHRepIrredundant n d ↔
      (∀ h0 : 0 < n + d, x ⟨0, h0⟩ = n) ∧
      (∀ j : Fin (n - 1),
        -kozlovOffset n d (j.val + 1) ≤
          x ⟨j.val, by omega⟩ / (n.choose (j.val + 1) : ℝ) -
          x ⟨j.val + 1, by omega⟩ / (n.choose (j.val + 2) : ℝ)) ∧
      (∀ j : Fin (n - 1), 1 ≤ j.val →
        x ⟨d + j.val + 1, by omega⟩ / (n.choose (j.val + 2) : ℝ) ≤
          x ⟨d + j.val, by omega⟩ / (n.choose (j.val + 1) : ℝ)) ∧
      (∀ hd : d < n + d, (n : ℝ) ≤ x ⟨d, hd⟩) ∧
      (∀ hn : n < n + d, x ⟨n, hn⟩ ≤ (n.choose (n - d + 1) : ℝ)) ∧
      (∀ hN : 1 ≤ n + d, 0 ≤ x ⟨n + d - 1, Nat.sub_lt hN zero_lt_one⟩) := Iff.rfl

/-- **Unconditional proof of `conj-kozlov-hrep2` and exact redundancy of `j = 1`**: for `2 ≤ n`
and `1 ≤ d ≤ n - 1`, `rightAnglePolytope (kozlovVec n) ![0, d] (n + d) hN` coincides with both
`kozlovRankTwoHRep n d` and `kozlovRankTwoHRepIrredundant n d`. -/
theorem rightAnglePolytope_kozlovVec_eq_hRep_and_irredundant {n d : ℕ}
    (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1)
    (hN : ∀ i : Fin 2, (![0, d] : Fin 2 → ℕ) i + n ≤ n + d) :
    rightAnglePolytope (kozlovVec n) ![0, d] (n + d) hN = kozlovRankTwoHRep n d ∧
    kozlovRankTwoHRep n d = kozlovRankTwoHRepIrredundant n d := by
  have hn1 : 1 ≤ n := by omega
  have hsub1 : rightAnglePolytope (kozlovVec n) ![0, d] (n + d) hN ⊆ kozlovRankTwoHRep n d := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := (mem_rightAnglePolytope_rankTwo_iff hN).mp hx
    have hy' := (mem_rightAngleSimplex_kozlovVec_iff hn1).mp hy
    have hz' := (mem_rightAngleSimplex_kozlovVec_iff hn1).mp hz
    have hyb := fun k ↦ rightAngleSimplex_nonneg_and_le hn1 (kozlovVec_pos n) hy k
    have hzb := fun k ↦ rightAngleSimplex_nonneg_and_le hn1 (kozlovVec_pos n) hz k
    rw [mem_kozlovRankTwoHRep_iff]
    refine ⟨fun h0 ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun hd ↦ ?_, fun hnn ↦ ?_, fun hN1 ↦ ?_⟩
    · rw [rankTwo_add_apply, dite_eq_left (by dsimp only; omega),
        dite_eq_right (by dsimp only; omega), add_zero]; exact hy'.1
    · have hsup := kozlov_chain_support_offsets hn hd1 j
      have h1 := hsup.1 y hy; have h2 := hsup.2.2.1 z hz
      have hadd : ∀ i : Fin (n + d),
          (shiftLinearMap 0 (by omega : 0 + n ≤ n + d) y +
            shiftLinearMap d (by omega : d + n ≤ n + d) z) i =
          shiftLinearMap 0 (by omega : 0 + n ≤ n + d) y i +
            shiftLinearMap d (by omega : d + n ≤ n + d) z i := fun _ ↦ rfl
      rw [hadd, hadd, shift0_apply, shift0_apply, dite_eq_left (by dsimp only; omega),
        dite_eq_left (by dsimp only; omega), add_div, add_div]
      linarith
    · have hsup := kozlov_chain_support_offsets hn hd1 j
      have h1 := hsup.2.2.2.2.1 y hy
      have h2 := hz'.2.1 ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ rfl
      have hadd : ∀ i : Fin (n + d),
          (shiftLinearMap 0 (by omega : 0 + n ≤ n + d) y +
            shiftLinearMap d (by omega : d + n ≤ n + d) z) i =
          shiftLinearMap 0 (by omega : 0 + n ≤ n + d) y i +
            shiftLinearMap d (by omega : d + n ≤ n + d) z i := fun _ ↦ rfl
      rw [hadd, hadd, shiftd_apply, shiftd_apply, dite_eq_left (by dsimp only; omega),
        dite_eq_left (by dsimp only; omega),
        show (⟨d + j.val - d, by omega⟩ : Fin n) = ⟨j.val, by omega⟩ from
          Fin.ext (by dsimp only; omega),
        show (⟨d + j.val + 1 - d, by omega⟩ : Fin n) = ⟨j.val + 1, by omega⟩ from
          Fin.ext (by dsimp only; omega), add_div, add_div]
      linarith
    · rw [rankTwo_add_apply, dite_eq_left (by dsimp only; omega), dite_eq_left (le_refl d),
        show z ⟨d - d, by omega⟩ = n by simpa [Nat.sub_self] using hz'.1]
      linarith [(hyb ⟨d, by omega⟩).1]
    · rw [rankTwo_add_apply, dite_eq_right (lt_irrefl n), dite_eq_left (by dsimp only; omega),
        zero_add]; simpa [kozlovVec_apply] using (hzb ⟨n - d, by omega⟩).2
    · rw [rankTwo_add_apply, dite_eq_right (by dsimp only; omega),
        dite_eq_left (by dsimp only; omega), zero_add,
        show (⟨n + d - 1 - d, by omega⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn1 zero_lt_one⟩ from
          Fin.ext (by dsimp only; omega)]
      exact hz'.2.2
  have hsub2 : kozlovRankTwoHRep n d ⊆ kozlovRankTwoHRepIrredundant n d := fun x hx ↦
    ⟨hx.1, hx.2.1, fun j _ ↦ hx.2.2.1 j, hx.2.2.2⟩
  have hsub3 : kozlovRankTwoHRepIrredundant n d ⊆
      rightAnglePolytope (kozlovVec n) ![0, d] (n + d) hN := by
    intro x hx; rw [mem_kozlovRankTwoHRepIrredundant_iff] at hx
    rcases hx with ⟨hx0, hc1, hc2, hxd, hxn, hlast⟩
    let α : Fin n → ℝ := fun k ↦
      if k.val < d then x ⟨k.val, by omega⟩ / (n.choose (k.val + 1) : ℝ)
      else max 0 ((x ⟨k.val, by omega⟩ - (n.choose (k.val - d + 1) : ℝ)) /
        (n.choose (k.val + 1) : ℝ))
    let β : Fin n → ℝ := fun s ↦
      if s.val < n - d then min 1 (x ⟨d + s.val, by omega⟩ / (n.choose (s.val + 1) : ℝ))
      else x ⟨d + s.val, by omega⟩ / (n.choose (s.val + 1) : ℝ)
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k : Fin n ↦
      (n.choose (k.val + 1) : ℝ) * α k
    let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun s : Fin n ↦
      (n.choose (s.val + 1) : ℝ) * β s
    have hcp : ∀ m : ℕ, m ≤ n → (0 : ℝ) < (n.choose m : ℝ) := fun m hm ↦
      Nat.cast_pos.mpr (Nat.choose_pos hm)
    have hα_ratio : ∀ k : Fin n, y k / (n.choose (k.val + 1) : ℝ) = α k := fun k ↦
      mul_div_cancel_left₀ _ (hcp (k.val + 1) (by omega)).ne'
    have hβ_ratio : ∀ s : Fin n, z s / (n.choose (s.val + 1) : ℝ) = β s := fun s ↦
      mul_div_cancel_left₀ _ (hcp (s.val + 1) (by omega)).ne'
    have hxd' : (n : ℝ) ≤ x ⟨d, by omega⟩ := hxd (by omega)
    have hα_d : α ⟨d, by omega⟩ =
        (x ⟨d, by omega⟩ - (n.choose 1 : ℝ)) / (n.choose (d + 1) : ℝ) := by
      dsimp only [α]; rw [ite_eq_right (lt_irrefl d), Nat.sub_self, zero_add, max_eq_right]
      exact div_nonneg (by rw [Nat.choose_one_right]; linarith) (hcp (d + 1) (by omega)).le
    have hβ_zero : β ⟨0, hn1⟩ = 1 := by
      dsimp only [β]; rw [ite_eq_left (by omega : (0 : ℕ) < n - d),
        show (⟨d + 0, by omega⟩ : Fin (n + d)) = ⟨d, by omega⟩ from Fin.ext (Nat.add_zero d),
        zero_add, Nat.choose_one_right,
        min_eq_left ((one_le_div (by positivity : (0 : ℝ) < n)).mpr hxd')]
    have hy_mem : y ∈ rightAngleSimplex (kozlovVec n) := by
      rw [mem_rightAngleSimplex_kozlovVec_iff hn1]
      refine ⟨?_, ?_, ?_⟩
      · change (n.choose 1 : ℝ) * α ⟨0, hn1⟩ = n
        dsimp only [α]; rw [ite_eq_left (by omega : (0 : ℕ) < d), zero_add,
          mul_div_cancel₀ _ (hcp 1 (by omega)).ne', hx0 (by omega)]
      · intro j k hjk; rw [hα_ratio j, hα_ratio k]
        have hstep := hc1 ⟨j.val, by omega⟩; dsimp only [kozlovOffset] at hstep
        by_cases hk : k.val < d
        · dsimp only [α]; rw [ite_eq_left hk, ite_eq_left (by omega : j.val < d)]
          rw [ite_eq_left (by omega : j.val + 1 < d),
            show (⟨j.val + 1, by omega⟩ : Fin (n + d)) = ⟨k.val, by omega⟩ from
              Fin.ext (by dsimp only; omega),
            show j.val + 2 = k.val + 1 by omega] at hstep
          linarith
        · by_cases hj : j.val < d
          · rw [show k = ⟨d, by omega⟩ from Fin.ext (by dsimp only; omega), hα_d]
            dsimp only [α]; rw [ite_eq_left hj]
            rw [ite_eq_right (by omega : ¬ (j.val + 1 < d)),
              ite_eq_left (by omega : j.val + 1 = d),
              show (⟨j.val + 1, by omega⟩ : Fin (n + d)) = ⟨d, by omega⟩ from
                Fin.ext (by dsimp only; omega),
              show j.val + 2 = d + 1 by omega] at hstep
            rw [sub_div]; linarith
          · dsimp only [α]; rw [ite_eq_right hk, ite_eq_right hj]
            refine max_le (le_max_left 0 _) ?_
            by_cases hpos : 0 < (x ⟨k.val, by omega⟩ - (n.choose (k.val - d + 1) : ℝ)) /
                (n.choose (k.val + 1) : ℝ)
            · refine le_trans ?_ (le_max_right 0 _)
              rw [ite_eq_right (by omega : ¬ (j.val + 1 < d)),
                ite_eq_right (by omega : ¬ (j.val + 1 = d)),
                show (⟨j.val + 1, by omega⟩ : Fin (n + d)) = ⟨k.val, by omega⟩ from
                  Fin.ext (by dsimp only; omega), show j.val + 2 = k.val + 1 by omega,
                show j.val + 1 - d + 1 = k.val - d + 1 by omega,
                show j.val + 1 - d = j.val - d + 1 by omega] at hstep
              rw [sub_div, sub_div]; linarith
            · exact (not_lt.mp hpos).trans (le_max_left 0 _)
      · change 0 ≤ (n.choose (n - 1 + 1) : ℝ) * α ⟨n - 1, _⟩
        dsimp only [α]; rw [ite_eq_right (by omega : ¬ (n - 1 < d))]
        exact mul_nonneg (hcp (n - 1 + 1) (by omega)).le (le_max_left 0 _)
    have hz_mem : z ∈ rightAngleSimplex (kozlovVec n) := by
      rw [mem_rightAngleSimplex_kozlovVec_iff hn1]
      refine ⟨?_, ?_, ?_⟩
      · change (n.choose 1 : ℝ) * β ⟨0, hn1⟩ = n; rw [hβ_zero, Nat.choose_one_right, mul_one]
      · intro j k hjk; rw [hβ_ratio j, hβ_ratio k]
        by_cases hj0 : j.val = 0
        · rw [show j = ⟨0, hn1⟩ from Fin.ext hj0, hβ_zero]; dsimp only [β]
          by_cases hk : k.val < n - d
          · rw [ite_eq_left hk]; exact min_le_left 1 _
          · rw [ite_eq_right hk,
              show (⟨d + k.val, by omega⟩ : Fin (n + d)) = ⟨n, by omega⟩ from
                Fin.ext (by dsimp only; omega), show k.val + 1 = n - d + 1 by omega]
            exact (div_le_one (hcp (n - d + 1) (by omega))).mpr (hxn (by omega))
        · have hstep := hc2 ⟨j.val, by omega⟩ (by dsimp only; omega)
          rw [show (⟨d + j.val + 1, by omega⟩ : Fin (n + d)) = ⟨d + k.val, by omega⟩ from
              Fin.ext (by dsimp only; omega), show j.val + 2 = k.val + 1 by omega] at hstep
          dsimp only [β]
          by_cases hk : k.val < n - d
          · rw [ite_eq_left hk, ite_eq_left (by omega : j.val < n - d)]
            exact min_le_min_left 1 hstep
          · by_cases hj : j.val < n - d
            · rw [ite_eq_right hk, ite_eq_left hj]
              refine le_min ?_ hstep
              rw [show (⟨d + k.val, by omega⟩ : Fin (n + d)) = ⟨n, by omega⟩ from
                  Fin.ext (by dsimp only; omega), show k.val + 1 = n - d + 1 by omega]
              exact (div_le_one (hcp (n - d + 1) (by omega))).mpr (hxn (by omega))
            · rw [ite_eq_right hk, ite_eq_right hj]; exact hstep
      · change 0 ≤ (n.choose (n - 1 + 1) : ℝ) * β ⟨n - 1, _⟩
        dsimp only [β]; rw [ite_eq_right (by omega : ¬ (n - 1 < n - d)),
          mul_div_cancel₀ _ (hcp (n - 1 + 1) (by omega)).ne',
          show (⟨d + (n - 1), by omega⟩ : Fin (n + d)) =
            ⟨n + d - 1, Nat.sub_lt (by omega) zero_lt_one⟩ from Fin.ext (by dsimp only; omega)]
        exact hlast (by omega)
    rw [mem_rightAnglePolytope_rankTwo_iff]
    refine ⟨y, hy_mem, z, hz_mem, ?_⟩
    ext j; rw [rankTwo_add_apply]
    by_cases hj1 : j.val < d
    · rw [dite_eq_left (by omega), dite_eq_right (by omega), add_zero]
      change (n.choose (j.val + 1) : ℝ) * α ⟨j.val, by omega⟩ = x j
      dsimp only [α]; rw [ite_eq_left hj1, mul_div_cancel₀ _ (hcp (j.val + 1) (by omega)).ne']
    · by_cases hj2 : j.val < n
      · rw [dite_eq_left hj2, dite_eq_left (by omega)]
        change (n.choose (j.val + 1) : ℝ) * α ⟨j.val, hj2⟩ +
          (n.choose (j.val - d + 1) : ℝ) * β ⟨j.val - d, by omega⟩ = x j
        dsimp only [α, β]; rw [ite_eq_right hj1, ite_eq_left (by omega : j.val - d < n - d),
          show (⟨d + (j.val - d), by omega⟩ : Fin (n + d)) = j from
            Fin.ext (by dsimp only; omega)]
        have hcA := hcp (j.val + 1) (by omega); have hcB := hcp (j.val - d + 1) (by omega)
        rcases le_total (x j) (n.choose (j.val - d + 1) : ℝ) with hle | hge
        · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hcA.le),
            min_eq_right ((div_le_one hcB).mpr hle), mul_zero, zero_add,
            mul_div_cancel₀ _ hcB.ne']
        · rw [max_eq_right (div_nonneg (by linarith) hcA.le),
            min_eq_left ((one_le_div hcB).mpr hge), mul_one, mul_div_cancel₀ _ hcA.ne']; ring
      · rw [dite_eq_right hj2, dite_eq_left (by omega), zero_add]
        change (n.choose (j.val - d + 1) : ℝ) * β ⟨j.val - d, by omega⟩ = x j
        dsimp only [β]; rw [ite_eq_right (by omega : ¬ (j.val - d < n - d)),
          mul_div_cancel₀ _ (hcp (j.val - d + 1) (by omega)).ne']
        exact congrArg x.ofLp (Fin.ext (by dsimp only; omega))
  exact ⟨Subset.antisymm hsub1 (hsub2.trans hsub3), Subset.antisymm hsub2 (hsub3.trans hsub1)⟩

/-- **Unconditional proof of `conj-kozlov-hrep2`**:
`rightAnglePolytope (kozlovVec n) ![0, d] (n + d) hN = kozlovRankTwoHRep n d`. -/
theorem rightAnglePolytope_kozlovVec_eq_hRep {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1)
    (hN : ∀ i : Fin 2, (![0, d] : Fin 2 → ℕ) i + n ≤ n + d) :
    rightAnglePolytope (kozlovVec n) ![0, d] (n + d) hN = kozlovRankTwoHRep n d :=
  (rightAnglePolytope_kozlovVec_eq_hRep_and_irredundant hn hd1 hd2 hN).1

/-- Exact redundancy of the second chain at `1`-based `j = 1` (`conj-kozlov-hrep2`). -/
theorem kozlovRankTwoHRep_eq_irredundant {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1) :
    kozlovRankTwoHRep n d = kozlovRankTwoHRepIrredundant n d :=
  (rightAnglePolytope_kozlovVec_eq_hRep_and_irredundant hn hd1 hd2
    (fun i ↦ by fin_cases i <;> simp; omega)).2

/-- Index type for the `2 * n` irredundant inequalities of `kozlovRankTwoHRepIrredundant n d`:
- `first k` (`k : Fin (n - 1)`):
  `x k / C(n, k+1) - x (k+1) / C(n, k+2) ≥ -kozlovOffset n d (k+1)`,
- `second k` (`k : Fin (n - 2)`):
  `x (d+k+1) / C(n, k+2) - x (d+k+2) / C(n, k+3) ≥ 0`,
- `entry`: `x d ≥ n`,
- `cap`: `-x n ≥ -C(n, n - d + 1)`,
- `last`: `x (n + d - 1) ≥ 0`. -/
inductive KozlovFacetIdx (n d : ℕ) : Type
  | first (k : Fin (n - 1)) | second (k : Fin (n - 2)) | entry | cap | last
  deriving DecidableEq

/-- Explicit equivalence between `KozlovFacetIdx n d` and a finite disjoint sum. -/
def kozlovFacetIdxEquiv (n d : ℕ) :
    KozlovFacetIdx n d ≃ (Fin (n - 1) ⊕ Fin (n - 2) ⊕ Unit ⊕ Unit ⊕ Unit) where
  toFun
    | .first k => .inl k
    | .second k => .inr (.inl k)
    | .entry => .inr (.inr (.inl ()))
    | .cap => .inr (.inr (.inr (.inl ())))
    | .last => .inr (.inr (.inr (.inr ())))
  invFun
    | .inl k => .first k
    | .inr (.inl k) => .second k
    | .inr (.inr (.inl ())) => .entry
    | .inr (.inr (.inr (.inl ()))) => .cap
    | .inr (.inr (.inr (.inr ()))) => .last
  left_inv i := by cases i <;> rfl
  right_inv s := by rcases s with _ | _ | ⟨⟩ | ⟨⟩ | ⟨⟩ <;> rfl

/-- `Fintype` instance for `KozlovFacetIdx n d`. -/
instance instFintypeKozlovFacetIdx (n d : ℕ) : Fintype (KozlovFacetIdx n d) :=
  Fintype.ofEquiv _ (kozlovFacetIdxEquiv n d).symm

/-- Exact cardinality of `KozlovFacetIdx n d` (`conj-kozlov-hrep2`): `2 * n` for `2 ≤ n`. -/
theorem card_kozlovFacetIdx {n d : ℕ} (hn : 2 ≤ n) :
    Fintype.card (KozlovFacetIdx n d) = 2 * n := by
  rw [Fintype.card_congr (kozlovFacetIdxEquiv n d)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

/-- Linear functional for each of the `2 * n` irredundant inequalities of `conj-kozlov-hrep2`. -/
noncomputable def kozlovFacetLM {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (_hd2 : d ≤ n - 1) :
    KozlovFacetIdx n d → EuclideanSpace ℝ (Fin (n + d)) →ₗ[ℝ] ℝ
  | .first k => linCombCoord (1 / (n.choose (k.val + 1) : ℝ)) ⟨k.val, by omega⟩
      (-(1 / (n.choose (k.val + 2) : ℝ))) ⟨k.val + 1, by omega⟩
  | .second k => linCombCoord (1 / (n.choose (k.val + 2) : ℝ)) ⟨d + k.val + 1, by omega⟩
      (-(1 / (n.choose (k.val + 3) : ℝ))) ⟨d + k.val + 2, by omega⟩
  | .entry => linCombCoord 1 ⟨d, by omega⟩ 0 ⟨0, by omega⟩
  | .cap => linCombCoord (-1) ⟨n, by omega⟩ 0 ⟨0, by omega⟩
  | .last => linCombCoord 1 ⟨n + d - 1, by omega⟩ 0 ⟨0, by omega⟩

/-- Lower bound for each of the `2 * n` irredundant inequalities of `conj-kozlov-hrep2`. -/
noncomputable def kozlovFacetBound (n d : ℕ) : KozlovFacetIdx n d → ℝ
  | .first k => -kozlovOffset n d (k.val + 1)
  | .second _ => 0 | .entry => (n : ℝ) | .cap => -(n.choose (n - d + 1) : ℝ) | .last => 0

private lemma kozlovRankTwoHRepIrredundant_eq_indexed {n d : ℕ}
    (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1) :
    kozlovRankTwoHRepIrredundant n d =
      {x : EuclideanSpace ℝ (Fin (n + d)) |
        x ⟨0, by omega⟩ = n ∧
        ∀ i : KozlovFacetIdx n d, kozlovFacetBound n d i ≤ kozlovFacetLM hn hd1 hd2 i x} := by
  ext x; rw [mem_kozlovRankTwoHRepIrredundant_iff]; simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨hx0, hc1, hc2, hxd, hxn, hlast⟩
    refine ⟨hx0 (by omega), fun i ↦ ?_⟩
    cases i with
    | first k =>
      simp only [kozlovFacetBound, kozlovFacetLM, linCombCoord_apply]
      have h := hc1 k; ring_nf at h ⊢; linarith
    | second k =>
      simp only [kozlovFacetBound, kozlovFacetLM, linCombCoord_apply]
      have h := hc2 ⟨k.val + 1, by omega⟩ (by dsimp only; omega)
      rw [show (⟨d + (k.val + 1) + 1, by omega⟩ : Fin (n + d)) = ⟨d + k.val + 2, by omega⟩ from
          Fin.ext (by dsimp only; omega),
        show (⟨d + (k.val + 1), by omega⟩ : Fin (n + d)) = ⟨d + k.val + 1, by omega⟩ from
          Fin.ext (by dsimp only; omega)] at h
      ring_nf at h ⊢; linarith
    | entry =>
      simp only [kozlovFacetBound, kozlovFacetLM, linCombCoord_apply]; linarith [hxd (by omega)]
    | cap =>
      simp only [kozlovFacetBound, kozlovFacetLM, linCombCoord_apply]; linarith [hxn (by omega)]
    | last =>
      simp only [kozlovFacetBound, kozlovFacetLM, linCombCoord_apply]; linarith [hlast (by omega)]
  · rintro ⟨hx0, hall⟩
    refine ⟨fun _ ↦ hx0, fun j ↦ ?_, fun j hj ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · have h := hall (.first j)
      simp only [kozlovFacetBound, kozlovFacetLM, linCombCoord_apply] at h
      ring_nf at h ⊢; linarith
    · have h := hall (.second ⟨j.val - 1, by omega⟩)
      simp only [kozlovFacetBound, kozlovFacetLM, linCombCoord_apply] at h
      rw [show (⟨d + (j.val - 1) + 1, by omega⟩ : Fin (n + d)) = ⟨d + j.val, by omega⟩ from
          Fin.ext (by dsimp only; omega),
        show (⟨d + (j.val - 1) + 2, by omega⟩ : Fin (n + d)) = ⟨d + j.val + 1, by omega⟩ from
          Fin.ext (by dsimp only; omega),
        show j.val - 1 + 2 = j.val + 1 by omega, show j.val - 1 + 3 = j.val + 2 by omega] at h
      ring_nf at h ⊢; linarith
    · have h := hall .entry
      simp only [kozlovFacetBound, kozlovFacetLM, linCombCoord_apply] at h; linarith
    · have h := hall .cap
      simp only [kozlovFacetBound, kozlovFacetLM, linCombCoord_apply] at h; linarith
    · have h := hall .last
      simp only [kozlovFacetBound, kozlovFacetLM, linCombCoord_apply] at h; linarith

/-- Explicit point `y(α) + shift^d z(β)` in `rightAnglePolytope (kozlovVec n) ![0, d]`. -/
private noncomputable def kozlovParamPt {n d : ℕ} (α β : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin (n + d)) :=
  shiftLinearMap 0 (by omega : 0 + n ≤ n + d)
    (WithLp.toLp 2 fun k : Fin n ↦ (n.choose (k.val + 1) : ℝ) * α k) +
  shiftLinearMap d (by omega : d + n ≤ n + d)
    (WithLp.toLp 2 fun s : Fin n ↦ (n.choose (s.val + 1) : ℝ) * β s)

private lemma kozlovParamPt_apply {n d : ℕ} (α β : Fin n → ℝ) (j : Fin (n + d)) :
    kozlovParamPt (d := d) α β j =
      (if h1 : j.val < n then (n.choose (j.val + 1) : ℝ) * α ⟨j.val, h1⟩ else 0) +
      (if h2 : d ≤ j.val then (n.choose (j.val - d + 1) : ℝ) * β ⟨j.val - d, by omega⟩ else 0) :=
  rankTwo_add_apply (by omega) (by omega) _ _ j

private lemma kozlovParamPt_mem {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1)
    {α β : Fin n → ℝ}
    (hα0 : α ⟨0, by omega⟩ = 1) (hαm : ∀ j k : Fin n, j.val + 1 = k.val → α k ≤ α j)
    (hαn : 0 ≤ α ⟨n - 1, by omega⟩)
    (hβ0 : β ⟨0, by omega⟩ = 1) (hβm : ∀ j k : Fin n, j.val + 1 = k.val → β k ≤ β j)
    (hβn : 0 ≤ β ⟨n - 1, by omega⟩) :
    kozlovParamPt (d := d) α β ∈ kozlovRankTwoHRepIrredundant n d := by
  have hn1 : 1 ≤ n := by omega
  have hN : ∀ i : Fin 2, (![0, d] : Fin 2 → ℕ) i + n ≤ n + d := fun i ↦ by
    fin_cases i <;> simp; omega
  have hcp : ∀ k : Fin n, (n.choose (k.val + 1) : ℝ) ≠ 0 := fun k ↦
    (Nat.cast_pos.mpr (Nat.choose_pos k.isLt)).ne'
  have hmk : ∀ γ : Fin n → ℝ, γ ⟨0, by omega⟩ = 1 →
      (∀ j k : Fin n, j.val + 1 = k.val → γ k ≤ γ j) → 0 ≤ γ ⟨n - 1, by omega⟩ →
      (WithLp.toLp 2 fun k : Fin n ↦ (n.choose (k.val + 1) : ℝ) * γ k) ∈
        rightAngleSimplex (kozlovVec n) := fun γ h0 hm hnn ↦
    (mem_rightAngleSimplex_kozlovVec_iff hn1).mpr
      ⟨by change (n.choose 1 : ℝ) * γ ⟨0, _⟩ = n; rw [h0, Nat.choose_one_right, mul_one],
        fun j k hjk ↦ by
          change ((n.choose (k.val + 1) : ℝ) * γ k) / _ ≤ ((n.choose (j.val + 1) : ℝ) * γ j) / _
          rw [mul_div_cancel_left₀ _ (hcp k), mul_div_cancel_left₀ _ (hcp j)]; exact hm j k hjk,
        mul_nonneg (Nat.cast_nonneg _) hnn⟩
  have heq := rightAnglePolytope_kozlovVec_eq_hRep_and_irredundant hn hd1 hd2 hN
  rw [← heq.2, ← heq.1, mem_rightAnglePolytope_rankTwo_iff]
  exact ⟨_, hmk α hα0 hαm hαn, _, hmk β hβ0 hβm hβn, rfl⟩

/-- Exact slack formula for `kozlovParamPt α β` on every one of the `2 * n` irredundant
inequalities of `conj-kozlov-hrep2`. -/
private lemma kozlovParamPt_slack {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1)
    (α β : Fin n → ℝ) (hβ0 : β ⟨0, by omega⟩ = 1) (i : KozlovFacetIdx n d) :
    kozlovFacetLM hn hd1 hd2 i (kozlovParamPt (d := d) α β) - kozlovFacetBound n d i =
      match i with
      | .first k =>
        (α ⟨k.val, by omega⟩ - α ⟨k.val + 1, by omega⟩) +
        if k.val + 1 < d then 0
        else if k.val + 1 = d then 0
        else (1 - β ⟨k.val + 1 - d, by omega⟩) *
            ((n.choose (k.val + 1 - d + 1) : ℝ) / (n.choose (k.val + 2) : ℝ)) -
          (1 - β ⟨k.val - d, by omega⟩) *
            ((n.choose (k.val - d + 1) : ℝ) / (n.choose (k.val + 1) : ℝ))
      | .second k =>
        (β ⟨k.val + 1, by omega⟩ - β ⟨k.val + 2, by omega⟩) +
        (if h1 : d + k.val + 1 < n then
          α ⟨d + k.val + 1, h1⟩ * ((n.choose (d + k.val + 2) : ℝ) / (n.choose (k.val + 2) : ℝ))
        else 0) -
        (if h2 : d + k.val + 2 < n then
          α ⟨d + k.val + 2, h2⟩ * ((n.choose (d + k.val + 3) : ℝ) / (n.choose (k.val + 3) : ℝ))
        else 0)
      | .entry => (n.choose (d + 1) : ℝ) * α ⟨d, by omega⟩
      | .cap => (n.choose (n - d + 1) : ℝ) * (1 - β ⟨n - d, by omega⟩)
      | .last => β ⟨n - 1, by omega⟩ := by
  have hcp : ∀ m : ℕ, m ≤ n → (n.choose m : ℝ) ≠ 0 := fun m hm ↦
    (Nat.cast_pos.mpr (Nat.choose_pos hm)).ne'
  cases i with
  | first k =>
    simp only [kozlovFacetLM, kozlovFacetBound, linCombCoord_apply, kozlovParamPt_apply,
      kozlovOffset, dite_eq_left (by omega : k.val < n), dite_eq_left (by omega : k.val + 1 < n)]
    have hc1 := hcp (k.val + 1) (by omega); have hc2 := hcp (k.val + 2) (by omega)
    by_cases h1 : k.val + 1 < d
    · rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_left h1, ite_eq_left h1]
      field_simp [hc1, hc2]; ring
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : k.val + 1 = d
      · rw [dite_eq_right (by omega), dite_eq_left (by omega), ite_eq_left h2, ite_eq_left h2,
          show (⟨k.val + 1 - d, by omega⟩ : Fin n) = ⟨0, by omega⟩ from
            Fin.ext (by dsimp only; omega),
          hβ0, show k.val + 1 - d + 1 = 1 by omega, show d + 1 = k.val + 2 by omega]
        field_simp [hc1, hc2]; ring
      · rw [dite_eq_left (by omega), dite_eq_left (by omega), ite_eq_right h2, ite_eq_right h2,
          show k.val + 1 + 1 = k.val + 2 by omega,
          show (n.choose (k.val + 1 - d) : ℝ) = (n.choose (k.val - d + 1) : ℝ) by congr 2; omega]
        field_simp [hc1, hc2]; ring
  | second k =>
    simp only [kozlovFacetLM, kozlovFacetBound, linCombCoord_apply, kozlovParamPt_apply,
      dite_eq_left (by omega : d ≤ d + k.val + 1), dite_eq_left (by omega : d ≤ d + k.val + 2),
      sub_zero]
    have hidx1 : (⟨d + k.val + 1 - d, by omega⟩ : Fin n) = ⟨k.val + 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hidx2 : (⟨d + k.val + 2 - d, by omega⟩ : Fin n) = ⟨k.val + 2, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have h1a : d + k.val + 1 - d + 1 = k.val + 2 := by omega
    have h2a : d + k.val + 2 - d + 1 = k.val + 3 := by omega
    have hc1 := hcp (k.val + 2) (by omega); have hc2 := hcp (k.val + 3) (by omega)
    by_cases h2 : d + k.val + 2 < n
    · have h1 : d + k.val + 1 < n := by omega
      rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left h1, dite_eq_left h2,
        hidx1, hidx2, h1a, h2a]
      field_simp [hc1, hc2]; ring
    · by_cases h1 : d + k.val + 1 < n
      · rw [dite_eq_left h1, dite_eq_right h2, dite_eq_left h1, dite_eq_right h2,
          hidx1, hidx2, h1a, h2a]
        field_simp [hc1, hc2]; ring
      · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h1, dite_eq_right h2,
          hidx1, hidx2, h1a, h2a]
        field_simp [hc1, hc2]; ring
  | entry =>
    simp only [kozlovFacetLM, kozlovFacetBound, linCombCoord_apply, kozlovParamPt_apply,
      dite_eq_left (by omega : d < n), dite_eq_left (le_refl d), one_mul, zero_mul, add_zero]
    rw [show (⟨d - d, by omega⟩ : Fin n) = ⟨0, by omega⟩ from Fin.ext (by dsimp only; omega), hβ0,
      Nat.sub_self, zero_add, Nat.choose_one_right]; ring
  | cap =>
    simp only [kozlovFacetLM, kozlovFacetBound, linCombCoord_apply, kozlovParamPt_apply,
      dite_eq_right (lt_irrefl n), dite_eq_left (by omega : d ≤ n), zero_add, zero_mul, add_zero]
    ring
  | last =>
    simp only [kozlovFacetLM, kozlovFacetBound, linCombCoord_apply, kozlovParamPt_apply,
      dite_eq_right (by omega : ¬ (n + d - 1 < n)), dite_eq_left (by omega : d ≤ n + d - 1),
      zero_add, one_mul, zero_mul, add_zero, sub_zero]
    rw [show (⟨n + d - 1 - d, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ from
        Fin.ext (by dsimp only; omega),
      show n + d - 1 - d + 1 = n by omega, Nat.choose_self, Nat.cast_one, one_mul]

private lemma kozlovParamPt_first_extra_nonneg {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (_hd2 : d ≤ n - 1) (k : Fin (n - 1)) (hk1 : d ≤ k.val + 1) (hk2 : k.val + 1 ≠ d)
    {β : Fin n → ℝ} (hβle : β ⟨k.val + 1 - d, by omega⟩ ≤ β ⟨k.val - d, by omega⟩)
    (hβ1 : β ⟨k.val - d, by omega⟩ ≤ 1) :
    0 ≤ (1 - β ⟨k.val + 1 - d, by omega⟩) *
        ((n.choose (k.val + 1 - d + 1) : ℝ) / (n.choose (k.val + 2) : ℝ)) -
      (1 - β ⟨k.val - d, by omega⟩) *
        ((n.choose (k.val - d + 1) : ℝ) / (n.choose (k.val + 1) : ℝ)) ∧
    (β ⟨k.val - d, by omega⟩ < 1 →
      0 < (1 - β ⟨k.val + 1 - d, by omega⟩) *
          ((n.choose (k.val + 1 - d + 1) : ℝ) / (n.choose (k.val + 2) : ℝ)) -
        (1 - β ⟨k.val - d, by omega⟩) *
          ((n.choose (k.val - d + 1) : ℝ) / (n.choose (k.val + 1) : ℝ))) := by
  have hoff := kozlovOffset_pos (n := n) (d := d) (j := k.val + 1) hd1 hk1 (by omega)
  dsimp only [kozlovOffset] at hoff
  rw [ite_eq_right (by omega : ¬ (k.val + 1 < d)), ite_eq_right hk2,
    show k.val + 1 + 1 = k.val + 2 by omega,
    show (n.choose (k.val + 1 - d) : ℝ) = (n.choose (k.val - d + 1) : ℝ) by congr 2; omega] at hoff
  have hcb : (0 : ℝ) < (n.choose (k.val + 1 - d + 1) : ℝ) / (n.choose (k.val + 2) : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have h2 : (1 - β ⟨k.val - d, by omega⟩) *
      ((n.choose (k.val + 1 - d + 1) : ℝ) / (n.choose (k.val + 2) : ℝ)) ≤
      (1 - β ⟨k.val + 1 - d, by omega⟩) *
      ((n.choose (k.val + 1 - d + 1) : ℝ) / (n.choose (k.val + 2) : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) hcb.le
  exact ⟨by nlinarith, fun hlt ↦ by nlinarith⟩

private lemma kozlovParamPt_second_extra_nonneg {n d : ℕ} (hd1 : 1 ≤ d) (k : Fin (n - 2))
    {α : Fin n → ℝ} (hαm : ∀ j₁ j₂ : Fin n, j₁.val + 1 = j₂.val → α j₂ ≤ α j₁)
    (hαn : ∀ j : Fin n, 0 ≤ α j) :
    0 ≤ (if h1 : d + k.val + 1 < n then
        α ⟨d + k.val + 1, h1⟩ * ((n.choose (d + k.val + 2) : ℝ) / (n.choose (k.val + 2) : ℝ))
      else 0) -
      (if h2 : d + k.val + 2 < n then
        α ⟨d + k.val + 2, h2⟩ * ((n.choose (d + k.val + 3) : ℝ) / (n.choose (k.val + 3) : ℝ))
      else 0) ∧
    (∀ h1 : d + k.val + 1 < n, 0 < α ⟨d + k.val + 1, h1⟩ →
      (∀ h2 : d + k.val + 2 < n, 0 < α ⟨d + k.val + 2, h2⟩) →
      0 < (if h1' : d + k.val + 1 < n then
          α ⟨d + k.val + 1, h1'⟩ * ((n.choose (d + k.val + 2) : ℝ) / (n.choose (k.val + 2) : ℝ))
        else 0) -
        (if h2 : d + k.val + 2 < n then
          α ⟨d + k.val + 2, h2⟩ * ((n.choose (d + k.val + 3) : ℝ) / (n.choose (k.val + 3) : ℝ))
        else 0)) := by
  by_cases h2 : d + k.val + 2 < n
  · have h1 : d + k.val + 1 < n := by omega
    rw [dite_eq_left h1, dite_eq_left h2]
    have hr :=
      kozlovBinomRatio_strict_anti (n := n) (d := d) (j := k.val + 2) hd1 (by omega) (by omega)
    dsimp [kozlovBinomRatio] at hr
    have hr' : (n.choose (d + k.val + 3) : ℝ) / (n.choose (k.val + 3) : ℝ) <
        (n.choose (d + k.val + 2) : ℝ) / (n.choose (k.val + 2) : ℝ) := by
      simpa [Nat.add_assoc] using hr
    have hstep := hαm ⟨d + k.val + 1, h1⟩ ⟨d + k.val + 2, h2⟩ rfl
    have hnn := hαn ⟨d + k.val + 2, h2⟩
    have hc : (0 : ℝ) < (n.choose (d + k.val + 2) : ℝ) / (n.choose (k.val + 2) : ℝ) :=
      div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
        (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    exact ⟨by nlinarith, fun _ _ hp2 ↦ by have := hp2 h2; nlinarith⟩
  · rw [dite_eq_right h2, sub_zero]
    by_cases h1 : d + k.val + 1 < n
    · rw [dite_eq_left h1]
      have hc : (0 : ℝ) < (n.choose (d + k.val + 2) : ℝ) / (n.choose (k.val + 2) : ℝ) :=
        div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
          (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
      exact ⟨mul_nonneg (hαn _) hc.le, fun _ hp1 _ ↦ mul_pos hp1 hc⟩
    · rw [dite_eq_right h1]; exact ⟨le_rfl, fun h1' _ _ ↦ (h1 h1').elim⟩

private lemma kozlov_strict_interior {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1) :
    ∃ x ∈ kozlovRankTwoHRepIrredundant n d,
      ∀ i : KozlovFacetIdx n d, kozlovFacetBound n d i < kozlovFacetLM hn hd1 hd2 i x := by
  let α : Fin n → ℝ := fun k ↦ 1 - (k.val : ℝ) / ((n : ℝ) + 1)
  have hstep : ∀ j k : Fin n, j.val + 1 = k.val → α k < α j := fun j k hjk ↦ by
    dsimp [α]; rw [← hjk, Nat.cast_add, Nat.cast_one, sub_lt_sub_iff_left,
      div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; linarith
  have hpos : ∀ k : Fin n, 0 < α k := fun k ↦ by
    dsimp [α]; rw [sub_pos, div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have : (k.val : ℝ) < (n : ℝ) := by exact_mod_cast k.isLt
    linarith
  have hle1 : ∀ k : Fin n, α k ≤ 1 := fun k ↦ by
    dsimp [α]
    linarith [div_nonneg (Nat.cast_nonneg k.val) (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  have h0 : α ⟨0, by omega⟩ = 1 := by simp [α]
  refine ⟨kozlovParamPt (d := d) α α, kozlovParamPt_mem hn hd1 hd2 h0
    (fun j k h ↦ (hstep j k h).le) (hpos _).le h0 (fun j k h ↦ (hstep j k h).le) (hpos _).le,
    fun i ↦ ?_⟩
  rw [← sub_pos, kozlovParamPt_slack hn hd1 hd2 α α h0 i]
  cases i with
  | first k =>
    dsimp only
    have hd := sub_pos.mpr (hstep ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ rfl)
    split_ifs with h1 h2
    · linarith
    · linarith
    · linarith [(kozlovParamPt_first_extra_nonneg hn hd1 hd2 k (by omega) h2
        (hstep ⟨k.val - d, by omega⟩ ⟨k.val + 1 - d, by omega⟩ (by dsimp only; omega)).le
        (hle1 _)).1]
  | second k =>
    dsimp only
    linarith [sub_pos.mpr (hstep ⟨k.val + 1, by omega⟩ ⟨k.val + 2, by omega⟩ rfl),
      (kozlovParamPt_second_extra_nonneg hd1 k (fun j₁ j₂ h ↦ (hstep j₁ j₂ h).le)
        (fun j ↦ (hpos j).le)).1]
  | entry => exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (hpos _)
  | cap =>
    refine mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (sub_pos.mpr ?_)
    dsimp [α]; rw [sub_lt_self_iff]
    exact div_pos (by exact_mod_cast (by omega : 0 < n - d)) (by positivity)
  | last => exact hpos _

/-- Affine dimension of `rightAnglePolytope (kozlovVec n) ![0, d] (n + d) hN` is `n + d - 1`
(`conj-kozlov-hrep2`). -/
theorem affineDim_rightAnglePolytope_kozlovVec {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hd2 : d ≤ n - 1) (hN : ∀ i : Fin 2, (![0, d] : Fin 2 → ℕ) i + n ≤ n + d) :
    Convex.affineDim (rightAnglePolytope (kozlovVec n) ![0, d] (n + d) hN) = n + d - 1 := by
  have heq := rightAnglePolytope_kozlovVec_eq_hRep_and_irredundant hn hd1 hd2 hN
  rw [heq.1, heq.2]
  obtain ⟨x, hx, hstr⟩ := kozlov_strict_interior hn hd1 hd2
  exact affineDim_hRep_of_strict_interior (by omega) (n : ℝ) (kozlovFacetLM hn hd1 hd2)
    (kozlovFacetBound n d) (kozlovRankTwoHRepIrredundant n d)
    (kozlovRankTwoHRepIrredundant_eq_indexed hn hd1 hd2) hx hstr

private lemma exists_tight_kozlov {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1)
    (i₀ : KozlovFacetIdx n d) :
    ∃ x₀ ∈ kozlovRankTwoHRepIrredundant n d,
      kozlovFacetLM hn hd1 hd2 i₀ x₀ = kozlovFacetBound n d i₀ ∧
      ∀ i : KozlovFacetIdx n d, i ≠ i₀ →
        kozlovFacetBound n d i < kozlovFacetLM hn hd1 hd2 i x₀ := by
  let ε : ℝ := 1 / (2 * ((n : ℝ) + 2))
  have hε : 0 < ε := by positivity
  have hεn : (n : ℝ) * ε < 1 / 2 := by
    dsimp [ε]; rw [mul_one_div, div_lt_div_iff₀ (by positivity) two_pos]; linarith
  have hcum : ∀ (γ : ℕ → ℝ) (k : Fin n), (∀ t, 0 ≤ γ t ∧ γ t ≤ ε) →
      1 / 2 < 1 - ∑ t ∈ Finset.range k.val, γ t ∧ 1 - ∑ t ∈ Finset.range k.val, γ t ≤ 1 :=
    fun γ k hγ ↦ by
      have h1 : ∑ t ∈ Finset.range k.val, γ t ≤ (k.val : ℝ) * ε :=
        (Finset.sum_le_sum fun t _ ↦ (hγ t).2).trans_eq (by simp)
      have h2 : (k.val : ℝ) * ε ≤ (n : ℝ) * ε :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast k.isLt.le) hε.le
      exact ⟨by linarith,
        by linarith [Finset.sum_nonneg (s := Finset.range k.val) fun t _ ↦ (hγ t).1]⟩
  have hdone : ∀ (α β : Fin n → ℝ),
      α ⟨0, by omega⟩ = 1 → (∀ j k : Fin n, j.val + 1 = k.val → α k ≤ α j) →
      (∀ k : Fin n, 0 ≤ α k) →
      β ⟨0, by omega⟩ = 1 → (∀ j k : Fin n, j.val + 1 = k.val → β k ≤ β j) →
      (∀ s : Fin n, 0 ≤ β s) → (∀ s : Fin n, β s ≤ 1) →
      kozlovFacetLM hn hd1 hd2 i₀ (kozlovParamPt (d := d) α β) - kozlovFacetBound n d i₀ = 0 →
      (∀ k : Fin (n - 1), i₀ ≠ .first k →
        α ⟨k.val + 1, by omega⟩ < α ⟨k.val, by omega⟩ ∨
        (d ≤ k.val ∧ (β ⟨k.val - d, by omega⟩ < 1 ∨ (k.val = d ∧ β ⟨1, by omega⟩ < 1)))) →
      (∀ k : Fin (n - 2), i₀ ≠ .second k →
        β ⟨k.val + 2, by omega⟩ < β ⟨k.val + 1, by omega⟩ ∨
        (∃ h1 : d + k.val + 1 < n, 0 < α ⟨d + k.val + 1, h1⟩ ∧
          ∀ h2 : d + k.val + 2 < n, 0 < α ⟨d + k.val + 2, h2⟩)) →
      (i₀ ≠ .entry → 0 < α ⟨d, by omega⟩) →
      (i₀ ≠ .cap → β ⟨n - d, by omega⟩ < 1) →
      (i₀ ≠ .last → 0 < β ⟨n - 1, by omega⟩) →
      ∃ x₀ ∈ kozlovRankTwoHRepIrredundant n d,
        kozlovFacetLM hn hd1 hd2 i₀ x₀ = kozlovFacetBound n d i₀ ∧
        ∀ i ≠ i₀, kozlovFacetBound n d i < kozlovFacetLM hn hd1 hd2 i x₀ :=
    fun α β hα0 hαm hαn hβ0 hβm hβn hβ1 ht hf hs hen hca hla ↦ by
      refine ⟨kozlovParamPt (d := d) α β,
        kozlovParamPt_mem hn hd1 hd2 hα0 hαm (hαn _) hβ0 hβm (hβn _),
        sub_eq_zero.mp ht, fun i hi ↦ sub_pos.mp ?_⟩
      rw [kozlovParamPt_slack hn hd1 hd2 α β hβ0 i]
      cases i with
      | first k =>
        dsimp only
        have hαnn : 0 ≤ α ⟨k.val, by omega⟩ - α ⟨k.val + 1, by omega⟩ :=
          sub_nonneg.mpr (hαm ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ rfl)
        rcases hf k hi.symm with hlt | ⟨hkd, hβlt⟩
        · split_ifs with h1 h2
          · linarith
          · linarith
          · linarith [(kozlovParamPt_first_extra_nonneg hn hd1 hd2 k (by omega) h2
              (hβm ⟨k.val - d, by omega⟩ ⟨k.val + 1 - d, by omega⟩ (by dsimp only; omega))
              (hβ1 _)).1]
        · rw [ite_eq_right (by omega : ¬ (k.val + 1 < d)),
            ite_eq_right (by omega : ¬ (k.val + 1 = d))]
          rcases hβlt with hlt1 | ⟨hkdeq, hlt1⟩
          · linarith [(kozlovParamPt_first_extra_nonneg hn hd1 hd2 k (by omega) (by omega)
              (hβm ⟨k.val - d, by omega⟩ ⟨k.val + 1 - d, by omega⟩ (by dsimp only; omega))
              (hβ1 _)).2 hlt1]
          · rw [show (⟨k.val - d, by omega⟩ : Fin n) = ⟨0, by omega⟩ from
                Fin.ext (by dsimp only; omega),
              show (⟨k.val + 1 - d, by omega⟩ : Fin n) = ⟨1, by omega⟩ from
                Fin.ext (by dsimp only; omega),
              hβ0, sub_self, zero_mul, sub_zero]
            have hcp : 0 < (n.choose (k.val + 1 - d + 1) : ℝ) / (n.choose (k.val + 2) : ℝ) :=
              div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
                (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
            nlinarith
      | second k =>
        dsimp only
        have hβnn : 0 ≤ β ⟨k.val + 1, by omega⟩ - β ⟨k.val + 2, by omega⟩ :=
          sub_nonneg.mpr (hβm ⟨k.val + 1, by omega⟩ ⟨k.val + 2, by omega⟩ rfl)
        have hex := kozlovParamPt_second_extra_nonneg hd1 k hαm hαn
        rcases hs k hi.symm with hlt | ⟨h1, hp1, hp2⟩
        · linarith [hex.1]
        · linarith [hex.2 h1 hp1 hp2]
      | entry => exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (hen hi.symm)
      | cap =>
        exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (sub_pos.mpr (hca hi.symm))
      | last => exact hla hi.symm
  have hstep : ∀ (δ : ℕ → ℝ) (j k : Fin n), j.val + 1 = k.val →
      (1 - ∑ t ∈ Finset.range j.val, δ t) - (1 - ∑ t ∈ Finset.range k.val, δ t) = δ j.val :=
    fun δ j k hjk ↦ by rw [← hjk, Finset.sum_range_succ]; ring
  cases i₀ with
  | first k₀ =>
    let δα : ℕ → ℝ := fun t ↦ if t = k₀.val then 0 else ε
    let δβ : ℕ → ℝ := fun t ↦ if k₀.val + 1 > d ∧ t < k₀.val + 1 - d then 0 else ε
    let α : Fin n → ℝ := fun k ↦ 1 - ∑ t ∈ Finset.range k.val, δα t
    let β : Fin n → ℝ := fun s ↦ 1 - ∑ t ∈ Finset.range s.val, δβ t
    have hδα : ∀ t, 0 ≤ δα t ∧ δα t ≤ ε := fun t ↦ by
      dsimp [δα]; split_ifs <;> exact ⟨by linarith, by linarith⟩
    have hδβ : ∀ t, 0 ≤ δβ t ∧ δβ t ≤ ε := fun t ↦ by
      dsimp [δβ]; split_ifs <;> exact ⟨by linarith, by linarith⟩
    have hβ_one : ∀ s : Fin n, k₀.val + 1 > d → s.val ≤ k₀.val + 1 - d → β s = 1 :=
      fun s hgt hs ↦ by
        dsimp [β]; rw [Finset.sum_eq_zero fun t ht ↦ by
          have := Finset.mem_range.mp ht; dsimp [δβ]; rw [ite_eq_left ⟨hgt, by omega⟩], sub_zero]
    refine hdone α β (by simp [α]) (fun j k h ↦ by linarith [hstep δα j k h, (hδα j.val).1])
      (fun k ↦ by linarith [(hcum δα k hδα).1]) (by simp [β])
      (fun j k h ↦ by linarith [hstep δβ j k h, (hδβ j.val).1])
      (fun s ↦ by linarith [(hcum δβ s hδβ).1]) (fun s ↦ (hcum δβ s hδβ).2) ?_ ?_ ?_
      (fun _ ↦ by linarith [(hcum δα ⟨d, by omega⟩ hδα).1]) ?_
      (fun _ ↦ by linarith [(hcum δβ ⟨n - 1, by omega⟩ hδβ).1])
    · rw [kozlovParamPt_slack hn hd1 hd2 α β (by simp [β]) (.first k₀)]
      dsimp only; rw [hstep δα ⟨k₀.val, by omega⟩ ⟨k₀.val + 1, by omega⟩ rfl]
      dsimp only [δα]; rw [ite_eq_left rfl, zero_add]
      split_ifs with h1 h2
      · rfl
      · rfl
      · rw [hβ_one ⟨k₀.val + 1 - d, by omega⟩ (by omega) le_rfl,
          hβ_one ⟨k₀.val - d, by omega⟩ (by omega) (by dsimp only; omega)]; ring
    · intro k hk; left
      have : 0 < δα k.val := by
        dsimp [δα]; rw [ite_eq_right fun h ↦ hk (congrArg _ (Fin.ext h.symm))]; exact hε
      linarith [hstep δα ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ rfl]
    · intro k _
      by_cases hfl : k₀.val + 1 > d ∧ k.val + 1 < k₀.val + 1 - d
      · exact Or.inr ⟨by omega, by linarith [(hcum δα ⟨d + k.val + 1, by omega⟩ hδα).1],
          fun h2 ↦ by linarith [(hcum δα ⟨d + k.val + 2, h2⟩ hδα).1]⟩
      · left; have : 0 < δβ (k.val + 1) := by dsimp [δβ]; rw [ite_eq_right hfl]; exact hε
        linarith [hstep δβ ⟨k.val + 1, by omega⟩ ⟨k.val + 2, by omega⟩ rfl]
    · intro _; dsimp [β]; rw [sub_lt_self_iff]
      have hpos : 0 < δβ (n - d - 1) := by dsimp [δβ]; rw [ite_eq_right (by omega)]; exact hε
      linarith [Finset.single_le_sum (fun t _ ↦ (hδβ t).1)
        (Finset.mem_range.mpr (by omega : n - d - 1 < n - d))]
  | second k₀ =>
    let α : Fin n → ℝ := fun k ↦ if k.val < d + k₀.val + 1 then 1 - (k.val : ℝ) * ε else 0
    let δβ : ℕ → ℝ := fun t ↦ if t = k₀.val + 1 then 0 else ε
    let β : Fin n → ℝ := fun s ↦ 1 - ∑ t ∈ Finset.range s.val, δβ t
    have hδβ : ∀ t, 0 ≤ δβ t ∧ δβ t ≤ ε := fun t ↦ by
      dsimp [δβ]; split_ifs <;> exact ⟨by linarith, by linarith⟩
    have hα_pos : ∀ k : Fin n, k.val < d + k₀.val + 1 → 1 / 2 < α k := fun k hk ↦ by
      dsimp [α]; rw [ite_eq_left hk]
      have hk_le : (k.val : ℝ) ≤ n := by exact_mod_cast k.isLt.le
      linarith [mul_le_mul_of_nonneg_right hk_le hε.le]
    have hα_nn : ∀ k : Fin n, 0 ≤ α k := fun k ↦
      if hk : k.val < d + k₀.val + 1 then by linarith [hα_pos k hk]
      else by dsimp [α]; rw [ite_eq_right hk]
    have hβ_lt1 : ∀ s : Fin n, 1 ≤ s.val → β s < 1 := fun s hs ↦ by
      dsimp [β]; rw [sub_lt_self_iff]
      have h0 : δβ 0 = ε := by simp [δβ]
      linarith [Finset.single_le_sum (fun t _ ↦ (hδβ t).1)
        (Finset.mem_range.mpr (by omega : 0 < s.val))]
    refine hdone α β (by simp [α]) (fun j k hjk ↦ by
        dsimp [α]; by_cases hk : k.val < d + k₀.val + 1
        · rw [ite_eq_left hk, ite_eq_left (by omega : j.val < d + k₀.val + 1), ← hjk, Nat.cast_add,
            Nat.cast_one]; linarith
        · rw [ite_eq_right hk]; exact hα_nn j) hα_nn (by simp [β])
      (fun j k h ↦ by linarith [hstep δβ j k h, (hδβ j.val).1])
      (fun s ↦ by linarith [(hcum δβ s hδβ).1]) (fun s ↦ (hcum δβ s hδβ).2) ?_ ?_ ?_
      (fun _ ↦ by linarith [hα_pos ⟨d, by omega⟩ (by dsimp only; omega)])
      (fun _ ↦ hβ_lt1 ⟨n - d, by omega⟩ (by dsimp only; omega))
      (fun _ ↦ by linarith [(hcum δβ ⟨n - 1, by omega⟩ hδβ).1])
    · rw [kozlovParamPt_slack hn hd1 hd2 α β (by simp [β]) (.second k₀)]
      dsimp only; rw [hstep δβ ⟨k₀.val + 1, by omega⟩ ⟨k₀.val + 2, by omega⟩ rfl]
      dsimp only [δβ]; rw [ite_eq_left rfl]
      have ha1 : (if h1 : d + k₀.val + 1 < n then
          α ⟨d + k₀.val + 1, h1⟩ *
            ((n.choose (d + k₀.val + 2) : ℝ) / (n.choose (k₀.val + 2) : ℝ)) else 0) = 0 := by
        split_ifs with h1
        · dsimp [α]; rw [ite_eq_right (lt_irrefl _), zero_mul]
        · rfl
      have ha2 : (if h2 : d + k₀.val + 2 < n then
          α ⟨d + k₀.val + 2, h2⟩ *
            ((n.choose (d + k₀.val + 3) : ℝ) / (n.choose (k₀.val + 3) : ℝ)) else 0) = 0 := by
        split_ifs with h2
        · dsimp [α]; rw [ite_eq_right (by omega), zero_mul]
        · rfl
      rw [ha1, ha2]; ring
    · intro k _
      by_cases hk : k.val < d + k₀.val + 1
      · left; dsimp [α]; rw [ite_eq_left hk]
        by_cases hk1 : k.val + 1 < d + k₀.val + 1
        · rw [ite_eq_left hk1, Nat.cast_add, Nat.cast_one]; linarith
        · rw [ite_eq_right hk1]
          have hposk := hα_pos ⟨k.val, by omega⟩ hk
          dsimp [α] at hposk; rw [ite_eq_left hk] at hposk; linarith
      · exact Or.inr ⟨by omega, Or.inl (hβ_lt1 ⟨k.val - d, by omega⟩ (by dsimp only; omega))⟩
    · intro k hk; left
      have : 0 < δβ (k.val + 1) := by
        dsimp [δβ]; rw [ite_eq_right fun h ↦ hk (congrArg _ (Fin.ext (by omega)))]; exact hε
      linarith [hstep δβ ⟨k.val + 1, by omega⟩ ⟨k.val + 2, by omega⟩ rfl]
  | entry =>
    let α : Fin n → ℝ := fun k ↦ if k.val < d then 1 - (k.val : ℝ) * ε else 0
    let β : Fin n → ℝ := fun s ↦ 1 - (s.val : ℝ) * ε
    have hpos : ∀ s : Fin n, 1 / 2 < 1 - (s.val : ℝ) * ε := fun s ↦ by
      have hs_le : (s.val : ℝ) ≤ n := by exact_mod_cast s.isLt.le
      linarith [mul_le_mul_of_nonneg_right hs_le hε.le]
    have hβ_lt1 : ∀ s : Fin n, 1 ≤ s.val → β s < 1 := fun s hs ↦ by
      dsimp [β]; have : (0 : ℝ) < (s.val : ℝ) := by exact_mod_cast hs
      nlinarith
    refine hdone α β (by simp [α, show (0 : ℕ) < d by omega]) (fun j k hjk ↦ by
        dsimp [α]; split_ifs with hk hj
        · rw [← hjk, Nat.cast_add, Nat.cast_one]; linarith
        · omega
        · linarith [hpos j]
        · exact le_rfl)
      (fun k ↦ by
        dsimp [α]; split_ifs with hk
        · linarith [hpos k]
        · exact le_rfl)
      (by simp [β])
      (fun j k hjk ↦ by dsimp [β]; rw [← hjk, Nat.cast_add, Nat.cast_one]; linarith)
      (fun s ↦ by linarith [hpos s])
      (fun s ↦ by dsimp [β]; linarith [mul_nonneg (Nat.cast_nonneg s.val) hε.le])
      (by rw [kozlovParamPt_slack hn hd1 hd2 α β (by simp [β]) .entry]; dsimp [α]; simp)
      (fun k _ ↦ by
        by_cases hk : k.val < d
        · left; dsimp [α]; rw [ite_eq_left hk]
          by_cases hk1 : k.val + 1 < d
          · rw [ite_eq_left hk1, Nat.cast_add, Nat.cast_one]; linarith
          · rw [ite_eq_right hk1]; linarith [hpos ⟨k.val, by omega⟩]
        · refine Or.inr ⟨by omega, ?_⟩
          by_cases hkd : k.val = d
          · exact Or.inr ⟨hkd, hβ_lt1 ⟨1, by omega⟩ (by dsimp only; omega)⟩
          · exact Or.inl (hβ_lt1 ⟨k.val - d, by omega⟩ (by dsimp only; omega)))
      (fun k _ ↦ Or.inl (by dsimp [β]; push_cast; linarith))
      (fun h ↦ (h rfl).elim) (fun _ ↦ hβ_lt1 ⟨n - d, by omega⟩ (by dsimp only; omega))
      (fun _ ↦ by linarith [hpos ⟨n - 1, by omega⟩])
  | cap =>
    let α : Fin n → ℝ := fun k ↦ 1 - (k.val : ℝ) * ε
    let β : Fin n → ℝ := fun s ↦
      if s.val ≤ n - d then 1 else 1 - ((s.val - (n - d) : ℕ) : ℝ) * ε
    have hαp : ∀ k : Fin n, 1 / 2 < α k := fun k ↦ by
      dsimp [α]; have hk_le : (k.val : ℝ) ≤ n := by exact_mod_cast k.isLt.le
      linarith [mul_le_mul_of_nonneg_right hk_le hε.le]
    have hβp : ∀ s : Fin n, 1 / 2 < β s := fun s ↦ by
      dsimp [β]; split_ifs
      · norm_num
      · have hs_le : ((s.val - (n - d) : ℕ) : ℝ) ≤ n := by
          exact_mod_cast (by omega : s.val - (n - d) ≤ n)
        linarith [mul_le_mul_of_nonneg_right hs_le hε.le]
    refine hdone α β (by simp [α])
      (fun j k hjk ↦ by dsimp [α]; rw [← hjk, Nat.cast_add, Nat.cast_one]; linarith)
      (fun k ↦ by linarith [hαp k]) (by simp [β])
      (fun j k hjk ↦ by
        dsimp [β]; split_ifs with hk hj
        · exact le_rfl
        · omega
        · linarith [mul_nonneg (Nat.cast_nonneg (k.val - (n - d))) hε.le]
        · rw [show k.val - (n - d) = (j.val - (n - d)) + 1 by omega, Nat.cast_add, Nat.cast_one]
          linarith)
      (fun s ↦ by linarith [hβp s])
      (fun s ↦ by
        dsimp [β]; split_ifs
        · exact le_rfl
        · linarith [mul_nonneg (Nat.cast_nonneg (s.val - (n - d))) hε.le])
      (by rw [kozlovParamPt_slack hn hd1 hd2 α β (by simp [β]) .cap]; dsimp [β]; simp)
      (fun k _ ↦ Or.inl (by dsimp [α]; rw [Nat.cast_add, Nat.cast_one]; linarith))
      (fun k _ ↦ by
        by_cases h1 : d + k.val + 1 < n
        · exact Or.inr ⟨h1, by linarith [hαp ⟨d + k.val + 1, h1⟩],
            fun h2 ↦ by linarith [hαp ⟨d + k.val + 2, h2⟩]⟩
        · left; dsimp [β]
          by_cases heq : k.val + 1 = n - d
          · rw [ite_eq_left (by omega : k.val + 1 ≤ n - d),
              ite_eq_right (by omega : ¬ (k.val + 2 ≤ n - d)),
              show k.val + 2 - (n - d) = 1 by omega, Nat.cast_one, one_mul]; linarith
          · rw [ite_eq_right (by omega : ¬ (k.val + 1 ≤ n - d)),
              ite_eq_right (by omega : ¬ (k.val + 2 ≤ n - d)),
              show k.val + 2 - (n - d) = (k.val + 1 - (n - d)) + 1 by omega,
              Nat.cast_add, Nat.cast_one]; linarith)
      (fun _ ↦ by linarith [hαp ⟨d, by omega⟩]) (fun h ↦ (h rfl).elim)
      (fun _ ↦ by linarith [hβp ⟨n - 1, by omega⟩])
  | last =>
    let α : Fin n → ℝ := fun k ↦ 1 - (k.val : ℝ) * ε
    let β : Fin n → ℝ := fun s ↦ 1 - (s.val : ℝ) / ((n - 1 : ℕ) : ℝ)
    have hnm1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hαp : ∀ k : Fin n, 1 / 2 < α k := fun k ↦ by
      dsimp [α]; have hk_le : (k.val : ℝ) ≤ n := by exact_mod_cast k.isLt.le
      linarith [mul_le_mul_of_nonneg_right hk_le hε.le]
    have hβ_lt : ∀ j k : Fin n, j.val + 1 = k.val → β k < β j := fun j k hjk ↦ by
      dsimp [β]; rw [← hjk, Nat.cast_add, Nat.cast_one, sub_lt_sub_iff_left,
        div_lt_div_iff_of_pos_right hnm1]; linarith
    refine hdone α β (by simp [α])
      (fun j k hjk ↦ by dsimp [α]; rw [← hjk, Nat.cast_add, Nat.cast_one]; linarith)
      (fun k ↦ by linarith [hαp k]) (by simp [β]) (fun j k h ↦ (hβ_lt j k h).le)
      (fun s ↦ by
        dsimp [β]; rw [sub_nonneg, div_le_one hnm1]; exact_mod_cast (by omega : s.val ≤ n - 1))
      (fun s ↦ by dsimp [β]; linarith [div_nonneg (Nat.cast_nonneg s.val) hnm1.le])
      (by rw [kozlovParamPt_slack hn hd1 hd2 α β (by simp [β]) .last]; dsimp [β]
          rw [div_self hnm1.ne', sub_self])
      (fun k _ ↦ Or.inl (by dsimp [α]; rw [Nat.cast_add, Nat.cast_one]; linarith))
      (fun k _ ↦ Or.inl (hβ_lt ⟨k.val + 1, by omega⟩ ⟨k.val + 2, by omega⟩ rfl))
      (fun _ ↦ by linarith [hαp ⟨d, by omega⟩])
      (fun _ ↦ by
        dsimp [β]; rw [sub_lt_self_iff]
        exact div_pos (by exact_mod_cast (by omega : 0 < n - d)) hnm1)
      (fun h ↦ (h rfl).elim)

/-- **Every one of the `2 * n` irredundant inequalities of `conj-kozlov-hrep2` defines a facet
(`Convex.IsFacet`)** of `kozlovRankTwoHRepIrredundant n d`. -/
theorem isFacet_kozlovRankTwoHRepIrredundant {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hd2 : d ≤ n - 1) (i₀ : KozlovFacetIdx n d) :
    Convex.IsFacet (kozlovRankTwoHRepIrredundant n d)
      {x ∈ kozlovRankTwoHRepIrredundant n d |
        kozlovFacetLM hn hd1 hd2 i₀ x = kozlovFacetBound n d i₀} := by
  obtain ⟨x₀, hx₀, htight, hstrict⟩ := exists_tight_kozlov hn hd1 hd2 i₀
  obtain ⟨x₁, hx₁, hstr₁⟩ := kozlov_strict_interior hn hd1 hd2
  exact (affineDim_and_isFacet_hRep (by omega) (n : ℝ) (kozlovFacetLM hn hd1 hd2)
    (kozlovFacetBound n d) (kozlovRankTwoHRepIrredundant n d)
    (kozlovRankTwoHRepIrredundant_eq_indexed hn hd1 hd2) i₀ hx₀ htight hstrict
    hx₁ (hstr₁ i₀)).2

/-- Distinct indices in `KozlovFacetIdx n d` determine distinct facets of
`kozlovRankTwoHRepIrredundant n d` (giving `2 * n` distinct facets together with
`card_kozlovFacetIdx`). -/
theorem kozlovFacet_injective {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1) :
    Function.Injective fun i : KozlovFacetIdx n d ↦
      {x ∈ kozlovRankTwoHRepIrredundant n d |
        kozlovFacetLM hn hd1 hd2 i x = kozlovFacetBound n d i} := by
  intro i₁ i₂ heq
  dsimp only at heq
  by_contra hne
  obtain ⟨x₀, hx₀, htight, hstrict⟩ := exists_tight_kozlov hn hd1 hd2 i₁
  have hx₂ : x₀ ∈ {x ∈ kozlovRankTwoHRepIrredundant n d |
      kozlovFacetLM hn hd1 hd2 i₂ x = kozlovFacetBound n d i₂} := heq.subset ⟨hx₀, htight⟩
  exact (hstrict i₂ (Ne.symm hne)).ne hx₂.2.symm

end KozlovRankTwo

/-! ### 2. Worked Kozlov Example (`ex-kozlov-facets`, `n = 5, d = 2`) -/

section KozlovFiveTwoExample

private lemma kozlov52_vals :
    (Nat.choose 5 1 : ℝ) = 5 ∧ (Nat.choose 5 2 : ℝ) = 10 ∧ (Nat.choose 5 3 : ℝ) = 10 ∧
    (Nat.choose 5 4 : ℝ) = 5 ∧ (Nat.choose 5 5 : ℝ) = 1 ∧
    kozlovOffset 5 2 1 = 0 ∧ kozlovOffset 5 2 2 = 1 / 2 ∧
    kozlovOffset 5 2 3 = 3 / 2 ∧ kozlovOffset 5 2 4 = 8 := by
  have h1 : Nat.choose 5 1 = 5 := by decide
  have h2 : Nat.choose 5 2 = 10 := by decide
  have h3 : Nat.choose 5 3 = 10 := by decide
  simp [kozlovOffset, h1, h2, h3]
  norm_num

/-- Exact integer-cleared H-representation of `rightAnglePolytope (kozlovVec 5) ![0, 2] 7 _`
(`ex-kozlov-facets`, `x 0 = 5` and all 10 inequalities). -/
theorem mem_rightAnglePolytope_kozlovVec_five_two_iff {x : EuclideanSpace ℝ (Fin 7)} :
    x ∈ rightAnglePolytope (kozlovVec 5) ![0, 2] 7 rankTwo_hN_five_two ↔
      x 0 = 5 ∧
      x 1 ≤ 10 ∧ x 1 - x 2 ≥ -5 ∧ x 2 ≥ 5 ∧
      x 2 - 2 * x 3 ≥ -15 ∧ x 3 - 5 * x 4 ≥ -40 ∧ x 3 - x 4 ≥ 0 ∧
      x 4 - 2 * x 5 ≥ 0 ∧ x 5 - 5 * x 6 ≥ 0 ∧ x 5 ≤ 5 ∧ x 6 ≥ 0 := by
  have heq := rightAnglePolytope_kozlovVec_eq_hRep_and_irredundant
    (n := 5) (d := 2) (by omega) (by omega) (by omega) rankTwo_hN_five_two
  rw [heq.1, heq.2, kozlovRankTwoHRepIrredundant_eq_indexed (by omega) (by omega) (by omega)]
  simp only [mem_ofPred_eq]
  rcases kozlov52_vals with ⟨hc1, hc2, hc3, hc4, hc5, ho1, ho2, ho3, ho4⟩
  constructor
  · rintro ⟨hx0, hall⟩
    have h0 : x 0 = 5 := by simpa using hx0
    have h1 := hall (.first 0); have h2 := hall (.first 1)
    have h3 := hall (.first 2); have h4 := hall (.first 3)
    have h5 := hall (.second 0); have h6 := hall (.second 1); have h7 := hall (.second 2)
    have h8 := hall .entry; have h9 := hall .cap; have h10 := hall .last
    change -kozlovOffset 5 2 1 ≤
      1 / (Nat.choose 5 1 : ℝ) * x 0 + -(1 / (Nat.choose 5 2 : ℝ)) * x 1 at h1
    change -kozlovOffset 5 2 2 ≤
      1 / (Nat.choose 5 2 : ℝ) * x 1 + -(1 / (Nat.choose 5 3 : ℝ)) * x 2 at h2
    change -kozlovOffset 5 2 3 ≤
      1 / (Nat.choose 5 3 : ℝ) * x 2 + -(1 / (Nat.choose 5 4 : ℝ)) * x 3 at h3
    change -kozlovOffset 5 2 4 ≤
      1 / (Nat.choose 5 4 : ℝ) * x 3 + -(1 / (Nat.choose 5 5 : ℝ)) * x 4 at h4
    change 0 ≤ 1 / (Nat.choose 5 2 : ℝ) * x 3 + -(1 / (Nat.choose 5 3 : ℝ)) * x 4 at h5
    change 0 ≤ 1 / (Nat.choose 5 3 : ℝ) * x 4 + -(1 / (Nat.choose 5 4 : ℝ)) * x 5 at h6
    change 0 ≤ 1 / (Nat.choose 5 4 : ℝ) * x 5 + -(1 / (Nat.choose 5 5 : ℝ)) * x 6 at h7
    change (5 : ℝ) ≤ 1 * x 2 + 0 * x 0 at h8
    change -(Nat.choose 5 4 : ℝ) ≤ -1 * x 5 + 0 * x 0 at h9
    change 0 ≤ 1 * x 6 + 0 * x 0 at h10
    rw [hc1, hc2, ho1] at h1; rw [hc2, hc3, ho2] at h2
    rw [hc3, hc4, ho3] at h3; rw [hc4, hc5, ho4] at h4
    rw [hc2, hc3] at h5; rw [hc3, hc4] at h6; rw [hc4, hc5] at h7; rw [hc4] at h9
    exact ⟨h0, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    refine ⟨by simpa using h0, fun i ↦ ?_⟩
    cases i with
    | first k =>
      fin_cases k
      · change -kozlovOffset 5 2 1 ≤
          1 / (Nat.choose 5 1 : ℝ) * x 0 + -(1 / (Nat.choose 5 2 : ℝ)) * x 1
        rw [hc1, hc2, ho1]; linarith
      · change -kozlovOffset 5 2 2 ≤
          1 / (Nat.choose 5 2 : ℝ) * x 1 + -(1 / (Nat.choose 5 3 : ℝ)) * x 2
        rw [hc2, hc3, ho2]; linarith
      · change -kozlovOffset 5 2 3 ≤
          1 / (Nat.choose 5 3 : ℝ) * x 2 + -(1 / (Nat.choose 5 4 : ℝ)) * x 3
        rw [hc3, hc4, ho3]; linarith
      · change -kozlovOffset 5 2 4 ≤
          1 / (Nat.choose 5 4 : ℝ) * x 3 + -(1 / (Nat.choose 5 5 : ℝ)) * x 4
        rw [hc4, hc5, ho4]; linarith
    | second k =>
      fin_cases k
      · change 0 ≤ 1 / (Nat.choose 5 2 : ℝ) * x 3 + -(1 / (Nat.choose 5 3 : ℝ)) * x 4
        rw [hc2, hc3]; linarith
      · change 0 ≤ 1 / (Nat.choose 5 3 : ℝ) * x 4 + -(1 / (Nat.choose 5 4 : ℝ)) * x 5
        rw [hc3, hc4]; linarith
      · change 0 ≤ 1 / (Nat.choose 5 4 : ℝ) * x 5 + -(1 / (Nat.choose 5 5 : ℝ)) * x 6
        rw [hc4, hc5]; linarith
    | entry => change (5 : ℝ) ≤ 1 * x 2 + 0 * x 0; linarith
    | cap => change -(Nat.choose 5 4 : ℝ) ≤ -1 * x 5 + 0 * x 0; rw [hc4]; linarith
    | last => change 0 ≤ 1 * x 6 + 0 * x 0; linarith

/-- Dimension `6` and exact `Convex.IsFacet` status of all 10 integer-cleared inequalities of
`ex-kozlov-facets` (`n = 5, d = 2`). -/
theorem isFacet_rightAnglePolytope_kozlovVec_five_two :
    let P := rightAnglePolytope (kozlovVec 5) ![0, 2] 7 rankTwo_hN_five_two
    Convex.affineDim P = 6 ∧
    Convex.IsFacet P {x ∈ P | x 1 = 10} ∧ Convex.IsFacet P {x ∈ P | x 1 - x 2 = -5} ∧
    Convex.IsFacet P {x ∈ P | x 2 = 5} ∧ Convex.IsFacet P {x ∈ P | x 2 - 2 * x 3 = -15} ∧
    Convex.IsFacet P {x ∈ P | x 3 - 5 * x 4 = -40} ∧ Convex.IsFacet P {x ∈ P | x 3 - x 4 = 0} ∧
    Convex.IsFacet P {x ∈ P | x 4 - 2 * x 5 = 0} ∧ Convex.IsFacet P {x ∈ P | x 5 - 5 * x 6 = 0} ∧
    Convex.IsFacet P {x ∈ P | x 5 = 5} ∧ Convex.IsFacet P {x ∈ P | x 6 = 0} := by
  intro P
  have heq := rightAnglePolytope_kozlovVec_eq_hRep_and_irredundant
    (n := 5) (d := 2) (by omega) (by omega) (by omega) rankTwo_hN_five_two
  have hP : P = kozlovRankTwoHRepIrredundant 5 2 := heq.1.trans heq.2
  rcases kozlov52_vals with ⟨hc1, hc2, hc3, hc4, hc5, ho1, ho2, ho3, ho4⟩
  have hrew : ∀ (i₀ : KozlovFacetIdx 5 2) (q : EuclideanSpace ℝ (Fin 7) → Prop),
      (∀ x ∈ P, (kozlovFacetLM (n := 5) (d := 2) (by omega) (by omega) (by omega) i₀ x =
        kozlovFacetBound 5 2 i₀ ↔ q x)) → Convex.IsFacet P {x ∈ P | q x} := fun i₀ q hq ↦ by
    rw [show {x ∈ P | q x} = {x ∈ kozlovRankTwoHRepIrredundant 5 2 |
        kozlovFacetLM (n := 5) (d := 2) (by omega) (by omega) (by omega) i₀ x =
        kozlovFacetBound 5 2 i₀} by
      ext x; simp only [mem_ofPred_eq, hP]; exact and_congr_right fun hx ↦ (hq x (hP ▸ hx)).symm,
      hP]
    exact isFacet_kozlovRankTwoHRepIrredundant (n := 5) (d := 2)
      (by omega) (by omega) (by omega) i₀
  refine ⟨affineDim_rightAnglePolytope_kozlovVec (by omega) (by omega) (by omega)
      rankTwo_hN_five_two,
    hrew (.first 0) _ fun x hx ↦ by
      have h0 := (mem_rightAnglePolytope_kozlovVec_five_two_iff.mp hx).1
      change 1 / (Nat.choose 5 1 : ℝ) * x 0 + -(1 / (Nat.choose 5 2 : ℝ)) * x 1 =
        -kozlovOffset 5 2 1 ↔ x 1 = 10
      rw [hc1, hc2, ho1]; constructor <;> intro h <;> linarith,
    hrew (.first 1) _ fun x _ ↦ by
      change 1 / (Nat.choose 5 2 : ℝ) * x 1 + -(1 / (Nat.choose 5 3 : ℝ)) * x 2 =
        -kozlovOffset 5 2 2 ↔ x 1 - x 2 = -5
      rw [hc2, hc3, ho2]; constructor <;> intro h <;> linarith,
    hrew .entry _ fun x _ ↦ by
      change 1 * x 2 + 0 * x 0 = 5 ↔ x 2 = 5; constructor <;> intro h <;> linarith,
    hrew (.first 2) _ fun x _ ↦ by
      change 1 / (Nat.choose 5 3 : ℝ) * x 2 + -(1 / (Nat.choose 5 4 : ℝ)) * x 3 =
        -kozlovOffset 5 2 3 ↔ x 2 - 2 * x 3 = -15
      rw [hc3, hc4, ho3]; constructor <;> intro h <;> linarith,
    hrew (.first 3) _ fun x _ ↦ by
      change 1 / (Nat.choose 5 4 : ℝ) * x 3 + -(1 / (Nat.choose 5 5 : ℝ)) * x 4 =
        -kozlovOffset 5 2 4 ↔ x 3 - 5 * x 4 = -40
      rw [hc4, hc5, ho4]; constructor <;> intro h <;> linarith,
    hrew (.second 0) _ fun x _ ↦ by
      change 1 / (Nat.choose 5 2 : ℝ) * x 3 + -(1 / (Nat.choose 5 3 : ℝ)) * x 4 = 0 ↔
        x 3 - x 4 = 0
      rw [hc2, hc3]; constructor <;> intro h <;> linarith,
    hrew (.second 1) _ fun x _ ↦ by
      change 1 / (Nat.choose 5 3 : ℝ) * x 4 + -(1 / (Nat.choose 5 4 : ℝ)) * x 5 = 0 ↔
        x 4 - 2 * x 5 = 0
      rw [hc3, hc4]; constructor <;> intro h <;> linarith,
    hrew (.second 2) _ fun x _ ↦ by
      change 1 / (Nat.choose 5 4 : ℝ) * x 5 + -(1 / (Nat.choose 5 5 : ℝ)) * x 6 = 0 ↔
        x 5 - 5 * x 6 = 0
      rw [hc4, hc5]; constructor <;> intro h <;> linarith,
    hrew .cap _ fun x _ ↦ by
      change -1 * x 5 + 0 * x 0 = -(Nat.choose 5 4 : ℝ) ↔ x 5 = 5
      rw [hc4]; constructor <;> intro h <;> linarith,
    hrew .last _ fun x _ ↦ by
      change 1 * x 6 + 0 * x 0 = 0 ↔ x 6 = 0; constructor <;> intro h <;> linarith⟩

end KozlovFiveTwoExample

end Papers.arxiv_2609_23605
