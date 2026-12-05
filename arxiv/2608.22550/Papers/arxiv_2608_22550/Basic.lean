module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Snellman, "On the directions occurring
   in lattice-line coverings of the integer plane", arXiv:2608.22550,
   https://arxiv.org/abs/2608.22550. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22550.Defs
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Data.Rat.Denumerable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Irrational Slopes, Lattice-Line Uniqueness, and Rigidity/Coset Lemmas

This module formalizes the introductory remarks, lattice-line characterization, and structural
rigidity/coset lemmas of *On the directions occurring in lattice-line coverings of the integer
plane* (`arXiv:2608.22550`), building on `Papers.arxiv-2608.22550.Defs` under standard Lean
axioms.

## Main declarations

- `irrational_line_inter_singleton`, `irrational_lines_covering_disjoint`,
  `exists_dense_irrational_slopes`: triviality without the lattice-line restriction
  (`rem:hypothesis`, `eq:irrational-line`).
- `exists_latticeLine_of_two_points`, `latticeLine_unique_of_lineSet_eq`,
  `latticeLine_unique_of_realLineSet_eq`: existence and up-to-sign uniqueness of lattice-line
  representations (`def:lline`).
- `everywhere_disjoint_sameDirection`: triviality of everywhere-disjoint coverings
  (`lem:everywhere-disjoint-trivial`).
- `singleDirectionFamily`, `isValidCoveringFamily_singleDirection`,
  `realizedDirections_singleDirection`, `singleDirectionFamily_pairwise_disjoint`: single-direction
  partition (`ex:single-direction`, `eq:single-direction-partition`).
- `rigidity_iff`, `unimodular_not_both_in_validFamily`: the Rigidity lemma (`lem:rigidity`,
  `eq:rigidity-conclusion`).
- `coset_union_latticeLines`, `coset_single_level_param`, `coset_gcd_one_q_zero_counterexample`:
  the Coset lemma (`lem:coset`, `eq:coset-conclusion`, `eq:coset-single-level`).

## Source correspondence

- `rem:hypothesis`, `eq:irrational-line`: `irrational_line_inter_singleton`,
  `irrational_lines_covering_disjoint`, `exists_dense_irrational_slopes`.
- `def:lline`: `exists_latticeLine_of_two_points`, `latticeLine_unique_of_lineSet_eq`,
  `latticeLine_unique_of_realLineSet_eq`.
- `lem:everywhere-disjoint-trivial`: `everywhere_disjoint_sameDirection`.
- `ex:single-direction`, `eq:single-direction-partition`: `singleDirectionFamily`,
  `isValidCoveringFamily_singleDirection`, `realizedDirections_singleDirection`,
  `singleDirectionFamily_pairwise_disjoint`.
- `lem:rigidity`, `eq:Delta-def`, `eq:rigidity-conclusion`: `rigidity_iff`,
  `unimodular_not_both_in_validFamily`.
- `lem:coset`, `eq:c0-def`, `eq:coset-conclusion`, `eq:coset-single-level`:
  `coset_union_latticeLines`, `coset_single_level_param`, `coset_gcd_one_q_zero_counterexample`.

## Formalization Notes

- In `arXiv:2608.22550`, proof of `lem:coset` (`L303-304`), the prose asserts that
  `gcd(p, q) = 1` implies `p, q ≠ 0`. This fails for `(±1, 0)` and `(0, ±1)` (witnessed by
  `coset_gcd_one_q_zero_counterexample`), though `coset_union_latticeLines` and
  `coset_single_level_param` themselves remain true unconditionally via `Int.ModEq`.
-/

public section

namespace Papers.arxiv_2608_22550

open Function

/-! ### Irrational-slope coverings (`rem:hypothesis`) -/

/-- A line through a lattice point with irrational slope meets `ℤ × ℤ` in at most that single
point (`eq:irrational-line` in `rem:hypothesis`). -/
theorem irrational_line_inter_singleton (z₀ : ℤ × ℤ) {α : ℝ} (hα : Irrational α) :
    {z : ℤ × ℤ | ∃ t : ℝ, (z.1 : ℝ) = z₀.1 + t ∧ (z.2 : ℝ) = z₀.2 + α * t} = {z₀} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, hx, hy⟩
    by_cases ht : t = 0
    · subst ht
      have hx' : z.1 = z₀.1 := by exact_mod_cast (by linarith : (z.1 : ℝ) = (z₀.1 : ℝ))
      have hy' : z.2 = z₀.2 := by exact_mod_cast (by linarith : (z.2 : ℝ) = (z₀.2 : ℝ))
      ext <;> assumption
    · exfalso
      have ht_int : t = ((z.1 - z₀.1 : ℤ) : ℝ) := by push_cast; linarith
      have hy_int : α * t = ((z.2 - z₀.2 : ℤ) : ℝ) := by push_cast; linarith
      have hrat : α = ((z.2 - z₀.2 : ℤ) : ℝ) / ((z.1 - z₀.1 : ℤ) : ℝ) := by
        rw [← ht_int, ← hy_int, mul_div_cancel_right₀ _ ht]
      exact hα ⟨((z.2 - z₀.2 : ℤ) : ℚ) / ((z.1 - z₀.1 : ℤ) : ℚ), by
        push_cast; simpa using hrat.symm⟩
  · rintro rfl
    exact ⟨0, by simp, by simp⟩

/-- Choosing a line of irrational slope `α z` through each `z ∈ ℤ × ℤ` covers `ℤ × ℤ` while
keeping distinct lines disjoint on `ℤ × ℤ` (`rem:hypothesis`). -/
theorem irrational_lines_covering_disjoint {α : ℤ × ℤ → ℝ} (hα : ∀ z, Irrational (α z)) :
    (∀ w : ℤ × ℤ, ∃ z : ℤ × ℤ,
      w ∈ {u : ℤ × ℤ | ∃ t : ℝ, (u.1 : ℝ) = z.1 + t ∧ (u.2 : ℝ) = z.2 + α z * t}) ∧
    Pairwise (Disjoint on fun z : ℤ × ℤ ↦
      {u : ℤ × ℤ | ∃ t : ℝ, (u.1 : ℝ) = z.1 + t ∧ (u.2 : ℝ) = z.2 + α z * t}) := by
  refine ⟨fun w ↦ ⟨w, 0, by simp⟩, fun z₁ z₂ hne ↦ ?_⟩
  rw [Function.onFun, irrational_line_inter_singleton z₁ (hα z₁),
    irrational_line_inter_singleton z₂ (hα z₂)]
  exact Set.disjoint_singleton.mpr hne

/-- There exists an assignment `α : ℤ × ℤ → ℝ` of irrational slopes whose induced directions
`Real.arctan (α z)` form a dense subset of `AddCircle Real.pi` (`rem:hypothesis`). -/
theorem exists_dense_irrational_slopes :
    ∃ α : ℤ × ℤ → ℝ, (∀ z, Irrational (α z)) ∧
      Dense (Set.range fun z : ℤ × ℤ ↦ ((Real.arctan (α z) : ℝ) : AddCircle Real.pi)) := by
  let e : ℤ × ℤ ≃ ℚ := Denumerable.equiv₂ (ℤ × ℤ) ℚ
  let α : ℤ × ℤ → ℝ := fun z ↦ ((e z : ℚ) : ℝ) + √2
  refine ⟨α, fun z ↦ irrational_sqrt_two.ratCast_add (e z), ?_⟩
  rw [Metric.dense_iff]
  intro x ε hε
  have hpi : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  have hcoe : ((↑) : ℝ → AddCircle Real.pi) '' Set.Ico 0 Real.pi = Set.univ := by
    simpa using AddCircle.coe_image_Ico_eq Real.pi (0 : ℝ)
  have hx : x ∈ ((↑) : ℝ → AddCircle Real.pi) '' Set.Ico 0 Real.pi := by
    rw [hcoe]; exact Set.mem_univ x
  rcases hx with ⟨t, ht, rfl⟩
  have ht' : ∃ t' : ℝ, t' ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      dist (t' : AddCircle Real.pi) (t : AddCircle Real.pi) < ε / 2 := by
    rcases lt_trichotomy t (Real.pi / 2) with hlt | heq | hgt
    · exact ⟨t, ⟨by linarith [ht.1, Real.pi_pos], hlt⟩, by simpa using half_pos hε⟩
    · refine ⟨Real.pi / 2 - min (ε / 3) (Real.pi / 4), ⟨?_, ?_⟩, ?_⟩
      · have hle : min (ε / 3) (Real.pi / 4) ≤ Real.pi / 4 := min_le_right _ _
        linarith [Real.pi_pos]
      · have hpos : 0 < min (ε / 3) (Real.pi / 4) :=
          lt_min (div_pos hε (by norm_num)) (by positivity [Real.pi_pos])
        linarith
      · have hlt_half : min (ε / 3) (Real.pi / 4) < ε / 2 := by
          have hle : min (ε / 3) (Real.pi / 4) ≤ ε / 3 := min_le_left _ _
          linarith
        have hpos : 0 ≤ min (ε / 3) (Real.pi / 4) :=
          le_min (div_nonneg hε.le (by norm_num)) (by positivity [Real.pi_pos])
        have hnorm := QuotientAddGroup.norm_mk_le_norm
          (S := AddSubgroup.zmultiples Real.pi) (m := -min (ε / 3) (Real.pi / 4))
        have hle_norm :
            dist ((Real.pi / 2 - min (ε / 3) (Real.pi / 4) : ℝ) : AddCircle Real.pi)
              ((Real.pi / 2 : ℝ) : AddCircle Real.pi) ≤ min (ε / 3) (Real.pi / 4) := by
          rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
          have hsub : Real.pi / 2 - min (ε / 3) (Real.pi / 4) - Real.pi / 2 =
              -min (ε / 3) (Real.pi / 4) := by ring
          rw [hsub]
          simpa [Real.norm_eq_abs, abs_neg, abs_of_nonneg hpos] using hnorm
        rw [heq]
        exact lt_of_le_of_lt hle_norm hlt_half
    · refine ⟨t - Real.pi, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
      have hsub : ((t - Real.pi : ℝ) : AddCircle Real.pi) = (t : AddCircle Real.pi) := by
        rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
        exact ⟨1, by rw [zsmul_eq_mul]; ring⟩
      rw [hsub, dist_self]
      exact half_pos hε
  rcases ht' with ⟨t', ht'_mem, ht'_dist⟩
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuous_iff.mp Real.continuous_arctan (Real.tan t') (ε / 2) (half_pos hε)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (x := Real.tan t' - √2 - δ)
    (y := Real.tan t' - √2 + δ) (by linarith)
  refine ⟨((Real.arctan (α (e.symm q)) : ℝ) : AddCircle Real.pi), ?_,
    ⟨e.symm q, rfl⟩⟩
  have hα_dist : dist (α (e.symm q)) (Real.tan t') < δ := by
    simp only [α, Equiv.apply_symm_apply, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have harctan_dist : |Real.arctan (α (e.symm q)) - t'| < ε / 2 := by
    have htan : Real.arctan (Real.tan t') = t' := Real.arctan_tan ht'_mem.1 ht'_mem.2
    simpa [Real.dist_eq, htan] using hδ (α (e.symm q)) hα_dist
  have hcircle_dist :
      dist ((Real.arctan (α (e.symm q)) : ℝ) : AddCircle Real.pi) (t' : AddCircle Real.pi) ≤
        |Real.arctan (α (e.symm q)) - t'| := by
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
    simpa [Real.norm_eq_abs] using QuotientAddGroup.norm_mk_le_norm
      (S := AddSubgroup.zmultiples Real.pi) (m := Real.arctan (α (e.symm q)) - t')
  calc dist ((Real.arctan (α (e.symm q)) : ℝ) : AddCircle Real.pi) (t : AddCircle Real.pi)
      ≤ dist ((Real.arctan (α (e.symm q)) : ℝ) : AddCircle Real.pi) (t' : AddCircle Real.pi) +
          dist (t' : AddCircle Real.pi) (t : AddCircle Real.pi) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt hcircle_dist harctan_dist) ht'_dist
    _ = ε := add_halves ε

/-! ### Existence and uniqueness of lattice lines (`def:lline`) -/

/-- Every affine line in `ℝ × ℝ` containing at least two points of `ℤ × ℤ` coincides with a
lattice line `L` (`rem:hypothesis` and `def:lline`). -/
theorem exists_latticeLine_of_two_points {a b c₀ : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    {z₁ z₂ : ℤ × ℤ} (hne : z₁ ≠ z₂)
    (hz₁ : a * (z₁.1 : ℝ) + b * (z₁.2 : ℝ) = c₀)
    (hz₂ : a * (z₂.1 : ℝ) + b * (z₂.2 : ℝ) = c₀) :
    ∃ L : LatticeLine, L.realLineSet = {z : ℝ × ℝ | a * z.1 + b * z.2 = c₀} ∧
      L.lineSet = {z : ℤ × ℤ | a * (z.1 : ℝ) + b * (z.2 : ℝ) = c₀} := by
  let dx : ℤ := z₂.1 - z₁.1
  let dy : ℤ := z₂.2 - z₁.2
  have hd_ne : dx ≠ 0 ∨ dy ≠ 0 := by
    by_contra! h
    apply hne
    ext <;> omega
  let g : ℕ := Int.gcd dx dy
  have hg_pos : 0 < g := by
    rcases hd_ne with hx | hy
    · exact Int.gcd_pos_of_ne_zero_left dy hx
    · exact Int.gcd_pos_of_ne_zero_right dx hy
  have hg_ne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg_pos.ne'
  let p : ℤ := dx / (g : ℤ)
  let q : ℤ := dy / (g : ℤ)
  have hpq : Int.gcd p q = 1 := by
    simpa [g, p, q] using Int.gcd_div_gcd_div_gcd hg_pos
  let d : PrimitiveDir := ⟨p, q, hpq⟩
  let c : ℤ := q * z₁.1 - p * z₁.2
  let L : LatticeLine := ⟨d, c⟩
  have hgp : (g : ℤ) * p = dx := Int.mul_ediv_cancel' (Int.gcd_dvd_left dx dy)
  have hgq : (g : ℤ) * q = dy := Int.mul_ediv_cancel' (Int.gcd_dvd_right dx dy)
  have horth_g : (g : ℝ) * (a * (p : ℝ) + b * (q : ℝ)) = 0 := by
    have h1r : (g : ℝ) * (p : ℝ) = (z₂.1 : ℝ) - (z₁.1 : ℝ) := by exact_mod_cast hgp
    have h2r : (g : ℝ) * (q : ℝ) = (z₂.2 : ℝ) - (z₁.2 : ℝ) := by exact_mod_cast hgq
    calc (g : ℝ) * (a * (p : ℝ) + b * (q : ℝ))
        = a * ((g : ℝ) * (p : ℝ)) + b * ((g : ℝ) * (q : ℝ)) := by ring
      _ = (a * (z₂.1 : ℝ) + b * (z₂.2 : ℝ)) - (a * (z₁.1 : ℝ) + b * (z₁.2 : ℝ)) := by
          rw [h1r, h2r]; ring
      _ = 0 := by linarith
  have horth : a * (p : ℝ) + b * (q : ℝ) = 0 :=
    (mul_eq_zero.mp horth_g).resolve_left (Int.cast_ne_zero.mpr hg_ne)
  have hc_real : (c : ℝ) = (q : ℝ) * (z₁.1 : ℝ) - (p : ℝ) * (z₁.2 : ℝ) := by
    simp only [c, Int.cast_sub, Int.cast_mul]
  have hreal : L.realLineSet = {z : ℝ × ℝ | a * z.1 + b * z.2 = c₀} := by
    ext ⟨x, y⟩
    simp only [LatticeLine.mem_realLineSet_iff, Set.mem_ofPred_eq, L, d, hc_real]
    constructor
    · intro hL
      have hrel₁ : (q : ℝ) * (a * x + b * y - c₀) = 0 := by
        calc (q : ℝ) * (a * x + b * y - c₀)
            = a * ((q : ℝ) * x - (p : ℝ) * y -
                  ((q : ℝ) * (z₁.1 : ℝ) - (p : ℝ) * (z₁.2 : ℝ))) +
                (a * (p : ℝ) + b * (q : ℝ)) * (y - (z₁.2 : ℝ)) -
                (q : ℝ) * (c₀ - (a * (z₁.1 : ℝ) + b * (z₁.2 : ℝ))) := by ring
          _ = 0 := by rw [hL, horth, hz₁]; ring
      have hrel₂ : (p : ℝ) * (a * x + b * y - c₀) = 0 := by
        calc (p : ℝ) * (a * x + b * y - c₀)
            = -b * ((q : ℝ) * x - (p : ℝ) * y -
                  ((q : ℝ) * (z₁.1 : ℝ) - (p : ℝ) * (z₁.2 : ℝ))) +
                (a * (p : ℝ) + b * (q : ℝ)) * (x - (z₁.1 : ℝ)) -
                (p : ℝ) * (c₀ - (a * (z₁.1 : ℝ) + b * (z₁.2 : ℝ))) := by ring
          _ = 0 := by rw [hL, horth, hz₁]; ring
      rcases d.ne_zero with hp_ne | hq_ne
      · linarith [(mul_eq_zero.mp hrel₂).resolve_left (Int.cast_ne_zero.mpr hp_ne)]
      · linarith [(mul_eq_zero.mp hrel₁).resolve_left (Int.cast_ne_zero.mpr hq_ne)]
    · intro hline
      have hrel₁ : a * ((q : ℝ) * x - (p : ℝ) * y -
          ((q : ℝ) * (z₁.1 : ℝ) - (p : ℝ) * (z₁.2 : ℝ))) = 0 := by
        calc a * ((q : ℝ) * x - (p : ℝ) * y -
                ((q : ℝ) * (z₁.1 : ℝ) - (p : ℝ) * (z₁.2 : ℝ)))
            = (q : ℝ) * (a * x + b * y - (a * (z₁.1 : ℝ) + b * (z₁.2 : ℝ))) -
                (a * (p : ℝ) + b * (q : ℝ)) * (y - (z₁.2 : ℝ)) := by ring
          _ = 0 := by rw [hline, hz₁, horth]; ring
      have hrel₂ : b * ((q : ℝ) * x - (p : ℝ) * y -
          ((q : ℝ) * (z₁.1 : ℝ) - (p : ℝ) * (z₁.2 : ℝ))) = 0 := by
        calc b * ((q : ℝ) * x - (p : ℝ) * y -
                ((q : ℝ) * (z₁.1 : ℝ) - (p : ℝ) * (z₁.2 : ℝ)))
            = -(p : ℝ) * (a * x + b * y - (a * (z₁.1 : ℝ) + b * (z₁.2 : ℝ))) +
                (a * (p : ℝ) + b * (q : ℝ)) * (x - (z₁.1 : ℝ)) := by ring
          _ = 0 := by rw [hline, hz₁, horth]; ring
      rcases hab with ha | hb
      · linarith [(mul_eq_zero.mp hrel₁).resolve_left ha]
      · linarith [(mul_eq_zero.mp hrel₂).resolve_left hb]
  refine ⟨L, hreal, ?_⟩
  ext z
  rw [← L.coe_mem_realLineSet_iff, hreal]
  rfl

/-- Two lattice lines share the same set of integer lattice points only if their primitive
directions and levels agree up to a simultaneous sign flip (`def:lline`). -/
theorem latticeLine_unique_of_lineSet_eq {L₁ L₂ : LatticeLine}
    (h : L₁.lineSet = L₂.lineSet) :
    (L₂.d = L₁.d ∧ L₂.c = L₁.c) ∨ (L₂.d = -L₁.d ∧ L₂.c = -L₁.c) := by
  obtain ⟨z₀, hz₀⟩ := L₁.lineSet_nonempty
  let z₁ : ℤ × ℤ := (z₀.1 + L₁.d.p, z₀.2 + L₁.d.q)
  have hz₁ : z₁ ∈ L₁.lineSet := by
    rw [LatticeLine.mem_lineSet_iff] at hz₀ ⊢
    calc L₁.d.q * (z₀.1 + L₁.d.p) - L₁.d.p * (z₀.2 + L₁.d.q)
        = L₁.d.q * z₀.1 - L₁.d.p * z₀.2 := by ring
      _ = L₁.c := hz₀
  have hz₀' : z₀ ∈ L₂.lineSet := h ▸ hz₀
  have hz₁' : z₁ ∈ L₂.lineSet := h ▸ hz₁
  rw [LatticeLine.mem_lineSet_iff] at hz₀ hz₀' hz₁'
  have hΔ : detDir L₁.d L₂.d = 0 := by
    rw [detDir_def]
    linarith
  have hsame : SameDirection L₁.d L₂.d := by
    by_contra hnot
    exact (detDir_ne_zero_iff L₁.d L₂.d).mpr hnot hΔ
  rcases (sameDirection_iff L₁.d L₂.d).mp hsame with hd | hd
  · left
    refine ⟨hd, ?_⟩
    rw [hd] at hz₀'
    linarith
  · right
    refine ⟨hd, ?_⟩
    rw [hd, PrimitiveDir.neg_p, PrimitiveDir.neg_q] at hz₀'
    linarith

/-- Two lattice lines coincide in `ℝ × ℝ` only if their primitive directions and levels agree up
to a simultaneous sign flip (`def:lline`). -/
theorem latticeLine_unique_of_realLineSet_eq {L₁ L₂ : LatticeLine}
    (h : L₁.realLineSet = L₂.realLineSet) :
    (L₂.d = L₁.d ∧ L₂.c = L₁.c) ∨ (L₂.d = -L₁.d ∧ L₂.c = -L₁.c) := by
  apply latticeLine_unique_of_lineSet_eq
  ext z
  rw [← L₁.coe_mem_realLineSet_iff, ← L₂.coe_mem_realLineSet_iff, h]

/-! ### Everywhere-disjoint coverings and single-direction partitions -/

/-- If the lines of a family `ℱ` are pairwise disjoint everywhere in `ℝ × ℝ`, then all lines in
`ℱ` share a single direction (`lem:everywhere-disjoint-trivial`). -/
theorem everywhere_disjoint_sameDirection {ℱ : Set LatticeLine}
    (hdisj : ∀ L₁ ∈ ℱ, ∀ L₂ ∈ ℱ, L₁.realLineSet ≠ L₂.realLineSet →
      Disjoint L₁.realLineSet L₂.realLineSet) :
    ∀ L₁ ∈ ℱ, ∀ L₂ ∈ ℱ, SameDirection L₁.d L₂.d := by
  intro L₁ hL₁ L₂ hL₂
  by_contra hdir
  have hΔ_int : detDir L₁.d L₂.d ≠ 0 := (detDir_ne_zero_iff L₁.d L₂.d).mpr hdir
  have hΔ : (detDir L₁.d L₂.d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hΔ_int
  have hΔ_eq : (detDir L₁.d L₂.d : ℝ) =
      (L₁.d.p : ℝ) * (L₂.d.q : ℝ) - (L₂.d.p : ℝ) * (L₁.d.q : ℝ) := by
    simp only [detDir_def, Int.cast_sub, Int.cast_mul]
  let x : ℝ :=
    ((L₁.d.p : ℝ) * (L₂.c : ℝ) - (L₂.d.p : ℝ) * (L₁.c : ℝ)) / (detDir L₁.d L₂.d : ℝ)
  let y : ℝ :=
    ((L₁.d.q : ℝ) * (L₂.c : ℝ) - (L₂.d.q : ℝ) * (L₁.c : ℝ)) / (detDir L₁.d L₂.d : ℝ)
  have hx_mem₁ : (x, y) ∈ L₁.realLineSet := by
    rw [LatticeLine.mem_realLineSet_iff]
    dsimp [x, y]
    field_simp [hΔ]
    rw [hΔ_eq]
    ring
  have hx_mem₂ : (x, y) ∈ L₂.realLineSet := by
    rw [LatticeLine.mem_realLineSet_iff]
    dsimp [x, y]
    field_simp [hΔ]
    rw [hΔ_eq]
    ring
  have heq : L₁.realLineSet = L₂.realLineSet := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj L₁ hL₁ L₂ hL₂ hne) hx_mem₁ hx_mem₂
  rcases latticeLine_unique_of_realLineSet_eq heq with ⟨hd, _⟩ | ⟨hd, _⟩
  · exact hdir ((sameDirection_iff L₁.d L₂.d).mpr (Or.inl hd))
  · exact hdir ((sameDirection_iff L₁.d L₂.d).mpr (Or.inr hd))

/-- The family of all parallel lattice lines of a single primitive direction `d`
(`ex:single-direction`). -/
def singleDirectionFamily (d : PrimitiveDir) : Set LatticeLine :=
  {L | ∃ c : ℤ, L = ⟨d, c⟩}

theorem singleDirectionFamily_def (d : PrimitiveDir) :
    singleDirectionFamily d = {L | ∃ c : ℤ, L = ⟨d, c⟩} := by rfl

@[simp]
theorem mem_singleDirectionFamily_iff (d : PrimitiveDir) (L : LatticeLine) :
    L ∈ singleDirectionFamily d ↔ ∃ c : ℤ, L = ⟨d, c⟩ := by rfl

/-- Any single primitive direction gives a valid covering family (`ex:single-direction`). -/
theorem isValidCoveringFamily_singleDirection (d : PrimitiveDir) :
    IsValidCoveringFamily (singleDirectionFamily d) := by
  rw [isValidCoveringFamily_iff, isCoveringFamily_iff]
  refine ⟨fun z ↦ ⟨⟨d, dirHom d z⟩, ⟨dirHom d z, rfl⟩, ?_⟩, ?_⟩
  · rw [LatticeLine.mem_lineSet_iff, dirHom_apply]
  · rintro L₁ hL₁ L₂ hL₂ hne
    obtain ⟨c₁, rfl⟩ := (mem_singleDirectionFamily_iff d L₁).mp hL₁
    obtain ⟨c₂, rfl⟩ := (mem_singleDirectionFamily_iff d L₂).mp hL₂
    exact False.elim (hne (sameDirection_refl d))

/-- The realized direction set of `singleDirectionFamily d` is `{dirAngle d}`
(`ex:single-direction`). -/
theorem realizedDirections_singleDirection (d : PrimitiveDir) :
    realizedDirections (singleDirectionFamily d) = {dirAngle d} := by
  ext θ
  simp only [mem_realizedDirections_iff, mem_singleDirectionFamily_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    rfl
  · rintro rfl
    exact ⟨⟨d, 0⟩, ⟨0, rfl⟩, rfl⟩

/-- The lattice lines of direction `d` cover `ℤ × ℤ` (`eq:single-direction-partition`). -/
theorem singleDirection_iUnion_lineSet (d : PrimitiveDir) :
    (⋃ c : ℤ, (LatticeLine.mk d c).lineSet) = Set.univ := by
  ext z
  simp only [Set.mem_iUnion, LatticeLine.mem_lineSet_iff, Set.mem_univ, iff_true]
  exact ⟨d.q * z.1 - d.p * z.2, rfl⟩

/-- Distinct lattice lines of the same direction `d` are disjoint on `ℤ × ℤ`
(`eq:single-direction-partition`). -/
theorem singleDirection_pairwise_disjoint_lineSet (d : PrimitiveDir) :
    Pairwise (Disjoint on fun c : ℤ ↦ (LatticeLine.mk d c).lineSet) := by
  intro c₁ c₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro z hz₁ hz₂
  rw [LatticeLine.mem_lineSet_iff] at hz₁ hz₂
  exact hne (hz₁.symm.trans hz₂)

/-- Distinct lattice lines of the same direction `d` are disjoint everywhere in `ℝ × ℝ`
(`ex:single-direction`). -/
theorem singleDirection_pairwise_disjoint_realLineSet (d : PrimitiveDir) :
    Pairwise (Disjoint on fun c : ℤ ↦ (LatticeLine.mk d c).realLineSet) := by
  intro c₁ c₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro z hz₁ hz₂
  rw [LatticeLine.mem_realLineSet_iff] at hz₁ hz₂
  exact hne (Int.cast_inj.mp (hz₁.symm.trans hz₂))

/-- The lines `ℓ_{d,c}` (`c ∈ ℤ`) partition `ℤ × ℤ` and are pairwise disjoint in `ℝ × ℝ`
(`ex:single-direction`, `eq:single-direction-partition`). -/
theorem singleDirectionFamily_pairwise_disjoint (d : PrimitiveDir) :
    ((⋃ c : ℤ, (LatticeLine.mk d c).lineSet) = Set.univ ∧
      Pairwise (Disjoint on fun c : ℤ ↦ (LatticeLine.mk d c).lineSet)) ∧
    Pairwise (Disjoint on fun c : ℤ ↦ (LatticeLine.mk d c).realLineSet) :=
  ⟨⟨singleDirection_iUnion_lineSet d, singleDirection_pairwise_disjoint_lineSet d⟩,
    singleDirection_pairwise_disjoint_realLineSet d⟩

/-! ### Rigidity and Coset lemmas (`lem:rigidity`, `lem:coset`) -/

/-- **Rigidity lemma (`lem:rigidity`, `eq:rigidity-conclusion`)**: two lattice lines of distinct
primitive directions `d₁, d₂` meet at a lattice point iff `Δ = p₁ q₂ - p₂ q₁` divides both
`p₁ c₂ - p₂ c₁` and `q₁ c₂ - q₂ c₁`. -/
theorem rigidity_iff {d₁ d₂ : PrimitiveDir} (hdir : ¬ SameDirection d₁ d₂) (c₁ c₂ : ℤ) :
    (∃ z : ℤ × ℤ, z ∈ (LatticeLine.mk d₁ c₁).lineSet ∩ (LatticeLine.mk d₂ c₂).lineSet) ↔
      detDir d₁ d₂ ∣ (d₁.p * c₂ - d₂.p * c₁) ∧ detDir d₁ d₂ ∣ (d₁.q * c₂ - d₂.q * c₁) := by
  have hΔ : detDir d₁ d₂ ≠ 0 := (detDir_ne_zero_iff d₁ d₂).mpr hdir
  constructor
  · rintro ⟨⟨x, y⟩, h₁, h₂⟩
    rw [LatticeLine.mem_lineSet_iff] at h₁ h₂
    refine ⟨⟨x, ?_⟩, ⟨y, ?_⟩⟩
    · calc d₁.p * c₂ - d₂.p * c₁
          = d₁.p * (d₂.q * x - d₂.p * y) - d₂.p * (d₁.q * x - d₁.p * y) := by rw [h₁, h₂]
        _ = detDir d₁ d₂ * x := by rw [detDir_def]; ring
    · calc d₁.q * c₂ - d₂.q * c₁
          = d₁.q * (d₂.q * x - d₂.p * y) - d₂.q * (d₁.q * x - d₁.p * y) := by rw [h₁, h₂]
        _ = detDir d₁ d₂ * y := by rw [detDir_def]; ring
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine ⟨(x, y), ?_, ?_⟩ <;> rw [LatticeLine.mem_lineSet_iff]
    · apply mul_left_cancel₀ hΔ
      calc detDir d₁ d₂ * (d₁.q * x - d₁.p * y)
          = d₁.q * (detDir d₁ d₂ * x) - d₁.p * (detDir d₁ d₂ * y) := by ring
        _ = d₁.q * (d₁.p * c₂ - d₂.p * c₁) - d₁.p * (d₁.q * c₂ - d₂.q * c₁) := by
            rw [← hx, ← hy]
        _ = detDir d₁ d₂ * c₁ := by rw [detDir_def]; ring
    · apply mul_left_cancel₀ hΔ
      calc detDir d₁ d₂ * (d₂.q * x - d₂.p * y)
          = d₂.q * (detDir d₁ d₂ * x) - d₂.p * (detDir d₁ d₂ * y) := by ring
        _ = d₂.q * (d₁.p * c₂ - d₂.p * c₁) - d₂.p * (d₁.q * c₂ - d₂.q * c₁) := by
            rw [← hx, ← hy]
        _ = detDir d₁ d₂ * c₂ := by rw [detDir_def]; ring

/-- If `|p₁ q₂ - p₂ q₁| = 1`, then `d₁` and `d₂` cannot both occur in a valid covering family
(`lem:rigidity`). -/
theorem unimodular_not_both_in_validFamily {ℱ : Set LatticeLine}
    (hval : IsValidCoveringFamily ℱ) {L₁ L₂ : LatticeLine} (hL₁ : L₁ ∈ ℱ) (hL₂ : L₂ ∈ ℱ)
    (hunimod : Int.natAbs (detDir L₁.d L₂.d) = 1) : False := by
  have hΔ : detDir L₁.d L₂.d ≠ 0 := by omega
  have hdir : ¬ SameDirection L₁.d L₂.d := (detDir_ne_zero_iff L₁.d L₂.d).mp hΔ
  have hdvd₁ : detDir L₁.d L₂.d ∣ (L₁.d.p * L₂.c - L₂.d.p * L₁.c) := by
    rcases Int.natAbs_eq_iff.mp hunimod with h | h <;> simp [h]
  have hdvd₂ : detDir L₁.d L₂.d ∣ (L₁.d.q * L₂.c - L₂.d.q * L₁.c) := by
    rcases Int.natAbs_eq_iff.mp hunimod with h | h <;> simp [h]
  obtain ⟨z, hz₁, hz₂⟩ := (rigidity_iff hdir L₁.c L₂.c).mpr ⟨hdvd₁, hdvd₂⟩
  exact Set.disjoint_left.mp (((isValidCoveringFamily_iff ℱ).mp hval).2 L₁ hL₁ L₂ hL₂ hdir)
    hz₁ hz₂

/-- Single-level parametrization in `lem:coset` (`eq:coset-single-level`): intersecting
`ℓ_{(p,q), c₀ + p q k}` with the congruence coset `C` yields the points
`(x₀ + p u, y₀ + q (u - k))` for `u ∈ ℤ`. -/
theorem coset_single_level_param {p q : ℤ} (hpq : Int.gcd p q = 1) (x₀ y₀ k : ℤ) :
    (LatticeLine.mk ⟨p, q, hpq⟩ ((q * x₀ - p * y₀) + p * q * k)).lineSet ∩
        {z : ℤ × ℤ | z.1 ≡ x₀ [ZMOD Int.natAbs p] ∧ z.2 ≡ y₀ [ZMOD Int.natAbs q]} =
      {z : ℤ × ℤ | ∃ u : ℤ, z = (x₀ + p * u, y₀ + q * (u - k))} := by
  ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, LatticeLine.mem_lineSet_iff, Set.mem_ofPred_eq,
    Int.modEq_iff_dvd]
  constructor
  · rintro ⟨hL, hx, hy⟩
    obtain ⟨u, hu⟩ := Int.natAbs_dvd.mp hx
    obtain ⟨v, hv⟩ := Int.natAbs_dvd.mp hy
    have hx' : x = x₀ + p * (-u) := by linarith
    have hy' : y = y₀ + q * (-v) := by linarith
    have hmul : p * q * (-u - (-v) - k) = 0 := by
      rw [hx', hy'] at hL
      linarith
    rcases eq_or_ne p 0 with rfl | hp
    · refine ⟨-v + k, ?_⟩
      ext <;> simp [hx', hy']
    · rcases eq_or_ne q 0 with rfl | hq
      · refine ⟨-u, ?_⟩
        ext <;> simp [hx', hy']
      · have huv : -u - (-v) - k = 0 :=
          (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hp hq)
        refine ⟨-u, ?_⟩
        ext
        · exact hx'
        · dsimp; rw [hy']; have : -v = -u - k := by linarith
          rw [this]
  · rintro ⟨u, hu⟩
    have hx : x = x₀ + p * u := congrArg Prod.fst hu
    have hy : y = y₀ + q * (u - k) := congrArg Prod.snd hu
    refine ⟨?_, Int.natAbs_dvd.mpr ⟨-u, by linarith⟩,
      Int.natAbs_dvd.mpr ⟨-(u - k), by linarith⟩⟩
    rw [hx, hy]
    ring

/-- **Coset lemma (`lem:coset`, `eq:coset-conclusion`)**: for coprime `p, q ∈ ℤ` and `x₀, y₀ ∈ ℤ`,
the union of the evenly spaced lattice lines `ℓ_{(p, q), c₀ + p q k}` (`k ∈ ℤ`, `c₀ = q x₀ - p y₀`)
equals the congruence coset `{(x, y) ∈ ℤ² : x ≡ x₀ [ZMOD |p|], y ≡ y₀ [ZMOD |q|]}`. -/
theorem coset_union_latticeLines {p q : ℤ} (hpq : Int.gcd p q = 1) (x₀ y₀ : ℤ) :
    (⋃ k : ℤ, (LatticeLine.mk ⟨p, q, hpq⟩ ((q * x₀ - p * y₀) + p * q * k)).lineSet) =
      {z : ℤ × ℤ | z.1 ≡ x₀ [ZMOD Int.natAbs p] ∧ z.2 ≡ y₀ [ZMOD Int.natAbs q]} := by
  ext ⟨x, y⟩
  simp only [Set.mem_iUnion, LatticeLine.mem_lineSet_iff, Set.mem_ofPred_eq, Int.modEq_iff_dvd]
  have hcop : IsCoprime p q := Int.isCoprime_iff_gcd_eq_one.mpr hpq
  constructor
  · rintro ⟨k, hk⟩
    have hrel : q * (x - x₀) - p * (y - y₀) = p * q * k := by linarith
    have hp_dvd : p ∣ (x₀ - x) := dvd_sub_comm.mp <|
      hcop.dvd_of_dvd_mul_right ⟨y - y₀ + q * k, by linarith⟩
    have hq_dvd : q ∣ (y₀ - y) := dvd_sub_comm.mp <|
      hcop.symm.dvd_of_dvd_mul_right ⟨x - x₀ - p * k, by linarith⟩
    exact ⟨Int.natAbs_dvd.mpr hp_dvd, Int.natAbs_dvd.mpr hq_dvd⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨u, hu⟩ := Int.natAbs_dvd.mp hx
    obtain ⟨v, hv⟩ := Int.natAbs_dvd.mp hy
    refine ⟨v - u, ?_⟩
    have hx' : x = x₀ + p * (-u) := by linarith
    have hy' : y = y₀ + q * (-v) := by linarith
    rw [hx', hy']
    ring

/-- The proof prose of `lem:coset` claims that `gcd(p, q) = 1` implies `p ≠ 0` and `q ≠ 0`.
The horizontal primitive direction `⟨1, 0, by decide⟩` has `Int.gcd 1 0 = 1` and `q = 0`,
showing that implication fails while the lemma statement itself holds via `Int.ModEq`. -/
theorem coset_gcd_one_q_zero_counterexample :
    ∃ d : PrimitiveDir, d = ⟨1, 0, by decide⟩ ∧ Int.gcd d.p d.q = 1 ∧ d.q = 0 ∧
      ∀ x₀ y₀ : ℤ,
        (⋃ k : ℤ,
          (LatticeLine.mk d ((d.q * x₀ - d.p * y₀) + d.p * d.q * k)).lineSet) =
          {z : ℤ × ℤ |
            z.1 ≡ x₀ [ZMOD Int.natAbs d.p] ∧ z.2 ≡ y₀ [ZMOD Int.natAbs d.q]} :=
  ⟨⟨1, 0, by decide⟩, rfl, by decide, rfl,
    fun x₀ y₀ ↦ coset_union_latticeLines (by decide) x₀ y₀⟩

end Papers.arxiv_2608_22550
