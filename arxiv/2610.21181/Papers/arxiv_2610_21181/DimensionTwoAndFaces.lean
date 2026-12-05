module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duong Thi Thuy Van, Kieu Phuong Chi,
   "Oka-Weil approximation theorem for polynomials with exponents in compact convex sets in
   $\mathbb R^n$", arXiv:2610.21181, https://arxiv.org/abs/2610.21181. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21181.AnchorCriterion
public import Papers.arxiv_2610_21181.BlockCriterion
public import Papers.arxiv_2610_21181.Defs
public import Papers.arxiv_2610_21181.FiniteStages
public import Papers.arxiv_2610_21181.GoodLocus
public import Papers.arxiv_2610_21181.MonomialCharts
public import Papers.arxiv_2610_21181.ReinhardtAndExamples

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic

/-!
# Two-Dimensional Cones, Non-Closed Example, and Coordinate Face Restriction

This module formalizes Corollary 5.8, Example 5.9, and Proposition 5.10 from Section 5 of Duong
Thi Thuy Van and Kieu Phuong Chi, *Oka-Weil approximation theorem for
polynomials with exponents in compact convex sets in $\mathbb{R}^n$* (`arXiv:2610.21181`), under
standard Lean axioms:

* **Corollary 5.8**: `dimtwo_finite_stage` proves finite-stage hull
  compactness for every compact $S$-convex set in $\mathbb{C}^2$.
* **Example 5.9**: `nonclosedBidiscSet` exhibits a compact
  $S$-convex set meeting $\{z_2 = 0\}$ for a non-closed two-dimensional cone $\mathbb{R}_+ S$.
* **Proposition 5.10**: `hasOkaWeilProperty_dim_le_two` and
  `face_restriction_convex_and_okaWeil` restrict $S$-convexity and the Oka--Weil property to
  coordinate subspaces $\mathbb{C}^J$ and deduce the Oka--Weil property on coordinate subspaces of
  dimension at most two.

## Main declarations

* `Papers.arxiv_2610_21181.dimtwo_finite_stage`: finite-stage compactness in $\mathbb{C}^2$.
* `Papers.arxiv_2610_21181.nonclosedBidiscSet`,
  `Papers.arxiv_2610_21181.isCompact_nonclosedBidiscSet`,
  `Papers.arxiv_2610_21181.isAlgConvex_nonclosedBidiscSet`,
  `Papers.arxiv_2610_21181.exists_mem_nonclosedBidiscSet_coord_one_zero`,
  `Papers.arxiv_2610_21181.hasOkaWeilProperty_nonclosedBidiscSet`: non-closed 2D cone example.
* `Papers.arxiv_2610_21181.hasOkaWeilProperty_dim_le_two`,
  `Papers.arxiv_2610_21181.face_restriction_convex_and_okaWeil`: Oka--Weil in dimension $\le 2$
  and coordinate face restriction.

## Source correspondence

* Section 5:
  `dimtwo_finite_stage`, `nonclosedBidiscSet`, `isCompact_nonclosedBidiscSet`,
  `isAlgConvex_nonclosedBidiscSet`, `exists_mem_nonclosedBidiscSet_coord_one_zero`,
  `hasOkaWeilProperty_nonclosedBidiscSet`, `hasOkaWeilProperty_dim_le_two`,
  `face_restriction_convex_and_okaWeil`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter Metric MvPolynomial Real Set Topology
open scoped Pointwise

namespace Papers.arxiv_2610_21181

/-! ### Corollary 5.8: Finite Stages in Two Variables -/

section DimensionTwo

private lemma isRationalPolyhedralCone_of_two_rays {Γ : ConvexCone ℝ (Fin 2 → ℝ)}
    (v₀ v₁ : Fin 2 → ℚ)
    (hΓ : ∀ x : Fin 2 → ℝ, x ∈ Γ ↔
      ∃ t₀ t₁ : ℝ, 0 ≤ t₀ ∧ 0 ≤ t₁ ∧
        x = t₀ • (fun i ↦ (v₀ i : ℝ)) + t₁ • (fun i ↦ (v₁ i : ℝ))) :
    IsRationalPolyhedralCone Γ := by
  refine ⟨2, ![v₀, v₁], ?_⟩; ext x; rw [SetLike.mem_coe, hΓ]; constructor
  · rintro ⟨t₀, t₁, ht₀, ht₁, rfl⟩
    have hray (k : Fin 2) (t : ℝ) (ht : 0 ≤ t) :
        t • (fun i ↦ ((![v₀, v₁] : Fin 2 → Fin 2 → ℚ) k i : ℝ)) ∈
          ConvexCone.hull ℝ (insert (0 : Fin 2 → ℝ)
            (Set.range fun l i ↦ ((![v₀, v₁] : Fin 2 → Fin 2 → ℚ) l i : ℝ))) := by
      rcases ht.eq_or_lt with rfl | htp
      · rw [zero_smul]; exact ConvexCone.subset_hull (Or.inl rfl)
      · exact (ConvexCone.hull ℝ _).smul_mem htp (ConvexCone.subset_hull (Or.inr ⟨k, rfl⟩))
    exact (ConvexCone.hull ℝ _).add_mem (hray 0 t₀ ht₀) (hray 1 t₁ ht₁)
  · let C : ConvexCone ℝ (Fin 2 → ℝ) :=
      { carrier := {y | ∃ t₀ t₁ : ℝ, 0 ≤ t₀ ∧ 0 ≤ t₁ ∧
          y = t₀ • (fun i ↦ (v₀ i : ℝ)) + t₁ • (fun i ↦ (v₁ i : ℝ))}
        smul_mem' := fun c hc _ ⟨t₀, t₁, ht₀, ht₁, hy⟩ ↦
          ⟨c * t₀, c * t₁, mul_nonneg hc.le ht₀, mul_nonneg hc.le ht₁, by rw [hy]; module⟩
        add_mem' := fun _ ⟨a₀, a₁, ha₀, ha₁, hy₁⟩ _ ⟨b₀, b₁, hb₀, hb₁, hy₂⟩ ↦
          ⟨a₀ + b₀, a₁ + b₁, add_nonneg ha₀ hb₀, add_nonneg ha₁ hb₁, by rw [hy₁, hy₂]; module⟩ }
    exact fun hx ↦ (ConvexCone.hull_min (C := C) fun y hy ↦ by
      rcases hy with rfl | ⟨k, rfl⟩
      · exact ⟨0, 0, le_rfl, le_rfl, by simp⟩
      · fin_cases k
        · exact ⟨1, 0, zero_le_one, le_rfl, by ext i; fin_cases i <;> simp⟩
        · exact ⟨0, 1, le_rfl, zero_le_one, by ext i; fin_cases i <;> simp⟩) hx

private lemma isRationalPolyhedralCone_positiveOrthant_two {Γ : ConvexCone ℝ (Fin 2 → ℝ)}
    (hΓ : (Γ : Set (Fin 2 → ℝ)) = positiveOrthant 2) : IsRationalPolyhedralCone Γ :=
  isRationalPolyhedralCone_of_two_rays ![1, 0] ![0, 1] fun x ↦ by
    rw [← SetLike.mem_coe, hΓ]; simp only [mem_positiveOrthant_iff, Fin.forall_fin_two]
    constructor
    · rintro ⟨h0, h1⟩; refine ⟨x 0, x 1, h0, h1, ?_⟩; ext i; fin_cases i <;> simp
    · rintro ⟨t₀, t₁, ht₀, ht₁, hx⟩; rw [hx]; exact ⟨by simp [ht₀], by simp [ht₁]⟩

private lemma isRationalPolyhedralCone_slope_sector {Γ : ConvexCone ℝ (Fin 2 → ℝ)}
    (j₀ j₁ : Fin 2) (hj : j₀ ≠ j₁) {a b : ℕ} (ha : 0 < a)
    (hΓ_eq : (Γ : Set (Fin 2 → ℝ)) =
      {x : Fin 2 → ℝ | 0 ≤ x j₀ ∧ 0 ≤ x j₁ ∧ x j₁ ≤ ((b : ℝ) / (a : ℝ)) * x j₀}) :
    IsRationalPolyhedralCone Γ := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.2 ha
  let v₀ : Fin 2 → ℚ := Pi.single j₀ 1
  let v₁ : Fin 2 → ℚ := Pi.single j₀ 1 + ((b : ℚ) / (a : ℚ)) • Pi.single j₁ 1
  refine isRationalPolyhedralCone_of_two_rays v₀ v₁ fun x ↦ ?_
  rw [← SetLike.mem_coe, hΓ_eq]; simp only [mem_ofPred_eq]; constructor
  · rintro ⟨hx0, hx1, hslope⟩
    by_cases hb0 : b = 0
    · subst hb0
      have hx10 : x j₁ = 0 := le_antisymm (by simpa using hslope) hx1
      refine ⟨x j₀, 0, hx0, le_rfl, ?_⟩
      fin_cases j₀ <;> fin_cases j₁
      · exact absurd rfl hj
      · ext i; fin_cases i
        · simp [v₀, v₁]
        · simpa [v₀, v₁] using hx10
      · ext i; fin_cases i
        · simpa [v₀, v₁] using hx10
        · simp [v₀, v₁]
      · exact absurd rfl hj
    · have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
      let r : ℝ := (b : ℝ) / (a : ℝ)
      have hr : 0 < r := div_pos (Nat.cast_pos.2 hbpos) ha_pos
      refine ⟨x j₀ - x j₁ / r, x j₁ / r, sub_nonneg.2 ((div_le_iff₀ hr).2 (by linarith)),
        div_nonneg hx1 hr.le, ?_⟩
      fin_cases j₀ <;> fin_cases j₁
      · exact absurd rfl hj
      · ext i; fin_cases i <;> simp [v₀, v₁, r, div_mul_cancel₀ _ hr.ne']
      · ext i; fin_cases i <;> simp [v₀, v₁, r, div_mul_cancel₀ _ hr.ne']
      · exact absurd rfl hj
  · rintro ⟨t₀, t₁, ht₀, ht₁, rfl⟩
    have hv0 : (fun i ↦ (v₀ i : ℝ)) = Pi.single j₀ 1 := by
      fin_cases j₀ <;> ext i <;> fin_cases i <;> simp [v₀]
    have hv1 : (fun i ↦ (v₁ i : ℝ)) =
        Pi.single j₀ 1 + ((b : ℝ) / (a : ℝ)) • Pi.single j₁ 1 := by
      fin_cases j₀ <;> fin_cases j₁
      · exact absurd rfl hj
      · ext i; fin_cases i <;> simp [v₁]
      · ext i; fin_cases i <;> simp [v₁]
      · exact absurd rfl hj
    rw [hv0, hv1]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj.symm, mul_one, mul_zero, add_zero, zero_add]
    exact ⟨add_nonneg ht₀ ht₁, mul_nonneg ht₁ (by positivity),
      by nlinarith [div_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) ha_pos.le]⟩

private lemma dimtwo_finite_stage_one_axis {Γ : ConvexCone ℝ (Fin 2 → ℝ)}
    (hΓ : IsExponentCone Γ) (hint : (interior (Γ : Set (Fin 2 → ℝ))).Nonempty)
    (j₀ j₁ : Fin 2) (hj : j₀ ≠ j₁)
    (hej₀ : Pi.single j₀ (1 : ℝ) ∈ Γ) (hej₁ : Pi.single j₁ (1 : ℝ) ∉ Γ)
    {K : Set (Fin 2 → ℂ)} (hK : IsCompact K)
    (hKconv : IsAlgConvex (polyCone Γ hΓ.zero_mem) K) :
    ∃ B₀ ≤ polyCone Γ hΓ.zero_mem, IsFGMonomialAlgebra B₀ ∧ IsCompact (algHull B₀ K) := by
  by_cases hrat : IsRationalPolyhedralCone Γ
  · exact ⟨polyCone Γ hΓ.zero_mem, le_rfl,
      fg_polyCone_of_isRationalPolyhedralCone hΓ hrat, by rw [hKconv]; exact hK⟩
  · have hxj₀_pos {x : Fin 2 → ℝ} (hx : x ∈ Γ) (hxne : x ≠ 0) : 0 < x j₀ := by
      rcases (hΓ.subset_positiveOrthant hx j₀).eq_or_lt with h0 | hpos
      · exfalso; rcases (hΓ.subset_positiveOrthant hx j₁).eq_or_lt with h1 | h1p
        · apply hxne
          fin_cases j₀ <;> fin_cases j₁
          · exact absurd rfl hj
          · ext i; fin_cases i <;> [exact h0.symm; exact h1.symm]
          · ext i; fin_cases i <;> [exact h1.symm; exact h0.symm]
          · exact absurd rfl hj
        · have hs := Γ.smul_mem (inv_pos.2 h1p) hx
          have hvec : (x j₁)⁻¹ • x = Pi.single j₁ (1 : ℝ) := by
            fin_cases j₀ <;> fin_cases j₁
            · exact absurd rfl hj
            · have hx0 : x 0 = 0 := by simpa using h0.symm
              have hx1ne : x 1 ≠ 0 := by simpa using h1p.ne'
              ext i; fin_cases i
              · simp [hx0]
              · simp [inv_mul_cancel₀ hx1ne]
            · have hx1 : x 1 = 0 := by simpa using h0.symm
              have hx0ne : x 0 ≠ 0 := by simpa using h1p.ne'
              ext i; fin_cases i
              · simp [inv_mul_cancel₀ hx0ne]
              · simp [hx1]
            · exact absurd rfl hj
          rw [hvec] at hs; exact hej₁ hs
      · exact hpos
    let ray (τ : ℝ) : Fin 2 → ℝ := Pi.single j₀ 1 + τ • Pi.single j₁ 1
    let SlopeSet : Set ℝ := {τ : ℝ | 0 ≤ τ ∧ ray τ ∈ Γ}
    have h0_slope : ray 0 ∈ Γ := by simpa [ray] using hej₀
    have hdown {τ τ' : ℝ} (hτ0 : 0 ≤ τ) (hτle : τ ≤ τ') (hτ' : τ' ∈ SlopeSet) : τ ∈ SlopeSet := by
      refine ⟨hτ0, ?_⟩
      rcases hτ'.1.eq_or_lt with hτ'0 | hτ'p
      · rw [le_antisymm (hτle.trans hτ'0.symm.le) hτ0]; exact h0_slope
      · let t : ℝ := τ / τ'
        have ht0 : 0 ≤ t := div_nonneg hτ0 hτ'p.le; have ht1 : t ≤ 1 := (div_le_one hτ'p).2 hτle
        rw [show ray τ = (1 - t) • ray 0 + t • ray τ' by
          ext i; simp only [ray, t, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hτ'p.ne']; ring]
        rcases ht0.eq_or_lt with ht00 | ht0p <;> rcases ht1.eq_or_lt with ht11 | ht1p
        · linarith
        · rw [← ht00, zero_smul, add_zero, sub_zero, one_smul]; exact h0_slope
        · rw [ht11, sub_self, zero_smul, zero_add, one_smul]; exact hτ'.2
        · exact Γ.add_mem (Γ.smul_mem (sub_pos.2 ht1p) h0_slope) (Γ.smul_mem ht0p hτ'.2)
    have hmem_slope {x : Fin 2 → ℝ} (hx : x ∈ Γ) (hxne : x ≠ 0) : x j₁ / x j₀ ∈ SlopeSet := by
      have hp0 := hxj₀_pos hx hxne
      refine ⟨div_nonneg (hΓ.subset_positiveOrthant hx j₁) hp0.le, ?_⟩
      have hvec : ray (x j₁ / x j₀) = (x j₀)⁻¹ • x := by
        fin_cases j₀ <;> fin_cases j₁
        · exact absurd rfl hj
        · have hx0ne : x 0 ≠ 0 := by simpa using hp0.ne'
          ext i; fin_cases i
          · simp [ray, inv_mul_cancel₀ hx0ne]
          · simp [ray, div_eq_inv_mul, mul_comm]
        · have hx1ne : x 1 ≠ 0 := by simpa using hp0.ne'
          ext i; fin_cases i
          · simp [ray, div_eq_inv_mul, mul_comm]
          · simp [ray, inv_mul_cancel₀ hx1ne]
        · exact absurd rfl hj
      rw [hvec]; exact Γ.smul_mem (inv_pos.2 hp0) hx
    obtain ⟨β₀, hβ₀_good, hβ₀_pos⟩ := exists_pos_goodExponent_of_nonempty_interior hΓ hint
    have hβ₀_ne : toRealVec β₀ ≠ 0 := fun h ↦ by
      have := congr_fun h j₀; simp [(hβ₀_pos j₀).ne'] at this
    have hτ₀_mem : (β₀ j₁ : ℝ) / (β₀ j₀ : ℝ) ∈ SlopeSet :=
      hmem_slope (mem_goodExponentsCone_iff.1 hβ₀_good).1 hβ₀_ne
    have hτ₀_pos : 0 < (β₀ j₁ : ℝ) / (β₀ j₀ : ℝ) :=
      div_pos (Nat.cast_pos.2 (hβ₀_pos j₁)) (Nat.cast_pos.2 (hβ₀_pos j₀))
    have hA1 : HasAnchorConditionA1 Γ {j₀} := by
      refine ⟨fun i hi ↦ (Set.mem_singleton_iff.1 hi) ▸ hej₀, fun i hi k hk ↦ ?_⟩
      have hij₀ : i = j₀ := Set.mem_singleton_iff.1 hi
      have hkj₁ : k = j₁ := by
        fin_cases k <;> fin_cases j₀ <;> fin_cases j₁ <;> simp_all
      rw [hij₀, hkj₁]
      let τ₀ := (β₀ j₁ : ℝ) / (β₀ j₀ : ℝ)
      let m : ℕ := Nat.ceil (1 / τ₀) + 1; have hm_pos : 0 < m := Nat.succ_pos _
      refine ⟨m, hm_pos, ?_⟩
      rw [show (m : ℝ) • Pi.single j₀ (1 : ℝ) + Pi.single j₁ (1 : ℝ) =
          (m : ℝ) • ray (1 / (m : ℝ)) by
        simp only [ray, smul_add, smul_smul]
        rw [mul_one_div_cancel (Nat.cast_ne_zero.2 hm_pos.ne' : (m : ℝ) ≠ 0), one_smul]]
      refine Γ.smul_mem (Nat.cast_pos.2 hm_pos) (hdown (by positivity) ?_ hτ₀_mem).2
      rw [div_le_iff₀ (Nat.cast_pos.2 hm_pos)]
      have h2 : 1 = (1 / τ₀) * τ₀ := (one_div_mul_cancel hτ₀_pos.ne').symm
      linarith [mul_lt_mul_of_pos_right (ceil_add_one_gt (1 / τ₀)) hτ₀_pos]
    have hA2 : HasAnchorConditionA2 Γ hΓ.zero_mem {j₀} := by
      intro α hα hne
      have hα_ne : toRealVec α ≠ 0 := fun h ↦ hne (toRealVec_injective (by simpa using h))
      have hα0_pos : 0 < (α j₀ : ℝ) := hxj₀_pos hα hα_ne
      have hex_gt : ∃ τ' ∈ SlopeSet, (α j₁ : ℝ) / (α j₀ : ℝ) < τ' := by
        by_contra hno; push Not at hno; apply hrat
        refine isRationalPolyhedralCone_slope_sector j₀ j₁ hj (a := α j₀) (b := α j₁)
          (Nat.cast_pos.1 hα0_pos) ?_
        ext x; simp only [SetLike.mem_coe, mem_ofPred_eq]; constructor
        · intro hx; refine ⟨hΓ.subset_positiveOrthant hx j₀, hΓ.subset_positiveOrthant hx j₁, ?_⟩
          rcases (hΓ.subset_positiveOrthant hx j₀).eq_or_lt with hx00 | hx0p
          · have : x = 0 := by by_contra hxne; have := hxj₀_pos hx hxne; linarith
            simp [this]
          · exact (div_le_iff₀ hx0p).1 (hno _ (hmem_slope hx fun h ↦ by simp [h] at hx0p))
        · rintro ⟨hx0, hx1, hslope⟩
          rcases eq_or_lt_of_le hx0 with hx00 | hx0p
          · have hx10 : x j₁ = 0 :=
              le_antisymm (by rw [← hx00, mul_zero] at hslope; exact hslope) hx1
            have hxzero : x = 0 := by
              fin_cases j₀ <;> fin_cases j₁
              · exact absurd rfl hj
              · ext i; fin_cases i; exacts [by simpa using hx00.symm, by simpa using hx10]
              · ext i; fin_cases i; exacts [by simpa using hx10, by simpa using hx00.symm]
              · exact absurd rfl hj
            rw [hxzero]; exact hΓ.zero_mem
          · have hvec : x = (x j₀) • ray (x j₁ / x j₀) := by
              fin_cases j₀ <;> fin_cases j₁
              · exact absurd rfl hj
              · have hx0ne : x 0 ≠ 0 := by simpa using hx0p.ne'
                ext i; fin_cases i
                · simp [ray]
                · simp [ray, mul_div_cancel₀ _ hx0ne]
              · have hx1ne : x 1 ≠ 0 := by simpa using hx0p.ne'
                ext i; fin_cases i
                · simp [ray, mul_div_cancel₀ _ hx1ne]
                · simp [ray]
              · exact absurd rfl hj
            rw [hvec]
            exact Γ.smul_mem hx0p (hdown (div_nonneg hx1 hx0p.le) ((div_le_iff₀ hx0p).2 hslope)
              (hmem_slope hα hα_ne)).2
      obtain ⟨τ', hτ'_mem, hτ'_gt⟩ := hex_gt
      have hτ'_pos : 0 < τ' := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hα0_pos.le) hτ'_gt
      let δ : ℝ := ((α j₀ : ℝ) - (α j₁ : ℝ) / τ') / 2
      have hlt_a0 : (α j₁ : ℝ) / τ' < (α j₀ : ℝ) :=
        (div_lt_iff₀ hτ'_pos).2 (by nlinarith [(div_lt_iff₀ hα0_pos).1 hτ'_gt])
      have ha_sub_pos : 0 < (α j₀ : ℝ) - δ := by
        have h1 : 0 ≤ (α j₁ : ℝ) / τ' := div_nonneg (Nat.cast_nonneg _) hτ'_pos.le
        dsimp only [δ]; linarith
      refine ⟨j₀, Set.mem_singleton j₀, δ, by dsimp only [δ]; linarith, ?_⟩
      have hvec : toRealVec α - δ • Pi.single j₀ (1 : ℝ) =
          ((α j₀ : ℝ) - δ) • ray ((α j₁ : ℝ) / ((α j₀ : ℝ) - δ)) := by
        fin_cases j₀ <;> fin_cases j₁
        · exact absurd rfl hj
        · have hne0 : (α 0 : ℝ) - δ ≠ 0 := by simpa using ha_sub_pos.ne'
          ext i; fin_cases i
          · simp [ray]
          · simp [ray, mul_div_cancel₀ _ hne0]
        · have hne1 : (α 1 : ℝ) - δ ≠ 0 := by simpa using ha_sub_pos.ne'
          ext i; fin_cases i
          · simp [ray, mul_div_cancel₀ _ hne1]
          · simp [ray]
        · exact absurd rfl hj
      rw [hvec]
      refine Γ.smul_mem ha_sub_pos
        (hdown (div_nonneg (Nat.cast_nonneg _) ha_sub_pos.le) ?_ hτ'_mem).2
      refine (div_le_iff₀ ha_sub_pos).2 ?_
      have h1 : (α j₁ : ℝ) / τ' ≤ (α j₀ : ℝ) - δ := by dsimp only [δ]; linarith
      nlinarith [div_mul_cancel₀ (α j₁ : ℝ) hτ'_pos.ne']
    exact anchor_theorem_part_b hΓ
      (fun h ↦ hj (by
        have h1 : j₁ ∈ ({j₀} : Set (Fin 2)) := h.symm ▸ Set.mem_univ _
        simpa [eq_comm] using h1))
      hA1 hA2 hK hKconv

/-- **Corollary 5.8**: For every compact convex set `S ⊆ ℝ₊²` with `0 ∈ S`
and every compact `S`-convex set `K ⊆ ℂ²`, there exists a finitely generated monomial algebra
`ℬ₀ ⊆ 𝒫^S` such that `K̂^{ℬ₀}` is compact. -/
theorem dimtwo_finite_stage (hSig : SigurdardottirTorusOkaWeilProp)
    {S : Set (Fin 2 → ℝ)} (hScmp : IsCompact S) (hSconv : Convex ℝ S)
    (hS0 : (0 : Fin 2 → ℝ) ∈ S) (hSpos : S ⊆ positiveOrthant 2)
    {K : Set (Fin 2 → ℂ)} (hK : IsCompact K)
    (hKconv : IsAlgConvex (polyCone (coneOfSet S) (ConvexCone.subset_hull hS0)) K) :
    ∃ B₀ ≤ polyCone (coneOfSet S) (ConvexCone.subset_hull hS0),
      IsFGMonomialAlgebra B₀ ∧ IsCompact (algHull B₀ K) := by
  let Γ := coneOfSet S; have h0 : (0 : Fin 2 → ℝ) ∈ Γ := ConvexCone.subset_hull hS0
  have hΓ : IsExponentCone Γ := isExponentCone_coneOfSet hS0 hSpos
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨Algebra.adjoin ℂ ∅, Algebra.adjoin_le (by simp),
      ⟨0, Fin.elim0, by simp⟩, isCompact_algHull_empty _⟩
  · have hint : (interior (Γ : Set (Fin 2 → ℝ))).Nonempty :=
      nonempty_interior_of_isAlgConvex hΓ hKne hK hKconv
    by_cases he0 : Pi.single (0 : Fin 2) (1 : ℝ) ∈ Γ <;>
      by_cases he1 : Pi.single (1 : Fin 2) (1 : ℝ) ∈ Γ
    · have hsingle (j : Fin 2) (t : ℝ) (ht : 0 ≤ t) : t • Pi.single j (1 : ℝ) ∈ Γ := by
        rcases ht.eq_or_lt with rfl | htp
        · simpa using h0
        · fin_cases j <;> exact Γ.smul_mem htp (by assumption)
      have hΓ_eq : (Γ : Set (Fin 2 → ℝ)) = positiveOrthant 2 :=
        le_antisymm hΓ.subset_positiveOrthant fun x hx ↦ by
          rw [show x = x 0 • Pi.single (0 : Fin 2) (1 : ℝ) + x 1 • Pi.single (1 : Fin 2) (1 : ℝ) by
            ext i; fin_cases i <;> simp]
          exact Γ.add_mem (hsingle 0 (x 0) (hx 0)) (hsingle 1 (x 1) (hx 1))
      exact ⟨polyCone Γ h0, le_rfl, fg_polyCone_of_isRationalPolyhedralCone hΓ
        (isRationalPolyhedralCone_positiveOrthant_two hΓ_eq), by rw [hKconv]; exact hK⟩
    · exact dimtwo_finite_stage_one_axis hΓ hint 0 1 (by decide) he0 he1 hK hKconv
    · exact dimtwo_finite_stage_one_axis hΓ hint 1 0 (by decide) he1 he0 hK hKconv
    · have hex_ax (j k : Fin 2) (hjk : j ≠ k) {z : Fin 2 → ℂ} (hzK : z ∈ K) (hzj : z j = 0) :
          Pi.single k (1 : ℝ) ∈ Γ := by
        obtain ⟨β, hβ, hβz⟩ := mem_goodLocusCone_iff.1
          (subset_goodLocus_of_isAlgConvex hΓ hK hKconv hzK)
        have hβj : β j = 0 := by
          by_contra hne0; apply hβz
          rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hzj, hne0])
        have hpos : (0 : ℝ) < (β k : ℝ) + 1 := by positivity
        have hsmul := Γ.smul_mem (inv_pos.2 hpos) ((mem_goodExponentsCone_iff.1 hβ).2 k)
        rwa [show (((β k : ℝ) + 1)⁻¹) • toRealVec (β + Finsupp.single k 1) =
          Pi.single k (1 : ℝ) by
          ext i; rcases eq_or_ne i k with rfl | hik
          · simp [toRealVec_add, toRealVec_single_one, inv_mul_cancel₀ hpos.ne']
          · have hij : i = j := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
            subst hij; simp [toRealVec_add, toRealVec_single_one, hβj, hik]] at hsmul
      refine (torus_corona_certificate_and_finite_stage hSig hScmp hSconv hS0 hSpos hint hK
        (fun z hzK j hzj ↦ by
          fin_cases j
          · exact he1 (hex_ax 0 1 (by decide) hzK hzj)
          · exact he0 (hex_ax 1 0 (by decide) hzK hzj)) hKconv).2

end DimensionTwo

/-! ### Example 5.9: Non-Closed Two-Dimensional Cone -/

section NonclosedConeExample

/-- The compact `S`-convex set `{z ∈ ℂ² : |z₁ - 2| ≤ 1/2, |z₁² z₂| ≤ 1}` for the non-closed
cone `ℝ₊ S`. -/
def nonclosedBidiscSet : Set (Fin 2 → ℂ) :=
  {z : Fin 2 → ℂ | ‖z 0 - 2‖ ≤ 1 / 2 ∧ ‖z 0 ^ 2 * z 1‖ ≤ 1}

/-- The compact set `nonclosedBidiscSet` is compact in `ℂ²`. -/
theorem isCompact_nonclosedBidiscSet : IsCompact nonclosedBidiscSet := by
  have hclosed : IsClosed nonclosedBidiscSet := by
    rw [show nonclosedBidiscSet = {z : Fin 2 → ℂ | ‖z 0 - 2‖ ≤ 1 / 2} ∩
        {z : Fin 2 → ℂ | ‖z 0 ^ 2 * z 1‖ ≤ 1} by ext z; simp [nonclosedBidiscSet]]
    exact (isClosed_le ((continuous_apply 0).sub continuous_const).norm continuous_const).inter
      (isClosed_le (((continuous_apply 0).pow 2).mul (continuous_apply 1)).norm continuous_const)
  refine isCompact_of_isClosed_coord_le hclosed (R := 3) (by norm_num) fun z hz i ↦ ?_
  have hz0_le : ‖z 0‖ ≤ 5 / 2 := by
    have h := norm_sub_norm_le (z 0) 2; norm_num at h; linarith [hz.1]
  have hz0_ge : 3 / 2 ≤ ‖z 0‖ := by
    have h := norm_sub_norm_le (2 : ℂ) (z 0); rw [norm_sub_rev] at h; norm_num at h; linarith [hz.1]
  have hz1_le : ‖z 1‖ ≤ 4 / 9 := by
    have hprod := hz.2; rw [norm_mul, norm_pow] at hprod
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) hz0_ge 2, norm_nonneg (z 1)]
  fin_cases i
  · exact hz0_le.trans (by norm_num)
  · exact hz1_le.trans (by norm_num)

/-- `nonclosedBidiscSet` is `S`-convex for `S = nonclosedRaySet`. -/
theorem isAlgConvex_nonclosedBidiscSet :
    IsAlgConvex
      (polyCone (coneOfSet nonclosedRaySet) (ConvexCone.subset_hull zero_mem_nonclosedRaySet))
      nonclosedBidiscSet := by
  let g : Fin 2 → (Fin 2 →₀ ℕ) :=
    ![Finsupp.single 0 1, 2 • Finsupp.single 0 1 + Finsupp.single 1 1]
  refine isAlgConvex_of_monomialMap_preimage (g := g) (fun i ↦ ?_)
    ((TauCeti.isPolynomiallyConvex_setOfPred_norm_eval_le (X 0 - C 2) (1 / 2)).inter
      (TauCeti.isPolynomiallyConvex_setOfPred_norm_eval_le (X 1) 1)) ?_
  · rw [← SetLike.mem_coe, coneOfSet_nonclosedRaySet]; fin_cases i <;> (right; simp [g])
  · ext z; simp [nonclosedBidiscSet, monomialMap_apply, g, eval_monomial, Fin.prod_univ_two]

/-- `nonclosedBidiscSet` meets the hyperplane `{z₂ = 0}` at `(2, 0)`. -/
theorem exists_mem_nonclosedBidiscSet_coord_one_zero :
    ∃ z ∈ nonclosedBidiscSet, z 1 = 0 :=
  ⟨![2, 0], ⟨by simp, by simp⟩, rfl⟩

/-- **Example 5.9**: Assuming `SigurdardottirTorusOkaWeilProp`, the
Oka--Weil property for `𝒫^S` holds on `nonclosedBidiscSet`. -/
theorem hasOkaWeilProperty_nonclosedBidiscSet (hSig : SigurdardottirTorusOkaWeilProp) :
    HasOkaWeilProperty (coneOfSet nonclosedRaySet)
      (ConvexCone.subset_hull zero_mem_nonclosedRaySet) nonclosedBidiscSet := by
  have hSpos : nonclosedRaySet ⊆ positiveOrthant 2 :=
    fun _ hx i ↦ by fin_cases i; exacts [hx.1, hx.2.2.1]
  obtain ⟨B₀, hB₀_le, hB₀_fg, hB₀_cpt⟩ := dimtwo_finite_stage hSig isCompact_nonclosedRaySet
    convex_nonclosedRaySet zero_mem_nonclosedRaySet hSpos isCompact_nonclosedBidiscSet
    isAlgConvex_nonclosedBidiscSet
  exact hasOkaWeilProperty_of_exists_fg_compact_algHull
    (isExponentCone_coneOfSet zero_mem_nonclosedRaySet hSpos) isCompact_nonclosedBidiscSet
    isAlgConvex_nonclosedBidiscSet ⟨B₀, hB₀_fg, hB₀_le, hB₀_cpt⟩

end NonclosedConeExample

/-! ### Proposition 5.10: Restriction to Coordinate Subspaces -/

section FaceRestriction

variable {n : ℕ}

private noncomputable def embedComplexFinset (J : Finset (Fin n)) (w : Fin J.card → ℂ) :
    Fin n → ℂ :=
  fun i ↦ if hi : i ∈ J then w (J.equivFin ⟨i, hi⟩) else 0

private noncomputable def restrictPolyFinset (J : Finset (Fin n)) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin J.card) ℂ :=
  MvPolynomial.aeval fun i : Fin n ↦ if hi : i ∈ J then X (J.equivFin ⟨i, hi⟩) else 0

private lemma coordProjFinset_embedComplexFinset (J : Finset (Fin n)) (w : Fin J.card → ℂ) :
    coordProjFinset J (embedComplexFinset J w) = w := by
  ext j; simp [embedComplexFinset]

private lemma embedComplexFinset_coordProjFinset_of_zero {J : Finset (Fin n)}
    {z : Fin n → ℂ} (hz : ∀ i ∉ J, z i = 0) :
    embedComplexFinset J (coordProjFinset J z) = z := by
  ext i; by_cases hi : i ∈ J <;> simp [embedComplexFinset, hi, hz]

private lemma differentiable_embedComplexFinset (J : Finset (Fin n)) :
    Differentiable ℂ (embedComplexFinset J) :=
  differentiable_pi.2 fun i ↦ by
    by_cases hi : i ∈ J
    · rw [show (fun w ↦ embedComplexFinset J w i) = fun w ↦ w (J.equivFin ⟨i, hi⟩) by
        ext w; simp [embedComplexFinset, hi]]
      exact differentiable_pi.1 differentiable_id _
    · simp [embedComplexFinset, hi]

private lemma eval_restrictPolyFinset (J : Finset (Fin n)) (p : MvPolynomial (Fin n) ℂ)
    (w : Fin J.card → ℂ) :
    eval w (restrictPolyFinset J p) = eval (embedComplexFinset J w) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [restrictPolyFinset]
  | add p q ihp ihq => rw [map_add, map_add, ihp, ihq, map_add]
  | mul_X p i ih =>
    rw [map_mul, map_mul, ih]
    by_cases hi : i ∈ J <;> simp [restrictPolyFinset, hi, embedComplexFinset]

private lemma restrictPolyFinset_monomial (J : Finset (Fin n)) (γ : Fin n →₀ ℕ) (c : ℂ) :
    restrictPolyFinset J (monomial γ c) =
      if _h : ∀ i ∉ J, γ i = 0 then
        monomial (γ.comapDomain (fun j : Fin J.card ↦ (J.equivFin.symm j).1)
          (Subtype.val_injective.comp J.equivFin.symm.injective).injOn) c
      else 0 := by
  induction γ using Finsupp.induction with
  | zero =>
    have h0 : ∀ i ∉ J, (0 : Fin n →₀ ℕ) i = 0 := fun _ _ ↦ rfl
    rw [dite_eq_left h0]; ext α; simp [restrictPolyFinset, Finsupp.comapDomain_zero]
  | single_add i k γ' _ hk0 ih =>
    rw [show monomial (Finsupp.single i k + γ') c =
        (X i ^ k : MvPolynomial (Fin n) ℂ) * monomial γ' c by
      rw [X, monomial_pow, one_pow, monomial_mul_monomial, one_mul]; congr 1; ext j; simp,
      map_mul, map_pow, ih]
    have hXi : restrictPolyFinset J (X i) =
        if hi : i ∈ J then (X (J.equivFin ⟨i, hi⟩) : MvPolynomial (Fin J.card) ℂ) else 0 := by
      simp [restrictPolyFinset]
    by_cases hiJ : i ∈ J
    · rw [hXi, dite_eq_left hiJ]; by_cases hγ' : ∀ l ∉ J, γ' l = 0
      · have htot : ∀ l ∉ J, (Finsupp.single i k + γ') l = 0 := fun l hl ↦ by
          simp [Finsupp.single_eq_of_ne (fun h : l = i ↦ hl (h ▸ hiJ)), hγ' l hl]
        rw [dite_eq_left hγ', dite_eq_left htot, X, monomial_pow, one_pow,
          monomial_mul_monomial, one_mul]
        congr 2; ext j
        have hiff : i = (J.equivFin.symm j).1 ↔ J.equivFin ⟨i, hiJ⟩ = j :=
          ⟨fun h ↦ J.equivFin.symm.injective (Subtype.ext (by simp [h])), fun h ↦ by simp [← h]⟩
        simp [Finsupp.comapDomain_apply, Finsupp.single_apply, hiff]
      · have htot : ¬ ∀ l ∉ J, (Finsupp.single i k + γ') l = 0 := fun h ↦ hγ' fun l hl ↦ by
          simpa [Finsupp.single_eq_of_ne (fun h' : l = i ↦ hl (h' ▸ hiJ))] using h l hl
        rw [dite_eq_right hγ', dite_eq_right htot, mul_zero]
    · rw [hXi, dite_eq_right hiJ, zero_pow hk0, zero_mul,
        dite_eq_right (fun h ↦ by have := h i hiJ; simp [hk0] at this)]

private lemma restrictPolyFinset_mem_polyCone {J : Finset (Fin n)} {S : Set (Fin n → ℝ)}
    (hSconv : Convex ℝ S) (hS0 : (0 : Fin n → ℝ) ∈ S) {p : MvPolynomial (Fin n) ℂ}
    (hp : p ∈ polyCone (coneOfSet S) (ConvexCone.subset_hull hS0)) :
    restrictPolyFinset J p ∈
      polyCone (coneOfSet (sliceSet J S)) (ConvexCone.subset_hull (zero_mem_sliceSet hS0)) := by
  refine mem_polyCone_iff.2 fun α hα ↦ ?_
  rw [p.as_sum, map_sum] at hα
  obtain ⟨γ, hγp, hαγ⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hα)
  rw [restrictPolyFinset_monomial] at hαγ; split_ifs at hαγ with hsupp
  · rw [support_monomial] at hαγ; split_ifs at hαγ with hc0
    · simp at hαγ
    · simp only [Finset.mem_singleton] at hαγ
      rw [hαγ, mem_coneOfSet_sliceSet_iff hSconv hS0, ← toRealVec_embedFinsuppFinset,
        embedFinsuppFinset_comapDomain J γ hsupp]
      exact (mem_polyCone_iff.1 hp) _ hγp
  · rw [support_zero] at hαγ; exact (Finset.notMem_empty α hαγ).elim

/-- The Oka--Weil property holds for every compact `T`-convex set in dimension `m ≤ 2`. -/
theorem hasOkaWeilProperty_dim_le_two (hSig : SigurdardottirTorusOkaWeilProp) {m : ℕ}
    (hm : m ≤ 2) {T : Set (Fin m → ℝ)} (hTcmp : IsCompact T) (hTconv : Convex ℝ T)
    (hT0 : (0 : Fin m → ℝ) ∈ T) (hTpos : T ⊆ positiveOrthant m)
    {L : Set (Fin m → ℂ)} (hL : IsCompact L)
    (hLconv : IsAlgConvex (polyCone (coneOfSet T) (ConvexCone.subset_hull hT0)) L) :
    HasOkaWeilProperty (coneOfSet T) (ConvexCone.subset_hull hT0) L := by
  rcases L.eq_empty_or_nonempty with rfl | hLne
  · intro Ω f _ _ _ ε _; exact ⟨0, (polyCone _ _).zero_mem, by simp⟩
  · rcases m with _ | _ | _ | m
    · intro Ω f _ _ _ ε hε; obtain ⟨z₀, _⟩ := hLne
      exact ⟨C (f z₀), (polyCone _ _).algebraMap_mem (f z₀),
        fun z _ ↦ by rw [Subsingleton.elim z z₀]; simp [hε]⟩
    · let Γ := coneOfSet T; have h0 : (0 : Fin 1 → ℝ) ∈ Γ := ConvexCone.subset_hull hT0
      have hΓ : IsExponentCone Γ := isExponentCone_coneOfSet hT0 hTpos
      by_cases hall0 : ∀ x : Fin 1 → ℝ, x ∈ Γ → x = 0
      · refine (rational_polyhedral_oka_weil_poly hΓ ⟨0, Fin.elim0, ?_⟩ hL).2 hLconv
        ext x; refine ⟨fun hx ↦ hall0 x hx ▸ ConvexCone.subset_hull (Or.inl rfl),
          fun hx ↦ (ConvexCone.hull_min (C := Γ) fun y hy ↦ by
            rcases hy with rfl | ⟨k, _⟩
            · exact h0
            · exact k.elim0) hx⟩
      · push Not at hall0; obtain ⟨y, hyΓ, hyne⟩ := hall0
        have hy0 : 0 < y 0 := lt_of_le_of_ne (hΓ.subset_positiveOrthant hyΓ 0)
          fun h ↦ hyne (by ext i; fin_cases i; exact h.symm)
        have h1_mem : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ Γ := by
          convert Γ.smul_mem (inv_pos.2 hy0) hyΓ using 1
          ext i; fin_cases i; simp [inv_mul_cancel₀ hy0.ne']
        refine (rational_polyhedral_oka_weil_poly hΓ ⟨1, fun _ _ ↦ 1, ?_⟩ hL).2 hLconv
        ext x
        refine ⟨fun hx ↦ ?_,
          fun hx ↦ (ConvexCone.hull_min (C := Γ) fun z hz ↦ by
            rcases hz with rfl | ⟨_, rfl⟩
            · exact h0
            · simpa using h1_mem) hx⟩
        rcases (hΓ.subset_positiveOrthant hx 0).eq_or_lt with hx0 | hx0p
        · rw [show x = 0 by ext i; fin_cases i; exact hx0.symm]
          exact ConvexCone.subset_hull (Or.inl rfl)
        · rw [show x = x 0 • (fun _ : Fin 1 ↦ ((1 : ℚ) : ℝ)) by ext i; fin_cases i; simp]
          exact (ConvexCone.hull ℝ (insert (0 : Fin 1 → ℝ)
            (Set.range fun l i ↦ (((fun _ _ ↦ (1 : ℚ)) : Fin 1 → Fin 1 → ℚ) l i : ℝ)))).smul_mem
            hx0p (ConvexCone.subset_hull (Or.inr ⟨0, rfl⟩))
    · obtain ⟨B₀, hB₀_le, hB₀_fg, hB₀_cpt⟩ :=
        dimtwo_finite_stage hSig hTcmp hTconv hT0 hTpos hL hLconv
      exact hasOkaWeilProperty_of_exists_fg_compact_algHull
        (isExponentCone_coneOfSet hT0 hTpos) hL hLconv ⟨B₀, hB₀_fg, hB₀_le, hB₀_cpt⟩
    · omega

/-- **Proposition 5.10**: Let `S ⊆ ℝ₊ⁿ` be compact convex with `0 ∈ S`,
`J ⊆ {1, …, n}` (generalizing `J.Nonempty`), and `K ⊆ ℂ^J` compact and `S`-convex. Then:
1. `pr_J(K)` is `S_J`-convex in `ℂ^{|J|}`;
2. if the Oka--Weil property for `𝒫^{S_J}` holds on `pr_J(K)`, then the Oka--Weil property for
   `𝒫^S` holds on `K` in `ℂⁿ`;
3. in particular, assuming `SigurdardottirTorusOkaWeilProp`, if `|J| ≤ 2`, then the Oka--Weil
   property for `𝒫^S` holds on `K` in `ℂⁿ`. -/
theorem face_restriction_convex_and_okaWeil {S : Set (Fin n → ℝ)} (hScmp : IsCompact S)
    (hSconv : Convex ℝ S) (hS0 : (0 : Fin n → ℝ) ∈ S) (hSpos : S ⊆ positiveOrthant n)
    {J : Finset (Fin n)}
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hKface : K ⊆ {z : Fin n → ℂ | ∀ i ∉ J, z i = 0})
    (hKconv : IsAlgConvex (polyCone (coneOfSet S) (ConvexCone.subset_hull hS0)) K) :
    IsAlgConvex (polyCone (coneOfSet (sliceSet J S))
      (ConvexCone.subset_hull (zero_mem_sliceSet hS0))) (coordProjFinset J '' K) ∧
    (HasOkaWeilProperty (coneOfSet (sliceSet J S))
      (ConvexCone.subset_hull (zero_mem_sliceSet hS0)) (coordProjFinset J '' K) →
      HasOkaWeilProperty (coneOfSet S) (ConvexCone.subset_hull hS0) K) ∧
    (SigurdardottirTorusOkaWeilProp → J.card ≤ 2 →
      HasOkaWeilProperty (coneOfSet S) (ConvexCone.subset_hull hS0) K) := by
  let SJ := sliceSet J S
  have hSJ0 : (0 : Fin J.card → ℝ) ∈ SJ := zero_mem_sliceSet hS0
  have hconv_J : IsAlgConvex (polyCone (coneOfSet SJ) (ConvexCone.subset_hull hSJ0))
      (coordProjFinset J '' K) := by
    refine (subset_algHull _ _).antisymm' fun w hw ↦
      ⟨embedComplexFinset J w, ?_, coordProjFinset_embedComplexFinset J w⟩
    rw [← hKconv, mem_algHull_iff]; intro p hp c hc
    rw [← eval_restrictPolyFinset J p w]
    refine (mem_algHull_iff.1 hw) (restrictPolyFinset J p)
      (restrictPolyFinset_mem_polyCone (J := J) hSconv hS0 hp) c ?_
    rintro _ ⟨z, hzK, rfl⟩
    rw [eval_restrictPolyFinset, embedComplexFinset_coordProjFinset_of_zero (hKface hzK)]
    exact hc z hzK
  have how_imp : HasOkaWeilProperty (coneOfSet SJ) (ConvexCone.subset_hull hSJ0)
      (coordProjFinset J '' K) →
      HasOkaWeilProperty (coneOfSet S) (ConvexCone.subset_hull hS0) K := by
    intro howJ Ω f hΩ hKΩ hf ε hε
    obtain ⟨Q, hQ_mem, hQ_app⟩ := howJ (embedComplexFinset J ⁻¹' Ω) (f ∘ embedComplexFinset J)
      (hΩ.preimage (differentiable_embedComplexFinset J).continuous)
      (by rintro _ ⟨z, hzK, rfl⟩; change embedComplexFinset J (coordProjFinset J z) ∈ Ω
          rw [embedComplexFinset_coordProjFinset_of_zero (hKface hzK)]; exact hKΩ hzK)
      (hf.comp (differentiable_embedComplexFinset J).differentiableOn (Set.mapsTo_preimage _ _))
      ε hε
    refine ⟨liftPolyFinset J Q, liftPolyFinset_mem_polyCone hSconv hS0 hQ_mem, fun z hzK ↦ ?_⟩
    have hpt := hQ_app (coordProjFinset J z) ⟨z, hzK, rfl⟩
    simp only [Function.comp_apply, embedComplexFinset_coordProjFinset_of_zero (hKface hzK)] at hpt
    rwa [eval_liftPolyFinset]
  exact ⟨hconv_J, how_imp, fun hSig hJcard ↦ how_imp (hasOkaWeilProperty_dim_le_two hSig hJcard
    (isCompact_sliceSet hScmp) (convex_sliceSet hSconv) hSJ0
    (sliceSet_subset_positiveOrthant hSpos)
    (hK.image (continuous_pi fun j ↦ continuous_apply (J.equivFin.symm j).1)) hconv_J)⟩

end FaceRestriction

end Papers.arxiv_2610_21181
