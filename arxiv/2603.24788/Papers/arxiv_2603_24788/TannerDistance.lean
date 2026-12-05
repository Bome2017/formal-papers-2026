module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swastik Kopparty, Itzhak Tamo, "Algebraic
   Expander Codes", arXiv:2603.24788 (v1), https://arxiv.org/abs/2603.24788. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24788.SpectralExpansion
public import Papers.arxiv_2603_24788.AffineOrbitCode
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Data.Fintype.Card

/-!
# Bipartite Expander Mixing and Tanner Minimum Distance Bound

This module formalizes the bipartite expander mixing lemma and Tanner expander-code minimum
distance bound used in Sections 3–5 of Swastik Kopparty and Itzhak Tamo,
*Algebraic Expander Codes* (`arXiv:2603.24788v1`):

- **Bipartite Expander Mixing Lemma** (`bipartite_expander_mixing_le`): bounds edges between
  left subset `L ⊆ A/G` and right subset `R ⊆ A/H` by `(α * β + σ₂(T) * √(α * β)) * |A|`.
- **Tanner expander minimum distance bound** (`tanner_hammingMinDist_ge` and
  `evalCode_hammingMinDist_expander_ge`): proves relative minimum distance at least
  `δ_L * δ_R - σ₂(T) * √(δ_L * δ_R)` when left and right local codes have relative distances
  `δ_L` and `δ_R`.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2603_24788

open Polynomial

/-! ### Bipartite Tanner Expander-Code Minimum Distance Bound -/

section TannerExpanderBound

private lemma biAdjMatrix_row_sum {A : Type*} [Group A] [Fintype A]
    (G H : Subgroup A) [Fintype (RightCosetSpace H)] [Fintype G] (u : RightCosetSpace G) :
    ∑ z : RightCosetSpace H, biAdjMatrix G H u z = (Fintype.card G : ℝ) := by
  classical
  have h1 := sum_biAdjMatrix_right G H (fun _ ↦ (1 : ℝ)) u
  obtain ⟨j, rfl⟩ := Quotient.exists_rep u
  simp only [mul_one] at h1; rw [h1, sum_rightCoset_fiber]; simp

private lemma biAdjMatrix_col_sum {A : Type*} [Group A] [Fintype A]
    (G H : Subgroup A) [Fintype (RightCosetSpace G)] [Fintype H] (z : RightCosetSpace H) :
    ∑ u : RightCosetSpace G, biAdjMatrix G H u z = (Fintype.card H : ℝ) := by
  classical
  have h1 := sum_biAdjMatrix_left G H (fun _ ↦ (1 : ℝ)) z
  obtain ⟨j, rfl⟩ := Quotient.exists_rep z
  simp only [mul_one] at h1; rw [h1, sum_rightCoset_fiber]; simp

private lemma card_eq_card_rightCosetSpace_mul {A : Type*} [Group A] [Fintype A]
    (K : Subgroup A) [Fintype (RightCosetSpace K)] [Fintype K] :
    Fintype.card A = Fintype.card (RightCosetSpace K) * Fintype.card K := by
  classical
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
    (f := Quotient.mk (QuotientGroup.rightRel K)) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _]
  have hfiber : ∀ u : RightCosetSpace K,
      (Finset.univ.filter fun φ : A ↦ Quotient.mk (QuotientGroup.rightRel K) φ = u).card =
        Fintype.card K := by
    intro u; obtain ⟨j, rfl⟩ := Quotient.exists_rep u
    have hsum := sum_rightCoset_fiber K j (fun _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
    exact_mod_cast hsum
  simp [hfiber]

private lemma indicator_orth_norm_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : (0 : ℝ) < Fintype.card ι) (S : Finset ι) :
    ‖(WithLp.toLp 2 fun i : ι ↦
      (if i ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (Fintype.card ι : ℝ) :
        EuclideanSpace ℝ ι)‖ ^ 2 ≤ (S.card : ℝ) := by
  let α : ℝ := (S.card : ℝ) / (Fintype.card ι : ℝ)
  have hα_nonneg : 0 ≤ α := by dsimp only [α]; positivity
  rw [EuclideanSpace.norm_sq_eq]
  have hsumS : ∑ i : ι, (if i ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by simp
  have hcalc : ∑ i : ι, ‖(if i ∈ S then (1 : ℝ) else 0) - α‖ ^ 2 = (S.card : ℝ) * (1 - α) := by
    calc ∑ i : ι, ‖(if i ∈ S then (1 : ℝ) else 0) - α‖ ^ 2
        = ∑ i : ι, ((if i ∈ S then (1 : ℝ) else 0) -
            2 * α * (if i ∈ S then (1 : ℝ) else 0) + α ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]; split_ifs <;> ring
      _ = (S.card : ℝ) - 2 * α * (S.card : ℝ) + (Fintype.card ι : ℝ) * α ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumS]
          simp [nsmul_eq_mul]
      _ = (S.card : ℝ) * (1 - α) := by dsimp only [α]; field_simp [hι.ne']; ring
  rw [hcalc]; nlinarith

/-- Bipartite Expander Mixing Lemma for `cosetGraph G H`: for subsets `L ⊆ A/G` and `R ⊆ A/H`
of densities `α = |L| / |A/G|` and `β = |R| / |A/H|`, the number of `φ ∈ A` with `G φ ∈ L`
and `H φ ∈ R` is at most `(α * β + σ₂(T) * √(α * β)) * |A|`. -/
theorem bipartite_expander_mixing_le {A : Type*} [Group A] [Fintype A]
    (G H : Subgroup A) [Fintype (RightCosetSpace G)] [Fintype (RightCosetSpace H)]
    [Fintype G] [Fintype H]
    [DecidableEq (RightCosetSpace G)] [DecidableEq (RightCosetSpace H)]
    (L : Finset (RightCosetSpace G)) (R : Finset (RightCosetSpace H)) :
    let α : ℝ := (L.card : ℝ) / (Fintype.card (RightCosetSpace G) : ℝ)
    let β : ℝ := (R.card : ℝ) / (Fintype.card (RightCosetSpace H) : ℝ)
    let σ₂ : ℝ := secondSingularValue (normBiAdjOp G H)
    ((Finset.univ.filter fun φ : A ↦
      Quotient.mk (QuotientGroup.rightRel G) φ ∈ L ∧
      Quotient.mk (QuotientGroup.rightRel H) φ ∈ R).card : ℝ) ≤
      (α * β + σ₂ * Real.sqrt (α * β)) * (Fintype.card A : ℝ) := by
  intro α β σ₂
  have hA_G := card_eq_card_rightCosetSpace_mul G
  have hA_H := card_eq_card_rightCosetSpace_mul H
  have hLG_pos : (0 : ℝ) < Fintype.card (RightCosetSpace G) :=
    Nat.cast_pos.mpr (Nat.pos_of_mul_pos_right (by rw [← hA_G]; exact Fintype.card_pos))
  have hRH_pos : (0 : ℝ) < Fintype.card (RightCosetSpace H) :=
    Nat.cast_pos.mpr (Nat.pos_of_mul_pos_right (by rw [← hA_H]; exact Fintype.card_pos))
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hH_pos : (0 : ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
  let fL : EuclideanSpace ℝ (RightCosetSpace G) :=
    WithLp.toLp 2 fun u ↦ if u ∈ L then (1 : ℝ) else 0
  let fR : EuclideanSpace ℝ (RightCosetSpace H) :=
    WithLp.toLp 2 fun z ↦ if z ∈ R then (1 : ℝ) else 0
  let uL : EuclideanSpace ℝ (RightCosetSpace G) := WithLp.toLp 2 fun u ↦ fL u - α
  let uR : EuclideanSpace ℝ (RightCosetSpace H) := WithLp.toLp 2 fun z ↦ fR z - β
  have huL_sum : ∑ u, uL u = 0 := by
    have hsumL : ∑ u : RightCosetSpace G, fL u = (L.card : ℝ) := by simp [fL]
    simp only [uL, Finset.sum_sub_distrib, hsumL, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, α]; rw [mul_div_cancel₀ _ hLG_pos.ne', sub_self]
  have huR_sum : ∑ z, uR z = 0 := by
    have hsumR : ∑ z : RightCosetSpace H, fR z = (R.card : ℝ) := by simp [fR]
    simp only [uR, Finset.sum_sub_distrib, hsumR, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, β]; rw [mul_div_cancel₀ _ hRH_pos.ne', sub_self]
  have huL_norm : ‖uL‖ ^ 2 ≤ (L.card : ℝ) := indicator_orth_norm_sq_le hLG_pos L
  have huR_norm : ‖uR‖ ^ 2 ≤ (R.card : ℝ) := indicator_orth_norm_sq_le hRH_pos R
  have hedge_eq :
      ((Finset.univ.filter fun φ : A ↦
        Quotient.mk (QuotientGroup.rightRel G) φ ∈ L ∧
        Quotient.mk (QuotientGroup.rightRel H) φ ∈ R).card : ℝ) =
      ∑ u : RightCosetSpace G, ∑ z : RightCosetSpace H,
        fL u * biAdjMatrix G H u z * fR z := by
    classical
    have hsum :
        ∑ u : RightCosetSpace G, ∑ z : RightCosetSpace H,
          fL u * biAdjMatrix G H u z * fR z =
        ∑ u ∈ L, ∑ z ∈ R, biAdjMatrix G H u z := by
      rw [← Finset.sum_subset (Finset.subset_univ L)]
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [← Finset.sum_subset (Finset.subset_univ R)]
        · exact Finset.sum_congr rfl fun z hz ↦ by simp [fL, fR, hu, hz]
        · intro z _ hz; simp [fR, hz]
      · intro u _ hu; simp [fL, hu]
    rw [hsum]
    have hpart :
        (Finset.univ.filter fun φ : A ↦
          Quotient.mk (QuotientGroup.rightRel G) φ ∈ L ∧
          Quotient.mk (QuotientGroup.rightRel H) φ ∈ R).card =
        ∑ u ∈ L, ∑ z ∈ R, (Finset.univ.filter fun φ : A ↦
          Quotient.mk (QuotientGroup.rightRel G) φ = u ∧
          Quotient.mk (QuotientGroup.rightRel H) φ = z).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Quotient.mk (QuotientGroup.rightRel G))
        (t := L) fun φ hφ ↦ (Finset.mem_filter.mp hφ).2.1]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.card_eq_sum_card_fiberwise (f := Quotient.mk (QuotientGroup.rightRel H))
        (t := R) fun φ hφ ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hφ).1).2.2]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      congr 1; ext φ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : Quotient.mk (QuotientGroup.rightRel G) φ = u <;>
        by_cases h2 : Quotient.mk (QuotientGroup.rightRel H) φ = z <;>
        simp [h1, h2, hu, hz]
    have hpartR :
        ((Finset.univ.filter fun φ : A ↦
          Quotient.mk (QuotientGroup.rightRel G) φ ∈ L ∧
          Quotient.mk (QuotientGroup.rightRel H) φ ∈ R).card : ℝ) =
        ∑ u ∈ L, ∑ z ∈ R, ((Finset.univ.filter fun φ : A ↦
          Quotient.mk (QuotientGroup.rightRel G) φ = u ∧
          Quotient.mk (QuotientGroup.rightRel H) φ = z).card : ℝ) := by exact_mod_cast hpart
    rw [hpartR]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    rw [biAdjMatrix_apply]; congr 2; ext φ; simp
  have hinner_decomp :
      ∑ u : RightCosetSpace G, ∑ z : RightCosetSpace H,
        fL u * biAdjMatrix G H u z * fR z =
        α * β * (Fintype.card A : ℝ) +
          Real.sqrt ((Fintype.card G : ℝ) * (Fintype.card H : ℝ)) *
            @inner ℝ _ _ uL (normBiAdjOp G H uR) := by
    have hsum_all :
        ∑ u : RightCosetSpace G, ∑ z : RightCosetSpace H, biAdjMatrix G H u z =
          (Fintype.card A : ℝ) := by
      simp_rw [biAdjMatrix_row_sum G H, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact_mod_cast hA_G.symm
    have h1 :
        ∑ u : RightCosetSpace G, ∑ z : RightCosetSpace H,
          fL u * biAdjMatrix G H u z * fR z =
          ∑ u : RightCosetSpace G, ∑ z : RightCosetSpace H,
            (uL u + α) * biAdjMatrix G H u z * (uR z + β) :=
      Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun z _ ↦ by simp [uL, uR]
    have h2 :
        ∑ u : RightCosetSpace G, ∑ z : RightCosetSpace H,
          (uL u + α) * biAdjMatrix G H u z * (uR z + β) =
        (∑ u : RightCosetSpace G, ∑ z : RightCosetSpace H, uL u * biAdjMatrix G H u z * uR z) +
          α * β * (Fintype.card A : ℝ) := by
      have hexpand : ∀ (u : RightCosetSpace G) (z : RightCosetSpace H),
          (uL u + α) * biAdjMatrix G H u z * (uR z + β) =
          uL u * biAdjMatrix G H u z * uR z + β * (uL u * biAdjMatrix G H u z) +
            α * (biAdjMatrix G H u z * uR z) + α * β * biAdjMatrix G H u z := fun _ _ ↦ by ring
      simp_rw [hexpand, Finset.sum_add_distrib]
      have hcross1 :
          ∑ u : RightCosetSpace G, ∑ z : RightCosetSpace H,
            β * (uL u * biAdjMatrix G H u z) = 0 := by
        simp_rw [← Finset.mul_sum, biAdjMatrix_row_sum G H, ← Finset.sum_mul, huL_sum,
          zero_mul, mul_zero]
      have hcross2 :
          ∑ u : RightCosetSpace G, ∑ z : RightCosetSpace H,
            α * (biAdjMatrix G H u z * uR z) = 0 := by
        rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul,
          biAdjMatrix_col_sum G H, ← Finset.mul_sum, huR_sum, mul_zero]
      have hconst_all :
          ∑ u : RightCosetSpace G, ∑ z : RightCosetSpace H,
            α * β * biAdjMatrix G H u z = α * β * (Fintype.card A : ℝ) := by
        simp_rw [← Finset.mul_sum]; rw [hsum_all]
      rw [hcross1, hcross2, hconst_all]; ring
    have h3 :
        Real.sqrt ((Fintype.card G : ℝ) * (Fintype.card H : ℝ)) *
            @inner ℝ _ _ uL (normBiAdjOp G H uR) =
          ∑ u : RightCosetSpace G, ∑ z : RightCosetSpace H, uL u * biAdjMatrix G H u z * uR z := by
      rw [PiLp.inner_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, normBiAdjOp_apply]
      have hc : Real.sqrt ((Fintype.card G : ℝ) * (Fintype.card H : ℝ)) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr (mul_pos hG_pos hH_pos)
      set s_val := Real.sqrt ((Fintype.card G : ℝ) * (Fintype.card H : ℝ))
      set S_row := ∑ z, biAdjMatrix G H u z * uR z
      have hcancel : s_val * (s_val⁻¹ * S_row * uL u) = uL u * S_row := by field_simp [hc]
      rw [hcancel, Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ ↦ by ring
    rw [h1, h2, h3, add_comm]
  have hcs : @inner ℝ _ _ uL (normBiAdjOp G H uR) ≤ σ₂ * (‖uL‖ * ‖uR‖) := by
    calc @inner ℝ _ _ uL (normBiAdjOp G H uR)
        ≤ ‖uL‖ * ‖normBiAdjOp G H uR‖ := real_inner_le_norm _ _
      _ ≤ ‖uL‖ * (σ₂ * ‖uR‖) := mul_le_mul_of_nonneg_left
          (norm_apply_le_secondSingularValue_mul_norm (normBiAdjOp G H) huR_sum) (norm_nonneg _)
      _ = σ₂ * (‖uL‖ * ‖uR‖) := by ring
  have hsqrt_bound :
      Real.sqrt ((Fintype.card G : ℝ) * (Fintype.card H : ℝ)) * (σ₂ * (‖uL‖ * ‖uR‖)) ≤
        σ₂ * Real.sqrt (α * β) * (Fintype.card A : ℝ) := by
    have hmul : ‖uL‖ * ‖uR‖ ≤ Real.sqrt (L.card : ℝ) * Real.sqrt (R.card : ℝ) :=
      mul_le_mul (Real.le_sqrt_of_sq_le huL_norm) (Real.le_sqrt_of_sq_le huR_norm)
        (norm_nonneg _) (Real.sqrt_nonneg _)
    have hsq_eq :
        (Real.sqrt ((Fintype.card G : ℝ) * (Fintype.card H : ℝ)) *
          (Real.sqrt (L.card : ℝ) * Real.sqrt (R.card : ℝ))) ^ 2 =
        (Real.sqrt (α * β) * (Fintype.card A : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (by dsimp only [α, β]; positivity)]
      dsimp only [α, β]
      have hAG' : (Fintype.card A : ℝ) =
          (Fintype.card (RightCosetSpace G) : ℝ) * (Fintype.card G : ℝ) := by exact_mod_cast hA_G
      have hAH' : (Fintype.card A : ℝ) =
          (Fintype.card (RightCosetSpace H) : ℝ) * (Fintype.card H : ℝ) := by exact_mod_cast hA_H
      have hA2 : (Fintype.card A : ℝ) ^ 2 =
          ((Fintype.card (RightCosetSpace G) : ℝ) * (Fintype.card G : ℝ)) *
          ((Fintype.card (RightCosetSpace H) : ℝ) * (Fintype.card H : ℝ)) := by
        rw [sq, ← hAG', ← hAH']
      field_simp [hLG_pos.ne', hRH_pos.ne']; rw [hA2]; ring
    have heq_pos :
        Real.sqrt ((Fintype.card G : ℝ) * (Fintype.card H : ℝ)) *
          (Real.sqrt (L.card : ℝ) * Real.sqrt (R.card : ℝ)) =
        Real.sqrt (α * β) * (Fintype.card A : ℝ) :=
      (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq_eq
    calc Real.sqrt ((Fintype.card G : ℝ) * (Fintype.card H : ℝ)) * (σ₂ * (‖uL‖ * ‖uR‖))
        = σ₂ * (Real.sqrt ((Fintype.card G : ℝ) * (Fintype.card H : ℝ)) * (‖uL‖ * ‖uR‖)) := by ring
      _ ≤ σ₂ * (Real.sqrt ((Fintype.card G : ℝ) * (Fintype.card H : ℝ)) *
            (Real.sqrt (L.card : ℝ) * Real.sqrt (R.card : ℝ))) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hmul (Real.sqrt_nonneg _)) (secondSingularValue_nonneg _)
      _ = σ₂ * Real.sqrt (α * β) * (Fintype.card A : ℝ) := by rw [heq_pos, mul_assoc]
  rw [hedge_eq, hinner_decomp, add_mul]
  exact add_le_add (le_refl _)
    (le_trans (mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)) hsqrt_bound)

/-- Bipartite Tanner expander-code minimum distance bound (Section 3): if every nonzero
codeword `c ∈ C` restricts on every left coset `G φ` to have weight `≥ d_L` (`δ_L = d_L / |G|`)
and on every right coset `H φ` to have weight `≥ d_R` (`δ_R = d_R / |H|`), then
`δ_L * δ_R - σ₂(T) * √(δ_L * δ_R) ≤ hammingMinDist C / |A|`. -/
theorem tanner_hammingMinDist_ge {A F : Type*} [Group A] [Fintype A]
    [AddCommGroup F] [DecidableEq F]
    (G H : Subgroup A) [Fintype (RightCosetSpace G)] [Fintype (RightCosetSpace H)]
    [Fintype G] [Fintype H]
    (C : AddSubgroup (A → F)) (hC : C ≠ ⊥)
    {dL dR : ℕ} (hdL : 0 < dL) (hdR : 0 < dR)
    (hleft : ∀ c ∈ C, ∀ φ : A,
      (fun g : G ↦ c (g.1 * φ)) ≠ 0 → dL ≤ hammingNorm fun g : G ↦ c (g.1 * φ))
    (hright : ∀ c ∈ C, ∀ φ : A,
      (fun h : H ↦ c (h.1 * φ)) ≠ 0 → dR ≤ hammingNorm fun h : H ↦ c (h.1 * φ)) :
    let δL : ℝ := (dL : ℝ) / (Fintype.card G : ℝ)
    let δR : ℝ := (dR : ℝ) / (Fintype.card H : ℝ)
    let σ₂ : ℝ := secondSingularValue (normBiAdjOp G H)
    δL * δR - σ₂ * Real.sqrt (δL * δR) ≤
      (Set.hammingMinDist (C : Set (A → F)) : ℝ) / (Fintype.card A : ℝ) := by
  classical
  intro δL δR σ₂
  have hA_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hH_pos : (0 : ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
  have hdL_pos : (0 : ℝ) < dL := Nat.cast_pos.mpr hdL
  have hdR_pos : (0 : ℝ) < dR := Nat.cast_pos.mpr hdR
  obtain ⟨c, hc, hc0, hdist⟩ := Set.exists_hammingNorm_eq_hammingMinDist hC
  rw [← hdist]
  have hnorm_pos : 0 < hammingNorm c := hammingNorm_pos_iff.mpr hc0
  let E : Finset A := Finset.univ.filter fun φ : A ↦ c φ ≠ 0
  let L : Finset (RightCosetSpace G) := E.image (Quotient.mk (QuotientGroup.rightRel G))
  let R : Finset (RightCosetSpace H) := E.image (Quotient.mk (QuotientGroup.rightRel H))
  have hcoset_lb : ∀ (K : Subgroup A) [Fintype K] (dK : ℕ)
      (_ : ∀ φ : A, (fun k : K ↦ c (k.1 * φ)) ≠ 0 → dK ≤ hammingNorm fun k : K ↦ c (k.1 * φ)),
      (E.image (Quotient.mk (QuotientGroup.rightRel K))).card * dK ≤ E.card := by
    intro K _ dK hlocK
    let LK := E.image (Quotient.mk (QuotientGroup.rightRel K))
    rw [Finset.card_eq_sum_card_fiberwise fun φ hφ ↦
      (Finset.mem_image_of_mem (Quotient.mk (QuotientGroup.rightRel K)) hφ : _ ∈ LK)]
    calc LK.card * dK = ∑ _ ∈ LK, dK := by simp
      _ ≤ ∑ w ∈ LK, (E.filter fun φ ↦ Quotient.mk (QuotientGroup.rightRel K) φ = w).card := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          obtain ⟨φ, hφE, rfl⟩ := Finset.mem_image.mp hw
          have hcφ : c φ ≠ 0 := (Finset.mem_filter.mp hφE).2
          refine le_trans (hlocK φ fun h0 ↦ hcφ (by simpa using congrFun h0 1)) ?_
          refine Finset.card_le_card_of_injOn (fun k : K ↦ k.1 * φ) (fun k hk ↦ ?_)
            (fun k₁ _ k₂ _ h ↦ Subtype.ext (mul_right_cancel h))
          rw [Finset.mem_coe, Finset.mem_filter] at hk ⊢
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2⟩, Quotient.sound ?_⟩
          change QuotientGroup.rightRel K (k.1 * φ) φ
          rw [QuotientGroup.rightRel_apply, show φ * (k.1 * φ)⁻¹ = k.1⁻¹ by group]
          exact K.inv_mem k.2
  have hL_card : L.card * dL ≤ E.card := hcoset_lb G dL (hleft c hc)
  have hR_card : R.card * dR ≤ E.card := hcoset_lb H dR (hright c hc)
  have hE_sub : E ⊆ Finset.univ.filter fun φ : A ↦
      Quotient.mk (QuotientGroup.rightRel G) φ ∈ L ∧
      Quotient.mk (QuotientGroup.rightRel H) φ ∈ R := fun φ hφ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hφ,
      Finset.mem_image_of_mem _ hφ⟩
  have hmix := bipartite_expander_mixing_le G H L R
  dsimp only at hmix
  let α : ℝ := (L.card : ℝ) / (Fintype.card (RightCosetSpace G) : ℝ)
  let β : ℝ := (R.card : ℝ) / (Fintype.card (RightCosetSpace H) : ℝ)
  let δ : ℝ := (E.card : ℝ) / (Fintype.card A : ℝ)
  have hE_card : E.card = hammingNorm c := rfl
  have hδ_pos : 0 < δ := by dsimp only [δ]; rw [hE_card]; positivity
  have hA_G : (Fintype.card A : ℝ) =
      (Fintype.card (RightCosetSpace G) : ℝ) * (Fintype.card G : ℝ) := by
    exact_mod_cast card_eq_card_rightCosetSpace_mul G
  have hA_H : (Fintype.card A : ℝ) =
      (Fintype.card (RightCosetSpace H) : ℝ) * (Fintype.card H : ℝ) := by
    exact_mod_cast card_eq_card_rightCosetSpace_mul H
  have hα_le : α ≤ δ / δL := by
    have hL' : (L.card : ℝ) * (dL : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast hL_card
    have hLG_pos : (0 : ℝ) < Fintype.card (RightCosetSpace G) :=
      pos_of_mul_pos_left (by rw [← hA_G]; exact hA_pos) hG_pos.le
    have h_eq : δ / δL = (E.card : ℝ) / ((Fintype.card (RightCosetSpace G) : ℝ) * (dL : ℝ)) := by
      dsimp only [δ, δL]; rw [hA_G]; field_simp [hLG_pos.ne', hG_pos.ne', hdL_pos.ne']
    rw [h_eq]; dsimp only [α]; rw [div_le_div_iff₀ hLG_pos (mul_pos hLG_pos hdL_pos)]
    linarith [mul_le_mul_of_nonneg_right hL' hLG_pos.le]
  have hβ_le : β ≤ δ / δR := by
    have hR' : (R.card : ℝ) * (dR : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast hR_card
    have hRH_pos : (0 : ℝ) < Fintype.card (RightCosetSpace H) :=
      pos_of_mul_pos_left (by rw [← hA_H]; exact hA_pos) hH_pos.le
    have h_eq : δ / δR = (E.card : ℝ) / ((Fintype.card (RightCosetSpace H) : ℝ) * (dR : ℝ)) := by
      dsimp only [δ, δR]; rw [hA_H]; field_simp [hRH_pos.ne', hH_pos.ne', hdR_pos.ne']
    rw [h_eq]; dsimp only [β]; rw [div_le_div_iff₀ hRH_pos (mul_pos hRH_pos hdR_pos)]
    linarith [mul_le_mul_of_nonneg_right hR' hRH_pos.le]
  have hδL_pos : 0 < δL := div_pos hdL_pos hG_pos
  have hδR_pos : 0 < δR := div_pos hdR_pos hH_pos
  have hσ₂ : 0 ≤ σ₂ := secondSingularValue_nonneg _
  have hE_le : (E.card : ℝ) ≤ (α * β + σ₂ * Real.sqrt (α * β)) * (Fintype.card A : ℝ) :=
    le_trans (by exact_mod_cast Finset.card_le_card hE_sub) hmix
  have hδ_le : δ ≤ (δ / δL) * (δ / δR) + σ₂ * Real.sqrt ((δ / δL) * (δ / δR)) := by
    have h1 : δ ≤ α * β + σ₂ * Real.sqrt (α * β) := by dsimp only [δ]; rwa [div_le_iff₀ hA_pos]
    have h2 : α * β ≤ (δ / δL) * (δ / δR) :=
      mul_le_mul hα_le hβ_le (by dsimp only [β]; positivity) (div_nonneg hδ_pos.le hδL_pos.le)
    exact le_trans h1 (add_le_add h2 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) hσ₂))
  have hsqrt_id : Real.sqrt ((δ / δL) * (δ / δR)) = δ / Real.sqrt (δL * δR) := by
    rw [show (δ / δL) * (δ / δR) = δ ^ 2 / (δL * δR) by ring,
      Real.sqrt_div (sq_nonneg δ), Real.sqrt_sq hδ_pos.le]
  rw [hsqrt_id] at hδ_le
  have hdiv : 1 ≤ δ / (δL * δR) + σ₂ / Real.sqrt (δL * δR) :=
    le_of_mul_le_mul_left (by nlinarith [show δ * (δ / (δL * δR) + σ₂ / Real.sqrt (δL * δR)) =
      (δ / δL) * (δ / δR) + σ₂ * (δ / Real.sqrt (δL * δR)) by ring]) hδ_pos
  have hpos_prod : 0 < δL * δR := mul_pos hδL_pos hδR_pos
  have hsqrt_pos : 0 < Real.sqrt (δL * δR) := Real.sqrt_pos.mpr hpos_prod
  have h1 := mul_le_mul_of_nonneg_left hdiv hpos_prod.le
  rw [mul_one, mul_add, mul_div_cancel₀ _ hpos_prod.ne'] at h1
  have h2 : (δL * δR) * (σ₂ / Real.sqrt (δL * δR)) = σ₂ * Real.sqrt (δL * δR) := by
    nth_rw 1 [← Real.sq_sqrt hpos_prod.le]
    rw [sq, mul_assoc, mul_div_cancel₀ _ hsqrt_pos.ne', mul_comm]
  rw [h2] at h1; change δL * δR - σ₂ * Real.sqrt (δL * δR) ≤ δ; linarith

private lemma local_rs_coset_weight_ge {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {A K : Subgroup (F ≃ᵃ[F] F)} [Fintype K] [Fintype (K.subgroupOf A)]
    {α : F} (hα : ∀ ψ ∈ A, ψ α = α → ψ = 1) (hKA : K ≤ A)
    {u : F[X]} {r : ℝ} (hu_ceil : Nat.ceil (r * u.natDegree) ≤ Fintype.card K)
    {c : orbit A α → F} {φ : A}
    (hrs : cosetRestrict hKA α φ c ∈
      TauCeti.reedSolomonCode (fun k : K ↦ (k.1 * φ.1) α) (Nat.ceil (r * u.natDegree)))
    (hloc : (fun k' : K.subgroupOf A ↦ c (orbitEquiv hα (k'.1 * φ))) ≠ 0) :
    Fintype.card K - Nat.ceil (r * u.natDegree) + 1 ≤
      hammingNorm fun k' : K.subgroupOf A ↦ c (orbitEquiv hα (k'.1 * φ)) := by
  obtain ⟨p, hp_deg, hp_eval⟩ := TauCeti.mem_reedSolomonCode.mp hrs
  have hpt_eq : ∀ (k : K), cosetPoint hKA α φ k = orbitEquiv hα (⟨k.1, hKA k.2⟩ * φ) :=
    fun k ↦ Subtype.ext (by simp [coe_cosetPoint, orbitEquiv_apply])
  have hpos_ceil : 1 ≤ Nat.ceil (r * u.natDegree) := by
    by_contra h0; have hz : Nat.ceil (r * u.natDegree) = 0 := by omega
    rw [hz, TauCeti.reedSolomonCode_zero, Submodule.mem_bot] at hrs
    apply hloc; ext k'
    have hk0 := congrFun hrs ⟨k'.1.1, Subgroup.mem_subgroupOf.mp k'.2⟩
    rw [cosetRestrict_apply, hpt_eq] at hk0; exact hk0
  have heval_eq : TauCeti.grsEvalLinearMap (fun k : K ↦ (cosetPoint hKA α φ k : F)) 1
      (Nat.ceil (r * u.natDegree)) ⟨p, hp_deg⟩ =
      fun k : K ↦ c (orbitEquiv hα (⟨k.1, hKA k.2⟩ * φ)) := by
    ext k; have hpk := hp_eval k
    rw [cosetRestrict_apply, hpt_eq] at hpk; simpa [coe_cosetPoint] using hpk
  have hp_ne : (⟨p, hp_deg⟩ : Polynomial.degreeLT F (Nat.ceil (r * u.natDegree))) ≠ 0 := by
    intro hp0; apply hloc; ext k'
    have h0 := congrFun heval_eq ⟨k'.1.1, Subgroup.mem_subgroupOf.mp k'.2⟩
    rw [hp0, map_zero] at h0; simpa using h0.symm
  have hrs_lb := TauCeti.card_sub_add_one_le_hammingNorm_grsEvalLinearMap
    (injective_coe_cosetPoint hα hKA φ) 1 hpos_ceil hu_ceil hp_ne
  rw [heval_eq] at hrs_lb
  have hnorm_eq : hammingNorm (fun k : K ↦ c (orbitEquiv hα (⟨k.1, hKA k.2⟩ * φ))) =
      hammingNorm fun k' : K.subgroupOf A ↦ c (orbitEquiv hα (k'.1 * φ)) :=
    Finset.card_bij (fun k _ ↦ ⟨⟨k.1, hKA k.2⟩, Subgroup.mem_subgroupOf.mpr k.2⟩)
      (fun k hk ↦ by simpa using hk)
      (fun k₁ _ k₂ _ h ↦ Subtype.ext (congrArg (fun x ↦ x.1.1) h))
      (fun k' hk' ↦ ⟨⟨k'.1.1, Subgroup.mem_subgroupOf.mp k'.2⟩, by simpa using hk', by ext; rfl⟩)
  rwa [hnorm_eq] at hrs_lb

/-- Combinatorial distance lower bound for `evalCode A α g h r D` (Sections 3–5):
when `⌈r * deg(g)⌉ ≤ |G|` and `⌈r * deg(h)⌉ ≤ |H|`, setting
`δ_L = (|G| - ⌈r * deg(g)⌉ + 1) / |G|` and `δ_R = (|H| - ⌈r * deg(h)⌉ + 1) / |H|`,
the relative minimum distance of `evalCode A α g h r D` is at least
`δ_L * δ_R - σ₂(T) * √(δ_L * δ_R)`. -/
theorem evalCode_hammingMinDist_expander_ge {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {A G H : Subgroup (F ≃ᵃ[F] F)} [Fintype A] [Fintype G] [Fintype H]
    {α : F} (hα : ∀ ψ ∈ A, ψ α = α → ψ = 1) (hGA : G ≤ A) (hHA : H ≤ A)
    [Fintype (G.subgroupOf A)] [Fintype (H.subgroupOf A)]
    [Fintype (RightCosetSpace (G.subgroupOf A))] [Fintype (RightCosetSpace (H.subgroupOf A))]
    {g h : F[X]} {r : ℝ} (hg_inv : IsInvariantPoly G g) (hg_pos : 0 < g.natDegree)
    (hg_ceil : Nat.ceil (r * g.natDegree) ≤ Fintype.card G)
    (hh_inv : IsInvariantPoly H h) (hh_pos : 0 < h.natDegree)
    (hh_ceil : Nat.ceil (r * h.natDegree) ≤ Fintype.card H)
    {D : ℕ} (hne : evalCode A α g h r D ≠ ⊥) :
    let dL : ℕ := Fintype.card G - Nat.ceil (r * g.natDegree) + 1
    let dR : ℕ := Fintype.card H - Nat.ceil (r * h.natDegree) + 1
    let δL : ℝ := (dL : ℝ) / (Fintype.card G : ℝ)
    let δR : ℝ := (dR : ℝ) / (Fintype.card H : ℝ)
    let σ₂ : ℝ := secondSingularValue (normBiAdjOp (G.subgroupOf A) (H.subgroupOf A))
    δL * δR - σ₂ * Real.sqrt (δL * δR) ≤
      ((evalCode A α g h r D : Set (orbit A α → F)).hammingMinDist : ℝ) /
        (Fintype.card A : ℝ) := by
  classical
  intro dL dR δL δR σ₂
  let e : A ≃ orbit A α := orbitEquiv hα
  let pullHom : (orbit A α → F) →+ (A → F) :=
    { toFun := fun c ↦ c ∘ e, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let C_A : AddSubgroup (A → F) := (evalCode A α g h r D).toAddSubgroup.map pullHom
  have hinj_pull : ∀ c₁ ∈ (evalCode A α g h r D : Set (orbit A α → F)),
      ∀ c₂ ∈ (evalCode A α g h r D : Set (orbit A α → F)),
      c₁ ≠ c₂ → hammingDist (c₁ ∘ e) (c₂ ∘ e) = hammingDist c₁ c₂ := by
    intro c₁ _ c₂ _ _; simp only [hammingDist]
    refine Finset.card_bij (fun a _ ↦ e a) (fun a ha ↦ by simpa using ha)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun y hy ↦ ⟨e.symm y, by simpa using hy, e.apply_symm_apply y⟩)
  have hdist_eq : Set.hammingMinDist (C_A : Set (A → F)) =
      (evalCode A α g h r D : Set (orbit A α → F)).hammingMinDist :=
    Set.hammingMinDist_image (fun c : orbit A α → F ↦ c ∘ e) hinj_pull
  have hC_ne : C_A ≠ ⊥ := by
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    intro hbot
    have hcA_mem : c ∘ e ∈ C_A := ⟨c, hc, rfl⟩
    rw [hbot, AddSubgroup.mem_bot] at hcA_mem
    exact hc0 (by ext y; simpa [e] using congrFun hcA_mem (e.symm y))
  have hG_card : Fintype.card (G.subgroupOf A) = Fintype.card G :=
    Fintype.card_congr ⟨fun x ↦ ⟨x.1.1, Subgroup.mem_subgroupOf.mp x.2⟩,
      fun g ↦ ⟨⟨g.1, hGA g.2⟩, Subgroup.mem_subgroupOf.mpr g.2⟩,
      fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩
  have hH_card : Fintype.card (H.subgroupOf A) = Fintype.card H :=
    Fintype.card_congr ⟨fun x ↦ ⟨x.1.1, Subgroup.mem_subgroupOf.mp x.2⟩,
      fun h ↦ ⟨⟨h.1, hHA h.2⟩, Subgroup.mem_subgroupOf.mpr h.2⟩,
      fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩
  have hbound := tanner_hammingMinDist_ge (G.subgroupOf A) (H.subgroupOf A) C_A hC_ne
    (dL := dL) (dR := dR) (by dsimp only [dL]; omega) (by dsimp only [dR]; omega)
    (fun cA ⟨c, hc, hceq⟩ φ hloc ↦ by
      subst hceq
      exact local_rs_coset_weight_ge hα hGA hg_ceil
        (cosetRestrict_mem_reedSolomonCode_left hGA α hg_inv hg_pos r D hc φ) hloc)
    (fun cA ⟨c, hc, hceq⟩ φ hloc ↦ by
      subst hceq
      exact local_rs_coset_weight_ge hα hHA hh_ceil
        (cosetRestrict_mem_reedSolomonCode_right hHA α hh_inv hh_pos r D hc φ) hloc)
  dsimp only at hbound
  rwa [hdist_eq, hG_card, hH_card] at hbound

end TannerExpanderBound

end Papers.arxiv_2603_24788

end
