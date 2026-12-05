module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Lobsenz, "Density one for lattice
   point visibility along polynomials with at least two distinct roots", arXiv:2609.06309,
   https://arxiv.org/abs/2609.06309. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06309.FixedRatioSparsity
public import Papers.arxiv_2609_06309.Visibility
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic

import PaperLib.Combinatorics.Additive.ProgressionDensity
import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
import PaperLib.Probability.Exchangeability.AsymptoticDensity
import Mathlib.Analysis.Asymptotics.Lemmas
import Papers.arxiv_2609_06309.GcdCutoff

/-!
# Main Density-One Theorem for Lattice Point Visibility Along Polynomials

Combines the arithmetic reduction to reduced ratios `r / s` dividing `γ_F(a, h)`, the uniform
GCD cutoff bound, and the sparsity of fixed polynomial ratios to prove that every nonzero
integer polynomial `F ∈ ℤ[X]` with at least two distinct complex roots has visibility density
`D(F) = 1` (equivalently, `#Invisible_F(N) = o(N²)`).

## Main declarations

* `Papers.arxiv_2609_06309.reducedPairs`: reduced coprime pairs `(r, s)` with `1 ≤ r < s ≤ M`.
* `Papers.arxiv_2609_06309.boundedGcdRatioSet`: finite union `A_M(F)` of `A_{r/s}(F)` over
  reduced pairs `(r, s)` with `2 ≤ s ≤ M`.
* `Papers.arxiv_2609_06309.hasVisibilityDensity_one`: main theorem `HasVisibilityDensity F 1`.
* `Papers.arxiv_2609_06309.visibilityDensity_eq_one`: `visibilityDensity F = 1`.
* `Papers.arxiv_2609_06309.invisibleSet_card_div_sq_tendsto_zero`: `#Invisible_F(N) / N² → 0`.
* `Papers.arxiv_2609_06309.hasVisibilityDensity_one_of_two_roots`: root-pair formulation of the
  main theorem.

## Source correspondence

* `main_XIV.tex`, Section 1 (`\label{thm:main}`) and Section 5
  (Completion of the proof).
-/

@[expose] public section

open Filter Polynomial
open scoped Topology

namespace Papers.arxiv_2609_06309

/-- The finite set of coprime integer pairs `(r, s)` with `1 ≤ r < s ≤ M`. -/
def reducedPairs (M : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 2 M).biUnion fun s ↦
    ((Finset.Ioo 0 s).filter fun r ↦ Nat.Coprime r s).image fun r ↦ (r, s)

/-- Membership characterization for `reducedPairs`. -/
lemma mem_reducedPairs {M : ℕ} {p : ℕ × ℕ} :
    p ∈ reducedPairs M ↔ 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ M ∧ Nat.Coprime p.1 p.2 := by
  simp only [reducedPairs, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
    Finset.mem_filter, Finset.mem_Ioo]
  constructor
  · rintro ⟨s, ⟨hs2, hsM⟩, r, ⟨⟨hr0, hrs⟩, hcop⟩, rfl⟩
    exact ⟨hr0, hrs, hsM, hcop⟩
  · rintro ⟨hr1, hrs, hsM, hcop⟩
    exact ⟨p.2, ⟨by omega, hsM⟩, p.1, ⟨⟨hr1, hrs⟩, hcop⟩, by ext <;> rfl⟩

/-- The finite union `A_M(F) = ⋃_{2 ≤ s ≤ M} ⋃_{1 ≤ r < s, gcd(r, s) = 1} A_{r/s}(F)`. -/
noncomputable def boundedGcdRatioSet (F : ℝ[X]) (M : ℕ) : Set ℕ :=
  ⋃ p ∈ reducedPairs M, ratioSet F ((p.1 : ℝ) / (p.2 : ℝ))

private lemma tendsto_prefixCardIcc_div_zero_of_hasAsymptoticDensity_zero {S : Set ℕ}
    (hS : ProbabilityTheory.HasAsymptoticDensity S 0) :
    Tendsto (fun N : ℕ ↦ (Dynamics.prefixCardIcc S N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have hup : Dynamics.upperNaturalDensity S = 0 := hS.upperNaturalDensity_eq
  rw [Dynamics.upperNaturalDensity_def] at hup
  refine tendsto_of_le_liminf_of_limsup_le ?_ hup.le
    (Dynamics.isBoundedUnder_prefixCardIcc_div S)
    (Dynamics.isBoundedUnder_ge_prefixCardIcc_div_comp S id)
  refine Filter.le_liminf_of_le (Dynamics.isCoboundedUnder_ge_prefixCardIcc_div_comp S id) ?_
  exact Filter.Eventually.of_forall (Dynamics.prefixCardIcc_div_nonneg S)

private lemma tendsto_prefixCardIcc_boundedGcdRatioSet_div_zero {F : ℝ[X]}
    (hlc : 0 < F.leadingCoeff)
    (hroots : 2 ≤ (F.map Complex.ofRealHom).roots.toFinset.card) (M : ℕ) :
    Tendsto (fun N : ℕ ↦ (Dynamics.prefixCardIcc (boundedGcdRatioSet F M) N : ℝ) / (N : ℝ))
      atTop (𝓝 0) := by
  have hsum : Tendsto
      (fun N : ℕ ↦ ∑ p ∈ reducedPairs M,
        (Dynamics.prefixCardIcc (ratioSet F ((p.1 : ℝ) / (p.2 : ℝ))) N : ℝ) / (N : ℝ))
      atTop (𝓝 0) := by
    have hsum_sub : ∀ s : Finset (ℕ × ℕ), s ⊆ reducedPairs M →
        Tendsto
          (fun N : ℕ ↦ ∑ p ∈ s,
            (Dynamics.prefixCardIcc (ratioSet F ((p.1 : ℝ) / (p.2 : ℝ))) N : ℝ) / (N : ℝ))
          atTop (𝓝 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        simp
      | @insert p s hp_not ih =>
        intro hsub
        have hp_mem : p ∈ reducedPairs M := hsub (Finset.mem_insert_self p s)
        have ih' := ih (Finset.Subset.trans (Finset.subset_insert p s) hsub)
        rcases mem_reducedPairs.mp hp_mem with ⟨hr1, hrs, _, _⟩
        have hp2_pos : (0 : ℝ) < (p.2 : ℝ) := Nat.cast_pos.mpr (by omega)
        have hq0 : 0 < (p.1 : ℝ) / (p.2 : ℝ) := div_pos (Nat.cast_pos.mpr hr1) hp2_pos
        have hq1 : (p.1 : ℝ) / (p.2 : ℝ) < 1 :=
          (div_lt_one hp2_pos).mpr (Nat.cast_lt.mpr hrs)
        have hterm := tendsto_prefixCardIcc_div_zero_of_hasAsymptoticDensity_zero
          (hasAsymptoticDensity_ratioSet_zero hlc hroots hq0 hq1)
        have hfun : (fun N : ℕ ↦ ∑ q ∈ insert p s,
            (Dynamics.prefixCardIcc (ratioSet F ((q.1 : ℝ) / (q.2 : ℝ))) N : ℝ) / (N : ℝ)) =
            fun N : ℕ ↦
              (Dynamics.prefixCardIcc (ratioSet F ((p.1 : ℝ) / (p.2 : ℝ))) N : ℝ) / (N : ℝ) +
                ∑ q ∈ s,
                  (Dynamics.prefixCardIcc (ratioSet F ((q.1 : ℝ) / (q.2 : ℝ))) N : ℝ) /
                    (N : ℝ) := by
          ext N
          rw [Finset.sum_insert hp_not]
        rw [hfun]
        simpa using hterm.add ih'
    exact hsum_sub (reducedPairs M) (Finset.Subset.refl _)
  refine squeeze_zero
    (fun N ↦ Dynamics.prefixCardIcc_div_nonneg _ N)
    (fun N ↦ ?_)
    hsum
  have hcard_le : Dynamics.prefixCardIcc (boundedGcdRatioSet F M) N ≤
      ∑ p ∈ reducedPairs M, Dynamics.prefixCardIcc (ratioSet F ((p.1 : ℝ) / (p.2 : ℝ))) N := by
    classical
    have hcard_eq : ∀ S : Set ℕ,
        Dynamics.prefixCardIcc S N = ((Finset.Icc 1 N).filter fun a ↦ a ∈ S).card :=
      fun S ↦ Dynamics.prefixCardIcc_eq_card_filter S N
    rw [hcard_eq]
    have hsub : ((Finset.Icc 1 N).filter fun a ↦ a ∈ boundedGcdRatioSet F M) ⊆
        (reducedPairs M).biUnion fun p ↦
          (Finset.Icc 1 N).filter fun a ↦ a ∈ ratioSet F ((p.1 : ℝ) / (p.2 : ℝ)) := by
      intro a ha
      rw [Finset.mem_filter] at ha
      rcases ha with ⟨ha_Icc, ha_mem⟩
      simp only [boundedGcdRatioSet, Set.mem_iUnion] at ha_mem
      rcases ha_mem with ⟨p, hp, ha_ratio⟩
      exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨ha_Icc, ha_ratio⟩⟩
    calc ((Finset.Icc 1 N).filter fun a ↦ a ∈ boundedGcdRatioSet F M).card
        ≤ ((reducedPairs M).biUnion fun p ↦
            (Finset.Icc 1 N).filter fun a ↦ a ∈ ratioSet F ((p.1 : ℝ) / (p.2 : ℝ))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ p ∈ reducedPairs M,
            ((Finset.Icc 1 N).filter fun a ↦ a ∈ ratioSet F ((p.1 : ℝ) / (p.2 : ℝ))).card :=
          Finset.card_biUnion_le
      _ = ∑ p ∈ reducedPairs M,
            Dynamics.prefixCardIcc (ratioSet F ((p.1 : ℝ) / (p.2 : ℝ))) N := by
          refine Finset.sum_congr rfl fun p _ ↦ (hcard_eq _).symm
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (inv_nonneg.mpr (Nat.cast_nonneg N))

private lemma hasVisibilityDensity_one_of_leadingCoeff_pos {F : ℤ[X]} (hlc : 0 < F.leadingCoeff)
    (hroots : 2 ≤ (F.map (Int.castRingHom ℂ)).roots.toFinset.card) :
    HasVisibilityDensity F 1 := by
  rw [hasVisibilityDensity_one_iff_invisible_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  have hF0 : F ≠ 0 := by rintro rfl; simp at hlc
  let FC : ℂ[X] := F.map (Int.castRingHom ℂ)
  have hFC0 : FC ≠ 0 := fun h0 ↦
    hF0 (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa [FC] using h0))
  have hFCdeg : FC.natDegree = F.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective F
  have hdeg : 2 ≤ F.natDegree := by
    have h1 : 2 ≤ FC.roots.card := le_trans hroots (Multiset.toFinset_card_le _)
    have h2 : FC.roots.card ≤ FC.natDegree := Polynomial.card_roots' FC
    omega
  obtain ⟨M, _, hM_bound⟩ := exists_gcdCutoff_bound hF0 (half_pos hε)
  obtain ⟨n_F, _, hrec⟩ := exists_record_threshold_int (by omega) hlc
  let FR : ℝ[X] := F.map (Int.castRingHom ℝ)
  have hFRlc : 0 < FR.leadingCoeff := by
    rw [Polynomial.leadingCoeff,
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      Polynomial.coeff_map, Int.coe_castRingHom]
    exact Int.cast_pos.mpr hlc
  have hFR_roots : 2 ≤ (FR.map Complex.ofRealHom).roots.toFinset.card := by
    have hhom : Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ := by
      ext
      simp
    have hmap_eq : FR.map Complex.ofRealHom = FC := by
      dsimp [FR, FC]
      rw [Polynomial.map_map, hhom]
    rwa [hmap_eq]
  have hlim_rem : Tendsto
      (fun N : ℕ ↦ (n_F : ℝ) / (N : ℝ) +
        (Dynamics.prefixCardIcc (boundedGcdRatioSet FR M) N : ℝ) / (N : ℝ))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (n_F : ℝ)).add
      (tendsto_prefixCardIcc_boundedGcdRatioSet_div_zero hFRlc hFR_roots M)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim_rem.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨max 1 N₀, fun N hN ↦ ?_⟩
  classical
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))]
  let box := Finset.Icc 1 N ×ˢ Finset.Icc 1 N
  let S₁ := (invisibleSet F N).filter fun q ↦ q.1 ≤ n_F
  let S₂ := box.filter fun q ↦ M < gcdCutoff F q.1 q.2
  let S₃ := ((Finset.Icc 1 N).filter fun a ↦ a ∈ boundedGcdRatioSet FR M) ×ˢ Finset.Icc 1 N
  have hsub_union : invisibleSet F N ⊆ S₁ ∪ S₂ ∪ S₃ := by
    intro q hq
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hq1 : q.1 ≤ n_F
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hq, hq1⟩))
    · push Not at hq1
      by_cases hq2 : M < gcdCutoff F q.1 q.2
      · rcases mem_invisibleSet.mp hq with ⟨hq_a, hq_h, _⟩
        exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq_a, hq_h⟩, hq2⟩))
      · push Not at hq2
        rcases mem_invisibleSet.mp hq with ⟨hq_a, hq_h, hinv⟩
        obtain ⟨r, s, hr1, hrs, hcop, hs_dvd, b, hb1, hba, hrel⟩ :=
          finite_ratio_of_invisible hrec hinv hq1
        have hγ_pos : 0 < gcdCutoff F q.1 q.2 :=
          Nat.gcd_pos_of_pos_right _ (by linarith [(Finset.mem_Icc.mp hq_h).1])
        have hs_le_M : s ≤ M := le_trans (Nat.le_of_dvd hγ_pos hs_dvd) hq2
        have hp_mem : (r, s) ∈ reducedPairs M :=
          mem_reducedPairs.mpr ⟨hr1, hrs, hs_le_M, hcop⟩
        have ha_ratio : q.1 ∈ boundedGcdRatioSet FR M := by
          simp only [boundedGcdRatioSet, Set.mem_iUnion]
          exact ⟨(r, s), hp_mem, by linarith [(Finset.mem_Icc.mp hq_a).1], b,
            by omega, hba, hrel⟩
        exact Or.inr (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hq_a, ha_ratio⟩, hq_h⟩)
  have hcard_S₁ : S₁.card ≤ n_F * N := card_invisibleSet_le_threshold F n_F N
  have hcard_S₃ : S₃.card = Dynamics.prefixCardIcc (boundedGcdRatioSet FR M) N * N := by
    classical
    rw [Dynamics.prefixCardIcc_eq_card_filter]
    simp [S₃]
  have hcard_total : ((invisibleSet F N).card : ℝ) ≤
      (S₁.card : ℝ) + (S₂.card : ℝ) + (S₃.card : ℝ) := by
    have h1 : (invisibleSet F N).card ≤ (S₁ ∪ S₂ ∪ S₃).card := Finset.card_le_card hsub_union
    have h2 : (S₁ ∪ S₂ ∪ S₃).card ≤ (S₁ ∪ S₂).card + S₃.card := Finset.card_union_le _ _
    have h3 : (S₁ ∪ S₂).card ≤ S₁.card + S₂.card := Finset.card_union_le _ _
    exact_mod_cast h1.trans (h2.trans (by omega))
  have hS₁_div : (S₁.card : ℝ) / (N : ℝ) ^ 2 ≤ (n_F : ℝ) / (N : ℝ) := by
    calc (S₁.card : ℝ) / (N : ℝ) ^ 2
        ≤ ((n_F * N : ℕ) : ℝ) / (N : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_S₁) (sq_nonneg _)
      _ = ((n_F : ℝ) * (N : ℝ)) / (N : ℝ) ^ 2 := by push_cast; ring
      _ = (n_F : ℝ) / (N : ℝ) := by field_simp [hN_pos.ne']
  have hS₂_div : (S₂.card : ℝ) / (N : ℝ) ^ 2 < ε / 2 := hM_bound N hN1
  have hS₃_div : (S₃.card : ℝ) / (N : ℝ) ^ 2 =
      (Dynamics.prefixCardIcc (boundedGcdRatioSet FR M) N : ℝ) / (N : ℝ) := by
    rw [hcard_S₃]
    push_cast
    field_simp [hN_pos.ne']
  have hrem_lt : (n_F : ℝ) / (N : ℝ) +
      (Dynamics.prefixCardIcc (boundedGcdRatioSet FR M) N : ℝ) / (N : ℝ) < ε / 2 :=
    hN₀ N (le_trans (le_max_right _ _) hN)
  calc ((invisibleSet F N).card : ℝ) / (N : ℝ) ^ 2
      ≤ ((S₁.card : ℝ) + (S₂.card : ℝ) + (S₃.card : ℝ)) / (N : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hcard_total (sq_nonneg _)
    _ = (S₁.card : ℝ) / (N : ℝ) ^ 2 + (S₂.card : ℝ) / (N : ℝ) ^ 2 +
          (S₃.card : ℝ) / (N : ℝ) ^ 2 := by ring
    _ < (n_F : ℝ) / (N : ℝ) + ε / 2 +
          (Dynamics.prefixCardIcc (boundedGcdRatioSet FR M) N : ℝ) / (N : ℝ) := by
        linarith
    _ = ((n_F : ℝ) / (N : ℝ) +
          (Dynamics.prefixCardIcc (boundedGcdRatioSet FR M) N : ℝ) / (N : ℝ)) + ε / 2 := by ring
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- **Main Theorem (`thm:main`)**: Every nonzero integer polynomial `F ∈ ℤ[X]` with at least two
distinct complex roots has visibility density `1`. -/
theorem hasVisibilityDensity_one {F : ℤ[X]} (hF : F ≠ 0)
    (hroots : 2 ≤ (F.map (Int.castRingHom ℂ)).roots.toFinset.card) :
    HasVisibilityDensity F 1 := by
  have hlc0 : F.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF
  rcases lt_trichotomy F.leadingCoeff 0 with hneg | hzero | hpos
  · rw [← hasVisibilityDensity_neg_iff]
    refine hasVisibilityDensity_one_of_leadingCoeff_pos ?_ ?_
    · rw [Polynomial.leadingCoeff_neg]
      exact neg_pos.mpr hneg
    · simpa [Polynomial.map_neg, Polynomial.roots_neg] using hroots
  · exact (hlc0 hzero).elim
  · exact hasVisibilityDensity_one_of_leadingCoeff_pos hpos hroots

/-- Every nonzero integer polynomial `F ∈ ℤ[X]` with at least two distinct complex roots has
totalized visibility density `D(F) = 1`. -/
theorem visibilityDensity_eq_one {F : ℤ[X]} (hF : F ≠ 0)
    (hroots : 2 ≤ (F.map (Int.castRingHom ℂ)).roots.toFinset.card) :
    visibilityDensity F = 1 :=
  (hasVisibilityDensity_one hF hroots).visibilityDensity_eq

/-- Equivalent little-o formulation of the main theorem: `#Invisible_F(N) / N² → 0` as
`N → ∞`. -/
theorem invisibleSet_card_div_sq_tendsto_zero {F : ℤ[X]} (hF : F ≠ 0)
    (hroots : 2 ≤ (F.map (Int.castRingHom ℂ)).roots.toFinset.card) :
    Tendsto (fun N : ℕ ↦ ((invisibleSet F N).card : ℝ) / (N : ℝ) ^ 2) atTop (𝓝 0) :=
  (hasVisibilityDensity_one_iff_invisible_tendsto_zero F).mp (hasVisibilityDensity_one hF hroots)

/-- Landau little-o formulation of the main theorem: `#Invisible_F(N) = o(N²)`. -/
theorem invisibleSet_card_isLittleO {F : ℤ[X]} (hF : F ≠ 0)
    (hroots : 2 ≤ (F.map (Int.castRingHom ℂ)).roots.toFinset.card) :
    (fun N : ℕ ↦ ((invisibleSet F N).card : ℝ)) =o[atTop] (fun N : ℕ ↦ (N : ℝ) ^ 2) := by
  refine Asymptotics.isLittleO_of_tendsto (fun N hN ↦ ?_)
    (invisibleSet_card_div_sq_tendsto_zero hF hroots)
  have hN0 : N = 0 := Nat.cast_eq_zero.mp (sq_eq_zero_iff.mp hN)
  subst hN0
  have hemp : invisibleSet F 0 = ∅ := by
    ext p
    simp
  simp [hemp]

/-- Root-pair formulation of the main theorem: if `F ∈ ℤ[X]` is nonzero and admits two distinct
complex roots `z₁ ≠ z₂` with `aeval z₁ F = 0` and `aeval z₂ F = 0`, then `D(F) = 1`. -/
theorem hasVisibilityDensity_one_of_two_roots {F : ℤ[X]} (hF : F ≠ 0)
    {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂)
    (hz₁ : Polynomial.aeval z₁ F = 0) (hz₂ : Polynomial.aeval z₂ F = 0) :
    HasVisibilityDensity F 1 := by
  let FC : ℂ[X] := F.map (Int.castRingHom ℂ)
  have hFC0 : FC ≠ 0 := fun h0 ↦
    hF (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa [FC] using h0))
  have hz₁_mem : z₁ ∈ FC.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hFC0, Polynomial.IsRoot,
      Polynomial.eval_map]
    simpa [Polynomial.aeval_def] using hz₁
  have hz₂_mem : z₂ ∈ FC.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hFC0, Polynomial.IsRoot,
      Polynomial.eval_map]
    simpa [Polynomial.aeval_def] using hz₂
  have hcard : 2 ≤ FC.roots.toFinset.card :=
    Finset.one_lt_card.mpr ⟨z₁, hz₁_mem, z₂, hz₂_mem, hne⟩
  exact hasVisibilityDensity_one hF hcard

/-- Non-vacuity witness: `X ^ 2 - 1` satisfies the hypotheses of `hasVisibilityDensity_one` and
has visibility density `1`. -/
theorem hasVisibilityDensity_one_X_sq_sub_one :
    HasVisibilityDensity (X ^ 2 - 1 : ℤ[X]) 1 := by
  have hne0 : (X ^ 2 - 1 : ℤ[X]) ≠ 0 := by
    intro h0
    have h := congrArg (fun P : ℤ[X] ↦ P.eval 0) h0
    norm_num at h
  refine hasVisibilityDensity_one_of_two_roots hne0 (z₁ := 1) (z₂ := -1) (by norm_num) ?_ ?_
  · simp
  · simp

end Papers.arxiv_2609_06309
