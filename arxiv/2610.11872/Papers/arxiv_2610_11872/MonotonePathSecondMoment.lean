module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Amit, "Explicit upper bounds on the
   threshold of one-dimensional long-range percolation", arXiv:2610.11872,
   https://arxiv.org/abs/2610.11872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2610_11872.Model
public import Papers.arxiv_2610_11872.PathSegments
public import Papers.arxiv_2610_11872.SibuyaSteps

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Probability.Independence.InfinitePi

/-!
# Random Monotone Path Second-Moment Lower Bound

This module completes the second-moment method along random monotone paths for independent
site-and-bond percolation on $\mathbb{N}$, establishes the abstract block-ready lower bound on the
percolation probability, specializes it to one-dimensional long-range bond percolation on
$\mathbb{Z}$, and verifies non-vacuity of all hypotheses on a concrete Sibuya distribution.

## Main declarations

- `Papers.arxiv_2610_11872.percolatesFromZero_ge_second_moment`: abstract block-ready
  second-moment lower bound for independent node and bond Bernoulli indicators $(G, L)$.
- `Papers.arxiv_2610_11872.lrSharedCost`,
  `Papers.arxiv_2610_11872.thetaOriented_ge_second_moment`,
  `Papers.arxiv_2610_11872.theta_ge_second_moment`,
  `Papers.arxiv_2610_11872.critCOriented_le_of_second_moment`,
  `Papers.arxiv_2610_11872.critC_le_of_second_moment`: specialization to long-range
  percolation on $\mathbb{Z}$.
- `Papers.arxiv_2610_11872.sibuya_second_moment_nonvacuous_witness`: non-vacuity witness on
  the Sibuya family at $\alpha = 1/4$, $\sigma = 1/4$, $C = 9/10$.

## Source correspondence

In `lr_upper_bound_arxiv.tex`:

- `\label{thm:main}`: `thetaOriented_ge_second_moment`,
  `theta_ge_second_moment`, `critCOriented_le_of_second_moment`, `critC_le_of_second_moment`.
- `\label{sec:proof}` (Steps 7--9): `percolatesFromZero_ge_second_moment`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_11872

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Papers.arxiv_2610_11872

section SecondMomentAbstract

private lemma prod_ofReal_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, ENNReal.ofReal (f i)) = ENNReal.ofReal (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ← ENNReal.ofReal_mul (hf a (Finset.mem_insert_self a s))]

private lemma prob_sites_inter_bonds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : ℕ → Ω → Bool} {L : NatBond → Ω → Bool}
    (hIndep : iIndepFun (Sum.elim G L) μ) (S : Finset ℕ) (E : Finset NatBond) :
    μ ((⋂ x ∈ S, {ω | G x ω = true}) ∩ (⋂ e ∈ E, {ω | L e ω = true})) =
      (∏ x ∈ S, μ {ω | G x ω = true}) * (∏ e ∈ E, μ {ω | L e ω = true}) := by
  classical
  let U : Finset (ℕ ⊕ NatBond) := S.image Sum.inl ∪ E.image Sum.inr
  have hdisj : Disjoint (S.image Sum.inl) (E.image Sum.inr) :=
    Finset.disjoint_left.mpr fun z h1 h2 ↦ by
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
  have hset : (⋂ x ∈ S, {ω | G x ω = true}) ∩ (⋂ e ∈ E, {ω | L e ω = true}) =
      ⋂ z ∈ U, (Sum.elim G L z) ⁻¹' ({true} : Set Bool) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_singleton_iff, U, Finset.mem_union, Finset.mem_image]
    exact ⟨fun ⟨h1, h2⟩ z hz ↦ by
      rcases hz with ⟨x, hx, rfl⟩ | ⟨e, he, rfl⟩
      · exact h1 x hx
      · exact h2 e he,
      fun h ↦ ⟨fun x hx ↦ h _ (Or.inl ⟨x, hx, rfl⟩), fun e he ↦ h _ (Or.inr ⟨e, he, rfl⟩)⟩⟩
  rw [hset, hIndep.measure_inter_preimage_eq_mul U (fun _ _ ↦ measurableSet_singleton true),
    Finset.prod_union hdisj, Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
    Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
  rfl

private lemma prob_isOpenAbstractPath {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G : ℕ → Ω → Bool} {L : NatBond → Ω → Bool}
    (hIndep : iIndepFun (Sum.elim G L) μ)
    {g : ℝ} (hg0 : 0 ≤ g) (hG_prob : ∀ i, μ.real {ω | G i ω = true} = g)
    {q : ℕ+ → ℝ} (hq0 : ∀ r, 0 ≤ q r)
    (hL_prob : ∀ e, μ.real {ω | L e ω = true} = q (natBondLen e))
    {n : ℕ} (r : Fin n → ℕ+) :
    μ {ω | isOpenAbstractPath G L r ω} =
      ENNReal.ofReal (g ^ (n + 1) * ∏ k : Fin n, q (r k)) := by
  have hGm : ∀ i, μ {ω | G i ω = true} = ENNReal.ofReal g := fun i ↦ by
    rw [← hG_prob i, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hLm : ∀ e, μ {ω | L e ω = true} = ENNReal.ofReal (q (natBondLen e)) := fun e ↦ by
    rw [← hL_prob e, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [show {ω | isOpenAbstractPath G L r ω} =
      (⋂ x ∈ natSites r, {ω | G x ω = true}) ∩ (⋂ e ∈ natBonds r, {ω | L e ω = true}) by
    ext ω; simp [isOpenAbstractPath_def, natSites_def, natBonds_def], prob_sites_inter_bonds hIndep]
  simp_rw [hGm, hLm, Finset.prod_const, card_natSites, ← ENNReal.ofReal_pow hg0]
  rw [natBonds_def, Finset.prod_image (fun _ _ _ _ h ↦ injective_natPathBond r h)]
  simp_rw [natBondLen_natPathBond]
  rw [prod_ofReal_finset _ (fun _ _ ↦ hq0 _), ← ENNReal.ofReal_mul (pow_nonneg hg0 _)]

private lemma prob_two_isOpenAbstractPath {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G : ℕ → Ω → Bool} {L : NatBond → Ω → Bool}
    (hIndep : iIndepFun (Sum.elim G L) μ)
    {g : ℝ} (hg0 : 0 < g) (hG_prob : ∀ i, μ.real {ω | G i ω = true} = g)
    {q : ℕ+ → ℝ} (hq0 : ∀ r, 0 < q r)
    (hL_prob : ∀ e, μ.real {ω | L e ω = true} = q (natBondLen e))
    {n : ℕ} (r₁ r₂ : Fin n → ℕ+) :
    ENNReal.ofReal (1 / (g ^ (n + 1) * ∏ k : Fin n, q (r₁ k))) *
        ENNReal.ofReal (1 / (g ^ (n + 1) * ∏ k : Fin n, q (r₂ k))) *
        μ {ω | isOpenAbstractPath G L r₁ ω ∧ isOpenAbstractPath G L r₂ ω} =
      ENNReal.ofReal (1 / g) ^ (natSites r₁ ∩ natSites r₂).card *
        ∏ e ∈ natBonds r₁ ∩ natBonds r₂, ENNReal.ofReal (1 / q (natBondLen e)) := by
  classical
  have hGm : ∀ i, μ {ω | G i ω = true} = ENNReal.ofReal g := fun i ↦ by
    rw [← hG_prob i, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hLm : ∀ e, μ {ω | L e ω = true} = ENNReal.ofReal (q (natBondLen e)) := fun e ↦ by
    rw [← hL_prob e, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hinter : {ω | isOpenAbstractPath G L r₁ ω ∧ isOpenAbstractPath G L r₂ ω} =
      (⋂ x ∈ natSites r₁ ∪ natSites r₂, {ω | G x ω = true}) ∩
        (⋂ e ∈ natBonds r₁ ∪ natBonds r₂, {ω | L e ω = true}) := by
    ext ω; simp only [Set.mem_ofPred_eq, isOpenAbstractPath_def, Set.mem_inter_iff, Set.mem_iInter,
      Finset.mem_union, natSites_def, natBonds_def, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨fun _ h ↦ ?_, fun _ h ↦ ?_⟩,
      fun ⟨hx, he⟩ ↦ ⟨⟨fun j ↦ hx _ (Or.inl ⟨j, rfl⟩), fun k ↦ he _ (Or.inl ⟨k, rfl⟩)⟩,
        ⟨fun j ↦ hx _ (Or.inr ⟨j, rfl⟩), fun k ↦ he _ (Or.inr ⟨k, rfl⟩)⟩⟩⟩
    · rcases h with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact h1 j
      · exact h3 j
    · rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact h2 k
      · exact h4 k
  rw [hinter, prob_sites_inter_bonds hIndep]
  simp_rw [hGm, hLm, Finset.prod_const, ← ENNReal.ofReal_pow hg0.le]
  let d₁ := g ^ (n + 1) * ∏ k : Fin n, q (r₁ k); let d₂ := g ^ (n + 1) * ∏ k : Fin n, q (r₂ k)
  have hd₁_pos : 0 < d₁ := mul_pos (pow_pos hg0 _) (Finset.prod_pos fun _ _ ↦ hq0 _)
  have hd₂_pos : 0 < d₂ := mul_pos (pow_pos hg0 _) (Finset.prod_pos fun _ _ ↦ hq0 _)
  rw [prod_ofReal_finset (natBonds r₁ ∪ natBonds r₂) (fun _ _ ↦ (hq0 _).le),
    prod_ofReal_finset (natBonds r₁ ∩ natBonds r₂) (fun _ _ ↦ (div_pos one_pos (hq0 _)).le),
    ← ENNReal.ofReal_pow (div_nonneg zero_le_one hg0.le),
    ← ENNReal.ofReal_mul (pow_nonneg hg0.le _),
    ← ENNReal.ofReal_mul (div_nonneg zero_le_one hd₁_pos.le),
    ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg zero_le_one hd₁_pos.le)
      (div_nonneg zero_le_one hd₂_pos.le)),
    ← ENNReal.ofReal_mul (pow_nonneg (div_nonneg zero_le_one hg0.le) _)]
  congr 1
  let B := ∏ e ∈ natBonds r₁ ∩ natBonds r₂, q (natBondLen e)
  have hB : B ≠ 0 := (Finset.prod_pos fun _ _ ↦ hq0 _).ne'
  refine (mul_left_inj' (mul_ne_zero hB (mul_ne_zero hd₁_pos.ne' hd₂_pos.ne'))).mp ?_
  have hcard : (natSites r₁ ∪ natSites r₂).card + (natSites r₁ ∩ natSites r₂).card =
      (n + 1) + (n + 1) := by
    have := Finset.card_union_add_card_inter (natSites r₁) (natSites r₂)
    rwa [card_natSites, card_natSites] at this
  have hBui : (∏ e ∈ natBonds r₁ ∪ natBonds r₂, q (natBondLen e)) * B =
      (∏ k : Fin n, q (r₁ k)) * ∏ k : Fin n, q (r₂ k) := by
    rw [Finset.prod_union_inter,
      natBonds_def, Finset.prod_image (fun _ _ _ _ h ↦ injective_natPathBond r₁ h),
      natBonds_def, Finset.prod_image (fun _ _ _ _ h ↦ injective_natPathBond r₂ h)]
    simp_rw [natBondLen_natPathBond]
  have hBi : (∏ e ∈ natBonds r₁ ∩ natBonds r₂, 1 / q (natBondLen e)) * B = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun e _ ↦ one_div_mul_cancel (hq0 _).ne'
  calc (1 / d₁ * (1 / d₂) * (g ^ (natSites r₁ ∪ natSites r₂).card *
          ∏ e ∈ natBonds r₁ ∪ natBonds r₂, q (natBondLen e))) * (B * (d₁ * d₂))
      = g ^ (natSites r₁ ∪ natSites r₂).card *
          ((∏ e ∈ natBonds r₁ ∪ natBonds r₂, q (natBondLen e)) * B) := by
          field_simp [hd₁_pos.ne', hd₂_pos.ne']
    _ = g ^ (natSites r₁ ∪ natSites r₂).card * ((∏ k : Fin n, q (r₁ k)) * ∏ k : Fin n, q (r₂ k)) :=
        by rw [hBui]
    _ = ((1 / g) ^ (natSites r₁ ∩ natSites r₂).card * g ^ ((natSites r₁ ∪ natSites r₂).card +
          (natSites r₁ ∩ natSites r₂).card)) *
          ((∏ k : Fin n, q (r₁ k)) * ∏ k : Fin n, q (r₂ k)) := by
          rw [pow_add, one_div, inv_pow,
            mul_comm (g ^ (natSites r₁ ∪ natSites r₂).card) (g ^ (natSites r₁ ∩ natSites r₂).card),
            ← mul_assoc (g ^ (natSites r₁ ∩ natSites r₂).card)⁻¹,
            inv_mul_cancel₀ (pow_ne_zero _ hg0.ne'), one_mul]
    _ = ((1 / g) ^ (natSites r₁ ∩ natSites r₂).card *
          ∏ e ∈ natBonds r₁ ∩ natBonds r₂, 1 / q (natBondLen e)) * (B * (d₁ * d₂)) := by
          rw [hcard]; dsimp only [d₁, d₂]
          calc ((1 / g) ^ (natSites r₁ ∩ natSites r₂).card * g ^ ((n + 1) + (n + 1))) *
                ((∏ k : Fin n, q (r₁ k)) * ∏ k : Fin n, q (r₂ k))
              = ((1 / g) ^ (natSites r₁ ∩ natSites r₂).card *
                  ((∏ e ∈ natBonds r₁ ∩ natBonds r₂, 1 / q (natBondLen e)) * B)) *
                  ((g ^ (n + 1) * ∏ k : Fin n, q (r₁ k)) *
                    (g ^ (n + 1) * ∏ k : Fin n, q (r₂ k))) := by rw [hBi, mul_one, pow_add]; ring
            _ = _ := by ring

private lemma ennreal_two_mul_le_add_sq (a b : ℝ≥0∞) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  by_cases ha : a = ⊤
  · subst ha; by_cases hb : b = 0
    · simp [hb]
    · simp [show (⊤ : ℝ≥0∞) ^ 2 = ⊤ by simp]
  · by_cases hb : b = ⊤
    · subst hb; by_cases ha0 : a = 0
      · simp [ha0]
      · simp [show (⊤ : ℝ≥0∞) ^ 2 = ⊤ by simp]
    · rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb,
        ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_mul (mul_nonneg zero_le_two ENNReal.toReal_nonneg),
        ← ENNReal.ofReal_pow ENNReal.toReal_nonneg 2, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg 2,
        ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a.toReal - b.toReal)])

private lemma paley_zygmund_ennreal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ≥0∞} (hZ : Measurable Z) (hZ1 : ∫⁻ ω, Z ω ∂μ = 1)
    {M : ℝ≥0∞} (hM0 : 0 < M) (hMtop : M ≠ ⊤) (hZ2 : ∫⁻ ω, Z ω ^ 2 ∂μ ≤ M) :
    M⁻¹ ≤ μ {ω | 0 < Z ω} := by
  let A : Set Ω := {ω | 0 < Z ω}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hZ
  have hpt : ∀ ω, 2 * M * Z ω ≤ M ^ 2 * A.indicator (1 : Ω → ℝ≥0∞) ω + Z ω ^ 2 := fun ω ↦ by
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
      exact ennreal_two_mul_le_add_sq M (Z ω)
    · have h0 : Z ω = 0 := le_zero_iff.mp (not_lt.mp hω)
      simp [h0]
  have hint := calc M + M = 2 * M * ∫⁻ ω, Z ω ∂μ := by rw [hZ1, mul_one, two_mul]
    _ = ∫⁻ ω, 2 * M * Z ω ∂μ := (lintegral_const_mul _ hZ).symm
    _ ≤ ∫⁻ ω, M ^ 2 * A.indicator (1 : Ω → ℝ≥0∞) ω + Z ω ^ 2 ∂μ := lintegral_mono hpt
    _ = (∫⁻ ω, M ^ 2 * A.indicator (1 : Ω → ℝ≥0∞) ω ∂μ) + ∫⁻ ω, Z ω ^ 2 ∂μ :=
        lintegral_add_left (measurable_const.mul (measurable_one.indicator hA)) _
    _ = M ^ 2 * μ A + ∫⁻ ω, Z ω ^ 2 ∂μ := by
        rw [lintegral_const_mul _ (measurable_one.indicator hA), lintegral_indicator_one hA]
    _ ≤ M ^ 2 * μ A + M := add_le_add_right hZ2 (M ^ 2 * μ A)
  have hMle : M ≤ M ^ 2 * μ A := (ENNReal.add_le_add_iff_right hMtop).mp hint
  calc M⁻¹ = M * (M * M)⁻¹ := by
        rw [ENNReal.mul_inv (Or.inl hM0.ne') (Or.inl hMtop), ← mul_assoc,
          ENNReal.mul_inv_cancel hM0.ne' hMtop, one_mul]
    _ ≤ (M ^ 2 * μ A) * (M * M)⁻¹ := by gcongr
    _ = μ A := by
        rw [pow_two, mul_comm (M * M) (μ A), mul_assoc (μ A),
          ENNReal.mul_inv_cancel (mul_ne_zero hM0.ne' hM0.ne') (ENNReal.mul_ne_top hMtop hMtop),
          mul_one]

private lemma pathPair_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G : ℕ → Ω → Bool} {L : NatBond → Ω → Bool}
    (hIndep : iIndepFun (Sum.elim G L) μ)
    {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1) (hG_prob : ∀ i, μ.real {ω | G i ω = true} = g)
    {q : ℕ+ → ℝ} (hq0 : ∀ r, 0 < q r) (hq1 : ∀ r, q r ≤ 1)
    (hL_prob : ∀ e, μ.real {ω | L e ω = true} = q (natBondLen e))
    {π : ℕ+ → ℝ} (hπ_nn : ∀ r, 0 ≤ π r) (hπ_sum : HasSum π 1)
    (hW_sum : Summable (fun x : ℕ ↦ renewalSeq π x ^ 2))
    {n : ℕ} (r₁ r₂ : Fin n → ℕ+) :
    (ENNReal.ofReal (∏ k : Fin n, π (r₁ k)) *
        ENNReal.ofReal (1 / (g ^ (n + 1) * ∏ k : Fin n, q (r₁ k)))) *
      (ENNReal.ofReal (∏ k : Fin n, π (r₂ k)) *
        ENNReal.ofReal (1 / (g ^ (n + 1) * ∏ k : Fin n, q (r₂ k)))) *
      μ {ω | isOpenAbstractPath G L r₁ ω ∧ isOpenAbstractPath G L r₂ ω} ≤
      ∫⁻ q' in pathSpaceCyl r₁ ×ˢ pathSpaceCyl r₂,
        segPairWeight g q q' ∂twoPathMeasure π hπ_nn hπ_sum := by
  let ν := twoPathMeasure π hπ_nn hπ_sum
  have hprob : (ENNReal.ofReal (∏ k : Fin n, π (r₁ k)) *
        ENNReal.ofReal (1 / (g ^ (n + 1) * ∏ k : Fin n, q (r₁ k)))) *
      (ENNReal.ofReal (∏ k : Fin n, π (r₂ k)) *
        ENNReal.ofReal (1 / (g ^ (n + 1) * ∏ k : Fin n, q (r₂ k)))) *
      μ {ω | isOpenAbstractPath G L r₁ ω ∧ isOpenAbstractPath G L r₂ ω} =
      ν (pathSpaceCyl r₁ ×ˢ pathSpaceCyl r₂) *
        (ENNReal.ofReal (1 / g) ^ (natSites r₁ ∩ natSites r₂).card *
          ∏ e ∈ natBonds r₁ ∩ natBonds r₂, ENNReal.ofReal (1 / q (natBondLen e))) := by
    rw [show ν (pathSpaceCyl r₁ ×ˢ pathSpaceCyl r₂) =
        ENNReal.ofReal (∏ k : Fin n, π (r₁ k)) * ENNReal.ofReal (∏ k : Fin n, π (r₂ k)) by
          dsimp only [ν]
          rw [twoPathMeasure_def, Measure.prod_prod, pathSpaceMeasure_pathSpaceCyl,
            pathSpaceMeasure_pathSpaceCyl],
      show (ENNReal.ofReal (∏ k : Fin n, π (r₁ k)) *
            ENNReal.ofReal (1 / (g ^ (n + 1) * ∏ k : Fin n, q (r₁ k)))) *
          (ENNReal.ofReal (∏ k : Fin n, π (r₂ k)) *
            ENNReal.ofReal (1 / (g ^ (n + 1) * ∏ k : Fin n, q (r₂ k)))) =
        (ENNReal.ofReal (∏ k : Fin n, π (r₁ k)) * ENNReal.ofReal (∏ k : Fin n, π (r₂ k))) *
          (ENNReal.ofReal (1 / (g ^ (n + 1) * ∏ k : Fin n, q (r₁ k))) *
            ENNReal.ofReal (1 / (g ^ (n + 1) * ∏ k : Fin n, q (r₂ k)))) by ring,
      mul_assoc, prob_two_isOpenAbstractPath hIndep hg0 hG_prob hq0 hL_prob r₁ r₂]
  rw [hprob]
  exact natSites_natBonds_prod_le_lintegral_segPairWeight hg0 hg1 hq0 hq1 hπ_nn hπ_sum hW_sum r₁ r₂

private lemma trunc_second_moment_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G : ℕ → Ω → Bool} {L : NatBond → Ω → Bool}
    (hG : ∀ i, Measurable (G i)) (hL : ∀ e, Measurable (L e))
    (hIndep : iIndepFun (Sum.elim G L) μ)
    {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1) (hG_prob : ∀ i, μ.real {ω | G i ω = true} = g)
    {q : ℕ+ → ℝ} (hq0 : ∀ r, 0 < q r) (hq1 : ∀ r, q r ≤ 1)
    (hL_prob : ∀ e, μ.real {ω | L e ω = true} = q (natBondLen e))
    {π : ℕ+ → ℝ} (hπ_nn : ∀ r, 0 ≤ π r) (hπ_sum : HasSum π 1)
    (hW_sum : Summable (fun x : ℕ ↦ renewalSeq π x ^ 2))
    (hS_sum : Summable (fun r : ℕ+ ↦ π r ^ 2 * (1 / q r - 1)))
    (hPos : 0 < 1 - overlapSum π * ((1 - g) + ∑' r : ℕ+, π r ^ 2 * (1 / q r - 1))) (n : ℕ) :
    (ENNReal.ofReal
        (1 / (1 - overlapSum π * ((1 - g) + ∑' r : ℕ+, π r ^ 2 * (1 / q r - 1)))))⁻¹ ≤
      μ {ω | ∃ r : Fin n → ℕ+, isOpenAbstractPath G L r ω} := by
  classical
  let M : ℝ≥0∞ :=
    ENNReal.ofReal (1 / (1 - overlapSum π * ((1 - g) + ∑' r : ℕ+, π r ^ 2 * (1 / q r - 1))))
  have hM0 : 0 < M := ENNReal.ofReal_pos.mpr (div_pos one_pos hPos)
  let ν := twoPathMeasure π hπ_nn hπ_sum
  let w : (Fin n → ℕ+) → ℝ≥0∞ := fun r ↦
    ENNReal.ofReal (∏ k : Fin n, π (r k)) *
      ENNReal.ofReal (1 / (g ^ (n + 1) * ∏ k : Fin n, q (r k)))
  let t : (Fin n → ℕ+) → Ω → ℝ≥0∞ := fun r ω ↦
    w r * {ω' | isOpenAbstractPath G L r ω'}.indicator (1 : Ω → ℝ≥0∞) ω
  have ht_meas : ∀ r, Measurable (t r) := fun r ↦
    measurable_const.mul (measurable_one.indicator (measurableSet_isOpenAbstractPath hG hL r))
  let Z : Ω → ℝ≥0∞ := fun ω ↦ ∑' r : Fin n → ℕ+, t r ω
  have hZ_meas : Measurable Z := Measurable.tsum ht_meas
  have hZ1 : ∫⁻ ω, Z ω ∂μ = 1 := by
    change ∫⁻ ω, ∑' r : Fin n → ℕ+, t r ω ∂μ = 1
    rw [lintegral_tsum fun r ↦ (ht_meas r).aemeasurable]
    have hterm : ∀ r : Fin n → ℕ+, ∫⁻ ω, t r ω ∂μ = ENNReal.ofReal (∏ k : Fin n, π (r k)) :=
        fun r ↦ by
      dsimp only [t, w]
      rw [lintegral_const_mul _
          (measurable_one.indicator (measurableSet_isOpenAbstractPath hG hL r)),
        lintegral_indicator_one (measurableSet_isOpenAbstractPath hG hL r),
        prob_isOpenAbstractPath hIndep hg0.le hG_prob (fun a ↦ (hq0 a).le) hL_prob r,
        mul_assoc, ← ENNReal.ofReal_mul (div_nonneg zero_le_one
          (mul_pos (pow_pos hg0 _) (Finset.prod_pos fun _ _ ↦ hq0 _)).le),
        one_div_mul_cancel (mul_pos (pow_pos hg0 _) (Finset.prod_pos fun _ _ ↦ hq0 _)).ne',
        ENNReal.ofReal_one, mul_one]
    simp_rw [hterm]
    trans ∑' r : Fin n → ℕ+, ∏ k : Fin n, ENNReal.ofReal (π (r k))
    · exact tsum_congr fun r ↦ (prod_ofReal_finset Finset.univ fun k _ ↦ hπ_nn _).symm
    · rw [tsum_fin_prod_ennreal (fun a : ℕ+ ↦ ENNReal.ofReal (π a)) n,
        ← ENNReal.ofReal_tsum_of_nonneg hπ_nn hπ_sum.summable, hπ_sum.tsum_eq,
        ENNReal.ofReal_one, one_pow]
  have hZ2 : ∫⁻ ω, Z ω ^ 2 ∂μ ≤ M := by
    have hZsq : ∀ ω, Z ω ^ 2 = ∑' r₁ : Fin n → ℕ+, ∑' r₂ : Fin n → ℕ+, t r₁ ω * t r₂ ω := by
      intro ω; rw [pow_two]; dsimp only [Z]; rw [← ENNReal.tsum_mul_right]
      exact tsum_congr fun r₁ ↦ ENNReal.tsum_mul_left.symm
    have hint1 : ∫⁻ ω, Z ω ^ 2 ∂μ =
        ∑' r₁ : Fin n → ℕ+, ∑' r₂ : Fin n → ℕ+, ∫⁻ ω, t r₁ ω * t r₂ ω ∂μ := by
      trans ∫⁻ ω, ∑' r₁ : Fin n → ℕ+, (fun r₁ ω' ↦ ∑' r₂ : Fin n → ℕ+, t r₁ ω' * t r₂ ω') r₁ ω ∂μ
      · exact lintegral_congr hZsq
      · rw [lintegral_tsum (f := fun r₁ ω' ↦ ∑' r₂ : Fin n → ℕ+, t r₁ ω' * t r₂ ω') fun r₁ ↦
            (Measurable.tsum fun r₂ ↦ (ht_meas r₁).mul (ht_meas r₂)).aemeasurable]
        exact tsum_congr fun r₁ ↦
          lintegral_tsum (f := fun r₂ ω' ↦ t r₁ ω' * t r₂ ω') fun r₂ ↦
            ((ht_meas r₁).mul (ht_meas r₂)).aemeasurable
    have hterm_le : ∀ r₁ r₂ : Fin n → ℕ+,
        ∫⁻ ω, t r₁ ω * t r₂ ω ∂μ ≤
          ∫⁻ q' in pathSpaceCyl r₁ ×ˢ pathSpaceCyl r₂, segPairWeight g q q' ∂ν := by
      intro r₁ r₂
      have hset_inter : ∀ ω, t r₁ ω * t r₂ ω = (w r₁ * w r₂) *
          ({ω' | isOpenAbstractPath G L r₁ ω'} ∩
            {ω' | isOpenAbstractPath G L r₂ ω'}).indicator (1 : Ω → ℝ≥0∞) ω := fun ω ↦ by
        dsimp only [t]
        simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_ofPred_eq, Pi.one_apply]
        by_cases h1 : isOpenAbstractPath G L r₁ ω <;>
          by_cases h2 : isOpenAbstractPath G L r₂ ω <;> simp [h1, h2]
      simp_rw [hset_inter]
      rw [lintegral_const_mul _ (measurable_one.indicator
          ((measurableSet_isOpenAbstractPath hG hL r₁).inter
            (measurableSet_isOpenAbstractPath hG hL r₂))),
        lintegral_indicator_one ((measurableSet_isOpenAbstractPath hG hL r₁).inter
          (measurableSet_isOpenAbstractPath hG hL r₂))]
      exact pathPair_lintegral_le hIndep hg0 hg1 hG_prob hq0 hq1 hL_prob hπ_nn hπ_sum hW_sum r₁ r₂
    calc ∫⁻ ω, Z ω ^ 2 ∂μ
        = ∑' r₁ : Fin n → ℕ+, ∑' r₂ : Fin n → ℕ+, ∫⁻ ω, t r₁ ω * t r₂ ω ∂μ := hint1
      _ ≤ ∑' r₁ : Fin n → ℕ+, ∑' r₂ : Fin n → ℕ+,
            ∫⁻ q' in pathSpaceCyl r₁ ×ˢ pathSpaceCyl r₂, segPairWeight g q q' ∂ν :=
          tsum_le_tsum fun r₁ ↦ tsum_le_tsum fun r₂ ↦ hterm_le r₁ r₂
      _ = ∑' p : (Fin n → ℕ+) × (Fin n → ℕ+),
            ∫⁻ q' in pathSpaceCyl p.1 ×ˢ pathSpaceCyl p.2, segPairWeight g q q' ∂ν :=
          (_root_.tsum_prod' (f := fun p : (Fin n → ℕ+) × (Fin n → ℕ+) ↦
            ∫⁻ q' in pathSpaceCyl p.1 ×ˢ pathSpaceCyl p.2, segPairWeight g q q' ∂ν)).symm
      _ = ∫⁻ q' in ⋃ p : (Fin n → ℕ+) × (Fin n → ℕ+),
            pathSpaceCyl p.1 ×ˢ pathSpaceCyl p.2, segPairWeight g q q' ∂ν :=
          (lintegral_iUnion (fun p : (Fin n → ℕ+) × (Fin n → ℕ+) ↦
              (measurableSet_pathSpaceCyl p.1).prod (measurableSet_pathSpaceCyl p.2))
            disjoint_pathSpaceCyl_prod (segPairWeight g q)).symm
      _ = ∫⁻ q', segPairWeight g q q' ∂ν := by
          rw [iUnion_pathSpaceCyl_prod_eq_univ n, setLIntegral_univ]
      _ = M := lintegral_segPairWeight_twoPathMeasure hg0 hq0 hq1 hπ_nn hπ_sum hW_sum hS_sum hPos
  have hsub : {ω | 0 < Z ω} ⊆ {ω | ∃ r : Fin n → ℕ+, isOpenAbstractPath G L r ω} := by
    intro ω hω; by_contra hno
    have hzero : Z ω = 0 := by
      simp only [Z, tsum_eq_zero_iff]
      intro r; have hnr : ¬isOpenAbstractPath G L r ω := fun hr ↦ hno ⟨r, hr⟩
      simp [t, hnr]
    exact absurd hzero hω.ne'
  exact (paley_zygmund_ennreal hZ_meas hZ1 hM0 ENNReal.ofReal_ne_top hZ2).trans (measure_mono hsub)

/-- Abstract second-moment lower bound for percolation from $0$ with independent node and bond
Bernoulli indicators $(G, L)$ on $\mathbb{N}$. -/
theorem percolatesFromZero_ge_second_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G : ℕ → Ω → Bool} {L : NatBond → Ω → Bool}
    (hG : ∀ i, Measurable (G i)) (hL : ∀ e, Measurable (L e))
    (hIndep : iIndepFun (Sum.elim G L) μ)
    {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1) (hG_prob : ∀ i, μ.real {ω | G i ω = true} = g)
    {q : ℕ+ → ℝ} (hq0 : ∀ r, 0 < q r) (hq1 : ∀ r, q r ≤ 1)
    (hL_prob : ∀ e, μ.real {ω | L e ω = true} = q (natBondLen e))
    {π : ℕ+ → ℝ} (hπ_nn : ∀ r, 0 ≤ π r) (hπ_sum : HasSum π 1)
    (hW_sum : Summable (fun x : ℕ ↦ renewalSeq π x ^ 2))
    (hS_sum : Summable (fun r : ℕ+ ↦ π r ^ 2 * (1 / q r - 1))) :
    1 - overlapSum π * ((1 - g) + ∑' r : ℕ+, π r ^ 2 * (1 / q r - 1)) ≤
      μ.real {ω | percolatesFromZero G L ω} := by
  classical
  by_cases hPos : 0 < 1 - overlapSum π * ((1 - g) + ∑' r : ℕ+, π r ^ 2 * (1 / q r - 1))
  · let M : ℝ≥0∞ :=
      ENNReal.ofReal (1 / (1 - overlapSum π * ((1 - g) + ∑' r : ℕ+, π r ^ 2 * (1 / q r - 1))))
    let A : ℕ → Set Ω := fun n ↦ {ω | ∃ r : Fin n → ℕ+, isOpenAbstractPath G L r ω}
    have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦ by
      rw [show A n = ⋃ r : Fin n → ℕ+, {ω | isOpenAbstractPath G L r ω} by ext ω; simp [A]]
      exact .iUnion fun r ↦ measurableSet_isOpenAbstractPath hG hL r
    have hA_anti : Antitone A := antitone_nat_of_succ_le fun n ω ⟨r, hr⟩ ↦
      ⟨fun i : Fin n ↦ r i.castSucc, isOpenAbstractPath_castLE (Nat.le_succ n) hr⟩
    have hA_inter : (⋂ n : ℕ, A n) = {ω | percolatesFromZero G L ω} := by
      ext ω; simp [A, percolatesFromZero_def]
    have htend := tendsto_measure_iInter_atTop (fun n ↦ (hA_meas n).nullMeasurableSet) hA_anti
      ⟨0, measure_ne_top μ (A 0)⟩
    have hperco_le : M⁻¹ ≤ μ {ω | percolatesFromZero G L ω} := by
      rw [← hA_inter]; exact ge_of_tendsto htend <| Filter.Eventually.of_forall fun n ↦
        trunc_second_moment_prob hG hL hIndep hg0 hg1 hG_prob hq0 hq1 hL_prob hπ_nn hπ_sum
          hW_sum hS_sum hPos n
    have htoReal := ENNReal.toReal_mono (measure_ne_top μ _) hperco_le
    rw [measureReal_def]
    have hinv : (M⁻¹).toReal =
        1 - overlapSum π * ((1 - g) + ∑' r : ℕ+, π r ^ 2 * (1 / q r - 1)) := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (div_pos one_pos hPos).le, one_div, inv_inv]
    exact hinv ▸ htoReal
  · exact (not_lt.mp hPos).trans measureReal_nonneg

end SecondMomentAbstract

section LongRangeSpecialization

/-- Shared-bond second-moment cost $\sum_{r \ge 1} \pi(r)^2 (p_r^{-1} - 1)$ for long-range
percolation with parameters $(\sigma, C)$ and step distribution $\pi$. -/
noncomputable def lrSharedCost (σ C : ℝ) (π : ℕ+ → ℝ) : ℝ :=
  ∑' r : ℕ+, π r ^ 2 * (1 / lrProb σ C r - 1)

/-- Definitional expansion of `lrSharedCost`. -/
theorem lrSharedCost_def (σ C : ℝ) (π : ℕ+ → ℝ) :
    lrSharedCost σ C π = ∑' r : ℕ+, π r ^ 2 * (1 / lrProb σ C r - 1) := rfl

private def natBondToLR (e : NatBond) : LRBond :=
  ⟨((e.1.1 : ℤ), (e.1.2 : ℤ)), Int.ofNat_lt.mpr e.2⟩

private lemma natBondToLR_inj : Function.Injective natBondToLR := fun _ _ h ↦
  Subtype.ext (Prod.ext (Int.ofNat.inj (congrArg (fun b : LRBond ↦ b.1.1) h))
    (Int.ofNat.inj (congrArg (fun b : LRBond ↦ b.1.2) h)))

private lemma iIndepFun_true_elim {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L : NatBond → Ω → Bool} (hL : iIndepFun L μ) :
    iIndepFun (Sum.elim (fun (_ : ℕ) (_ : Ω) ↦ true) L) μ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let S₁ := S.filter fun z ↦ z.isLeft = true; let S₂ := S.filter fun z ↦ !(z.isLeft = true)
  have hdisj : Disjoint S₁ S₂ :=
    Finset.disjoint_left.mpr fun z h1 h2 ↦ by
      simp only [S₁, S₂, Finset.mem_filter] at h1 h2; exact absurd h1.2 (by simpa using h2.2)
  have hunion : S₁ ∪ S₂ = S := Finset.filter_union_filter_not_eq (fun z ↦ z.isLeft = true) S
  by_cases hfail : ∃ z ∈ S₁, true ∉ sets z
  · obtain ⟨z₀, hz₀, hz₀_mem⟩ := hfail
    have hz₀S : z₀ ∈ S := (Finset.mem_filter.mp hz₀).1
    have hpre : (Sum.elim (fun _ _ ↦ true) L z₀) ⁻¹' sets z₀ = ∅ := by
      ext ω; cases z₀ with
      | inl x => simp [hz₀_mem]
      | inr e => simp [S₁] at hz₀
    have hL0 : μ (⋂ z ∈ S, (Sum.elim (fun _ _ ↦ true) L z) ⁻¹' sets z) = 0 :=
      measure_mono_null (Set.biInter_subset_of_mem hz₀S) (by rw [hpre, measure_empty])
    have hR0 : (∏ z ∈ S, μ ((Sum.elim (fun _ _ ↦ true) L z) ⁻¹' sets z)) = 0 :=
      Finset.prod_eq_zero hz₀S (by rw [hpre, measure_empty])
    rw [hL0, hR0]
  · push Not at hfail
    have hS₁_univ : ∀ z ∈ S₁, (Sum.elim (fun _ _ ↦ true) L z) ⁻¹' sets z = Set.univ := fun z hz ↦ by
      cases z with
      | inl x => ext ω; simp [hfail (Sum.inl x) hz]
      | inr e => simp [S₁] at hz
    have hS₁_prod : (∏ z ∈ S₁, μ ((Sum.elim (fun _ _ ↦ true) L z) ⁻¹' sets z)) = 1 :=
      Finset.prod_eq_one fun z hz ↦ by rw [hS₁_univ z hz, measure_univ]
    let T : Finset NatBond := S₂.preimage Sum.inr (fun _ _ _ _ h ↦ Sum.inr.inj h)
    have hT_img : T.image Sum.inr = S₂ := by
      ext z; simp only [T, Finset.mem_image]
      refine ⟨fun ⟨e, he, hze⟩ ↦ hze ▸ (Finset.mem_preimage.mp he), fun hz ↦ ?_⟩
      cases z with
      | inl x => simp [S₂] at hz
      | inr e => exact ⟨e, Finset.mem_preimage.mpr hz, rfl⟩
    have hInter_eq : (⋂ z ∈ S, (Sum.elim (fun _ _ ↦ true) L z) ⁻¹' sets z) =
        ⋂ e ∈ T, L e ⁻¹' sets (Sum.inr e) := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage]
      refine ⟨fun h e he ↦ h (Sum.inr e) (Finset.mem_filter.mp (Finset.mem_preimage.mp he)).1,
        fun h z hz ↦ ?_⟩
      cases z with
      | inl x =>
        have hx : Sum.inl x ∈ S₁ := Finset.mem_filter.mpr ⟨hz, rfl⟩
        exact hfail (Sum.inl x) hx
      | inr e => exact h e (Finset.mem_preimage.mpr (Finset.mem_filter.mpr ⟨hz, by simp⟩))
    rw [hInter_eq, ← hunion, Finset.prod_union hdisj, hS₁_prod, one_mul, ← hT_img,
      Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
    exact hL.measure_inter_preimage_eq_mul T (fun e he ↦
      hsets (Sum.inr e) (Finset.mem_filter.mp (Finset.mem_preimage.mp he)).1)

/-- Oriented percolation probability lower bound: for $\sigma > 0$, $C \in (0, 1]$, and any step
distribution $\pi$ with summable overlap and shared-bond cost,
$\theta_{\mathrm{or}}(\sigma, C) \ge 1 - W(\pi)\,\sum_{r \ge 1} \pi(r)^2 (p_r^{-1} - 1)$. -/
theorem thetaOriented_ge_second_moment {σ C : ℝ} (hσ0 : 0 < σ) (hC0 : 0 < C) (hC1 : C ≤ 1)
    {π : ℕ+ → ℝ} (hπ_nn : ∀ r, 0 ≤ π r) (hπ_sum : HasSum π 1)
    (hW_sum : Summable (fun x : ℕ ↦ renewalSeq π x ^ 2))
    (hS_sum : Summable (fun r : ℕ+ ↦ π r ^ 2 * (1 / lrProb σ C r - 1))) :
    1 - overlapSum π * lrSharedCost σ C π ≤ thetaOriented σ C := by
  let G : ℕ → (LRBond → Bool) → Bool := fun _ _ ↦ true
  let L : NatBond → (LRBond → Bool) → Bool := fun e ω ↦ ω (natBondToLR e)
  have hG : ∀ i, Measurable (G i) := fun _ ↦ measurable_const
  have hL : ∀ e, Measurable (L e) := fun e ↦ measurable_pi_apply (natBondToLR e)
  have hIndepL : iIndepFun L (lrMeasure σ C) := by
    rw [lrMeasure_def]
    exact (iIndepFun_eval_bernoulliProdMeasure
      (fun e ↦ lrUnitProb σ C (lrBondLen e))).precomp natBondToLR_inj
  have hG_prob : ∀ i, (lrMeasure σ C).real {ω | G i ω = true} = 1 := fun _ ↦ by
    simp [G, measureReal_def]
  have hq0 : ∀ r, 0 < lrProb σ C r := fun r ↦ by
    rw [lrProb_def]; exact div_pos hC0 (Real.rpow_pos_of_pos (by exact_mod_cast r.pos) _)
  have hL_prob : ∀ e, (lrMeasure σ C).real {ω | L e ω = true} = lrProb σ C (natBondLen e) := by
    intro e
    have hev : {ω : LRBond → Bool | L e ω = true} =
        {ω : LRBond → Bool | bondOpen ω (e.1.1 : ℤ) (e.1.2 : ℤ)} := by
      ext ω; simp [L, natBondToLR, bondOpen_of_lt (Int.ofNat_lt.mpr e.2)]
    have hab : (e.1.1 : ℤ) ≤ e.1.2 := Int.ofNat_le.mpr e.2.le
    rw [hev]
    exact lrMeasure_bondOpen hσ0.le hC0.le hC1
      (by rw [abs_of_nonneg (sub_nonneg.mpr hab), natBondLen_coe, Int.natCast_sub e.2.le])
  have hsub : {ω : LRBond → Bool | percolatesFromZero G L ω} ⊆
      {ω : LRBond → Bool | (forwardCluster ω 0).Infinite} := by
    intro ω hω
    have hinf : ∀ n : ℕ, ∃ y ∈ forwardCluster ω 0, (n : ℤ) ≤ y := fun n ↦ by
      obtain ⟨r, hr⟩ := hω n
      refine ⟨natPathPos r (Fin.last n),
        ⟨n, r, fun k ↦ ?_, (natPathPos_coe_int r (Fin.last n)).symm⟩, ?_⟩
      · rw [← natPathPos_coe_int, ← natPathPos_coe_int,
          bondOpen_of_lt (by exact_mod_cast natPathPos_castSucc_lt_succ r k)]
        exact hr.2 k
      · have hn : n ≤ natPathPos r (Fin.last n) := by
          calc n = ∑ _ : Fin n, 1 := by simp
            _ ≤ ∑ k : Fin n, (r k : ℕ) := Finset.sum_le_sum fun k _ ↦ (r k).pos
            _ = natPathPos r (Fin.last n) := (natPathPos_last r).symm
        exact_mod_cast hn
    exact Set.infinite_of_forall_exists_gt fun N ↦ by
      obtain ⟨y, hy, hyN⟩ := hinf (N.toNat + 1)
      exact ⟨y, hy, by omega⟩
  have hperco := percolatesFromZero_ge_second_moment hG hL (iIndepFun_true_elim hIndepL) zero_lt_one
    le_rfl hG_prob hq0 (fun r ↦ lrProb_le_one hσ0.le hC0.le hC1 r) hL_prob hπ_nn hπ_sum hW_sum
    hS_sum
  rw [sub_self, zero_add] at hperco
  exact hperco.trans (by rw [thetaOriented_def]; exact measureReal_mono hsub)

/-- Unoriented percolation probability lower bound:
$\theta(\sigma, C) \ge 1 - W(\pi)\,\sum_{r \ge 1} \pi(r)^2 (p_r^{-1} - 1)$. -/
theorem theta_ge_second_moment {σ C : ℝ} (hσ0 : 0 < σ) (hC0 : 0 < C) (hC1 : C ≤ 1)
    {π : ℕ+ → ℝ} (hπ_nn : ∀ r, 0 ≤ π r) (hπ_sum : HasSum π 1)
    (hW_sum : Summable (fun x : ℕ ↦ renewalSeq π x ^ 2))
    (hS_sum : Summable (fun r : ℕ+ ↦ π r ^ 2 * (1 / lrProb σ C r - 1))) :
    1 - overlapSum π * lrSharedCost σ C π ≤ theta σ C :=
  (thetaOriented_ge_second_moment hσ0 hC0 hC1 hπ_nn hπ_sum hW_sum hS_sum).trans
    (thetaOriented_le_theta σ C)

/-- Upper bound on the oriented critical threshold: if
$W(\pi)\,\sum_{r \ge 1} \pi(r)^2 (p_r^{-1} - 1) < 1$ at $(\sigma, C)$, then
$C_{\mathrm{or}}(\sigma) \le C$. -/
theorem critCOriented_le_of_second_moment {σ C : ℝ} (hσ0 : 0 < σ) (hC0 : 0 < C) (hC1 : C ≤ 1)
    {π : ℕ+ → ℝ} (hπ_nn : ∀ r, 0 ≤ π r) (hπ_sum : HasSum π 1)
    (hW_sum : Summable (fun x : ℕ ↦ renewalSeq π x ^ 2))
    (hS_sum : Summable (fun r : ℕ+ ↦ π r ^ 2 * (1 / lrProb σ C r - 1)))
    (hlt : overlapSum π * lrSharedCost σ C π < 1) :
    critCOriented σ ≤ C := by
  rw [critCOriented_def]
  exact csInf_le ⟨0, fun _ h ↦ h.1.1.le⟩ ⟨⟨hC0, hC1⟩,
    lt_of_lt_of_le (sub_pos.mpr hlt)
      (thetaOriented_ge_second_moment hσ0 hC0 hC1 hπ_nn hπ_sum hW_sum hS_sum)⟩

/-- Upper bound on the unoriented critical threshold: if
$W(\pi)\,\sum_{r \ge 1} \pi(r)^2 (p_r^{-1} - 1) < 1$ at $(\sigma, C)$, then
$C_c(\sigma) \le C$. -/
theorem critC_le_of_second_moment {σ C : ℝ} (hσ0 : 0 < σ) (hC0 : 0 < C) (hC1 : C ≤ 1)
    {π : ℕ+ → ℝ} (hπ_nn : ∀ r, 0 ≤ π r) (hπ_sum : HasSum π 1)
    (hW_sum : Summable (fun x : ℕ ↦ renewalSeq π x ^ 2))
    (hS_sum : Summable (fun r : ℕ+ ↦ π r ^ 2 * (1 / lrProb σ C r - 1)))
    (hlt : overlapSum π * lrSharedCost σ C π < 1) :
    critC σ ≤ C :=
  (critC_le_critCOriented σ).trans
    (critCOriented_le_of_second_moment hσ0 hC0 hC1 hπ_nn hπ_sum hW_sum hS_sum hlt)

end LongRangeSpecialization

section NonvacuityWitness

private lemma tsum_pnat_rpow_neg_five_fourths_le :
    Summable (fun r : ℕ+ ↦ (r : ℝ) ^ (-(5 / 4 : ℝ))) ∧
      ∑' r : ℕ+, (r : ℝ) ^ (-(5 / 4 : ℝ)) ≤ 5 := by
  have hsum_nat : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ))) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))
  have hsum_pnat : Summable (fun r : ℕ+ ↦ (r : ℝ) ^ (-(5 / 4 : ℝ))) :=
    (Equiv.pnatEquivNat.symm.summable_iff).mp hsum_nat
  refine ⟨hsum_pnat, ?_⟩
  have hstep : ∀ n : ℕ, 1 ≤ n →
      ((n + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) ≤
        4 * ((n : ℝ) ^ (-(1 / 4 : ℝ)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    let a : ℝ := (n : ℝ) ^ (-(1 / 4 : ℝ))
    let b : ℝ := ((n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))
    have ha0 : 0 < a := Real.rpow_pos_of_pos hn_pos _
    have hb0 : 0 < b := Real.rpow_pos_of_pos hn1_pos _
    have hba : b ≤ a := Real.rpow_le_rpow_of_nonpos hn_pos (by exact_mod_cast Nat.le_succ n)
      (by norm_num)
    have ha4 : a ^ 4 = (n : ℝ)⁻¹ := by
      dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      norm_num; exact Real.rpow_neg_one (n : ℝ)
    have hb4 : b ^ 4 = ((n + 1 : ℕ) : ℝ)⁻¹ := by
      dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn1_pos.le,
        show (-(1 / 4 : ℝ)) * (4 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    have hdiff4 : a ^ 4 - b ^ 4 ≤ 4 * a ^ 3 * (a - b) := by
      have hfac : a ^ 4 - b ^ 4 = (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by ring
      have h1 : a ^ 2 * b ≤ a ^ 3 := by nlinarith [sq_nonneg a]
      have h2 : a * b ^ 2 ≤ a ^ 3 := by
        have hba2 : b ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hb0.le hba 2
        nlinarith
      have h3 : b ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hb0.le hba 3
      have hsum : a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 ≤ 4 * a ^ 3 := by linarith
      rw [hfac]; exact (mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hba)).trans_eq (by ring)
    have hna3 : (n : ℝ) * a ^ 3 = (n : ℝ) ^ (1 / 4 : ℝ) := by
      calc (n : ℝ) * a ^ 3 = (n : ℝ) ^ (1 : ℝ) * ((n : ℝ) ^ (-(1 / 4 : ℝ))) ^ (3 : ℕ) := by
            rw [Real.rpow_one]
        _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        _ = (n : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    have hn1_54 : ((n + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) =
        ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
      calc ((n + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) = ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) + 1 / 4) := by norm_num
        _ = ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
            rw [Real.rpow_add hn1_pos, Real.rpow_one]
    have hden_le : (n : ℝ) * ((n + 1 : ℕ) : ℝ) * a ^ 3 ≤ ((n + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) := by
      rw [hn1_54, mul_comm (n : ℝ), mul_assoc, hna3]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn_pos.le
        (by exact_mod_cast Nat.le_succ n) (by norm_num)) hn1_pos.le
    have hinv_le :
        ((n + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) ≤ ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * a ^ 3)⁻¹ := by
      rw [Real.rpow_neg hn1_pos.le]; exact inv_anti₀ (by positivity) hden_le
    have hdiff_eq : (a ^ 4 - b ^ 4) / (4 * a ^ 3) =
        ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * a ^ 3)⁻¹ / 4 := by
      rw [ha4, hb4]
      have hn1_cast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
      rw [hn1_cast]; field_simp [hn_pos.ne', ha0.ne']; ring
    have h1 := div_le_div_of_nonneg_right hdiff4 (by positivity : 0 ≤ 4 * a ^ 3)
    rw [mul_div_cancel_left₀ _ (by positivity : 4 * a ^ 3 ≠ 0), hdiff_eq] at h1
    linarith
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) ≤ 5 := by
    intro N; cases N with
    | zero => simp
    | succ N =>
      rw [Finset.sum_range_succ']
      have h0 : ((0 + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) = 1 := by norm_num
      have htail : ∑ k ∈ Finset.range N, ((k + 1 + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) ≤ 4 := by
        calc ∑ k ∈ Finset.range N, ((k + 1 + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ))
            ≤ ∑ k ∈ Finset.range N, 4 * (((k + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) -
                ((k + 2 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) :=
              Finset.sum_le_sum fun k _ ↦ hstep (k + 1) (Nat.succ_pos k)
          _ = 4 * ∑ k ∈ Finset.range N, (((k + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) -
                ((k + 1 + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := (Finset.mul_sum _ _ _).symm
          _ = 4 * (((1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - ((N + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := by
              rw [Finset.sum_range_sub' (fun k ↦ ((k + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) N]
          _ ≤ 4 := by
              have hN0 : 0 ≤ ((N + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
              have h11 : ((1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) = 1 := by norm_num
              linarith
      linarith
  rw [← Equiv.pnatEquivNat.symm.tsum_eq]
  exact Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) hpart

/-- Non-vacuity witness on the Sibuya family: at $\alpha = 1 / 4$, $\sigma = 1 / 4$,
$C = 9 / 10$, all second-moment hypotheses hold simultaneously and yield a nontrivial threshold
bound $C_c(1 / 4) \le C_{\mathrm{or}}(1 / 4) \le 9 / 10 < 1$ and
$\theta_{\mathrm{or}}(1 / 4, 9 / 10) > 0$. -/
theorem sibuya_second_moment_nonvacuous_witness :
    0 < thetaOriented (1 / 4) (9 / 10) ∧
      critCOriented (1 / 4) ≤ 9 / 10 ∧ critC (1 / 4) ≤ 9 / 10 := by
  have hσ0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hC0 : (0 : ℝ) < 9 / 10 := by norm_num
  have hC1 : (9 / 10 : ℝ) ≤ 1 := by norm_num
  have hα0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hα1 : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have hπ_nn : ∀ r, 0 ≤ sibuyaStep (1 / 4) r := fun r ↦ sibuyaStep_nonneg hα0.le (by norm_num) r
  have hπ_sum : HasSum (sibuyaStep (1 / 4)) 1 := hasSum_sibuyaStep hα0 (by norm_num)
  have hW_sum : Summable (fun x : ℕ ↦ renewalSeq (sibuyaStep (1 / 4)) x ^ 2) :=
    (summable_sibuyaRenewalSeq_sq hα1).congr fun x ↦ by rw [sibuyaRenewalSeq_def]
  have hW_lt2 : overlapSum (sibuyaStep (1 / 4)) < 2 := by
    have hconv := Real.convexOn_Gamma.2 (by norm_num : (0 : ℝ) < 3 / 4)
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) ≤ 4 / 5)
      (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num)
    have harg : (4 / 5 : ℝ) • (3 / 4 : ℝ) + (1 / 5 : ℝ) • (2 : ℝ) = 1 := by norm_num
    rw [harg, Real.Gamma_one, smul_eq_mul, smul_eq_mul, Real.Gamma_two] at hconv
    have hG34 : 1 ≤ Real.Gamma (3 / 4) := by linarith
    have hG34_sq : 1 ≤ Real.Gamma (3 / 4) ^ 2 := by nlinarith
    have hsqrt2 : Real.sqrt Real.pi < 2 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num; exact Real.pi_lt_four)
    have hW_eq : overlapSum (sibuyaStep (1 / 4)) =
        Real.sqrt Real.pi / Real.Gamma (3 / 4) ^ 2 := by
      rw [overlapSum_def]
      simp_rw [← sibuyaRenewalSeq_def]
      rw [tsum_sibuyaRenewalSeq_sq hα1, show (1 : ℝ) - 2 * (1 / 4) = 1 / 2 by norm_num,
        show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, Real.Gamma_one_half_eq]
    rw [hW_eq]
    exact (div_le_self (Real.sqrt_nonneg _) hG34_sq).trans_lt hsqrt2
  obtain ⟨hsum54, htsum54⟩ := tsum_pnat_rpow_neg_five_fourths_le
  have hterm_le : ∀ r : ℕ+,
      sibuyaStep (1 / 4) r ^ 2 * (1 / lrProb (1 / 4) (9 / 10) r - 1) ≤
        ((1 / 4 : ℝ) ^ 2 / (9 / 10)) * (r : ℝ) ^ (-(5 / 4 : ℝ)) := by
    intro r
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast r.pos
    have hstep := sibuyaStep_le_alpha_mul_rpow hα0.le (by norm_num) r
    have hsq : sibuyaStep (1 / 4) r ^ 2 ≤ (1 / 4 : ℝ) ^ 2 * (r : ℝ) ^ (-(5 / 2 : ℝ)) := by
      have h1 := pow_le_pow_left₀ (hπ_nn r) hstep 2
      rwa [mul_pow, ← Real.rpow_natCast ((r : ℝ) ^ (-1 - (1 / 4 : ℝ))) 2,
        ← Real.rpow_mul hr_pos.le,
        show (-1 - (1 / 4 : ℝ)) * (2 : ℕ) = -(5 / 2 : ℝ) by push_cast; norm_num] at h1
    have hinv_le : 1 / lrProb (1 / 4) (9 / 10) r - 1 ≤ (r : ℝ) ^ (5 / 4 : ℝ) / (9 / 10) := by
      rw [lrProb_def, show 1 + (1 / 4 : ℝ) = 5 / 4 by norm_num, one_div_div]; linarith
    have hnonneg : 0 ≤ 1 / lrProb (1 / 4) (9 / 10) r - 1 :=
      sub_nonneg.mpr (one_le_one_div (by rw [lrProb_def]; positivity)
        (lrProb_le_one hσ0.le hC0.le hC1 r))
    have hmul_eq : ((1 / 4 : ℝ) ^ 2 * (r : ℝ) ^ (-(5 / 2 : ℝ))) *
          ((r : ℝ) ^ (5 / 4 : ℝ) / (9 / 10)) =
        ((1 / 4 : ℝ) ^ 2 / (9 / 10)) * ((r : ℝ) ^ (-(5 / 2 : ℝ)) * (r : ℝ) ^ (5 / 4 : ℝ)) := by
      ring
    calc sibuyaStep (1 / 4) r ^ 2 * (1 / lrProb (1 / 4) (9 / 10) r - 1)
        ≤ ((1 / 4 : ℝ) ^ 2 * (r : ℝ) ^ (-(5 / 2 : ℝ))) * ((r : ℝ) ^ (5 / 4 : ℝ) / (9 / 10)) :=
          mul_le_mul hsq hinv_le hnonneg (by positivity)
      _ = ((1 / 4 : ℝ) ^ 2 / (9 / 10)) * (r : ℝ) ^ (-(5 / 4 : ℝ)) := by
          rw [hmul_eq, ← Real.rpow_add hr_pos]; congr 2; norm_num
  have hS_sum : Summable
      (fun r : ℕ+ ↦ sibuyaStep (1 / 4) r ^ 2 * (1 / lrProb (1 / 4) (9 / 10) r - 1)) :=
    Summable.of_nonneg_of_le (fun r ↦ mul_nonneg (sq_nonneg _)
      (sub_nonneg.mpr (one_le_one_div (by rw [lrProb_def]; positivity)
        (lrProb_le_one hσ0.le hC0.le hC1 r)))) hterm_le (hsum54.mul_left _)
  have hS_le : lrSharedCost (1 / 4) (9 / 10) (sibuyaStep (1 / 4)) ≤ 25 / 72 := by
    rw [lrSharedCost_def]
    calc ∑' r : ℕ+, sibuyaStep (1 / 4) r ^ 2 * (1 / lrProb (1 / 4) (9 / 10) r - 1)
        ≤ ∑' r : ℕ+, ((1 / 4 : ℝ) ^ 2 / (9 / 10)) * (r : ℝ) ^ (-(5 / 4 : ℝ)) :=
          hS_sum.tsum_le_tsum hterm_le (hsum54.mul_left _)
      _ = ((1 / 4 : ℝ) ^ 2 / (9 / 10)) * ∑' r : ℕ+, (r : ℝ) ^ (-(5 / 4 : ℝ)) := tsum_mul_left
      _ ≤ ((1 / 4 : ℝ) ^ 2 / (9 / 10)) * 5 := by gcongr
      _ = 25 / 72 := by norm_num
  have hW_nn : 0 ≤ overlapSum (sibuyaStep (1 / 4)) := overlapSum_nonneg _
  have hS_nn : 0 ≤ lrSharedCost (1 / 4) (9 / 10) (sibuyaStep (1 / 4)) :=
    tsum_nonneg fun r ↦ mul_nonneg (sq_nonneg _)
      (sub_nonneg.mpr (one_le_one_div (by rw [lrProb_def]; positivity)
        (lrProb_le_one hσ0.le hC0.le hC1 r)))
  have hprod_lt : overlapSum (sibuyaStep (1 / 4)) *
      lrSharedCost (1 / 4) (9 / 10) (sibuyaStep (1 / 4)) < 1 := by
    have h1 : overlapSum (sibuyaStep (1 / 4)) *
        lrSharedCost (1 / 4) (9 / 10) (sibuyaStep (1 / 4)) ≤ 2 * (25 / 72) :=
      mul_le_mul hW_lt2.le hS_le hS_nn (by norm_num)
    linarith
  exact ⟨lt_of_lt_of_le (sub_pos.mpr hprod_lt)
      (thetaOriented_ge_second_moment hσ0 hC0 hC1 hπ_nn hπ_sum hW_sum hS_sum),
    critCOriented_le_of_second_moment hσ0 hC0 hC1 hπ_nn hπ_sum hW_sum hS_sum hprod_lt,
    critC_le_of_second_moment hσ0 hC0 hC1 hπ_nn hπ_sum hW_sum hS_sum hprod_lt⟩

end NonvacuityWitness

end Papers.arxiv_2610_11872
