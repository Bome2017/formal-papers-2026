module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia,
   "Ollivier--Ricci Idleness Functions and Edge-Connectivity of Hypergraphs"
   (arXiv metadata title: "Lin--Lu--Yau Curvature and Edge-Connectivity of Hypergraphs"),
   arXiv:2608.06029, https://arxiv.org/abs/2608.06029.
   Original paper copyright (c) 2026 Qing Xia, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06029.CurvatureDefs

import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
import Mathlib.Algebra.Order.Floor.Ring
import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Optimal Transport Duality and Structural Lemmas on Hypergraphs

Primal attainment with diagonal saturation, Kantorovich--Rubinstein duality, complementary
slackness, integer-valued optimal Kantorovich potentials, and common-potential interval linearity
for `1`-Wasserstein optimal transport of lazy random walks on locally finite hypergraphs.

## Main declarations

- `Papers.arxiv_2608_06029.exists_optimalCoupling_diag_eq_min_of_ae_mem_finset`,
  `Papers.arxiv_2608_06029.exists_optimalCoupling_diag_eq_min`,
  `Papers.arxiv_2608_06029.exists_optimalCoupling_diag_eq_min_lazyWalkMeasure`,
  `Papers.arxiv_2608_06029.exists_optimalCoupling_diag_eq_min_lazyEEMeasure`: existence of
  diagonal-saturated optimal couplings attaining `\min(\mu(z), \nu(z))` on every diagonal atom.
- `Papers.arxiv_2608_06029.integral_sub_integral_le_wassersteinDist1`,
  `Papers.arxiv_2608_06029.wassersteinEDist1_lazyWalkMeasure_le_three`,
  `Papers.arxiv_2608_06029.wassersteinEDist1_lazyWalkMeasure_ne_top`,
  `Papers.arxiv_2608_06029.exists_isOptimalPotential_lazyWalkMeasure`,
  `Papers.arxiv_2608_06029.wassersteinDist1_lazyWalkMeasure_eq_sSup`,
  `Papers.arxiv_2608_06029.exists_isOptimalPotential`,
  `Papers.arxiv_2608_06029.wassersteinDist1_lazyEEMeasure_eq_sSup`: weak and strong Kantorovich
  duality and dual attainment for neighbor-supported lazy random walks and the equal-edges walk.
- `Papers.arxiv_2608_06029.complementary_slackness_lazyWalkMeasure`,
  `Papers.arxiv_2608_06029.complementary_slackness`: complementary slackness on support pairs of
  optimal couplings and optimal Kantorovich potentials.
- `Papers.arxiv_2608_06029.exists_int_isOptimalPotential_lazyWalkMeasure`,
  `Papers.arxiv_2608_06029.exists_int_isOptimalPotential`: existence of `ℤ`-valued optimal
  Kantorovich potentials.
- `Papers.arxiv_2608_06029.convexOn_wassersteinDist1_lazyWalkMeasure`,
  `isAffineOn_wassersteinDist1_lazyWalkMeasure_of_common_optimalPotential`,
  `Papers.arxiv_2608_06029.isAffineOn_wassersteinDist1_of_common_optimalPotential`:
  convexity of the Wasserstein idleness cost and affineness under a common optimal potential.

## Source correspondence

- `\label{eq:kantorovich}` (`arXiv:2608.06029`):
  `integral_sub_integral_le_wassersteinDist1`, `exists_isOptimalPotential_lazyWalkMeasure`,
  `wassersteinDist1_lazyWalkMeasure_eq_sSup`, `exists_isOptimalPotential`,
  `wassersteinDist1_lazyEEMeasure_eq_sSup`.
- `\label{lem:complementary-slackness}`: `complementary_slackness_lazyWalkMeasure`,
  `complementary_slackness`.
- `\label{lem:integer-potential}`: `exists_int_isOptimalPotential_lazyWalkMeasure`,
  `exists_int_isOptimalPotential`.
- `\label{lem:maximal-diagonal}`: `exists_optimalCoupling_diag_eq_min_of_ae_mem_finset`,
  `exists_optimalCoupling_diag_eq_min`, `exists_optimalCoupling_diag_eq_min_lazyWalkMeasure`,
  `exists_optimalCoupling_diag_eq_min_lazyEEMeasure`.
- `\label{lem:common-potential-linearity}`:
  `isAffineOn_wassersteinDist1_lazyWalkMeasure_of_common_optimalPotential`,
  `isAffineOn_wassersteinDist1_of_common_optimalPotential`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Hypergraph ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2608_06029

section DiagonalSaturation

variable {V : Type*}

private lemma saturate_diag_step {ι : Type*} [Fintype ι]
    {p q : ι → ℝ} {W : ι → ι → ℝ} (hW : MeasureTheory.IsDiscreteCoupling p q W)
    {d : ι → ι → ℝ≥0∞} (hd_self : ∀ i, d i i = 0)
    (hd_tri : ∀ i j k, d i k ≤ d i j + d j k) (a : ι) :
    ∃ W' : ι → ι → ℝ,
      MeasureTheory.IsDiscreteCoupling p q W' ∧
      W' a a = min (p a) (q a) ∧
      (∀ b, W b b ≤ W' b b) ∧
      (∑ i, ∑ j, ENNReal.ofReal (W' i j) * d i j) ≤
        ∑ i, ∑ j, ENNReal.ofReal (W i j) * d i j := by
  classical
  have hle_min : W a a ≤ min (p a) (q a) := le_min (hW.le_left a a) (hW.le_right a a)
  rcases eq_or_lt_of_le hle_min with heq | hlt
  · exact ⟨W, hW, heq, fun _ ↦ le_rfl, le_rfl⟩
  · let U : Finset ι := Finset.univ.erase a
    let δ : ℝ := min (p a) (q a) - W a a
    let R : ℝ := ∑ j ∈ U, W a j
    let C : ℝ := ∑ i ∈ U, W i a
    have hδ_pos : 0 < δ := sub_pos.mpr hlt
    have hrow_a : W a a + R = p a := by
      simpa [U, R] using (Finset.add_sum_erase Finset.univ (fun j ↦ W a j)
        (Finset.mem_univ a)).trans (hW.sum_snd a)
    have hcol_a : W a a + C = q a := by
      simpa [U, C] using (Finset.add_sum_erase Finset.univ (fun i ↦ W i a)
        (Finset.mem_univ a)).trans (hW.sum_fst a)
    have hδR : δ ≤ R := by
      have hp_min : min (p a) (q a) ≤ p a := min_le_left _ _
      linarith
    have hδC : δ ≤ C := by
      have hq_min : min (p a) (q a) ≤ q a := min_le_right _ _
      linarith
    have hR_pos : 0 < R := hδ_pos.trans_le hδR
    have hC_pos : 0 < C := hδ_pos.trans_le hδC
    have h1R : 0 ≤ 1 - δ / R := sub_nonneg.mpr ((div_le_one hR_pos).mpr hδR)
    have h1C : 0 ≤ 1 - δ / C := sub_nonneg.mpr ((div_le_one hC_pos).mpr hδC)
    let W' : ι → ι → ℝ := fun i j ↦
      if i = a then
        if j = a then W a a + δ else W a j * (1 - δ / R)
      else
        if j = a then W i a * (1 - δ / C) else W i j + δ / (R * C) * W i a * W a j
    have hW'_nn : ∀ i j, 0 ≤ W' i j := fun i j ↦ by
      dsimp only [W']
      split_ifs
      · exact add_nonneg (hW.nonneg a a) hδ_pos.le
      · exact mul_nonneg (hW.nonneg a j) h1R
      · exact mul_nonneg (hW.nonneg i a) h1C
      · exact add_nonneg (hW.nonneg i j) (mul_nonneg
          (mul_nonneg (div_nonneg hδ_pos.le (mul_pos hR_pos hC_pos).le) (hW.nonneg i a))
          (hW.nonneg a j))
    have hW'_row : ∀ i, ∑ j, W' i j = p i := fun i ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      by_cases hia : i = a
      · subst hia
        have hsum : ∑ j ∈ U, W' i j = R * (1 - δ / R) := by
          have hc : ∀ j ∈ U, W' i j = W i j * (1 - δ / R) := fun j hj ↦ by
            have hja : j ≠ i := Finset.ne_of_mem_erase hj
            dsimp only [W']; rw [ite_eq_left rfl, ite_eq_right hja]
          rw [Finset.sum_congr rfl hc, ← Finset.sum_mul]
        have hdiag : W' i i = W i i + δ := by dsimp only [W']; simp
        rw [hdiag, hsum]
        have hcancel : R * (1 - δ / R) = R - δ := by field_simp [hR_pos.ne']
        linarith
      · have hfirst : W' i a = W i a * (1 - δ / C) := by
          dsimp only [W']; rw [ite_eq_right hia, ite_eq_left rfl]
        have hsum : ∑ j ∈ U, W' i j = (∑ j ∈ U, W i j) + δ / (R * C) * W i a * R := by
          have hcongr : ∀ j ∈ U, W' i j = W i j + δ / (R * C) * W i a * W a j := fun j hj ↦ by
            have hja : j ≠ a := Finset.ne_of_mem_erase hj
            dsimp only [W']; rw [ite_eq_right hia, ite_eq_right hja]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hrow_i : W i a + ∑ j ∈ U, W i j = p i := by
          simpa [U] using (Finset.add_sum_erase Finset.univ (fun j ↦ W i j)
            (Finset.mem_univ a)).trans (hW.sum_snd i)
        have hcancel : W i a * (1 - δ / C) + δ / (R * C) * W i a * R = W i a := by
          field_simp [hR_pos.ne', hC_pos.ne']; ring
        linarith
    have hW'_col : ∀ j, ∑ i, W' i j = q j := fun j ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      by_cases hja : j = a
      · subst hja
        have hsum : ∑ i ∈ U, W' i j = C * (1 - δ / C) := by
          have hc : ∀ i ∈ U, W' i j = W i j * (1 - δ / C) := fun i hi ↦ by
            have hia : i ≠ j := Finset.ne_of_mem_erase hi
            dsimp only [W']; rw [ite_eq_right hia, ite_eq_left rfl]
          rw [Finset.sum_congr rfl hc, ← Finset.sum_mul]
        have hdiag : W' j j = W j j + δ := by dsimp only [W']; simp
        rw [hdiag, hsum]
        have hcancel : C * (1 - δ / C) = C - δ := by field_simp [hC_pos.ne']
        linarith
      · have hfirst : W' a j = W a j * (1 - δ / R) := by
          dsimp only [W']; rw [ite_eq_left rfl, ite_eq_right hja]
        have hsum : ∑ i ∈ U, W' i j = (∑ i ∈ U, W i j) + δ / (R * C) * C * W a j := by
          have hcongr : ∀ i ∈ U, W' i j = W i j + (δ / (R * C) * W i a) * W a j := fun i hi ↦ by
            have hia : i ≠ a := Finset.ne_of_mem_erase hi
            dsimp only [W']; rw [ite_eq_right hia, ite_eq_right hja]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← Finset.sum_mul]
          have hinner : ∑ i ∈ U, δ / (R * C) * W i a = δ / (R * C) * C := by
            rw [← Finset.mul_sum]
          rw [hinner]
        have hcol_j : W a j + ∑ i ∈ U, W i j = q j := by
          simpa [U] using (Finset.add_sum_erase Finset.univ (fun i ↦ W i j)
            (Finset.mem_univ a)).trans (hW.sum_fst j)
        have hcancel : W a j * (1 - δ / R) + δ / (R * C) * C * W a j = W a j := by
          field_simp [hR_pos.ne', hC_pos.ne']; ring
        linarith
    have hW'_coup : MeasureTheory.IsDiscreteCoupling p q W' := ⟨hW'_nn, hW'_row, hW'_col⟩
    have hW'_aa : W' a a = min (p a) (q a) := by
      dsimp only [W', δ]; simp
    have hW'_diag : ∀ b, W b b ≤ W' b b := fun b ↦ by
      by_cases hba : b = a
      · subst hba; dsimp only [W']; simp [hδ_pos.le]
      · dsimp only [W']; rw [ite_eq_right hba, ite_eq_right hba]
        have hadd : 0 ≤ δ / (R * C) * W b a * W a b :=
          mul_nonneg (mul_nonneg (div_nonneg hδ_pos.le (mul_pos hR_pos hC_pos).le)
            (hW.nonneg b a)) (hW.nonneg a b)
        linarith
    refine ⟨W', hW'_coup, hW'_aa, hW'_diag, ?_⟩
    have hdecomp : ∀ M : ι → ι → ℝ,
        (∑ i, ∑ j, ENNReal.ofReal (M i j) * d i j) =
          (∑ j ∈ U, ENNReal.ofReal (M a j) * d a j) +
          (∑ i ∈ U, ENNReal.ofReal (M i a) * d i a) +
          (∑ i ∈ U, ∑ j ∈ U, ENNReal.ofReal (M i j) * d i j) := fun M ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ENNReal.ofReal (M a j) * d a j)
        (Finset.mem_univ a)]
      have hsplit : ∑ i ∈ U, ∑ j, ENNReal.ofReal (M i j) * d i j =
          (∑ i ∈ U, ENNReal.ofReal (M i a) * d i a) +
            ∑ i ∈ U, ∑ j ∈ U, ENNReal.ofReal (M i j) * d i j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦
          (Finset.add_sum_erase Finset.univ (fun j ↦ ENNReal.ofReal (M i j) * d i j)
            (Finset.mem_univ a)).symm
      rw [hd_self a, mul_zero, zero_add, hsplit, add_assoc]
    rw [hdecomp W', hdecomp W]
    have hT1 : ∑ j ∈ U, ENNReal.ofReal (W' a j) * d a j =
        ∑ j ∈ U, ENNReal.ofReal (W a j * (1 - δ / R)) * d a j :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hja : j ≠ a := Finset.ne_of_mem_erase hj
        dsimp only [W']; rw [ite_eq_left rfl, ite_eq_right hja]
    have hT2 : ∑ i ∈ U, ENNReal.ofReal (W' i a) * d i a =
        ∑ i ∈ U, ENNReal.ofReal (W i a * (1 - δ / C)) * d i a :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hia : i ≠ a := Finset.ne_of_mem_erase hi
        dsimp only [W']; rw [ite_eq_right hia, ite_eq_left rfl]
    let α_ij : ι → ι → ℝ := fun i j ↦ δ / (R * C) * W i a * W a j
    have hα_nn : ∀ i j, 0 ≤ α_ij i j := fun i j ↦
      mul_nonneg (mul_nonneg (div_nonneg hδ_pos.le (mul_pos hR_pos hC_pos).le) (hW.nonneg i a))
        (hW.nonneg a j)
    have hT3 : ∑ i ∈ U, ∑ j ∈ U, ENNReal.ofReal (W' i j) * d i j =
        (∑ i ∈ U, ∑ j ∈ U, ENNReal.ofReal (W i j) * d i j) +
          ∑ i ∈ U, ∑ j ∈ U, ENNReal.ofReal (α_ij i j) * d i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hia : i ≠ a := Finset.ne_of_mem_erase hi
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hja : j ≠ a := Finset.ne_of_mem_erase hj
      dsimp only [W', α_ij]
      rw [ite_eq_right hia, ite_eq_right hja, ENNReal.ofReal_add (hW.nonneg i j) (hα_nn i j),
        add_mul]
    have htri_sum : (∑ i ∈ U, ∑ j ∈ U, ENNReal.ofReal (α_ij i j) * d i j) ≤
        (∑ i ∈ U, ENNReal.ofReal (W i a * (δ / C)) * d i a) +
          ∑ j ∈ U, ENNReal.ofReal (W a j * (δ / R)) * d a j := by
      calc (∑ i ∈ U, ∑ j ∈ U, ENNReal.ofReal (α_ij i j) * d i j)
          ≤ ∑ i ∈ U, ∑ j ∈ U, (ENNReal.ofReal (α_ij i j) * d i a +
              ENNReal.ofReal (α_ij i j) * d a j) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              rw [← mul_add]; gcongr; exact hd_tri i a j
        _ = (∑ i ∈ U, (∑ j ∈ U, ENNReal.ofReal (α_ij i j)) * d i a) +
              ∑ j ∈ U, (∑ i ∈ U, ENNReal.ofReal (α_ij i j)) * d a j := by
            simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
            rw [Finset.sum_comm (s := U) (t := U)
              (f := fun i j ↦ ENNReal.ofReal (α_ij i j) * d a j)]
            simp_rw [← Finset.sum_mul]
        _ = (∑ i ∈ U, ENNReal.ofReal (W i a * (δ / C)) * d i a) +
              ∑ j ∈ U, ENNReal.ofReal (W a j * (δ / R)) * d a j := by
            congr 1
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hα_nn i j)]
              have hs : ∑ j ∈ U, α_ij i j = W i a * (δ / C) := by
                dsimp only [α_ij]; rw [← Finset.mul_sum]
                change δ / (R * C) * W i a * R = W i a * (δ / C)
                field_simp [hR_pos.ne', hC_pos.ne']
              rw [hs]
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hα_nn i j)]
              have hs : ∑ i ∈ U, α_ij i j = W a j * (δ / R) := by
                dsimp only [α_ij]; rw [← Finset.sum_mul]
                have hinner : ∑ i ∈ U, δ / (R * C) * W i a = δ / (R * C) * C := by
                  rw [← Finset.mul_sum]
                rw [hinner]; field_simp [hR_pos.ne', hC_pos.ne']
              rw [hs]
    have hmerge1 : (∑ j ∈ U, ENNReal.ofReal (W a j * (1 - δ / R)) * d a j) +
        (∑ j ∈ U, ENNReal.ofReal (W a j * (δ / R)) * d a j) =
        ∑ j ∈ U, ENNReal.ofReal (W a j) * d a j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← add_mul, ← ENNReal.ofReal_add (mul_nonneg (hW.nonneg a j) h1R)
        (mul_nonneg (hW.nonneg a j) (div_nonneg hδ_pos.le hR_pos.le))]
      have hlin : W a j * (1 - δ / R) + W a j * (δ / R) = W a j := by ring
      rw [hlin]
    have hmerge2 : (∑ i ∈ U, ENNReal.ofReal (W i a * (1 - δ / C)) * d i a) +
        (∑ i ∈ U, ENNReal.ofReal (W i a * (δ / C)) * d i a) =
        ∑ i ∈ U, ENNReal.ofReal (W i a) * d i a := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← add_mul, ← ENNReal.ofReal_add (mul_nonneg (hW.nonneg i a) h1C)
        (mul_nonneg (hW.nonneg i a) (div_nonneg hδ_pos.le hC_pos.le))]
      have hlin : W i a * (1 - δ / C) + W i a * (δ / C) = W i a := by ring
      rw [hlin]
    rw [hT1, hT2, hT3]
    calc (∑ j ∈ U, ENNReal.ofReal (W a j * (1 - δ / R)) * d a j) +
          (∑ i ∈ U, ENNReal.ofReal (W i a * (1 - δ / C)) * d i a) +
          ((∑ i ∈ U, ∑ j ∈ U, ENNReal.ofReal (W i j) * d i j) +
            ∑ i ∈ U, ∑ j ∈ U, ENNReal.ofReal (α_ij i j) * d i j)
        ≤ (∑ j ∈ U, ENNReal.ofReal (W a j * (1 - δ / R)) * d a j) +
            (∑ i ∈ U, ENNReal.ofReal (W i a * (1 - δ / C)) * d i a) +
            ((∑ i ∈ U, ∑ j ∈ U, ENNReal.ofReal (W i j) * d i j) +
              ((∑ i ∈ U, ENNReal.ofReal (W i a * (δ / C)) * d i a) +
                ∑ j ∈ U, ENNReal.ofReal (W a j * (δ / R)) * d a j)) := by
          gcongr
      _ = ((∑ j ∈ U, ENNReal.ofReal (W a j * (1 - δ / R)) * d a j) +
            ∑ j ∈ U, ENNReal.ofReal (W a j * (δ / R)) * d a j) +
          ((∑ i ∈ U, ENNReal.ofReal (W i a * (1 - δ / C)) * d i a) +
            ∑ i ∈ U, ENNReal.ofReal (W i a * (δ / C)) * d i a) +
          ∑ i ∈ U, ∑ j ∈ U, ENNReal.ofReal (W i j) * d i j := by ac_rfl
      _ = (∑ j ∈ U, ENNReal.ofReal (W a j) * d a j) +
            (∑ i ∈ U, ENNReal.ofReal (W i a) * d i a) +
            ∑ i ∈ U, ∑ j ∈ U, ENNReal.ofReal (W i j) * d i j := by rw [hmerge1, hmerge2]

private lemma saturate_diag_finset {ι : Type*} [Fintype ι]
    {p q : ι → ℝ} {W : ι → ι → ℝ} (hW : MeasureTheory.IsDiscreteCoupling p q W)
    {d : ι → ι → ℝ≥0∞} (hd_self : ∀ i, d i i = 0)
    (hd_tri : ∀ i j k, d i k ≤ d i j + d j k) (s : Finset ι) :
    ∃ W' : ι → ι → ℝ,
      MeasureTheory.IsDiscreteCoupling p q W' ∧
      (∀ a ∈ s, W' a a = min (p a) (q a)) ∧
      (∑ i, ∑ j, ENNReal.ofReal (W' i j) * d i j) ≤
        ∑ i, ∑ j, ENNReal.ofReal (W i j) * d i j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨W, hW, fun _ h ↦ False.elim (Finset.notMem_empty _ h), le_rfl⟩
  | @insert a t ha ih =>
    obtain ⟨W₁, hW₁, hsat₁, hcost₁⟩ := ih
    obtain ⟨W₂, hW₂, ha₂, hmono₂, hcost₂⟩ := saturate_diag_step hW₁ hd_self hd_tri a
    refine ⟨W₂, hW₂, fun b hb ↦ ?_, hcost₂.trans hcost₁⟩
    rcases Finset.mem_insert.mp hb with rfl | hbt
    · exact ha₂
    · exact le_antisymm (le_min (hW₂.le_left b b) (hW₂.le_right b b))
        ((hsat₁ b hbt).symm.trans_le (hmono₂ b))

/-- Existence of a diagonal-saturated optimal coupling between any two finitely carried probability
measures on `HypergraphMetric H`. -/
theorem exists_optimalCoupling_diag_eq_min_of_ae_mem_finset (H : Hypergraph V)
    (μ ν : Measure (HypergraphMetric H)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∃ s : Finset (HypergraphMetric H), ∀ᵐ x ∂μ, x ∈ s)
    (hν : ∃ s : Finset (HypergraphMetric H), ∀ᵐ x ∂ν, x ∈ s) :
    ∃ π : Measure (HypergraphMetric H × HypergraphMetric H),
      IsOptimalCoupling H π μ ν ∧
      ∀ z : V(H), π {(toHypergraphMetric H z, toHypergraphMetric H z)} =
        min (μ {toHypergraphMetric H z}) (ν {toHypergraphMetric H z}) := by
  classical
  obtain ⟨sμ, hsμ⟩ := hμ
  obtain ⟨sν, hsν⟩ := hν
  let S : Finset V(H) := (sμ ∪ sν).image (ofHypergraphMetric H)
  let emb : S → HypergraphMetric H := fun i ↦ toHypergraphMetric H i.1
  have hemb_inj : Function.Injective emb :=
    (toHypergraphMetric H).injective.comp Subtype.val_injective
  have haeμ : ∀ᵐ x ∂μ, x ∈ S.image (toHypergraphMetric H) := by
    filter_upwards [hsμ] with x hx
    exact Finset.mem_image.mpr ⟨ofHypergraphMetric H x,
      Finset.mem_image.mpr ⟨x, Finset.mem_union_left _ hx, rfl⟩,
      toHypergraphMetric_ofHypergraphMetric H x⟩
  have haeν : ∀ᵐ x ∂ν, x ∈ S.image (toHypergraphMetric H) := by
    filter_upwards [hsν] with x hx
    exact Finset.mem_image.mpr ⟨ofHypergraphMetric H x,
      Finset.mem_image.mpr ⟨x, Finset.mem_union_right _ hx, rfl⟩,
      toHypergraphMetric_ofHypergraphMetric H x⟩
  let p : S → ℝ := fun i ↦ (μ {emb i}).toReal
  let q : S → ℝ := fun i ↦ (ν {emb i}).toReal
  have hμ_eq : μ = MeasureTheory.finiteProbMeasure emb p := by
    rw [Measure.ae_mem_finset_iff.mp haeμ,
      Finset.sum_image (fun _ _ _ _ h ↦ (toHypergraphMetric H).injective h),
      MeasureTheory.finiteProbMeasure_def, ← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hν_eq : ν = MeasureTheory.finiteProbMeasure emb q := by
    rw [Measure.ae_mem_finset_iff.mp haeν,
      Finset.sum_image (fun _ _ _ _ h ↦ (toHypergraphMetric H).injective h),
      MeasureTheory.finiteProbMeasure_def, ← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [ENNReal.ofReal_toReal (measure_ne_top ν _)]
  have hp : MeasureTheory.IsWeightVec p := by
    refine ⟨fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
    have huniv : μ Set.univ = 1 := measure_univ
    rw [hμ_eq, MeasureTheory.finiteProbMeasure_apply emb p MeasurableSet.univ] at huniv
    simp only [Set.indicator_univ, Pi.one_apply, mul_one] at huniv
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)] at huniv
    exact ENNReal.ofReal_eq_one.mp huniv
  have hq : MeasureTheory.IsWeightVec q := by
    refine ⟨fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
    have huniv : ν Set.univ = 1 := measure_univ
    rw [hν_eq, MeasureTheory.finiteProbMeasure_apply emb q MeasurableSet.univ] at huniv
    simp only [Set.indicator_univ, Pi.one_apply, mul_one] at huniv
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)] at huniv
    exact ENNReal.ofReal_eq_one.mp huniv
  obtain ⟨W₀, hW₀, hW₀_cost⟩ := MeasureTheory.exists_isDiscreteCoupling_wassersteinEDist_rpow_eq
    (p := 1) one_ne_zero ENNReal.one_ne_top emb emb hp hq
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hW₀_cost
  obtain ⟨W, hW, hW_diag, hW_cost⟩ := saturate_diag_finset hW₀
    (fun i ↦ edist_self (emb i)) (fun i j k ↦ edist_triangle (emb i) (emb j) (emb k)) Finset.univ
  let π := MeasureTheory.discreteCouplingMeasure emb emb W
  have hπ_coup : TauCeti.IsCoupling π μ ν := by
    rw [hμ_eq, hν_eq]
    exact MeasureTheory.isCoupling_discreteCouplingMeasure emb emb hW
  have hπ_opt : IsOptimalCoupling H π μ ν := by
    rw [isOptimalCoupling_def]
    refine ⟨hπ_coup, le_antisymm ?_ ?_⟩
    · rw [MeasureTheory.lintegral_discreteCouplingMeasure, wassersteinEDist1_def, hμ_eq, hν_eq,
        hW₀_cost]
      exact hW_cost
    · rw [wassersteinEDist1_def]
      have hae := MeasureTheory.aemeasurable_discreteCouplingMeasure emb emb W
        (fun z : HypergraphMetric H × HypergraphMetric H ↦ edist z.1 z.2)
      have hle := TauCeti.wassersteinEDist_le hπ_coup 1
      have hpow := TauCeti.eLpNorm_rpow_eq_lintegral one_ne_zero ENNReal.one_ne_top hae
      simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hpow
      exact hle.trans_eq hpow
  refine ⟨π, hπ_opt, fun z ↦ ?_⟩
  rw [show π = MeasureTheory.finiteProbMeasure
      (fun r : S × S ↦ (emb r.1, emb r.2)) (fun r : S × S ↦ W r.1 r.2) from
      MeasureTheory.discreteCouplingMeasure_eq_finiteProbMeasure emb emb W,
    MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
  by_cases hz : z ∈ S
  · let iz : S := ⟨z, hz⟩
    rw [Finset.sum_eq_single (iz, iz)]
    · dsimp only
      rw [Set.indicator_of_mem rfl, Pi.one_apply, mul_one, hW_diag iz (Finset.mem_univ iz)]
      have hmin : ENNReal.ofReal (min (μ {emb iz}).toReal (ν {emb iz}).toReal) =
          min (ENNReal.ofReal (μ {emb iz}).toReal) (ENNReal.ofReal (ν {emb iz}).toReal) :=
        Monotone.map_min (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h)
      dsimp only [p, q]
      rw [hmin, ENNReal.ofReal_toReal (measure_ne_top μ _),
        ENNReal.ofReal_toReal (measure_ne_top ν _)]
    · rintro ⟨i, j⟩ _ hij
      have hne : (emb i, emb j) ≠ (toHypergraphMetric H z, toHypergraphMetric H z) := by
        intro heq
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        exact hij (Prod.ext (hemb_inj h1) (hemb_inj h2))
      rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne), mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · have hzero :
        (∑ r : S × S, ENNReal.ofReal (W r.1 r.2) *
          ({(toHypergraphMetric H z, toHypergraphMetric H z)} : Set _).indicator 1
            (emb r.1, emb r.2)) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : (emb r.1, emb r.2) ≠ (toHypergraphMetric H z, toHypergraphMetric H z) := by
        intro heq
        have h1 : r.1.1 = z := (toHypergraphMetric H).injective (Prod.mk.inj heq).1
        exact hz (h1 ▸ r.1.2)
      rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne), mul_zero]
    have hμz : μ {toHypergraphMetric H z} = 0 := by
      have hnot : toHypergraphMetric H z ∉ S.image (toHypergraphMetric H) := by
        intro hmem
        obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp hmem
        exact hz ((toHypergraphMetric H).injective hwz ▸ hw)
      exact measure_mono_null (Set.singleton_subset_iff.mpr hnot) (mem_ae_iff.mp haeμ)
    have hνz : ν {toHypergraphMetric H z} = 0 := by
      have hnot : toHypergraphMetric H z ∉ S.image (toHypergraphMetric H) := by
        intro hmem
        obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp hmem
        exact hz ((toHypergraphMetric H).injective hwz ▸ hw)
      exact measure_mono_null (Set.singleton_subset_iff.mpr hnot) (mem_ae_iff.mp haeν)
    rw [hzero, hμz, hνz, min_self]

/-- On a hypergraph with countable vertex set, every pair of probability measures with finite
atomic support admits a diagonal-saturated optimal coupling. -/
theorem exists_optimalCoupling_diag_eq_min (H : Hypergraph V) [Countable V(H)]
    (μ ν : Measure (HypergraphMetric H)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteSupportMeasure μ) (hν : HasFiniteSupportMeasure ν) :
    ∃ π : Measure (HypergraphMetric H × HypergraphMetric H),
      IsOptimalCoupling H π μ ν ∧
      ∀ z : V(H), π {(toHypergraphMetric H z, toHypergraphMetric H z)} =
        min (μ {toHypergraphMetric H z}) (ν {toHypergraphMetric H z}) := by
  have _ : Countable (HypergraphMetric H) := (toHypergraphMetric H).symm.countable_iff.mpr ‹_›
  rw [hasFiniteSupportMeasure_def] at hμ hν
  have haeμ : ∀ᵐ x ∂μ, x ∈ hμ.toFinset := by
    rw [ae_iff, ← Set.biUnion_of_singleton {x | x ∉ hμ.toFinset}]
    refine (measure_biUnion_null_iff (Set.countable_univ.mono (Set.subset_univ _))).mpr
      fun x hx ↦ ?_
    by_contra hne
    exact hx ((Set.Finite.mem_toFinset hμ).mpr hne)
  have haeν : ∀ᵐ x ∂ν, x ∈ hν.toFinset := by
    rw [ae_iff, ← Set.biUnion_of_singleton {x | x ∉ hν.toFinset}]
    refine (measure_biUnion_null_iff (Set.countable_univ.mono (Set.subset_univ _))).mpr
      fun x hx ↦ ?_
    by_contra hne
    exact hx ((Set.Finite.mem_toFinset hν).mpr hne)
  exact exists_optimalCoupling_diag_eq_min_of_ae_mem_finset H μ ν
    ⟨hμ.toFinset, haeμ⟩ ⟨hν.toFinset, haeν⟩

end DiagonalSaturation

section LazyWalkTransport

variable {V : Type*}

/-- The finite closed `1`-ball `{u} ∪ N(u)` in `V(H)` around `u`. -/
noncomputable def closedBallFinset {H : Hypergraph V} (hLF : IsLocallyFinite H)
    (hFL : IsFiniteLoopless H) (u : V(H)) : Finset V(H) := by
  classical
  let _ := twoSectionLocallyFinite hLF hFL
  exact insert u ((twoSection H).neighborFinset u)

/-- Membership characterization for `closedBallFinset`. -/
theorem mem_closedBallFinset_iff {H : Hypergraph V} (hLF : IsLocallyFinite H)
    (hFL : IsFiniteLoopless H) (u z : V(H)) :
    z ∈ closedBallFinset hLF hFL u ↔ z = u ∨ HAdj H u.1 z.1 := by
  classical
  let _ := twoSectionLocallyFinite hLF hFL
  change z ∈ insert u ((twoSection H).neighborFinset u) ↔ _
  rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset, twoSection_adj]

private lemma mem_closedBallFinset_self {H : Hypergraph V} (hLF : IsLocallyFinite H)
    (hFL : IsFiniteLoopless H) (u : V(H)) :
    u ∈ closedBallFinset hLF hFL u :=
  (mem_closedBallFinset_iff hLF hFL u u).mpr (Or.inl rfl)

private lemma edist_le_one_of_mem_closedBallFinset {H : Hypergraph V} (hLF : IsLocallyFinite H)
    (hFL : IsFiniteLoopless H) {u z : V(H)} (hz : z ∈ closedBallFinset hLF hFL u) :
    H.edist u.1 z.1 ≤ 1 := by
  rcases (mem_closedBallFinset_iff hLF hFL u z).mp hz with rfl | hadj
  · simp
  · rw [hadj.edist_eq_one]

/-- Every vertex in `closedBallFinset hLF hFL u` is reachable from `u` in `twoSection H`. -/
theorem reachable_twoSection_of_mem_closedBallFinset {H : Hypergraph V}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H) {u z : V(H)}
    (hz : z ∈ closedBallFinset hLF hFL u) :
    (twoSection H).Reachable u z := by
  rcases (mem_closedBallFinset_iff hLF hFL u z).mp hz with rfl | hadj
  · exact SimpleGraph.Reachable.refl _
  · exact (twoSection_adj.mpr hadj).reachable

private lemma edist_le_three_of_closedBallFinset {H : Hypergraph V} (hLF : IsLocallyFinite H)
    (hFL : IsFiniteLoopless H) {x y : V} (hxy : HAdj H x y)
    {z w : V(H)} (hz : z ∈ closedBallFinset hLF hFL ⟨x, hxy.mem_left⟩)
    (hw : w ∈ closedBallFinset hLF hFL ⟨y, hxy.mem_right⟩) :
    H.edist z.1 w.1 ≤ 3 := by
  have h1 : H.edist z.1 x ≤ 1 := by
    rw [Hypergraph.edist_comm]
    exact edist_le_one_of_mem_closedBallFinset hLF hFL hz
  have h2 : H.edist x y = 1 := hxy.edist_eq_one
  have h3 : H.edist y w.1 ≤ 1 := edist_le_one_of_mem_closedBallFinset hLF hFL hw
  calc H.edist z.1 w.1
      ≤ H.edist z.1 x + H.edist x w.1 := Hypergraph.edist_triangle H z.1 x w.1
    _ ≤ H.edist z.1 x + (H.edist x y + H.edist y w.1) := by
        gcongr; exact Hypergraph.edist_triangle H x y w.1
    _ ≤ 1 + (1 + 1) := by gcongr; rw [h2]
    _ = 3 := rfl

private lemma vertReachable_of_closedBallFinset {H : Hypergraph V} (hLF : IsLocallyFinite H)
    (hFL : IsFiniteLoopless H) {x y : V} (hxy : HAdj H x y)
    {z w : V(H)} (hz : z ∈ closedBallFinset hLF hFL ⟨x, hxy.mem_left⟩)
    (hw : w ∈ closedBallFinset hLF hFL ⟨y, hxy.mem_right⟩) :
    H.VertReachable z.1 w.1 := by
  rw [← twoSection_reachable_iff]
  exact (reachable_twoSection_of_mem_closedBallFinset hLF hFL hz).symm.trans
    ((twoSection_adj.mpr hxy).reachable.trans
      (reachable_twoSection_of_mem_closedBallFinset hLF hFL hw))

private lemma edist_toHypergraphMetric_eq_ofReal_dist {H : Hypergraph V} {z w : V(H)}
    (hr : H.VertReachable z.1 w.1) :
    edist (toHypergraphMetric H z) (toHypergraphMetric H w) =
      ENNReal.ofReal (H.dist z.1 w.1 : ℝ) := by
  rw [edist_toHypergraphMetric, ← twoSection_edist, ← twoSection_dist,
    ← (twoSection_reachable_iff.mpr hr).coe_dist_eq_edist, ENat.toENNReal_coe,
    ENNReal.ofReal_natCast]

private lemma lazyWalkMeasure_eq_finiteProbMeasure_closedBall {H : Hypergraph V} {P : V → V → ℝ}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H) (hP : IsNeighborStepKernel H P)
    (α : ℝ) {x : V} (hx : x ∈ V(H)) (hniso : ¬ H.IsIsolated x) :
    lazyWalkMeasure H P α x =
      MeasureTheory.finiteProbMeasure
        (fun z : closedBallFinset hLF hFL ⟨x, hx⟩ ↦ toHypergraphMetric H z.1)
        (fun z : closedBallFinset hLF hFL ⟨x, hx⟩ ↦ lazyStepWeight P α x z.1.1) := by
  classical
  obtain ⟨_, hsupp, _⟩ := (isNeighborStepKernel_def H P).mp hP x hx hniso
  let B := closedBallFinset hLF hFL ⟨x, hx⟩
  have hmemB : ∀ z : V(H), lazyStepWeight P α x z.1 ≠ 0 → z ∈ B := fun z hz ↦ by
    rw [mem_closedBallFinset_iff]
    by_cases hzx : z.1 = x
    · exact Or.inl (Subtype.ext hzx)
    · rw [lazyStepWeight_def] at hz
      dsimp only at hz
      rw [ite_eq_right hzx] at hz
      exact Or.inr (hsupp z.1 (right_ne_zero_of_mul hz))
  let μz : V(H) → Measure (HypergraphMetric H) := fun z ↦
    ENNReal.ofReal (lazyStepWeight P α x z.1) • Measure.dirac (toHypergraphMetric H z)
  rw [lazyWalkMeasure_def, MeasureTheory.finiteProbMeasure_def]
  change Measure.sum μz = ∑ z : B, μz z.1
  rw [Finset.sum_coe_sort B μz, ← Measure.sum_add_sum_compl (B : Set V(H)) μz]
  have hcompl : (Measure.sum fun i : ↥(B : Set V(H))ᶜ ↦ μz i.1) = 0 := by
    rw [Measure.sum_eq_zero]; intro i
    have h0 : lazyStepWeight P α x i.1.1 = 0 := by by_contra hne; exact i.2 (hmemB i.1 hne)
    simp [μz, h0]
  rw [hcompl, add_zero]
  exact Measure.sum_coe_finset B μz

private lemma isWeightVec_lazyStepWeight_closedBall {H : Hypergraph V} {P : V → V → ℝ}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H) (hP : IsNeighborStepKernel H P)
    {α : ℝ} (hα : α ∈ Set.Icc 0 1) {x : V} (hx : x ∈ V(H)) (hniso : ¬ H.IsIsolated x) :
    MeasureTheory.IsWeightVec
      (fun z : closedBallFinset hLF hFL ⟨x, hx⟩ ↦ lazyStepWeight P α x z.1.1) := by
  obtain ⟨hnn, _, _⟩ := (isNeighborStepKernel_def H P).mp hP x hx hniso
  have hnnW : ∀ z : closedBallFinset hLF hFL ⟨x, hx⟩, 0 ≤ lazyStepWeight P α x z.1.1 := fun z ↦ by
    rw [lazyStepWeight_def]; dsimp only; split_ifs
    · exact hα.1
    · exact mul_nonneg (sub_nonneg.mpr hα.2) (hnn z.1.1)
  refine ⟨hnnW, ?_⟩
  have hprob := isProbabilityMeasure_lazyWalkMeasure hLF hFL hP hα hx hniso
  have huniv : lazyWalkMeasure H P α x Set.univ = 1 := @measure_univ _ _ _ hprob
  rw [lazyWalkMeasure_eq_finiteProbMeasure_closedBall hLF hFL hP α hx hniso,
    MeasureTheory.finiteProbMeasure_apply _ _ MeasurableSet.univ] at huniv
  simp only [Set.indicator_univ, Pi.one_apply, mul_one] at huniv
  rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hnnW z)] at huniv
  exact ENNReal.ofReal_eq_one.mp huniv

/-- Every neighbor-supported `lazyWalkMeasure` is carried almost everywhere on a finite set,
yielding a diagonal-saturated optimal coupling without countability assumptions on `V`. -/
theorem exists_optimalCoupling_diag_eq_min_lazyWalkMeasure {H : Hypergraph V}
    {P Q : V → V → ℝ} (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H)
    (hP : IsNeighborStepKernel H P) (hQ : IsNeighborStepKernel H Q)
    {α β : ℝ} (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1)
    {x y : V} (hx : x ∈ V(H)) (hniso_x : ¬ H.IsIsolated x)
    (hy : y ∈ V(H)) (hniso_y : ¬ H.IsIsolated y) :
    ∃ π : Measure (HypergraphMetric H × HypergraphMetric H),
      IsOptimalCoupling H π (lazyWalkMeasure H P α x) (lazyWalkMeasure H Q β y) ∧
      ∀ z : V(H), π {(toHypergraphMetric H z, toHypergraphMetric H z)} =
        min (lazyWalkMeasure H P α x {toHypergraphMetric H z})
          (lazyWalkMeasure H Q β y {toHypergraphMetric H z}) := by
  classical
  let _ := isProbabilityMeasure_lazyWalkMeasure hLF hFL hP hα hx hniso_x
  let _ := isProbabilityMeasure_lazyWalkMeasure hLF hFL hQ hβ hy hniso_y
  have hae_x : ∃ s : Finset (HypergraphMetric H),
      ∀ᵐ z ∂(lazyWalkMeasure H P α x), z ∈ s := by
    rw [lazyWalkMeasure_eq_finiteProbMeasure_closedBall hLF hFL hP α hx hniso_x]
    exact ⟨_, MeasureTheory.finiteProbMeasure_ae_mem_image _ _⟩
  have hae_y : ∃ s : Finset (HypergraphMetric H),
      ∀ᵐ z ∂(lazyWalkMeasure H Q β y), z ∈ s := by
    rw [lazyWalkMeasure_eq_finiteProbMeasure_closedBall hLF hFL hQ β hy hniso_y]
    exact ⟨_, MeasureTheory.finiteProbMeasure_ae_mem_image _ _⟩
  exact exists_optimalCoupling_diag_eq_min_of_ae_mem_finset H _ _ hae_x hae_y

/-- Diagonal-saturated optimal coupling for `lazyEEMeasure` across adjacent vertices
`HAdj H x y`. -/
theorem exists_optimalCoupling_diag_eq_min_lazyEEMeasure {H : Hypergraph V}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H) {x y : V} (hxy : HAdj H x y)
    {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    ∃ π : Measure (HypergraphMetric H × HypergraphMetric H),
      IsOptimalCoupling H π (lazyEEMeasure H α x) (lazyEEMeasure H α y) ∧
      ∀ z : V(H), π {(toHypergraphMetric H z, toHypergraphMetric H z)} =
        min (lazyEEMeasure H α x {toHypergraphMetric H z})
          (lazyEEMeasure H α y {toHypergraphMetric H z}) := by
  rw [lazyEEMeasure_def, lazyEEMeasure_def]
  exact exists_optimalCoupling_diag_eq_min_lazyWalkMeasure hLF hFL
    (isNeighborStepKernel_eeStepProb hLF hFL) (isNeighborStepKernel_eeStepProb hLF hFL)
    hα hα hxy.mem_left hxy.not_isIsolated_left hxy.mem_right hxy.symm.not_isIsolated_left

/-- Across strictly adjacent vertices `HAdj H x y`, the extended `1`-Wasserstein cost between
neighbor-supported lazy walk measures is at most `3`. -/
theorem wassersteinEDist1_lazyWalkMeasure_le_three {H : Hypergraph V} {P Q : V → V → ℝ}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H)
    (hP : IsNeighborStepKernel H P) (hQ : IsNeighborStepKernel H Q)
    {x y : V} (hxy : HAdj H x y) {α β : ℝ} (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) :
    wassersteinEDist1 H (lazyWalkMeasure H P α x) (lazyWalkMeasure H Q β y) ≤ 3 := by
  have hx := hxy.mem_left
  have hy := hxy.mem_right
  have hniso_x := hxy.not_isIsolated_left
  have hniso_y := hxy.symm.not_isIsolated_left
  have hwx := isWeightVec_lazyStepWeight_closedBall hLF hFL hP hα hx hniso_x
  have hwy := isWeightVec_lazyStepWeight_closedBall hLF hFL hQ hβ hy hniso_y
  rw [wassersteinEDist1_def,
    lazyWalkMeasure_eq_finiteProbMeasure_closedBall hLF hFL hP α hx hniso_x,
    lazyWalkMeasure_eq_finiteProbMeasure_closedBall hLF hFL hQ β hy hniso_y]
  have hle := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
    (p := 1) one_ne_zero ENNReal.one_ne_top
    (fun z : closedBallFinset hLF hFL ⟨x, hx⟩ ↦ toHypergraphMetric H z.1)
    (fun w : closedBallFinset hLF hFL ⟨y, hy⟩ ↦ toHypergraphMetric H w.1)
    (MeasureTheory.isDiscreteCoupling_mul hwx hwy)
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hle
  refine hle.trans ?_
  calc (∑ z : closedBallFinset hLF hFL ⟨x, hx⟩, ∑ w : closedBallFinset hLF hFL ⟨y, hy⟩,
          ENNReal.ofReal (lazyStepWeight P α x z.1.1 * lazyStepWeight Q β y w.1.1) *
            edist (toHypergraphMetric H z.1) (toHypergraphMetric H w.1))
      ≤ ∑ z : closedBallFinset hLF hFL ⟨x, hx⟩, ∑ w : closedBallFinset hLF hFL ⟨y, hy⟩,
          ENNReal.ofReal (lazyStepWeight P α x z.1.1 * lazyStepWeight Q β y w.1.1) * 3 :=
        Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun w _ ↦ by
          gcongr
          rw [edist_toHypergraphMetric]
          exact (ENat.toENNReal_mono
            (edist_le_three_of_closedBallFinset hLF hFL hxy z.2 w.2)).trans_eq (by simp)
    _ = ENNReal.ofReal (∑ z : closedBallFinset hLF hFL ⟨x, hx⟩,
          ∑ w : closedBallFinset hLF hFL ⟨y, hy⟩,
            lazyStepWeight P α x z.1.1 * lazyStepWeight Q β y w.1.1) * 3 := by
        simp_rw [← Finset.sum_mul,
          ← ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ mul_nonneg (hwx.nonneg _) (hwy.nonneg w))]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ Finset.sum_nonneg fun w _ ↦
          mul_nonneg (hwx.nonneg z) (hwy.nonneg w))]
    _ = 3 := by
        have hsum1 : (∑ z : closedBallFinset hLF hFL ⟨x, hx⟩,
            ∑ w : closedBallFinset hLF hFL ⟨y, hy⟩,
              lazyStepWeight P α x z.1.1 * lazyStepWeight Q β y w.1.1) = 1 := by
          simp_rw [← Finset.mul_sum, hwy.sum_eq_one, mul_one, hwx.sum_eq_one]
        rw [hsum1, ENNReal.ofReal_one, one_mul]

/-- Across strictly adjacent vertices `HAdj H x y`, the extended `1`-Wasserstein cost between
neighbor-supported lazy walk measures is finite. -/
theorem wassersteinEDist1_lazyWalkMeasure_ne_top {H : Hypergraph V} {P Q : V → V → ℝ}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H)
    (hP : IsNeighborStepKernel H P) (hQ : IsNeighborStepKernel H Q)
    {x y : V} (hxy : HAdj H x y) {α β : ℝ} (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) :
    wassersteinEDist1 H (lazyWalkMeasure H P α x) (lazyWalkMeasure H Q β y) ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp)
    (wassersteinEDist1_lazyWalkMeasure_le_three hLF hFL hP hQ hxy hα hβ)

/-- Weak Kantorovich--Rubinstein duality on `HypergraphMetric H`: for any `1`-Lipschitz function
`f : V(H) → ℝ` integrable under `μ` and `ν` with finite `wassersteinEDist1 H μ ν`, the difference
of expectations is at most `wassersteinDist1 H μ ν`. -/
theorem integral_sub_integral_le_wassersteinDist1 (H : Hypergraph V)
    (μ ν : Measure (HypergraphMetric H)) (hfin : wassersteinEDist1 H μ ν ≠ ⊤)
    {f : V(H) → ℝ} (hf : IsOneLipschitz H f)
    (hμ : Integrable (fun z ↦ f (ofHypergraphMetric H z)) μ)
    (hν : Integrable (fun z ↦ f (ofHypergraphMetric H z)) ν) :
    ∫ z, f (ofHypergraphMetric H z) ∂μ - ∫ z, f (ofHypergraphMetric H z) ∂ν ≤
      wassersteinDist1 H μ ν := by
  have hlip : LipschitzWith 1 (fun z ↦ f (ofHypergraphMetric H z)) :=
    (isOneLipschitz_iff_lipschitzWith H f).mp hf
  have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hlip hμ hν
  rw [← wassersteinEDist1_def] at hkr
  rw [wassersteinDist1_def]
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hkr

/-- Weak Kantorovich--Rubinstein duality specialized to neighbor-supported lazy walk measures
across strictly adjacent vertices `HAdj H x y`. -/
theorem integral_sub_integral_le_wassersteinDist1_lazyWalkMeasure {H : Hypergraph V}
    {P : V → V → ℝ} (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H)
    (hP : IsNeighborStepKernel H P) {x y : V} (hxy : HAdj H x y)
    {α : ℝ} (hα : α ∈ Set.Icc 0 1) {f : V(H) → ℝ} (hf : IsOneLipschitz H f) :
    ∫ z, f (ofHypergraphMetric H z) ∂(lazyWalkMeasure H P α x) -
        ∫ z, f (ofHypergraphMetric H z) ∂(lazyWalkMeasure H P α y) ≤
      wassersteinDist1 H (lazyWalkMeasure H P α x) (lazyWalkMeasure H P α y) := by
  obtain ⟨_, hsupp_x, _⟩ := (isNeighborStepKernel_def H P).mp hP x hxy.mem_left
    hxy.not_isIsolated_left
  obtain ⟨_, hsupp_y, _⟩ := (isNeighborStepKernel_def H P).mp hP y hxy.mem_right
    hxy.symm.not_isIsolated_left
  exact integral_sub_integral_le_wassersteinDist1 H _ _
    (wassersteinEDist1_lazyWalkMeasure_ne_top hLF hFL hP hP hxy hα hα) hf
    (integrable_lazyWalkMeasure hLF hFL hsupp_x α hxy.mem_left _)
    (integrable_lazyWalkMeasure hLF hFL hsupp_y α hxy.mem_right _)

private noncomputable def closedBallPMF {H : Hypergraph V} {P : V → V → ℝ}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H) (hP : IsNeighborStepKernel H P)
    {α : ℝ} (hα : α ∈ Set.Icc 0 1) {x : V} (hx : x ∈ V(H)) (hniso : ¬ H.IsIsolated x) :
    PMF (closedBallFinset hLF hFL ⟨x, hx⟩) :=
  let hw := isWeightVec_lazyStepWeight_closedBall hLF hFL hP hα hx hniso
  PMF.ofFintype (fun z ↦ ENNReal.ofReal (lazyStepWeight P α x z.1.1)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hw.nonneg z), hw.sum_eq_one, ENNReal.ofReal_one]

private lemma closedBallPMF_toReal {H : Hypergraph V} {P : V → V → ℝ}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H) (hP : IsNeighborStepKernel H P)
    {α : ℝ} (hα : α ∈ Set.Icc 0 1) {x : V} (hx : x ∈ V(H)) (hniso : ¬ H.IsIsolated x)
    (z : closedBallFinset hLF hFL ⟨x, hx⟩) :
    (closedBallPMF hLF hFL hP hα hx hniso z).toReal = lazyStepWeight P α x z.1.1 := by
  have hw := isWeightVec_lazyStepWeight_closedBall hLF hFL hP hα hx hniso
  change (ENNReal.ofReal (lazyStepWeight P α x z.1.1)).toReal = _
  exact ENNReal.toReal_ofReal (hw.nonneg z)

private lemma sum_ofReal_mul_edist_closedBall {H : Hypergraph V}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H) {x y : V} (hxy : HAdj H x y)
    (W : closedBallFinset hLF hFL ⟨x, hxy.mem_left⟩ →
      closedBallFinset hLF hFL ⟨y, hxy.mem_right⟩ → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) :
    (∑ i : closedBallFinset hLF hFL ⟨x, hxy.mem_left⟩,
      ∑ j : closedBallFinset hLF hFL ⟨y, hxy.mem_right⟩,
        ENNReal.ofReal (W i j) * edist (toHypergraphMetric H i.1) (toHypergraphMetric H j.1)) =
      ENNReal.ofReal (∑ i : closedBallFinset hLF hFL ⟨x, hxy.mem_left⟩,
        ∑ j : closedBallFinset hLF hFL ⟨y, hxy.mem_right⟩,
          (H.dist i.1.1 j.1.1 : ℝ) * W i j) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (Nat.cast_nonneg _) (hW i j))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hW i j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hr := vertReachable_of_closedBallFinset hLF hFL hxy i.2 j.2
  rw [edist_toHypergraphMetric_eq_ofReal_dist hr,
    mul_comm (H.dist i.1.1 j.1.1 : ℝ), ENNReal.ofReal_mul (hW i j)]

/-- Strong Kantorovich--Rubinstein dual attainment: across strictly adjacent vertices `HAdj H x y`
for `α ∈ Set.Icc 0 1`, there exists an optimal Kantorovich potential `f : V(H) → ℝ` for
`lazyWalkMeasure H P α x` and `lazyWalkMeasure H P α y`. -/
theorem exists_isOptimalPotential_lazyWalkMeasure {H : Hypergraph V} {P : V → V → ℝ}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H) (hP : IsNeighborStepKernel H P)
    {x y : V} (hxy : HAdj H x y) {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    ∃ f : V(H) → ℝ,
      IsOptimalPotential H f (lazyWalkMeasure H P α x) (lazyWalkMeasure H P α y) := by
  classical
  have hx := hxy.mem_left
  have hy := hxy.mem_right
  have hniso_x := hxy.not_isIsolated_left
  have hniso_y := hxy.symm.not_isIsolated_left
  let Sx := closedBallFinset hLF hFL ⟨x, hx⟩
  let Sy := closedBallFinset hLF hFL ⟨y, hy⟩
  let μP := closedBallPMF hLF hFL hP hα hx hniso_x
  let νP := closedBallPMF hLF hFL hP hα hy hniso_y
  have hwx := isWeightVec_lazyStepWeight_closedBall hLF hFL hP hα hx hniso_x
  have hwy := isWeightVec_lazyStepWeight_closedBall hLF hFL hP hα hy hniso_y
  let c : Sx × Sy → ℝ := fun p ↦ (H.dist p.1.1.1 p.2.1.1 : ℝ)
  obtain ⟨A, φ, ψ, hAmin, hfeas, heq⟩ := TauCeti.exists_cost_eq_finiteDualValue c μP νP
  have hW_le_cost : ∀ B : TauCeti.TransportMatrix μP νP,
      wassersteinDist1 H (lazyWalkMeasure H P α x) (lazyWalkMeasure H P α y) ≤ B.cost c :=
    fun B ↦ by
      have hle := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
        (p := 1) one_ne_zero ENNReal.one_ne_top
        (fun i : Sx ↦ toHypergraphMetric H i.1) (fun j : Sy ↦ toHypergraphMetric H j.1)
        (W := fun i j ↦ B.toRealFun (i, j))
        ⟨fun i j ↦ B.toRealFun_nonneg (i, j),
          fun i ↦ by simpa [μP, closedBallPMF_toReal] using B.sum_toRealFun_row i,
          fun j ↦ by simpa [νP, closedBallPMF_toReal] using B.sum_toRealFun_col j⟩
      simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hle
      rw [← lazyWalkMeasure_eq_finiteProbMeasure_closedBall hLF hFL hP α hx hniso_x,
        ← lazyWalkMeasure_eq_finiteProbMeasure_closedBall hLF hFL hP α hy hniso_y,
        sum_ofReal_mul_edist_closedBall hLF hFL hxy _ (fun i j ↦ B.toRealFun_nonneg (i, j)),
        show (∑ i : Sx, ∑ j : Sy, (H.dist i.1.1 j.1.1 : ℝ) * B.toRealFun (i, j)) = B.cost c by
          rw [B.cost_def, Fintype.sum_prod_type]] at hle
      have hnn : 0 ≤ B.cost c := by
        rw [B.cost_def]
        exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (Nat.cast_nonneg _) (B.toRealFun_nonneg q)
      rw [wassersteinDist1_def, wassersteinEDist1_def]
      simpa [ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  obtain ⟨Wopt, hWopt, hWopt_eq⟩ :=
    MeasureTheory.exists_isDiscreteCoupling_wassersteinEDist_rpow_eq
      (p := 1) one_ne_zero ENNReal.one_ne_top
      (fun i : Sx ↦ toHypergraphMetric H i.1) (fun j : Sy ↦ toHypergraphMetric H j.1) hwx hwy
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hWopt_eq
  let Bopt := TauCeti.TransportMatrix.ofRealFun (μ := μP) (ν := νP)
    (f := fun p ↦ Wopt p.1 p.2) ⟨fun p ↦ hWopt.nonneg p.1 p.2,
      fun i ↦ by simpa [μP, closedBallPMF_toReal] using hWopt.sum_snd i,
      fun j ↦ by simpa [νP, closedBallPMF_toReal] using hWopt.sum_fst j⟩
  have hBopt_cost : Bopt.cost c =
      wassersteinDist1 H (lazyWalkMeasure H P α x) (lazyWalkMeasure H P α y) := by
    rw [← lazyWalkMeasure_eq_finiteProbMeasure_closedBall hLF hFL hP α hx hniso_x,
      ← lazyWalkMeasure_eq_finiteProbMeasure_closedBall hLF hFL hP α hy hniso_y,
      sum_ofReal_mul_edist_closedBall hLF hFL hxy Wopt hWopt.nonneg,
      show (∑ i : Sx, ∑ j : Sy, (H.dist i.1.1 j.1.1 : ℝ) * Wopt i j) = Bopt.cost c by
        rw [TauCeti.TransportMatrix.cost_ofRealFun, Fintype.sum_prod_type]] at hWopt_eq
    have hnn : 0 ≤ Bopt.cost c := by
      rw [TauCeti.TransportMatrix.cost_ofRealFun]
      exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (Nat.cast_nonneg _) (hWopt.nonneg q.1 q.2)
    rw [wassersteinDist1_def, wassersteinEDist1_def, hWopt_eq, ENNReal.toReal_ofReal hnn]
  have hAcost : A.cost c =
      wassersteinDist1 H (lazyWalkMeasure H P α x) (lazyWalkMeasure H P α y) :=
    le_antisymm (hBopt_cost ▸ hAmin Bopt) (hW_le_cost A)
  have hSy_ne : Sy.Nonempty := ⟨⟨y, hy⟩, mem_closedBallFinset_self hLF hFL ⟨y, hy⟩⟩
  let f : V(H) → ℝ := (twoSection H).graphInfPotential hSy_ne ⟨x, hx⟩ ψ
  have hlip : IsOneLipschitz H f := by
    rw [isOneLipschitz_def]
    exact (twoSection H).lipschitz_graphInfPotential hSy_ne ⟨x, hx⟩ ψ
  refine ⟨f, (isOptimalPotential_def H f _ _).mpr ⟨hlip, le_antisymm
    (integral_sub_integral_le_wassersteinDist1_lazyWalkMeasure hLF hFL hP hxy hα hlip) ?_⟩⟩
  rw [← hAcost, heq, TauCeti.finiteDualValue_def,
    lazyWalkMeasure_eq_finiteProbMeasure_closedBall hLF hFL hP α hx hniso_x,
    lazyWalkMeasure_eq_finiteProbMeasure_closedBall hLF hFL hP α hy hniso_y,
    MeasureTheory.integral_finiteProbMeasure _ hwx.nonneg,
    MeasureTheory.integral_finiteProbMeasure _ hwy.nonneg]
  simp only [ofHypergraphMetric_toHypergraphMetric, smul_eq_mul]
  have h1 : (∑ i : Sx, (μP i).toReal * φ i) ≤
      ∑ i : Sx, lazyStepWeight P α x i.1.1 * f i.1 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [closedBallPMF_toReal]
    refine mul_le_mul_of_nonneg_left ?_ (hwx.nonneg i)
    dsimp only [f]
    rw [(twoSection H).graphInfPotential_of_reachable hSy_ne ⟨x, hx⟩ ψ
      (reachable_twoSection_of_mem_closedBallFinset hLF hFL i.2)]
    refine Finset.le_inf' _ _ fun j _ ↦ ?_
    have hf_ij := hfeas i j
    rw [twoSection_dist]
    linarith [hf_ij]
  have h2 : (∑ j : Sy, (νP j).toReal * ψ j) ≤
      -(∑ j : Sy, lazyStepWeight P α y j.1.1 * f j.1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [closedBallPMF_toReal, ← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ (hwy.nonneg j)
    dsimp only [f]
    have hrj : (twoSection H).Reachable ⟨x, hx⟩ j.1 :=
      (twoSection_adj.mpr hxy).reachable.trans
        (reachable_twoSection_of_mem_closedBallFinset hLF hFL j.2)
    rw [(twoSection H).graphInfPotential_of_reachable hSy_ne ⟨x, hx⟩ ψ hrj]
    have hle := Finset.inf'_le (fun w : Sy ↦ ((twoSection H).dist j.1 w.1 : ℝ) - ψ w)
      (Finset.mem_univ j)
    simp only [SimpleGraph.dist_self, Nat.cast_zero, zero_sub] at hle
    linarith
  linarith

/-- Kantorovich--Rubinstein duality supremum formula for neighbor-supported lazy walk measures
across strictly adjacent vertices `HAdj H x y`. -/
theorem wassersteinDist1_lazyWalkMeasure_eq_sSup {H : Hypergraph V} {P : V → V → ℝ}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H) (hP : IsNeighborStepKernel H P)
    {x y : V} (hxy : HAdj H x y) {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    wassersteinDist1 H (lazyWalkMeasure H P α x) (lazyWalkMeasure H P α y) =
      sSup {r : ℝ | ∃ f : V(H) → ℝ, IsOneLipschitz H f ∧
        r = ∫ z, f (ofHypergraphMetric H z) ∂(lazyWalkMeasure H P α x) -
          ∫ z, f (ofHypergraphMetric H z) ∂(lazyWalkMeasure H P α y)} := by
  obtain ⟨f, hf⟩ := exists_isOptimalPotential_lazyWalkMeasure hLF hFL hP hxy hα
  rw [isOptimalPotential_def] at hf
  symm
  refine IsGreatest.csSup_eq ⟨⟨f, hf.1, hf.2.symm⟩, ?_⟩
  rintro r ⟨g, hg, rfl⟩
  exact integral_sub_integral_le_wassersteinDist1_lazyWalkMeasure hLF hFL hP hxy hα hg

/-- Dual attainment of optimal Kantorovich potentials for `lazyEEMeasure` across strictly adjacent
vertices `HAdj H x y`. -/
theorem exists_isOptimalPotential {H : Hypergraph V}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H)
    {x y : V} (hxy : HAdj H x y) {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    ∃ f : V(H) → ℝ, IsOptimalPotential H f (lazyEEMeasure H α x) (lazyEEMeasure H α y) := by
  rw [lazyEEMeasure_def, lazyEEMeasure_def]
  exact exists_isOptimalPotential_lazyWalkMeasure hLF hFL
    (isNeighborStepKernel_eeStepProb hLF hFL) hxy hα

/-- Kantorovich--Rubinstein duality supremum formula for `lazyEEMeasure` across strictly adjacent
vertices `HAdj H x y`. -/
theorem wassersteinDist1_lazyEEMeasure_eq_sSup {H : Hypergraph V}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H)
    {x y : V} (hxy : HAdj H x y) {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    wassersteinDist1 H (lazyEEMeasure H α x) (lazyEEMeasure H α y) =
      sSup {r : ℝ | ∃ f : V(H) → ℝ, IsOneLipschitz H f ∧
        r = ∫ z, f (ofHypergraphMetric H z) ∂(lazyEEMeasure H α x) -
          ∫ z, f (ofHypergraphMetric H z) ∂(lazyEEMeasure H α y)} := by
  rw [lazyEEMeasure_def, lazyEEMeasure_def]
  exact wassersteinDist1_lazyWalkMeasure_eq_sSup hLF hFL
    (isNeighborStepKernel_eeStepProb hLF hFL) hxy hα

private lemma integral_sub_integral_closedBall_discreteCoupling {H : Hypergraph V}
    {P : V → V → ℝ} (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H)
    (hP : IsNeighborStepKernel H P) {x y : V} (hxy : HAdj H x y)
    {α : ℝ} (hα : α ∈ Set.Icc 0 1)
    {W : closedBallFinset hLF hFL ⟨x, hxy.mem_left⟩ →
      closedBallFinset hLF hFL ⟨y, hxy.mem_right⟩ → ℝ}
    (hW : MeasureTheory.IsDiscreteCoupling
      (fun i : closedBallFinset hLF hFL ⟨x, hxy.mem_left⟩ ↦ lazyStepWeight P α x i.1.1)
      (fun j : closedBallFinset hLF hFL ⟨y, hxy.mem_right⟩ ↦ lazyStepWeight P α y j.1.1) W)
    (f : V(H) → ℝ) :
    ∫ z, f (ofHypergraphMetric H z) ∂(lazyWalkMeasure H P α x) -
        ∫ z, f (ofHypergraphMetric H z) ∂(lazyWalkMeasure H P α y) =
      ∑ i : closedBallFinset hLF hFL ⟨x, hxy.mem_left⟩,
        ∑ j : closedBallFinset hLF hFL ⟨y, hxy.mem_right⟩, W i j * (f i.1 - f j.1) := by
  have hwx := isWeightVec_lazyStepWeight_closedBall hLF hFL hP hα hxy.mem_left
    hxy.not_isIsolated_left
  have hwy := isWeightVec_lazyStepWeight_closedBall hLF hFL hP hα hxy.mem_right
    hxy.symm.not_isIsolated_left
  rw [lazyWalkMeasure_eq_finiteProbMeasure_closedBall hLF hFL hP α hxy.mem_left
      hxy.not_isIsolated_left,
    lazyWalkMeasure_eq_finiteProbMeasure_closedBall hLF hFL hP α hxy.mem_right
      hxy.symm.not_isIsolated_left,
    MeasureTheory.integral_finiteProbMeasure _ hwx.nonneg,
    MeasureTheory.integral_finiteProbMeasure _ hwy.nonneg]
  simp only [ofHypergraphMetric_toHypergraphMetric, smul_eq_mul]
  have hs1 : ∑ i : closedBallFinset hLF hFL ⟨x, hxy.mem_left⟩,
      lazyStepWeight P α x i.1.1 * f i.1 =
      ∑ i : closedBallFinset hLF hFL ⟨x, hxy.mem_left⟩,
        ∑ j : closedBallFinset hLF hFL ⟨y, hxy.mem_right⟩, W i j * f i.1 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← hW.sum_snd i, Finset.sum_mul]
  have hs2 : ∑ j : closedBallFinset hLF hFL ⟨y, hxy.mem_right⟩,
      lazyStepWeight P α y j.1.1 * f j.1 =
      ∑ i : closedBallFinset hLF hFL ⟨x, hxy.mem_left⟩,
        ∑ j : closedBallFinset hLF hFL ⟨y, hxy.mem_right⟩, W i j * f j.1 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← hW.sum_fst j, Finset.sum_mul]
  rw [hs1, hs2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (mul_sub (W i j) (f i.1) (f j.1)).symm

private lemma exists_discreteCoupling_of_isOptimalCoupling_lazyWalkMeasure {H : Hypergraph V}
    {P : V → V → ℝ} (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H)
    (hP : IsNeighborStepKernel H P) {x y : V} (hxy : HAdj H x y)
    {α : ℝ} (hα : α ∈ Set.Icc 0 1)
    {π : Measure (HypergraphMetric H × HypergraphMetric H)}
    (hπ : IsOptimalCoupling H π (lazyWalkMeasure H P α x) (lazyWalkMeasure H P α y)) :
    ∃ W : closedBallFinset hLF hFL ⟨x, hxy.mem_left⟩ →
        closedBallFinset hLF hFL ⟨y, hxy.mem_right⟩ → ℝ,
      MeasureTheory.IsDiscreteCoupling
        (fun i : closedBallFinset hLF hFL ⟨x, hxy.mem_left⟩ ↦ lazyStepWeight P α x i.1.1)
        (fun j : closedBallFinset hLF hFL ⟨y, hxy.mem_right⟩ ↦ lazyStepWeight P α y j.1.1) W ∧
      MeasureTheory.discreteCouplingMeasure
        (fun i : closedBallFinset hLF hFL ⟨x, hxy.mem_left⟩ ↦ toHypergraphMetric H i.1)
        (fun j : closedBallFinset hLF hFL ⟨y, hxy.mem_right⟩ ↦ toHypergraphMetric H j.1) W = π ∧
      wassersteinDist1 H (lazyWalkMeasure H P α x) (lazyWalkMeasure H P α y) =
        ∑ i : closedBallFinset hLF hFL ⟨x, hxy.mem_left⟩,
          ∑ j : closedBallFinset hLF hFL ⟨y, hxy.mem_right⟩, W i j * (H.dist i.1.1 j.1.1 : ℝ) := by
  rw [isOptimalCoupling_def] at hπ
  have hwx := isWeightVec_lazyStepWeight_closedBall hLF hFL hP hα hxy.mem_left
    hxy.not_isIsolated_left
  have hwy := isWeightVec_lazyStepWeight_closedBall hLF hFL hP hα hxy.mem_right
    hxy.symm.not_isIsolated_left
  have hμ_eq := lazyWalkMeasure_eq_finiteProbMeasure_closedBall hLF hFL hP α hxy.mem_left
    hxy.not_isIsolated_left
  have hν_eq := lazyWalkMeasure_eq_finiteProbMeasure_closedBall hLF hFL hP α hxy.mem_right
    hxy.symm.not_isIsolated_left
  have hπ_coup : TauCeti.IsCoupling π
      (MeasureTheory.finiteProbMeasure
        (fun i : closedBallFinset hLF hFL ⟨x, hxy.mem_left⟩ ↦ toHypergraphMetric H i.1)
        (fun i : closedBallFinset hLF hFL ⟨x, hxy.mem_left⟩ ↦ lazyStepWeight P α x i.1.1))
      (MeasureTheory.finiteProbMeasure
        (fun j : closedBallFinset hLF hFL ⟨y, hxy.mem_right⟩ ↦ toHypergraphMetric H j.1)
        (fun j : closedBallFinset hLF hFL ⟨y, hxy.mem_right⟩ ↦ lazyStepWeight P α y j.1.1)) := by
    rw [← hμ_eq, ← hν_eq]; exact hπ.1
  obtain ⟨W, hW, hπ_disc⟩ := MeasureTheory.exists_isDiscreteCoupling_discreteCouplingMeasure_eq
    _ _ hwx hwy hπ_coup
  refine ⟨W, hW, hπ_disc, ?_⟩
  have hlint := hπ.2.symm
  rw [← hπ_disc, MeasureTheory.lintegral_discreteCouplingMeasure,
    sum_ofReal_mul_edist_closedBall hLF hFL hxy W hW.nonneg] at hlint
  have hnn : 0 ≤ ∑ i : closedBallFinset hLF hFL ⟨x, hxy.mem_left⟩,
      ∑ j : closedBallFinset hLF hFL ⟨y, hxy.mem_right⟩, (H.dist i.1.1 j.1.1 : ℝ) * W i j :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (Nat.cast_nonneg _) (hW.nonneg i j)
  rw [wassersteinDist1_def, hlint, ENNReal.toReal_ofReal hnn]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Complementary slackness for neighbor-supported lazy walk measures: if `π` is an optimal
coupling and `f` is an optimal Kantorovich potential across `HAdj H x y`, then every pair `(u, v)`
in the atomic support of `π` satisfies `f u - f v = H.dist u.1 v.1`. -/
theorem complementary_slackness_lazyWalkMeasure {H : Hypergraph V} {P : V → V → ℝ}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H) (hP : IsNeighborStepKernel H P)
    {x y : V} (hxy : HAdj H x y) {α : ℝ} (hα : α ∈ Set.Icc 0 1)
    {π : Measure (HypergraphMetric H × HypergraphMetric H)}
    (hπ : IsOptimalCoupling H π (lazyWalkMeasure H P α x) (lazyWalkMeasure H P α y))
    {f : V(H) → ℝ}
    (hf : IsOptimalPotential H f (lazyWalkMeasure H P α x) (lazyWalkMeasure H P α y))
    {u v : V(H)} (huv : π {(toHypergraphMetric H u, toHypergraphMetric H v)} ≠ 0) :
    f u - f v = (H.dist u.1 v.1 : ℝ) := by
  classical
  obtain ⟨W, hW, hπ_disc, hprimal⟩ :=
    exists_discreteCoupling_of_isOptimalCoupling_lazyWalkMeasure hLF hFL hP hxy hα hπ
  rw [isOptimalPotential_def] at hf
  have hexists : ∃ (i₀ : closedBallFinset hLF hFL ⟨x, hxy.mem_left⟩)
      (j₀ : closedBallFinset hLF hFL ⟨y, hxy.mem_right⟩),
      i₀.1 = u ∧ j₀.1 = v ∧ 0 < W i₀ j₀ := by
    by_contra hnone
    push Not at hnone
    apply huv
    rw [← hπ_disc, MeasureTheory.discreteCouplingMeasure_eq_finiteProbMeasure,
      MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hr : (toHypergraphMetric H r.1.1, toHypergraphMetric H r.2.1) =
        (toHypergraphMetric H u, toHypergraphMetric H v)
    · rcases Prod.mk.inj hr with ⟨h1, h2⟩
      have hi : r.1.1 = u := (toHypergraphMetric H).injective h1
      have hj : r.2.1 = v := (toHypergraphMetric H).injective h2
      have hle0 := hnone r.1 r.2 hi hj
      rw [le_antisymm hle0 (hW.nonneg r.1 r.2), ENNReal.ofReal_zero, zero_mul]
    · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hr), mul_zero]
  obtain ⟨i₀, j₀, rfl, rfl, hW_pos⟩ := hexists
  have hdual := hf.2.symm.trans
    (integral_sub_integral_closedBall_discreteCoupling hLF hFL hP hxy hα hW f)
  have hgap_zero :
      (∑ i : closedBallFinset hLF hFL ⟨x, hxy.mem_left⟩,
        ∑ j : closedBallFinset hLF hFL ⟨y, hxy.mem_right⟩,
          W i j * ((H.dist i.1.1 j.1.1 : ℝ) - (f i.1 - f j.1))) = 0 := by
    have hsub := sub_eq_zero.mpr (hprimal.symm.trans hdual)
    rw [← Finset.sum_sub_distrib] at hsub
    convert hsub using 2 with i
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ mul_sub _ _ _
  have hterm_nn : ∀ (i : closedBallFinset hLF hFL ⟨x, hxy.mem_left⟩)
      (j : closedBallFinset hLF hFL ⟨y, hxy.mem_right⟩),
      0 ≤ W i j * ((H.dist i.1.1 j.1.1 : ℝ) - (f i.1 - f j.1)) := fun i j ↦ by
    refine mul_nonneg (hW.nonneg i j) (sub_nonneg.mpr ?_)
    exact (le_abs_self _).trans ((isOneLipschitz_iff_forall_vertReachable H f).mp hf.1 i.1 j.1
      (vertReachable_of_closedBallFinset hLF hFL hxy i.2 j.2))
  have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nn i j)).mp hgap_zero i₀ (Finset.mem_univ i₀)
  have hcell0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ hterm_nn i₀ j)).mp hrow0 j₀ (Finset.mem_univ j₀)
  rcases mul_eq_zero.mp hcell0 with hW0 | hdiff0
  · linarith
  · linarith

/-- Complementary slackness for `lazyEEMeasure` across strictly adjacent vertices `HAdj H x y`. -/
theorem complementary_slackness {H : Hypergraph V}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H)
    {x y : V} (hxy : HAdj H x y) {α : ℝ} (hα : α ∈ Set.Icc 0 1)
    {π : Measure (HypergraphMetric H × HypergraphMetric H)}
    (hπ : IsOptimalCoupling H π (lazyEEMeasure H α x) (lazyEEMeasure H α y))
    {f : V(H) → ℝ}
    (hf : IsOptimalPotential H f (lazyEEMeasure H α x) (lazyEEMeasure H α y))
    {u v : V(H)} (huv : π {(toHypergraphMetric H u, toHypergraphMetric H v)} ≠ 0) :
    f u - f v = (H.dist u.1 v.1 : ℝ) := by
  rw [lazyEEMeasure_def, lazyEEMeasure_def] at hπ hf
  exact complementary_slackness_lazyWalkMeasure hLF hFL
    (isNeighborStepKernel_eeStepProb hLF hFL) hxy hα hπ hf huv

/-- Existence of an integer-valued optimal Kantorovich potential for neighbor-supported lazy walk
measures across strictly adjacent vertices `HAdj H x y`. -/
theorem exists_int_isOptimalPotential_lazyWalkMeasure {H : Hypergraph V} {P : V → V → ℝ}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H) (hP : IsNeighborStepKernel H P)
    {x y : V} (hxy : HAdj H x y) {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    ∃ f : V(H) → ℝ,
      IsOptimalPotential H f (lazyWalkMeasure H P α x) (lazyWalkMeasure H P α y) ∧
      ∀ z : V(H), ∃ k : ℤ, f z = k := by
  classical
  obtain ⟨g, hg⟩ := exists_isOptimalPotential_lazyWalkMeasure hLF hFL hP hxy hα
  let f : V(H) → ℝ := fun z ↦ (⌊g z⌋ : ℝ)
  have hf_lip : IsOneLipschitz H f := by
    rw [isOneLipschitz_def]
    intro u v huv
    have hguv : |g u - g v| ≤ 1 := (isOneLipschitz_def H g).mp hg.1 u v huv
    have h1 : ⌊g u⌋ ≤ ⌊g v⌋ + 1 := by
      have hle : g u ≤ g v + 1 := by linarith [(abs_le.mp hguv).2]
      calc ⌊g u⌋ ≤ ⌊g v + 1⌋ := Int.floor_mono hle
        _ = ⌊g v⌋ + 1 := Int.floor_add_one (g v)
    have h2 : ⌊g v⌋ ≤ ⌊g u⌋ + 1 := by
      have hle : g v ≤ g u + 1 := by linarith [(abs_le.mp hguv).1]
      calc ⌊g v⌋ ≤ ⌊g u + 1⌋ := Int.floor_mono hle
        _ = ⌊g u⌋ + 1 := Int.floor_add_one (g u)
    have h1r : (⌊g u⌋ : ℝ) - (⌊g v⌋ : ℝ) ≤ 1 := by
      have : ⌊g u⌋ - ⌊g v⌋ ≤ (1 : ℤ) := by omega
      exact_mod_cast this
    have h2r : -1 ≤ (⌊g u⌋ : ℝ) - (⌊g v⌋ : ℝ) := by
      have : (-1 : ℤ) ≤ ⌊g u⌋ - ⌊g v⌋ := by omega
      exact_mod_cast this
    exact abs_le.mpr ⟨h2r, h1r⟩
  obtain ⟨π, hπ_opt, _⟩ := exists_optimalCoupling_diag_eq_min_lazyWalkMeasure hLF hFL hP hP hα hα
    hxy.mem_left hxy.not_isIsolated_left hxy.mem_right hxy.symm.not_isIsolated_left
  obtain ⟨W, hW, hπ_disc, hprimal⟩ :=
    exists_discreteCoupling_of_isOptimalCoupling_lazyWalkMeasure hLF hFL hP hxy hα hπ_opt
  have hactive : ∀ (i : closedBallFinset hLF hFL ⟨x, hxy.mem_left⟩)
      (j : closedBallFinset hLF hFL ⟨y, hxy.mem_right⟩),
      W i j ≠ 0 → f i.1 - f j.1 = (H.dist i.1.1 j.1.1 : ℝ) :=
    fun i j hWij ↦ by
      have hpos : 0 < W i j := lt_of_le_of_ne (hW.nonneg i j) hWij.symm
      have hπ_ne : π {(toHypergraphMetric H i.1, toHypergraphMetric H j.1)} ≠ 0 := by
        rw [← hπ_disc, MeasureTheory.discreteCouplingMeasure_eq_finiteProbMeasure,
          MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
        refine ne_of_gt (lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le)
          (Finset.mem_univ (i, j))))
        simp [ENNReal.ofReal_pos.mpr hpos]
      have hcs := complementary_slackness_lazyWalkMeasure hLF hFL hP hxy hα hπ_opt hg hπ_ne
      have hgi : g i.1 = g j.1 + ((H.dist i.1.1 j.1.1 : ℤ) : ℝ) := by
        rw [Int.cast_natCast]; linarith
      have hfloor : ⌊g i.1⌋ = ⌊g j.1⌋ + (H.dist i.1.1 j.1.1 : ℤ) := by
        rw [hgi, Int.floor_add_intCast]
      dsimp only [f]
      rw [hfloor]; push_cast; ring
  refine ⟨f, (isOptimalPotential_def H f _ _).mpr ⟨hf_lip, ?_⟩, fun z ↦ ⟨⌊g z⌋, rfl⟩⟩
  rw [integral_sub_integral_closedBall_discreteCoupling hLF hFL hP hxy hα hW f, hprimal]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h0 : W i j = 0
  · simp [h0]
  · rw [hactive i j h0]

/-- Existence of an integer-valued optimal Kantorovich potential for `lazyEEMeasure` across
strictly adjacent vertices `HAdj H x y`. -/
theorem exists_int_isOptimalPotential {H : Hypergraph V}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H)
    {x y : V} (hxy : HAdj H x y) {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    ∃ f : V(H) → ℝ,
      IsOptimalPotential H f (lazyEEMeasure H α x) (lazyEEMeasure H α y) ∧
      ∀ z : V(H), ∃ k : ℤ, f z = k := by
  rw [lazyEEMeasure_def, lazyEEMeasure_def]
  exact exists_int_isOptimalPotential_lazyWalkMeasure hLF hFL
    (isNeighborStepKernel_eeStepProb hLF hFL) hxy hα

/-- Decomposition of the Kantorovich dual objective of `f` under `lazyWalkMeasure H P α x` and
`lazyWalkMeasure H P α y` as an affine function of `α ∈ Set.Icc 0 1`. -/
theorem integral_sub_integral_lazyWalkMeasure_eq {H : Hypergraph V} {P : V → V → ℝ}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H) (hP : IsNeighborStepKernel H P)
    {x y : V} (hxy : HAdj H x y) {α : ℝ} (hα : α ∈ Set.Icc 0 1) (f : V(H) → ℝ) :
    ∫ z, f (ofHypergraphMetric H z) ∂(lazyWalkMeasure H P α x) -
        ∫ z, f (ofHypergraphMetric H z) ∂(lazyWalkMeasure H P α y) =
      let _ := Classical.propDecidable
      α * (f ⟨x, hxy.mem_left⟩ - f ⟨y, hxy.mem_right⟩) +
        (1 - α) *
          ((∑ᶠ w, P x w * (if hw : w ∈ V(H) then f ⟨w, hw⟩ else 0)) -
            (∑ᶠ w, P y w * (if hw : w ∈ V(H) then f ⟨w, hw⟩ else 0))) := by
  classical
  rw [integral_lazyWalkMeasure hLF hFL hP hα hxy.mem_left hxy.not_isIsolated_left,
    integral_lazyWalkMeasure hLF hFL hP hα hxy.mem_right hxy.symm.not_isIsolated_left]
  simp only [ofHypergraphMetric_toHypergraphMetric]
  ring

/-- Convexity of the `1`-Wasserstein transportation cost `α ↦ W₁(μ_x^α, μ_y^α)` on `Set.Icc 0 1`
for any neighbor-supported step kernel `P` across strictly adjacent vertices `HAdj H x y`. -/
theorem convexOn_wassersteinDist1_lazyWalkMeasure {H : Hypergraph V} {P : V → V → ℝ}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H) (hP : IsNeighborStepKernel H P)
    {x y : V} (hxy : HAdj H x y) :
    ConvexOn ℝ (Set.Icc 0 1)
      (fun α ↦ wassersteinDist1 H (lazyWalkMeasure H P α x) (lazyWalkMeasure H P α y)) := by
  classical
  refine ⟨convex_Icc 0 1, fun α₁ hα₁ α₂ hα₂ u v hu hv huv ↦ ?_⟩
  have hcomb : u • α₁ + v • α₂ ∈ Set.Icc (0 : ℝ) 1 := (convex_Icc 0 1) hα₁ hα₂ hu hv huv
  obtain ⟨f, hf⟩ := exists_isOptimalPotential_lazyWalkMeasure hLF hFL hP hxy hcomb
  rw [isOptimalPotential_def] at hf
  have hle1 := integral_sub_integral_le_wassersteinDist1_lazyWalkMeasure hLF hFL hP hxy hα₁ hf.1
  have hle2 := integral_sub_integral_le_wassersteinDist1_lazyWalkMeasure hLF hFL hP hxy hα₂ hf.1
  dsimp only
  rw [← hf.2]
  rw [integral_sub_integral_lazyWalkMeasure_eq hLF hFL hP hxy hcomb f]
  rw [integral_sub_integral_lazyWalkMeasure_eq hLF hFL hP hxy hα₁ f] at hle1
  rw [integral_sub_integral_lazyWalkMeasure_eq hLF hFL hP hxy hα₂ f] at hle2
  simp only [smul_eq_mul] at hcomb ⊢
  have hlin : (u * α₁ + v * α₂) * (f ⟨x, hxy.mem_left⟩ - f ⟨y, hxy.mem_right⟩) +
      (1 - (u * α₁ + v * α₂)) *
        ((∑ᶠ w, P x w * (if hw : w ∈ V(H) then f ⟨w, hw⟩ else 0)) -
          (∑ᶠ w, P y w * (if hw : w ∈ V(H) then f ⟨w, hw⟩ else 0))) =
      u * (α₁ * (f ⟨x, hxy.mem_left⟩ - f ⟨y, hxy.mem_right⟩) +
        (1 - α₁) *
          ((∑ᶠ w, P x w * (if hw : w ∈ V(H) then f ⟨w, hw⟩ else 0)) -
            (∑ᶠ w, P y w * (if hw : w ∈ V(H) then f ⟨w, hw⟩ else 0)))) +
      v * (α₂ * (f ⟨x, hxy.mem_left⟩ - f ⟨y, hxy.mem_right⟩) +
        (1 - α₂) *
          ((∑ᶠ w, P x w * (if hw : w ∈ V(H) then f ⟨w, hw⟩ else 0)) -
            (∑ᶠ w, P y w * (if hw : w ∈ V(H) then f ⟨w, hw⟩ else 0)))) := by
    have h1 : 1 - (u * α₁ + v * α₂) = u * (1 - α₁) + v * (1 - α₂) := by linarith
    rw [h1]; ring
  dsimp only at hle1 hle2 ⊢
  rw [hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left hle1 hu) (mul_le_mul_of_nonneg_left hle2 hv)

/-- If a single potential `f` is optimal at both endpoints `α₁` and `α₂` (`0 ≤ α₁ ≤ α₂ ≤ 1`), then
`α ↦ wassersteinDist1 H (lazyWalkMeasure H P α x) (lazyWalkMeasure H P α y)` is affine on
`Set.Icc α₁ α₂`. -/
theorem isAffineOn_wassersteinDist1_lazyWalkMeasure_of_common_optimalPotential
    {H : Hypergraph V} {P : V → V → ℝ}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H) (hP : IsNeighborStepKernel H P)
    {x y : V} (hxy : HAdj H x y) {α₁ α₂ : ℝ} (h0 : 0 ≤ α₁) (h12 : α₁ ≤ α₂) (h1 : α₂ ≤ 1)
    {f : V(H) → ℝ}
    (hf₁ : IsOptimalPotential H f (lazyWalkMeasure H P α₁ x) (lazyWalkMeasure H P α₁ y))
    (hf₂ : IsOptimalPotential H f (lazyWalkMeasure H P α₂ x) (lazyWalkMeasure H P α₂ y)) :
    IsAffineOn (Set.Icc α₁ α₂)
      (fun α ↦ wassersteinDist1 H (lazyWalkMeasure H P α x) (lazyWalkMeasure H P α y)) := by
  classical
  rw [isOptimalPotential_def] at hf₁ hf₂
  have hsub : Set.Icc α₁ α₂ ⊆ Set.Icc (0 : ℝ) 1 := fun α hα ↦ ⟨h0.trans hα.1, hα.2.trans h1⟩
  have hconv := (convexOn_wassersteinDist1_lazyWalkMeasure hLF hFL hP hxy).subset hsub
    (convex_Icc α₁ α₂)
  let cf : ℝ := (∑ᶠ w, P x w * (if hw : w ∈ V(H) then f ⟨w, hw⟩ else 0)) -
    (∑ᶠ w, P y w * (if hw : w ∈ V(H) then f ⟨w, hw⟩ else 0))
  let df : ℝ := f ⟨x, hxy.mem_left⟩ - f ⟨y, hxy.mem_right⟩
  rw [isAffineOn_def]
  refine ⟨df - cf, cf, fun α hα ↦ ?_⟩
  have hα01 : α ∈ Set.Icc (0 : ℝ) 1 := hsub hα
  have hα₁01 : α₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨h0, h12.trans h1⟩
  have hα₂01 : α₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨h0.trans h12, h1⟩
  have hlow : (df - cf) * α + cf ≤
      wassersteinDist1 H (lazyWalkMeasure H P α x) (lazyWalkMeasure H P α y) := by
    have hle := integral_sub_integral_le_wassersteinDist1_lazyWalkMeasure hLF hFL hP hxy hα01 hf₁.1
    rw [integral_sub_integral_lazyWalkMeasure_eq hLF hFL hP hxy hα01 f] at hle
    dsimp only at hle
    change α * df + (1 - α) * cf ≤ _ at hle
    linarith
  have heq₁ : wassersteinDist1 H (lazyWalkMeasure H P α₁ x) (lazyWalkMeasure H P α₁ y) =
      (df - cf) * α₁ + cf := by
    rw [← hf₁.2, integral_sub_integral_lazyWalkMeasure_eq hLF hFL hP hxy hα₁01 f]
    dsimp only; change α₁ * df + (1 - α₁) * cf = _; ring
  have heq₂ : wassersteinDist1 H (lazyWalkMeasure H P α₂ x) (lazyWalkMeasure H P α₂ y) =
      (df - cf) * α₂ + cf := by
    rw [← hf₂.2, integral_sub_integral_lazyWalkMeasure_eq hLF hFL hP hxy hα₂01 f]
    dsimp only; change α₂ * df + (1 - α₂) * cf = _; ring
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · obtain rfl : α = α₁ := le_antisymm hα.2 hα.1
    exact heq₁
  · let t : ℝ := (α - α₁) / (α₂ - α₁)
    have hpos : 0 < α₂ - α₁ := sub_pos.mpr hlt
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hα.1) hpos.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hpos).mpr (by linarith [hα.2]))
    have hsum : (1 - t) + t = 1 := sub_add_cancel 1 t
    have hcomb : (1 - t) • α₁ + t • α₂ = α := by
      simp only [smul_eq_mul, t]; field_simp [hpos.ne']; ring
    have hup := hconv.2 ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ ht1 ht0 hsum
    rw [hcomb] at hup
    dsimp only at hup
    rw [heq₁, heq₂] at hup
    simp only [smul_eq_mul] at hup
    have hlin : (1 - t) * ((df - cf) * α₁ + cf) + t * ((df - cf) * α₂ + cf) =
        (df - cf) * α + cf := by
      dsimp only [t]; field_simp [hpos.ne']; ring
    rw [hlin] at hup
    exact le_antisymm hup hlow

/-- If a single potential `f` is optimal for `lazyEEMeasure` at both `α₁` and `α₂`
(`0 ≤ α₁ ≤ α₂ ≤ 1`), then `α ↦ wassersteinDist1 H (lazyEEMeasure H α x) (lazyEEMeasure H α y)` is
affine on `Set.Icc α₁ α₂`. -/
theorem isAffineOn_wassersteinDist1_of_common_optimalPotential {H : Hypergraph V}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H)
    {x y : V} (hxy : HAdj H x y) {α₁ α₂ : ℝ} (h0 : 0 ≤ α₁) (h12 : α₁ ≤ α₂) (h1 : α₂ ≤ 1)
    {f : V(H) → ℝ}
    (hf₁ : IsOptimalPotential H f (lazyEEMeasure H α₁ x) (lazyEEMeasure H α₁ y))
    (hf₂ : IsOptimalPotential H f (lazyEEMeasure H α₂ x) (lazyEEMeasure H α₂ y)) :
    IsAffineOn (Set.Icc α₁ α₂)
      (fun α ↦ wassersteinDist1 H (lazyEEMeasure H α x) (lazyEEMeasure H α y)) := by
  rw [lazyEEMeasure_def, lazyEEMeasure_def] at hf₁ hf₂
  exact isAffineOn_wassersteinDist1_lazyWalkMeasure_of_common_optimalPotential hLF hFL
    (isNeighborStepKernel_eeStepProb hLF hFL) hxy h0 h12 h1 hf₁ hf₂

end LazyWalkTransport

end Papers.arxiv_2608_06029
