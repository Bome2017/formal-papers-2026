module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Hencl, Yi Ru-Ya Zhang, "Bounded
   continuous weak quasiregular mappings that fail to be quasiregular", arXiv:2605.01535 (v1),
   https://arxiv.org/abs/2605.01535, DOI: https://doi.org/10.1090/proc/17827. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01535.CantorHausdorffDim
public import Papers.arxiv_2605_01535.IteratedSobolev

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Average

/-!
# Cantor Child Selection and Annular $L^1$-Blowup Inclusion

This module formalizes the geometric child-selection lemma and the $L^1$-blowup inclusion for
embedded Cantor sets used in the singular-set dimension construction (`\label{dimension}`, lines
524–553) of Stanislav Hencl and Yi Ru-Ya Zhang, *Bounded Continuous weak quasiregular mappings
that fail to be quasiregular* (`arXiv:2605.01535`,
`arXiv:2605.01535`
`Bounded_weak_quasiregular_mappings_that_fail_to_be_quasiregular.tex`):

1. **Good Cantor child selection inside an expanding affine parent ball**
   (`exists_good_cantor_children`):
   using the uniform-radius Euclidean grid packing
   (`MeasureTheory.exists_fin_disjoint_closedBall_subset_ball_of_le`), at least half of the grid
   balls inside `ball y_par R_par` have centers whose affine images under
   `x ↦ z_par + t_par • (x - y_par)` satisfy the lower bound `t_par * R_par / (12 * √n)`.
2. **$L^1$-blowup inclusion of the Cantor set** (`cantorBallSet_subset_singularSet`):
   applying the antisymmetric annular $L^1$ lower bound (`setIntegral_norm_annularStepMap_ge`) on
   each Cantor annulus $B(z_k(w), \delta_k) \setminus \overline{B}(z_k(w), a \delta_k)$ shows that
   $\limsup_{r \to 0^+} \fint_{B(x, r)} \|f(y)\| \, dy = \infty$ for every point $x$ of the
   Cantor set.

## Main declarations

* `Papers.«arxiv-2605.01535».exists_good_cantor_children`.
* `Papers.«arxiv-2605.01535».cantorBallSet_subset_singularSet`.

## Source correspondence

* `arXiv:2605.01535`:
  * Lines 524–553 (`\label{dimension}`): `exists_good_cantor_children`,
    `cantorBallSet_subset_singularSet`.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module Set Sobolev TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace MeasureTheory NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2605_01535

section CantorPackingAndBlowup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Good Cantor child selection inside an expanding affine parent ball**: given an affine map
`x ↦ z_par + t_par • (x - y_par)` (`0 < t_par`) on `ball y_par R_par` and a child radius `ρ > 0`
with `6 * √n * ρ ≤ R_par` (`3 ≤ n`), there exist `M` pairwise-disjoint closed balls of radius `ρ`
inside `ball y_par R_par` with `((R_par / (6 * √n * ρ)) ^ n) / 2 ≤ M`, `3 * ρ`-separated
centers, and `t_par * R_par / (12 * √n) ≤ ‖z_par + t_par • (z i - y_par)‖` for every `i`. -/
theorem exists_good_cantor_children (hn : 3 ≤ finrank ℝ E) (y_par z_par : E)
    {R_par ρ t_par : ℝ} (hρ : 0 < ρ) (ht : 0 < t_par)
    (hR : 24 * Real.sqrt (finrank ℝ E : ℝ) * ρ ≤ R_par) :
    ∃ (M : ℕ) (z : Fin M → E),
      ((R_par / (6 * Real.sqrt (finrank ℝ E : ℝ) * ρ)) ^ finrank ℝ E) / 2 ≤ (M : ℝ) ∧
      (∀ i, closedBall (z i) ρ ⊆ ball y_par R_par) ∧
      Pairwise (fun i j ↦ 3 * ρ ≤ dist (z i) (z j)) ∧
      Pairwise (Function.onFun Disjoint fun i ↦ closedBall (z i) ρ) ∧
      (∀ i, t_par * R_par / (12 * Real.sqrt (finrank ℝ E : ℝ)) ≤
        ‖z_par + t_par • (z i - y_par)‖) := by
  classical
  have hdim_pos : 0 < finrank ℝ E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hdim_pos
  have hsqrt_pos : 0 < Real.sqrt (finrank ℝ E : ℝ) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 hdim_pos)
  have hR6 : 6 * Real.sqrt (finrank ℝ E : ℝ) * ρ ≤ R_par := by nlinarith
  obtain ⟨M₀, z₀, hM₀_lb, -, hcb₀, hsep₀, hdisj₀, -⟩ :=
    MeasureTheory.exists_fin_disjoint_closedBall_subset_ball_of_le (by omega) y_par hρ hR6
  let T : ℝ := t_par * R_par / (12 * Real.sqrt (finrank ℝ E : ℝ))
  let Good : Finset (Fin M₀) := Finset.univ.filter fun i ↦ T ≤ ‖z_par + t_par • (z₀ i - y_par)‖
  let Bad : Finset (Fin M₀) := Finset.univ.filter fun i ↦ ‖z_par + t_par • (z₀ i - y_par)‖ < T
  have hpart : Good.card + Bad.card = M₀ := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M₀)))
      (p := fun i ↦ T ≤ ‖z_par + t_par • (z₀ i - y_par)‖)
    simpa [Good, Bad, not_le] using h1
  let w_bad : E := y_par - t_par⁻¹ • z_par
  let R_bad : ℝ := R_par / (8 * Real.sqrt (finrank ℝ E : ℝ))
  have hR_par_pos : 0 < R_par := lt_of_lt_of_le (by positivity) hR
  have hR_bad_pos : 0 < R_bad := div_pos hR_par_pos (by positivity)
  have hbad_sub : ∀ i ∈ Bad, closedBall (z₀ i) ρ ⊆ ball w_bad R_bad := by
    intro i hi x hx
    have hlt_T : ‖z_par + t_par • (z₀ i - y_par)‖ < T := (Finset.mem_filter.1 hi).2
    have hrewrite : z_par + t_par • (z₀ i - y_par) = t_par • (z₀ i - w_bad) := by
      dsimp [w_bad]
      rw [sub_sub_eq_add_sub, smul_sub, smul_sub, smul_add, smul_inv_smul₀ ht.ne']
      abel
    rw [hrewrite, norm_smul, Real.norm_of_nonneg ht.le] at hlt_T
    have hcenter_dist : ‖z₀ i - w_bad‖ < R_par / (12 * Real.sqrt (finrank ℝ E : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      dsimp [T] at hlt_T
      have h1 : t_par * ‖z₀ i - w_bad‖ < t_par * (R_par / (12 * Real.sqrt (finrank ℝ E : ℝ))) := by
        simpa only [mul_div_assoc] using hlt_T
      have h2 := mul_lt_mul_of_pos_left h1 (inv_pos.2 ht)
      rw [inv_mul_cancel_left₀ ht.ne', inv_mul_cancel_left₀ ht.ne'] at h2
      exact (lt_div_iff₀ (by positivity)).1 h2
    have hx_dist : ‖x - z₀ i‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hx
    have hρ_le : ρ ≤ R_par / (24 * Real.sqrt (finrank ℝ E : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    rw [mem_ball, dist_eq_norm]
    calc ‖x - w_bad‖ = ‖(x - z₀ i) + (z₀ i - w_bad)‖ := by abel_nf
      _ ≤ ‖x - z₀ i‖ + ‖z₀ i - w_bad‖ := norm_add_le _ _
      _ < ρ + R_par / (12 * Real.sqrt (finrank ℝ E : ℝ)) :=
          add_lt_add_of_le_of_lt hx_dist hcenter_dist
      _ ≤ R_par / (24 * Real.sqrt (finrank ℝ E : ℝ)) +
            R_par / (12 * Real.sqrt (finrank ℝ E : ℝ)) := add_le_add_left hρ_le _
      _ = R_bad := by dsimp [R_bad]; field_simp [hsqrt_pos.ne']; ring
  have hbad_vol : (Bad.card : ℝ) * ρ ^ finrank ℝ E ≤ R_bad ^ finrank ℝ E := by
    have hdisj_bad : Set.PairwiseDisjoint (Bad : Set (Fin M₀))
        (fun i ↦ closedBall (z₀ i) ρ) := fun i _ j _ hij ↦ hdisj₀ hij
    have hmeas_union : volume (⋃ i ∈ Bad, closedBall (z₀ i) ρ) ≤ volume (ball w_bad R_bad) :=
      measure_mono (iUnion₂_subset hbad_sub)
    rw [measure_biUnion_finset hdisj_bad
      (fun _ _ ↦ isClosed_closedBall.measurableSet)] at hmeas_union
    have hcb_vol : ∀ i : Fin M₀, volume (closedBall (z₀ i) ρ) =
        ENNReal.ofReal (ρ ^ finrank ℝ E) * volume (ball (0 : E) 1) := fun i ↦ by
      rw [Measure.addHaar_closedBall volume (z₀ i) hρ.le,
        Measure.addHaar_ball volume (0 : E) zero_le_one]
    have hball_vol : volume (ball w_bad R_bad) =
        ENNReal.ofReal (R_bad ^ finrank ℝ E) * volume (ball (0 : E) 1) := by
      rw [Measure.addHaar_ball volume w_bad hR_bad_pos.le,
        Measure.addHaar_ball volume (0 : E) zero_le_one]
    simp_rw [hcb_vol, Finset.sum_const, nsmul_eq_mul, hball_vol] at hmeas_union
    rw [← mul_assoc] at hmeas_union
    have hb0 : volume (ball (0 : E) 1) ≠ 0 := (measure_ball_pos volume (0 : E) zero_lt_one).ne'
    have hbtop : volume (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
    have hle_enn : (Bad.card : ℝ≥0∞) * ENNReal.ofReal (ρ ^ finrank ℝ E) ≤
        ENNReal.ofReal (R_bad ^ finrank ℝ E) :=
      (ENNReal.mul_le_mul_iff_left hb0 hbtop).1 hmeas_union
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (pow_nonneg hR_bad_pos.le _)] at hle_enn
    exact hle_enn
  have hbad_le_half : 2 * (Bad.card : ℝ) ≤ (M₀ : ℝ) := by
    have hρ_pow_pos : 0 < ρ ^ finrank ℝ E := pow_pos hρ _
    have hbad_le1 : (Bad.card : ℝ) ≤ (R_bad / ρ) ^ finrank ℝ E := by
      rw [div_pow, le_div_iff₀ hρ_pow_pos]
      exact hbad_vol
    have hratio : 2 * (R_bad / ρ) ^ finrank ℝ E ≤
        (R_par / (6 * Real.sqrt (finrank ℝ E : ℝ) * ρ)) ^ finrank ℝ E := by
      have hbase_eq : R_bad / ρ =
          (3 / 4 : ℝ) * (R_par / (6 * Real.sqrt (finrank ℝ E : ℝ) * ρ)) := by
        dsimp [R_bad]; field_simp [hsqrt_pos.ne', hρ.ne']; ring
      have hpow_le : 2 * (3 / 4 : ℝ) ^ finrank ℝ E ≤ 1 := by
        have h3 : (3 / 4 : ℝ) ^ finrank ℝ E ≤ (3 / 4 : ℝ) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
        linarith [show 2 * (3 / 4 : ℝ) ^ 3 ≤ 1 by norm_num]
      calc 2 * (R_bad / ρ) ^ finrank ℝ E
          = 2 * ((3 / 4 : ℝ) * (R_par / (6 * Real.sqrt (finrank ℝ E : ℝ) * ρ))) ^
              finrank ℝ E := by rw [hbase_eq]
        _ = (2 * (3 / 4 : ℝ) ^ finrank ℝ E) *
              (R_par / (6 * Real.sqrt (finrank ℝ E : ℝ) * ρ)) ^ finrank ℝ E := by
            rw [mul_pow]; ring
        _ ≤ 1 * (R_par / (6 * Real.sqrt (finrank ℝ E : ℝ) * ρ)) ^ finrank ℝ E :=
            mul_le_mul_of_nonneg_right hpow_le
              (pow_nonneg (div_nonneg hR_par_pos.le (by positivity)) _)
        _ = (R_par / (6 * Real.sqrt (finrank ℝ E : ℝ) * ρ)) ^ finrank ℝ E := one_mul _
    linarith
  let eG : Fin Good.card ≃ Good := Good.equivFin.symm
  refine ⟨Good.card, fun i ↦ z₀ (eG i).1, ?_, fun i ↦ hcb₀ (eG i).1,
    fun i j hij ↦ hsep₀ (fun h ↦ hij (eG.injective (Subtype.ext h))),
    fun i j hij ↦ hdisj₀ (fun h ↦ hij (eG.injective (Subtype.ext h))),
    fun i ↦ (Finset.mem_filter.1 (eG i).2).2⟩
  have hpart_real : (Good.card : ℝ) + (Bad.card : ℝ) = (M₀ : ℝ) := by exact_mod_cast hpart
  linarith

/-- **Annular $L^1$ lower bound for `iteratedPointwiseLimit` on a Cantor ball**
(`arXiv:2605.01535`, Section 2, lines 540–550): if `f = iteratedPointwiseLimit c r a α` on
an exact ball packing tower with `r k j₀ = δ_k` and `T_k ≤ ‖iteratedApprox c r a α k (c k j₀)‖`,
then `((1 - a ^ n) * T_k - a ^ (n + 1 - (k + 1) * α) * δ_k) * volume.real (ball (c k j₀) δ_k) ≤
∫ x in ball (c k j₀) δ_k, ‖f x‖`. -/
private lemma setIntegral_norm_iteratedPointwiseLimit_ball_ge (hn : 1 ≤ finrank ℝ E)
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {U : ℕ → Set E} {c : ℕ → ℕ → E} {r : ℕ → ℕ → ℝ}
    (hUsucc : ∀ k, U (k + 1) = ⋃ j, ball (c k j) (a * r k j))
    (hpack : ∀ k, IsExactBallPacking (U k) (c k) (r k))
    {α : ℝ} (hα : 1 ≤ α) (k j₀ : ℕ) {δ_k T_k : ℝ}
    (hr_eq : r k j₀ = δ_k) (hT_k : T_k ≤ ‖iteratedApprox c r a α k (c k j₀)‖)
    (hf_int : IntegrableOn (fun x ↦ ‖iteratedPointwiseLimit c r a α x‖) (ball (c k j₀) δ_k)) :
    ((1 - a ^ finrank ℝ E) * T_k - a ^ (finrank ℝ E + 1 - ((k + 1 : ℕ) : ℝ) * α) * δ_k) *
        volume.real (ball (c k j₀) δ_k) ≤
      ∫ x in ball (c k j₀) δ_k, ‖iteratedPointwiseLimit c r a α x‖ := by
  have hdim_pos : 0 < finrank ℝ E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hdim_pos
  have hδ_pos : 0 < δ_k := hr_eq ▸ (hpack k).radius_pos j₀
  let B : Set E := ball (c k j₀) δ_k
  let B_in : Set E := ball (c k j₀) (a * δ_k)
  let A : Set E := B \ closedBall (c k j₀) (a * δ_k)
  let F_next : E → E := iteratedApprox c r a α (k + 1)
  let z_k : E := iteratedApprox c r a α k (c k j₀)
  have hA_sub : A ⊆ B := sdiff_subset
  have hA_meas : MeasurableSet A := measurableSet_ball.diff isClosed_closedBall.measurableSet
  have hB_in_sub : B_in ⊆ B := ball_subset_ball (by nlinarith)
  have hB_in_meas : MeasurableSet B_in := measurableSet_ball
  have heq_on_A : EqOn (iteratedPointwiseLimit c r a α) F_next A := by
    intro x hx
    have hx' : x ∈ ball (c k j₀) (r k j₀) \ closedBall (c k j₀) (a * r k j₀) := by
      simpa only [hr_eq] using hx
    dsimp [F_next]
    rw [iteratedPointwiseLimit_eq_radialInversion_of_mem_annulus ha1 hUsucc hpack α hx',
      iteratedApprox_eq_radialInversion_of_mem_annulus ha1 hUsucc hpack α hx' le_rfl]
  obtain ⟨M_lip, hlip⟩ := lipschitzWith_iteratedApprox ha ha1 hUsucc hpack hα (k + 1)
  have hF_int : IntegrableOn (fun x ↦ ‖F_next x‖) B := by
    refine IntegrableOn.of_bound measure_ball_lt_top hlip.continuous.norm.aestronglyMeasurable
      (‖F_next (c k j₀)‖ + (M_lip : ℝ) * δ_k) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hd : ‖F_next x - F_next (c k j₀)‖ ≤ (M_lip : ℝ) * δ_k := by
      have hl0 := hlip.dist_le_mul x (c k j₀)
      rw [dist_eq_norm, dist_eq_norm] at hl0
      have hx_norm : ‖x - c k j₀‖ ≤ δ_k := by
        have h := mem_ball.1 hx; rw [dist_eq_norm] at h; exact h.le
      exact hl0.trans (mul_le_mul_of_nonneg_left hx_norm M_lip.coe_nonneg)
    calc ‖F_next x‖ = ‖F_next (c k j₀) + (F_next x - F_next (c k j₀))‖ := by congr 1; abel
      _ ≤ ‖F_next (c k j₀)‖ + ‖F_next x - F_next (c k j₀)‖ := norm_add_le _ _
      _ ≤ ‖F_next (c k j₀)‖ + (M_lip : ℝ) * δ_k := add_le_add_right hd _
  have hA_le_B : ∫ x in A, ‖F_next x‖ ≤ ∫ x in B, ‖iteratedPointwiseLimit c r a α x‖ := by
    have hcongr : ∫ x in A, ‖F_next x‖ = ∫ x in A, ‖iteratedPointwiseLimit c r a α x‖ :=
      setIntegral_congr_fun hA_meas fun x hx ↦ by rw [heq_on_A hx]
    rw [hcongr]
    exact setIntegral_mono_set hf_int (ae_of_all _ fun _ ↦ norm_nonneg _)
      (Eventually.of_forall hA_sub)
  have hB_split : ∫ x in B, ‖F_next x‖ =
      (∫ x in B_in, ‖F_next x‖) + ∫ x in A, ‖F_next x‖ := by
    have hdisj : Disjoint B_in A := disjoint_left.2 fun _ hx1 hx2 ↦
      hx2.2 (ball_subset_closedBall hx1)
    have hae_eq : B =ᵐ[volume] B_in ∪ A := by
      have hdiff : B \ (B_in ∪ A) ⊆ sphere (c k j₀) (a * δ_k) := by
        intro x ⟨hxB, hxnot⟩
        rw [mem_union, not_or] at hxnot
        have hge : a * δ_k ≤ dist x (c k j₀) := not_lt.1 hxnot.1
        have hle : dist x (c k j₀) ≤ a * δ_k := by
          by_contra hgt
          exact hxnot.2 ⟨hxB, by simpa [mem_closedBall] using not_le.1 hgt⟩
        exact mem_sphere.2 (le_antisymm hle hge)
      have hsub2 : (B_in ∪ A) \ B = ∅ := by
        ext x
        simp only [Set.mem_sdiff, mem_union, mem_empty_iff_false, iff_false, not_and, not_not]
        rintro (h1 | h2)
        · exact hB_in_sub h1
        · exact hA_sub h2
      rw [ae_eq_set]
      exact ⟨measure_mono_null hdiff (Measure.addHaar_sphere volume _ _), by simp [hsub2]⟩
    rw [setIntegral_congr_set hae_eq,
      setIntegral_union hdisj hA_meas (hF_int.mono_set hB_in_sub) (hF_int.mono_set hA_sub)]
  have hB_lb : ‖z_k‖ * volume.real B ≤ ∫ x in B, ‖F_next x‖ := by
    have hcongr_B : ∫ x in B, ‖F_next x‖ =
        ∫ x in ball (c k j₀) (r k j₀),
          ‖annularStepMap (c k j₀) (r k j₀) z_k (a ^ (-(k : ℝ) * α)) α a x‖ := by
      have hB_eq : B = ball (c k j₀) (r k j₀) := by simp [B, hr_eq]
      rw [hB_eq]
      refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
      dsimp [F_next, z_k]
      rw [iteratedApprox_succ_of_mem_ball (hpack k).pairwise_disjoint a α hx]
    rw [hcongr_B]
    have hgeo := setIntegral_norm_annularStepMap_ge (c k j₀) ((hpack k).radius_pos j₀) ha ha1.le
      z_k (t := a ^ (-(k : ℝ) * α)) (Real.rpow_nonneg ha.le _) hα
    have hvol_eq : volume.real (ball (c k j₀) (r k j₀)) = volume.real B := by simp [B, hr_eq]
    rwa [hvol_eq] at hgeo
  have hBin_ub : ∫ x in B_in, ‖F_next x‖ ≤
      (a ^ finrank ℝ E * ‖z_k‖ + a ^ (finrank ℝ E + 1 - ((k + 1 : ℕ) : ℝ) * α) * δ_k) *
        volume.real B := by
    have hvol_in : volume.real B_in = a ^ finrank ℝ E * volume.real B := by
      dsimp [B_in, B, Measure.real]
      rw [Measure.addHaar_ball volume (c k j₀) (mul_nonneg ha.le hδ_pos.le),
        Measure.addHaar_ball volume (c k j₀) hδ_pos.le,
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg ha.le hδ_pos.le) _),
        ENNReal.toReal_ofReal (pow_nonneg hδ_pos.le _), mul_pow]
      ring
    have hpt_in : ∀ x ∈ B_in,
        ‖F_next x‖ ≤ ‖z_k‖ + a ^ (1 - ((k + 1 : ℕ) : ℝ) * α) * δ_k := fun x hx ↦ by
      have hx' : x ∈ ball (c k j₀) (a * r k j₀) := by simpa only [hr_eq] using hx
      dsimp [F_next, z_k]
      rw [iteratedApprox_eq_affine_on_inner_ball ha ha1 hpack α k j₀ hx']
      have hx_norm : ‖x - c k j₀‖ ≤ a * δ_k := by
        have h := mem_ball.1 hx; rw [dist_eq_norm] at h; exact h.le
      calc ‖iteratedApprox c r a α k (c k j₀) +
              (a ^ (-((k + 1 : ℕ) : ℝ) * α)) • (x - c k j₀)‖
          ≤ ‖iteratedApprox c r a α k (c k j₀)‖ +
              ‖(a ^ (-((k + 1 : ℕ) : ℝ) * α)) • (x - c k j₀)‖ := norm_add_le _ _
        _ = ‖iteratedApprox c r a α k (c k j₀)‖ +
              a ^ (-((k + 1 : ℕ) : ℝ) * α) * ‖x - c k j₀‖ := by
            rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ha.le _)]
        _ ≤ ‖iteratedApprox c r a α k (c k j₀)‖ +
              a ^ (-((k + 1 : ℕ) : ℝ) * α) * (a * δ_k) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hx_norm (Real.rpow_nonneg ha.le _)) _
        _ = ‖iteratedApprox c r a α k (c k j₀)‖ + a ^ (1 - ((k + 1 : ℕ) : ℝ) * α) * δ_k := by
            congr 1
            rw [← mul_assoc, mul_comm (a ^ (-((k + 1 : ℕ) : ℝ) * α)) a]
            conv_lhs => lhs; lhs; rw [← Real.rpow_one a]
            rw [← Real.rpow_add ha]
            congr 2
            ring
    calc ∫ x in B_in, ‖F_next x‖
        ≤ ∫ _x in B_in, (‖z_k‖ + a ^ (1 - ((k + 1 : ℕ) : ℝ) * α) * δ_k) :=
          setIntegral_mono_on (hF_int.mono_set hB_in_sub)
            (integrableOn_const (hs := measure_ball_lt_top.ne))
            hB_in_meas hpt_in
      _ = (‖z_k‖ + a ^ (1 - ((k + 1 : ℕ) : ℝ) * α) * δ_k) * volume.real B_in := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ = (a ^ finrank ℝ E * ‖z_k‖ + a ^ (finrank ℝ E + 1 - ((k + 1 : ℕ) : ℝ) * α) * δ_k) *
            volume.real B := by
          rw [hvol_in]
          have hpow_merge : a ^ finrank ℝ E * (a ^ (1 - ((k + 1 : ℕ) : ℝ) * α) * δ_k) =
              a ^ (finrank ℝ E + 1 - ((k + 1 : ℕ) : ℝ) * α) * δ_k := by
            rw [← mul_assoc, ← Real.rpow_natCast a (finrank ℝ E), ← Real.rpow_add ha]
            congr 2
            ring
          calc (‖z_k‖ + a ^ (1 - ((k + 1 : ℕ) : ℝ) * α) * δ_k) * (a ^ finrank ℝ E * volume.real B)
              = (a ^ finrank ℝ E * ‖z_k‖ +
                  a ^ finrank ℝ E * (a ^ (1 - ((k + 1 : ℕ) : ℝ) * α) * δ_k)) * volume.real B := by
                ring
            _ = (a ^ finrank ℝ E * ‖z_k‖ +
                  a ^ (finrank ℝ E + 1 - ((k + 1 : ℕ) : ℝ) * α) * δ_k) * volume.real B := by
                rw [hpow_merge]
  have h1_sub_an : 0 ≤ 1 - a ^ finrank ℝ E :=
    sub_nonneg.2 (pow_le_one₀ ha.le ha1.le)
  calc ((1 - a ^ finrank ℝ E) * T_k - a ^ (finrank ℝ E + 1 - ((k + 1 : ℕ) : ℝ) * α) * δ_k) *
          volume.real B
      ≤ ((1 - a ^ finrank ℝ E) * ‖z_k‖ - a ^ (finrank ℝ E + 1 - ((k + 1 : ℕ) : ℝ) * α) * δ_k) *
          volume.real B :=
        mul_le_mul_of_nonneg_right
          (sub_le_sub_right (mul_le_mul_of_nonneg_left hT_k h1_sub_an) _) measureReal_nonneg
    _ = ‖z_k‖ * volume.real B -
          (a ^ finrank ℝ E * ‖z_k‖ + a ^ (finrank ℝ E + 1 - ((k + 1 : ℕ) : ℝ) * α) * δ_k) *
            volume.real B := by ring
    _ ≤ (∫ x in B, ‖F_next x‖) - ∫ x in B_in, ‖F_next x‖ := sub_le_sub hB_lb hBin_ub
    _ = ∫ x in A, ‖F_next x‖ := by linarith [hB_split]
    _ ≤ ∫ x in B, ‖iteratedPointwiseLimit c r a α x‖ := hA_le_B

/-- **Cantor set inclusion in `singularSet`**: if `z_tree, δ_seq` form a separated homogeneous
`M`-ary ball Cantor tree embedded in an exact ball-packing tower (`c k (idx k w) = z_tree k w`,
`r k (idx k w) = δ_seq k`, `δ_seq k = r₀ * ((1 + δ) * a ^ α) ^ k`, `(1 + δ) * a ^ α < 1`) with
`c_T * (1 + δ) ^ k ≤ ‖iteratedApprox c r a α (k + 1) (z_tree (k + 1) w)‖` (`c_T > 0`, `0 < δ`,
`0 < a < 1`, `1 < α`) and `(1 - a ^ n) * c_T - a ^ (n + 1 - α) * r₀ * (1 + δ) > 0`, then
`cantorBallSet z_tree δ_seq ⊆ singularSet Ω (iteratedPointwiseLimit c r a α)`. -/
theorem cantorBallSet_subset_singularSet (hn : 1 ≤ finrank ℝ E)
    {Ω : Opens E} {M : ℕ} {z_tree : ∀ k : ℕ, (Fin k → Fin M) → E} {δ_seq : ℕ → ℝ}
    {U : ℕ → Set E} {c : ℕ → ℕ → E} {r : ℕ → ℕ → ℝ}
    {a α r₀ δ c_T : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hα : 1 < α) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    (hlam1 : (1 + δ) * a ^ α < 1)
    (hδ_eq : ∀ k : ℕ, δ_seq k = r₀ * ((1 + δ) * a ^ α) ^ k)
    (hUsucc : ∀ k, U (k + 1) = ⋃ j, ball (c k j) (a * r k j))
    (hpack : ∀ k, IsExactBallPacking (U k) (c k) (r k))
    (hcantor_sub : cantorBallSet z_tree δ_seq ⊆ (Ω : Set E))
    (idx : ∀ k : ℕ, (Fin k → Fin M) → ℕ)
    (hidx_c : ∀ (k : ℕ) (w : Fin k → Fin M), c k (idx k w) = z_tree k w)
    (hidx_r : ∀ (k : ℕ) (w : Fin k → Fin M), r k (idx k w) = δ_seq k)
    (hcenter_lb : ∀ (k : ℕ) (w : Fin (k + 1) → Fin M),
      c_T * (1 + δ) ^ k ≤ ‖iteratedApprox c r a α (k + 1) (z_tree (k + 1) w)‖)
    (hcoeff_pos : 0 < (1 - a ^ finrank ℝ E) * c_T - a ^ (finrank ℝ E + 1 - α) * r₀ * (1 + δ))
    (hf_int_ball : ∀ (y : E) (r_b : ℝ), 0 < r_b → closedBall y r_b ⊆ (Ω : Set E) →
      IntegrableOn (fun x ↦ ‖iteratedPointwiseLimit c r a α x‖) (ball y r_b)) :
    cantorBallSet z_tree δ_seq ⊆ singularSet Ω (iteratedPointwiseLimit c r a α) := by
  have hdim_pos : 0 < finrank ℝ E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hdim_pos
  let f : E → E := iteratedPointwiseLimit c r a α
  have hδ_pos : ∀ k, 0 < δ_seq k := fun k ↦ by rw [hδ_eq k]; positivity
  intro x hxC
  refine ⟨hcantor_sub hxC, ?_⟩
  obtain ⟨η_Ω, hη_Ω_pos, hη_Ω_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds (hcantor_sub hxC))
  rw [eq_top_iff, le_limsup_iff]
  intro B hB_lt_top
  let B' : ℝ≥0∞ := max B 1
  have hB'_lt_top : B' < ⊤ := max_lt hB_lt_top ENNReal.one_lt_top
  let B_real : ℝ := B'.toReal
  have hB'_eq : B' = ENNReal.ofReal B_real := (ENNReal.ofReal_toReal hB'_lt_top.ne).symm
  let c₀ : ℝ := (1 - a ^ finrank ℝ E) * c_T - a ^ (finrank ℝ E + 1 - α) * r₀ * (1 + δ)
  let c₁ : ℝ := c₀ / (2 ^ finrank ℝ E)
  have hc₁_pos : 0 < c₁ := div_pos hcoeff_pos (by positivity)
  rw [Filter.frequently_iff]
  intro S hS_nhds
  rw [Metric.mem_nhdsWithin_iff] at hS_nhds
  obtain ⟨η, hη_pos, hη_sub⟩ := hS_nhds
  let η' : ℝ := min η η_Ω
  have hη'_pos : 0 < η' := lt_min hη_pos hη_Ω_pos
  have hδ_tend : Tendsto (fun k : ℕ ↦ 2 * δ_seq (k + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((1 + δ) * a ^ α) ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlam1).comp (tendsto_add_atTop_nat 1)
    have h2 := (h1.const_mul r₀).const_mul 2
    simpa [hδ_eq, mul_assoc] using h2
  have hgrow : Tendsto (fun k : ℕ ↦ c₁ * (1 + δ) ^ k) atTop atTop :=
    Tendsto.const_mul_atTop hc₁_pos (tendsto_pow_atTop_atTop_of_one_lt (by linarith))
  obtain ⟨k, hk_rad, hk_val⟩ :=
    ((hδ_tend.eventually (gt_mem_nhds hη'_pos)).and
      (hgrow.eventually_gt_atTop B_real)).exists
  obtain ⟨w, hxw⟩ := (mem_cantorBallSet_iff.1 hxC) (k + 1)
  let rad : ℝ := 2 * δ_seq (k + 1)
  have hrad_pos : 0 < rad := mul_pos zero_lt_two (hδ_pos (k + 1))
  have hrad_lt_η : rad < η := lt_of_lt_of_le hk_rad (min_le_left _ _)
  have hrad_lt_η_Ω : rad < η_Ω := lt_of_lt_of_le hk_rad (min_le_right _ _)
  have hcb_x_sub : closedBall x rad ⊆ (Ω : Set E) :=
    (closedBall_subset_closedBall hrad_lt_η_Ω.le).trans hη_Ω_sub
  refine ⟨rad, hη_sub ⟨?_, hrad_pos⟩, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hrad_pos]
    exact hrad_lt_η
  · have hsub_ball : ball (z_tree (k + 1) w) (δ_seq (k + 1)) ⊆ ball x rad := by
      intro y hy
      rw [mem_ball, dist_eq_norm] at hy ⊢
      have hx_dist : ‖x - z_tree (k + 1) w‖ ≤ δ_seq (k + 1) := by
        simpa [mem_closedBall, dist_eq_norm] using hxw
      calc ‖y - x‖ = ‖(y - z_tree (k + 1) w) - (x - z_tree (k + 1) w)‖ := by abel_nf
        _ ≤ ‖y - z_tree (k + 1) w‖ + ‖x - z_tree (k + 1) w‖ := norm_sub_le _ _
        _ < δ_seq (k + 1) + δ_seq (k + 1) := add_lt_add_of_lt_of_le hy hx_dist
        _ = rad := by dsimp [rad]; ring
    have hcb_z_sub : closedBall (z_tree (k + 1) w) (δ_seq (k + 1)) ⊆ (Ω : Set E) := by
      refine Subset.trans ?_ hcb_x_sub
      intro y hy
      rw [mem_closedBall, dist_eq_norm] at hy ⊢
      have hx_dist : ‖x - z_tree (k + 1) w‖ ≤ δ_seq (k + 1) := by
        simpa [mem_closedBall, dist_eq_norm] using hxw
      calc ‖y - x‖ = ‖(y - z_tree (k + 1) w) - (x - z_tree (k + 1) w)‖ := by abel_nf
        _ ≤ ‖y - z_tree (k + 1) w‖ + ‖x - z_tree (k + 1) w‖ := norm_sub_le _ _
        _ ≤ δ_seq (k + 1) + δ_seq (k + 1) := add_le_add hy hx_dist
        _ = rad := by dsimp [rad]; ring
    have hvol_ratio : volume.real (ball x rad) =
        (2 ^ finrank ℝ E) * volume.real (ball (z_tree (k + 1) w) (δ_seq (k + 1))) := by
      dsimp [rad, Measure.real]
      rw [Measure.addHaar_ball volume x hrad_pos.le,
        Measure.addHaar_ball volume (z_tree (k + 1) w) (hδ_pos (k + 1)).le,
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hrad_pos.le _),
        ENNReal.toReal_ofReal (pow_nonneg (hδ_pos (k + 1)).le _), mul_pow]
      ring
    have hlb_ball := setIntegral_norm_iteratedPointwiseLimit_ball_ge hn ha ha1 hUsucc hpack
      hα.le (k + 1) (idx (k + 1) w) (T_k := c_T * (1 + δ) ^ k) (hidx_r (k + 1) w)
      (by rw [hidx_c]; exact hcenter_lb k w)
      (by
        rw [hidx_c]
        exact hf_int_ball (z_tree (k + 1) w) (δ_seq (k + 1)) (hδ_pos (k + 1)) hcb_z_sub)
    rw [hidx_c] at hlb_ball
    have hexp_simpl : a ^ (finrank ℝ E + 1 - ((k + 1 + 1 : ℕ) : ℝ) * α) * δ_seq (k + 1) =
        (a ^ (finrank ℝ E + 1 - α) * r₀ * (1 + δ)) * (1 + δ) ^ k := by
      rw [hδ_eq (k + 1), mul_pow, ← Real.rpow_natCast (a ^ α) (k + 1), ← Real.rpow_mul ha.le]
      have hmerge_a : a ^ ((finrank ℝ E : ℝ) + 1 - ((k + 1 + 1 : ℕ) : ℝ) * α) *
          a ^ (α * ((k + 1 : ℕ) : ℝ)) = a ^ ((finrank ℝ E : ℝ) + 1 - α) := by
        rw [← Real.rpow_add ha]
        congr 1
        push_cast
        ring
      calc a ^ ((finrank ℝ E : ℝ) + 1 - ((k + 1 + 1 : ℕ) : ℝ) * α) *
              (r₀ * ((1 + δ) ^ (k + 1) * a ^ (α * ((k + 1 : ℕ) : ℝ))))
          = (a ^ ((finrank ℝ E : ℝ) + 1 - ((k + 1 + 1 : ℕ) : ℝ) * α) *
              a ^ (α * ((k + 1 : ℕ) : ℝ))) * r₀ * (1 + δ) ^ (k + 1) := by ring
        _ = a ^ ((finrank ℝ E : ℝ) + 1 - α) * r₀ * ((1 + δ) ^ k * (1 + δ)) := by
            rw [hmerge_a, pow_succ]
        _ = (a ^ (finrank ℝ E + 1 - α) * r₀ * (1 + δ)) * (1 + δ) ^ k := by ring
    have hcoeff_k : c₀ * (1 + δ) ^ k ≤
        (1 - a ^ finrank ℝ E) * (c_T * (1 + δ) ^ k) -
          a ^ (finrank ℝ E + 1 - ((k + 1 + 1 : ℕ) : ℝ) * α) * δ_seq (k + 1) := by
      rw [hexp_simpl]; dsimp [c₀]; ring_nf; exact le_rfl
    have hbig_int : (c₀ * (1 + δ) ^ k) * volume.real (ball (z_tree (k + 1) w) (δ_seq (k + 1))) ≤
        ∫ y in ball x rad, ‖f y‖ := by
      calc (c₀ * (1 + δ) ^ k) * volume.real (ball (z_tree (k + 1) w) (δ_seq (k + 1)))
          ≤ ((1 - a ^ finrank ℝ E) * (c_T * (1 + δ) ^ k) -
              a ^ (finrank ℝ E + 1 - ((k + 1 + 1 : ℕ) : ℝ) * α) * δ_seq (k + 1)) *
                volume.real (ball (z_tree (k + 1) w) (δ_seq (k + 1))) :=
            mul_le_mul_of_nonneg_right hcoeff_k measureReal_nonneg
        _ ≤ ∫ y in ball (z_tree (k + 1) w) (δ_seq (k + 1)), ‖f y‖ := by
            simpa only [f] using hlb_ball
        _ ≤ ∫ y in ball x rad, ‖f y‖ :=
            setIntegral_mono_set (hf_int_ball x rad hrad_pos hcb_x_sub)
              (ae_of_all _ fun _ ↦ norm_nonneg _) (Eventually.of_forall hsub_ball)
    have hvol_pos : 0 < volume.real (ball (z_tree (k + 1) w) (δ_seq (k + 1))) :=
      ENNReal.toReal_pos (measure_ball_pos volume _ (hδ_pos (k + 1))).ne' measure_ball_lt_top.ne
    have havg_ge : c₁ * (1 + δ) ^ k ≤ ⨍ y in ball x rad, ‖f y‖ := by
      rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div, hvol_ratio,
        le_div_iff₀ (mul_pos (by positivity) hvol_pos)]
      calc (c₁ * (1 + δ) ^ k) * ((2 ^ finrank ℝ E) *
              volume.real (ball (z_tree (k + 1) w) (δ_seq (k + 1))))
          = (c₀ * (1 + δ) ^ k) * volume.real (ball (z_tree (k + 1) w) (δ_seq (k + 1))) := by
            dsimp [c₁]; field_simp
        _ ≤ ∫ y in ball x rad, ‖f y‖ := hbig_int
    refine lt_of_le_of_lt (le_max_left B 1) ?_
    change B' < ENNReal.ofReal (⨍ y in ball x rad, ‖f y‖)
    rw [hB'_eq]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.2 (hk_val.trans_le havg_ge)

end CantorPackingAndBlowup

end Papers.arxiv_2605_01535
