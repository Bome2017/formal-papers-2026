module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae-Hwan Choi, Ildoo Kim, "Well-Posedness
   for Cauchy Problems with Singular Time-Measurable Pseudo-Differential Operators in
   Quasi-decreasing Weighted $\mathrm{L}_2$-Spaces", arXiv:2608.19717 (v1),
   https://arxiv.org/abs/2608.19717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19717.Density

import PaperLib.Analysis.IntegralEquation.IntegroDifferential.Convolution
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Counterexample to Unamended `Corollary \ref{dense cor}` Part 2 for `arXiv:2608.19717v1`

Formalizes a counterexample demonstrating that `Corollary \ref{dense cor}` Part 2
(`main.tex` lines 1926–2016) does not hold under `\eqref{20260811
01}` (`IsLocallyIntegrableL2Symbol`) alone without `Assumption \ref{main as 3}`
(`IsWeightCompatibleLocallyIntegrableSymbol`): taking `T = 2`, `E = ℝ`, `w ≡ 1`, and the
typewriter-partition symbol `psiErratum` supported on `(1/2, 1) × (-1, 1)`, any `g ∈ L_{2,loc}(w)`
satisfying `\eqref{20260401 01}` (`IsStrongSourceCompatible`) is forced to have `ℱ[g(s, ·)](ξ) = 0`
for a.e. `(s, ξ) ∈ (0, 1/2) × (-1, 1)`, blocking `L_{2,loc}(w)` approximation of a mollifier `f`
supported in `(1/4, 1/2)`.

## Main declarations

* `Papers.«arxiv-2608.19717».erratum_dense_cor_part2_counterexample`: genuine counterexample
  witnessing the necessity of `Assumption \ref{main as 3}` in `Corollary \ref{dense cor}` Part 2.

## Source correspondence

* `main.tex` (`arXiv:2608.19717v1`):
  * `\label{dense cor}` (lines 1926–2016): `erratum_dense_cor_part2_counterexample`.

## Formalization notes

* `main.tex` (`arXiv:2608.19717v1`, lines 1926–2016): `Corollary
  \ref{dense cor}` Part 2 assumes only `\eqref{20260811 01}`, whereas the proof (lines 1994 and
  2320) uses `Assumption \ref{main as 3}`. Disproved by `erratum_dense_cor_part2_counterexample`;
  see `Papers/arxiv-2608.19717/Density.lean` and `Papers/arxiv-2608.19717/README.md` for the sharp
  repaired theorem and formalization notes.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped BigOperators ENNReal SchwartzMap

namespace Papers.arxiv_2608_19717

section DenseCorErratum

private lemma enorm_ofReal_of_nonneg' {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]

private lemma lintegral_enorm_sq_eq_eLpNorm_sq' {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℂ} (hf : AEStronglyMeasurable f ν) :
    ∫⁻ x : α, ‖f x‖ₑ ^ 2 ∂ν = eLpNorm f 2 ν ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat, ENNReal.rpow_inv_rpow two_ne_zero]
  exact lintegral_congr fun x ↦ by rw [← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat]

private lemma setLIntegral_le_sqrt_mul_lintegral_sq' {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Set α) {g : α → ℝ≥0∞} (hg : AEMeasurable g (μ.restrict S)) :
    ∫⁻ x in S, g x ∂μ ≤ (μ S) ^ (1 / 2 : ℝ) * (∫⁻ x in S, g x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  have hhc : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨one_lt_two, by norm_num⟩
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (f := fun _ ↦ (1 : ℝ≥0∞)) (μ.restrict S) hhc
    measurable_const.aemeasurable hg
  simpa only [Pi.mul_apply, one_mul, one_div, ENNReal.one_rpow, lintegral_one,
    Measure.restrict_apply_univ] using hh

private def errSub (a b : ℝ) (N : ℕ) (j : Fin N) : Set ℝ :=
  Ioo (a + (j : ℝ) * (b - a) / (N : ℝ)) (a + ((j : ℝ) + 1) * (b - a) / (N : ℝ))

private lemma errSub_subset {a b : ℝ} (hab : a ≤ b) {N : ℕ} (hN : 0 < N) (j : Fin N) :
    errSub a b N j ⊆ Ioo a b := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  refine Ioo_subset_Ioo (le_add_of_nonneg_right (by positivity)) ?_
  rw [← le_sub_iff_add_le', mul_div_right_comm]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    ((div_le_one (Nat.cast_pos.mpr hN)).mpr (by exact_mod_cast j.isLt)) hba

private lemma errSub_disjoint {a b : ℝ} (hab : a ≤ b) (N : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin N))) (errSub a b N) := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hle : ∀ {i j : Fin N}, i < j →
      a + ((i : ℝ) + 1) * (b - a) / (N : ℝ) ≤ a + (j : ℝ) * (b - a) / (N : ℝ) := fun {i j} hij ↦ by
    have hm : ((i : ℝ) + 1) * ((b - a) / (N : ℝ)) ≤ (j : ℝ) * ((b - a) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (by positivity)
    rw [mul_div_assoc, mul_div_assoc]; linarith
  intro i _ j _ hij; rcases lt_or_gt_of_ne hij with h | h
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge ((hle h).trans_lt h2.1 |>.le) h1.2
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge ((hle h).trans_lt h1.1 |>.le) h2.2

private lemma errSub_volume (a b : ℝ) (N : ℕ) (j : Fin N) :
    volume (errSub a b N j) = ENNReal.ofReal ((b - a) / (N : ℝ)) := by
  rw [errSub, Real.volume_Ioo]; congr 1; ring

private lemma errFreqSub_iUnion_ae_eq (N : ℕ) (hN : 0 < N) :
    (⋃ j ∈ (Finset.univ : Finset (Fin N)), errSub (-1) 1 N j) =ᵐ[volume] Ioo (-1 : ℝ) 1 := by
  let U := ⋃ j ∈ (Finset.univ : Finset (Fin N)), errSub (-1) 1 N j
  have hU_sub : U ⊆ Ioo (-1 : ℝ) 1 := Set.iUnion₂_subset fun j _ ↦ errSub_subset (by norm_num) hN j
  have hU_vol : volume U = volume (Ioo (-1 : ℝ) 1) := by
    rw [measure_biUnion_finset (errSub_disjoint (by norm_num) N) fun _ _ ↦ measurableSet_Ioo]
    simp_rw [errSub_volume]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.volume_Ioo,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1; have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; field_simp
  have hnull : volume (Ioo (-1 : ℝ) 1 \ U) = 0 := by
    rw [measure_sdiff hU_sub (Finset.measurableSet_biUnion _ fun _ _ ↦
      measurableSet_Ioo).nullMeasurableSet (hU_vol ▸ measure_Ioo_lt_top.ne), hU_vol, tsub_self]
  have hae : ∀ᵐ ξ : ℝ ∂volume, ξ ∉ Ioo (-1 : ℝ) 1 \ U := by
    rw [ae_iff]; simp only [not_not, Set.ofPred_mem_eq]; exact hnull
  filter_upwards [hae] with ξ hξ; by_cases hA : ξ ∈ U
  · exact ⟨fun _ ↦ hU_sub hA, fun _ ↦ hA⟩
  · exact ⟨fun h ↦ (hA h).elim, fun h ↦ (hξ ⟨h, hA⟩).elim⟩

private def errTimeA (m : ℕ) : ℝ := 1 - (2 : ℝ) ^ (-((m : ℤ) + 1))
private def errTimeB (m : ℕ) : ℝ := 1 - (2 : ℝ) ^ (-((m : ℤ) + 2))
private abbrev errT (m : ℕ) := errSub (errTimeA m) (errTimeB m) ((m + 1) ^ 4)
private abbrev errF (m : ℕ) := errSub (-1) 1 ((m + 1) ^ 4)
private def errCoeff (m : ℕ) : ℝ := (2 : ℝ) ^ (m + 2) * ((m : ℝ) + 1) ^ 2
private def errStep (m : ℕ) (p : ℝ × ℝ) : ℂ :=
  ∑ j : Fin ((m + 1) ^ 4), (errT m j ×ˢ errF m j).indicator (fun _ ↦ -(errCoeff m : ℂ)) p
private def psiErratum (p : ℝ × ℝ) : ℂ := ∑' m : ℕ, errStep m p

private lemma errTime_diff (m : ℕ) : errTimeB m - errTimeA m = (2 : ℝ) ^ (-((m : ℤ) + 2)) := by
  have hpow : (2 : ℝ) ^ (-((m : ℤ) + 1)) = 2 * (2 : ℝ) ^ (-((m : ℤ) + 2)) := by
    rw [show -((m : ℤ) + 1) = (1 : ℤ) + -((m : ℤ) + 2) by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  dsimp only [errTimeB, errTimeA]; linarith

private lemma errTime_disjoint :
    Pairwise (fun m₁ m₂ ↦ Disjoint (Ioo (errTimeA m₁) (errTimeB m₁))
      (Ioo (errTimeA m₂) (errTimeB m₂))) := by
  have hle : ∀ {m₁ m₂ : ℕ}, m₁ < m₂ → errTimeB m₁ ≤ errTimeA m₂ := fun {m₁ m₂} hlt ↦ by
    have hz : (2 : ℝ) ^ (-((m₂ : ℤ) + 1)) ≤ (2 : ℝ) ^ (-((m₁ : ℤ) + 2)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    dsimp only [errTimeB, errTimeA]; linarith
  intro m₁ m₂ hne; rcases lt_or_gt_of_ne hne with h | h
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge ((hle h).trans_lt h2.1 |>.le) h1.2
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge ((hle h).trans_lt h1.1 |>.le) h2.2

private lemma errTime_subset_Ioo_half_one (m : ℕ) :
    Ioo (errTimeA m) (errTimeB m) ⊆ Ioo (1 / 2 : ℝ) 1 :=
  Ioo_subset_Ioo (by
    have hz := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show -((m : ℤ) + 1) ≤ -1 by omega)
    dsimp only [errTimeA]; norm_num at hz ⊢; linarith)
    (by have hz : (0 : ℝ) ≤ (2 : ℝ) ^ (-((m : ℤ) + 2)) := by positivity
        dsimp only [errTimeB]; linarith)

private lemma errStep_eq_zero_of_notMem {m : ℕ} {p : ℝ × ℝ}
    (hp : p.1 ∉ Ioo (errTimeA m) (errTimeB m)) : errStep m p = 0 :=
  Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (fun (h : p ∈ errT m j ×ˢ errF m j) ↦
    hp (errSub_subset (by rw [← sub_nonneg, errTime_diff]; positivity) (by positivity) j h.1)) _

private lemma psiErratum_eq_errStep {m : ℕ} {p : ℝ × ℝ}
    (hp : p.1 ∈ Ioo (errTimeA m) (errTimeB m)) : psiErratum p = errStep m p :=
  tsum_eq_single m fun _ hm' ↦ errStep_eq_zero_of_notMem fun h ↦
    Set.disjoint_left.mp (errTime_disjoint hm') h hp

private lemma psiErratum_eq_of_mem {m : ℕ} {j : Fin ((m + 1) ^ 4)} {p : ℝ × ℝ}
    (hp1 : p.1 ∈ errT m j) (hp2 : p.2 ∈ errF m j) : psiErratum p = -(errCoeff m : ℂ) := by
  have hle : errTimeA m ≤ errTimeB m := by rw [← sub_nonneg, errTime_diff]; positivity
  rw [psiErratum_eq_errStep (errSub_subset hle (by positivity) j hp1), errStep,
    Finset.sum_eq_single j (fun j' _ hj' ↦ indicator_of_notMem
      (fun (h : p ∈ errT m j' ×ˢ errF m j') ↦ Set.disjoint_left.mp (errSub_disjoint
        hle _ (Finset.mem_univ _) (Finset.mem_univ _) hj') h.1 hp1) _)
      (fun h ↦ (h (Finset.mem_univ j)).elim)]
  simp [hp1, hp2]

private lemma psiErratum_measurable : Measurable psiErratum := by
  let Fseq : ℕ → ℝ × ℝ → ℂ := fun M p ↦ ∑ m ∈ Finset.range M, errStep m p
  have hFseq_m : ∀ M : ℕ, Measurable (Fseq M) := fun M ↦
    Finset.measurable_sum (Finset.range M) fun m _ ↦
      Finset.measurable_sum (Finset.univ : Finset (Fin ((m + 1) ^ 4))) fun _ _ ↦
        measurable_const.indicator (measurableSet_Ioo.prod measurableSet_Ioo)
  refine measurable_of_tendsto_metrizable hFseq_m (tendsto_pi_nhds.mpr ?_)
  intro p; by_cases hex : ∃ m : ℕ, p.1 ∈ Ioo (errTimeA m) (errTimeB m)
  · obtain ⟨m₀, hm₀⟩ := hex
    refine tendsto_const_nhds.congr' (eventually_gt_atTop m₀ |>.mono fun M hM ↦ ?_)
    dsimp only [Fseq]; rw [psiErratum_eq_errStep hm₀, Finset.sum_eq_single m₀
      (fun _ _ hm' ↦ errStep_eq_zero_of_notMem fun h ↦ Set.disjoint_left.mp (errTime_disjoint hm')
        h hm₀) (fun hnot ↦ (hnot (Finset.mem_range.mpr hM)).elim)]
  · push Not at hex; rw [psiErratum, show (fun m ↦ errStep m p) = fun _ ↦ 0 from
      funext fun m ↦ errStep_eq_zero_of_notMem (hex m), tsum_zero]
    exact (tendsto_const_nhds (x := (0 : ℂ))).congr fun _ ↦ by
      simp [Fseq, show ∀ m, errStep m p = 0 from fun m ↦ errStep_eq_zero_of_notMem (hex m)]

private lemma psiErratum_re_nonpos (p : ℝ × ℝ) : (psiErratum p).re ≤ 0 := by
  by_cases hex : ∃ m : ℕ, p.1 ∈ Ioo (errTimeA m) (errTimeB m)
  · obtain ⟨m, hm⟩ := hex
    by_cases hexj : ∃ j : Fin ((m + 1) ^ 4), p.1 ∈ errT m j ∧ p.2 ∈ errF m j
    · obtain ⟨j, hj1, hj2⟩ := hexj; rw [psiErratum_eq_of_mem hj1 hj2]
      simp [show (0 : ℝ) ≤ errCoeff m by dsimp [errCoeff]; positivity]
    · push Not at hexj; rw [psiErratum_eq_errStep hm, errStep, Finset.sum_eq_zero fun j _ ↦
        indicator_of_notMem (fun (h : p ∈ errT m j ×ˢ errF m j) ↦ hexj j h.1 h.2) _]; simp
  · push Not at hex; rw [psiErratum, show (fun m ↦ errStep m p) = fun _ ↦ 0 from
      funext fun m ↦ errStep_eq_zero_of_notMem (hex m), tsum_zero]; simp

private lemma errStep_enorm_eq (m : ℕ) (p : ℝ × ℝ) :
    ‖errStep m p‖ₑ = ∑ j : Fin ((m + 1) ^ 4),
      (errT m j ×ˢ errF m j).indicator (fun _ ↦ ENNReal.ofReal (errCoeff m)) p := by
  have hle : errTimeA m ≤ errTimeB m := by rw [← sub_nonneg, errTime_diff]; positivity
  by_cases hexj : ∃ j : Fin ((m + 1) ^ 4), p.1 ∈ errT m j ∧ p.2 ∈ errF m j
  · obtain ⟨j₀, hj1, hj2⟩ := hexj
    have hdisj : ∀ j ≠ j₀, p ∉ errT m j ×ˢ errF m j := fun j hj h ↦ Set.disjoint_left.mp
      (errSub_disjoint hle _ (Finset.mem_univ j) (Finset.mem_univ j₀) hj) h.1 hj1
    rw [errStep, Finset.sum_eq_single j₀ (fun j _ hj ↦ indicator_of_notMem (hdisj j hj) _)
        (fun h ↦ (h (Finset.mem_univ j₀)).elim),
      Finset.sum_eq_single j₀ (fun j _ hj ↦ indicator_of_notMem (hdisj j hj) _)
        (fun h ↦ (h (Finset.mem_univ j₀)).elim),
      indicator_of_mem (Set.mk_mem_prod hj1 hj2), indicator_of_mem (Set.mk_mem_prod hj1 hj2),
      eNorm_neg, enorm_ofReal_of_nonneg' (by dsimp [errCoeff]; positivity)]
  · push Not at hexj
    rw [errStep, Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem
        (fun (h : p ∈ errT m j ×ˢ errF m j) ↦ hexj j h.1 h.2) _, eNorm_zero,
      Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem
        (fun (h : p ∈ errT m j ×ˢ errF m j) ↦ hexj j h.1 h.2) _]

private lemma psiErratum_isLocallyIntegrableL2Symbol :
    IsLocallyIntegrableL2Symbol (2 : ℝ≥0∞) psiErratum := by
  refine ⟨fun _ _ _ _ ↦ ?_, .of_forall fun s R _ ↦ ?_⟩
  · have h_enorm : ∀ p : ℝ × ℝ, ‖psiErratum p‖ₑ = ∑' m : ℕ, ‖errStep m p‖ₑ := fun p ↦ by
      by_cases hex : ∃ m : ℕ, p.1 ∈ Ioo (errTimeA m) (errTimeB m)
      · obtain ⟨m, hm⟩ := hex; rw [psiErratum_eq_errStep hm, tsum_eq_single m fun _ hm' ↦ by
          rw [errStep_eq_zero_of_notMem fun h ↦ Set.disjoint_left.mp (errTime_disjoint hm') h hm,
            eNorm_zero]]
      · push Not at hex; rw [psiErratum, show (fun m ↦ errStep m p) = fun _ ↦ 0 from
          funext fun m ↦ errStep_eq_zero_of_notMem (hex m), tsum_zero, eNorm_zero,
          tsum_eq_zero_iff.mpr fun m ↦ by rw [errStep_eq_zero_of_notMem (hex m), eNorm_zero]]
    have hstep_m : ∀ m : ℕ, Measurable (fun p : ℝ × ℝ ↦ ‖errStep m p‖ₑ) := fun m ↦ by
      simp_rw [errStep_enorm_eq m]; exact Finset.measurable_sum Finset.univ fun _ _ ↦
        measurable_const.indicator (measurableSet_Ioo.prod measurableSet_Ioo)
    have htot : ∫⁻ s : ℝ, ∫⁻ ξ : ℝ, ‖psiErratum (s, ξ)‖ₑ ∂volume ∂volume =
        ∑' m : ℕ, ENNReal.ofReal (2 / ((m : ℝ) + 1) ^ 2) := by
      rw [← lintegral_prod _ psiErratum_measurable.eNorm.aemeasurable]
      simp_rw [h_enorm]; rw [lintegral_tsum (fun m ↦ (hstep_m m).aemeasurable)]
      refine tsum_congr fun m ↦ ?_; simp_rw [errStep_enorm_eq m]
      rw [lintegral_finsetSum' (s := Finset.univ)
        (f := fun j p ↦ (errT m j ×ˢ errF m j).indicator
          (fun _ ↦ ENNReal.ofReal (errCoeff m)) p)
        fun _ _ ↦
          (measurable_const.indicator (measurableSet_Ioo.prod measurableSet_Ioo)).aemeasurable]
      have hterm : ∀ j : Fin ((m + 1) ^ 4),
          ∫⁻ p : ℝ × ℝ, (errT m j ×ˢ errF m j).indicator
            (fun _ ↦ ENNReal.ofReal (errCoeff m)) p ∂(volume.prod volume) =
            ENNReal.ofReal (2 / ((m : ℝ) + 1) ^ 6) := fun j ↦ by
        rw [lintegral_indicator (s := errT m j ×ˢ errF m j)
            (measurableSet_Ioo.prod measurableSet_Ioo),
          setLIntegral_const, Measure.prod_prod, errSub_volume, errSub_volume, errTime_diff,
          show (1 : ℝ) - (-1) = 2 by norm_num, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by dsimp [errCoeff]; positivity)]
        congr 1; dsimp [errCoeff]; push_cast
        have hpow_mul : (2 : ℝ) ^ (m + 2) * (2 : ℝ) ^ (-((m : ℤ) + 2)) = 1 := by
          rw [← zpow_natCast (2 : ℝ) (m + 2), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          push_cast; simp
        calc (2 : ℝ) ^ (m + 2) * ((m : ℝ) + 1) ^ 2 *
              ((2 : ℝ) ^ (-((m : ℤ) + 2)) / ((m : ℝ) + 1) ^ 4 * (2 / ((m : ℝ) + 1) ^ 4))
            = ((2 : ℝ) ^ (m + 2) * (2 : ℝ) ^ (-((m : ℤ) + 2))) *
              (2 * ((m : ℝ) + 1) ^ 2 / ((m : ℝ) + 1) ^ 8) := by field_simp
          _ = 2 / ((m : ℝ) + 1) ^ 6 := by rw [hpow_mul, one_mul]; field_simp
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1; push_cast
      exact (mul_div_assoc' _ _ _).trans
        ((div_eq_div_iff (by positivity) (by positivity)).mpr (by ring))
    have hsum_real : Summable (fun m : ℕ ↦ 2 / ((m : ℝ) + 1) ^ 2) :=
      (((Real.summable_one_div_nat_pow (p := 2)).mpr one_lt_two).comp_injective
        Nat.succ_injective).mul_left 2 |>.congr fun m ↦ by
        simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]; ring
    have htsum_lt : (∑' m : ℕ, ENNReal.ofReal (2 / ((m : ℝ) + 1) ^ 2)) < ⊤ := by
      rw [tsum_eq_iSup_sum]
      refine lt_of_le_of_lt
        (iSup_le (a := ENNReal.ofReal (∑' m : ℕ, 2 / ((m : ℝ) + 1) ^ 2)) fun u ↦ ?_)
        ENNReal.ofReal_lt_top
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      exact ENNReal.ofReal_le_ofReal (hsum_real.sum_le_tsum u fun _ _ ↦ by positivity)
    exact ((setLIntegral_le_lintegral _ _).trans
      (lintegral_mono fun _ ↦ setLIntegral_le_lintegral _ _)).trans_lt (htot.symm ▸ htsum_lt)
  · by_cases hex : ∃ m : ℕ, s ∈ Ioo (errTimeA m) (errTimeB m)
    · obtain ⟨m, hm⟩ := hex
      have hle : errTimeA m ≤ errTimeB m := by rw [← sub_nonneg, errTime_diff]; positivity
      have hbd : ∀ ξ : ℝ, ‖psiErratum (s, ξ)‖ₑ ^ 2 ≤ ENNReal.ofReal (errCoeff m) ^ 2 := fun ξ ↦ by
        refine pow_le_pow_left₀ bot_le ?_ 2; rw [psiErratum_eq_errStep hm, errStep_enorm_eq]
        by_cases hexj : ∃ j : Fin ((m + 1) ^ 4), s ∈ errT m j ∧ ξ ∈ errF m j
        · obtain ⟨j₀, hj1, hj2⟩ := hexj
          rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ indicator_of_notMem
              (fun (h : (s, ξ) ∈ errT m j ×ˢ errF m j) ↦ Set.disjoint_left.mp (errSub_disjoint
                hle _ (Finset.mem_univ j) (Finset.mem_univ j₀) hj) h.1 hj1) _)
              (fun h ↦ (h (Finset.mem_univ j₀)).elim), indicator_of_mem (Set.mk_mem_prod hj1 hj2)]
        · push Not at hexj
          rw [Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem
            (fun (h : (s, ξ) ∈ errT m j ×ˢ errF m j) ↦ hexj j h.1 h.2) _]; exact bot_le
      refine (setLIntegral_mono' measurableSet_ball fun ξ _ ↦ hbd ξ).trans_lt ?_
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) measure_ball_lt_top
    · push Not at hex; have h0 : ∀ ξ : ℝ, psiErratum (s, ξ) = 0 := fun ξ ↦ by
        rw [psiErratum, show (fun m ↦ errStep m (s, ξ)) = fun _ ↦ 0 from
          funext fun m ↦ errStep_eq_zero_of_notMem (hex m), tsum_zero]
      simp [h0]

private lemma erratum_eq_zero_of_mul_finset_le {B C : ℝ≥0∞} (hB : B < ⊤)
    (hle : ∀ M : ℕ, (M : ℝ≥0∞) * C ≤ B) : C = 0 := by
  by_contra hC0
  have hmin_fin : min C 1 ≠ ⊤ := ((min_le_right C 1).trans_lt ENNReal.one_lt_top).ne
  let c₀ : ℝ := (min C 1).toReal
  have hc₀_pos : 0 < c₀ :=
    ENNReal.toReal_pos (lt_min (pos_iff_ne_zero.mpr hC0) zero_lt_one).ne' hmin_fin
  obtain ⟨M, hM⟩ := exists_nat_gt (max (B.toReal / c₀) 0)
  have hM_lt : B < (M : ℝ≥0∞) * C := calc
    B = ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal hB.ne).symm
    _ < ENNReal.ofReal ((M : ℝ) * c₀) := (ENNReal.ofReal_lt_ofReal_iff
        (mul_pos ((le_max_right _ _).trans_lt hM) hc₀_pos)).mpr
        ((div_lt_iff₀ hc₀_pos).mp ((le_max_left _ _).trans_lt hM))
    _ = (M : ℝ≥0∞) * ENNReal.ofReal c₀ := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast]
    _ ≤ (M : ℝ≥0∞) * C := mul_le_mul_of_nonneg_left
        ((ENNReal.ofReal_toReal hmin_fin).le.trans (min_le_left C 1)) bot_le
  exact not_lt_of_ge (hle M) hM_lt

/-- **Counterexample disproof of density under local `L^2`-symbol integrability alone**:
assuming `IsQuasiDecreasingWeight`, `IsEllipticSymbol`,
`IsInteriorTimeLocallyIntegrableSymbol`, and `IsLocallyIntegrableL2Symbol` (without
`IsWeightCompatibleLocallyIntegrableSymbol`), the subspace
`{g ∈ L_{2,loc}(w) ∩ MemInvFourierLOneLoc 2 : IsStrongSourceCompatible 2 ψ g}` need not be dense
in `L_{2,loc}(w)`. Witnessed on `T = 2`, `E = ℝ`, `w ≡ 1` by `psiErratum` and a compactly
Fourier-supported mollifier `f` supported in `(1/4, 1/2)` in time. -/
theorem erratum_dense_cor_part2_counterexample :
    ∃ (w : ℝ → ℝ) (Nw : ℝ) (ψ : ℝ × ℝ → ℂ) (f : ℝ × ℝ → ℂ),
      IsQuasiDecreasingWeight (2 : ℝ≥0∞) w Nw ∧
      AEStronglyMeasurable ψ ((volume.restrict (IooENN (2 : ℝ≥0∞))).prod volume) ∧
      IsEllipticSymbol (2 : ℝ≥0∞) ψ ∧
      IsInteriorTimeLocallyIntegrableSymbol (2 : ℝ≥0∞) ψ ∧
      IsLocallyIntegrableL2Symbol (2 : ℝ≥0∞) ψ ∧
      MemWeightedMixedLpLoc (2 : ℝ≥0∞) 2 2 (fun p : ℝ × ℝ ↦ w p.1) f ∧
      MemInvFourierLOneLoc (2 : ℝ≥0∞) f ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ g : ℝ × ℝ → ℂ,
        MemWeightedMixedLpLoc (2 : ℝ≥0∞) 2 2 (fun p : ℝ × ℝ ↦ w p.1) g →
        MemInvFourierLOneLoc (2 : ℝ≥0∞) g →
        IsStrongSourceCompatible (2 : ℝ≥0∞) ψ g →
        ¬ weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 1)) (fun p : ℝ × ℝ ↦ w p.1) (f - g) <
          ENNReal.ofReal ε := by
  let w : ℝ → ℝ := fun _ ↦ 1
  have hw : IsQuasiDecreasingWeight (2 : ℝ≥0∞) w 1 := IsQuasiDecreasingWeight.of_forall_div_le
    one_pos aemeasurable_const (fun _ _ ↦ one_pos) (fun _ _ _ _ _ ↦ by norm_num [w])
  have hψ_meas := psiErratum_measurable.aestronglyMeasurable
    (μ := (volume.restrict (IooENN 2)).prod volume)
  have hψ_l12 := psiErratum_isLocallyIntegrableL2Symbol
  obtain ⟨χ, hχ_supp, -, -, -, hχ0, -⟩ :=
    SchwartzMap.exists_symm_nonneg_bochnerFourier_mollifier (E := ℝ)
  have hχ_cont : Continuous (bochnerFourier (χ : ℝ → ℂ)) := by
    rw [← SchwartzMap.coe_bochnerFourierCLM (E := ℝ) (H := ℂ) χ]
    exact (SchwartzMap.bochnerFourierCLM ℝ ℂ χ).continuous
  obtain ⟨δ₀, hδ₀, hδ₀_ball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt (continuous_const : Continuous fun _ : ℝ ↦ (1 / 2 : ℝ)) hχ_cont.norm).mem_nhds
      (show (1 / 2 : ℝ) < ‖bochnerFourier (χ : ℝ → ℂ) 0‖ by rw [hχ0]; norm_num))
  let δ : ℝ := min δ₀ 1
  have hδ_pos : 0 < δ := lt_min hδ₀ zero_lt_one
  have hδ_sub_1 : Ioo (-δ) δ ⊆ Ioo (-1 : ℝ) 1 :=
    Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  have hδ_bound : ∀ ξ ∈ Ioo (-δ) δ, 1 / 2 ≤ ‖bochnerFourier (χ : ℝ → ℂ) ξ‖ := fun ξ hξ ↦
    (hδ₀_ball (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
                  exact ⟨(neg_le_neg (min_le_left δ₀ 1)).trans_lt hξ.1,
                    hξ.2.trans_le (min_le_left δ₀ 1)⟩)).le
  let f : ℝ × ℝ → ℂ := fun p ↦ (Ioo (1 / 4 : ℝ) (1 / 2)).indicator (fun _ ↦ (χ : ℝ → ℂ) p.2) p.1
  let μ₂ := volume.restrict (IooENN (2 : ℝ≥0∞))
  have hf_span : f ∈ separableOpenIntervalSpan (2 : ℝ≥0∞) (compactFourierFunSet ℝ ℂ) :=
    ⟨1, fun _ ↦ 1 / 4, fun _ ↦ 1 / 2, fun _ ↦ (χ : ℝ → ℂ), fun _ ↦ ⟨by norm_num, by norm_num, by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ENNReal.ofReal_lt_ofReal_iff zero_lt_two]
      norm_num⟩, fun _ ↦ ⟨χ, hχ_supp, rfl⟩, by ext p; simp [f]⟩
  have hf_meas := aestronglyMeasurable_compactFourierSpan (q := 2) μ₂ hf_span
  have hf_slice : ∀ s ∈ Ioo (1 / 4 : ℝ) (1 / 2), (fun x : ℝ ↦ f (s, x)) = (χ : ℝ → ℂ) :=
    fun s hs ↦ funext fun x ↦ by dsimp only [f]; rw [indicator_of_mem hs]
  have hf_zero : ∀ s ∉ Ioo (1 / 4 : ℝ) (1 / 2), (fun x : ℝ ↦ f (s, x)) = 0 :=
    fun s hs ↦ funext fun x ↦ by dsimp only [f]; rw [indicator_of_notMem hs]; rfl
  have hf_int_s : ∀ s : ℝ, Integrable (fun x : ℝ ↦ f (s, x)) volume := fun s ↦ by
    by_cases hs : s ∈ Ioo (1 / 4 : ℝ) (1 / 2)
    · rw [hf_slice s hs]; exact χ.integrable
    · rw [hf_zero s hs]; exact integrable_zero ℝ ℂ volume
  have hf_mem : ∀ᵐ s ∂μ₂, MemLp (fun x : ℝ ↦ f (s, x)) 2 volume := .of_forall fun s ↦ by
    by_cases hs : s ∈ Ioo (1 / 4 : ℝ) (1 / 2)
    · rw [hf_slice s hs]; exact χ.memLp 2 volume
    · rw [hf_zero s hs]; exact MemLp.zero
  have hf_l1 : MemInvFourierLOneLoc (2 : ℝ≥0∞) f := fun T' hT' ↦ by
    have hμ_le :=
      Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl (μ := (volume : Measure ℝ))
    have hFχ_int : ∫⁻ ξ : ℝ, ‖bochnerFourier (χ : ℝ → ℂ) ξ‖ₑ ∂volume < ⊤ :=
      ((SchwartzMap.bochnerFourierCLM ℝ ℂ χ).integrable (μ := volume)).2.congr'
        (.of_forall fun ξ ↦ by rw [← SchwartzMap.coe_bochnerFourierCLM])
    refine ⟨hf_meas.mono_measure (Measure.prod_mono hμ_le le_rfl), ae_mono hμ_le hf_mem, ?_⟩
    have hle : ∫⁻ s in Ioo 0 T', ∫⁻ ξ : ℝ, ‖sliceBochnerFourier μ₂ f (s, ξ)‖ₑ ∂volume ≤
        (∫⁻ ξ : ℝ, ‖bochnerFourier (χ : ℝ → ℂ) ξ‖ₑ ∂volume) * volume (Ioo 0 T') := by
      rw [← setLIntegral_const (Ioo 0 T')]
      refine lintegral_mono_ae (Filter.Eventually.mono (ae_mono hμ_le
        (sliceBochnerFourier_ae_eq_bochnerFourier hf_meas hf_mem)) fun s hs ↦ ?_)
      rw [lintegral_congr_ae
        (Filter.Eventually.mono (hs (hf_int_s s)) fun ξ hξ ↦ congrArg (‖·‖ₑ) hξ)]
      by_cases hm : s ∈ Ioo (1 / 4 : ℝ) (1 / 2)
      · rw [hf_slice s hm]
      · rw [hf_zero s hm]; simp
    exact hle.trans_lt (ENNReal.mul_lt_top hFχ_int measure_Ioo_lt_top)
  refine ⟨w, 1, psiErratum, f, hw, hψ_meas, .of_forall psiErratum_re_nonpos,
    hψ_l12.isInteriorTimeLocallyIntegrableSymbol hψ_meas, hψ_l12,
    memWeightedMixedLpLoc_of_mem_compactFourierSpan (E := ℝ) one_le_two one_le_two
      ENNReal.ofNat_ne_top hf_span, hf_l1,
    Real.sqrt (δ / 8), Real.sqrt_pos.mpr (by positivity), fun g hg_loc _ hg_compat hlt ↦ ?_⟩
  let μ₁ := volume.restrict (Ioo (0 : ℝ) 1)
  have hμ₁_le : μ₁ ≤ μ₂ := Measure.restrict_mono (Ioo_subset_IooENN (by norm_num)) le_rfl
  let F₀ := (aestronglyMeasurable_sliceBochnerFourier μ₂ g).mk _
  have hF₀_m := (aestronglyMeasurable_sliceBochnerFourier μ₂ g).stronglyMeasurable_mk.measurable
  let G₀ : ℝ → ℝ≥0∞ := fun ξ ↦ ∫⁻ s in Ioo (1 / 4 : ℝ) (1 / 2), ‖F₀ (s, ξ)‖ₑ ∂volume
  have hG₀_m : Measurable G₀ := hF₀_m.eNorm.lintegral_prod_left'
  have hF_ae : sliceBochnerFourier μ₂ g =ᵐ[μ₁.prod volume] F₀ :=
    ae_mono (Measure.prod_mono hμ₁_le le_rfl)
      (aestronglyMeasurable_sliceBochnerFourier μ₂ g).ae_eq_mk
  have hswap : ∀ᵐ ξ : ℝ ∂volume, ∀ᵐ s : ℝ ∂μ₁, sliceBochnerFourier μ₂ g (s, ξ) = F₀ (s, ξ) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := volume) (ν := μ₁)).quasiMeasurePreserving.ae hF_ae)
  let H : ℝ → ℝ≥0∞ := fun ρ ↦ (∫⁻ ξ : ℝ, (‖psiErratum (ρ, ξ)‖ₑ *
    ∫⁻ s in Ioo 0 ρ, ‖sliceBochnerFourier μ₂ g (s, ξ)‖ₑ ∂volume) ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ)
  have h_low : ∀ m : ℕ, ENNReal.ofReal (1 / Real.sqrt 2) * ∫⁻ ξ in Ioo (-1 : ℝ) 1, G₀ ξ ∂volume ≤
      ∫⁻ ρ in Ioo (errTimeA m) (errTimeB m), H ρ ∂volume := fun m ↦ by
    have hle_m : errTimeA m ≤ errTimeB m := by rw [← sub_nonneg, errTime_diff]; positivity
    have h_step : ∀ j : Fin ((m + 1) ^ 4),
        ENNReal.ofReal (1 / Real.sqrt 2) * ∫⁻ ξ in errF m j, G₀ ξ ∂volume ≤
          ∫⁻ ρ in errT m j, H ρ ∂volume := fun j ↦ by
      have hρ_bound : ∀ ρ ∈ errT m j, ENNReal.ofReal (errCoeff m) *
          (∫⁻ ξ in errF m j, G₀ ξ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) ≤ H ρ := fun ρ hρ ↦ by
        have hρ_mem := errTime_subset_Ioo_half_one m (errSub_subset hle_m (by positivity) j hρ)
        have hsub_ρ : volume.restrict (Ioo 0 ρ) ≤ μ₁ :=
          Measure.restrict_mono (Ioo_subset_Ioo_right hρ_mem.2.le) le_rfl
        have hinner : ENNReal.ofReal (errCoeff m) ^ (2 : ℝ) *
              ∫⁻ ξ in errF m j, G₀ ξ ^ (2 : ℝ) ∂volume ≤
            ∫⁻ ξ : ℝ, (‖psiErratum (ρ, ξ)‖ₑ *
              ∫⁻ s in Ioo 0 ρ, ‖sliceBochnerFourier μ₂ g (s, ξ)‖ₑ ∂volume) ^ (2 : ℝ) ∂volume := by
          rw [← lintegral_const_mul' (ENNReal.ofReal (errCoeff m) ^ (2 : ℝ)) _
            (ENNReal.rpow_ne_top_of_nonneg zero_le_two ENNReal.ofReal_ne_top)]
          refine (lintegral_mono_ae ?_).trans (setLIntegral_le_lintegral _ _)
          filter_upwards [ae_restrict_mem measurableSet_Ioo,
            ae_mono Measure.restrict_le_self hswap] with ξ hξ hξs
          have hG_le : G₀ ξ ≤ ∫⁻ s in Ioo 0 ρ, ‖sliceBochnerFourier μ₂ g (s, ξ)‖ₑ ∂volume :=
            (lintegral_mono_set (Ioo_subset_Ioo (by norm_num) hρ_mem.1.le)).trans_eq
              (lintegral_congr_ae (Filter.Eventually.mono (ae_mono hsub_ρ hξs)
                fun s hs ↦ by dsimp only; rw [hs]))
          rw [psiErratum_eq_of_mem hρ hξ, eNorm_neg,
            enorm_ofReal_of_nonneg' (by dsimp [errCoeff]; positivity),
            ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
          exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hG_le zero_le_two) bot_le
        have hrpow := ENNReal.rpow_le_rpow hinner (by positivity : (0 : ℝ) ≤ 1 / 2)
        rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hrpow
      have hCS : ∫⁻ ξ in errF m j, G₀ ξ ∂volume ≤
          ENNReal.ofReal (Real.sqrt 2 / ((m : ℝ) + 1) ^ 2) *
            (∫⁻ ξ in errF m j, G₀ ξ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) := by
        refine (setLIntegral_le_sqrt_mul_lintegral_sq' volume
          (errF m j) hG₀_m.aemeasurable).trans_eq ?_
        congr 1; rw [errSub_volume, show (1 : ℝ) - (-1) = 2 by norm_num, Nat.cast_pow, Nat.cast_add,
          Nat.cast_one, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_two,
          show (((m : ℝ) + 1) ^ 4) = (((m : ℝ) + 1) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      have hcoeff : ENNReal.ofReal (1 / Real.sqrt 2) *
            ENNReal.ofReal (Real.sqrt 2 / ((m : ℝ) + 1) ^ 2) =
          ENNReal.ofReal (errCoeff m) * volume (errT m j) := by
        rw [errSub_volume, errTime_diff, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by dsimp [errCoeff]; positivity)]
        congr 1; dsimp [errCoeff]
        have hpow_mul : (2 : ℝ) ^ (m + 2) * (2 : ℝ) ^ (-((m : ℤ) + 2)) = 1 := by
          rw [← zpow_natCast (2 : ℝ) (m + 2), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          push_cast; simp
        have hrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
        calc (1 / Real.sqrt 2) * (Real.sqrt 2 / ((m : ℝ) + 1) ^ 2)
            = 1 / ((m : ℝ) + 1) ^ 2 := by field_simp [hrt2]
          _ = ((2 : ℝ) ^ (m + 2) * (2 : ℝ) ^ (-((m : ℤ) + 2))) *
              (((m : ℝ) + 1) ^ 2 / ((m : ℝ) + 1) ^ 4) := by rw [hpow_mul, one_mul]; field_simp
          _ = (2 : ℝ) ^ (m + 2) * ((m : ℝ) + 1) ^ 2 *
              ((2 : ℝ) ^ (-((m : ℤ) + 2)) / ((m : ℝ) + 1) ^ 4) := by ring
      calc ENNReal.ofReal (1 / Real.sqrt 2) * ∫⁻ ξ in errF m j, G₀ ξ ∂volume
          ≤ ENNReal.ofReal (1 / Real.sqrt 2) * (ENNReal.ofReal (Real.sqrt 2 / ((m : ℝ) + 1) ^ 2) *
              (∫⁻ ξ in errF m j, G₀ ξ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hCS bot_le
        _ = ENNReal.ofReal (errCoeff m) *
              (∫⁻ ξ in errF m j, G₀ ξ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) * volume (errT m j) := by
            rw [← mul_assoc, hcoeff]; ring
        _ = ∫⁻ _ in errT m j, ENNReal.ofReal (errCoeff m) *
              (∫⁻ ξ in errF m j, G₀ ξ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) ∂volume :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ ρ in errT m j, H ρ ∂volume := setLIntegral_mono' measurableSet_Ioo hρ_bound
    have hsum_freq : ∫⁻ ξ in Ioo (-1 : ℝ) 1, G₀ ξ ∂volume =
        ∑ j : Fin ((m + 1) ^ 4), ∫⁻ ξ in errF m j, G₀ ξ ∂volume := by
      rw [← setLIntegral_congr (errFreqSub_iUnion_ae_eq ((m + 1) ^ 4) (by positivity)),
        lintegral_biUnion_finset (errSub_disjoint (by norm_num) _) fun _ _ ↦ measurableSet_Ioo]
    have hsum_time : ∑ j : Fin ((m + 1) ^ 4), ∫⁻ ρ in errT m j, H ρ ∂volume ≤
        ∫⁻ ρ in Ioo (errTimeA m) (errTimeB m), H ρ ∂volume := by
      calc ∑ j : Fin ((m + 1) ^ 4), ∫⁻ ρ in errT m j, H ρ ∂volume
          = ∫⁻ ρ in ⋃ j ∈ (Finset.univ : Finset (Fin ((m + 1) ^ 4))), errT m j, H ρ ∂volume :=
              (lintegral_biUnion_finset (f := H) (errSub_disjoint hle_m _)
                fun _ _ ↦ measurableSet_Ioo).symm
        _ ≤ ∫⁻ ρ in Ioo (errTimeA m) (errTimeB m), H ρ ∂volume :=
              lintegral_mono_set
                (Set.iUnion₂_subset fun j _ ↦ errSub_subset hle_m (by positivity) j)
    rw [hsum_freq, Finset.mul_sum]; exact (Finset.sum_le_sum fun j _ ↦ h_step j).trans hsum_time
  have hC_zero : ENNReal.ofReal (1 / Real.sqrt 2) * ∫⁻ ξ in Ioo (-1 : ℝ) 1, G₀ ξ ∂volume = 0 :=
    erratum_eq_zero_of_mul_finset_le (hg_compat 1 ⟨zero_lt_one, by norm_num⟩).1 fun M ↦ calc
      (M : ℝ≥0∞) * (ENNReal.ofReal (1 / Real.sqrt 2) * ∫⁻ ξ in Ioo (-1 : ℝ) 1, G₀ ξ ∂volume)
          = ∑ _m ∈ Finset.range M, ENNReal.ofReal (1 / Real.sqrt 2) *
              ∫⁻ ξ in Ioo (-1 : ℝ) 1, G₀ ξ ∂volume := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ m ∈ Finset.range M, ∫⁻ ρ in Ioo (errTimeA m) (errTimeB m), H ρ ∂volume :=
            Finset.sum_le_sum fun m _ ↦ h_low m
        _ = ∫⁻ ρ in ⋃ m ∈ Finset.range M, Ioo (errTimeA m) (errTimeB m), H ρ ∂volume :=
            (lintegral_biUnion_finset (f := H) (fun _ _ _ _ h ↦ errTime_disjoint h)
              (fun _ _ ↦ measurableSet_Ioo)).symm
        _ ≤ ∫⁻ ρ in Ioo 0 1, H ρ ∂volume := lintegral_mono_set (Set.iUnion₂_subset fun m _ ↦
            (errTime_subset_Ioo_half_one m).trans (Ioo_subset_Ioo (by norm_num) le_rfl))
  have hG₀_zero : ∫⁻ ξ in Ioo (-1 : ℝ) 1, G₀ ξ ∂volume = 0 :=
    (mul_eq_zero.mp hC_zero).elim (fun h ↦ absurd h (ENNReal.ofReal_pos.mpr (by positivity)).ne') id
  let μhalf := volume.restrict (Ioo (1 / 4 : ℝ) (1 / 2))
  have hμhalf_le₁ : μhalf ≤ μ₁ :=
    Measure.restrict_mono (Ioo_subset_Ioo (by norm_num) (by norm_num)) le_rfl
  have hμhalf_le₂ : μhalf ≤ μ₂ := hμhalf_le₁.trans hμ₁_le
  have hFg_zero : ∀ᵐ s ∂μhalf, ∀ᵐ ξ ∂volume.restrict (Ioo (-δ) δ),
      sliceBochnerFourier μ₂ g (s, ξ) = 0 := by
    have h_zero_F₀ : ∫⁻ s in Ioo (1 / 4 : ℝ) (1 / 2), ∫⁻ ξ in Ioo (-δ) δ, ‖F₀ (s, ξ)‖ₑ
        ∂volume ∂volume = 0 := le_antisymm ((lintegral_lintegral_swap
      hF₀_m.eNorm.aemeasurable).le.trans ((lintegral_mono_set hδ_sub_1).trans hG₀_zero.le)) bot_le
    filter_upwards [(lintegral_eq_zero_iff (hF₀_m.eNorm.lintegral_prod_right')).mp h_zero_F₀,
      Measure.ae_ae_of_ae_prod (ae_mono (Measure.prod_mono hμhalf_le₁ le_rfl) hF_ae)] with s hs₀ hse
    filter_upwards [(lintegral_eq_zero_iff (hF₀_m.comp measurable_prodMk_left).eNorm).mp hs₀,
      ae_mono Measure.restrict_le_self hse] with ξ hξ₀ hξeq
    rw [hξeq, ← eNorm_eq_zero]; exact hξ₀
  have hg_mem₂ := hg_loc.ae_memLp_two_IooENN_of_time_weight two_ne_zero hw.aemeasurable hw.ae_pos
  have hg_meas₂ := hg_loc.aestronglyMeasurable_IooENN
  have hlow_sq : ENNReal.ofReal (δ / 8) ≤
      weightedMixedELpNorm 2 2 μ₁ (fun p : ℝ × ℝ ↦ w p.1) (f - g) ^ 2 := by
    rw [weightedMixedELpNorm_two_two_time_weight_sq aemeasurable_const
      ((hf_meas.sub hg_meas₂).mono_measure (Measure.prod_mono hμ₁_le le_rfl))]
    have hlow_s : ∀ᵐ s ∂μhalf,
        ENNReal.ofReal (δ / 2) ≤ ∫⁻ x : ℝ, ‖(f - g) (s, x)‖ₑ ^ 2 ∂volume := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ((hf_meas.sub hg_meas₂).mono_measure (Measure.prod_mono hμhalf_le₂ le_rfl)).prodMk_left,
        ((aestronglyMeasurable_sliceBochnerFourier μ₂ (f - g)).mono_measure
          (Measure.prod_mono hμhalf_le₂ le_rfl)).prodMk_left,
        ae_mono hμhalf_le₂ (eLpNorm_sliceBochnerFourier_eq (hf_meas.sub hg_meas₂)
          ((hf_mem.and hg_mem₂).mono fun _ ⟨h1, h2⟩ ↦ h1.sub h2)),
        Measure.ae_ae_of_ae_prod (ae_mono (Measure.prod_mono hμhalf_le₂ le_rfl)
          (sliceBochnerFourier_sub hf_meas hf_mem hg_meas₂ hg_mem₂)),
        ae_mono hμhalf_le₂ (sliceBochnerFourier_ae_eq_bochnerFourier hf_meas hf_mem),
        hFg_zero] with s hs hfg_s hF_s hpl_s hsub_s hf_s hg_s
      rw [lintegral_enorm_sq_eq_eLpNorm_sq' hfg_s, hpl_s.symm,
        ← lintegral_enorm_sq_eq_eLpNorm_sq' hF_s]
      calc ENNReal.ofReal (δ / 2) = ENNReal.ofReal (1 / 2 : ℝ) ^ 2 * volume (Ioo (-δ) δ) := by
            rw [Real.volume_Ioo, show δ - (-δ) = 2 * δ by ring,
              ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
        _ = ∫⁻ _ in Ioo (-δ) δ, ENNReal.ofReal (1 / 2 : ℝ) ^ 2 ∂volume :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ ξ in Ioo (-δ) δ, ‖sliceBochnerFourier μ₂ (f - g) (s, ξ)‖ₑ ^ 2 ∂volume := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono Measure.restrict_le_self
              hsub_s, ae_mono Measure.restrict_le_self (hf_s (hf_int_s s)), hg_s] with
              ξ hξ hsub_ξ hf_ξ hg_ξ
            rw [hsub_ξ, Pi.sub_apply, hf_ξ, hg_ξ, sub_zero, hf_slice s hs, ← ofReal_norm]
            exact pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal (hδ_bound ξ hξ)) 2
        _ ≤ ∫⁻ ξ : ℝ, ‖sliceBochnerFourier μ₂ (f - g) (s, ξ)‖ₑ ^ 2 ∂volume :=
            setLIntegral_le_lintegral _ _
    have hlow_int : ENNReal.ofReal (δ / 8) ≤
        ∫⁻ s in Ioo (1 / 4 : ℝ) (1 / 2), ∫⁻ x : ℝ, ‖(f - g) (s, x)‖ₑ ^ 2 ∂volume ∂volume := calc
      ENNReal.ofReal (δ / 8) = ENNReal.ofReal (δ / 2) * volume (Ioo (1 / 4 : ℝ) (1 / 2)) := by
            rw [Real.volume_Ioo, show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num,
              ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        _ = ∫⁻ _ in Ioo (1 / 4 : ℝ) (1 / 2), ENNReal.ofReal (δ / 2) ∂volume :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ s in Ioo (1 / 4 : ℝ) (1 / 2), ∫⁻ x : ℝ, ‖(f - g) (s, x)‖ₑ ^ 2 ∂volume ∂volume :=
            lintegral_mono_ae hlow_s
    refine hlow_int.trans
      (le_trans (lintegral_mono_set (Ioo_subset_Ioo (by norm_num) (by norm_num)))
        (le_of_eq (lintegral_congr fun s ↦ ?_)))
    rw [show max (w s) 0 = 1 by simp [w], ENNReal.ofReal_one, one_mul]
  have hlt_sq : weightedMixedELpNorm 2 2 μ₁ (fun p : ℝ × ℝ ↦ w p.1) (f - g) ^ 2 <
      ENNReal.ofReal (δ / 8) := by
    have hr := ENNReal.rpow_lt_rpow hlt zero_lt_two
    rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)] at hr
  exact not_lt_of_ge hlow_sq hlt_sq

end DenseCorErratum

end Papers.arxiv_2608_19717
