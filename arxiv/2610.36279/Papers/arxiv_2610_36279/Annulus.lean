module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Kewarth, "Boundary and Interior of
   Root Sets of Power Series", arXiv:2610.36279v1, https://arxiv.org/abs/2610.36279v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36279.Preliminaries

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Annulus Containment in the Root Set and Boundary Modulus Bound

This module formalizes the annulus containment lemma of Solomyak (1998) (`\label{annuluslemma}` in
Section 2 of `Interiorpts.tex`) and its immediate corollary for the relative boundary
$\partial \mathcal{M}_M$ (Remark following Lemma 2.2 in Section 2 of `Interiorpts.tex`):
1. `mem_rootSet_of_inv_sqrt_le_norm`: for every integer $M \ge 1$, the root set $\mathcal{M}_M$
   contains the half-open annulus
   $\{ \lambda \in \mathbb{C} \mid (M + 1)^{-1/2} \le \|\lambda\| < 1 \}$.
2. `norm_le_inv_sqrt_of_mem_boundaryM`: every parameter $\lambda \in \partial \mathcal{M}_M$
   satisfies $\|\lambda\| \le (M + 1)^{-1/2}$.

## Main declarations

- `mem_rootSet_of_inv_sqrt_le_norm`: annulus containment
  $\{ \lambda \in \mathbb{C} \mid (M + 1)^{-1/2} \le \|\lambda\| < 1 \} \subseteq \mathcal{M}_M$.
- `norm_le_inv_sqrt_of_mem_boundaryM`: upper modulus bound $\|\lambda\| \le (M + 1)^{-1/2}$ on
  $\partial \mathcal{M}_M$.

## Source correspondence

- `Interiorpts.tex` (Section 2, Lemma 2.1 `\label{annuluslemma}`):
  `mem_rootSet_of_inv_sqrt_le_norm`.
- `Interiorpts.tex` (Section 2, Remark after Lemma 2.2):
  `norm_le_inv_sqrt_of_mem_boundaryM`.
-/

public section

namespace Papers.arxiv_2610_36279

section RadialClosednessAndBoundary

open Filter Metric Set
open scoped Topology

private lemma inv_sqrt_succ_pos (M : ℕ) : 0 < 1 / Real.sqrt ((M : ℝ) + 1) := by positivity

private lemma inv_sqrt_succ_lt_one {M : ℕ} (hM : 1 ≤ M) :
    1 / Real.sqrt ((M : ℝ) + 1) < 1 := by
  have h1 : (1 : ℝ) < Real.sqrt ((M : ℝ) + 1) := by
    conv_lhs => rw [← Real.sqrt_one]
    refine Real.sqrt_lt_sqrt zero_le_one ?_
    have hM' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  exact (div_lt_one (by positivity)).mpr h1

private lemma mem_rootSet_of_forall_lt {M : ℕ}
    (hlt : ∀ z : ℂ, 1 / Real.sqrt ((M : ℝ) + 1) < ‖z‖ → ‖z‖ < 1 → z ∈ rootSet M)
    {lam : ℂ} (hlo : 1 / Real.sqrt ((M : ℝ) + 1) ≤ ‖lam‖) (hhi : ‖lam‖ < 1) :
    lam ∈ rootSet M := by
  rcases lt_or_eq_of_le hlo with hstrict | heq
  · exact hlt lam hstrict hhi
  · set r : ℝ := ‖lam‖
    have hr_pos : 0 < r := by rw [← heq]; exact inv_sqrt_succ_pos M
    let rad : ℕ → ℝ := fun n ↦ r + (1 - r) / ((n : ℝ) + 2)
    let seq : ℕ → ℂ := fun n ↦ ((rad n / r : ℝ) : ℂ) * lam
    have hrad_gt : ∀ n : ℕ, r < rad n := fun n ↦ by
      dsimp [rad]; have : 0 < (1 - r) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
      linarith
    have hrad_lt : ∀ n : ℕ, rad n < 1 := fun n ↦ by
      dsimp [rad]
      have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have : (1 - r) / ((n : ℝ) + 2) < 1 - r := div_lt_self (by linarith) hn
      linarith
    have hseq_norm : ∀ n : ℕ, ‖seq n‖ = rad n := fun n ↦ by
      have hrad_nonneg : 0 ≤ rad n := (hr_pos.trans (hrad_gt n)).le
      dsimp [seq]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hrad_nonneg hr_pos.le), div_mul_cancel₀ _ hr_pos.ne']
    have hseq_mem : ∀ n : ℕ, seq n ∈ rootSet M := fun n ↦
      hlt (seq n) (by rw [hseq_norm, heq]; exact hrad_gt n) (by rw [hseq_norm]; exact hrad_lt n)
    have hrad_tend : Tendsto rad atTop (𝓝 r) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (1 - r) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [rad] using tendsto_const_nhds.add hdiv
    have hseq_tend : Tendsto seq atTop (𝓝 lam) := by
      have hscale : Tendsto (fun n : ℕ ↦ ((rad n / r : ℝ) : ℂ)) atTop (𝓝 ((r / r : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp (hrad_tend.div_const r)
      simpa [seq, div_self hr_pos.ne'] using hscale.mul_const lam
    let D := Metric.ball (0 : ℂ) 1
    let u : ℕ → D := fun n ↦
      ⟨seq n, by rw [Metric.mem_ball, dist_zero_right, hseq_norm]; exact hrad_lt n⟩
    let y : D := ⟨lam, by rw [Metric.mem_ball, dist_zero_right]; exact hhi⟩
    have hy_tend : Tendsto u atTop (𝓝 y) := tendsto_subtype_rng.mpr hseq_tend
    exact (isClosed_preimage_rootSet M).isSeqClosed hseq_mem hy_tend

private lemma norm_le_inv_sqrt_of_annulus {M : ℕ}
    (hann : ∀ z : ℂ, 1 / Real.sqrt ((M : ℝ) + 1) ≤ ‖z‖ → ‖z‖ < 1 → z ∈ rootSet M)
    {lam : ℂ} (hlam : lam ∈ boundaryM M) :
    ‖lam‖ ≤ 1 / Real.sqrt ((M : ℝ) + 1) := by
  by_contra! hgt
  have hball : ‖lam‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using boundaryM_subset_ball M hlam
  let U : Set ℂ := {z : ℂ | 1 / Real.sqrt ((M : ℝ) + 1) < ‖z‖ ∧ ‖z‖ < 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hU_sub : U ⊆ rootSet M := fun z hz ↦ hann z hz.1.le hz.2
  exact (mem_boundaryM_iff.mp hlam).2 (interior_maximal hU_sub hU_open ⟨hgt, hball⟩)

end RadialClosednessAndBoundary

section WordSumsAndDisjointCylinders

open MeasureTheory Metric Set
open scoped ENNReal

private noncomputable def wordSum (lam : ℂ) (n : ℕ) {M : ℕ}
    (w : Fin n → Fin (M + 1)) : ℂ :=
  ∑ j : Fin n, ((w j : ℕ) : ℂ) * lam ^ (j : ℕ)

private noncomputable def wordMap (lam : ℂ) (n : ℕ) {M : ℕ}
    (w : Fin n → Fin (M + 1)) (z : ℂ) : ℂ :=
  lam ^ n * z + wordSum lam n w

private lemma wordSum_zero (lam : ℂ) {M : ℕ} (w : Fin 0 → Fin (M + 1)) :
    wordSum lam 0 w = 0 := by simp [wordSum]

private lemma wordMap_zero (lam : ℂ) {M : ℕ} (w : Fin 0 → Fin (M + 1)) (z : ℂ) :
    wordMap lam 0 w z = z := by simp [wordMap, wordSum_zero]

private lemma wordMap_succ (lam : ℂ) (n : ℕ) {M : ℕ}
    (w : Fin (n + 1) → Fin (M + 1)) (z : ℂ) :
    wordMap lam (n + 1) w z =
      ifsMap lam (w 0) (wordMap lam n (fun j : Fin n ↦ w j.succ) z) := by
  simp only [wordMap, wordSum, ifsMap_apply, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one,
    Fin.val_succ]
  have hsum : ∑ i : Fin n, lam * (((w i.succ : ℕ) : ℂ) * lam ^ (i : ℕ)) =
      ∑ i : Fin n, ((w i.succ : ℕ) : ℂ) * lam ^ ((i : ℕ) + 1) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']; ring
  calc lam ^ (n + 1) * z + (((w 0 : ℕ) : ℂ) +
        ∑ i : Fin n, ((w i.succ : ℕ) : ℂ) * lam ^ ((i : ℕ) + 1))
      = lam * (lam ^ n * z) +
          ∑ i : Fin n, lam * (((w i.succ : ℕ) : ℂ) * lam ^ (i : ℕ)) + ((w 0 : ℕ) : ℂ) := by
        rw [hsum, pow_succ']; ring
    _ = lam * (lam ^ n * z + ∑ i : Fin n, ((w i.succ : ℕ) : ℂ) * lam ^ (i : ℕ)) +
          ((w 0 : ℕ) : ℂ) := by rw [← Finset.mul_sum]; ring

private lemma wordMap_image_subset_attractorSet {M : ℕ} {lam : ℂ} (hlam : ‖lam‖ < 1) :
    ∀ (n : ℕ) (w : Fin n → Fin (M + 1)),
      wordMap lam n w '' attractorSet M lam ⊆ attractorSet M lam := by
  intro n
  induction n with
  | zero => intro w z hz; simpa [wordMap_zero] using hz
  | succ k ih =>
      intro w z hz
      rw [show wordMap lam (k + 1) w =
          ifsMap lam (w 0) ∘ wordMap lam k (fun j : Fin k ↦ w j.succ) from
        funext (wordMap_succ lam k w), Set.image_comp] at hz
      have h1 : wordMap lam k (fun j : Fin k ↦ w j.succ) '' attractorSet M lam ⊆
          attractorSet M lam := ih _
      have h2 : ifsMap lam (w 0) '' attractorSet M lam ⊆ attractorSet M lam := by
        calc ifsMap lam (w 0) '' attractorSet M lam
            ⊆ ⋃ s : Fin (M + 1), ifsMap lam s '' attractorSet M lam :=
              Set.subset_iUnion (fun s : Fin (M + 1) ↦ ifsMap lam s '' attractorSet M lam) (w 0)
          _ = attractorSet M lam := attractorSet_eq_iUnion hlam
      exact h2 (Set.image_mono h1 hz)

private lemma volume_wordMap_image (lam : ℂ) (n : ℕ) {M : ℕ}
    (w : Fin n → Fin (M + 1)) (S : Set ℂ) :
    MeasureTheory.volume (wordMap lam n w '' S) =
      ENNReal.ofReal (‖lam‖ ^ (2 * n)) * MeasureTheory.volume S := by
  rw [show wordMap lam n w = fun z ↦ lam ^ n * z + wordSum lam n w from rfl,
    volume_smul_compl_add, norm_pow, ← pow_mul, mul_comm n 2]

private lemma wordMap_thickening_subset {M : ℕ} {lam : ℂ} (hlam : ‖lam‖ ≤ 1)
    (n : ℕ) (w : Fin n → Fin (M + 1)) (ε : ℝ) (S : Set ℂ) :
    wordMap lam n w '' Metric.thickening ε S ⊆ Metric.thickening ε (wordMap lam n w '' S) := by
  rintro _ ⟨z, hz, rfl⟩
  rw [Metric.mem_thickening_iff] at hz ⊢
  obtain ⟨a, haS, hza⟩ := hz
  refine ⟨wordMap lam n w a, Set.mem_image_of_mem _ haS, ?_⟩
  simp only [wordMap, Complex.dist_eq]
  rw [show lam ^ n * z + wordSum lam n w - (lam ^ n * a + wordSum lam n w) =
      lam ^ n * (z - a) by ring, norm_mul, norm_pow]
  have hpow : ‖lam‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg lam) hlam
  calc ‖lam‖ ^ n * ‖z - a‖ ≤ 1 * ‖z - a‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = dist z a := by rw [one_mul, Complex.dist_eq]
    _ < ε := hza

private lemma card_le_inv_norm_sq_pow_of_pairwiseDisjoint {M : ℕ} {lam : ℂ} (hlam : ‖lam‖ < 1)
    (n : ℕ) (W : Finset (Fin n → Fin (M + 1)))
    (hdisj : (W : Set (Fin n → Fin (M + 1))).PairwiseDisjoint
      fun w ↦ wordMap lam n w '' attractorSet M lam) :
    (W.card : ℝ) * ‖lam‖ ^ (2 * n) ≤ 1 := by
  rcases W.eq_empty_or_nonempty with rfl | hW_ne
  · simp
  by_cases hpow0 : lam ^ n = 0
  · have hnorm0 : ‖lam‖ ^ n = 0 := by rw [← norm_pow, hpow0, norm_zero]
    have hnorm2n : ‖lam‖ ^ (2 * n) = 0 := by rw [pow_mul', hnorm0, zero_pow two_ne_zero]
    simp [hnorm2n]
  let A : Set ℂ := attractorSet M lam
  have hA_comp : IsCompact A := isCompact_attractorSet hlam
  obtain ⟨ε, hε_pos, hε_disj⟩ : ∃ ε : ℝ, 0 < ε ∧
      (W : Set (Fin n → Fin (M + 1))).PairwiseDisjoint
        fun w ↦ Metric.thickening ε (wordMap lam n w '' A) := by
    let P := W.offDiag
    rcases P.eq_empty_or_nonempty with hP | hP
    · refine ⟨1, zero_lt_one, fun w hw w' hw' hne ↦ ?_⟩
      have : (w, w') ∈ P := Finset.mem_offDiag.mpr ⟨hw, hw', hne⟩
      rw [hP] at this; exact False.elim (Finset.notMem_empty _ this)
    · have hex : ∀ p : (Fin n → Fin (M + 1)) × (Fin n → Fin (M + 1)), p ∈ P →
          ∃ r : ℝ, 0 < r ∧ Disjoint (Metric.thickening r (wordMap lam n p.1 '' A))
            (Metric.thickening r (wordMap lam n p.2 '' A)) := fun p hp ↦ by
        obtain ⟨hw1, hw2, hne⟩ := Finset.mem_offDiag.mp hp
        have hc1 : IsCompact (wordMap lam n p.1 '' A) :=
          hA_comp.image ((continuous_const.mul continuous_id).add continuous_const)
        have hc2 : IsClosed (wordMap lam n p.2 '' A) :=
          (hA_comp.image ((continuous_const.mul continuous_id).add continuous_const)).isClosed
        exact (hdisj hw1 hw2 hne).exists_thickenings hc1 hc2
      classical
      let r : (Fin n → Fin (M + 1)) × (Fin n → Fin (M + 1)) → ℝ := fun p ↦
        if hp : p ∈ P then (hex p hp).choose else 1
      have hr_pos : ∀ p ∈ P, 0 < r p := fun p hp ↦ by
        simp only [r, hp, ↓reduceDIte]; exact (hex p hp).choose_spec.1
      have hr_disj : ∀ p ∈ P, Disjoint (Metric.thickening (r p) (wordMap lam n p.1 '' A))
          (Metric.thickening (r p) (wordMap lam n p.2 '' A)) := fun p hp ↦ by
        simp only [r, hp, ↓reduceDIte]; exact (hex p hp).choose_spec.2
      let ε : ℝ := P.inf' hP r
      refine ⟨ε, (Finset.lt_inf'_iff hP).mpr hr_pos, fun w hw w' hw' hne ↦ ?_⟩
      have hmem : (w, w') ∈ P := Finset.mem_offDiag.mpr ⟨hw, hw', hne⟩
      have hle : ε ≤ r (w, w') := Finset.inf'_le r hmem
      exact (hr_disj (w, w') hmem).mono
        (Metric.thickening_mono hle _) (Metric.thickening_mono hle _)
  let U : Set ℂ := Metric.thickening ε A
  have hU_open : IsOpen U := Metric.isOpen_thickening
  have hU_pos : 0 < MeasureTheory.volume U := hU_open.measure_pos MeasureTheory.volume
    ⟨0, Metric.self_subset_thickening hε_pos A (zero_mem_attractorSet M lam)⟩
  have hU_lt_top : MeasureTheory.volume U < ⊤ := hA_comp.isBounded.thickening.measure_lt_top
  have hsub_U : (⋃ w ∈ W, wordMap lam n w '' U) ⊆ U := Set.iUnion₂_subset fun w _ ↦
    (wordMap_thickening_subset hlam.le n w ε A).trans
      (Metric.thickening_subset_of_subset ε (wordMap_image_subset_attractorSet hlam n w))
  have hdisj_U : (W : Set (Fin n → Fin (M + 1))).PairwiseDisjoint
      fun w ↦ wordMap lam n w '' U := fun w hw w' hw' hne ↦
    (hε_disj hw hw' hne).mono
      (wordMap_thickening_subset hlam.le n w ε A) (wordMap_thickening_subset hlam.le n w' ε A)
  have hmeas_bUnion :
      MeasureTheory.volume (⋃ w ∈ W, wordMap lam n w '' U) =
        ∑ w ∈ W, MeasureTheory.volume (wordMap lam n w '' U) :=
    MeasureTheory.measure_biUnion_finset hdisj_U fun w _ ↦
      (((Homeomorph.mulLeft₀ (lam ^ n) hpow0).trans
        (Homeomorph.addRight (wordSum lam n w))).isOpenMap U hU_open).measurableSet
  have hsum_vol : ∑ w ∈ W, MeasureTheory.volume (wordMap lam n w '' U) =
      ENNReal.ofReal ((W.card : ℝ) * ‖lam‖ ^ (2 * n)) * MeasureTheory.volume U := by
    simp_rw [volume_wordMap_image lam n _ U, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    congr 1; rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hle_vol : ENNReal.ofReal ((W.card : ℝ) * ‖lam‖ ^ (2 * n)) * MeasureTheory.volume U ≤
      1 * MeasureTheory.volume U := by
    rw [one_mul, ← hsum_vol, ← hmeas_bUnion]; exact MeasureTheory.measure_mono hsub_U
  exact ENNReal.ofReal_le_one.mp
    ((ENNReal.mul_le_mul_iff_left hU_pos.ne' hU_lt_top.ne).mp hle_vol)

end WordSumsAndDisjointCylinders

section RealAnnulusContainment

open Filter Set
open scoped Topology

private lemma mem_rootSet_of_pos_real_of_inv_le {M : ℕ} (hM : 1 ≤ M) {r : ℝ}
    (hlo : 1 / ((M : ℝ) + 1) ≤ r) (hhi : r < 1) :
    (r : ℂ) ∈ rootSet M := by
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hlo
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hhi
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hMr_ge : 1 - r ≤ (M : ℝ) * r := by
    have : 1 ≤ r * ((M : ℝ) + 1) := (div_le_iff₀ (by positivity)).mp hlo
    linarith
  have h1_le_ratio : 1 ≤ (M : ℝ) * r / (1 - r) := (le_div_iff₀ h1r_pos).mpr (by linarith)
  have hinv_le_ratio : 1 / r ≤ (M : ℝ) / (1 - r) := by
    rw [div_le_div_iff₀ hr_pos h1r_pos]; linarith
  let step : ℝ × ℤ → ℝ × ℤ := fun p ↦
    let d : ℤ := min (M : ℤ) ⌊p.1⌋
    ((p.1 - (d : ℝ)) / r, d)
  let seq : ℕ → ℝ × ℤ := fun j ↦ Nat.rec (1 / r, 0) (fun _ prev ↦ step prev) j
  let rem : ℕ → ℝ := fun j ↦ (seq j).1
  let b : ℕ → ℤ := fun j ↦ (seq (j + 1)).2
  have hrem_zero : rem 0 = 1 / r := rfl
  have hb_eq : ∀ j : ℕ, b j = min (M : ℤ) ⌊rem j⌋ := fun _ ↦ rfl
  have hrem_succ : ∀ j : ℕ, rem (j + 1) = (rem j - (b j : ℝ)) / r := fun _ ↦ rfl
  have hrem_bounds : ∀ j : ℕ, 0 ≤ rem j ∧ rem j ≤ (M : ℝ) / (1 - r) := by
    intro j
    induction j with
    | zero => exact ⟨by rw [hrem_zero]; positivity, hinv_le_ratio⟩
    | succ k ih =>
        rw [hrem_succ]
        have hb_le_rem : (b k : ℝ) ≤ rem k := by
          rw [hb_eq]; exact (Int.cast_le.mpr (min_le_right _ _)).trans (Int.floor_le (rem k))
        refine ⟨div_nonneg (sub_nonneg.mpr hb_le_rem) hr_pos.le, ?_⟩
        rw [div_le_iff₀ hr_pos, show (M : ℝ) / (1 - r) * r = (M : ℝ) * r / (1 - r) by ring]
        rcases le_or_gt ⌊rem k⌋ (M : ℤ) with hfl | hfl
        · have hbk : b k = ⌊rem k⌋ := by rw [hb_eq]; exact min_eq_right hfl
          have hlt1 : rem k < (⌊rem k⌋ : ℝ) + 1 := Int.lt_floor_add_one (rem k)
          have : rem k - (b k : ℝ) < 1 := by rw [hbk]; linarith
          linarith
        · have hbk : b k = (M : ℤ) := by rw [hb_eq]; exact min_eq_left hfl.le
          rw [hbk, Int.cast_natCast]
          have : (M : ℝ) / (1 - r) - (M : ℝ) = (M : ℝ) * r / (1 - r) := by
            field_simp [h1r_pos.ne']; ring
          linarith
  have hb_mem : ∀ j : ℕ, b j ∈ digitT M := fun j ↦ by
    rw [mem_digitT_iff, hb_eq]
    refine ⟨le_min (Nat.cast_nonneg M) (Int.floor_nonneg.mpr (hrem_bounds j).1), min_le_left _ _⟩
  have htele : ∀ N : ℕ, ∑ j ∈ Finset.range N, (b j : ℝ) * r ^ j = rem 0 - r ^ N * rem N := by
    intro N
    induction N with
    | zero => simp [hrem_zero]
    | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have hstep : (b k : ℝ) = rem k - r * rem (k + 1) := by
          rw [hrem_succ, mul_div_cancel₀ _ hr_pos.ne']; ring
        rw [hstep, pow_succ']; ring
  have htend_rem : Tendsto (fun N : ℕ ↦ r ^ N * rem N) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (g := fun N : ℕ ↦ r ^ N * ((M : ℝ) / (1 - r)))
      (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hr_pos.le N) (hrem_bounds N).1)]
      exact mul_le_mul_of_nonneg_left (hrem_bounds N).2 (pow_nonneg hr_pos.le N)
    · simpa [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hhi).mul_const ((M : ℝ) / (1 - r))
  have hsum_real : ∑' j : ℕ, (b j : ℝ) * r ^ j = 1 / r := by
    refine HasSum.tsum_eq (hasSum_iff_tendsto_nat_of_nonneg
      (fun j ↦ mul_nonneg (by exact_mod_cast (mem_digitT_iff.mp (hb_mem j)).1)
        (pow_nonneg hr_pos.le j)) _ |>.mpr ?_)
    simpa [htele, hrem_zero] using tendsto_const_nhds.sub htend_rem
  have hsum_compl : evalSeries b (r : ℂ) = ((1 / r : ℝ) : ℂ) := by
    have hcast : ∑' j : ℕ, (((b j : ℝ) * r ^ j : ℝ) : ℂ) = ((1 / r : ℝ) : ℂ) := by
      rw [← Complex.ofReal_tsum, hsum_real]
    rw [evalSeries_def]; convert hcast using 2 with j; push_cast; rfl
  let p : ℕ → ℤ := fun j ↦ match j with | 0 => 1 | k + 1 => -b k
  have hp0 : p 0 = 1 := rfl
  have hp : ∀ j : ℕ, 1 ≤ j → p j ∈ coeffE M := fun j hj ↦ by
    cases j with
    | zero => omega
    | succ k => have hbk := mem_digitT_iff.mp (hb_mem k); rw [mem_coeffE_iff]; dsimp [p]; omega
  obtain ⟨Cp, hCp⟩ := exists_bound_of_one_le_mem_coeffE hp
  obtain ⟨Cb, hCb⟩ := exists_bound_of_from_mem_coeffE (N := 0) fun j _ ↦
    digitT_subset_coeffE M (hb_mem j)
  have hnorm_lt : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]; exact hhi
  have hpeval : evalSeries p (r : ℂ) = 0 := by
    rw [evalSeries_eq_add_tsum hCp hnorm_lt, hp0, Int.cast_one]
    have htail : ∑' j : ℕ, (p (j + 1) : ℂ) * (r : ℂ) ^ (j + 1) =
        -(r : ℂ) * evalSeries b (r : ℂ) := by
      rw [evalSeries_def, ← (summable_evalSeries hCb hnorm_lt).tsum_mul_left]
      exact tsum_congr fun j ↦ by simp only [p, Int.cast_neg, pow_succ']; ring
    rw [htail, hsum_compl]
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    push_cast; field_simp [hr_ne]; ring
  exact mem_rootSet_iff.mpr ⟨by rw [Metric.mem_ball, dist_zero_right]; exact hnorm_lt,
    p, hp0, hp, hpeval⟩

private lemma mem_rootSet_of_real_of_inv_sqrt_le_norm {M : ℕ} (hM : 1 ≤ M) {lam : ℂ}
    (him : lam.im = 0) (hlo : 1 / Real.sqrt ((M : ℝ) + 1) ≤ ‖lam‖) (hhi : ‖lam‖ < 1) :
    lam ∈ rootSet M := by
  have hsqrt_le : Real.sqrt ((M : ℝ) + 1) ≤ (M : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hlo' : 1 / ((M : ℝ) + 1) ≤ ‖lam‖ :=
    (one_div_le_one_div_of_le (by positivity) hsqrt_le).trans hlo
  have hlam_eq : lam = (lam.re : ℂ) := Complex.ext rfl him
  rw [hlam_eq] at hlo' hhi ⊢
  rw [Complex.norm_real, Real.norm_eq_abs] at hlo' hhi
  rcases le_or_gt 0 lam.re with hnonneg | hneg
  · rw [abs_of_nonneg hnonneg] at hlo' hhi
    exact mem_rootSet_of_pos_real_of_inv_le hM hlo' hhi
  · rw [abs_of_neg hneg] at hlo' hhi
    rw [rootSet_neg_mem, ← Complex.ofReal_neg]
    exact mem_rootSet_of_pos_real_of_inv_le hM hlo' hhi

end RealAnnulusContainment

section ComplexAnnulusAndMainTheorems

open Filter MeasureTheory Metric Set
open scoped Topology

private lemma le_of_pow_four_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 4 ≤ b ^ 4) : a ≤ b := by
  have hsq : a ^ 2 ≤ b ^ 2 := by
    by_contra! hgt
    have hpos : 0 < b ^ 2 + a ^ 2 := by nlinarith
    have h4 : b ^ 4 - a ^ 4 = (b ^ 2 - a ^ 2) * (b ^ 2 + a ^ 2) := by ring
    nlinarith
  by_contra! hgt
  have hpos : 0 < b + a := by linarith
  have h2 : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by ring
  nlinarith

private lemma abs_le_of_mul_pos {k y B : ℝ} (hk : 0 < k)
    (hlo : -(k * B) ≤ k * y) (hhi : k * y ≤ k * B) : |y| ≤ B :=
  abs_le.mpr ⟨(mul_le_mul_iff_right₀ hk).mp (by linarith),
    (mul_le_mul_iff_right₀ hk).mp hhi⟩

private lemma ceil_mem_coeffE {M : ℕ} {x : ℝ} (hlo : -(M : ℝ) ≤ x) (hhi : x ≤ (M : ℝ)) :
    ⌈x⌉ ∈ coeffE M := by
  rw [mem_coeffE_iff]
  refine ⟨Int.le_ceil_iff.mpr ?_, Int.ceil_le.mpr hhi⟩
  rw [Int.cast_neg, Int.cast_natCast]; linarith

private lemma floor_mem_coeffE {M : ℕ} {x : ℝ} (hlo : -(M : ℝ) ≤ x) (hhi : x ≤ (M : ℝ)) :
    ⌊x⌋ ∈ coeffE M := by
  rw [mem_coeffE_iff]
  refine ⟨Int.le_floor.mpr ?_, Int.floor_le_iff.mpr ?_⟩
  · rw [Int.cast_neg, Int.cast_natCast]; exact hlo
  · rw [Int.cast_natCast]; linarith

private lemma mem_rootSet_one_of_inv_sqrt_lt {lam : ℂ}
    (hlo : 1 / Real.sqrt 2 < ‖lam‖) (hhi : ‖lam‖ < 1) :
    lam ∈ rootSet 1 := by
  by_contra hnot
  let A : Set ℂ := attractorSet 1 lam
  have hdisj :
      ((Finset.univ : Finset (Fin 1 → Fin 2)) : Set (Fin 1 → Fin 2)).PairwiseDisjoint
        fun w ↦ wordMap lam 1 w '' A := by
    intro u _ v _ huv
    have hneq : u 0 ≠ v 0 := fun h ↦ huv (funext fun i ↦ by fin_cases i; exact h)
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    rintro _ ⟨x, hxA, hux⟩ ⟨y, hyA, hvy⟩
    simp only [wordMap, wordSum, Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one,
      pow_one] at hux hvy
    let d : ℤ := ((u 0 : ℕ) : ℤ) - ((v 0 : ℕ) : ℤ)
    have hduv : d = 1 ∨ d = -1 := by
      have hu : (u 0 : ℕ) < 2 := (u 0).isLt
      have hv : (v 0 : ℕ) < 2 := (v 0).isLt
      have hval : (u 0 : ℕ) ≠ (v 0 : ℕ) := fun h ↦ hneq (Fin.ext h)
      dsimp [d]; omega
    obtain ⟨q, hq, hqval⟩ := (mem_differenceSet_iff_evalSeries hhi).mp
      (mem_differenceSet_iff.mpr ⟨x, hxA, y, hyA, rfl⟩)
    let p : ℕ → ℤ := fun j ↦ match j with | 0 => 1 | k + 1 => d * q k
    have hp0 : p 0 = 1 := rfl
    have hp : ∀ j, 1 ≤ j → p j ∈ coeffE 1 := fun j hj ↦ by
      cases j with
      | zero => omega
      | succ k =>
          have hqk := mem_coeffE_iff.mp (hq k)
          norm_num at hqk
          rw [mem_coeffE_iff]; dsimp [p]
          rcases hduv with hd | hd <;> rw [hd] <;> omega
    have hpeval : evalSeries p lam = 0 := by
      obtain ⟨Cp, hCp⟩ := exists_bound_of_one_le_mem_coeffE hp
      rw [evalSeries_eq_add_tsum hCp hhi]
      have htsum : ∑' j : ℕ, (p (j + 1) : ℂ) * lam ^ (j + 1) =
          (d : ℂ) * (lam * evalSeries q lam) := by
        rw [evalSeries_def, ← tsum_mul_left, ← tsum_mul_left]
        refine tsum_congr fun j ↦ ?_
        simp only [p, Int.cast_mul, pow_succ']; ring
      have hlam_diff : lam * (x - y) = -((d : ℂ)) := by
        have h1 : (d : ℂ) = ((u 0 : ℕ) : ℂ) - ((v 0 : ℕ) : ℂ) := by
          dsimp [d]; push_cast; rfl
        linear_combination h1 + hux - hvy
      have hd2 : (d : ℂ) * -((d : ℂ)) = -1 := by
        rcases hduv with hd | hd <;> simp [hd]
      rw [htsum, hqval, hlam_diff, hp0, Int.cast_one, hd2]
      ring
    have hball : lam ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]; exact hhi
    exact hnot (mem_rootSet_iff.mpr ⟨hball, p, hp0, hp, hpeval⟩)
  have hcard := card_le_inv_norm_sq_pow_of_pairwiseDisjoint hhi 1 Finset.univ hdisj
  have hcard_val : (Finset.univ : Finset (Fin 1 → Fin 2)).card = 2 := by simp
  rw [hcard_val, mul_one] at hcard
  have h1 : 1 < ‖lam‖ * Real.sqrt 2 := (div_lt_iff₀ (by positivity)).mp hlo
  have hsq : 1 < 2 * ‖lam‖ ^ 2 := by
    have hs := mul_self_lt_mul_self zero_le_one h1
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num at hcard; linarith

private lemma mem_rootSet_of_no_nonzero_coeff_root {M : ℕ} {lam : ℂ}
    (hlo : 1 / Real.sqrt ((M : ℝ) + 1) < ‖lam‖) (hhi : ‖lam‖ < 1)
    (hno : ∀ p : ℕ → ℤ, p 0 ≠ 0 → (∀ j, 1 ≤ j → p j ∈ coeffE M) → evalSeries p lam ≠ 0) :
    lam ∈ rootSet M := by
  by_contra hnot
  let A : Set ℂ := attractorSet M lam
  have hdisj :
      ((Finset.univ : Finset (Fin 1 → Fin (M + 1))) : Set (Fin 1 → Fin (M + 1))).PairwiseDisjoint
        fun w ↦ wordMap lam 1 w '' A := by
    intro u _ v _ huv
    have hneq : u 0 ≠ v 0 := fun h ↦ huv (funext fun i ↦ by fin_cases i; exact h)
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    rintro _ ⟨x, hxA, hux⟩ ⟨y, hyA, hvy⟩
    simp only [wordMap, wordSum, Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one,
      pow_one] at hux hvy
    let d : ℤ := ((u 0 : ℕ) : ℤ) - ((v 0 : ℕ) : ℤ)
    have hd_ne : d ≠ 0 := by
      have hval : (u 0 : ℕ) ≠ (v 0 : ℕ) := fun h ↦ hneq (Fin.ext h)
      omega
    obtain ⟨q, hq, hqval⟩ := (mem_differenceSet_iff_evalSeries hhi).mp
      (mem_differenceSet_iff.mpr ⟨x, hxA, y, hyA, rfl⟩)
    let p : ℕ → ℤ := fun j ↦ match j with | 0 => d | k + 1 => q k
    have hp : ∀ j, 1 ≤ j → p j ∈ coeffE M := fun j hj ↦ by
      cases j with
      | zero => omega
      | succ k => exact hq k
    have hpeval : evalSeries p lam = 0 := by
      obtain ⟨Cp, hCp⟩ := exists_bound_of_one_le_mem_coeffE hp
      rw [evalSeries_eq_add_tsum hCp hhi]
      have htsum : ∑' j : ℕ, (p (j + 1) : ℂ) * lam ^ (j + 1) = lam * evalSeries q lam := by
        rw [evalSeries_def, ← tsum_mul_left]
        refine tsum_congr fun j ↦ ?_
        simp only [p, pow_succ']; ring
      have hd_cast : (d : ℂ) = ((u 0 : ℕ) : ℂ) - ((v 0 : ℕ) : ℂ) := by
        dsimp [d]; push_cast; rfl
      rw [htsum, hqval]
      dsimp [p]
      linear_combination hd_cast + hux - hvy
    exact hno p hd_ne hp hpeval
  have hcard := card_le_inv_norm_sq_pow_of_pairwiseDisjoint hhi 1 Finset.univ hdisj
  have hcard_val : (Finset.univ : Finset (Fin 1 → Fin (M + 1))).card = M + 1 := by simp
  rw [hcard_val, mul_one, Nat.cast_add, Nat.cast_one] at hcard
  have h1 : 1 < ‖lam‖ * Real.sqrt ((M : ℝ) + 1) := (div_lt_iff₀ (by positivity)).mp hlo
  have hs := mul_self_lt_mul_self zero_le_one h1
  nlinarith [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (M : ℝ) + 1)]

private lemma mem_rootSet_of_jensen_threshold {M : ℕ} {lam : ℂ}
    (him : lam.im ≠ 0) (hlo : 1 / Real.sqrt ((M : ℝ) + 1) < ‖lam‖) (hhi : ‖lam‖ < 1)
    {R : ℝ} (hR_gt : ‖lam‖ < R) (hR_lt : R < 1)
    (hgap : 1 + (M : ℝ) ^ 2 * R ^ 2 / (4 * (1 - R ^ 2)) < (R / ‖lam‖) ^ 4) :
    lam ∈ rootSet M := by
  by_contra hnot
  have hlam0 : lam ≠ 0 := fun h0 ↦ him (by simp [h0])
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam0
  have hR_le : 1 ≤ R / ‖lam‖ := (one_le_div hlam_pos).mpr hR_gt.le
  refine hnot (mem_rootSet_of_no_nonzero_coeff_root hlo hhi ?_)
  intro p hp0 hp heval
  by_cases hp0_one : |p 0| = 1
  · have hball : lam ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]; exact hhi
    rcases eq_or_eq_neg_of_abs_eq hp0_one with hp0_eq | hp0_eq
    · exact hnot (mem_rootSet_iff.mpr ⟨hball, p, hp0_eq, hp, heval⟩)
    · let q : ℕ → ℤ := fun j ↦ -p j
      have hq0 : q 0 = 1 := by dsimp [q]; omega
      have hq : ∀ j, 1 ≤ j → q j ∈ coeffE M := fun j hj ↦ neg_mem_coeffE (hp j hj)
      have hqeval : evalSeries q lam = 0 := by
        rw [evalSeries_def]
        have hneg : ∑' j : ℕ, (q j : ℂ) * lam ^ j = -evalSeries p lam := by
          rw [evalSeries_def, ← tsum_neg]
          refine tsum_congr fun j ↦ ?_; simp only [q, Int.cast_neg]; ring
        rw [hneg, heval, neg_zero]
      exact hnot (mem_rootSet_iff.mpr ⟨hball, q, hq0, hq, hqeval⟩)
  · have hp0_ge2 : (2 : ℤ) ≤ |p 0| := by
      rcases le_or_gt 0 (p 0) with h | h <;>
        [rw [abs_of_nonneg h] at hp0_one ⊢; rw [abs_of_neg h] at hp0_one ⊢] <;> omega
    have hp0_sq_ge4 : (4 : ℝ) ≤ (p 0 : ℝ) ^ 2 := by
      have h1 : (2 : ℝ) ≤ |(p 0 : ℝ)| := by exact_mod_cast hp0_ge2
      nlinarith [sq_abs (p 0 : ℝ)]
    have hord_pos : 1 ≤ analyticOrderNatAt (evalSeries p) lam := by
      obtain ⟨Cp, hCp⟩ := exists_bound_of_one_le_mem_coeffE hp
      have hball : lam ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right]; exact hhi
      have hf_an : AnalyticAt ℂ (evalSeries p) lam := analyticOnNhd_evalSeries hCp lam hball
      have hf0 : evalSeries p 0 ≠ 0 := by
        rw [evalSeries_zero]; exact Int.cast_ne_zero.mpr hp0
      have hord0_eq : analyticOrderAt (evalSeries p) 0 = 0 :=
        ((analyticOnNhd_evalSeries hCp) 0
          (Metric.mem_ball_self zero_lt_one)).analyticOrderAt_eq_zero.mpr hf0
      have hne_top : analyticOrderAt (evalSeries p) lam ≠ ⊤ :=
        (analyticOnNhd_evalSeries hCp).analyticOrderAt_ne_top_of_isPreconnected
          (convex_ball 0 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hball
          (by simp [hord0_eq])
      by_contra! hord0
      have hord_eq0 : analyticOrderAt (evalSeries p) lam = 0 := by
        rw [← Nat.cast_analyticOrderNatAt hne_top]
        exact congrArg Nat.cast (by omega : analyticOrderNatAt (evalSeries p) lam = 0)
      exact (hf_an.analyticOrderAt_eq_zero.mp hord_eq0) heval
    have hjb := jensen_parseval_evalSeries_bound hp0 hp hlam0 him hR_gt hR_lt
    have hpow_le : (R / ‖lam‖) ^ 4 ≤ (R / ‖lam‖) ^ (4 * analyticOrderNatAt (evalSeries p) lam) :=
      pow_le_pow_right₀ hR_le (by omega)
    have hrhs_le : 1 + (M : ℝ) ^ 2 * R ^ 2 / ((p 0 : ℝ) ^ 2 * (1 - R ^ 2)) ≤
        1 + (M : ℝ) ^ 2 * R ^ 2 / (4 * (1 - R ^ 2)) := by
      have h1R : 0 < 1 - R ^ 2 := by nlinarith
      gcongr
    linarith

private lemma mem_rootSet_of_jensen_sqrt_rat {M : ℕ} {lam : ℂ}
    (him : lam.im ≠ 0) (hlo : 1 / Real.sqrt ((M : ℝ) + 1) < ‖lam‖) (hhi : ‖lam‖ < 1)
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hlam_sq : ‖lam‖ ^ 2 < q)
    (hgap : 1 + (M : ℝ) ^ 2 * q / (4 * (1 - q)) < q ^ 2 / ‖lam‖ ^ 4) :
    lam ∈ rootSet M := by
  let R : ℝ := Real.sqrt q
  have hR2 : R ^ 2 = q := Real.sq_sqrt hq0.le
  have hR_lt1 : R < 1 := by simpa [R] using Real.sqrt_lt_sqrt hq0.le hq1
  have hR_gt : ‖lam‖ < R := by
    have hsq_lt : ‖lam‖ ^ 2 < R ^ 2 := by linarith
    nlinarith [Real.sqrt_pos.mpr hq0]
  refine mem_rootSet_of_jensen_threshold him hlo hhi hR_gt hR_lt1 ?_
  rw [div_pow, show (R ^ 4 : ℝ) = (R ^ 2) ^ 2 by ring, hR2]
  exact hgap

private noncomputable def basisPt (lam : ℂ) (x w : ℝ) : ℂ :=
  (x : ℂ) + ((w / ‖lam‖ : ℝ) : ℂ) * lam

private lemma char_poly_lam (lam : ℂ) :
    lam ^ 2 - ((2 * lam.re : ℝ) : ℂ) * lam + ((‖lam‖ ^ 2 : ℝ) : ℂ) = 0 := by
  have hnorm : ‖lam‖ ^ 2 = lam.re * lam.re + lam.im * lam.im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  apply Complex.ext
  · simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re]; linarith
  · simp only [sq, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im]; ring

private lemma basisPt_sub_div (lam : ℂ) (hlam0 : lam ≠ 0) (x w : ℝ) (p : ℤ) :
    let r := ‖lam‖
    let c := lam.re / r
    let d := x - (p : ℝ)
    (basisPt lam x w - (p : ℂ)) / lam =
      basisPt lam ((w + 2 * c * d) / r) (-d / r) := by
  intro r c d
  apply mul_left_cancel₀ hlam0
  rw [mul_div_cancel₀ _ hlam0]
  have hr_pos : 0 < r := norm_pos_iff.mpr hlam0
  have h1 : w / r - (w + 2 * c * d) / r = -((d / r ^ 2) * (2 * lam.re)) := by
    dsimp [c]; field_simp [hr_pos.ne']; ring
  have h2 : (-d / r) / r = -(d / r ^ 2) := by field_simp [hr_pos.ne']
  have h3 : x - (p : ℝ) = (d / r ^ 2) * r ^ 2 := by dsimp [d]; field_simp [hr_pos.ne']
  have hchar : lam ^ 2 - ((2 * lam.re : ℝ) : ℂ) * lam + ((r ^ 2 : ℝ) : ℂ) = 0 := char_poly_lam lam
  apply sub_eq_zero.mp
  simp only [basisPt]
  have hdiff : (((w / r : ℝ) : ℂ)) * lam - (((w + 2 * c * d) / r : ℝ) : ℂ) * lam =
      -((((d / r ^ 2 : ℝ) : ℂ)) * (((2 * lam.re : ℝ) : ℂ) * lam)) := by
    rw [← sub_mul, ← Complex.ofReal_sub, h1, Complex.ofReal_neg, Complex.ofReal_mul]; ring
  have hquad : ((((-d / r) / r : ℝ) : ℂ)) * (lam * lam) =
      -((((d / r ^ 2 : ℝ) : ℂ)) * lam ^ 2) := by rw [h2, Complex.ofReal_neg, sq]; ring
  have hconst : ((x : ℂ) - (p : ℂ)) = (((d / r ^ 2 : ℝ) : ℂ)) * ((r ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_sub, h3, Complex.ofReal_mul]
  calc ((x : ℂ) + (((w / r : ℝ) : ℂ)) * lam - (p : ℂ)) -
        lam * ((((w + 2 * c * d) / r : ℝ) : ℂ) + ((((-d / r) / r : ℝ) : ℂ)) * lam)
      = ((x : ℂ) - (p : ℂ)) +
          ((((w / r : ℝ) : ℂ)) * lam - (((w + 2 * c * d) / r : ℝ) : ℂ) * lam) -
          ((((-d / r) / r : ℝ) : ℂ)) * (lam * lam) := by ring
    _ = (((d / r ^ 2 : ℝ) : ℂ)) *
          (lam ^ 2 - ((2 * lam.re : ℝ) : ℂ) * lam + ((r ^ 2 : ℝ) : ℂ)) := by
        rw [hconst, hdiff, hquad]; ring
    _ = 0 := by rw [hchar, mul_zero]

private lemma basisPt_one_div (lam : ℂ) (hlam0 : lam ≠ 0) :
    basisPt lam (2 * (lam.re / ‖lam‖) / ‖lam‖) (-1 / ‖lam‖) = 1 / lam := by
  have h := (basisPt_sub_div lam hlam0 0 0 (-1)).symm
  have h0 : basisPt lam 0 0 = 0 := by simp [basisPt]
  have hr : 0 - ((-1 : ℤ) : ℝ) = 1 := by norm_num
  simpa [h0, hr] using h

private lemma mem_rootSet_of_orbit_seq {M : ℕ} {lam : ℂ} (hhi : ‖lam‖ < 1) (hlam0 : lam ≠ 0)
    (X W : ℝ) (q : ℕ → ℤ) (hq : ∀ j, 1 ≤ j → q j ∈ coeffE M)
    (x w : ℕ → ℝ) (hxw1 : basisPt lam (x 1) (w 1) = 1 / lam)
    (hstep : ∀ n : ℕ, 1 ≤ n →
      basisPt lam (x (n + 1)) (w (n + 1)) = (basisPt lam (x n) (w n) - (q n : ℂ)) / lam)
    (hbnd : ∀ n : ℕ, 1 ≤ n → |x n| ≤ X ∧ |w n| ≤ W) :
    lam ∈ rootSet M := by
  let p : ℕ → ℤ := fun j ↦ match j with | 0 => 1 | k + 1 => -q (k + 1)
  have hp0 : p 0 = 1 := rfl
  have hp : ∀ j, 1 ≤ j → p j ∈ coeffE M := fun j hj ↦ by
    cases j with | zero => omega | succ k => exact neg_mem_coeffE (hq (k + 1) (by omega))
  obtain ⟨Cp, hCp⟩ := exists_bound_of_one_le_mem_coeffE hp
  have hrem : ∀ N : ℕ,
      (1 : ℂ) + ∑ j ∈ Finset.range N, (p (j + 1) : ℂ) * lam ^ (j + 1) =
        lam ^ (N + 1) * basisPt lam (x (N + 1)) (w (N + 1)) := by
    intro N; induction N with
    | zero => simp [hxw1, mul_inv_cancel₀ hlam0]
    | succ k ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ih]
        have hstep_k : lam * basisPt lam (x (k + 2)) (w (k + 2)) =
            basisPt lam (x (k + 1)) (w (k + 1)) - (q (k + 1) : ℂ) := by
          rw [hstep (k + 1) (by omega), mul_div_cancel₀ _ hlam0]
        have hpk : (p (k + 1) : ℂ) = -((q (k + 1) : ℤ) : ℂ) := by simp [p]
        rw [show lam ^ (k + 2) * basisPt lam (x (k + 2)) (w (k + 2)) =
          lam ^ (k + 1) * (lam * basisPt lam (x (k + 2)) (w (k + 2))) by rw [pow_succ']; ring,
          hstep_k, hpk]; ring
  have hnorm_bnd : ∀ n : ℕ, 1 ≤ n → ‖basisPt lam (x n) (w n)‖ ≤ X + W := fun n hn ↦ by
    have hb := hbnd n hn
    have hr_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam0
    calc ‖basisPt lam (x n) (w n)‖
        ≤ ‖(x n : ℂ)‖ + ‖((w n / ‖lam‖ : ℝ) : ℂ) * lam‖ := norm_add_le _ _
      _ = |x n| + |w n| := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_div, abs_of_pos hr_pos, div_mul_cancel₀ _ hr_pos.ne']
      _ ≤ X + W := add_le_add hb.1 hb.2
  have htend_rem : Tendsto (fun N : ℕ ↦ lam ^ (N + 1) * basisPt lam (x (N + 1)) (w (N + 1)))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (g := fun N : ℕ ↦ ‖lam‖ ^ (N + 1) * (X + W))
      (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
    · rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (hnorm_bnd (N + 1) (by omega)) (pow_nonneg (norm_nonneg _) _)
    · simpa [zero_mul] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hhi).comp
          (tendsto_add_atTop_nat 1)).mul_const (X + W)
  have htail_lim :
      Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (p (j + 1) : ℂ) * lam ^ (j + 1))
        atTop (𝓝 (-1 : ℂ)) := by
    rw [show (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (p (j + 1) : ℂ) * lam ^ (j + 1)) =
      fun N : ℕ ↦ lam ^ (N + 1) * basisPt lam (x (N + 1)) (w (N + 1)) - 1 from
      funext fun N ↦ by linear_combination hrem N]
    simpa using htend_rem.sub tendsto_const_nhds
  have htail_eq : ∑' j : ℕ, (p (j + 1) : ℂ) * lam ^ (j + 1) = -1 :=
    tendsto_nhds_unique
      ((summable_nat_add_iff 1).mpr (summable_evalSeries hCp hhi)).hasSum.tendsto_sum_nat
      htail_lim
  have heval : evalSeries p lam = 0 := by
    rw [evalSeries_eq_add_tsum hCp hhi, htail_eq, hp0, Int.cast_one]; ring
  exact mem_rootSet_iff.mpr ⟨by rw [Metric.mem_ball, dist_zero_right]; exact hhi, p, hp0, hp, heval⟩

private lemma mem_rootSet_of_inv_set_orbit {M : ℕ} {lam : ℂ} (hhi : ‖lam‖ < 1) (hlam0 : lam ≠ 0)
    (X W : ℝ) (S : ℝ → ℝ → Prop)
    (hS_bnd : ∀ x w, S x w → |x| ≤ X ∧ |w| ≤ W)
    (hS_step : ∀ x w, S x w → ∃ p : ℤ, p ∈ coeffE M ∧
      S ((w + 2 * (lam.re / ‖lam‖) * (x - (p : ℝ))) / ‖lam‖) (-(x - (p : ℝ)) / ‖lam‖))
    (k0 : ℕ) (hk0 : 1 ≤ k0) (q0 : ℕ → ℤ) (hq0 : ∀ j, 1 ≤ j → j < k0 → q0 j ∈ coeffE M)
    (x0 w0 : ℕ → ℝ) (hxw1 : basisPt lam (x0 1) (w0 1) = 1 / lam)
    (hstep0 : ∀ n : ℕ, 1 ≤ n → n < k0 →
      basisPt lam (x0 (n + 1)) (w0 (n + 1)) = (basisPt lam (x0 n) (w0 n) - (q0 n : ℂ)) / lam)
    (hS_entry : S (x0 k0) (w0 k0)) :
    lam ∈ rootSet M := by
  classical
  let r := ‖lam‖
  let c := lam.re / r
  let stepFn : (ℝ × ℝ) → (ℝ × ℝ × ℤ) := fun ⟨x, w⟩ ↦
    if h : S x w then
      let p := (hS_step x w h).choose
      ((w + 2 * c * (x - (p : ℝ))) / r, -(x - (p : ℝ)) / r, p)
    else (0, 0, 0)
  let seq : ℕ → (ℝ × ℝ × ℤ) := fun m ↦
    Nat.rec (x0 k0, w0 k0, 0) (fun _ prev ↦ stepFn (prev.1, prev.2.1)) m
  have hseq_S : ∀ m : ℕ, S (seq m).1 (seq m).2.1 := fun m ↦ by
    induction m with
    | zero => exact hS_entry
    | succ k ih =>
        change S (stepFn ((seq k).1, (seq k).2.1)).1 (stepFn ((seq k).1, (seq k).2.1)).2.1
        dsimp only [stepFn]; split_ifs
        exact (hS_step _ _ ih).choose_spec.2
  have hseq_p : ∀ m : ℕ, (seq (m + 1)).2.2 ∈ coeffE M := fun m ↦ by
    have hm := hseq_S m
    change (stepFn ((seq m).1, (seq m).2.1)).2.2 ∈ coeffE M
    dsimp only [stepFn]; split_ifs
    exact (hS_step _ _ hm).choose_spec.1
  have hseq_step : ∀ m : ℕ,
      basisPt lam (seq (m + 1)).1 (seq (m + 1)).2.1 =
        (basisPt lam (seq m).1 (seq m).2.1 - ((seq (m + 1)).2.2 : ℂ)) / lam := fun m ↦ by
    have hm := hseq_S m
    change basisPt lam (stepFn ((seq m).1, (seq m).2.1)).1 (stepFn ((seq m).1, (seq m).2.1)).2.1 =
      (basisPt lam (seq m).1 (seq m).2.1 - ((stepFn ((seq m).1, (seq m).2.1)).2.2 : ℂ)) / lam
    dsimp only [stepFn]; split_ifs
    exact (basisPt_sub_div lam hlam0 (seq m).1 (seq m).2.1 _).symm
  let x : ℕ → ℝ := fun n ↦ if n < k0 then x0 n else (seq (n - k0)).1
  let w : ℕ → ℝ := fun n ↦ if n < k0 then w0 n else (seq (n - k0)).2.1
  let q : ℕ → ℤ := fun n ↦ if n < k0 then q0 n else (seq (n - k0 + 1)).2.2
  let I := Finset.Ico 1 (k0 + 1)
  have hI : I.Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  refine mem_rootSet_of_orbit_seq hhi hlam0 (max X (I.sup' hI fun n ↦ |x0 n|))
      (max W (I.sup' hI fun n ↦ |w0 n|)) q ?_ x w ?_ ?_ ?_
  · intro j hj
    dsimp [q]; split_ifs with hjlt
    · exact hq0 j hj hjlt
    · exact hseq_p (j - k0)
  · dsimp [x, w]
    rcases eq_or_lt_of_le hk0 with rfl | hk1
    · simpa [seq] using hxw1
    · simpa [hk1] using hxw1
  · intro n hn
    dsimp [x, w, q]
    rcases lt_trichotomy (n + 1) k0 with hlt | heq | hgt
    · have hn_lt : n < k0 := by omega
      simp only [hlt, hn_lt, ↓reduceIte]; exact hstep0 n hn hn_lt
    · have hn_lt : n < k0 := by omega
      simp only [heq, lt_self_iff_false, ↓reduceIte, Nat.sub_self, hn_lt, seq]
      simpa [heq] using hstep0 n hn hn_lt
    · have hn_ge : ¬ n < k0 := by omega
      have hn1_ge : ¬ (n + 1) < k0 := by omega
      have hsub : n + 1 - k0 = (n - k0) + 1 := by omega
      simp only [hn_ge, hn1_ge, ↓reduceIte, hsub]; exact hseq_step (n - k0)
  · intro n hn
    dsimp [x, w]; split_ifs with hnlt
    · have hmem : n ∈ I := Finset.mem_Ico.mpr ⟨hn, by omega⟩
      exact ⟨(Finset.le_sup' (fun m ↦ |x0 m|) hmem).trans (le_max_right _ _),
        (Finset.le_sup' (fun m ↦ |w0 m|) hmem).trans (le_max_right _ _)⟩
    · have hb := hS_bnd _ _ (hseq_S (n - k0))
      exact ⟨hb.1.trans (le_max_left _ _), hb.2.trans (le_max_left _ _)⟩

private lemma quad_c_bound {r c a k : ℝ} (hr_pos : 0 < r) (hk : 0 < k) :
    a * c + (1 - k * c ^ 2) / r ≤ 1 / r + a ^ 2 / (4 * k) * r := by
  rw [← sub_nonneg]
  have heq : (1 / r + a ^ 2 / (4 * k) * r) - (a * c + (1 - k * c ^ 2) / r) =
      k * (c - a / (2 * k) * r) ^ 2 / r := by field_simp [hr_pos.ne', hk.ne']; ring
  rw [heq]; positivity

private lemma hex_step_of_bounds {r c x w B1 B2 : ℝ} (p : ℤ) (hr_pos : 0 < r)
    (hd : |x - (p : ℝ)| ≤ 1)
    (hw2 : |w + 2 * c * (x - (p : ℝ))| ≤ B1 * r)
    (hw1 : |w + c * (x - (p : ℝ))| ≤ B2 * r) :
    |(w + 2 * c * (x - (p : ℝ))) / r| ≤ B1 ∧
    |-(x - (p : ℝ)) / r| ≤ 1 / r ∧
    |((w + 2 * c * (x - (p : ℝ))) / r) + c * (-(x - (p : ℝ)) / r)| ≤ B2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]; exact hw2
  · rw [abs_div, abs_neg, abs_of_pos hr_pos]; exact div_le_div_of_nonneg_right hd hr_pos.le
  · have hsimp : (w + 2 * c * (x - (p : ℝ))) / r + c * (-(x - (p : ℝ)) / r) =
        (w + c * (x - (p : ℝ))) / r := by ring
    rw [hsimp, abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]; exact hw1

private lemma exists_hex_step_of_ge_three {M : ℕ} (hM : 3 ≤ M) {r c : ℝ}
    (hr_pos : 0 < r) (hr_sq : 1 ≤ ((M : ℝ) + 1 / 2) * r ^ 2) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {x w : ℝ} (hx : |x| ≤ (M : ℝ) + 1) (hw : |w| ≤ 1 / r) (hu : |x + c * w| ≤ (M : ℝ) + 1) :
    ∃ p : ℤ, p ∈ coeffE M ∧
      |(w + 2 * c * (x - (p : ℝ))) / r| ≤ (M : ℝ) + 1 ∧
      |-(x - (p : ℝ)) / r| ≤ 1 / r ∧
      |((w + 2 * c * (x - (p : ℝ))) / r) + c * (-(x - (p : ℝ)) / r)| ≤ (M : ℝ) + 1 := by
  have hM_real : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hrM1_ge2 : 2 ≤ ((M : ℝ) + 1) * r := by
    have h4 : (4 : ℝ) ≤ r ^ 2 * ((M : ℝ) + 1) ^ 2 := by
      have hpoly : 4 * ((M : ℝ) + 1 / 2) ≤ ((M : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith [sq_nonneg r]
    nlinarith [mul_nonneg hr_pos.le (by positivity : 0 ≤ (M : ℝ) + 1)]
  have hr_half_inv_le : r / 2 + 1 / r ≤ ((M : ℝ) + 1) * r := by
    rw [← sub_nonneg]
    have heq : ((M : ℝ) + 1) * r - (r / 2 + 1 / r) =
        (((M : ℝ) + 1 / 2) * r ^ 2 - 1) / r := by field_simp [hr_pos.ne']; ring
    rw [heq]; exact div_nonneg (sub_nonneg.mpr hr_sq) hr_pos.le
  have opp_sign_bounds : ∀ d w0 : ℝ, -(1 / r) ≤ w0 → w0 ≤ 1 / r → |d| ≤ 1 →
      (0 ≤ w0 ∧ d ≤ 0 ∨ w0 ≤ 0 ∧ 0 ≤ d) →
      |w0 + 2 * c * d| ≤ ((M : ℝ) + 1) * r ∧ |w0 + c * d| ≤ ((M : ℝ) + 1) * r := by
    intro d w0 hw_lo hw_hi hd hsign
    have hd_abs := abs_le.mp hd
    rcases hsign with ⟨hw0, hd0⟩ | ⟨hw0, hd0⟩
    · have : -2 ≤ 2 * c * d := by nlinarith
      have : 2 * c * d ≤ 0 := by nlinarith
      have : -1 ≤ c * d := by nlinarith
      have : c * d ≤ 0 := by nlinarith
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · have : 0 ≤ 2 * c * d := by nlinarith
      have : 2 * c * d ≤ 2 := by nlinarith
      have : 0 ≤ c * d := by nlinarith
      have : c * d ≤ 1 := by nlinarith
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have tail_pos_bounds : ∀ d w0 : ℝ, -(1 / r) ≤ w0 → w0 ≤ 1 / r →
      0 ≤ d → d ≤ 1 → d + c * w0 ≤ 1 →
      |w0 + 2 * c * d| ≤ ((M : ℝ) + 1) * r ∧ |w0 + c * d| ≤ ((M : ℝ) + 1) * r := by
    intro d w0 hw_lo hw_hi hd0 hd1 hdcw
    by_cases hw0 : w0 ≤ 0
    · exact opp_sign_bounds d w0 hw_lo hw_hi (abs_le.mpr ⟨by linarith, hd1⟩) (Or.inr ⟨hw0, hd0⟩)
    · push Not at hw0
      have h2_ge : 0 ≤ w0 + 2 * c * d := by nlinarith
      have h1_ge : 0 ≤ w0 + c * d := by nlinarith
      have h1_le2 : w0 + c * d ≤ w0 + 2 * c * d := by nlinarith
      have h2_le : w0 + 2 * c * d ≤ ((M : ℝ) + 1) * r := by
        have hstep1 : w0 + 2 * c * d ≤ 2 * c + (1 - 2 * c ^ 2) * w0 := by
          have : d ≤ 1 - c * w0 := by linarith
          nlinarith
        by_cases h12c : 1 - 2 * c ^ 2 ≤ 0
        · have : (1 - 2 * c ^ 2) * w0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h12c hw0.le
          linarith [show 2 * c ≤ 2 by linarith]
        · push Not at h12c
          have : (1 - 2 * c ^ 2) * w0 ≤ (1 - 2 * c ^ 2) / r := by
            have := mul_le_mul_of_nonneg_left hw_hi h12c.le
            linarith [show (1 - 2 * c ^ 2) * (1 / r) = (1 - 2 * c ^ 2) / r by ring]
          have hqc := quad_c_bound (c := c) (a := 2) (k := 2) hr_pos zero_lt_two
          linarith [show 1 / r + 2 ^ 2 / (4 * 2) * r = r / 2 + 1 / r by ring]
      exact ⟨abs_le.mpr ⟨by linarith, h2_le⟩, abs_le.mpr ⟨by linarith, h1_le2.trans h2_le⟩⟩
  have hx_abs := abs_le.mp hx
  have hw_abs := abs_le.mp hw
  have hu_abs := abs_le.mp hu
  by_cases hx_hi : (M : ℝ) < x
  · let p : ℤ := M
    have hp_eq : (p : ℝ) = M := by simp [p]
    have hd1 : x - (p : ℝ) ≤ 1 := by linarith
    obtain ⟨h2, h1⟩ :=
      tail_pos_bounds (x - (p : ℝ)) w hw_abs.1 hw_abs.2 (by linarith) hd1 (by linarith)
    exact ⟨p, by rw [mem_coeffE_iff]; omega,
      hex_step_of_bounds p hr_pos (abs_le.mpr ⟨by linarith, hd1⟩) h2 h1⟩
  · by_cases hx_lo : x < -(M : ℝ)
    · let p : ℤ := -M
      have hp_eq : (p : ℝ) = -(M : ℝ) := by simp [p]
      obtain ⟨h2, h1⟩ := tail_pos_bounds (-(x - (p : ℝ))) (-w) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith)
      rw [show (-w) + 2 * c * (-(x - (p : ℝ))) =
        -(w + 2 * c * (x - (p : ℝ))) by ring, abs_neg] at h2
      rw [show (-w) + c * (-(x - (p : ℝ))) = -(w + c * (x - (p : ℝ))) by ring, abs_neg] at h1
      exact ⟨p, by rw [mem_coeffE_iff]; omega,
        hex_step_of_bounds p hr_pos (abs_le.mpr ⟨by linarith, by linarith⟩) h2 h1⟩
    · have hx_mid : -(M : ℝ) ≤ x ∧ x ≤ (M : ℝ) := ⟨by linarith, by linarith⟩
      by_cases hw0 : 0 ≤ w
      · let p : ℤ := ⌈x⌉
        have hd_gt : -1 < x - (p : ℝ) := by have := Int.ceil_lt_add_one x; linarith
        obtain ⟨h2, h1⟩ := opp_sign_bounds (x - (p : ℝ)) w hw_abs.1 hw_abs.2
          (abs_le.mpr ⟨hd_gt.le, by linarith [sub_nonpos.mpr (Int.le_ceil x)]⟩)
          (Or.inl ⟨hw0, sub_nonpos.mpr (Int.le_ceil x)⟩)
        exact ⟨p, ceil_mem_coeffE hx_mid.1 hx_mid.2,
          hex_step_of_bounds p hr_pos
            (abs_le.mpr ⟨hd_gt.le, by linarith [sub_nonpos.mpr (Int.le_ceil x)]⟩) h2 h1⟩
      · push Not at hw0
        let p : ℤ := ⌊x⌋
        have hd_lt : x - (p : ℝ) < 1 := by have := Int.lt_floor_add_one x; linarith
        obtain ⟨h2, h1⟩ := opp_sign_bounds (x - (p : ℝ)) w hw_abs.1 hw_abs.2
          (abs_le.mpr ⟨by linarith [sub_nonneg.mpr (Int.floor_le x)], hd_lt.le⟩)
          (Or.inr ⟨hw0.le, sub_nonneg.mpr (Int.floor_le x)⟩)
        exact ⟨p, floor_mem_coeffE hx_mid.1 hx_mid.2,
          hex_step_of_bounds p hr_pos
            (abs_le.mpr ⟨by linarith [sub_nonneg.mpr (Int.floor_le x)], hd_lt.le⟩) h2 h1⟩

private lemma mem_rootSet_of_ge_three_pos_re {M : ℕ} (hM : 3 ≤ M) {lam : ℂ}
    (hre : 0 ≤ lam.re) (him : lam.im ≠ 0) (hhi : ‖lam‖ < 1)
    (hsq : 1 ≤ ((M : ℝ) + 1 / 2) * ‖lam‖ ^ 2) :
    lam ∈ rootSet M := by
  have hlam0 : lam ≠ 0 := fun h0 ↦ him (by simp [h0])
  let r := ‖lam‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hlam0
  let c := lam.re / r
  have hc0 : 0 ≤ c := div_nonneg hre hr_pos.le
  have hc1 : c ≤ 1 := (div_le_one hr_pos).mpr (Complex.re_le_norm lam)
  have hM_real : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hrM1_ge2 : 2 ≤ ((M : ℝ) + 1) * r := by
    have h4 : (4 : ℝ) ≤ r ^ 2 * ((M : ℝ) + 1) ^ 2 := by
      have hpoly : 4 * ((M : ℝ) + 1 / 2) ≤ ((M : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith [sq_nonneg r]
    nlinarith [mul_nonneg hr_pos.le (by positivity : 0 ≤ (M : ℝ) + 1)]
  let S : ℝ → ℝ → Prop := fun x w ↦ |x| ≤ (M : ℝ) + 1 ∧ |w| ≤ 1 / r ∧ |x + c * w| ≤ (M : ℝ) + 1
  have hS1 : S (2 * c / r) (-1 / r) := by
    dsimp [S]
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hr_pos, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg hc0, div_le_iff₀ hr_pos]; linarith
    · rw [abs_div, abs_neg, abs_one, abs_of_pos hr_pos]
    · rw [show 2 * c / r + c * (-1 / r) = c / r by ring,
        abs_div, abs_of_pos hr_pos, abs_of_nonneg hc0, div_le_iff₀ hr_pos]; linarith
  exact mem_rootSet_of_inv_set_orbit hhi hlam0 ((M : ℝ) + 1) (1 / r) S (fun _ _ h ↦ ⟨h.1, h.2.1⟩)
    (fun _ _ h ↦ exists_hex_step_of_ge_three hM hr_pos hsq hc0 hc1 h.1 h.2.1 h.2.2)
    1 le_rfl (fun _ ↦ 0) (fun _ _ h ↦ by omega)
    (fun _ ↦ 2 * c / r) (fun _ ↦ -1 / r) (basisPt_one_div lam hlam0) (fun _ _ h ↦ by omega) hS1

private lemma mem_rootSet_of_ge_three_of_inv_sq {M : ℕ} (hM : 3 ≤ M) {lam : ℂ}
    (him : lam.im ≠ 0) (hhi : ‖lam‖ < 1) (hsq : 1 ≤ ((M : ℝ) + 1 / 2) * ‖lam‖ ^ 2) :
    lam ∈ rootSet M := by
  by_cases hre : 0 ≤ lam.re
  · exact mem_rootSet_of_ge_three_pos_re hM hre him hhi hsq
  · rw [rootSet_neg_mem]
    exact mem_rootSet_of_ge_three_pos_re hM (by simp; linarith) (by simpa using him)
      (by simpa using hhi) (by simpa using hsq)

private lemma exists_hex_step_of_two {r c : ℝ} (hr_pos : 0 < r) (hr4 : 4 ≤ 27 * r ^ 4)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {x w : ℝ} (hx : |x| ≤ 3) (hw : |w| ≤ 1 / r)
    (hu : |x + c * w| ≤ 57 / 20) :
    ∃ p : ℤ, p ∈ coeffE 2 ∧
      |(w + 2 * c * (x - (p : ℝ))) / r| ≤ 3 ∧
      |-(x - (p : ℝ)) / r| ≤ 1 / r ∧
      |((w + 2 * c * (x - (p : ℝ))) / r) + c * (-(x - (p : ℝ)) / r)| ≤ 57 / 20 := by
  have hr_ge : 6203 / 10000 ≤ r := by
    have h1 : 27 * (6203 / 10000 : ℝ) ^ 4 ≤ 4 := by norm_num
    exact le_of_pow_four_le hr_pos.le (by linarith)
  have hr_sq_ge : 1 / r ≤ 57 / 20 * r := by rw [div_le_iff₀ hr_pos]; nlinarith [sq_nonneg r]
  have mid_pos_w : ∀ x0 w0 : ℝ, -2 ≤ x0 → x0 ≤ 2 → 0 ≤ w0 → w0 ≤ 1 / r →
      ∃ p : ℤ, p ∈ coeffE 2 ∧ |x0 - (p : ℝ)| ≤ 1 ∧
        |w0 + 2 * c * (x0 - (p : ℝ))| ≤ 3 * r ∧ |w0 + c * (x0 - (p : ℝ))| ≤ 57 / 20 * r := by
    intro x0 w0 hx_lo hx_hi hw0 hw_hi
    let p0 : ℤ := ⌊x0⌋
    have hd0_ge : 0 ≤ x0 - (p0 : ℝ) := sub_nonneg.mpr (Int.floor_le x0)
    have hd0_lt : x0 - (p0 : ℝ) < 1 := by have := Int.lt_floor_add_one x0; linarith
    by_cases hbranch : w0 + 2 * c * (x0 - (p0 : ℝ)) ≤ 57 / 20 * r
    · exact ⟨p0, floor_mem_coeffE hx_lo hx_hi, abs_le.mpr ⟨by linarith, hd0_lt.le⟩,
        abs_le.mpr ⟨by nlinarith, by linarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩
    · push Not at hbranch
      have hx_lt2 : x0 < 2 := by
        by_contra! hx2
        have hxeq : x0 = 2 := le_antisymm hx_hi hx2
        have hp0_eq : p0 = 2 := by simp [p0, hxeq]
        have hd0_eq : x0 - (p0 : ℝ) = 0 := by rw [hxeq, hp0_eq]; norm_num
        rw [hd0_eq, mul_zero, add_zero] at hbranch; linarith [hw_hi.trans hr_sq_ge]
      let p1 : ℤ := p0 + 1
      have hp1 : p1 ∈ coeffE 2 := by
        have hp0_mem := mem_coeffE_iff.mp (floor_mem_coeffE hx_lo hx_hi)
        norm_num at hp0_mem
        have hlt : p0 < 2 := by
          by_contra! hp0_ge2
          have : (2 : ℝ) ≤ (p0 : ℝ) := by exact_mod_cast hp0_ge2
          linarith [Int.floor_le x0]
        rw [mem_coeffE_iff]; omega
      have hd1_eq : x0 - (p1 : ℝ) = (x0 - (p0 : ℝ)) - 1 := by simp [p1]; ring
      have h2_ge : -(3 * r) ≤ w0 + 2 * c * (x0 - (p1 : ℝ)) := by
        have h1 : w0 + 2 * c * (x0 - (p1 : ℝ)) = (w0 + 2 * c * (x0 - (p0 : ℝ))) - 2 * c := by
          rw [hd1_eq]; ring
        linarith
      exact ⟨p1, hp1, abs_le.mpr ⟨by linarith, by linarith⟩,
        abs_le.mpr ⟨h2_ge, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩
  have tail_pos_2 : ∀ d w0 : ℝ, 0 ≤ d → d ≤ 1 → -(1 / r) ≤ w0 → w0 ≤ 1 / r →
      d + c * w0 ≤ 17 / 20 → |w0 + 2 * c * d| ≤ 3 * r ∧ |w0 + c * d| ≤ 57 / 20 * r := by
    intro d w0 hd0 hd1 hw_lo hw_hi hdcw
    have hw2_ge : -(3 * r) ≤ w0 + 2 * c * d := by nlinarith
    have hw1_ge : -(57 / 20 * r) ≤ w0 + c * d := by nlinarith
    have hw2_le : w0 + 2 * c * d ≤ 3 * r := by
      by_cases hw0 : w0 ≤ -(3 / 20 : ℝ)
      · nlinarith
      · push Not at hw0
        have hstep1 : w0 + 2 * c * d ≤ (17 / 10) * c + (1 - 2 * c ^ 2) * w0 := by
          nlinarith [show d ≤ 17 / 20 - c * w0 by linarith]
        by_cases h12c : 1 - 2 * c ^ 2 ≤ 0
        · have : (1 - 2 * c ^ 2) * w0 ≤ (1 - 2 * c ^ 2) * (-(3 / 20 : ℝ)) :=
            mul_le_mul_of_nonpos_left hw0.le h12c
          nlinarith [sq_nonneg c]
        · push Not at h12c
          have : (1 - 2 * c ^ 2) * w0 ≤ (1 - 2 * c ^ 2) / r := by
            have := mul_le_mul_of_nonneg_left hw_hi h12c.le
            linarith [show (1 - 2 * c ^ 2) * (1 / r) = (1 - 2 * c ^ 2) / r by ring]
          have hcomp := quad_c_bound (c := c) (a := 17 / 10) (k := 2) hr_pos zero_lt_two
          have hr_bound : 1 / r + (17 / 10) ^ 2 / (4 * 2) * r ≤ 3 * r := by
            rw [← sub_nonneg]
            have heq : 3 * r - (1 / r + (17 / 10) ^ 2 / (4 * 2) * r) =
                (2111 * r ^ 2 - 800) / (800 * r) := by field_simp [hr_pos.ne']; ring
            rw [heq]; refine div_nonneg ?_ (by positivity); nlinarith [sq_nonneg r]
          linarith
    have hw1_le : w0 + c * d ≤ 57 / 20 * r := by
      by_cases hw0 : w0 ≤ 0
      · nlinarith
      · push Not at hw0
        have hstep1 : w0 + c * d ≤ (17 / 20) * c + (1 - c ^ 2) * w0 := by
          nlinarith [show d ≤ 17 / 20 - c * w0 by linarith]
        have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith
        have : (1 - c ^ 2) * w0 ≤ (1 - c ^ 2) / r := by
          have := mul_le_mul_of_nonneg_left hw_hi h1c
          linarith [show (1 - c ^ 2) * (1 / r) = (1 - c ^ 2) / r by ring]
        have hcomp := quad_c_bound (c := c) (a := 17 / 20) (k := 1) hr_pos zero_lt_one
        have hr_bound : 1 / r + (17 / 20) ^ 2 / (4 * 1) * r ≤ 57 / 20 * r := by
          rw [← sub_nonneg]
          have heq : 57 / 20 * r - (1 / r + (17 / 20) ^ 2 / (4 * 1) * r) =
              (4271 * r ^ 2 - 1600) / (1600 * r) := by field_simp [hr_pos.ne']; ring
          rw [heq]; refine div_nonneg ?_ (by positivity); nlinarith [sq_nonneg r]
        linarith
    exact ⟨abs_le.mpr ⟨hw2_ge, hw2_le⟩, abs_le.mpr ⟨hw1_ge, hw1_le⟩⟩
  have hx_abs := abs_le.mp hx
  have hw_abs := abs_le.mp hw
  have hu_abs := abs_le.mp hu
  by_cases hx_hi : 2 < x
  · let p : ℤ := 2
    have hp_eq : (p : ℝ) = 2 := by simp [p]
    have hd1 : x - (p : ℝ) ≤ 1 := by linarith
    obtain ⟨h2, h1⟩ := tail_pos_2 (x - (p : ℝ)) w (by linarith) hd1 hw_abs.1 hw_abs.2 (by linarith)
    exact ⟨p, by rw [mem_coeffE_iff]; omega,
      hex_step_of_bounds p hr_pos (abs_le.mpr ⟨by linarith, hd1⟩) h2 h1⟩
  · by_cases hx_lo : x < -2
    · let p : ℤ := -2
      have hp_eq : (p : ℝ) = -2 := by simp [p]
      obtain ⟨h2, h1⟩ := tail_pos_2 (-(x - (p : ℝ))) (-w) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      rw [show (-w) + 2 * c * (-(x - (p : ℝ))) =
        -(w + 2 * c * (x - (p : ℝ))) by ring, abs_neg] at h2
      rw [show (-w) + c * (-(x - (p : ℝ))) = -(w + c * (x - (p : ℝ))) by ring, abs_neg] at h1
      exact ⟨p, by rw [mem_coeffE_iff]; omega,
        hex_step_of_bounds p hr_pos (abs_le.mpr ⟨by linarith, by linarith⟩) h2 h1⟩
    · have hx_mid : -2 ≤ x ∧ x ≤ 2 := ⟨by linarith, by linarith⟩
      by_cases hw0 : 0 ≤ w
      · obtain ⟨p, hp, hd, h2, h1⟩ := mid_pos_w x w hx_mid.1 hx_mid.2 hw0 hw_abs.2
        exact ⟨p, hp, hex_step_of_bounds p hr_pos hd h2 h1⟩
      · push Not at hw0
        obtain ⟨p, hp, hd, h2, h1⟩ :=
          mid_pos_w (-x) (-w) (by linarith) (by linarith) (by linarith) (by linarith)
        rw [show (-x) - (p : ℝ) = -(x - ((-p : ℤ) : ℝ)) by push_cast; ring, abs_neg] at hd
        rw [show (-w) + 2 * c * (-x - (p : ℝ)) =
          -(w + 2 * c * (x - ((-p : ℤ) : ℝ))) by push_cast; ring, abs_neg] at h2
        rw [show (-w) + c * (-x - (p : ℝ)) =
          -(w + c * (x - ((-p : ℤ) : ℝ))) by push_cast; ring, abs_neg] at h1
        exact ⟨-p, neg_mem_coeffE hp, hex_step_of_bounds (-p) hr_pos hd h2 h1⟩

private lemma two_entry_le_one {r c x2 w2 x3 w3 : ℝ}
    (hr_pos : 0 < r) (hr_ge : 6203 / 10000 ≤ r) (hc_ge : 3 / 2 * r < c) (hc1 : c ≤ 1)
    (hx2_def : x2 = (4 * c ^ 2 - 4 * c * r - 1) / r ^ 2)
    (hw2_def : w2 = (2 * r - 2 * c) / r ^ 2)
    (hx3_def : x3 = (w2 + 2 * c * x2) / r)
    (hw3_def : w3 = -x2 / r)
    (hx2_pos : 0 < x2) (hx2_le1 : x2 ≤ 1) :
    |x3| ≤ 3 ∧ |w3| ≤ 1 / r ∧ |x3 + c * w3| ≤ 57 / 20 := by
  have hr_lt_23 : r < 2 / 3 := by nlinarith only [hc_ge, hc1]
  have hx2_r2_le : 4 * c ^ 2 - 4 * c * r - 1 ≤ r ^ 2 := by
    rw [hx2_def] at hx2_le1; rwa [div_le_one (sq_pos_of_pos hr_pos)] at hx2_le1
  have hx2_r2_ge : 3 * r ^ 2 - 1 ≤ 4 * c ^ 2 - 4 * c * r - 1 := by
    nlinarith only [hr_pos, hc_ge]
  have hrx3_eq : r ^ 3 * x3 = (2 * r - 2 * c) + 2 * c * (4 * c ^ 2 - 4 * c * r - 1) := by
    rw [hx3_def, hw2_def, hx2_def]; field_simp [hr_pos.ne']
  have hru3_eq : r ^ 3 * (x3 + c * w3) =
      (2 * r - 2 * c) + c * (4 * c ^ 2 - 4 * c * r - 1) := by
    rw [hx3_def, hw3_def, hw2_def, hx2_def]; field_simp [hr_pos.ne']; ring
  have hr3_pos : 0 < r ^ 3 := pow_pos hr_pos 3
  refine ⟨?_, ?_, ?_⟩
  · refine abs_le_of_mul_pos hr3_pos ?_ ?_
    · have hlo : (2 * r - 2 * c) + 2 * c * (3 * r ^ 2 - 1) ≤
          (2 * r - 2 * c) + 2 * c * (4 * c ^ 2 - 4 * c * r - 1) := by
        nlinarith only [hr_pos, hc_ge, hx2_r2_ge]
      have hdec : (2 * r - 2 * c) + 2 * c * (3 * r ^ 2 - 1) - (2 * r - 4 + 6 * r ^ 2) =
          (1 - c) * (4 - 6 * r ^ 2) := by ring
      have h6r : 0 ≤ (1 - c) * (4 - 6 * r ^ 2) :=
        mul_nonneg (sub_nonneg.mpr hc1) (by nlinarith only [hr_pos, hr_lt_23])
      have : 0 ≤ 2 * r - 4 + 6 * r ^ 2 + 3 * r ^ 3 := by nlinarith only [hr_ge, hr_lt_23]
      linarith [hrx3_eq]
    · have : (2 * r - 2 * c) + 2 * c * (4 * c ^ 2 - 4 * c * r - 1) ≤ 3 * r ^ 3 := by
        nlinarith only [hr_pos, hr_ge, hr_lt_23, hc_ge, hc1, hx2_r2_le]
      linarith [hrx3_eq]
  · rw [hw3_def, abs_div, abs_neg, abs_of_pos hr_pos, abs_of_pos hx2_pos]
    exact div_le_div_of_nonneg_right hx2_le1 hr_pos.le
  · refine abs_le_of_mul_pos hr3_pos ?_ ?_
    · have hlo : (2 * r - 2 * c) + c * (3 * r ^ 2 - 1) ≤
          (2 * r - 2 * c) + c * (4 * c ^ 2 - 4 * c * r - 1) := by
        nlinarith only [hr_pos, hc_ge, hx2_r2_ge]
      have hdec : (2 * r - 2 * c) + c * (3 * r ^ 2 - 1) - (2 * r + 3 * r ^ 2 - 3) =
          3 * (1 - c) * (1 - r ^ 2) := by ring
      have h3r : 0 ≤ 3 * (1 - c) * (1 - r ^ 2) :=
        mul_nonneg (by linarith) (by nlinarith only [hr_pos, hr_lt_23])
      have : 0 ≤ 2 * r + 3 * r ^ 2 - 3 + 57 / 20 * r ^ 3 := by nlinarith only [hr_ge, hr_lt_23]
      linarith [hru3_eq]
    · have : (2 * r - 2 * c) + c * (4 * c ^ 2 - 4 * c * r - 1) ≤ 57 / 20 * r ^ 3 := by
        nlinarith only [hr_pos, hr_ge, hr_lt_23, hc_ge, hc1, hx2_r2_le]
      linarith [hru3_eq]

private lemma two_entry_mid {r c x2 w2 x3 w3 x4 w4 : ℝ}
    (hr_pos : 0 < r) (hr_ge : 6203 / 10000 ≤ r) (hc_ge : 3 / 2 * r < c) (hc1 : c ≤ 1)
    (hx2_def : x2 = (4 * c ^ 2 - 4 * c * r - 1) / r ^ 2)
    (hw2_def : w2 = (2 * r - 2 * c) / r ^ 2)
    (hx3_def : x3 = (w2 + 2 * c * x2) / r)
    (hw3_def : w3 = -x2 / r)
    (hx4_def : x4 = (w3 + 2 * c * x3) / r)
    (hw4_def : w4 = -x3 / r)
    (hx2_gt1 : 1 < x2) (hx2_le_cut : x2 ≤ 122 / 100) :
    |x4| ≤ 3 ∧ |w4| ≤ 1 / r ∧ |x4 + c * w4| ≤ 57 / 20 := by
  have hr_lt_23 : r < 2 / 3 := by nlinarith only [hc_ge, hc1]
  have hx2_r2_ge1 : r ^ 2 < 4 * c ^ 2 - 4 * c * r - 1 := by
    rw [hx2_def] at hx2_gt1; rwa [one_lt_div (sq_pos_of_pos hr_pos)] at hx2_gt1
  have hr_le_646 : r ≤ 646 / 1000 := by
    have : r ^ 2 ≤ 3 - 4 * r := by nlinarith only [hr_pos, hc_ge, hc1, hx2_r2_ge1]
    nlinarith only [hr_pos, this]
  have h2cr_ge : 133 / 100 ≤ 2 * c - r := by nlinarith only [hr_pos, hr_ge, hc_ge, hx2_r2_ge1]
  have hc_ge_97 : 97 / 100 ≤ c := by nlinarith only [hr_ge, h2cr_ge]
  have hx2_r2_eq : r ^ 2 * x2 = 4 * c ^ 2 - 4 * c * r - 1 := by
    rw [hx2_def]; field_simp [hr_pos.ne']
  have hx2_r2_le : r ^ 2 * x2 ≤ 122 / 100 * r ^ 2 := by
    nlinarith only [sq_pos_of_pos hr_pos, hx2_le_cut]
  have hx3_eq : r ^ 3 * x3 = (2 * r - 2 * c) + 2 * c * (r ^ 2 * x2) := by
    rw [hx3_def, hw2_def, hx2_def]; field_simp [hr_pos.ne']
  have hr3 : 0 < r ^ 3 := pow_pos hr_pos 3
  have hx3_pos : 0 < x3 := by
    have hr2_lt : r ^ 2 < r ^ 2 * x2 := by rw [hx2_r2_eq]; exact hx2_r2_ge1
    have hlo : (2 * r - 2 * c) + 2 * c * r ^ 2 < (2 * r - 2 * c) + 2 * c * (r ^ 2 * x2) := by
      nlinarith only [hr_pos, hc_ge, hr2_lt]
    have hlo2 : (2 * r - 2 * c) + 2 * c * r ^ 2 - (2 * r ^ 2 + 2 * r - 2) =
        2 * (1 - c) * (1 - r ^ 2) := by ring
    have hlo2_pos : 0 ≤ 2 * (1 - c) * (1 - r ^ 2) :=
      mul_nonneg (by linarith) (by nlinarith only [hr_pos, hr_le_646])
    have : 0 < 2 * r ^ 2 + 2 * r - 2 := by nlinarith only [hr_ge]
    nlinarith only [hr3, hx3_eq, hlo, hlo2, hlo2_pos, this]
  have hx3_le1 : x3 ≤ 1 := by
    rw [← mul_le_mul_iff_right₀ hr3, mul_one]
    let s : ℝ := 2 * c - r
    have hs_sq : s ^ 2 = r ^ 2 + 1 + r ^ 2 * x2 := by dsimp [s]; rw [hx2_r2_eq]; ring
    have hs_ge_lin : r + 707 / 1000 ≤ s := by
      have : (r + 707 / 1000) ^ 2 ≤ s ^ 2 := by
        rw [hs_sq]; nlinarith only [sq_nonneg (r - 707 / 1000), hx2_r2_eq, hx2_r2_ge1]
      nlinarith only [hr_pos, h2cr_ge, this]
    have hgap_eq : r ^ 3 - r ^ 3 * x3 =
        2 * r ^ 3 + (r ^ 2 + 2) * s - r * s ^ 2 - s ^ 3 := by
      rw [hx3_eq, hx2_r2_eq]; dsimp [s]; ring
    have hgap_nonneg : 0 ≤ 2 * r ^ 3 + (r ^ 2 + 2) * s - r * s ^ 2 - s ^ 3 := by
      by_cases hr_split : r ≤ 63 / 100
      · have hrewrite : 2 * r ^ 3 + (r ^ 2 + 2) * s - r * s ^ 2 - s ^ 3 =
            (2 * r ^ 3 - r * s ^ 2) + s * (r ^ 2 + 2 - s ^ 2) := by ring
        rw [hrewrite]
        have hs_ub : s ^ 2 ≤ 1 + 222 / 100 * r ^ 2 := by linarith [hs_sq, hx2_r2_le]
        have h1_neg : 0 ≤ r ^ 2 + 2 - s ^ 2 := by nlinarith only [hr_pos, hr_split, hs_ub]
        have hterm1 : 2 * r ^ 3 - r * (1 + 222 / 100 * r ^ 2) ≤ 2 * r ^ 3 - r * s ^ 2 := by
          nlinarith only [hr_pos, hs_ub]
        have hterm2 : (r + 707 / 1000) * (1 - 122 / 100 * r ^ 2) ≤
            s * (r ^ 2 + 2 - s ^ 2) := by
          have : 0 ≤ 1 - 122 / 100 * r ^ 2 := by nlinarith only [hr_pos, hr_split]
          nlinarith only [hr_pos, hs_ge_lin, hs_ub, this]
        have : 0 ≤ 2 * r ^ 3 - r * (1 + 222 / 100 * r ^ 2) +
            (r + 707 / 1000) * (1 - 122 / 100 * r ^ 2) := by nlinarith only [hr_ge, hr_split]
        linarith
      · push Not at hr_split
        have hs_le_2r : s ≤ 2 - r := by dsimp [s]; linarith
        have hdiff_eq : (2 * r ^ 3 + (r ^ 2 + 2) * s - r * s ^ 2 - s ^ 3) -
            (r ^ 3 + 6 * r - 4) =
            (2 - r - s) * (s ^ 2 + 2 * s - r ^ 2 - 2 * r + 2) := by ring
        have hq_pos : 0 ≤ s ^ 2 + 2 * s - r ^ 2 - 2 * r + 2 := by
          nlinarith only [hr_pos, hr_le_646, h2cr_ge]
        have hv_pos : 0 ≤ r ^ 3 + 6 * r - 4 := by
          have h1 : 4 ≤ r ^ 3 + 6 * r := by
            have : r ^ 3 + 6 * r - 4 =
                (r - 63 / 100) * (r ^ 2 + 63 / 100 * r + 63 ^ 2 / 100 ^ 2 + 6) +
                  ((63 / 100) ^ 3 + 6 * (63 / 100) - 4) := by ring
            nlinarith only [hr_split, hr_le_646, this]
          linarith
        nlinarith only [hdiff_eq, hs_le_2r, hq_pos, hv_pos]
    linarith
  have hr4_pos : 0 < r ^ 4 := pow_pos hr_pos 4
  have hx4_eq : r ^ 4 * x4 = -(r ^ 2 * x2) + 2 * c * (r ^ 3 * x3) := by
    rw [hx4_def, hw3_def]; field_simp [hr_pos.ne']
  have hu4_eq : r ^ 4 * (x4 + c * w4) = -(r ^ 2 * x2) + c * (r ^ 3 * x3) := by
    rw [hx4_def, hw4_def, hw3_def]; field_simp [hr_pos.ne']; ring
  have hr2x2 : r ^ 2 ≤ r ^ 2 * x2 := by rw [hx2_r2_eq]; exact hx2_r2_ge1.le
  have hr3x3 : r ^ 3 * x3 ≤ r ^ 3 := by
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hx3_le1 hr3.le
  have hr2_ge : (6203 / 10000 : ℝ) ^ 2 ≤ r ^ 2 := by nlinarith only [hr_ge]
  have hr4_ge : (6203 / 10000 : ℝ) ^ 4 ≤ r ^ 4 := by nlinarith only [hr2_ge]
  have h1c_pos : 0 ≤ 1 - c := sub_nonneg.mpr hc1
  have hgeom_pos : 0 ≤ (1 + c) * (1 - r ^ 2) - r := by
    nlinarith only [hr_pos, hr_le_646, hc_ge_97, hc1]
  refine ⟨?_, ?_, ?_⟩
  · refine abs_le_of_mul_pos hr4_pos ?_ ?_
    · have hfac : (4 * c ^ 2 - 1) * (r ^ 2 * x2) + 4 * c * r - 4 * c ^ 2 =
          -(r ^ 2 * x2) + 2 * c * (r ^ 3 * x3) := by rw [hx3_eq]; ring
      have hlo2 : (4 * c ^ 2 - 1) * r ^ 2 ≤ (4 * c ^ 2 - 1) * (r ^ 2 * x2) := by
        have hnonneg : 0 ≤ (4 * c ^ 2 - 1) * (r ^ 2 * x2 - r ^ 2) :=
          mul_nonneg (by nlinarith only [hc_ge_97]) (sub_nonneg.mpr hr2x2)
        linarith [show (4 * c ^ 2 - 1) * (r ^ 2 * x2 - r ^ 2) =
          (4 * c ^ 2 - 1) * (r ^ 2 * x2) - (4 * c ^ 2 - 1) * r ^ 2 by ring]
      have hlo3 : (4 * c ^ 2 - 1) * r ^ 2 + 4 * c * r - 4 * c ^ 2 - (3 * r ^ 2 + 4 * r - 4) =
          4 * (1 - c) * ((1 + c) * (1 - r ^ 2) - r) := by ring
      have hlo3_pos : 0 ≤ 4 * (1 - c) * ((1 + c) * (1 - r ^ 2) - r) :=
        mul_nonneg (by positivity) hgeom_pos
      have hpoly : -(3 * r ^ 4) ≤ 3 * r ^ 2 + 4 * r - 4 := by linarith [hr_ge, hr2_ge, hr4_ge]
      linarith [hx4_eq]
    · have hid : 3 * r ^ 4 - (-(r ^ 2) + 2 * r ^ 3) =
          r ^ 2 * (3 * (r - 1 / 3) ^ 2 + 2 / 3) := by ring
      have hsq_pos : 0 ≤ r ^ 2 * (3 * (r - 1 / 3) ^ 2 + 2 / 3) := by positivity
      have h2c : 2 * c * (r ^ 3 * x3) ≤ 2 * r ^ 3 := by nlinarith only [hr3, hc_ge_97, hc1, hr3x3]
      linarith [hx4_eq]
  · rw [hw4_def, abs_div, abs_neg, abs_of_pos hr_pos, abs_of_pos hx3_pos]
    exact div_le_div_of_nonneg_right hx3_le1 hr_pos.le
  · refine abs_le_of_mul_pos hr4_pos ?_ ?_
    · have hfac : (2 * c ^ 2 - 1) * (r ^ 2 * x2) + 2 * c * r - 2 * c ^ 2 =
          -(r ^ 2 * x2) + c * (r ^ 3 * x3) := by rw [hx3_eq]; ring
      have hlo2 : (2 * c ^ 2 - 1) * r ^ 2 ≤ (2 * c ^ 2 - 1) * (r ^ 2 * x2) := by
        have hnonneg : 0 ≤ (2 * c ^ 2 - 1) * (r ^ 2 * x2 - r ^ 2) :=
          mul_nonneg (by nlinarith only [hc_ge_97]) (sub_nonneg.mpr hr2x2)
        linarith [show (2 * c ^ 2 - 1) * (r ^ 2 * x2 - r ^ 2) =
          (2 * c ^ 2 - 1) * (r ^ 2 * x2) - (2 * c ^ 2 - 1) * r ^ 2 by ring]
      have hlo3 : (2 * c ^ 2 - 1) * r ^ 2 + 2 * c * r - 2 * c ^ 2 - (r ^ 2 + 2 * r - 2) =
          2 * (1 - c) * ((1 + c) * (1 - r ^ 2) - r) := by ring
      have hlo3_pos : 0 ≤ 2 * (1 - c) * ((1 + c) * (1 - r ^ 2) - r) :=
        mul_nonneg (by positivity) hgeom_pos
      have hpoly : -(57 / 20 * r ^ 4) ≤ r ^ 2 + 2 * r - 2 := by linarith [hr_ge, hr2_ge, hr4_ge]
      linarith [hu4_eq]
    · have hid : 57 / 20 * r ^ 4 - (-(r ^ 2) + r ^ 3) =
          r ^ 2 * (57 / 20 * (r - 10 / 57) ^ 2 + 52 / 57) := by ring
      have hsq_pos : 0 ≤ r ^ 2 * (57 / 20 * (r - 10 / 57) ^ 2 + 52 / 57) := by positivity
      have hc_mul : c * (r ^ 3 * x3) ≤ r ^ 3 := by nlinarith only [hr3, hc_ge_97, hc1, hr3x3]
      linarith [hu4_eq]

private lemma two_entry_hi {r c x2 w2 x3 w3 : ℝ}
    (hr_pos : 0 < r) (hr_ge : 6203 / 10000 ≤ r) (hc_ge : 3 / 2 * r < c) (hc1 : c ≤ 1)
    (hx2_def : x2 = (4 * c ^ 2 - 4 * c * r - 1) / r ^ 2)
    (hw2_def : w2 = (2 * r - 2 * c) / r ^ 2)
    (hx3_def : x3 = (w2 + 2 * c * (x2 - 1)) / r)
    (hw3_def : w3 = -(x2 - 1) / r)
    (hx2_gt_cut : 122 / 100 < x2) :
    |x3| ≤ 3 ∧ |w3| ≤ 1 / r ∧ |x3 + c * w3| ≤ 57 / 20 := by
  have hr_lt_23 : r < 2 / 3 := by nlinarith only [hc_ge, hc1]
  have hx2_r2_eq : r ^ 2 * x2 = 4 * c ^ 2 - 4 * c * r - 1 := by
    rw [hx2_def]; field_simp [hr_pos.ne']
  have hx2_r2_gt : 122 / 100 * r ^ 2 < 4 * c ^ 2 - 4 * c * r - 1 := by
    rw [hx2_def] at hx2_gt_cut; rwa [lt_div_iff₀ (sq_pos_of_pos hr_pos)] at hx2_gt_cut
  have hc_ge_988 : 988 / 1000 ≤ c := by nlinarith only [hr_pos, hr_ge, hc_ge, hc1, hx2_r2_gt]
  have hr3 : 0 < r ^ 3 := pow_pos hr_pos 3
  have hrx3_eq : r ^ 3 * x3 = (2 * r - 2 * c) + 2 * c * (4 * c ^ 2 - 4 * c * r - 1 - r ^ 2) := by
    rw [hx3_def, hw2_def, hx2_def]; field_simp [hr_pos.ne']
  have hru3_eq : r ^ 3 * (x3 + c * w3) =
      (2 * r - 2 * c) + c * (4 * c ^ 2 - 4 * c * r - 1 - r ^ 2) := by
    rw [hx3_def, hw3_def, hw2_def, hx2_def]; field_simp [hr_pos.ne']; ring
  have hx2_sub1_pos : 0 ≤ x2 - 1 := by linarith
  have hx2_sub1_le : x2 - 1 ≤ 1 := by
    rw [← mul_le_mul_iff_right₀ (sq_pos_of_pos hr_pos), mul_sub, mul_one, hx2_r2_eq]
    nlinarith only [hr_pos, hr_ge, hc_ge, hc1]
  refine ⟨?_, ?_, ?_⟩
  · refine abs_le_of_mul_pos hr3 ?_ ?_
    · have : -(3 * r ^ 3) ≤ (2 * r - 2 * c) + 2 * c * (4 * c ^ 2 - 4 * c * r - 1 - r ^ 2) := by
        nlinarith only [hr_pos, hr_ge, hr_lt_23, hc_ge_988, hc1, hx2_r2_gt]
      linarith [hrx3_eq]
    · have : (2 * r - 2 * c) + 2 * c * (4 * c ^ 2 - 4 * c * r - 1 - r ^ 2) ≤ 3 * r ^ 3 := by
        nlinarith only [hr_pos, hr_ge, hr_lt_23, hc_ge_988, hc1]
      linarith [hrx3_eq]
  · rw [hw3_def, abs_div, abs_neg, abs_of_pos hr_pos, abs_of_nonneg hx2_sub1_pos]
    exact div_le_div_of_nonneg_right hx2_sub1_le hr_pos.le
  · refine abs_le_of_mul_pos hr3 ?_ ?_
    · have : -(57 / 20 * r ^ 3) ≤ (2 * r - 2 * c) + c * (4 * c ^ 2 - 4 * c * r - 1 - r ^ 2) := by
        nlinarith only [hr_pos, hr_ge, hr_lt_23, hc_ge_988, hc1, hx2_r2_gt]
      linarith [hru3_eq]
    · have : (2 * r - 2 * c) + c * (4 * c ^ 2 - 4 * c * r - 1 - r ^ 2) ≤ 57 / 20 * r ^ 3 := by
        nlinarith only [hr_pos, hr_ge, hr_lt_23, hc_ge_988, hc1]
      linarith [hru3_eq]

private lemma mem_rootSet_of_two_pos_re {lam : ℂ} (hre : 0 ≤ lam.re) (him : lam.im ≠ 0)
    (hhi : ‖lam‖ < 1) (hr4 : 4 ≤ 27 * ‖lam‖ ^ 4) :
    lam ∈ rootSet 2 := by
  have hlam0 : lam ≠ 0 := fun h0 ↦ him (by simp [h0])
  let r := ‖lam‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hlam0
  let c := lam.re / r
  have hc0 : 0 ≤ c := div_nonneg hre hr_pos.le
  have hc1 : c ≤ 1 := (div_le_one hr_pos).mpr (Complex.re_le_norm lam)
  have hr_ge : 6203 / 10000 ≤ r := by
    have h1 : 27 * (6203 / 10000 : ℝ) ^ 4 ≤ 4 := by norm_num
    exact le_of_pow_four_le hr_pos.le (by linarith)
  let S : ℝ → ℝ → Prop := fun x w ↦ |x| ≤ 3 ∧ |w| ≤ 1 / r ∧ |x + c * w| ≤ 57 / 20
  have hS_bnd : ∀ x w, S x w → |x| ≤ 3 ∧ |w| ≤ 1 / r := fun _ _ h ↦ ⟨h.1, h.2.1⟩
  have hS_step : ∀ x w, S x w → ∃ p : ℤ, p ∈ coeffE 2 ∧
      S ((w + 2 * c * (x - (p : ℝ))) / r) (-(x - (p : ℝ)) / r) := fun x w h ↦
    exists_hex_step_of_two hr_pos hr4 hc0 hc1 h.1 h.2.1 h.2.2
  let x1 : ℝ := 2 * c / r
  let w1 : ℝ := -1 / r
  by_cases hfast : x1 ≤ 3
  · have hS1 : S x1 w1 := by
      dsimp [S, x1, w1]
      refine ⟨abs_le.mpr ⟨by linarith [div_nonneg (mul_nonneg zero_le_two hc0) hr_pos.le], hfast⟩,
        by rw [abs_div, abs_neg, abs_one, abs_of_pos hr_pos], ?_⟩
      rw [show 2 * c / r + c * (-1 / r) = c / r by ring,
        abs_div, abs_of_pos hr_pos, abs_of_nonneg hc0, div_le_iff₀ hr_pos]; nlinarith
    exact mem_rootSet_of_inv_set_orbit hhi hlam0 3 (1 / r) S hS_bnd hS_step
      1 le_rfl (fun _ ↦ 0) (fun _ _ h ↦ by omega)
      (fun _ ↦ x1) (fun _ ↦ w1) (basisPt_one_div lam hlam0) (fun _ _ h ↦ by omega) hS1
  · push Not at hfast
    have hc_ge : 3 / 2 * r < c := by have : 3 * r < 2 * c := (lt_div_iff₀ hr_pos).mp hfast; linarith
    let x2 : ℝ := (4 * c ^ 2 - 4 * c * r - 1) / r ^ 2
    let w2 : ℝ := (2 * r - 2 * c) / r ^ 2
    have hx2_eq : (w1 + 2 * (lam.re / ‖lam‖) * (x1 - 2)) / ‖lam‖ = x2 := by
      dsimp [x2, x1, w1, c, r]; field_simp [hr_pos.ne']; ring
    have hw2_eq : (2 - x1) / ‖lam‖ = w2 := by
      dsimp [w2, x1, c, r]; field_simp [hr_pos.ne']
    have hx2_pos : 0 < x2 := div_pos (by nlinarith) (sq_pos_of_pos hr_pos)
    have run_3step : ∀ (x3 w3 : ℝ) (q2 : ℤ), q2 ∈ coeffE 2 →
        basisPt lam x3 w3 = (basisPt lam x2 w2 - (q2 : ℂ)) / lam → S x3 w3 → lam ∈ rootSet 2 := by
      intro x3 w3 q2 hq2 hstep2 hS3
      let x0 : ℕ → ℝ := fun n ↦ if n = 1 then x1 else if n = 2 then x2 else x3
      let w0 : ℕ → ℝ := fun n ↦ if n = 1 then w1 else if n = 2 then w2 else w3
      let q0 : ℕ → ℤ := fun n ↦ if n = 1 then 2 else q2
      refine mem_rootSet_of_inv_set_orbit hhi hlam0 3 (1 / r) S hS_bnd hS_step
        3 (by norm_num) q0 (fun j hj hlt ↦ by
          have : j = 1 ∨ j = 2 := by omega
          rcases this with rfl | rfl <;> [simp [q0, mem_coeffE_iff]; simpa [q0] using hq2])
        x0 w0 (by simp only [x0, w0, ↓reduceIte]; exact basisPt_one_div lam hlam0)
        (fun n hn hlt ↦ by
          have : n = 1 ∨ n = 2 := by omega
          rcases this with rfl | rfl
          · simp only [x0, w0, q0, ↓reduceIte]
            simpa [hx2_eq, hw2_eq] using (basisPt_sub_div lam hlam0 x1 w1 2).symm
          · simp only [x0, w0, q0, ↓reduceIte]; exact hstep2)
        (by simp only [x0, w0]; exact hS3)
    by_cases hx2_le1 : x2 ≤ 1
    · let x3 : ℝ := (w2 + 2 * c * x2) / r
      let w3 : ℝ := -x2 / r
      exact run_3step x3 w3 0 (by simp [mem_coeffE_iff])
        (by simpa [x3, w3] using (basisPt_sub_div lam hlam0 x2 w2 0).symm)
        (two_entry_le_one hr_pos hr_ge hc_ge hc1 rfl rfl rfl rfl hx2_pos hx2_le1)
    · push Not at hx2_le1
      by_cases hx2_le_cut : x2 ≤ 122 / 100
      · let x3 : ℝ := (w2 + 2 * c * x2) / r
        let w3 : ℝ := -x2 / r
        let x4 : ℝ := (w3 + 2 * c * x3) / r
        let w4 : ℝ := -x3 / r
        let x0 : ℕ → ℝ := fun n ↦
          if n = 1 then x1 else if n = 2 then x2 else if n = 3 then x3 else x4
        let w0 : ℕ → ℝ := fun n ↦
          if n = 1 then w1 else if n = 2 then w2 else if n = 3 then w3 else w4
        let q0 : ℕ → ℤ := fun n ↦ if n = 1 then 2 else 0
        exact mem_rootSet_of_inv_set_orbit hhi hlam0 3 (1 / r) S hS_bnd hS_step
          4 (by norm_num) q0 (fun j hj hlt ↦ by
            have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
            rcases this with rfl | rfl | rfl <;> simp [q0, mem_coeffE_iff])
          x0 w0 (by simp only [x0, w0, ↓reduceIte]; exact basisPt_one_div lam hlam0)
          (fun n hn hlt ↦ by
            have : n = 1 ∨ n = 2 ∨ n = 3 := by omega
            rcases this with rfl | rfl | rfl
            · simp only [x0, w0, q0, ↓reduceIte]
              simpa [hx2_eq, hw2_eq] using (basisPt_sub_div lam hlam0 x1 w1 2).symm
            · simp only [x0, w0, q0, ↓reduceIte]
              simpa [x3, w3] using (basisPt_sub_div lam hlam0 x2 w2 0).symm
            · simp only [x0, w0, q0, ↓reduceIte]
              simpa [x4, w4] using (basisPt_sub_div lam hlam0 x3 w3 0).symm)
          (by
            simp only [x0, w0]
            exact two_entry_mid (x2 := x2) (w2 := w2) (x3 := x3) (w3 := w3)
              (x4 := x4) (w4 := w4) hr_pos hr_ge hc_ge hc1 rfl rfl rfl rfl rfl rfl
              hx2_le1 hx2_le_cut)
      · push Not at hx2_le_cut
        let x3 : ℝ := (w2 + 2 * c * (x2 - 1)) / r
        let w3 : ℝ := -(x2 - 1) / r
        exact run_3step x3 w3 1 (by simp [mem_coeffE_iff])
          (by simpa [x3, w3] using (basisPt_sub_div lam hlam0 x2 w2 1).symm)
          (two_entry_hi hr_pos hr_ge hc_ge hc1 rfl rfl rfl rfl hx2_le_cut)

private lemma mem_rootSet_of_two_of_pow4 {lam : ℂ} (him : lam.im ≠ 0) (hhi : ‖lam‖ < 1)
    (hr4 : 4 ≤ 27 * ‖lam‖ ^ 4) :
    lam ∈ rootSet 2 := by
  by_cases hre : 0 ≤ lam.re
  · exact mem_rootSet_of_two_pos_re hre him hhi hr4
  · rw [rootSet_neg_mem]
    exact mem_rootSet_of_two_pos_re (by simp; linarith) (by simpa using him)
      (by simpa using hhi) (by simpa using hr4)

private lemma mem_rootSet_of_strict_annulus {M : ℕ} (hM : 1 ≤ M) {lam : ℂ}
    (hlo : 1 / Real.sqrt ((M : ℝ) + 1) < ‖lam‖) (hhi : ‖lam‖ < 1) :
    lam ∈ rootSet M := by
  by_cases him : lam.im = 0
  · exact mem_rootSet_of_real_of_inv_sqrt_le_norm hM him hlo.le hhi
  by_cases hgt2 : 1 / Real.sqrt 2 < ‖lam‖
  · exact rootSet_mono hM (mem_rootSet_one_of_inv_sqrt_lt hgt2 hhi)
  have hle2 : ‖lam‖ ≤ 1 / Real.sqrt 2 := not_lt.mp hgt2
  have hM2 : 2 ≤ M := by
    by_contra! hlt
    have hMeq : M = 1 := by omega
    subst hMeq; norm_num at hlo; rw [one_div] at hle2; linarith
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr (fun h0 ↦ him (by simp [h0]))
  have hlam_sq_half : ‖lam‖ ^ 2 ≤ 1 / 2 := by
    calc ‖lam‖ ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := pow_le_pow_left₀ hlam_pos.le hle2 2
      _ = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  rcases eq_or_lt_of_le (by exact_mod_cast hM2 : 2 ≤ M) with rfl | hM3
  · by_cases hr4 : 4 ≤ 27 * ‖lam‖ ^ 4
    · exact mem_rootSet_of_two_of_pow4 him hhi hr4
    · push Not at hr4
      refine mem_rootSet_of_jensen_sqrt_rat him hlo hhi (2 / 3) (by norm_num) (by norm_num)
        (by linarith) ?_
      have h4 : 1 + ((2 : ℕ) : ℝ) ^ 2 * (2 / 3) / (4 * (1 - 2 / 3)) = 3 := by norm_num
      rw [h4, lt_div_iff₀ (pow_pos hlam_pos 4)]; linarith
  · rcases eq_or_lt_of_le (by omega : 3 ≤ M) with rfl | hM4
    · by_cases hr4 : 72 ≤ 875 * ‖lam‖ ^ 4
      · have : 2 ≤ 7 * ‖lam‖ ^ 2 := by nlinarith [sq_nonneg ‖lam‖]
        exact mem_rootSet_of_ge_three_of_inv_sq le_rfl him hhi (by linarith)
      · push Not at hr4
        refine mem_rootSet_of_jensen_sqrt_rat him hlo hhi (3 / 5) (by norm_num) (by norm_num)
          (by linarith) ?_
        have h4 : 1 + ((3 : ℕ) : ℝ) ^ 2 * (3 / 5) / (4 * (1 - 3 / 5)) = 35 / 8 := by norm_num
        rw [h4, lt_div_iff₀ (pow_pos hlam_pos 4)]; linarith
    · by_cases hr4 : 1 ≤ ((M : ℝ) ^ 2 + 4) * ‖lam‖ ^ 4
      · have hM_real : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM4
        have h1 : 4 * ((M : ℝ) ^ 2 + 4) ≤ (2 * (M : ℝ) + 1) ^ 2 := by nlinarith
        have h4 : 4 ≤ (2 * (M : ℝ) + 1) ^ 2 * ‖lam‖ ^ 4 := by nlinarith [pow_nonneg hlam_pos.le 4]
        have h2 : 2 ≤ (2 * (M : ℝ) + 1) * ‖lam‖ ^ 2 := by
          nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * (M : ℝ) + 1) (sq_nonneg ‖lam‖)]
        exact mem_rootSet_of_ge_three_of_inv_sq (by omega) him hhi (by linarith)
      · push Not at hr4
        have hM_real : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM4
        have h4_lt : ‖lam‖ ^ 4 < 1 / 4 := by
          have : 4 ≤ (M : ℝ) ^ 2 + 4 := by nlinarith
          nlinarith [pow_pos hlam_pos 4]
        refine mem_rootSet_of_jensen_sqrt_rat him hlo hhi (1 / 2) (by norm_num) (by norm_num)
          (by nlinarith [sq_nonneg ‖lam‖]) ?_
        have h4 : 1 + (M : ℝ) ^ 2 * (1 / 2) / (4 * (1 - 1 / 2)) = ((M : ℝ) ^ 2 + 4) / 4 := by ring
        rw [h4, lt_div_iff₀ (pow_pos hlam_pos 4)]; linarith

/-- **Annulus Containment in the Root Set**.
For every integer $M \ge 1$ and every $\lambda \in \mathbb{C}$ satisfying
$(M + 1)^{-1/2} \le \|\lambda\| < 1$, we have $\lambda \in \mathcal{M}_M$. -/
theorem mem_rootSet_of_inv_sqrt_le_norm {M : ℕ} (hM : 1 ≤ M) {lam : ℂ}
    (hlo : 1 / Real.sqrt ((M : ℝ) + 1) ≤ ‖lam‖) (hhi : ‖lam‖ < 1) :
    lam ∈ rootSet M :=
  mem_rootSet_of_forall_lt (fun _ hlt1 hlt2 ↦ mem_rootSet_of_strict_annulus hM hlt1 hlt2) hlo hhi

/-- **Boundary Modulus Upper Bound**.
For every integer $M \ge 1$ and every relative boundary parameter
$\lambda \in \partial \mathcal{M}_M$, we have $\|\lambda\| \le (M + 1)^{-1/2}$. -/
theorem norm_le_inv_sqrt_of_mem_boundaryM {M : ℕ} (hM : 1 ≤ M) {lam : ℂ}
    (hlam : lam ∈ boundaryM M) :
    ‖lam‖ ≤ 1 / Real.sqrt ((M : ℝ) + 1) :=
  norm_le_inv_sqrt_of_annulus (fun _ hlo hhi ↦ mem_rootSet_of_inv_sqrt_le_norm hM hlo hhi) hlam

end ComplexAnnulusAndMainTheorems

end Papers.arxiv_2610_36279

end

