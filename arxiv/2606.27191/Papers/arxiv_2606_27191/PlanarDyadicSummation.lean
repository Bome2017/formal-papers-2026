module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Terence L. J. Harris, Pertti Mattila, "On
   the parabolic Hausdorff dimension of orthogonal projections", arXiv:2606.27191,
   https://arxiv.org/abs/2606.27191. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27191.PlanarFourierReduction

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 6 Four-Case Dyadic Summation and Grassmannian Collar Energy Finiteness

Completes the planar projection energy argument for $n = 2$, $m = 2$ under standard Lean axioms by
performing the four-case dyadic summation over parabolic and Euclidean scales (`k`, `ℓ`, `ℓ'`) for
compactly supported Frostman measures with `parabolicGrowth α μ ≤ 1` (`2 < α < 3`), and combining
this growth bound with the Grassmannian-to-sphere collar reduction, Gaussian Schwartz mollification,
and dyadic frequency-box decomposition to prove finiteness of the collar parabolic $s$-energy
integral for $2 < s < α < 3$.

## Main declarations

- `Papers.arxiv_2606_27191.lintegral_planarSphereCollar_planarFreqBox_growth_le`: polynomial
  times exponential growth bound `(j : ℝ) ^ 4 * 2 ^ (j * (3 - α))` on the spherical-collar
  frequency-box $L^2$ Fourier integral for `2 < α < 3` and `1 ≤ j`.
- `Papers.arxiv_2606_27191.lintegral_planarGrassmannianCollar_parabolicEnergy_lt_top`: finiteness
  of `∫⁻ P in planarGrassmannianCollar ε, parabolicEnergy s (μ.map P.1) ∂γ_{3, 2}` for
  `2 < s < α < 3` and `ε > 0`.

## Source correspondence

- `main.tex` (`arXiv:2606.27191`): Section 6 (`lines 660–795`),
  `\eqref{required}`, `\eqref{lowkbound}`, `\eqref{highkbound}`, `\eqref{highkboundell1}`,
  `\eqref{highkboundell2}`, `\eqref{subcaseeasy}`, `\eqref{subcasehard}`, `\eqref{edgecase}`,
  `\eqref{nonedge}`, `\eqref{bigoh}`, and `\eqref{energybound}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_27191

open Filter MeasureTheory Metric Module ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)
private abbrev Euc2 := EuclideanSpace ℝ (Fin 2)
private abbrev Sph3 := sphere (0 : Euc3) 1
local notation "σ[" d "]" =>
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))

/-! ### 1. Dyadic Shell, Product Cylinder, and Finite-Union Helpers -/

section Helpers

private lemma le_of_sq_le_sq_pds {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (le_abs_self a).trans (abs_of_nonneg hb ▸ sq_le_sq.mp h)

private lemma two_zpow_eq_rpow (m : ℤ) : (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℝ) :=
  (Real.rpow_intCast 2 m).symm

private lemma two_pow_eq_rpow (n : ℕ) : (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) :=
  (Real.rpow_natCast 2 n).symm

private lemma two_rpow_le {x y : ℝ} (h : x ≤ y) : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ y :=
  Real.rpow_le_rpow_of_exponent_le one_le_two h

private lemma two_rpow_sq (x : ℝ) : ((2 : ℝ) ^ x) ^ 2 = (2 : ℝ) ^ (2 * x) := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul two_pos.le]
  push_cast; ring_nf

private lemma two_mul_two_rpow (x : ℝ) : (2 : ℝ) * (2 : ℝ) ^ x = (2 : ℝ) ^ (x + 1) := by
  nth_rw 1 [← Real.rpow_one (2 : ℝ)]
  rw [← Real.rpow_add two_pos, add_comm]

private lemma four_mul_two_rpow (x : ℝ) : (4 : ℝ) * (2 : ℝ) ^ x = (2 : ℝ) ^ (x + 2) := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add two_pos, add_comm]

private lemma sixtyfour_mul_two_rpow (x : ℝ) : (64 : ℝ) * (2 : ℝ) ^ x = (2 : ℝ) ^ (x + 6) := by
  rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) by norm_num, ← Real.rpow_add two_pos, add_comm]

private lemma inv_two_zpow (m : ℤ) : ((2 : ℝ) ^ m)⁻¹ = (2 : ℝ) ^ (-(m : ℝ)) := by
  rw [two_zpow_eq_rpow, ← Real.rpow_neg two_pos.le]

private lemma norm_le_parabolicNorm_of_le_one_pds {p : Euc3} (hp : parabolicNorm p ≤ 1) :
    ‖p‖ ≤ parabolicNorm p := by
  have ht1 : |timePart p| ≤ 1 := by
    have := abs_timePart_le_parabolicNorm_sq p
    nlinarith [parabolicNorm_nonneg p]
  have ht_sq : (timePart p) ^ 2 ≤ |timePart p| := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (timePart p)]
  refine le_of_sq_le_sq_pds (parabolicNorm_nonneg p) ?_
  rw [norm_sq_eq_spatial_add_time, parabolicNorm_sq]
  linarith

private lemma exists_zpow_shell_nat (t : ℝ) :
    ∀ (n : ℕ) (a : ℤ), (2 : ℝ) ^ a ≤ t → t < (2 : ℝ) ^ (a + (n : ℤ) + 1) →
      ∃ m ∈ Finset.Icc a (a + n), (2 : ℝ) ^ m ≤ t ∧ t < (2 : ℝ) ^ (m + 1)
  | 0, a, ha, hb =>
    ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, by simp⟩, ha, by simpa using hb⟩
  | n + 1, a, ha, hb => by
    by_cases hlt : t < (2 : ℝ) ^ (a + (n : ℤ) + 1)
    · obtain ⟨m, hm, h1, h2⟩ := exists_zpow_shell_nat t n a ha hlt
      rw [Finset.mem_Icc] at hm
      exact ⟨m, Finset.mem_Icc.mpr ⟨hm.1, hm.2.trans (by omega)⟩, h1, h2⟩
    · refine ⟨a + ((n + 1 : ℕ) : ℤ), Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_, hb⟩
      push Not at hlt
      convert hlt using 2
      push_cast; ring

private lemma exists_zpow_shell_Icc (a b : ℤ) (hab : a ≤ b) {t : ℝ}
    (ha : (2 : ℝ) ^ a ≤ t) (hb : t < (2 : ℝ) ^ (b + 1)) :
    ∃ m ∈ Finset.Icc a b, (2 : ℝ) ^ m ≤ t ∧ t < (2 : ℝ) ^ (m + 1) := by
  have hba : a + ((b - a).toNat : ℤ) = b := by omega
  have hb' : t < (2 : ℝ) ^ (a + ((b - a).toNat : ℤ) + 1) := by rw [hba]; exact hb
  obtain ⟨m, hm, h1, h2⟩ := exists_zpow_shell_nat t (b - a).toNat a ha hb'
  rw [hba] at hm
  exact ⟨m, hm, h1, h2⟩

private lemma prod_cylinder_measure_le {α : ℝ} (μ : Measure Euc3) [IsFiniteMeasure μ]
    (hgrowth : parabolicGrowth α μ ≤ 1) {r R : ℝ} (hr : 0 < r) (hrR : r ^ 2 ≤ R) :
    (μ.prod μ) {p : Euc3 × Euc3 | ‖spatialPart (p.1 - p.2)‖ ≤ r ∧ |timePart (p.1 - p.2)| ≤ R} ≤
      ENNReal.ofReal (μ.real Set.univ * (4 * (2 : ℝ) ^ α * (R / r ^ 2) * r ^ α)) := by
  let S : Set (Euc3 × Euc3) :=
    {p | ‖spatialPart (p.1 - p.2)‖ ≤ r ∧ |timePart (p.1 - p.2)| ≤ R}
  have hS : MeasurableSet S :=
    ((isClosed_le ((spatialPart (n := 2)).continuous.comp
        (continuous_fst.sub continuous_snd)).norm continuous_const).inter
      (isClosed_le ((timePart (n := 2)).continuous.comp
        (continuous_fst.sub continuous_snd)).abs continuous_const)).measurableSet
  change (μ.prod μ) S ≤ _
  rw [Measure.prod_apply hS]
  have hinner : ∀ x : Euc3,
      μ (Prod.mk x ⁻¹' S) ≤ ENNReal.ofReal (4 * (2 : ℝ) ^ α * (R / r ^ 2) * r ^ α) := by
    intro x
    have hpre : Prod.mk x ⁻¹' S =
        {y : Euc3 | ‖spatialPart (y - x)‖ ≤ r ∧ |timePart (y - x)| ≤ R} := by
      ext y; simp only [mem_preimage, mem_ofPred_eq, S]
      rw [← neg_sub y x, map_neg, norm_neg, map_neg, abs_neg]
    rw [hpre]
    exact measure_cylinder_le_of_parabolicGrowth μ hgrowth x hr hrR
  have hR0 : 0 ≤ R := (sq_nonneg r).trans hrR
  refine (lintegral_mono hinner).trans_eq ?_
  rw [lintegral_const, ← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ), ← Measure.real_def,
    ← ENNReal.ofReal_mul (by positivity), mul_comm]

private lemma setLIntegral_union_le {β : Type*} [MeasurableSpace β]
    (ν : Measure β) (f : β → ℝ≥0∞) (A B : Set β) :
    ∫⁻ x in A ∪ B, f x ∂ν ≤ (∫⁻ x in A, f x ∂ν) + ∫⁻ x in B, f x ∂ν :=
  (lintegral_mono' (Measure.restrict_union_le A B) le_rfl).trans_eq
    (lintegral_add_measure _ _ _)

private lemma setLIntegral_biUnion_finset_le {β ι : Type*} [MeasurableSpace β]
    (ν : Measure β) (f : β → ℝ≥0∞) (s : Finset ι) (T : ι → Set β) :
    ∫⁻ x in ⋃ i ∈ s, T i, f x ∂ν ≤ ∑ i ∈ s, ∫⁻ x in T i, f x ∂ν := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (setLIntegral_union_le ν f (T a) (⋃ i ∈ s, T i)).trans (add_le_add le_rfl ih)

private lemma setLIntegral_le_of_bound_of_measure_le {β : Type*} [MeasurableSpace β]
    (ν : Measure β) {T : Set β} (hT : MeasurableSet T) {f : β → ℝ≥0∞}
    {A B : ℝ} (hA : 0 ≤ A) (hf : ∀ p ∈ T, f p ≤ ENNReal.ofReal A)
    (hmeas : ν T ≤ ENNReal.ofReal B) :
    ∫⁻ p in T, f p ∂ν ≤ ENNReal.ofReal (A * B) := by
  calc ∫⁻ p in T, f p ∂ν
      ≤ ∫⁻ _p in T, ENNReal.ofReal A ∂ν := setLIntegral_mono' hT hf
    _ = ENNReal.ofReal A * ν T := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal B := by gcongr
    _ = ENNReal.ofReal (A * B) := (ENNReal.ofReal_mul hA).symm

private lemma setLIntegral_biUnion_const_le {β ι : Type*} [MeasurableSpace β]
    (ν : Measure β) (f : β → ℝ≥0∞) (s : Finset ι) (T : ι → Set β)
    {M : ℝ} (hterm : ∀ i ∈ s, ∫⁻ p in T i, f p ∂ν ≤ ENNReal.ofReal M) :
    ∫⁻ p in ⋃ i ∈ s, T i, f p ∂ν ≤ ENNReal.ofReal ((s.card : ℝ) * M) := by
  calc ∫⁻ p in ⋃ i ∈ s, T i, f p ∂ν
      ≤ ∑ i ∈ s, ∫⁻ p in T i, f p ∂ν := setLIntegral_biUnion_finset_le ν f s T
    _ ≤ ∑ _i ∈ s, ENNReal.ofReal M := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal ((s.card : ℝ) * M) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

end Helpers

/-! ### 2. Dyadic Shells, Frame Integrals, and Support Decomposition -/

section ShellsAndFrame

private def collarOscBound (ε : ℝ) (j : ℕ) (z : Euc3) : ℝ≥0∞ :=
  ENNReal.ofReal (4 * ∫ v in planarSphereCollar ε,
    (max ((2 : ℝ) ^ (-(j : ℤ))) |⟪z, frameV1 v.1⟫_ℝ|)⁻¹ *
      (max ((2 : ℝ) ^ (-(2 * j : ℤ))) |⟪z, frameV2 v.1⟫_ℝ|)⁻¹ ∂σ[3])

private def parShell (μ : Measure Euc3) (k : ℕ) : Set (Euc3 × Euc3) :=
  {p | p.1 ∈ Measure.support μ ∧ p.2 ∈ Measure.support μ ∧ p.1 ≠ p.2 ∧
    (2 : ℝ) ^ (-(k : ℤ)) ≤ parabolicNorm (p.1 - p.2) ∧
      parabolicNorm (p.1 - p.2) < (2 : ℝ) ^ (-(k : ℤ) + 1)}

private def eucShell (μ : Measure Euc3) (k ℓ : ℕ) : Set (Euc3 × Euc3) :=
  {p | p ∈ parShell μ k ∧
    (2 : ℝ) ^ (-(k : ℤ) - (ℓ : ℤ)) ≤ ‖p.1 - p.2‖ ∧
      ‖p.1 - p.2‖ < (2 : ℝ) ^ (-(k : ℤ) - (ℓ : ℤ) + 1)}

private def hardShell (μ : Measure Euc3) (k : ℕ) : Set (Euc3 × Euc3) :=
  {p | p ∈ parShell μ k ∧ ‖p.1 - p.2‖ < (2 : ℝ) ^ (-(2 * k : ℤ) + 3)}

private def edgeShell (μ : Measure Euc3) (j k : ℕ) : Set (Euc3 × Euc3) :=
  {p | p ∈ hardShell μ k ∧ ‖spatialPart (p.1 - p.2)‖ ≤ (2 : ℝ) ^ (-(j : ℤ))}

private def nonedgeShell (μ : Measure Euc3) (k ℓ' : ℕ) : Set (Euc3 × Euc3) :=
  {p | p ∈ hardShell μ k ∧
    (2 : ℝ) ^ (-(2 * k : ℤ) + 2 - (ℓ' : ℤ)) ≤ ‖spatialPart (p.1 - p.2)‖ ∧
      ‖spatialPart (p.1 - p.2)‖ < (2 : ℝ) ^ (-(2 * k : ℤ) + 3 - (ℓ' : ℤ))}

private lemma measurableSet_parShell (μ : Measure Euc3) (k : ℕ) :
    MeasurableSet (parShell μ k) := by
  have hm_s : MeasurableSet (Measure.support μ) := Measure.isClosed_support.measurableSet
  have hm_ne : MeasurableSet {p : Euc3 × Euc3 | p.1 ≠ p.2} :=
    (isClosed_eq continuous_fst continuous_snd).isOpen_compl.measurableSet
  have hc_pn : Continuous fun p : Euc3 × Euc3 ↦ parabolicNorm (p.1 - p.2) :=
    (continuous_parabolicNorm 2).comp (continuous_fst.sub continuous_snd)
  exact (hm_s.preimage measurable_fst).inter
    ((hm_s.preimage measurable_snd).inter
      (hm_ne.inter ((isClosed_le continuous_const hc_pn).measurableSet.inter
        (isOpen_lt hc_pn continuous_const).measurableSet)))

private lemma measurableSet_eucShell (μ : Measure Euc3) (k ℓ : ℕ) :
    MeasurableSet (eucShell μ k ℓ) :=
  (measurableSet_parShell μ k).inter
    ((isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm).measurableSet.inter
      (isOpen_lt (continuous_fst.sub continuous_snd).norm continuous_const).measurableSet)

private lemma measurableSet_hardShell (μ : Measure Euc3) (k : ℕ) :
    MeasurableSet (hardShell μ k) :=
  (measurableSet_parShell μ k).inter
    (isOpen_lt (continuous_fst.sub continuous_snd).norm continuous_const).measurableSet

private lemma measurableSet_edgeShell (μ : Measure Euc3) (j k : ℕ) :
    MeasurableSet (edgeShell μ j k) :=
  (measurableSet_hardShell μ k).inter
    (isClosed_le ((spatialPart (n := 2)).continuous.comp
      (continuous_fst.sub continuous_snd)).norm continuous_const).measurableSet

private lemma measurableSet_nonedgeShell (μ : Measure Euc3) (k ℓ' : ℕ) :
    MeasurableSet (nonedgeShell μ k ℓ') :=
  have hc : Continuous fun p : Euc3 × Euc3 ↦ ‖spatialPart (p.1 - p.2)‖ :=
    ((spatialPart (n := 2)).continuous.comp (continuous_fst.sub continuous_snd)).norm
  (measurableSet_hardShell μ k).inter
    ((isClosed_le continuous_const hc).measurableSet.inter
      (isOpen_lt hc continuous_const).measurableSet)

private lemma measurable_inner_frame_pds (z : Euc3) {F : Euc3 → Euc3} (hF : Measurable F) :
    Measurable fun v : Sph3 ↦ |⟪z, F v.1⟫_ℝ| := by
  have heq : (fun v : Sph3 ↦ ⟪z, F v.1⟫_ℝ) =
      fun v ↦ ⟪spatialPart z, spatialPart (F v.1)⟫_ℝ + timePart z * timePart (F v.1) :=
    funext fun v ↦ inner_eq_spatial_add_time _ _
  have hsp : Measurable fun v : Sph3 ↦ ⟪z, F v.1⟫_ℝ := by
    rw [heq]
    have hFv : Measurable fun v : Sph3 ↦ F v.1 := hF.comp continuous_subtype_val.measurable
    exact (((continuous_const.inner (spatialPart (n := 2)).continuous).measurable).comp hFv).add
      (measurable_const.mul ((timePart (n := 2)).continuous.measurable.comp hFv))
  exact continuous_abs.measurable.comp hsp

private lemma collarOscBound_le_of_V12 {ε C₁ : ℝ}
    (hV12 : ∀ (j : ℕ), 1 ≤ j → ∀ (z : Euc3), spatialPart z ≠ 0 → ‖z‖ ≤ 2 →
      ∫ v in planarSphereCollar ε,
          (max ((2 : ℝ) ^ (-(j : ℤ))) |⟪z, frameV1 v.1⟫_ℝ|)⁻¹ *
            (max ((2 : ℝ) ^ (-(2 * j : ℤ))) |⟪z, frameV2 v.1⟫_ℝ|)⁻¹ ∂σ[3] ≤
        C₁ * (j : ℝ) ^ 2 * ‖spatialPart z‖⁻¹ * ‖z‖⁻¹)
    {j : ℕ} (hj : 1 ≤ j) {z : Euc3} (hsp : spatialPart z ≠ 0) (hz2 : ‖z‖ ≤ 2) :
    collarOscBound ε j z ≤ ENNReal.ofReal (4 * C₁ * (j : ℝ) ^ 2 * ‖spatialPart z‖⁻¹ * ‖z‖⁻¹) :=
  ENNReal.ofReal_le_ofReal <|
    (mul_le_mul_of_nonneg_left (hV12 j hj z hsp hz2) (by norm_num)).trans_eq (by ring)

private lemma collarOscBound_le_of_V2 {ε C₂ : ℝ}
    (hV2 : ∀ (j : ℕ), 1 ≤ j → ∀ (z : Euc3), z ≠ 0 → ‖z‖ ≤ 2 →
      ∫ v in planarSphereCollar ε,
          (max ((2 : ℝ) ^ (-(2 * j : ℤ))) |⟪z, frameV2 v.1⟫_ℝ|)⁻¹ ∂σ[3] ≤
        C₂ * (j : ℝ) * ‖z‖⁻¹)
    {j : ℕ} (hj : 1 ≤ j) {z : Euc3} (hz0 : z ≠ 0) (hz2 : ‖z‖ ≤ 2) :
    collarOscBound ε j z ≤ ENNReal.ofReal (4 * C₂ * (j : ℝ) * (2 : ℝ) ^ j * ‖z‖⁻¹) := by
  have : Nontrivial Euc3 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  let σS : Measure Sph3 := (σ[3]).restrict (planarSphereCollar ε)
  have : IsFiniteMeasure σS := inferInstance
  let f₁ : Sph3 → ℝ := fun v ↦
    (max ((2 : ℝ) ^ (-(j : ℤ))) |⟪z, frameV1 v.1⟫_ℝ|)⁻¹ *
      (max ((2 : ℝ) ^ (-(2 * j : ℤ))) |⟪z, frameV2 v.1⟫_ℝ|)⁻¹
  let f₂ : Sph3 → ℝ := fun v ↦
    (2 : ℝ) ^ j * (max ((2 : ℝ) ^ (-(2 * j : ℤ))) |⟪z, frameV2 v.1⟫_ℝ|)⁻¹
  have hm1 := measurable_inner_frame_pds z measurable_frameV1
  have hm2 := measurable_inner_frame_pds z measurable_frameV2
  have hf1_int : Integrable f₁ σS :=
    Integrable.of_bound
      (((measurable_const.max hm1).inv).mul ((measurable_const.max hm2).inv)).aestronglyMeasurable
      ((2 : ℝ) ^ (3 * j)) (ae_of_all _ fun v ↦ by
        have h1 : 0 ≤ (max ((2 : ℝ) ^ (-(j : ℤ))) |⟪z, frameV1 v.1⟫_ℝ|)⁻¹ :=
          inv_nonneg.mpr (le_max_of_le_left (by positivity))
        have h2 : 0 ≤ (max ((2 : ℝ) ^ (-(2 * j : ℤ))) |⟪z, frameV2 v.1⟫_ℝ|)⁻¹ :=
          inv_nonneg.mpr (le_max_of_le_left (by positivity))
        rw [Real.norm_of_nonneg (mul_nonneg h1 h2)]
        have hb1 : (max ((2 : ℝ) ^ (-(j : ℤ))) |⟪z, frameV1 v.1⟫_ℝ|)⁻¹ ≤ (2 : ℝ) ^ j :=
          (inv_anti₀ (by positivity) (le_max_left _ _)).trans_eq
            (by rw [zpow_neg, zpow_natCast, inv_inv])
        have hb2 : (max ((2 : ℝ) ^ (-(2 * j : ℤ))) |⟪z, frameV2 v.1⟫_ℝ|)⁻¹ ≤ (2 : ℝ) ^ (2 * j) :=
          (inv_anti₀ (by positivity) (le_max_left _ _)).trans_eq
            (by rw [zpow_neg, inv_inv]; norm_cast)
        exact (mul_le_mul hb1 hb2 h2 (by positivity)).trans_eq
          (by rw [← pow_add, show j + 2 * j = 3 * j by ring]))
  have hf2_int : Integrable f₂ σS :=
    Integrable.of_bound
      (measurable_const.mul (measurable_const.max hm2).inv).aestronglyMeasurable
      ((2 : ℝ) ^ (3 * j)) (ae_of_all _ fun v ↦ by
        have h2 : 0 ≤ (max ((2 : ℝ) ^ (-(2 * j : ℤ))) |⟪z, frameV2 v.1⟫_ℝ|)⁻¹ :=
          inv_nonneg.mpr (le_max_of_le_left (by positivity))
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) h2)]
        have hb2 : (max ((2 : ℝ) ^ (-(2 * j : ℤ))) |⟪z, frameV2 v.1⟫_ℝ|)⁻¹ ≤ (2 : ℝ) ^ (2 * j) :=
          (inv_anti₀ (by positivity) (le_max_left _ _)).trans_eq
            (by rw [zpow_neg, inv_inv]; norm_cast)
        exact (mul_le_mul_of_nonneg_left hb2 (by positivity)).trans_eq
          (by rw [← pow_add, show j + 2 * j = 3 * j by ring]))
  have hmono : ∫ v in planarSphereCollar ε, f₁ v ∂σ[3] ≤
      ∫ v in planarSphereCollar ε, f₂ v ∂σ[3] := by
    refine integral_mono hf1_int hf2_int fun v ↦ ?_
    have h2 : 0 ≤ (max ((2 : ℝ) ^ (-(2 * j : ℤ))) |⟪z, frameV2 v.1⟫_ℝ|)⁻¹ :=
      inv_nonneg.mpr (le_max_of_le_left (by positivity))
    have hb1 : (max ((2 : ℝ) ^ (-(j : ℤ))) |⟪z, frameV1 v.1⟫_ℝ|)⁻¹ ≤ (2 : ℝ) ^ j :=
      (inv_anti₀ (by positivity) (le_max_left _ _)).trans_eq
        (by rw [zpow_neg, zpow_natCast, inv_inv])
    exact mul_le_mul_of_nonneg_right hb1 h2
  have hconst : ∫ v in planarSphereCollar ε, f₂ v ∂σ[3] =
      (2 : ℝ) ^ j * ∫ v in planarSphereCollar ε,
        (max ((2 : ℝ) ^ (-(2 * j : ℤ))) |⟪z, frameV2 v.1⟫_ℝ|)⁻¹ ∂σ[3] :=
    integral_const_mul ((2 : ℝ) ^ j) _
  refine ENNReal.ofReal_le_ofReal ?_
  calc 4 * ∫ v in planarSphereCollar ε, f₁ v ∂σ[3]
      ≤ 4 * ((2 : ℝ) ^ j * ∫ v in planarSphereCollar ε,
          (max ((2 : ℝ) ^ (-(2 * j : ℤ))) |⟪z, frameV2 v.1⟫_ℝ|)⁻¹ ∂σ[3]) := by
        gcongr; exact hmono.trans_eq hconst
    _ ≤ 4 * ((2 : ℝ) ^ j * (C₂ * (j : ℝ) * ‖z‖⁻¹)) := by
        gcongr; exact hV2 j hj z hz0 hz2
    _ = 4 * C₂ * (j : ℝ) * (2 : ℝ) ^ j * ‖z‖⁻¹ := by ring

private lemma norm_sub_le_of_mem_closedBall {μ : Measure Euc3}
    (hsupp : Measure.support μ ⊆ Metric.closedBall 0 (1 / 16)) {p : Euc3 × Euc3}
    (hp1 : p.1 ∈ Measure.support μ) (hp2 : p.2 ∈ Measure.support μ) :
    ‖p.1 - p.2‖ ≤ 1 / 8 := by
  have h1 : ‖p.1‖ ≤ 1 / 16 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hsupp hp1
  have h2 : ‖p.2‖ ≤ 1 / 16 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hsupp hp2
  exact (norm_sub_le p.1 p.2).trans (by linarith)

private lemma parabolicNorm_lt_one_of_mem_closedBall {μ : Measure Euc3}
    (hsupp : Measure.support μ ⊆ Metric.closedBall 0 (1 / 16)) {p : Euc3 × Euc3}
    (hp1 : p.1 ∈ Measure.support μ) (hp2 : p.2 ∈ Measure.support μ) :
    parabolicNorm (p.1 - p.2) < 1 := by
  have hnorm : ‖p.1 - p.2‖ ≤ 1 / 8 := norm_sub_le_of_mem_closedBall hsupp hp1 hp2
  have hsp : ‖spatialPart (p.1 - p.2)‖ ≤ 1 / 8 := (norm_spatialPart_le _).trans hnorm
  have htm : |timePart (p.1 - p.2)| ≤ 1 / 8 := (abs_timePart_le _).trans hnorm
  refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
  rw [parabolicNorm_sq, one_pow]
  nlinarith [norm_nonneg (spatialPart (p.1 - p.2))]

private lemma parShell_bounds {μ : Measure Euc3}
    (hsupp : Measure.support μ ⊆ Metric.closedBall 0 (1 / 16))
    {k : ℕ} {p : Euc3 × Euc3} (hp : p ∈ parShell μ k) :
    p.1 - p.2 ≠ 0 ∧ ‖p.1 - p.2‖ ≤ 2 ∧ parabolicNorm (p.1 - p.2) < 1 ∧
      (2 : ℝ) ^ (-(2 * k : ℤ) - 2) ≤ ‖p.1 - p.2‖ ∧
      ‖p.1 - p.2‖ < (2 : ℝ) ^ (-(k : ℤ) + 1) ∧
      |timePart (p.1 - p.2)| < 4 * (2 : ℝ) ^ (-(2 * k : ℤ)) := by
  rcases hp with ⟨hp1, hp2, hne, hlo, hhi⟩
  set z := p.1 - p.2
  have hz0 : z ≠ 0 := sub_ne_zero.mpr hne
  have hz_norm : ‖z‖ ≤ 1 / 8 := norm_sub_le_of_mem_closedBall hsupp hp1 hp2
  have hz2 : ‖z‖ ≤ 2 := hz_norm.trans (by norm_num)
  have hpn1 : parabolicNorm z < 1 := parabolicNorm_lt_one_of_mem_closedBall hsupp hp1 hp2
  have hnz_pn : ‖z‖ ≤ parabolicNorm z := norm_le_parabolicNorm_of_le_one_pds hpn1.le
  have hnz_hi : ‖z‖ < (2 : ℝ) ^ (-(k : ℤ) + 1) := hnz_pn.trans_lt hhi
  have hnz_lo : (2 : ℝ) ^ (-(2 * k : ℤ) - 2) ≤ ‖z‖ := by
    have hsq : (2 : ℝ) ^ (-(2 * k : ℤ)) ≤ parabolicNorm z ^ 2 := by
      have h1 : ((2 : ℝ) ^ (-(k : ℤ))) ^ 2 = (2 : ℝ) ^ (-(2 * k : ℤ)) := by
        rw [two_zpow_eq_rpow, two_rpow_sq, two_zpow_eq_rpow]
        congr 1; push_cast; ring
      exact h1 ▸ pow_le_pow_left₀ (by positivity) hlo 2
    have hsp_sq : ‖spatialPart z‖ ^ 2 ≤ ‖z‖ := by
      have hsp1 : ‖spatialPart z‖ ≤ ‖z‖ := norm_spatialPart_le z
      have hz1 : ‖z‖ ≤ 1 := hz_norm.trans (by norm_num)
      nlinarith [norm_nonneg (spatialPart z)]
    have htm_le : |timePart z| ≤ ‖z‖ := abs_timePart_le z
    have h2nz : (2 : ℝ) ^ (-(2 * k : ℤ)) ≤ 2 * ‖z‖ := by
      rw [parabolicNorm_sq] at hsq; linarith
    have hpow : (2 : ℝ) ^ (-(2 * k : ℤ) - 2) ≤ (2 : ℝ) ^ (-(2 * k : ℤ) - 1) := by
      rw [two_zpow_eq_rpow, two_zpow_eq_rpow]
      exact two_rpow_le (by push_cast; linarith)
    have hdiv : (2 : ℝ) ^ (-(2 * k : ℤ) - 1) = (2 : ℝ) ^ (-(2 * k : ℤ)) / 2 := by
      rw [two_zpow_eq_rpow, two_zpow_eq_rpow,
        show ((-(2 * k : ℤ) - 1 : ℤ) : ℝ) = ((-(2 * k : ℤ) : ℤ) : ℝ) - 1 by push_cast; ring,
        Real.rpow_sub two_pos, Real.rpow_one]
    linarith
  have htm_hi : |timePart z| < 4 * (2 : ℝ) ^ (-(2 * k : ℤ)) := by
    have h1 := abs_timePart_le_parabolicNorm_sq z
    have h2 : parabolicNorm z ^ 2 < ((2 : ℝ) ^ (-(k : ℤ) + 1)) ^ 2 :=
      pow_lt_pow_left₀ hhi (parabolicNorm_nonneg z) two_ne_zero
    have h3 : ((2 : ℝ) ^ (-(k : ℤ) + 1)) ^ 2 = 4 * (2 : ℝ) ^ (-(2 * k : ℤ)) := by
      rw [two_zpow_eq_rpow, two_rpow_sq, two_zpow_eq_rpow, four_mul_two_rpow]
      congr 1; push_cast; ring
    exact h1.trans_lt (h2.trans_eq h3)
  exact ⟨hz0, hz2, hpn1, hnz_lo, hnz_hi, htm_hi⟩

private lemma parShell_mem_eucShell {μ : Measure Euc3}
    (hsupp : Measure.support μ ⊆ Metric.closedBall 0 (1 / 16))
    {k : ℕ} {p : Euc3 × Euc3} (hp : p ∈ parShell μ k) :
    ∃ ℓ ∈ Finset.Icc 0 (k + 2), p ∈ eucShell μ k ℓ := by
  obtain ⟨_, _, _, hnz_lo, hnz_hi, _⟩ := parShell_bounds hsupp hp
  obtain ⟨m, hm, hm1, hm2⟩ :=
    exists_zpow_shell_Icc (-(2 * k : ℤ) - 2) (-(k : ℤ)) (by omega) hnz_lo hnz_hi
  rw [Finset.mem_Icc] at hm
  refine ⟨(-(k : ℤ) - m).toNat, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, hp, ?_, ?_⟩
  · convert hm1 using 2; omega
  · convert hm2 using 2; omega

private lemma eucShell_spatialPart_ge_of_add_three_le {μ : Measure Euc3}
    (hsupp : Measure.support μ ⊆ Metric.closedBall 0 (1 / 16)) {k ℓ : ℕ}
    (hℓk : ℓ + 3 ≤ k) {p : Euc3 × Euc3} (hp : p ∈ eucShell μ k ℓ) :
    (√3 / 2) * ‖p.1 - p.2‖ ≤ ‖spatialPart (p.1 - p.2)‖ ∧ spatialPart (p.1 - p.2) ≠ 0 := by
  obtain ⟨hz0, _, _, _, _, htm_hi⟩ := parShell_bounds hsupp hp.1
  set z := p.1 - p.2
  have hpow_le : 4 * (2 : ℝ) ^ (-(2 * k : ℤ)) ≤ (2 : ℝ) ^ (-(k : ℤ) - (ℓ : ℤ) - 1) := by
    rw [two_zpow_eq_rpow, four_mul_two_rpow, two_zpow_eq_rpow]
    exact two_rpow_le (by push_cast; linarith [show (ℓ : ℝ) + 3 ≤ (k : ℝ) by exact_mod_cast hℓk])
  have htm_le : |timePart z| ≤ (1 / 2) * ‖z‖ := by
    have hdiv : (2 : ℝ) ^ (-(k : ℤ) - (ℓ : ℤ) - 1) = (1 / 2) * (2 : ℝ) ^ (-(k : ℤ) - (ℓ : ℤ)) := by
      rw [two_zpow_eq_rpow, two_zpow_eq_rpow,
        show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add two_pos]
      congr 1; push_cast; ring
    exact htm_hi.le.trans (hpow_le.trans (hdiv ▸ mul_le_mul_of_nonneg_left hp.2.1 (by norm_num)))
  have hsq : ((√3 / 2) * ‖z‖) ^ 2 ≤ ‖spatialPart z‖ ^ 2 := by
    have htm_sq : (timePart z) ^ 2 ≤ (1 / 4) * (‖spatialPart z‖ ^ 2 + (timePart z) ^ 2) := by
      rw [← norm_sq_eq_spatial_add_time z]
      calc (timePart z) ^ 2 = |timePart z| ^ 2 := (sq_abs _).symm
        _ ≤ ((1 / 2) * ‖z‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) htm_le 2
        _ = (1 / 4) * ‖z‖ ^ 2 := by ring
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), norm_sq_eq_spatial_add_time z]
    norm_num; linarith
  have hsp_ge : (√3 / 2) * ‖z‖ ≤ ‖spatialPart z‖ := le_of_sq_le_sq_pds (norm_nonneg _) hsq
  have hsp_pos : 0 < ‖spatialPart z‖ :=
    lt_of_lt_of_le (mul_pos (by positivity) (norm_pos_iff.mpr hz0)) hsp_ge
  exact ⟨hsp_ge, norm_pos_iff.mp hsp_pos⟩

private lemma prod_eucShell_measure_le {α : ℝ} (μ : Measure Euc3) [IsFiniteMeasure μ]
    (hsupp : Measure.support μ ⊆ Metric.closedBall 0 (1 / 16))
    (hgrowth : parabolicGrowth α μ ≤ 1) (k ℓ : ℕ) :
    (μ.prod μ) (eucShell μ k ℓ) ≤
      ENNReal.ofReal (μ.real Set.univ * (4 * (2 : ℝ) ^ (2 * α) *
        (2 : ℝ) ^ (2 * (ℓ : ℝ) - α * ((k : ℝ) + (ℓ : ℝ))))) := by
  let r : ℝ := 2 * (2 : ℝ) ^ (-(k : ℤ) - (ℓ : ℤ))
  let R : ℝ := 4 * (2 : ℝ) ^ (-(2 * k : ℤ))
  have hr : 0 < r := by dsimp [r]; positivity
  have hr_eq : r = (2 : ℝ) ^ (1 - (k : ℝ) - (ℓ : ℝ)) := by
    dsimp [r]; rw [two_zpow_eq_rpow, two_mul_two_rpow]; congr 1; push_cast; ring
  have hR_eq : R = (2 : ℝ) ^ (2 - 2 * (k : ℝ)) := by
    dsimp [R]; rw [two_zpow_eq_rpow, four_mul_two_rpow]; congr 1; push_cast; ring
  have hrR : r ^ 2 ≤ R := by
    rw [hr_eq, hR_eq, two_rpow_sq]
    exact two_rpow_le (by linarith [show (0 : ℝ) ≤ (ℓ : ℝ) by positivity])
  have hsub : eucShell μ k ℓ ⊆
      {p : Euc3 × Euc3 | ‖spatialPart (p.1 - p.2)‖ ≤ r ∧ |timePart (p.1 - p.2)| ≤ R} := by
    intro p hp
    obtain ⟨_, _, _, _, _, htm_hi⟩ := parShell_bounds hsupp hp.1
    refine ⟨?_, htm_hi.le⟩
    refine (norm_spatialPart_le _).trans (hp.2.2.le.trans_eq ?_)
    dsimp [r]; rw [zpow_add₀ (by norm_num), zpow_one]; ring
  refine (measure_mono hsub).trans ((prod_cylinder_measure_le μ hgrowth hr hrR).trans_eq ?_)
  congr 2
  rw [hr_eq, hR_eq, two_rpow_sq, ← Real.rpow_sub two_pos, ← Real.rpow_mul two_pos.le,
    show (4 : ℝ) * (2 : ℝ) ^ α * (2 : ℝ) ^ (2 - 2 * (k : ℝ) - 2 * (1 - (k : ℝ) - (ℓ : ℝ))) *
        (2 : ℝ) ^ ((1 - (k : ℝ) - (ℓ : ℝ)) * α) =
      4 * ((2 : ℝ) ^ α * (2 : ℝ) ^ ((1 - (k : ℝ) - (ℓ : ℝ)) * α)) *
        (2 : ℝ) ^ (2 - 2 * (k : ℝ) - 2 * (1 - (k : ℝ) - (ℓ : ℝ))) by ring,
    ← Real.rpow_add two_pos, mul_assoc 4 _ _, ← Real.rpow_add two_pos]
  have h4eq : 4 * (2 : ℝ) ^ (α + (1 - (k : ℝ) - (ℓ : ℝ)) * α +
      (2 - 2 * (k : ℝ) - 2 * (1 - (k : ℝ) - (ℓ : ℝ)))) =
      4 * (2 : ℝ) ^ (2 * α) * (2 : ℝ) ^ (2 * (ℓ : ℝ) - α * ((k : ℝ) + (ℓ : ℝ))) := by
    rw [mul_assoc (4 : ℝ), ← Real.rpow_add two_pos]
    congr 2; ring
  rw [h4eq]

end ShellsAndFrame

/-! ### 3. Four-Case Dyadic Summation Bounds -/

section FourCases

private lemma lintegral_planarSphereCollar_highk_lowell_le {ε α : ℝ} (hε : 0 < ε)
    (hα3 : α < 3) (μ : Measure Euc3) [IsFiniteMeasure μ]
    (hsupp : Measure.support μ ⊆ Metric.closedBall 0 (1 / 16))
    (hgrowth : parabolicGrowth α μ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ), 1 ≤ j →
      ∫⁻ p in ⋃ k ∈ Finset.Icc (j / 2 + 1) j, ⋃ ℓ ∈ Finset.Icc 0 (j - k), eucShell μ k ℓ,
          collarOscBound ε j (p.1 - p.2) ∂(μ.prod μ) ≤
        ENNReal.ofReal (C * μ.real Set.univ * (j : ℝ) ^ 4 * (2 : ℝ) ^ ((j : ℝ) * (3 - α))) := by
  obtain ⟨C₁, hC₁, hV12⟩ := integral_planarSphereCollar_inv_max_frameV1_frameV2_le hε
  obtain ⟨C₂, hC₂, hV2⟩ := integral_planarSphereCollar_inv_max_frameV2_le hε
  let M : ℝ := max (8 * C₁ / √3) (8 * C₂)
  have hM : 0 < M := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let C : ℝ := 8 * M * (2 : ℝ) ^ (2 * α)
  refine ⟨C, by positivity, fun j hj ↦ ?_⟩
  have hterm : ∀ k ∈ Finset.Icc (j / 2 + 1) j, ∀ ℓ ∈ Finset.Icc 0 (j - k),
      ∫⁻ p in eucShell μ k ℓ, collarOscBound ε j (p.1 - p.2) ∂(μ.prod μ) ≤
        ENNReal.ofReal (4 * M * (2 : ℝ) ^ (2 * α) * μ.real Set.univ * (j : ℝ) ^ 2 *
          (2 : ℝ) ^ ((j : ℝ) * (3 - α))) := by
    intro k hk_mem ℓ hℓ_mem
    rw [Finset.mem_Icc] at hk_mem hℓ_mem
    let A : ℝ := M * (j : ℝ) ^ 2 * (2 : ℝ) ^ (2 * ((k : ℝ) + (ℓ : ℝ)))
    have hA : 0 ≤ A := by positivity
    have hpt : ∀ p ∈ eucShell μ k ℓ, collarOscBound ε j (p.1 - p.2) ≤ ENNReal.ofReal A := by
      intro p hp
      obtain ⟨hz0, hz2, _, _, _, _⟩ := parShell_bounds hsupp hp.1
      have hnz_inv : ‖p.1 - p.2‖⁻¹ ≤ (2 : ℝ) ^ ((k : ℝ) + (ℓ : ℝ)) := by
        refine (inv_anti₀ (by positivity) hp.2.1).trans_eq ?_
        rw [inv_two_zpow]; congr 1; push_cast; ring
      by_cases hℓk : ℓ + 3 ≤ k
      · obtain ⟨hsp_ge, hsp_ne⟩ := eucShell_spatialPart_ge_of_add_three_le hsupp hℓk hp
        have hsp_inv : ‖spatialPart (p.1 - p.2)‖⁻¹ ≤
            (2 / √3) * (2 : ℝ) ^ ((k : ℝ) + (ℓ : ℝ)) := by
          have h1 : ‖spatialPart (p.1 - p.2)‖⁻¹ ≤ ((√3 / 2) * ‖p.1 - p.2‖)⁻¹ :=
            inv_anti₀ (mul_pos (by positivity) (norm_pos_iff.mpr hz0)) hsp_ge
          refine h1.trans ?_
          rw [mul_inv, show (√3 / 2)⁻¹ = 2 / √3 by rw [inv_div]]
          exact mul_le_mul_of_nonneg_left hnz_inv (by positivity)
        refine (collarOscBound_le_of_V12 hV12 hj hsp_ne hz2).trans
          (ENNReal.ofReal_le_ofReal ?_)
        calc 4 * C₁ * (j : ℝ) ^ 2 * ‖spatialPart (p.1 - p.2)‖⁻¹ * ‖p.1 - p.2‖⁻¹
            ≤ 4 * C₁ * (j : ℝ) ^ 2 * ((2 / √3) * (2 : ℝ) ^ ((k : ℝ) + (ℓ : ℝ))) *
                (2 : ℝ) ^ ((k : ℝ) + (ℓ : ℝ)) := by gcongr
          _ = (8 * C₁ / √3) * (j : ℝ) ^ 2 *
                ((2 : ℝ) ^ ((k : ℝ) + (ℓ : ℝ)) * (2 : ℝ) ^ ((k : ℝ) + (ℓ : ℝ))) := by ring
          _ ≤ M * (j : ℝ) ^ 2 * (2 : ℝ) ^ (2 * ((k : ℝ) + (ℓ : ℝ))) := by
                rw [← Real.rpow_add two_pos, show (k : ℝ) + (ℓ : ℝ) + ((k : ℝ) + (ℓ : ℝ)) =
                  2 * ((k : ℝ) + (ℓ : ℝ)) by ring]
                have hM1 : 8 * C₁ / √3 ≤ M := le_max_left _ _
                gcongr
      · push Not at hℓk
        have hj_pow : (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ ((k : ℝ) + (ℓ : ℝ)) := by
          rw [two_pow_eq_rpow, two_mul_two_rpow]
          exact two_rpow_le (by exact_mod_cast (show j ≤ k + ℓ + 1 by omega))
        have hj_sq : (j : ℝ) ≤ (j : ℝ) ^ 2 := by
          have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
          nlinarith
        refine (collarOscBound_le_of_V2 hV2 hj hz0 hz2).trans
          (ENNReal.ofReal_le_ofReal ?_)
        calc 4 * C₂ * (j : ℝ) * (2 : ℝ) ^ j * ‖p.1 - p.2‖⁻¹
            ≤ 4 * C₂ * (j : ℝ) ^ 2 * (2 * (2 : ℝ) ^ ((k : ℝ) + (ℓ : ℝ))) *
                (2 : ℝ) ^ ((k : ℝ) + (ℓ : ℝ)) := by gcongr
          _ = (8 * C₂) * (j : ℝ) ^ 2 *
                ((2 : ℝ) ^ ((k : ℝ) + (ℓ : ℝ)) * (2 : ℝ) ^ ((k : ℝ) + (ℓ : ℝ))) := by ring
          _ ≤ M * (j : ℝ) ^ 2 * (2 : ℝ) ^ (2 * ((k : ℝ) + (ℓ : ℝ))) := by
                rw [← Real.rpow_add two_pos, show (k : ℝ) + (ℓ : ℝ) + ((k : ℝ) + (ℓ : ℝ)) =
                  2 * ((k : ℝ) + (ℓ : ℝ)) by ring]
                have hM2 : 8 * C₂ ≤ M := le_max_right _ _
                gcongr
    refine (setLIntegral_le_of_bound_of_measure_le (μ.prod μ)
      (measurableSet_eucShell μ k ℓ) hA hpt (prod_eucShell_measure_le μ hsupp hgrowth k ℓ)).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : 2 * ((k : ℝ) + (ℓ : ℝ)) + (2 * (ℓ : ℝ) - α * ((k : ℝ) + (ℓ : ℝ))) ≤
        (j : ℝ) * (3 - α) := by
      have hℓk_r : (ℓ : ℝ) + (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show ℓ + k ≤ j by omega)
      have hk_r : (j : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (show j ≤ 2 * k by omega)
      nlinarith
    have hpow : (2 : ℝ) ^ (2 * ((k : ℝ) + (ℓ : ℝ))) *
        (2 : ℝ) ^ (2 * (ℓ : ℝ) - α * ((k : ℝ) + (ℓ : ℝ))) ≤ (2 : ℝ) ^ ((j : ℝ) * (3 - α)) := by
      rw [← Real.rpow_add two_pos]; exact two_rpow_le hexp
    calc A * (μ.real Set.univ * (4 * (2 : ℝ) ^ (2 * α) *
            (2 : ℝ) ^ (2 * (ℓ : ℝ) - α * ((k : ℝ) + (ℓ : ℝ)))))
        = 4 * M * (2 : ℝ) ^ (2 * α) * μ.real Set.univ * (j : ℝ) ^ 2 *
            ((2 : ℝ) ^ (2 * ((k : ℝ) + (ℓ : ℝ))) *
              (2 : ℝ) ^ (2 * (ℓ : ℝ) - α * ((k : ℝ) + (ℓ : ℝ)))) := by dsimp [A]; ring
      _ ≤ 4 * M * (2 : ℝ) ^ (2 * α) * μ.real Set.univ * (j : ℝ) ^ 2 *
            (2 : ℝ) ^ ((j : ℝ) * (3 - α)) := by gcongr
  have hinner_sum : ∀ k ∈ Finset.Icc (j / 2 + 1) j,
      ∫⁻ p in ⋃ ℓ ∈ Finset.Icc 0 (j - k), eucShell μ k ℓ,
          collarOscBound ε j (p.1 - p.2) ∂(μ.prod μ) ≤
        ENNReal.ofReal (2 * (j : ℝ) * (4 * M * (2 : ℝ) ^ (2 * α) * μ.real Set.univ *
          (j : ℝ) ^ 2 * (2 : ℝ) ^ ((j : ℝ) * (3 - α)))) := by
    intro k hk
    refine (setLIntegral_biUnion_const_le (μ.prod μ) (fun p ↦ collarOscBound ε j (p.1 - p.2))
      (Finset.Icc 0 (j - k)) (eucShell μ k) (hterm k hk)).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : ((Finset.Icc 0 (j - k)).card : ℝ) ≤ 2 * (j : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (show j - k + 1 - 0 ≤ 2 * j by omega)
    gcongr
  refine (setLIntegral_biUnion_const_le (μ.prod μ) (fun p ↦ collarOscBound ε j (p.1 - p.2))
    (Finset.Icc (j / 2 + 1) j) (fun k ↦ ⋃ ℓ ∈ Finset.Icc 0 (j - k), eucShell μ k ℓ)
    hinner_sum).trans (ENNReal.ofReal_le_ofReal ?_)
  have hcard_k : ((Finset.Icc (j / 2 + 1) j).card : ℝ) ≤ (j : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (show j + 1 - (j / 2 + 1) ≤ j by omega)
  calc ((Finset.Icc (j / 2 + 1) j).card : ℝ) * (2 * (j : ℝ) * (4 * M * (2 : ℝ) ^ (2 * α) *
          μ.real Set.univ * (j : ℝ) ^ 2 * (2 : ℝ) ^ ((j : ℝ) * (3 - α))))
      ≤ (j : ℝ) * (2 * (j : ℝ) * (4 * M * (2 : ℝ) ^ (2 * α) * μ.real Set.univ *
          (j : ℝ) ^ 2 * (2 : ℝ) ^ ((j : ℝ) * (3 - α)))) := by gcongr
    _ = C * μ.real Set.univ * (j : ℝ) ^ 4 * (2 : ℝ) ^ ((j : ℝ) * (3 - α)) := by dsimp [C]; ring

private lemma lintegral_planarSphereCollar_highk_highell_le {ε α : ℝ} (hε : 0 < ε)
    (hα2 : 2 < α) (hα3 : α < 3) (μ : Measure Euc3) [IsFiniteMeasure μ]
    (hsupp : Measure.support μ ⊆ Metric.closedBall 0 (1 / 16))
    (hgrowth : parabolicGrowth α μ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ), 1 ≤ j →
      ∫⁻ p in ⋃ k ∈ Finset.Icc (j / 2 + 1) j, ⋃ ℓ ∈ Finset.Icc (j - k + 1) (k + 2),
          eucShell μ k ℓ, collarOscBound ε j (p.1 - p.2) ∂(μ.prod μ) ≤
        ENNReal.ofReal (C * μ.real Set.univ * (j : ℝ) ^ 3 * (2 : ℝ) ^ ((j : ℝ) * (3 - α))) := by
  obtain ⟨C₂, hC₂, hV2⟩ := integral_planarSphereCollar_inv_max_frameV2_le hε
  let C : ℝ := 64 * C₂ * (2 : ℝ) ^ (2 * α + 2 * (3 - α))
  refine ⟨C, by positivity, fun j hj ↦ ?_⟩
  have hterm : ∀ k ∈ Finset.Icc (j / 2 + 1) j, ∀ ℓ ∈ Finset.Icc (j - k + 1) (k + 2),
      ∫⁻ p in eucShell μ k ℓ, collarOscBound ε j (p.1 - p.2) ∂(μ.prod μ) ≤
        ENNReal.ofReal (16 * C₂ * (2 : ℝ) ^ (2 * α + 2 * (3 - α)) * μ.real Set.univ * (j : ℝ) *
          (2 : ℝ) ^ ((j : ℝ) * (3 - α))) := by
    intro k hk_mem ℓ hℓ_mem
    rw [Finset.mem_Icc] at hk_mem hℓ_mem
    let A : ℝ := 4 * C₂ * (j : ℝ) * (2 : ℝ) ^ ((j : ℝ) + (k : ℝ) + (ℓ : ℝ))
    have hA : 0 ≤ A := by positivity
    have hpt : ∀ p ∈ eucShell μ k ℓ, collarOscBound ε j (p.1 - p.2) ≤ ENNReal.ofReal A := by
      intro p hp
      obtain ⟨hz0, hz2, _, _, _, _⟩ := parShell_bounds hsupp hp.1
      have hnz_inv : ‖p.1 - p.2‖⁻¹ ≤ (2 : ℝ) ^ ((k : ℝ) + (ℓ : ℝ)) := by
        refine (inv_anti₀ (by positivity) hp.2.1).trans_eq ?_
        rw [inv_two_zpow]; congr 1; push_cast; ring
      refine (collarOscBound_le_of_V2 hV2 hj hz0 hz2).trans (ENNReal.ofReal_le_ofReal ?_)
      calc 4 * C₂ * (j : ℝ) * (2 : ℝ) ^ j * ‖p.1 - p.2‖⁻¹
          ≤ 4 * C₂ * (j : ℝ) * (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ ((k : ℝ) + (ℓ : ℝ)) := by
            rw [two_pow_eq_rpow]; gcongr
        _ = A := by dsimp [A]; rw [mul_assoc, ← Real.rpow_add two_pos]; ring_nf
    refine (setLIntegral_le_of_bound_of_measure_le (μ.prod μ)
      (measurableSet_eucShell μ k ℓ) hA hpt (prod_eucShell_measure_le μ hsupp hgrowth k ℓ)).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : ((j : ℝ) + (k : ℝ) + (ℓ : ℝ)) + (2 * (ℓ : ℝ) - α * ((k : ℝ) + (ℓ : ℝ))) ≤
        2 * (3 - α) + (j : ℝ) * (3 - α) := by
      have hℓ_r : (ℓ : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hℓ_mem.2
      have hk_r : (j : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (show j ≤ 2 * k by omega)
      nlinarith
    have hpow : (2 : ℝ) ^ ((j : ℝ) + (k : ℝ) + (ℓ : ℝ)) *
        (2 : ℝ) ^ (2 * (ℓ : ℝ) - α * ((k : ℝ) + (ℓ : ℝ))) ≤
        (2 : ℝ) ^ (2 * (3 - α)) * (2 : ℝ) ^ ((j : ℝ) * (3 - α)) := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; exact two_rpow_le hexp
    calc A * (μ.real Set.univ * (4 * (2 : ℝ) ^ (2 * α) *
            (2 : ℝ) ^ (2 * (ℓ : ℝ) - α * ((k : ℝ) + (ℓ : ℝ)))))
        = 16 * C₂ * (2 : ℝ) ^ (2 * α) * μ.real Set.univ * (j : ℝ) *
            ((2 : ℝ) ^ ((j : ℝ) + (k : ℝ) + (ℓ : ℝ)) *
              (2 : ℝ) ^ (2 * (ℓ : ℝ) - α * ((k : ℝ) + (ℓ : ℝ)))) := by dsimp [A]; ring
      _ ≤ 16 * C₂ * (2 : ℝ) ^ (2 * α) * μ.real Set.univ * (j : ℝ) *
            ((2 : ℝ) ^ (2 * (3 - α)) * (2 : ℝ) ^ ((j : ℝ) * (3 - α))) := by gcongr
      _ = 16 * C₂ * (2 : ℝ) ^ (2 * α + 2 * (3 - α)) * μ.real Set.univ * (j : ℝ) *
            (2 : ℝ) ^ ((j : ℝ) * (3 - α)) := by
          rw [Real.rpow_add two_pos]; ring
  have hinner_sum : ∀ k ∈ Finset.Icc (j / 2 + 1) j,
      ∫⁻ p in ⋃ ℓ ∈ Finset.Icc (j - k + 1) (k + 2), eucShell μ k ℓ,
          collarOscBound ε j (p.1 - p.2) ∂(μ.prod μ) ≤
        ENNReal.ofReal (4 * (j : ℝ) * (16 * C₂ * (2 : ℝ) ^ (2 * α + 2 * (3 - α)) *
          μ.real Set.univ * (j : ℝ) * (2 : ℝ) ^ ((j : ℝ) * (3 - α)))) := by
    intro k hk
    have hk_le : k ≤ j := (Finset.mem_Icc.mp hk).2
    refine (setLIntegral_biUnion_const_le (μ.prod μ) (fun p ↦ collarOscBound ε j (p.1 - p.2))
      (Finset.Icc (j - k + 1) (k + 2)) (eucShell μ k) (hterm k hk)).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : ((Finset.Icc (j - k + 1) (k + 2)).card : ℝ) ≤ 4 * (j : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (show k + 2 + 1 - (j - k + 1) ≤ 4 * j by omega)
    gcongr
  refine (setLIntegral_biUnion_const_le (μ.prod μ) (fun p ↦ collarOscBound ε j (p.1 - p.2))
    (Finset.Icc (j / 2 + 1) j) (fun k ↦ ⋃ ℓ ∈ Finset.Icc (j - k + 1) (k + 2), eucShell μ k ℓ)
    hinner_sum).trans (ENNReal.ofReal_le_ofReal ?_)
  have hcard_k : ((Finset.Icc (j / 2 + 1) j).card : ℝ) ≤ (j : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (show j + 1 - (j / 2 + 1) ≤ j by omega)
  calc ((Finset.Icc (j / 2 + 1) j).card : ℝ) * (4 * (j : ℝ) * (16 * C₂ *
          (2 : ℝ) ^ (2 * α + 2 * (3 - α)) * μ.real Set.univ * (j : ℝ) *
          (2 : ℝ) ^ ((j : ℝ) * (3 - α))))
      ≤ (j : ℝ) * (4 * (j : ℝ) * (16 * C₂ * (2 : ℝ) ^ (2 * α + 2 * (3 - α)) *
          μ.real Set.univ * (j : ℝ) * (2 : ℝ) ^ ((j : ℝ) * (3 - α)))) := by gcongr
    _ = C * μ.real Set.univ * (j : ℝ) ^ 3 * (2 : ℝ) ^ ((j : ℝ) * (3 - α)) := by dsimp [C]; ring

private lemma lintegral_planarSphereCollar_lowk_easy_le {ε α : ℝ} (hε : 0 < ε)
    (hα3 : α < 3) (μ : Measure Euc3) [IsFiniteMeasure μ]
    (hsupp : Measure.support μ ⊆ Metric.closedBall 0 (1 / 16))
    (hgrowth : parabolicGrowth α μ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ), 1 ≤ j →
      ∫⁻ p in ⋃ k ∈ Finset.Icc 1 (j / 2), ⋃ ℓ ∈ (Finset.Icc 0 (k + 2)).filter (· + 3 ≤ k),
          eucShell μ k ℓ, collarOscBound ε j (p.1 - p.2) ∂(μ.prod μ) ≤
        ENNReal.ofReal (C * μ.real Set.univ * (j : ℝ) ^ 4 * (2 : ℝ) ^ ((j : ℝ) * (3 - α))) := by
  obtain ⟨C₁, hC₁, hV12⟩ := integral_planarSphereCollar_inv_max_frameV1_frameV2_le hε
  let C : ℝ := (128 * C₁ / √3) * (2 : ℝ) ^ (2 * α)
  refine ⟨C, by positivity, fun j hj ↦ ?_⟩
  have hterm : ∀ k ∈ Finset.Icc 1 (j / 2),
      ∀ ℓ ∈ (Finset.Icc 0 (k + 2)).filter (· + 3 ≤ k),
      ∫⁻ p in eucShell μ k ℓ, collarOscBound ε j (p.1 - p.2) ∂(μ.prod μ) ≤
        ENNReal.ofReal ((32 * C₁ / √3) * (2 : ℝ) ^ (2 * α) * μ.real Set.univ * (j : ℝ) ^ 2 *
          (2 : ℝ) ^ ((j : ℝ) * (3 - α))) := by
    intro k hk_mem ℓ hℓ_mem
    rw [Finset.mem_Icc] at hk_mem
    have hℓk : ℓ + 3 ≤ k := (Finset.mem_filter.mp hℓ_mem).2
    let A : ℝ := (8 * C₁ / √3) * (j : ℝ) ^ 2 * (2 : ℝ) ^ (2 * ((k : ℝ) + (ℓ : ℝ)))
    have hA : 0 ≤ A := by positivity
    have hpt : ∀ p ∈ eucShell μ k ℓ, collarOscBound ε j (p.1 - p.2) ≤ ENNReal.ofReal A := by
      intro p hp
      obtain ⟨hz0, hz2, _, _, _, _⟩ := parShell_bounds hsupp hp.1
      obtain ⟨hsp_ge, hsp_ne⟩ := eucShell_spatialPart_ge_of_add_three_le hsupp hℓk hp
      have hnz_inv : ‖p.1 - p.2‖⁻¹ ≤ (2 : ℝ) ^ ((k : ℝ) + (ℓ : ℝ)) := by
        refine (inv_anti₀ (by positivity) hp.2.1).trans_eq ?_
        rw [inv_two_zpow]; congr 1; push_cast; ring
      have hsp_inv : ‖spatialPart (p.1 - p.2)‖⁻¹ ≤
          (2 / √3) * (2 : ℝ) ^ ((k : ℝ) + (ℓ : ℝ)) := by
        have h1 : ‖spatialPart (p.1 - p.2)‖⁻¹ ≤ ((√3 / 2) * ‖p.1 - p.2‖)⁻¹ :=
          inv_anti₀ (mul_pos (by positivity) (norm_pos_iff.mpr hz0)) hsp_ge
        refine h1.trans ?_
        rw [mul_inv, show (√3 / 2)⁻¹ = 2 / √3 by rw [inv_div]]
        exact mul_le_mul_of_nonneg_left hnz_inv (by positivity)
      refine (collarOscBound_le_of_V12 hV12 hj hsp_ne hz2).trans (ENNReal.ofReal_le_ofReal ?_)
      calc 4 * C₁ * (j : ℝ) ^ 2 * ‖spatialPart (p.1 - p.2)‖⁻¹ * ‖p.1 - p.2‖⁻¹
          ≤ 4 * C₁ * (j : ℝ) ^ 2 * ((2 / √3) * (2 : ℝ) ^ ((k : ℝ) + (ℓ : ℝ))) *
              (2 : ℝ) ^ ((k : ℝ) + (ℓ : ℝ)) := by gcongr
        _ = (8 * C₁ / √3) * (j : ℝ) ^ 2 *
              ((2 : ℝ) ^ ((k : ℝ) + (ℓ : ℝ)) * (2 : ℝ) ^ ((k : ℝ) + (ℓ : ℝ))) := by ring
        _ = A := by
            dsimp [A]; rw [← Real.rpow_add two_pos,
              show (k : ℝ) + (ℓ : ℝ) + ((k : ℝ) + (ℓ : ℝ)) = 2 * ((k : ℝ) + (ℓ : ℝ)) by ring]
    refine (setLIntegral_le_of_bound_of_measure_le (μ.prod μ)
      (measurableSet_eucShell μ k ℓ) hA hpt (prod_eucShell_measure_le μ hsupp hgrowth k ℓ)).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : 2 * ((k : ℝ) + (ℓ : ℝ)) + (2 * (ℓ : ℝ) - α * ((k : ℝ) + (ℓ : ℝ))) ≤
        (j : ℝ) * (3 - α) := by
      have hℓ_r : (ℓ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show ℓ ≤ k by omega)
      have hk_r : 2 * (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 2 * k ≤ j by omega)
      nlinarith
    have hpow : (2 : ℝ) ^ (2 * ((k : ℝ) + (ℓ : ℝ))) *
        (2 : ℝ) ^ (2 * (ℓ : ℝ) - α * ((k : ℝ) + (ℓ : ℝ))) ≤ (2 : ℝ) ^ ((j : ℝ) * (3 - α)) := by
      rw [← Real.rpow_add two_pos]; exact two_rpow_le hexp
    calc A * (μ.real Set.univ * (4 * (2 : ℝ) ^ (2 * α) *
            (2 : ℝ) ^ (2 * (ℓ : ℝ) - α * ((k : ℝ) + (ℓ : ℝ)))))
        = (32 * C₁ / √3) * (2 : ℝ) ^ (2 * α) * μ.real Set.univ * (j : ℝ) ^ 2 *
            ((2 : ℝ) ^ (2 * ((k : ℝ) + (ℓ : ℝ))) *
              (2 : ℝ) ^ (2 * (ℓ : ℝ) - α * ((k : ℝ) + (ℓ : ℝ)))) := by dsimp [A]; ring
      _ ≤ (32 * C₁ / √3) * (2 : ℝ) ^ (2 * α) * μ.real Set.univ * (j : ℝ) ^ 2 *
            (2 : ℝ) ^ ((j : ℝ) * (3 - α)) := by gcongr
  have hinner_sum : ∀ k ∈ Finset.Icc 1 (j / 2),
      ∫⁻ p in ⋃ ℓ ∈ (Finset.Icc 0 (k + 2)).filter (· + 3 ≤ k), eucShell μ k ℓ,
          collarOscBound ε j (p.1 - p.2) ∂(μ.prod μ) ≤
        ENNReal.ofReal (4 * (j : ℝ) * ((32 * C₁ / √3) * (2 : ℝ) ^ (2 * α) * μ.real Set.univ *
          (j : ℝ) ^ 2 * (2 : ℝ) ^ ((j : ℝ) * (3 - α)))) := by
    intro k hk
    have hk_le : k ≤ j / 2 := (Finset.mem_Icc.mp hk).2
    refine (setLIntegral_biUnion_const_le (μ.prod μ) (fun p ↦ collarOscBound ε j (p.1 - p.2))
      ((Finset.Icc 0 (k + 2)).filter (· + 3 ≤ k)) (eucShell μ k)
      (hterm k hk)).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : (((Finset.Icc 0 (k + 2)).filter (· + 3 ≤ k)).card : ℝ) ≤ 4 * (j : ℝ) := by
      have h1 : ((Finset.Icc 0 (k + 2)).filter (· + 3 ≤ k)).card ≤ (Finset.Icc 0 (k + 2)).card :=
        Finset.card_filter_le _ _
      rw [Nat.card_Icc] at h1
      exact_mod_cast h1.trans (by omega : k + 2 + 1 - 0 ≤ 4 * j)
    gcongr
  refine (setLIntegral_biUnion_const_le (μ.prod μ) (fun p ↦ collarOscBound ε j (p.1 - p.2))
    (Finset.Icc 1 (j / 2))
    (fun k ↦ ⋃ ℓ ∈ (Finset.Icc 0 (k + 2)).filter (· + 3 ≤ k), eucShell μ k ℓ)
    hinner_sum).trans (ENNReal.ofReal_le_ofReal ?_)
  have hcard_k : ((Finset.Icc 1 (j / 2)).card : ℝ) ≤ (j : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (show j / 2 + 1 - 1 ≤ j by omega)
  calc ((Finset.Icc 1 (j / 2)).card : ℝ) * (4 * (j : ℝ) * ((32 * C₁ / √3) * (2 : ℝ) ^ (2 * α) *
          μ.real Set.univ * (j : ℝ) ^ 2 * (2 : ℝ) ^ ((j : ℝ) * (3 - α))))
      ≤ (j : ℝ) * (4 * (j : ℝ) * ((32 * C₁ / √3) * (2 : ℝ) ^ (2 * α) * μ.real Set.univ *
          (j : ℝ) ^ 2 * (2 : ℝ) ^ ((j : ℝ) * (3 - α)))) := by gcongr
    _ = C * μ.real Set.univ * (j : ℝ) ^ 4 * (2 : ℝ) ^ ((j : ℝ) * (3 - α)) := by dsimp [C]; ring

private lemma lintegral_planarSphereCollar_lowk_hard_edge_le {ε α : ℝ} (hε : 0 < ε)
    (μ : Measure Euc3) [IsFiniteMeasure μ]
    (hsupp : Measure.support μ ⊆ Metric.closedBall 0 (1 / 16))
    (hgrowth : parabolicGrowth α μ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ), 1 ≤ j →
      ∫⁻ p in ⋃ k ∈ Finset.Icc 1 (j / 2), edgeShell μ j k,
          collarOscBound ε j (p.1 - p.2) ∂(μ.prod μ) ≤
        ENNReal.ofReal (C * μ.real Set.univ * (j : ℝ) ^ 2 * (2 : ℝ) ^ ((j : ℝ) * (3 - α))) := by
  obtain ⟨C₂, hC₂, hV2⟩ := integral_planarSphereCollar_inv_max_frameV2_le hε
  let C : ℝ := 256 * C₂ * (2 : ℝ) ^ α
  refine ⟨C, by positivity, fun j hj ↦ ?_⟩
  have hterm : ∀ k ∈ Finset.Icc 1 (j / 2),
      ∫⁻ p in edgeShell μ j k, collarOscBound ε j (p.1 - p.2) ∂(μ.prod μ) ≤
        ENNReal.ofReal (C * μ.real Set.univ * (j : ℝ) * (2 : ℝ) ^ ((j : ℝ) * (3 - α))) := by
    intro k hk_mem
    rw [Finset.mem_Icc] at hk_mem
    let A : ℝ := 16 * C₂ * (j : ℝ) * (2 : ℝ) ^ ((j : ℝ) + 2 * (k : ℝ))
    have hA : 0 ≤ A := by positivity
    have hpt : ∀ p ∈ edgeShell μ j k, collarOscBound ε j (p.1 - p.2) ≤ ENNReal.ofReal A := by
      intro p hp
      obtain ⟨hz0, hz2, _, hnz_lo, _, _⟩ := parShell_bounds hsupp hp.1.1
      have hnz_inv : ‖p.1 - p.2‖⁻¹ ≤ 4 * (2 : ℝ) ^ (2 * (k : ℝ)) := by
        refine (inv_anti₀ (by positivity) hnz_lo).trans_eq ?_
        rw [inv_two_zpow, four_mul_two_rpow]; congr 1; push_cast; ring
      refine (collarOscBound_le_of_V2 hV2 hj hz0 hz2).trans (ENNReal.ofReal_le_ofReal ?_)
      calc 4 * C₂ * (j : ℝ) * (2 : ℝ) ^ j * ‖p.1 - p.2‖⁻¹
          ≤ 4 * C₂ * (j : ℝ) * (2 : ℝ) ^ (j : ℝ) * (4 * (2 : ℝ) ^ (2 * (k : ℝ))) := by
            rw [two_pow_eq_rpow]; gcongr
        _ = A := by
            dsimp [A]; rw [mul_assoc _ ((2 : ℝ) ^ (j : ℝ)) _]
            ring_nf; rw [Real.rpow_add two_pos]; ring
    let r : ℝ := (2 : ℝ) ^ (-(j : ℤ))
    let R : ℝ := 4 * (2 : ℝ) ^ (-(2 * k : ℤ))
    have hr : 0 < r := by dsimp [r]; positivity
    have hr_eq : r = (2 : ℝ) ^ (-(j : ℝ)) := by dsimp [r]; rw [two_zpow_eq_rpow]; simp
    have hR_eq : R = (2 : ℝ) ^ (2 - 2 * (k : ℝ)) := by
      dsimp [R]; rw [two_zpow_eq_rpow, four_mul_two_rpow]; congr 1; push_cast; ring
    have hrR : r ^ 2 ≤ R := by
      rw [hr_eq, hR_eq, two_rpow_sq]
      exact two_rpow_le (by
        have h2k : 2 * (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 2 * k ≤ j by omega)
        linarith)
    have hsub : edgeShell μ j k ⊆
        {p : Euc3 × Euc3 | ‖spatialPart (p.1 - p.2)‖ ≤ r ∧ |timePart (p.1 - p.2)| ≤ R} := by
      intro p hp
      obtain ⟨_, _, _, _, _, htm_hi⟩ := parShell_bounds hsupp hp.1.1
      exact ⟨hp.2, htm_hi.le⟩
    have hmeas : (μ.prod μ) (edgeShell μ j k) ≤
        ENNReal.ofReal (μ.real Set.univ * (16 * (2 : ℝ) ^ α *
          (2 : ℝ) ^ (2 * (j : ℝ) - 2 * (k : ℝ) - α * (j : ℝ)))) := by
      refine (measure_mono hsub).trans ((prod_cylinder_measure_le μ hgrowth hr hrR).trans_eq ?_)
      congr 2
      rw [hr_eq, hR_eq, two_rpow_sq, ← Real.rpow_sub two_pos, ← Real.rpow_mul two_pos.le,
        mul_assoc (4 * (2 : ℝ) ^ α) _ _, ← Real.rpow_add two_pos,
        show 2 - 2 * (k : ℝ) - 2 * -(j : ℝ) + -(j : ℝ) * α =
          (2 * (j : ℝ) - 2 * (k : ℝ) - α * (j : ℝ)) + 2 by ring,
        ← four_mul_two_rpow]
      ring
    refine (setLIntegral_le_of_bound_of_measure_le (μ.prod μ)
      (measurableSet_edgeShell μ j k) hA hpt hmeas).trans (ENNReal.ofReal_le_ofReal ?_)
    exact le_of_eq <|
      calc A * (μ.real Set.univ * (16 * (2 : ℝ) ^ α *
              (2 : ℝ) ^ (2 * (j : ℝ) - 2 * (k : ℝ) - α * (j : ℝ))))
          = 256 * C₂ * (2 : ℝ) ^ α * μ.real Set.univ * (j : ℝ) *
              ((2 : ℝ) ^ ((j : ℝ) + 2 * (k : ℝ)) *
                (2 : ℝ) ^ (2 * (j : ℝ) - 2 * (k : ℝ) - α * (j : ℝ))) := by dsimp [A]; ring
        _ = C * μ.real Set.univ * (j : ℝ) * (2 : ℝ) ^ ((j : ℝ) * (3 - α)) := by
            rw [← Real.rpow_add two_pos]; dsimp [C]; congr 2; ring
  refine (setLIntegral_biUnion_const_le (μ.prod μ) (fun p ↦ collarOscBound ε j (p.1 - p.2))
    (Finset.Icc 1 (j / 2)) (edgeShell μ j) hterm).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hcard : ((Finset.Icc 1 (j / 2)).card : ℝ) ≤ (j : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (show j / 2 + 1 - 1 ≤ j by omega)
  calc ((Finset.Icc 1 (j / 2)).card : ℝ) *
          (C * μ.real Set.univ * (j : ℝ) * (2 : ℝ) ^ ((j : ℝ) * (3 - α)))
      ≤ (j : ℝ) * (C * μ.real Set.univ * (j : ℝ) * (2 : ℝ) ^ ((j : ℝ) * (3 - α))) := by gcongr
    _ = C * μ.real Set.univ * (j : ℝ) ^ 2 * (2 : ℝ) ^ ((j : ℝ) * (3 - α)) := by ring

private lemma lintegral_planarSphereCollar_lowk_hard_nonedge_le {ε α : ℝ} (hε : 0 < ε)
    (hα3 : α < 3) (μ : Measure Euc3) [IsFiniteMeasure μ]
    (hsupp : Measure.support μ ⊆ Metric.closedBall 0 (1 / 16))
    (hgrowth : parabolicGrowth α μ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ), 1 ≤ j →
      ∫⁻ p in ⋃ k ∈ Finset.Icc 1 (j / 2), ⋃ ℓ' ∈ Finset.Icc 0 (j - 2 * k + 3),
          nonedgeShell μ k ℓ', collarOscBound ε j (p.1 - p.2) ∂(μ.prod μ) ≤
        ENNReal.ofReal (C * μ.real Set.univ * (j : ℝ) ^ 4 * (2 : ℝ) ^ ((j : ℝ) * (3 - α))) := by
  obtain ⟨C₁, hC₁, hV12⟩ := integral_planarSphereCollar_inv_max_frameV1_frameV2_le hε
  let C : ℝ := 80 * C₁ * (2 : ℝ) ^ (4 * α + 3 * (3 - α))
  refine ⟨C, by positivity, fun j hj ↦ ?_⟩
  have hterm : ∀ k ∈ Finset.Icc 1 (j / 2), ∀ ℓ' ∈ Finset.Icc 0 (j - 2 * k + 3),
      ∫⁻ p in nonedgeShell μ k ℓ', collarOscBound ε j (p.1 - p.2) ∂(μ.prod μ) ≤
        ENNReal.ofReal (16 * C₁ * (2 : ℝ) ^ (4 * α + 3 * (3 - α)) * μ.real Set.univ * (j : ℝ) ^ 2 *
          (2 : ℝ) ^ ((j : ℝ) * (3 - α))) := by
    intro k hk_mem ℓ' hℓ_mem
    rw [Finset.mem_Icc] at hk_mem hℓ_mem
    let A : ℝ := 4 * C₁ * (j : ℝ) ^ 2 * (2 : ℝ) ^ (4 * (k : ℝ) + (ℓ' : ℝ))
    have hA : 0 ≤ A := by positivity
    have hpt : ∀ p ∈ nonedgeShell μ k ℓ', collarOscBound ε j (p.1 - p.2) ≤ ENNReal.ofReal A := by
      intro p hp
      obtain ⟨_, hz2, _, hnz_lo, _, _⟩ := parShell_bounds hsupp hp.1.1
      have hsp_pos : 0 < ‖spatialPart (p.1 - p.2)‖ := lt_of_lt_of_le (by positivity) hp.2.1
      have hsp_ne : spatialPart (p.1 - p.2) ≠ 0 := norm_pos_iff.mp hsp_pos
      have hsp_inv : ‖spatialPart (p.1 - p.2)‖⁻¹ ≤
          (1 / 4) * (2 : ℝ) ^ (2 * (k : ℝ) + (ℓ' : ℝ)) := by
        refine (inv_anti₀ (by positivity) hp.2.1).trans_eq ?_
        rw [inv_two_zpow, show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
          ← Real.rpow_add two_pos]
        congr 1; push_cast; ring
      have hnz_inv : ‖p.1 - p.2‖⁻¹ ≤ 4 * (2 : ℝ) ^ (2 * (k : ℝ)) := by
        refine (inv_anti₀ (by positivity) hnz_lo).trans_eq ?_
        rw [inv_two_zpow, four_mul_two_rpow]; congr 1; push_cast; ring
      refine (collarOscBound_le_of_V12 hV12 hj hsp_ne hz2).trans (ENNReal.ofReal_le_ofReal ?_)
      calc 4 * C₁ * (j : ℝ) ^ 2 * ‖spatialPart (p.1 - p.2)‖⁻¹ * ‖p.1 - p.2‖⁻¹
          ≤ 4 * C₁ * (j : ℝ) ^ 2 * ((1 / 4) * (2 : ℝ) ^ (2 * (k : ℝ) + (ℓ' : ℝ))) *
              (4 * (2 : ℝ) ^ (2 * (k : ℝ))) := by gcongr
        _ = 4 * C₁ * (j : ℝ) ^ 2 *
              ((2 : ℝ) ^ (2 * (k : ℝ) + (ℓ' : ℝ)) * (2 : ℝ) ^ (2 * (k : ℝ))) := by ring
        _ = A := by
            dsimp [A]; rw [← Real.rpow_add two_pos]; congr 2; ring
    let r : ℝ := (2 : ℝ) ^ (-(2 * k : ℤ) + 3 - (ℓ' : ℤ))
    let R : ℝ := 64 * (2 : ℝ) ^ (-(2 * k : ℤ))
    have hr : 0 < r := by dsimp [r]; positivity
    have hr_eq : r = (2 : ℝ) ^ (3 - 2 * (k : ℝ) - (ℓ' : ℝ)) := by
      dsimp [r]; rw [two_zpow_eq_rpow]; congr 1; push_cast; ring
    have hR_eq : R = (2 : ℝ) ^ (6 - 2 * (k : ℝ)) := by
      dsimp [R]; rw [two_zpow_eq_rpow, sixtyfour_mul_two_rpow]; congr 1; push_cast; ring
    have hrR : r ^ 2 ≤ R := by
      rw [hr_eq, hR_eq, two_rpow_sq]
      exact two_rpow_le (by
        have hk0 : (0 : ℝ) ≤ k := by positivity
        have hℓ0 : (0 : ℝ) ≤ ℓ' := by positivity
        linarith)
    have hsub : nonedgeShell μ k ℓ' ⊆
        {p : Euc3 × Euc3 | ‖spatialPart (p.1 - p.2)‖ ≤ r ∧ |timePart (p.1 - p.2)| ≤ R} := by
      intro p hp
      obtain ⟨_, _, _, _, _, htm_hi⟩ := parShell_bounds hsupp hp.1.1
      refine ⟨hp.2.2.le, htm_hi.le.trans ?_⟩
      dsimp [R]; gcongr; norm_num
    have hmeas : (μ.prod μ) (nonedgeShell μ k ℓ') ≤
        ENNReal.ofReal (μ.real Set.univ * (4 * (2 : ℝ) ^ (4 * α) *
          (2 : ℝ) ^ (2 * (k : ℝ) + 2 * (ℓ' : ℝ) - α * (2 * (k : ℝ) + (ℓ' : ℝ))))) := by
      refine (measure_mono hsub).trans ((prod_cylinder_measure_le μ hgrowth hr hrR).trans_eq ?_)
      congr 2
      rw [hr_eq, hR_eq, two_rpow_sq, ← Real.rpow_sub two_pos, ← Real.rpow_mul two_pos.le,
        show (4 : ℝ) * (2 : ℝ) ^ α *
            (2 : ℝ) ^ (6 - 2 * (k : ℝ) - 2 * (3 - 2 * (k : ℝ) - (ℓ' : ℝ))) *
            (2 : ℝ) ^ ((3 - 2 * (k : ℝ) - (ℓ' : ℝ)) * α) =
          4 * ((2 : ℝ) ^ α * (2 : ℝ) ^ ((3 - 2 * (k : ℝ) - (ℓ' : ℝ)) * α)) *
            (2 : ℝ) ^ (6 - 2 * (k : ℝ) - 2 * (3 - 2 * (k : ℝ) - (ℓ' : ℝ))) by ring,
        ← Real.rpow_add two_pos, mul_assoc 4 _ _, ← Real.rpow_add two_pos]
      have h4eq : 4 * (2 : ℝ) ^ (α + (3 - 2 * (k : ℝ) - (ℓ' : ℝ)) * α +
          (6 - 2 * (k : ℝ) - 2 * (3 - 2 * (k : ℝ) - (ℓ' : ℝ)))) =
          4 * (2 : ℝ) ^ (4 * α) *
            (2 : ℝ) ^ (2 * (k : ℝ) + 2 * (ℓ' : ℝ) - α * (2 * (k : ℝ) + (ℓ' : ℝ))) := by
        rw [mul_assoc (4 : ℝ), ← Real.rpow_add two_pos]
        congr 2; ring
      rw [h4eq]
    refine (setLIntegral_le_of_bound_of_measure_le (μ.prod μ)
      (measurableSet_nonedgeShell μ k ℓ') hA hpt hmeas).trans (ENNReal.ofReal_le_ofReal ?_)
    have hexp : (4 * (k : ℝ) + (ℓ' : ℝ)) +
        (2 * (k : ℝ) + 2 * (ℓ' : ℝ) - α * (2 * (k : ℝ) + (ℓ' : ℝ))) ≤
        3 * (3 - α) + (j : ℝ) * (3 - α) := by
      have hkl : 2 * (k : ℝ) + (ℓ' : ℝ) ≤ (j : ℝ) + 3 := by
        exact_mod_cast (show 2 * k + ℓ' ≤ j + 3 by omega)
      nlinarith
    have hpow : (2 : ℝ) ^ (4 * (k : ℝ) + (ℓ' : ℝ)) *
        (2 : ℝ) ^ (2 * (k : ℝ) + 2 * (ℓ' : ℝ) - α * (2 * (k : ℝ) + (ℓ' : ℝ))) ≤
        (2 : ℝ) ^ (3 * (3 - α)) * (2 : ℝ) ^ ((j : ℝ) * (3 - α)) := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; exact two_rpow_le hexp
    calc A * (μ.real Set.univ * (4 * (2 : ℝ) ^ (4 * α) *
            (2 : ℝ) ^ (2 * (k : ℝ) + 2 * (ℓ' : ℝ) - α * (2 * (k : ℝ) + (ℓ' : ℝ)))))
        = 16 * C₁ * (2 : ℝ) ^ (4 * α) * μ.real Set.univ * (j : ℝ) ^ 2 *
            ((2 : ℝ) ^ (4 * (k : ℝ) + (ℓ' : ℝ)) *
              (2 : ℝ) ^ (2 * (k : ℝ) + 2 * (ℓ' : ℝ) - α * (2 * (k : ℝ) + (ℓ' : ℝ)))) := by
            dsimp [A]; ring
      _ ≤ 16 * C₁ * (2 : ℝ) ^ (4 * α) * μ.real Set.univ * (j : ℝ) ^ 2 *
            ((2 : ℝ) ^ (3 * (3 - α)) * (2 : ℝ) ^ ((j : ℝ) * (3 - α))) := by gcongr
      _ = 16 * C₁ * (2 : ℝ) ^ (4 * α + 3 * (3 - α)) * μ.real Set.univ * (j : ℝ) ^ 2 *
            (2 : ℝ) ^ ((j : ℝ) * (3 - α)) := by rw [Real.rpow_add two_pos]; ring
  have hinner_sum : ∀ k ∈ Finset.Icc 1 (j / 2),
      ∫⁻ p in ⋃ ℓ' ∈ Finset.Icc 0 (j - 2 * k + 3), nonedgeShell μ k ℓ',
          collarOscBound ε j (p.1 - p.2) ∂(μ.prod μ) ≤
        ENNReal.ofReal (5 * (j : ℝ) * (16 * C₁ * (2 : ℝ) ^ (4 * α + 3 * (3 - α)) *
          μ.real Set.univ * (j : ℝ) ^ 2 * (2 : ℝ) ^ ((j : ℝ) * (3 - α)))) := by
    intro k hk
    have hk_le : k ≤ j / 2 := (Finset.mem_Icc.mp hk).2
    refine (setLIntegral_biUnion_const_le (μ.prod μ) (fun p ↦ collarOscBound ε j (p.1 - p.2))
      (Finset.Icc 0 (j - 2 * k + 3)) (nonedgeShell μ k) (hterm k hk)).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : ((Finset.Icc 0 (j - 2 * k + 3)).card : ℝ) ≤ 5 * (j : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (show j - 2 * k + 3 + 1 - 0 ≤ 5 * j by omega)
    gcongr
  refine (setLIntegral_biUnion_const_le (μ.prod μ) (fun p ↦ collarOscBound ε j (p.1 - p.2))
    (Finset.Icc 1 (j / 2)) (fun k ↦ ⋃ ℓ' ∈ Finset.Icc 0 (j - 2 * k + 3), nonedgeShell μ k ℓ')
    hinner_sum).trans (ENNReal.ofReal_le_ofReal ?_)
  have hcard_k : ((Finset.Icc 1 (j / 2)).card : ℝ) ≤ (j : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (show j / 2 + 1 - 1 ≤ j by omega)
  calc ((Finset.Icc 1 (j / 2)).card : ℝ) * (5 * (j : ℝ) * (16 * C₁ *
          (2 : ℝ) ^ (4 * α + 3 * (3 - α)) * μ.real Set.univ * (j : ℝ) ^ 2 *
          (2 : ℝ) ^ ((j : ℝ) * (3 - α))))
      ≤ (j : ℝ) * (5 * (j : ℝ) * (16 * C₁ * (2 : ℝ) ^ (4 * α + 3 * (3 - α)) *
          μ.real Set.univ * (j : ℝ) ^ 2 * (2 : ℝ) ^ ((j : ℝ) * (3 - α)))) := by gcongr
    _ = C * μ.real Set.univ * (j : ℝ) ^ 4 * (2 : ℝ) ^ ((j : ℝ) * (3 - α)) := by dsimp [C]; ring

end FourCases

/-! ### 4. Combined Frequency-Box Growth Bound and Collar Energy Finiteness -/

section CombinedTheorems

/-- Dyadic growth estimate on the spherical-collar frequency-box $L^2$ Fourier integral for
`2 < α < 3` and `1 ≤ j` under `parabolicGrowth α μ ≤ 1` and
`Measure.support μ ⊆ closedBall 0 (1 / 16)`. -/
theorem lintegral_planarSphereCollar_planarFreqBox_growth_le {ε α : ℝ} (hε : 0 < ε)
    (hα2 : 2 < α) (hα3 : α < 3) (μ : Measure (EuclideanSpace ℝ (Fin 3))) [IsFiniteMeasure μ]
    (hsupp : Measure.support μ ⊆ Metric.closedBall 0 (1 / 16))
    (hgrowth : parabolicGrowth α μ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ), 1 ≤ j →
      ∫⁻ v in planarSphereCollar ε, ∫⁻ ζ in planarFreqBox j,
          ENNReal.ofReal
            (‖MeasureTheory.fourierMeasure (μ.map (planarCoordMap v.1)) ζ‖ ^ 2)
          ∂volume ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ≤
        ENNReal.ofReal
          (C * (μ.real Set.univ + 1) * (j : ℝ) ^ 4 * (2 : ℝ) ^ ((j : ℝ) * (3 - α))) := by
  obtain ⟨C₁, hC₁, hcase1⟩ :=
    lintegral_planarSphereCollar_highk_lowell_le hε hα3 μ hsupp hgrowth
  obtain ⟨C₂, hC₂, hcase2⟩ :=
    lintegral_planarSphereCollar_highk_highell_le hε hα2 hα3 μ hsupp hgrowth
  obtain ⟨C₃, hC₃, hcase3⟩ :=
    lintegral_planarSphereCollar_lowk_easy_le hε hα3 μ hsupp hgrowth
  obtain ⟨C₄, hC₄, hcase4a⟩ :=
    lintegral_planarSphereCollar_lowk_hard_edge_le hε μ hsupp hgrowth
  obtain ⟨C₅, hC₅, hcase4b⟩ :=
    lintegral_planarSphereCollar_lowk_hard_nonedge_le hε hα3 μ hsupp hgrowth
  let C : ℝ := 4 + C₁ + C₂ + C₃ + C₄ + C₅
  refine ⟨C, by positivity, fun j hj ↦ ?_⟩
  let S₀ : Set (Euc3 × Euc3) := {p | parabolicNorm (p.1 - p.2) < (2 : ℝ) ^ (-(j : ℤ))}
  let T₁ : Set (Euc3 × Euc3) :=
    ⋃ k ∈ Finset.Icc (j / 2 + 1) j, ⋃ ℓ ∈ Finset.Icc 0 (j - k), eucShell μ k ℓ
  let T₂ : Set (Euc3 × Euc3) :=
    ⋃ k ∈ Finset.Icc (j / 2 + 1) j, ⋃ ℓ ∈ Finset.Icc (j - k + 1) (k + 2), eucShell μ k ℓ
  let T₃ : Set (Euc3 × Euc3) :=
    ⋃ k ∈ Finset.Icc 1 (j / 2), ⋃ ℓ ∈ (Finset.Icc 0 (k + 2)).filter (· + 3 ≤ k), eucShell μ k ℓ
  let T₄ₐ : Set (Euc3 × Euc3) := ⋃ k ∈ Finset.Icc 1 (j / 2), edgeShell μ j k
  let T₄b : Set (Euc3 × Euc3) :=
    ⋃ k ∈ Finset.Icc 1 (j / 2), ⋃ ℓ' ∈ Finset.Icc 0 (j - 2 * k + 3), nonedgeShell μ k ℓ'
  let U : Set (Euc3 × Euc3) := S₀ ∪ (T₁ ∪ (T₂ ∪ (T₃ ∪ (T₄ₐ ∪ T₄b))))
  have hS₀_meas : MeasurableSet S₀ :=
    (isOpen_lt ((continuous_parabolicNorm 2).comp
      (continuous_fst.sub continuous_snd)) continuous_const).measurableSet
  have hT₁_meas : MeasurableSet T₁ := MeasurableSet.biUnion (Set.toFinite _).countable fun k _ ↦
    MeasurableSet.biUnion (Set.toFinite _).countable fun ℓ _ ↦ measurableSet_eucShell μ k ℓ
  have hT₂_meas : MeasurableSet T₂ := MeasurableSet.biUnion (Set.toFinite _).countable fun k _ ↦
    MeasurableSet.biUnion (Set.toFinite _).countable fun ℓ _ ↦ measurableSet_eucShell μ k ℓ
  have hT₃_meas : MeasurableSet T₃ := MeasurableSet.biUnion (Set.toFinite _).countable fun k _ ↦
    MeasurableSet.biUnion (Set.toFinite _).countable fun ℓ _ ↦ measurableSet_eucShell μ k ℓ
  have hT₄ₐ_meas : MeasurableSet T₄ₐ := MeasurableSet.biUnion (Set.toFinite _).countable fun k _ ↦
    measurableSet_edgeShell μ j k
  have hT₄b_meas : MeasurableSet T₄b := MeasurableSet.biUnion (Set.toFinite _).countable fun k _ ↦
    MeasurableSet.biUnion (Set.toFinite _).countable fun ℓ' _ ↦ measurableSet_nonedgeShell μ k ℓ'
  have hU_meas : MeasurableSet U :=
    hS₀_meas.union (hT₁_meas.union (hT₂_meas.union (hT₃_meas.union (hT₄ₐ_meas.union hT₄b_meas))))
  let G : Set (Euc3 × Euc3) :=
    {p | p.1 ∈ Measure.support μ ∧ p.2 ∈ Measure.support μ ∧ p.1 ≠ p.2}
  have hGc_null : (μ.prod μ) Gᶜ = 0 := by
    have hsub : Gᶜ ⊆ ((Measure.support μ)ᶜ ×ˢ Set.univ) ∪
        (Set.univ ×ˢ (Measure.support μ)ᶜ) ∪ {p : Euc3 × Euc3 | p.1 = p.2} := by
      intro p hp
      simp only [mem_compl_iff, mem_ofPred_eq, G, not_and, Classical.not_not] at hp
      by_cases h1 : p.1 ∈ Measure.support μ
      · by_cases h2 : p.2 ∈ Measure.support μ
        · exact Or.inr (hp h1 h2)
        · exact Or.inl (Or.inr ⟨mem_univ _, h2⟩)
      · exact Or.inl (Or.inl ⟨h1, mem_univ _⟩)
    have hdiag := prod_diag_eq_zero_of_parabolicGrowth_lt_top (n := 2) (α := α)
      (by linarith) (hgrowth.trans_lt (by norm_num))
    refine measure_mono_null hsub (measure_union_null (measure_union_null ?_ ?_) hdiag)
    · rw [Measure.prod_prod, Measure.measure_compl_support, zero_mul]
    · rw [Measure.prod_prod, Measure.measure_compl_support, mul_zero]
  have hGU : G ⊆ U := by
    intro p hp
    by_cases h0 : p ∈ S₀
    · exact Or.inl h0
    · right
      have hlo : (2 : ℝ) ^ (-(j : ℤ)) ≤ parabolicNorm (p.1 - p.2) := not_lt.mp h0
      have hhi : parabolicNorm (p.1 - p.2) < (2 : ℝ) ^ ((-1 : ℤ) + 1) := by
        simpa using parabolicNorm_lt_one_of_mem_closedBall hsupp hp.1 hp.2.1
      obtain ⟨m, hm, hm1, hm2⟩ :=
        exists_zpow_shell_Icc (-(j : ℤ)) (-1) (by omega) hlo hhi
      rw [Finset.mem_Icc] at hm
      let k : ℕ := (-m).toNat
      have hk_mem : k ∈ Finset.Icc 1 j := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hk_shell : p ∈ parShell μ k := ⟨hp.1, hp.2.1, hp.2.2,
        by convert hm1 using 2; omega, by convert hm2 using 2; omega⟩
      obtain ⟨ℓ, hℓ_mem, hℓ_shell⟩ := parShell_mem_eucShell hsupp hk_shell
      rw [Finset.mem_Icc] at hk_mem hℓ_mem
      by_cases hkh : j / 2 + 1 ≤ k
      · by_cases hℓ_lo : ℓ ≤ j - k
        · exact Or.inl (mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ⟨hkh, hk_mem.2⟩,
            mem_iUnion₂.mpr ⟨ℓ, Finset.mem_Icc.mpr ⟨hℓ_mem.1, hℓ_lo⟩, hℓ_shell⟩⟩)
        · exact Or.inr (Or.inl (mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ⟨hkh, hk_mem.2⟩,
            mem_iUnion₂.mpr ⟨ℓ, Finset.mem_Icc.mpr ⟨by omega, hℓ_mem.2⟩, hℓ_shell⟩⟩))
      · have hk_lo : k ∈ Finset.Icc 1 (j / 2) := Finset.mem_Icc.mpr ⟨hk_mem.1, by omega⟩
        by_cases hℓk : ℓ + 3 ≤ k
        · exact Or.inr (Or.inr (Or.inl (mem_iUnion₂.mpr ⟨k, hk_lo,
            mem_iUnion₂.mpr ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hℓ_mem, hℓk⟩,
              hℓ_shell⟩⟩)))
        · have hhard : p ∈ hardShell μ k := by
            refine ⟨hk_shell, hℓ_shell.2.2.trans_le ?_⟩
            rw [two_zpow_eq_rpow, two_zpow_eq_rpow]
            exact two_rpow_le (by exact_mod_cast (show -(k : ℤ) - (ℓ : ℤ) + 1 ≤ -(2 * k : ℤ) + 3
              by omega))
          by_cases hedge : ‖spatialPart (p.1 - p.2)‖ ≤ (2 : ℝ) ^ (-(j : ℤ))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_iUnion₂.mpr ⟨k, hk_lo, hhard, hedge⟩))))
          · have hsp_lo : (2 : ℝ) ^ (-(j : ℤ)) ≤ ‖spatialPart (p.1 - p.2)‖ :=
              (not_le.mp hedge).le
            have hsp_hi : ‖spatialPart (p.1 - p.2)‖ < (2 : ℝ) ^ ((-(2 * k : ℤ) + 2) + 1) :=
              (norm_spatialPart_le _).trans_lt (by convert hhard.2 using 2; ring)
            obtain ⟨m', hm', hm1', hm2'⟩ := exists_zpow_shell_Icc (-(j : ℤ)) (-(2 * k : ℤ) + 2)
              (by have := (Finset.mem_Icc.mp hk_lo).2; omega) hsp_lo hsp_hi
            rw [Finset.mem_Icc] at hm'
            let ℓ' : ℕ := (-(2 * k : ℤ) + 2 - m').toNat
            have hℓ'_mem : ℓ' ∈ Finset.Icc 0 (j - 2 * k + 3) := Finset.mem_Icc.mpr
              ⟨Nat.zero_le _, by have := (Finset.mem_Icc.mp hk_lo).2; omega⟩
            refine Or.inr (Or.inr (Or.inr (Or.inr (mem_iUnion₂.mpr ⟨k, hk_lo,
              mem_iUnion₂.mpr ⟨ℓ', hℓ'_mem, hhard, ?_, ?_⟩⟩))))
            · convert hm1' using 2; omega
            · convert hm2' using 2; omega
  have hUc_null : (μ.prod μ) Uᶜ = 0 := measure_mono_null (compl_subset_compl.mpr hGU) hGc_null
  have hsplit_U : ∫⁻ p : Euc3 × Euc3, collarOscBound ε j (p.1 - p.2) ∂(μ.prod μ) =
      ∫⁻ p in U, collarOscBound ε j (p.1 - p.2) ∂(μ.prod μ) := by
    rw [← lintegral_add_compl (fun p ↦ collarOscBound ε j (p.1 - p.2)) hU_meas,
      Measure.restrict_eq_zero.mpr hUc_null, lintegral_zero_measure, add_zero]
  have hU_le : ∫⁻ p in U, collarOscBound ε j (p.1 - p.2) ∂(μ.prod μ) ≤
      (∫⁻ p in S₀, collarOscBound ε j (p.1 - p.2) ∂(μ.prod μ)) +
      (∫⁻ p in T₁, collarOscBound ε j (p.1 - p.2) ∂(μ.prod μ)) +
      (∫⁻ p in T₂, collarOscBound ε j (p.1 - p.2) ∂(μ.prod μ)) +
      (∫⁻ p in T₃, collarOscBound ε j (p.1 - p.2) ∂(μ.prod μ)) +
      (∫⁻ p in T₄ₐ, collarOscBound ε j (p.1 - p.2) ∂(μ.prod μ)) +
      (∫⁻ p in T₄b, collarOscBound ε j (p.1 - p.2) ∂(μ.prod μ)) := by
    have h1 := setLIntegral_union_le (μ.prod μ) (fun p ↦ collarOscBound ε j (p.1 - p.2)) S₀
      (T₁ ∪ (T₂ ∪ (T₃ ∪ (T₄ₐ ∪ T₄b))))
    have h2 := setLIntegral_union_le (μ.prod μ) (fun p ↦ collarOscBound ε j (p.1 - p.2)) T₁
      (T₂ ∪ (T₃ ∪ (T₄ₐ ∪ T₄b)))
    have h3 := setLIntegral_union_le (μ.prod μ) (fun p ↦ collarOscBound ε j (p.1 - p.2)) T₂
      (T₃ ∪ (T₄ₐ ∪ T₄b))
    have h4 := setLIntegral_union_le (μ.prod μ) (fun p ↦ collarOscBound ε j (p.1 - p.2)) T₃
      (T₄ₐ ∪ T₄b)
    have h5 := setLIntegral_union_le (μ.prod μ) (fun p ↦ collarOscBound ε j (p.1 - p.2)) T₄ₐ T₄b
    change ∫⁻ p in S₀ ∪ (T₁ ∪ (T₂ ∪ (T₃ ∪ (T₄ₐ ∪ T₄b)))), _ ∂(μ.prod μ) ≤ _
    refine (h1.trans (add_le_add le_rfl (h2.trans (add_le_add le_rfl
      (h3.trans (add_le_add le_rfl (h4.trans (add_le_add le_rfl h5)))))))).trans_eq (by ring)
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj_sq : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
  have hj2_4 : (j : ℝ) ^ 2 ≤ (j : ℝ) ^ 4 := by nlinarith
  have hj3_4 : (j : ℝ) ^ 3 ≤ (j : ℝ) ^ 4 := by nlinarith
  have hj1_4 : (1 : ℝ) ≤ (j : ℝ) ^ 4 := by nlinarith
  have hS₀_le : ∫⁻ p in S₀, collarOscBound ε j (p.1 - p.2) ∂(μ.prod μ) ≤
      ENNReal.ofReal (4 * μ.real Set.univ * (j : ℝ) ^ 4 * (2 : ℝ) ^ ((j : ℝ) * (3 - α))) := by
    refine (lintegral_planarSphereCollar_small_parabolic_le j ε μ hgrowth).trans
      (ENNReal.ofReal_le_ofReal ?_)
    calc 4 * μ.real Set.univ * (2 : ℝ) ^ ((j : ℝ) * (3 - α))
        = 4 * μ.real Set.univ * 1 * (2 : ℝ) ^ ((j : ℝ) * (3 - α)) := by ring
      _ ≤ 4 * μ.real Set.univ * (j : ℝ) ^ 4 * (2 : ℝ) ^ ((j : ℝ) * (3 - α)) := by gcongr
  have hT₂_le : ∫⁻ p in T₂, collarOscBound ε j (p.1 - p.2) ∂(μ.prod μ) ≤
      ENNReal.ofReal (C₂ * μ.real Set.univ * (j : ℝ) ^ 4 * (2 : ℝ) ^ ((j : ℝ) * (3 - α))) :=
    (hcase2 j hj).trans (ENNReal.ofReal_le_ofReal (by gcongr))
  have hT₄ₐ_le : ∫⁻ p in T₄ₐ, collarOscBound ε j (p.1 - p.2) ∂(μ.prod μ) ≤
      ENNReal.ofReal (C₄ * μ.real Set.univ * (j : ℝ) ^ 4 * (2 : ℝ) ^ ((j : ℝ) * (3 - α))) :=
    (hcase4a j hj).trans (ENNReal.ofReal_le_ofReal (by gcongr))
  refine (lintegral_planarSphereCollar_planarFreqBox_le j ε μ).trans ?_
  change ∫⁻ p : Euc3 × Euc3, collarOscBound ε j (p.1 - p.2) ∂(μ.prod μ) ≤ _
  rw [hsplit_U]
  refine hU_le.trans ?_
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    hS₀_le (hcase1 j hj)) hT₂_le) (hcase3 j hj)) hT₄ₐ_le) (hcase4b j hj)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum_eq : 4 * μ.real Set.univ * (j : ℝ) ^ 4 * (2 : ℝ) ^ ((j : ℝ) * (3 - α)) +
      C₁ * μ.real Set.univ * (j : ℝ) ^ 4 * (2 : ℝ) ^ ((j : ℝ) * (3 - α)) +
      C₂ * μ.real Set.univ * (j : ℝ) ^ 4 * (2 : ℝ) ^ ((j : ℝ) * (3 - α)) +
      C₃ * μ.real Set.univ * (j : ℝ) ^ 4 * (2 : ℝ) ^ ((j : ℝ) * (3 - α)) +
      C₄ * μ.real Set.univ * (j : ℝ) ^ 4 * (2 : ℝ) ^ ((j : ℝ) * (3 - α)) +
      C₅ * μ.real Set.univ * (j : ℝ) ^ 4 * (2 : ℝ) ^ ((j : ℝ) * (3 - α)) =
      C * μ.real Set.univ * (j : ℝ) ^ 4 * (2 : ℝ) ^ ((j : ℝ) * (3 - α)) := by
    dsimp [C]; ring
  rw [hsum_eq]
  have hμ_le : μ.real Set.univ ≤ μ.real Set.univ + 1 := le_add_of_nonneg_right zero_le_one
  gcongr

/-- Finiteness of the parabolic $s$-energy integral over the Grassmannian collar
`planarGrassmannianCollar ε` for `2 < s < α < 3` and `ε > 0` under `parabolicGrowth α μ ≤ 1`
and `Measure.support μ ⊆ closedBall 0 (1 / 16)`. -/
theorem lintegral_planarGrassmannianCollar_parabolicEnergy_lt_top {ε s α : ℝ} (hε : 0 < ε)
    (hs2 : 2 < s) (hsα : s < α) (hα3 : α < 3)
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) [IsFiniteMeasure μ]
    (hsupp : Measure.support μ ⊆ Metric.closedBall 0 (1 / 16))
    (hgrowth : parabolicGrowth α μ ≤ 1) :
    ∫⁻ P in planarGrassmannianCollar ε, parabolicEnergy s (μ.map P.1)
        ∂(grassmannianMeasure 3 2 (by decide)) < ⊤ := by
  obtain ⟨C_col, _, hcol⟩ :=
    parabolicEnergy_planarGrassmannianCollar_le hε (by linarith : 0 ≤ s)
  obtain ⟨C_ft, _, hft⟩ :=
    quarticEnergy_le_fourierEnergy (s := s) (by linarith : 1 < s) (by linarith : s < 3)
  obtain ⟨C₀, hC₀_lt, hdyad⟩ :=
    fourier_collar_le_dyadic_sum (s := s) (by linarith : 0 < s) (by linarith : s < 3) ε μ
  obtain ⟨C_gr, _, hgrowth_box⟩ :=
    lintegral_planarSphereCollar_planarFreqBox_growth_le hε (hs2.trans hsα) hα3 μ hsupp hgrowth
  have : Nontrivial Euc3 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  have hq_meas : Measurable (quarticKernelENNReal (n := 1) s) := by
    rw [show quarticKernelENNReal (n := 1) s =
        fun w : EuclideanSpace ℝ (Fin 1) × ℝ ↦ ENNReal.ofReal (‖w.1‖ ^ 4 + w.2 ^ 2) ^ (-s / 4)
      from funext (quarticKernelENNReal_def s)]
    exact ENNReal.continuous_rpow_const.measurable.comp (ENNReal.measurable_ofReal.comp
      (((continuous_fst.norm.pow 4).add (continuous_snd.pow 2)).measurable))
  have hstep1 : ∫⁻ P in planarGrassmannianCollar ε, parabolicEnergy s (μ.map P.1)
        ∂(grassmannianMeasure 3 2 (by decide)) ≤
      ENNReal.ofReal C_col * ENNReal.ofReal C_ft *
        ∫⁻ v in planarSphereCollar ε, ∫⁻ ζ : Euc2,
          quarticKernelENNReal (n := 1) (3 - s) (EuclideanSpace.single 0 (ζ.ofLp 0), ζ.ofLp 1) *
            ENNReal.ofReal (‖MeasureTheory.fourierMeasure (μ.map (planarCoordMap v.1)) ζ‖ ^ 2)
          ∂volume ∂σ[3] := by
    refine (hcol μ).trans ?_
    rw [mul_assoc]
    have hv_le : ∀ v : Sph3, (∫⁻ x, ∫⁻ y, quarticKernelENNReal (n := 1) s
          (EuclideanSpace.single 0 ((planarCoordMap v.1 (x - y)).ofLp 0),
            (planarCoordMap v.1 (x - y)).ofLp 1) ∂μ ∂μ) ≤
        ENNReal.ofReal C_ft * ∫⁻ ζ : Euc2,
          quarticKernelENNReal (n := 1) (3 - s) (EuclideanSpace.single 0 (ζ.ofLp 0), ζ.ofLp 1) *
            ENNReal.ofReal (‖MeasureTheory.fourierMeasure (μ.map (planarCoordMap v.1)) ζ‖ ^ 2)
          ∂volume := by
      intro v
      let T : Euc3 →L[ℝ] Euc2 := planarCoordMap v.1
      have hm_xy : Measurable fun p : Euc2 × Euc2 ↦ quarticKernelENNReal (n := 1) s
          (EuclideanSpace.single 0 ((p.1 - p.2).ofLp 0), (p.1 - p.2).ofLp 1) := by
        have hsingle : Continuous fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r := by
          rw [show (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) =
              fun r : ℝ ↦ r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) from by
            ext r i; rw [Subsingleton.elim i 0]; simp]
          exact continuous_id.smul continuous_const
        exact hq_meas.comp ((hsingle.comp ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
          (continuous_fst.sub continuous_snd))).measurable.prodMk
          (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
            (continuous_fst.sub continuous_snd)).measurable))
      have hmap_eq : (∫⁻ x, ∫⁻ y, quarticKernelENNReal (n := 1) s
            (EuclideanSpace.single 0 ((T (x - y)).ofLp 0), (T (x - y)).ofLp 1) ∂μ ∂μ) =
          ∫⁻ x', ∫⁻ y', quarticKernelENNReal (n := 1) s
            (EuclideanSpace.single 0 ((x' - y').ofLp 0), (x' - y').ofLp 1)
            ∂(μ.map T) ∂(μ.map T) := by
        have hinner : ∀ x' : Euc2, (∫⁻ y', quarticKernelENNReal (n := 1) s
              (EuclideanSpace.single 0 ((x' - y').ofLp 0), (x' - y').ofLp 1) ∂(μ.map T)) =
            ∫⁻ y, quarticKernelENNReal (n := 1) s
              (EuclideanSpace.single 0 ((x' - T y).ofLp 0), (x' - T y).ofLp 1) ∂μ :=
          fun x' ↦ lintegral_map (hm_xy.comp (measurable_const.prodMk measurable_id))
            T.continuous.measurable
        simp_rw [hinner]
        have hm_outer : Measurable fun x' : Euc2 ↦ ∫⁻ y, quarticKernelENNReal (n := 1) s
            (EuclideanSpace.single 0 ((x' - T y).ofLp 0), (x' - T y).ofLp 1) ∂μ :=
          (hm_xy.comp (measurable_fst.prodMk (T.continuous.measurable.comp
            measurable_snd))).lintegral_prod_right'
        rw [lintegral_map hm_outer T.continuous.measurable]
        exact lintegral_congr fun x ↦ lintegral_congr fun y ↦ by rw [← T.map_sub]
      rw [hmap_eq]
      exact hft (μ.map T)
    gcongr
    refine (lintegral_mono hv_le).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  let r : ℝ := (2 : ℝ) ^ (-(α - s))
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_norm : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr_pos.le]
    dsimp [r]; rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  have hsumm_base : Summable (fun n : ℕ ↦ (n : ℝ) ^ 4 * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 4 hr_norm
  have hsumm : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ 4 * r ^ (j + 1)) :=
    (summable_nat_add_iff 1).mpr hsumm_base
  let S : ℝ := ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ 4 * r ^ (j + 1)
  have hS_nn : 0 ≤ S := tsum_nonneg fun j ↦ by positivity
  let M : ℝ := C_gr * (μ.real Set.univ + 1)
  have hM_nn : 0 ≤ M := by positivity
  have htsum_le : (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) * (3 - s))) *
      ∫⁻ v in planarSphereCollar ε, ∫⁻ ζ in planarFreqBox (j + 1),
        ENNReal.ofReal (‖MeasureTheory.fourierMeasure (μ.map (planarCoordMap v.1)) ζ‖ ^ 2)
        ∂volume ∂σ[3]) ≤ ENNReal.ofReal (M * S) := by
    have hterm_le : ∀ j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) * (3 - s))) *
        ∫⁻ v in planarSphereCollar ε, ∫⁻ ζ in planarFreqBox (j + 1),
          ENNReal.ofReal (‖MeasureTheory.fourierMeasure (μ.map (planarCoordMap v.1)) ζ‖ ^ 2)
          ∂volume ∂σ[3] ≤
        ENNReal.ofReal M * ENNReal.ofReal (((j + 1 : ℕ) : ℝ) ^ 4 * r ^ (j + 1)) := fun j ↦ by
      have hg := hgrowth_box (j + 1) (Nat.succ_pos _)
      calc ENNReal.ofReal ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) * (3 - s))) *
            ∫⁻ v in planarSphereCollar ε, ∫⁻ ζ in planarFreqBox (j + 1),
              ENNReal.ofReal (‖MeasureTheory.fourierMeasure (μ.map (planarCoordMap v.1)) ζ‖ ^ 2)
              ∂volume ∂σ[3]
          ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) * (3 - s))) *
              ENNReal.ofReal (C_gr * (μ.real Set.univ + 1) * ((j + 1 : ℕ) : ℝ) ^ 4 *
                (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (3 - α))) := by gcongr
        _ = ENNReal.ofReal (M * (((j + 1 : ℕ) : ℝ) ^ 4 * r ^ (j + 1))) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have hpow_eq : (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) * (3 - s)) *
                  (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (3 - α)) = r ^ (j + 1) := by
                rw [← Real.rpow_add two_pos]
                dsimp [r]; rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(α - s))) (j + 1),
                  ← Real.rpow_mul two_pos.le]
                congr 1; ring
              dsimp [M]; rw [← hpow_eq]; ring
        _ = ENNReal.ofReal M * ENNReal.ofReal (((j + 1 : ℕ) : ℝ) ^ 4 * r ^ (j + 1)) :=
              ENNReal.ofReal_mul hM_nn
    refine (tsum_le_tsum hterm_le).trans ?_
    rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul hM_nn]
    gcongr
    exact (ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hsumm).symm.le
  have hstep2 : ∫⁻ v in planarSphereCollar ε, ∫⁻ ζ : Euc2,
        quarticKernelENNReal (n := 1) (3 - s) (EuclideanSpace.single 0 (ζ.ofLp 0), ζ.ofLp 1) *
          ENNReal.ofReal (‖MeasureTheory.fourierMeasure (μ.map (planarCoordMap v.1)) ζ‖ ^ 2)
        ∂volume ∂σ[3] ≤
      C₀ + ENNReal.ofReal ((2 : ℝ) ^ (3 - s)) * ENNReal.ofReal (M * S) := by
    refine hdyad.trans ?_; gcongr
  refine (hstep1.trans (mul_le_mul_of_nonneg_left hstep2 zero_le)).trans_lt ?_
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    (ENNReal.add_lt_top.mpr
      ⟨hC₀_lt, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩)

end CombinedTheorems

end Papers.arxiv_2606_27191
