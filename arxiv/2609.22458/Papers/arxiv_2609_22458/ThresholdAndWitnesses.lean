module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Bessem Samet, "On the
   Zero-Mass Problem of Bandle, Levine, and Zhang", arXiv:2609.22458,
   https://arxiv.org/abs/2609.22458. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ParabolicCapacity.Nonexistence
public import Papers.arxiv_2609_22458.ZeroMass

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Critical Exponent Dichotomy, Bandle--Levine--Zhang Theorem, and Witnesses

Critical threshold framework, Bandle--Levine--Zhang positive/supercritical/negative-mass
counterparts, Piccirillo--Toscano--Toscano negative-part divergence remark, and explicit 3D
zero-mass non-vacuity witnesses for
$$\partial_t u - \Delta_x u = |u|^p + w(x) \qquad \text{in } (0, \infty) \times \mathbb{R}^N.$$

1. **Critical exponent and Bandle--Levine--Zhang regimes**:
   `TauCeti.PDE.blzCriticalExponent` ($p_c(N) = N / (N - 2)$ for $N \ge 3$), subcritical and
   critical positive-mass nonexistence, supercritical positive-mass and zero-mass steady-state
   global weak solutions (`TauCeti.PDE.blz_supercritical_zero_mass_existence` built by an
   intermediate-value balance between `supercriticalSteadyProfile` and `bumpSpatialTest`), and
   compactly supported negative-mass existence (`TauCeti.PDE.blz_neg_mass_existence`).
2. **Zero-mass critical dichotomy**:
   `TauCeti.PDE.zero_mass_critical_dichotomy` combines nonexistence for $1 < p \le p_c(N)$ with
   zero-mass steady global weak-solution existence for $p > p_c(N)$.
3. **Negative-part non-integrability remark**:
   for every nontrivial integrable zero-mass forcing $w$, $\int_E w^-(x)\,dx > 0$, whence
   $\int_0^\infty \int_E w^-(x)\,dx\,dt = \infty$
   (`TauCeti.PDE.not_integrableOn_negPart_Ioi_prod_of_integral_zero_not_ae_zero`).
4. **Explicit 3D zero-mass witnesses**:
   `TauCeti.PDE.zeroMassTwoBump3D` (difference of two translated smooth bumps in $\mathbb{R}^3$)
   with verified nonexistence at $p = 2$ and $p = 3$.

## Main declarations

* `TauCeti.PDE.blzCriticalExponent`, `TauCeti.PDE.blzCriticalExponent_def`,
  `TauCeti.PDE.one_lt_blzCriticalExponent`: critical exponent $p_c(N) = N / (N - 2)$.
* `TauCeti.PDE.blz_subcritical_pos_mass_nonexistence`,
  `TauCeti.PDE.blz_critical_pos_mass_nonexistence`,
  `TauCeti.PDE.blz_supercritical_pos_mass_existence`,
  `TauCeti.PDE.blz_supercritical_zero_mass_existence`,
  `TauCeti.PDE.blz_neg_mass_existence`: all regimes of the Bandle--Levine--Zhang theorem on
  `EuclideanSpace ℝ (Fin N)`.
* `TauCeti.PDE.zero_mass_critical_dichotomy`: sharp threshold dichotomy at $p_c(N)$ for zero-mass
  integrable forcings when $N \ge 3$.
* `TauCeti.PDE.integral_negPart_pos_of_integral_zero_not_ae_zero`,
  `TauCeti.PDE.lintegral_Ioi_prod_negPart_eq_top_of_integral_zero_not_ae_zero`,
  `TauCeti.PDE.not_integrableOn_negPart_Ioi_prod_of_integral_zero_not_ae_zero`: infinite
  space-time $L^1$ norm of $w^-$ for nontrivial zero-mass forcings.
* `TauCeti.PDE.zeroMassTwoBump3D`, `TauCeti.PDE.contDiff_zeroMassTwoBump3D`,
  `TauCeti.PDE.hasCompactSupport_zeroMassTwoBump3D`, `TauCeti.PDE.integrable_zeroMassTwoBump3D`,
  `TauCeti.PDE.integral_zeroMassTwoBump3D_eq_zero`, `TauCeti.PDE.zeroMassTwoBump3D_zero_pos`,
  `TauCeti.PDE.not_ae_eq_zero_zeroMassTwoBump3D`,
  `TauCeti.PDE.not_isGlobalWeakSemilinearHeat_zeroMassTwoBump3D_two`,
  `TauCeti.PDE.not_isGlobalWeakSemilinearHeat_zeroMassTwoBump3D_three`: concrete 3D zero-mass
  nonexistence witnesses.

## Source correspondence

* `paper.tex` (Section 1, lines 113–313):
  * Critical exponent $p_c = N / (N - 2)$ (lines 135–138, 210–213):
    `TauCeti.PDE.blzCriticalExponent`, `TauCeti.PDE.one_lt_blzCriticalExponent`.
  * Theorem `\label{T-BLZ}` (lines 159–206):
    * (i) `TauCeti.PDE.blz_subcritical_pos_mass_nonexistence`.
    * (ii) `TauCeti.PDE.blz_critical_pos_mass_nonexistence`.
    * (iii) `TauCeti.PDE.blz_supercritical_pos_mass_existence` and
      `TauCeti.PDE.blz_supercritical_zero_mass_existence`.
    * (iv) `TauCeti.PDE.blz_neg_mass_existence`.
  * Critical threshold summary (lines 132–138, 282–285):
    `TauCeti.PDE.zero_mass_critical_dichotomy`.
  * Piccirillo--Toscano--Toscano remark (lines 254–277):
    `TauCeti.PDE.integral_negPart_pos_of_integral_zero_not_ae_zero`,
    `TauCeti.PDE.lintegral_Ioi_prod_negPart_eq_top_of_integral_zero_not_ae_zero`,
    `TauCeti.PDE.not_integrableOn_negPart_Ioi_prod_of_integral_zero_not_ae_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Laplacian

namespace TauCeti.PDE

/-! ### 1. Bandle--Levine--Zhang Critical Exponent -/

section CriticalExponent

/-- Critical Fujita-type exponent $p_c(N) = N / (N - 2)$ of Bandle, Levine, and Zhang for
$N \ge 3$. -/
def blzCriticalExponent (N : ℕ) : ℝ :=
  (N : ℝ) / ((N : ℝ) - 2)

theorem blzCriticalExponent_def (N : ℕ) :
    blzCriticalExponent N = (N : ℝ) / ((N : ℝ) - 2) :=
  rfl

/-- For `3 ≤ N`, the critical exponent satisfies `1 < blzCriticalExponent N`. -/
theorem one_lt_blzCriticalExponent {N : ℕ} (hN : 3 ≤ N) : 1 < blzCriticalExponent N := by
  have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  rw [blzCriticalExponent_def, one_lt_div (by linarith)]
  linarith

end CriticalExponent

/-! ### 2. Bandle--Levine--Zhang Theorem and Supercritical Zero-Mass Existence -/

section BLZRegimes

/-- Subcritical positive-mass nonexistence on `ℝ^N`: for `N ≥ 3`, `1 < p < blzCriticalExponent N`,
and `w ∈ L^1(ℝ^N)` with `0 < ∫ w`, no global weak solution exists. -/
theorem blz_subcritical_pos_mass_nonexistence {N : ℕ} (hN : 3 ≤ N) {p : ℝ} (hp1 : 1 < p)
    (hp2 : p < blzCriticalExponent N) {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw_int : Integrable w) (hw_pos : 0 < ∫ x, w x)
    (u : ℝ × EuclideanSpace ℝ (Fin N) → ℝ) :
    ¬ IsGlobalWeakSemilinearHeat p w u := by
  have h3 : (3 : ℝ) ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
    simpa [finrank_euclideanSpace_fin] using (by exact_mod_cast hN : (3 : ℝ) ≤ N)
  have hN_sub : (0 : ℝ) < (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) - 2 := by linarith
  have hp_lt : p < (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) /
      ((Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) - 2) := by
    simpa [finrank_euclideanSpace_fin, blzCriticalExponent_def] using hp2
  have hmul : p * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) - 2) <
      Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) :=
    (lt_div_iff₀ hN_sub).mp hp_lt
  have hsub : (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) < 2 * Real.conjExponent p := by
    rw [Real.conjExponent, mul_div_assoc', lt_div_iff₀ (sub_pos.mpr hp1)]
    linarith
  exact not_isGlobalWeakSemilinearHeat_of_integral_pos_subcritical hp1 hsub hw_int hw_pos u

/-- Critical positive-mass nonexistence on `ℝ^N`: for `N ≥ 3`, `p = blzCriticalExponent N`, and
`w ∈ L^1(ℝ^N)` with `0 < ∫ w`, no global weak solution exists. -/
theorem blz_critical_pos_mass_nonexistence {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : p = blzCriticalExponent N) {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw_int : Integrable w) (hw_pos : 0 < ∫ x, w x)
    (u : ℝ × EuclideanSpace ℝ (Fin N) → ℝ) :
    ¬ IsGlobalWeakSemilinearHeat p w u :=
  not_isGlobalWeakSemilinearHeat_of_integral_pos_critical
    (by simpa [finrank_euclideanSpace_fin] using hN)
    (by simpa [finrank_euclideanSpace_fin, blzCriticalExponent_def] using hp)
    hw_int hw_pos u

/-- Supercritical positive-mass existence on `ℝ^N`: for `N ≥ 3` and `blzCriticalExponent N < p`,
there exist a continuous integrable forcing `w` with `0 < ∫ w` and a global weak solution `u`. -/
theorem blz_supercritical_pos_mass_existence {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : blzCriticalExponent N < p) :
    ∃ w : EuclideanSpace ℝ (Fin N) → ℝ,
      Continuous w ∧ Integrable w ∧ 0 < ∫ x, w x ∧
        ∃ u : ℝ × EuclideanSpace ℝ (Fin N) → ℝ, IsGlobalWeakSemilinearHeat p w u := by
  have hN3 : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
    simpa [finrank_euclideanSpace_fin] using hN
  have hp' : (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) /
      ((Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) - 2) < p := by
    simpa [finrank_euclideanSpace_fin, blzCriticalExponent_def] using hp
  obtain ⟨ε₀, hε₀, hspec⟩ :=
    exists_supercritical_positiveMass_globalWeakSemilinearHeat
      (E := EuclideanSpace ℝ (Fin N)) hN3 hp'
  obtain ⟨hc, hi, hpos, hu⟩ := hspec (ε₀ / 2) (half_pos hε₀) (half_lt_self hε₀)
  exact ⟨_, hc, hi, hpos, _, hu⟩

private lemma rpow_add_nonneg_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have hab : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have hmax : (max a b) ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg ha p)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hb p)
  calc
    (a + b) ^ p ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (add_nonneg ha hb) hab hp
    _ = 2 ^ p * (max a b) ^ p := Real.mul_rpow zero_le_two (le_max_of_le_left ha)
    _ ≤ 2 ^ p * (a ^ p + b ^ p) := mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg zero_le_two p)

private lemma integrable_add_mul_rpow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p ε s : ℝ} (hp : 0 < p)
    (hε : 0 < ε) (hs : 0 ≤ s) {v₀ η : E → ℝ} (hv₀_cont : Continuous v₀)
    (hv₀_pos : ∀ x, 0 < v₀ x) (hv₀_int : Integrable (fun x : E ↦ v₀ x ^ p))
    (hη_cont : Continuous η) (hη_nn : ∀ x, 0 ≤ η x)
    (hη_int : Integrable (fun x : E ↦ η x ^ p)) :
    Integrable (fun x : E ↦ (ε * v₀ x + s * η x) ^ p) := by
  let bound : E → ℝ := fun x ↦ 2 ^ p * (ε ^ p * v₀ x ^ p + s ^ p * η x ^ p)
  have hbound_int : Integrable bound :=
    ((hv₀_int.const_mul (ε ^ p)).add (hη_int.const_mul (s ^ p))).const_mul (2 ^ p)
  have hcont : Continuous (fun x : E ↦ (ε * v₀ x + s * η x) ^ p) :=
    ((continuous_const.mul hv₀_cont).add (continuous_const.mul hη_cont)).rpow_const fun x ↦
      Or.inl (add_pos_of_pos_of_nonneg (mul_pos hε (hv₀_pos x))
        (mul_nonneg hs (hη_nn x))).ne'
  refine hbound_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hpos_sum : 0 ≤ ε * v₀ x + s * η x :=
    add_nonneg (mul_nonneg hε.le (hv₀_pos x).le) (mul_nonneg hs (hη_nn x))
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos_sum p)]
  calc
    (ε * v₀ x + s * η x) ^ p
      ≤ 2 ^ p * ((ε * v₀ x) ^ p + (s * η x) ^ p) :=
          rpow_add_nonneg_le (mul_nonneg hε.le (hv₀_pos x).le)
            (mul_nonneg hs (hη_nn x)) hp.le
    _ = bound x := by
          rw [Real.mul_rpow hε.le (hv₀_pos x).le, Real.mul_rpow hs (hη_nn x)]

private lemma continuousOn_integral_add_mul_rpow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p ε S : ℝ} (hp : 0 < p) (hε : 0 < ε) (hS : 0 ≤ S) {v₀ η : E → ℝ}
    (hv₀_cont : Continuous v₀) (hv₀_pos : ∀ x, 0 < v₀ x)
    (hv₀_int : Integrable (fun x : E ↦ v₀ x ^ p)) (hη_cont : Continuous η)
    (hη_nn : ∀ x, 0 ≤ η x) (hη_int : Integrable (fun x : E ↦ η x ^ p)) :
    ContinuousOn (fun s : ℝ ↦ ∫ x : E, (ε * v₀ x + s * η x) ^ p) (Set.Icc 0 S) := by
  let bound : E → ℝ := fun x ↦ 2 ^ p * (ε ^ p * v₀ x ^ p + S ^ p * η x ^ p)
  have hbound_int : Integrable bound :=
    ((hv₀_int.const_mul (ε ^ p)).add (hη_int.const_mul (S ^ p))).const_mul (2 ^ p)
  refine continuousOn_of_dominated (bound := bound) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    hbound_int (ae_of_all _ fun x ↦ ?_)
  · exact (integrable_add_mul_rpow hp hε hs.1 hv₀_cont hv₀_pos hv₀_int
      hη_cont hη_nn hη_int).aestronglyMeasurable
  · refine ae_of_all _ fun x ↦ ?_
    have hpos_sum : 0 ≤ ε * v₀ x + s * η x :=
      add_nonneg (mul_nonneg hε.le (hv₀_pos x).le) (mul_nonneg hs.1 (hη_nn x))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos_sum p)]
    calc
      (ε * v₀ x + s * η x) ^ p
        ≤ (ε * v₀ x + S * η x) ^ p :=
            Real.rpow_le_rpow hpos_sum
              (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs.2 (hη_nn x))) hp.le
      _ ≤ 2 ^ p * ((ε * v₀ x) ^ p + (S * η x) ^ p) :=
            rpow_add_nonneg_le (mul_nonneg hε.le (hv₀_pos x).le) (mul_nonneg hS (hη_nn x)) hp.le
      _ = bound x := by
            rw [Real.mul_rpow hε.le (hv₀_pos x).le, Real.mul_rpow hS (hη_nn x)]
  · intro s hs
    refine ContinuousAt.continuousWithinAt ?_
    refine ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).rpow_const
      (Or.inl ?_))
    exact (add_pos_of_pos_of_nonneg (mul_pos hε (hv₀_pos x)) (mul_nonneg hs.1 (hη_nn x))).ne'

private lemma tendsto_integral_add_mul_rpow_atTop {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) {v₀ η : E → ℝ} (hv₀_cont : Continuous v₀)
    (hv₀_pos : ∀ x, 0 < v₀ x) (hv₀_int : Integrable (fun x : E ↦ v₀ x ^ p))
    (hη_cont : Continuous η) (hη_nn : ∀ x, 0 ≤ η x)
    (hη_int : Integrable (fun x : E ↦ η x ^ p)) (hCη_pos : 0 < ∫ x : E, η x ^ p) :
    Tendsto (fun s : ℝ ↦ ∫ x : E, (ε * v₀ x + s * η x) ^ p) atTop atTop := by
  have hlower : ∀ s ≥ (0 : ℝ), s ^ p * (∫ x : E, η x ^ p) ≤
      ∫ x : E, (ε * v₀ x + s * η x) ^ p := by
    intro s hs
    have hint_s := integrable_add_mul_rpow hp hε hs hv₀_cont hv₀_pos hv₀_int
      hη_cont hη_nn hη_int
    rw [← integral_const_mul (s ^ p) (fun x : E ↦ η x ^ p)]
    refine integral_mono (hη_int.const_mul (s ^ p)) hint_s fun x ↦ ?_
    rw [← Real.mul_rpow hs (hη_nn x)]
    exact Real.rpow_le_rpow (mul_nonneg hs (hη_nn x))
      (le_add_of_nonneg_left (mul_nonneg hε.le (hv₀_pos x).le)) hp.le
  have hlim : Tendsto (fun s : ℝ ↦ s ^ p * ∫ x : E, η x ^ p) atTop atTop :=
    (tendsto_rpow_atTop hp).atTop_mul_const hCη_pos
  exact tendsto_atTop_mono' atTop (eventually_ge_atTop 0 |>.mono hlower) hlim

private lemma integrable_integral_neg_laplacian_add_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ε t : ℝ) {v₀ η : E → ℝ} (hv₀_cd : ContDiff ℝ 2 v₀)
    (hv₀_int : Integrable (fun x : E ↦ -Δ v₀ x))
    (hη_cd : ContDiff ℝ 2 η) (hη_cs : HasCompactSupport η) :
    Integrable (fun x : E ↦ -Δ (fun y ↦ ε * v₀ y + t * η y) x) ∧
      ∫ x : E, -Δ (fun y ↦ ε * v₀ y + t * η y) x = ε * ∫ x : E, -Δ v₀ x := by
  have heq : (fun x : E ↦ -Δ (fun y ↦ ε * v₀ y + t * η y) x) =
      fun x : E ↦ ε * (-Δ v₀ x) + t * (-Δ η x) := by
    ext x
    have h1 : ContDiffAt ℝ 2 (ε • v₀) x := (contDiffAt_const (c := ε)).smul hv₀_cd.contDiffAt
    have h2 : ContDiffAt ℝ 2 (t • η) x := (contDiffAt_const (c := t)).smul hη_cd.contDiffAt
    have hsum : (fun y : E ↦ ε * v₀ y + t * η y) = (ε • v₀) + (t • η) := by
      ext y
      simp [smul_eq_mul]
    rw [hsum, h1.laplacian_add h2, InnerProductSpace.laplacian_smul ε hv₀_cd.contDiffAt,
      InnerProductSpace.laplacian_smul t hη_cd.contDiffAt]
    simp [smul_eq_mul]
    ring
  have hΔη_int : Integrable (fun x : E ↦ -Δ η x) :=
    hη_cd.continuous_laplacian.neg.integrable_of_hasCompactSupport hη_cs.laplacian.neg
  have hΔη_zero : ∫ x : E, -Δ η x = 0 := by
    rw [integral_neg, integral_laplacian_eq_zero_of_hasCompactSupport hη_cd hη_cs, neg_zero]
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact (hv₀_int.const_mul ε).add (hΔη_int.const_mul t)
  · rw [heq, integral_add (hv₀_int.const_mul ε) (hΔη_int.const_mul t),
      integral_const_mul, integral_const_mul, hΔη_zero, mul_zero, add_zero]

/-- Supercritical zero-mass existence on `ℝ^N`: for `N ≥ 3` and `blzCriticalExponent N < p`,
there exist a continuous, integrable, nontrivial zero-mass forcing `w` (`w ≠ 0`, `¬ w =ᵐ[volume] 0`,
`∫ w = 0`) and a steady global weak solution `u`. -/
theorem blz_supercritical_zero_mass_existence {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : blzCriticalExponent N < p) :
    ∃ w : EuclideanSpace ℝ (Fin N) → ℝ,
      Continuous w ∧ Integrable w ∧ w ≠ 0 ∧ ¬ w =ᵐ[volume] 0 ∧ ∫ x, w x = 0 ∧
        ∃ u : ℝ × EuclideanSpace ℝ (Fin N) → ℝ, IsGlobalWeakSemilinearHeat p w u := by
  have hp1 : 1 < p := (one_lt_blzCriticalExponent hN).trans hp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hN_fin : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
    simpa [finrank_euclideanSpace_fin] using hN
  have hp_crit : (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) /
      ((Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) - 2) < p := by
    simpa [finrank_euclideanSpace_fin, blzCriticalExponent_def] using hp
  let E := EuclideanSpace ℝ (Fin N)
  let v₀ : E → ℝ := supercriticalSteadyProfile E
  let η : E → ℝ := bumpSpatialTest E
  have hv₀_pos : ∀ x : E, 0 < v₀ x := supercriticalSteadyProfile_pos
  have hv₀_cd : ContDiff ℝ 2 v₀ := contDiff_supercriticalSteadyProfile
  have hlap_v₀_int : Integrable (fun x : E ↦ -Δ v₀ x) :=
    integrable_neg_laplacian_supercriticalSteadyProfile
  have hv₀_rpow_int : Integrable (fun x : E ↦ v₀ x ^ p) :=
    integrable_supercriticalSteadyProfile_rpow hN_fin hp_crit
  set A₀ : ℝ := ∫ x : E, -Δ v₀ x
  set B₀ : ℝ := ∫ x : E, v₀ x ^ p
  have hA₀_pos : 0 < A₀ := integral_neg_laplacian_supercriticalSteadyProfile_pos hN_fin
  have hB₀_pos : 0 < B₀ := integral_supercriticalSteadyProfile_rpow_pos hN_fin hp_crit
  have hη_nn : ∀ x : E, 0 ≤ η x := bumpSpatialTest_nonneg
  have hη_cd : ContDiff ℝ 2 η := contDiff_bumpSpatialTest
  have hη_cs : HasCompactSupport η := hasCompactSupport_bumpSpatialTest
  have hη_rpow_cont : Continuous (fun x : E ↦ η x ^ p) :=
    hη_cd.continuous.rpow_const fun x ↦ Or.inr hp0.le
  have hη_rpow_cs : HasCompactSupport (fun x : E ↦ η x ^ p) :=
    hη_cs.comp_left (g := fun t : ℝ ↦ t ^ p) (Real.zero_rpow hp0.ne')
  have hη_rpow_int : Integrable (fun x : E ↦ η x ^ p) :=
    hη_rpow_cont.integrable_of_hasCompactSupport hη_rpow_cs
  set Cη : ℝ := ∫ x : E, η x ^ p
  have hCη_pos : 0 < Cη := hη_rpow_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hη_rpow_cs (fun x ↦ Real.rpow_nonneg (hη_nn x) p) (x := (0 : E))
    (Real.rpow_pos_of_pos bumpSpatialTest_zero_pos p).ne'
  let idx₀ : Fin N := ⟨0, by omega⟩
  let x₀ : E := EuclideanSpace.single idx₀ (1 : ℝ)
  have hx₀_norm : ‖x₀‖ = 1 := EuclideanSpace.orthonormal_single.norm_eq_one idx₀
  have hx₀_notMem : x₀ ∉ tsupport η := fun hmem ↦ by
    have hball := mem_closedBall_zero_iff.mp (tsupport_bumpSpatialTest_subset_closedBall hmem)
    linarith [hx₀_norm]
  have hη_ev_x₀ : η =ᶠ[𝓝 x₀] 0 := notMem_tsupport_iff_eventuallyEq.mp hx₀_notMem
  have hη_x₀ : η x₀ = 0 := hη_ev_x₀.eq_of_nhds
  have hnegΔv₀_x₀ : 0 < -Δ v₀ x₀ := neg_laplacian_supercriticalSteadyProfile_pos hN_fin x₀
  have hv₀p_x₀ : 0 < v₀ x₀ ^ p := Real.rpow_pos_of_pos (hv₀_pos x₀) p
  let m : ℝ := min (A₀ / B₀) ((-Δ v₀ x₀) / (v₀ x₀ ^ p)) / 2
  have hm_pos : 0 < m :=
    half_pos (lt_min (div_pos hA₀_pos hB₀_pos) (div_pos hnegΔv₀_x₀ hv₀p_x₀))
  let ε : ℝ := m ^ (1 / (p - 1))
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hm_pos _
  have hε_pow : ε ^ (p - 1) = m := by
    dsimp [ε]
    rw [← Real.rpow_mul hm_pos.le, one_div_mul_cancel hp_sub.ne', Real.rpow_one]
  have hε_AB : ε ^ (p - 1) < A₀ / B₀ := by
    rw [hε_pow]
    exact (half_lt_self (lt_min (div_pos hA₀_pos hB₀_pos)
      (div_pos hnegΔv₀_x₀ hv₀p_x₀))).trans_le (min_le_left _ _)
  have hε_x₀ : ε ^ (p - 1) < (-Δ v₀ x₀) / (v₀ x₀ ^ p) := by
    rw [hε_pow]
    exact (half_lt_self (lt_min (div_pos hA₀_pos hB₀_pos)
      (div_pos hnegΔv₀_x₀ hv₀p_x₀))).trans_le (min_le_right _ _)
  let f : ℝ → ℝ := fun s ↦ ∫ x : E, (ε * v₀ x + s * η x) ^ p
  have hf_zero : f 0 < ε * A₀ := by
    have hf0_eq : f 0 = ε ^ p * B₀ := by
      have heq : (fun x : E ↦ (ε * v₀ x + 0 * η x) ^ p) = fun x : E ↦ ε ^ p * v₀ x ^ p := by
        ext x
        rw [zero_mul, add_zero, Real.mul_rpow hε_pos.le (hv₀_pos x).le]
      dsimp [f, B₀]
      rw [heq, integral_const_mul]
    have hεp : ε ^ p = ε * ε ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hε_pos, Real.rpow_one]
    have hmul : ε ^ (p - 1) * B₀ < A₀ := (lt_div_iff₀ hB₀_pos).mp hε_AB
    rw [hf0_eq, hεp]
    nlinarith
  have hf_top : Tendsto f atTop atTop :=
    tendsto_integral_add_mul_rpow_atTop hp0 hε_pos hv₀_cd.continuous hv₀_pos hv₀_rpow_int
      hη_cd.continuous hη_nn hη_rpow_int hCη_pos
  obtain ⟨S, hS_ge1, hS_val⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (hf_top.eventually_ge_atTop (ε * A₀))).exists
  have hS_pos : 0 < S := zero_lt_one.trans_le hS_ge1
  have hf_cont : ContinuousOn f (Set.Icc 0 S) :=
    continuousOn_integral_add_mul_rpow hp0 hε_pos hS_pos.le hv₀_cd.continuous hv₀_pos
      hv₀_rpow_int hη_cd.continuous hη_nn hη_rpow_int
  obtain ⟨t, ht_mem, ht_eq⟩ :=
    intermediate_value_Icc hS_pos.le hf_cont ⟨hf_zero.le, hS_val⟩
  let v : E → ℝ := fun x ↦ ε * v₀ x + t * η x
  let w : E → ℝ := fun x ↦ -Δ v x - |v x| ^ p
  have hv_cd : ContDiff ℝ 2 v :=
    (contDiff_const.mul hv₀_cd).add (contDiff_const.mul hη_cd)
  have hv_pos : ∀ x : E, 0 < v x := fun x ↦
    add_pos_of_pos_of_nonneg (mul_pos hε_pos (hv₀_pos x)) (mul_nonneg ht_mem.1 (hη_nn x))
  have hw_cont : Continuous w :=
    hv_cd.continuous_laplacian.neg.sub (hv_cd.continuous.abs.rpow_const fun _ ↦ Or.inr hp0.le)
  obtain ⟨hnegΔv_int, hnegΔv_integral⟩ :=
    integrable_integral_neg_laplacian_add_smul ε t hv₀_cd hlap_v₀_int hη_cd hη_cs
  have hvp_eq : (fun x : E ↦ |v x| ^ p) = fun x : E ↦ (ε * v₀ x + t * η x) ^ p := by
    ext x
    rw [abs_of_pos (hv_pos x)]
  have hvp_int : Integrable (fun x : E ↦ |v x| ^ p) := by
    rw [hvp_eq]
    exact integrable_add_mul_rpow hp0 hε_pos ht_mem.1 hv₀_cd.continuous hv₀_pos
      hv₀_rpow_int hη_cd.continuous hη_nn hη_rpow_int
  have hw_int : Integrable w := hnegΔv_int.sub hvp_int
  have hw_mass : ∫ x : E, w x = 0 := by
    change ∫ x : E, (-Δ v x - |v x| ^ p) = 0
    rw [integral_sub hnegΔv_int hvp_int, hnegΔv_integral, hvp_eq]
    exact sub_eq_zero.mpr ht_eq.symm
  have hw_x₀_pos : 0 < w x₀ := by
    have hv_eq_x₀ : v =ᶠ[𝓝 x₀] fun x ↦ ε * v₀ x := by
      filter_upwards [hη_ev_x₀] with y hy
      simp [v, hy]
    have hΔv_x₀ : Δ v x₀ = ε * Δ v₀ x₀ := by
      have hv_smul : (fun y : E ↦ ε * v₀ y) = ε • v₀ := rfl
      rw [(InnerProductSpace.laplacian_congr_nhds hv_eq_x₀).eq_of_nhds, hv_smul]
      simpa [smul_eq_mul] using InnerProductSpace.laplacian_smul ε hv₀_cd.contDiffAt (x := x₀)
    have hv_x₀ : v x₀ = ε * v₀ x₀ := by simp [v, hη_x₀]
    have hw_x₀ : w x₀ = ε * (-Δ v₀ x₀) - ε ^ p * v₀ x₀ ^ p := by
      dsimp [w]
      rw [hΔv_x₀, hv_x₀, abs_of_pos (mul_pos hε_pos (hv₀_pos x₀)),
        Real.mul_rpow hε_pos.le (hv₀_pos x₀).le]
      ring
    have hεp : ε ^ p = ε * ε ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hε_pos, Real.rpow_one]
    have hmul : ε ^ (p - 1) * v₀ x₀ ^ p < -Δ v₀ x₀ := (lt_div_iff₀ hv₀p_x₀).mp hε_x₀
    rw [hw_x₀, hεp]
    nlinarith
  have hw_ne : w ≠ 0 := fun h ↦ hw_x₀_pos.ne' (by simp [h])
  have hw_ae : ¬ w =ᵐ[volume] 0 := (hw_cont.ae_eq_iff_eq volume continuous_zero).not.mpr hw_ne
  refine ⟨w, hw_cont, hw_int, hw_ne, hw_ae, hw_mass, fun q : ℝ × E ↦ v q.2, ?_⟩
  refine isGlobalWeakSemilinearHeat_of_steady hp1 hw_cont.locallyIntegrable hv_cd
    (ae_of_all _ fun x ↦ ?_)
  dsimp [w]
  ring

/-- Negative-mass existence on `ℝ^N`: for every `N : ℕ` and `1 < p`, there exist a continuous
compactly supported integrable forcing `w` with `∫ w < 0` and a steady global weak solution `u`. -/
theorem blz_neg_mass_existence (N : ℕ) {p : ℝ} (hp : 1 < p) :
    ∃ w : EuclideanSpace ℝ (Fin N) → ℝ,
      Continuous w ∧ HasCompactSupport w ∧ Integrable w ∧ ∫ x, w x < 0 ∧
        ∃ u : ℝ × EuclideanSpace ℝ (Fin N) → ℝ, IsGlobalWeakSemilinearHeat p w u := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine ⟨negMassSteadyForcing (EuclideanSpace ℝ (Fin N)) p,
    continuous_negMassSteadyForcing hp0.le, hasCompactSupport_negMassSteadyForcing hp0,
    integrable_negMassSteadyForcing hp0, integral_negMassSteadyForcing_neg hp0,
    fun q ↦ bumpSpatialTest (EuclideanSpace ℝ (Fin N)) q.2,
    isGlobalWeakSemilinearHeat_negMassSteadyForcing hp⟩

end BLZRegimes

/-! ### 3. Zero-Mass Critical Dichotomy -/

section Dichotomy

/-- **Zero-mass critical dichotomy**: for `N ≥ 3` and `1 < p`, the critical threshold
`blzCriticalExponent N = N / (N - 2)` sharply separates zero-mass nonexistence (`1 < p ≤ p_c(N)`)
from existence of steady global weak solutions with continuous integrable nontrivial zero-mass
forcing (`p > p_c(N)`). -/
theorem zero_mass_critical_dichotomy {N : ℕ} (hN : 3 ≤ N) {p : ℝ} (hp : 1 < p) :
    (p ≤ blzCriticalExponent N →
      ∀ {w : EuclideanSpace ℝ (Fin N) → ℝ}, Integrable w → ¬ w =ᵐ[volume] 0 → ∫ x, w x = 0 →
        ∀ u : ℝ × EuclideanSpace ℝ (Fin N) → ℝ, ¬ IsGlobalWeakSemilinearHeat p w u) ∧
    (blzCriticalExponent N < p →
      ∃ w : EuclideanSpace ℝ (Fin N) → ℝ,
        Continuous w ∧ Integrable w ∧ w ≠ 0 ∧ ¬ w =ᵐ[volume] 0 ∧ ∫ x, w x = 0 ∧
          ∃ u : ℝ × EuclideanSpace ℝ (Fin N) → ℝ, IsGlobalWeakSemilinearHeat p w u) :=
  ⟨fun hp_le _ hw_int hw_ne hw_mass u ↦
    not_isGlobalWeakSemilinearHeat_zero_mass hN hp (blzCriticalExponent_def N ▸ hp_le)
      hw_int hw_ne hw_mass u,
   fun hp_gt ↦ blz_supercritical_zero_mass_existence hN hp_gt⟩

end Dichotomy

/-! ### 4. Section 1 Negative-Part Non-Integrability Remark -/

section NegPartRemark

/-- Any nontrivial integrable function `w` with `∫ x, w x = 0` has strictly positive negative-part
integral `0 < ∫ x, max (-w x) 0`. -/
theorem integral_negPart_pos_of_integral_zero_not_ae_zero {E : Type*} [MeasureSpace E]
    {w : E → ℝ} (hw_int : Integrable w) (hw_ne : ¬ w =ᵐ[volume] 0)
    (hw_zero : ∫ x : E, w x = 0) :
    0 < ∫ x : E, max (-w x) 0 := by
  let wp : E → ℝ := fun x ↦ max (w x) 0
  let wn : E → ℝ := fun x ↦ max (-w x) 0
  have hwp_eq : wp = fun x ↦ (w x + |w x|) / 2 := by
    ext x
    rcases le_total (w x) 0 with h | h
    · simp [wp, h, abs_of_nonpos h]
    · simp [wp, h, abs_of_nonneg h]
  have hwn_eq : wn = fun x ↦ (|w x| - w x) / 2 := by
    ext x
    rcases le_total (w x) 0 with h | h
    · simp [wn, h, abs_of_nonpos h]; ring
    · simp [wn, h, abs_of_nonneg h]
  have hwp_int : Integrable wp := by
    rw [hwp_eq]
    exact (hw_int.add hw_int.abs).div_const 2
  have hwn_int : Integrable wn := by
    rw [hwn_eq]
    exact (hw_int.abs.sub hw_int).div_const 2
  have hw_split : w = fun x ↦ wp x - wn x := by
    ext x
    rw [hwp_eq, hwn_eq]
    ring
  have habs_split : (fun x ↦ |w x|) = fun x ↦ wp x + wn x := by
    ext x
    rw [hwp_eq, hwn_eq]
    ring
  have hsub0 : (∫ x : E, wp x) - ∫ x : E, wn x = 0 := by
    rw [← integral_sub hwp_int hwn_int, ← hw_split, hw_zero]
  have habs_pos : 0 < ∫ x : E, |w x| := by
    have hnn : 0 ≤ ∫ x : E, |w x| := integral_nonneg fun _ ↦ abs_nonneg _
    refine lt_of_le_of_ne hnn fun heq ↦ hw_ne ?_
    have hae : (fun x : E ↦ |w x|) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hw_int.abs).mp heq.symm
    exact hae.mono fun x hx ↦ abs_eq_zero.mp hx
  have hsum : ∫ x : E, |w x| = (∫ x : E, wp x) + ∫ x : E, wn x := by
    rw [habs_split, integral_add hwp_int hwn_int]
  change 0 < ∫ x : E, wn x
  linarith

/-- For any nontrivial integrable zero-mass forcing `w`, the Lebesgue integral of
`ENNReal.ofReal (max (-w q.2) 0)` over `(0, ∞) × E` is `⊤`. -/
theorem lintegral_Ioi_prod_negPart_eq_top_of_integral_zero_not_ae_zero {E : Type*} [MeasureSpace E]
    [SFinite (volume : Measure E)] {w : E → ℝ} (hw_int : Integrable w)
    (hw_ne : ¬ w =ᵐ[volume] 0) (hw_zero : ∫ x : E, w x = 0) :
    ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), ENNReal.ofReal (max (-w q.2) 0)
        ∂((volume : Measure ℝ).prod (volume : Measure E)) = ⊤ := by
  have hw_ae : AEMeasurable w (volume : Measure E) := hw_int.aestronglyMeasurable.aemeasurable
  have hg_ae : AEMeasurable (fun x : E ↦ ENNReal.ofReal (max (-w x) 0)) (volume : Measure E) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      ((hw_ae.neg.max measurable_const.aemeasurable))
  have hprod_ae : AEMeasurable (fun q : ℝ × E ↦ ENNReal.ofReal (max (-w q.2) 0))
      (((volume : Measure ℝ).prod (volume : Measure E)).restrict
        (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E))) :=
    (hg_ae.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).restrict
  have hpos_int : 0 < ∫ x : E, max (-w x) 0 :=
    integral_negPart_pos_of_integral_zero_not_ae_zero hw_int hw_ne hw_zero
  have hwn_int : Integrable (fun x : E ↦ max (-w x) 0) := by
    have hwn_eq : (fun x : E ↦ max (-w x) 0) = fun x : E ↦ (|w x| - w x) / 2 := by
      ext x
      rcases le_total (w x) 0 with h | h
      · simp [h, abs_of_nonpos h]; ring
      · simp [h, abs_of_nonneg h]
    rw [hwn_eq]
    exact (hw_int.abs.sub hw_int).div_const 2
  have hg_lint : ∫⁻ x : E, ENNReal.ofReal (max (-w x) 0) =
      ENNReal.ofReal (∫ x : E, max (-w x) 0) :=
    (ofReal_integral_eq_lintegral_ofReal hwn_int (ae_of_all _ fun _ ↦ le_max_right _ _)).symm
  have hg_ne0 : (∫⁻ x : E, ENNReal.ofReal (max (-w x) 0)) ≠ 0 := by
    rw [hg_lint]
    exact (ENNReal.ofReal_pos.mpr hpos_int).ne'
  rw [setLIntegral_prod _ hprod_ae]
  simp_rw [Measure.restrict_univ, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioi]
  exact ENNReal.mul_top hg_ne0

/-- A nontrivial integrable zero-mass forcing `w` never has `w⁻ ∈ L¹((0, ∞) × E)`. -/
theorem not_integrableOn_negPart_Ioi_prod_of_integral_zero_not_ae_zero {E : Type*}
    [MeasureSpace E] [SFinite (volume : Measure E)] {w : E → ℝ} (hw_int : Integrable w)
    (hw_ne : ¬ w =ᵐ[volume] 0) (hw_zero : ∫ x : E, w x = 0) :
    ¬ IntegrableOn (fun q : ℝ × E ↦ max (-w q.2) 0) (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E))
        ((volume : Measure ℝ).prod (volume : Measure E)) := by
  intro hint
  have hfin := hint.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_eNorm] at hfin
  have heq : (∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), ‖max (-w q.2) 0‖ₑ
      ∂((volume : Measure ℝ).prod (volume : Measure E))) =
      ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), ENNReal.ofReal (max (-w q.2) 0)
        ∂((volume : Measure ℝ).prod (volume : Measure E)) := by
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun q _ ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (le_max_right _ _)]
  rw [heq,
    lintegral_Ioi_prod_negPart_eq_top_of_integral_zero_not_ae_zero hw_int hw_ne hw_zero] at hfin
  exact lt_irrefl ⊤ hfin

end NegPartRemark

/-! ### 5. Concrete 3D Zero-Mass Non-Vacuity Witnesses -/

section ConcreteWitness3D

/-- Explicit smooth compactly supported zero-mass forcing in `ℝ³` formed as the difference of two
translated unit bumps `bumpSpatialTest`. -/
def zeroMassTwoBump3D (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  bumpSpatialTest (EuclideanSpace ℝ (Fin 3)) x -
    bumpSpatialTest (EuclideanSpace ℝ (Fin 3)) (x - EuclideanSpace.single 0 2)

theorem zeroMassTwoBump3D_def :
    zeroMassTwoBump3D = fun x : EuclideanSpace ℝ (Fin 3) ↦
      bumpSpatialTest (EuclideanSpace ℝ (Fin 3)) x -
        bumpSpatialTest (EuclideanSpace ℝ (Fin 3)) (x - EuclideanSpace.single 0 2) :=
  rfl

@[simp, grind =]
theorem zeroMassTwoBump3D_apply (x : EuclideanSpace ℝ (Fin 3)) :
    zeroMassTwoBump3D x =
      bumpSpatialTest (EuclideanSpace ℝ (Fin 3)) x -
        bumpSpatialTest (EuclideanSpace ℝ (Fin 3)) (x - EuclideanSpace.single 0 2) :=
  rfl

/-- `zeroMassTwoBump3D` is infinitely smooth on `ℝ³`. -/
theorem contDiff_zeroMassTwoBump3D {n : ℕ∞} : ContDiff ℝ n zeroMassTwoBump3D :=
  (contDiff_bumpSpatialTest (E := EuclideanSpace ℝ (Fin 3))).sub
    ((contDiff_bumpSpatialTest (E := EuclideanSpace ℝ (Fin 3))).comp
      (contDiff_id.sub contDiff_const))

/-- `zeroMassTwoBump3D` has compact support in `ℝ³`. -/
theorem hasCompactSupport_zeroMassTwoBump3D : HasCompactSupport zeroMassTwoBump3D :=
  (hasCompactSupport_bumpSpatialTest (E := EuclideanSpace ℝ (Fin 3))).sub
    ((hasCompactSupport_bumpSpatialTest (E := EuclideanSpace ℝ (Fin 3))).comp_homeomorph
      (Homeomorph.subRight (EuclideanSpace.single (0 : Fin 3) (2 : ℝ))))

/-- `zeroMassTwoBump3D` is integrable on `ℝ³`. -/
theorem integrable_zeroMassTwoBump3D : Integrable zeroMassTwoBump3D :=
  (contDiff_zeroMassTwoBump3D (n := 0)).continuous.integrable_of_hasCompactSupport
    hasCompactSupport_zeroMassTwoBump3D

/-- `zeroMassTwoBump3D` has zero total mass on `ℝ³`. -/
theorem integral_zeroMassTwoBump3D_eq_zero :
    ∫ x : EuclideanSpace ℝ (Fin 3), zeroMassTwoBump3D x = 0 := by
  let b := bumpSpatialTest (EuclideanSpace ℝ (Fin 3))
  have hb_int : Integrable b :=
    (contDiff_bumpSpatialTest (E := EuclideanSpace ℝ (Fin 3)) (n := 0)).continuous
      |>.integrable_of_hasCompactSupport hasCompactSupport_bumpSpatialTest
  have hb_shift_int :
      Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ b (x - EuclideanSpace.single 0 2)) := by
    simpa only [sub_eq_add_neg] using hb_int.comp_add_right (-EuclideanSpace.single 0 2)
  change ∫ x : EuclideanSpace ℝ (Fin 3), (b x - b (x - EuclideanSpace.single 0 2)) = 0
  rw [integral_sub hb_int hb_shift_int, integral_sub_right_eq_self b _, sub_self]

/-- `zeroMassTwoBump3D` is strictly positive at the origin. -/
theorem zeroMassTwoBump3D_zero_pos : 0 < zeroMassTwoBump3D 0 := by
  have hnorm : ‖(0 : EuclideanSpace ℝ (Fin 3)) - EuclideanSpace.single 0 (2 : ℝ)‖ = 2 := by
    rw [zero_sub, norm_neg, PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
  have hzero : bumpSpatialTest (EuclideanSpace ℝ (Fin 3))
      (0 - EuclideanSpace.single 0 (2 : ℝ)) = 0 :=
    bumpSpatialTest_eq_zero_of_le_norm (by linarith)
  rw [zeroMassTwoBump3D_apply, hzero, sub_zero]
  exact bumpSpatialTest_zero_pos

/-- `zeroMassTwoBump3D` is not almost everywhere zero on `ℝ³`. -/
theorem not_ae_eq_zero_zeroMassTwoBump3D : ¬ zeroMassTwoBump3D =ᵐ[volume] 0 := by
  intro hae
  have hzero := (Continuous.ae_eq_iff_eq volume
    (contDiff_zeroMassTwoBump3D (n := 0)).continuous continuous_zero).mp hae
  exact zeroMassTwoBump3D_zero_pos.ne' (congrFun hzero 0)

/-- Nonexistence of global weak solutions for `zeroMassTwoBump3D` at `p = 2` (subcritical in
`ℝ³`). -/
theorem not_isGlobalWeakSemilinearHeat_zeroMassTwoBump3D_two
    (u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) :
    ¬ IsGlobalWeakSemilinearHeat (2 : ℝ) zeroMassTwoBump3D u :=
  not_isGlobalWeakSemilinearHeat_zero_mass (N := 3) (by decide) (by norm_num) (by norm_num)
    integrable_zeroMassTwoBump3D not_ae_eq_zero_zeroMassTwoBump3D
    integral_zeroMassTwoBump3D_eq_zero u

/-- Nonexistence of global weak solutions for `zeroMassTwoBump3D` at `p = 3` (critical in `ℝ³`).
-/
theorem not_isGlobalWeakSemilinearHeat_zeroMassTwoBump3D_three
    (u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) :
    ¬ IsGlobalWeakSemilinearHeat (3 : ℝ) zeroMassTwoBump3D u :=
  not_isGlobalWeakSemilinearHeat_zero_mass (N := 3) (by decide) (by norm_num) (by norm_num)
    integrable_zeroMassTwoBump3D not_ae_eq_zero_zeroMassTwoBump3D
    integral_zeroMassTwoBump3D_eq_zero u

end ConcreteWitness3D

end TauCeti.PDE
