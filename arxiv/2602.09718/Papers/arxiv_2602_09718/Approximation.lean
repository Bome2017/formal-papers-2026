module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialiang Tang, Jialin Zhang, Xiaoming Sun,
   "SAQNN: Spectral Adaptive Quantum Neural Network as a Universal Approximator",
   arXiv:2602.09718, https://arxiv.org/abs/2602.09718. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09718.SAQNN
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.RingTheory.Polynomial.Chebyshev.Basis
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Approximation Theorems for Fourier & Chebyshev SAQNN (`arXiv:2602.09718`)

This module formalizes the multivariate Fourier approximation lemma (`\label{lemma:approx}`,
`main.tex:569-575`), **Theorem 1** (`\label{thm1}`, `main.tex:367-378, 926-1038`) together with the
Appendix A regulator remark (`main.tex:1038`), the Appendix B rescale coefficient bounds
(`main.tex:1045-1076`), and the Appendix C Chebyshev approximation lemma and Chebyshev-SAQNN
universal approximation theorem (`main.tex:1081-1129`).

## Main definitions

* `cubePi`, `cubeUnit`: the cubes `[-\pi, \pi]^d` and `[-1, 1]^d`.
* `cubeFreqs`, `chebyshevFreqs`: the `k`-truncated frequency sets `‖j‖_∞ ≤ k` in `ℤ^d` and `ℕ^d`.
* `fourierCoeffPi`, `fourierTrunc`, `chebyshevTrunc`: Fourier coefficients on `[-\pi, \pi]^d` and
  `k`-truncated multivariate Fourier and Chebyshev series.
* `torusToCubePi`: measurable rescaling bijection `UnitAddTorus (Fin d) → [-\pi, \pi]^d` preserving
  Lebesgue measure up to `(2π)^d`.

## Main results

* `lemma_fourier_approx`: Lemma `lemma:approx` (`main.tex:569-575`) — `L^2([-\pi, \pi]^d)` density
  of `k`-truncated multivariate Fourier series with explicit Fourier coefficients.
* `theorem1_saqnn_uap`: **Theorem 1** (`\label{thm1}`, `main.tex:367-378`) — universal `L^2`
  approximation of square-integrable `f : [-\pi, \pi]^d → [0, 1]` by an `(m + d)`-qubit Fourier
  SAQNN with `m = ⌈d log₂ (2k + 1)⌉ = Nat.clog 2 ((2k + 1)^d)`.
* `theorem1_saqnn_of_rescale_ge`: Appendix A regulator remark (`main.tex:1038`) — any rescale
  `a' ≥ ∑ ‖c_j‖` (`a' > 0`) works without degrading accuracy.
* `appendixB_fourierCoeff_l1_le`, `appendixB_fourierSum_norm_le`: Appendix B coefficient and
  truncation bounds (`main.tex:1045-1076`).
* `lemma_chebyshev_approx`, `appendixC_chebyshev_saqnn_uap`: Appendix C multivariate Chebyshev
  `L^2([-1, 1]^d)` approximation and Chebyshev-SAQNN UAP (`main.tex:1106-1129`).
-/

public section

namespace Papers.arxiv_2602_09718

open MeasureTheory Finset Filter
open scoped ENNReal Topology Pointwise

/-! ### Cubes, truncated frequency sets, and rescaling to `UnitAddTorus` -/

/-- The `d`-dimensional cube `[-\pi, \pi]^d`. -/
noncomputable def cubePi (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ ↦ Set.Icc (-Real.pi) Real.pi)

/-- The half-open cube `(-\pi, \pi]^d`. -/
noncomputable def cubePiIoc (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ ↦ Set.Ioc (-Real.pi) Real.pi)

/-- The `d`-dimensional unit cube `[-1, 1]^d`. -/
def cubeUnit (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1)

/-- The `k`-truncated integer frequency box `{j ∈ ℤ^d | ∀ l, |j l| ≤ k}`. -/
def cubeFreqs (d k : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(k : ℤ)) (k : ℤ))

/-- The `k`-truncated natural multi-degree box `{j ∈ ℕ^d | ∀ l, j l ≤ k}`. -/
def chebyshevFreqs (d k : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (fun _ : Fin d ↦ Finset.range (k + 1))

/-- Cardinality of `cubeFreqs d k` is `(2 * k + 1) ^ d`. -/
@[simp] theorem card_cubeFreqs (d k : ℕ) : (cubeFreqs d k).card = (2 * k + 1) ^ d := by
  rw [cubeFreqs, Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1; omega

/-- Cardinality of `chebyshevFreqs d k` is `(k + 1) ^ d`. -/
@[simp] theorem card_chebyshevFreqs (d k : ℕ) : (chebyshevFreqs d k).card = (k + 1) ^ d := by
  rw [chebyshevFreqs, Fintype.card_piFinset]
  simp

/-- Membership characterization for `cubeFreqs d k`. -/
theorem mem_cubeFreqs_iff {d k : ℕ} {j : Fin d → ℤ} :
    j ∈ cubeFreqs d k ↔ ∀ l : Fin d, -(k : ℤ) ≤ j l ∧ j l ≤ (k : ℤ) := by
  simp [cubeFreqs, Fintype.mem_piFinset]

/-- Membership characterization for `chebyshevFreqs d k`. -/
theorem mem_chebyshevFreqs_iff {d k : ℕ} {j : Fin d → ℕ} :
    j ∈ chebyshevFreqs d k ↔ ∀ l : Fin d, j l ≤ k := by
  simp [chebyshevFreqs]

/-- Fourier coefficient `c_j = (2π)^{-d} ∫_{[-\pi,\pi]^d} f(x) e^{-i ⟨j, x⟩} dx`
(`main.tex:1048`). -/
noncomputable def fourierCoeffPi (d : ℕ) (f : (Fin d → ℝ) → ℂ) (j : Fin d → ℤ) : ℂ :=
  (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ *
    ∫ x in cubePi d, f x * Complex.exp (-Complex.I * ((∑ l : Fin d, (j l : ℝ) * x l : ℝ) : ℂ))

/-- `k`-truncated multivariate Fourier series `∑_{‖j‖_∞ ≤ k} c_j e^{i ⟨j, x⟩}`
(`main.tex:573, 934`). -/
noncomputable def fourierTrunc (d k : ℕ) (c : (Fin d → ℤ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∑ j ∈ cubeFreqs d k, c j * Complex.exp (Complex.I * ((∑ l : Fin d, (j l : ℝ) * x l : ℝ) : ℂ))

/-- `k`-truncated multivariate Chebyshev series `∑_{‖j‖_∞ ≤ k} b_j ∏_l T_{j_l}(x_l)`
(`main.tex:1104`). -/
noncomputable def chebyshevTrunc (d k : ℕ) (b : (Fin d → ℕ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ j ∈ chebyshevFreqs d k,
    b j * ∏ l : Fin d, (Polynomial.Chebyshev.T ℝ (j l)).eval (x l)

/-- Rescaling map from the unit torus `UnitAddTorus (Fin d)` onto
`(-\pi, \pi]^d ⊆ [-\pi, \pi]^d`. -/
noncomputable def torusToCubePi (d : ℕ) (t : UnitAddTorus (Fin d)) : Fin d → ℝ :=
  (2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d ↦ (-1 / 2 : ℝ)) t).1

/-- `torusToCubePi d` is measurable. -/
theorem measurable_torusToCubePi (d : ℕ) : Measurable (torusToCubePi d) := by
  unfold torusToCubePi
  exact (continuous_const_smul (2 * Real.pi)).measurable.comp
    (measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc _).measurable)

/-- `torusToCubePi d t` always lies in `cubePi d`. -/
theorem torusToCubePi_mem_cubePi (d : ℕ) (t : UnitAddTorus (Fin d)) :
    torusToCubePi d t ∈ cubePi d := by
  intro l _
  have hl := (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d ↦ (-1 / 2 : ℝ)) t).2 l
  simp only [Set.mem_Ioc, Set.mem_Icc, torusToCubePi, Pi.smul_apply, smul_eq_mul] at hl ⊢
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor <;> nlinarith

/-- On `cubePi d`, `volume.restrict (cubePi d) = volume.restrict (cubePiIoc d)`. -/
theorem restrict_cubePi_eq_cubePiIoc (d : ℕ) :
    (volume : Measure (Fin d → ℝ)).restrict (cubePi d) = volume.restrict (cubePiIoc d) := by
  refine Measure.restrict_congr_set ?_
  have h : cubePiIoc d =ᵐ[volume] Set.Icc (fun _ : Fin d ↦ -Real.pi) (fun _ : Fin d ↦ Real.pi) :=
    Measure.univ_pi_Ioc_ae_eq_Icc
  have hcc : Set.Icc (fun _ : Fin d ↦ -Real.pi) (fun _ : Fin d ↦ Real.pi) = cubePi d := by
    ext x; simp [cubePi, Pi.le_def]
  rw [hcc] at h
  exact h.symm

/-- `volume (cubePi d) = ENNReal.ofReal ((2 * Real.pi) ^ d)`. -/
theorem volume_cubePi (d : ℕ) :
    (volume : Measure (Fin d → ℝ)) (cubePi d) = ENNReal.ofReal ((2 * Real.pi) ^ d) := by
  rw [cubePi, volume_pi, Measure.pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2 : Real.pi + Real.pi = 2 * Real.pi := by ring
  rw [h2, ← ENNReal.ofReal_pow (by positivity)]

/-- `volume (cubeUnit d) = ENNReal.ofReal (2 ^ d)`. -/
theorem volume_cubeUnit (d : ℕ) :
    (volume : Measure (Fin d → ℝ)) (cubeUnit d) = ENNReal.ofReal (2 ^ d) := by
  rw [cubeUnit, volume_pi, Measure.pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- Membership characterization for `cubePi d`. -/
theorem mem_cubePi_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ cubePi d ↔ ∀ l : Fin d, x l ∈ Set.Icc (-Real.pi) Real.pi := by
  simp [cubePi, Pi.le_def, forall_and]

/-- `cubePi d` is measurable. -/
theorem measurableSet_cubePi (d : ℕ) : MeasurableSet (cubePi d) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- Membership characterization for `cubeUnit d`. -/
theorem mem_cubeUnit_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ cubeUnit d ↔ ∀ l : Fin d, x l ∈ Set.Icc (-1 : ℝ) 1 := by
  simp [cubeUnit, Pi.le_def, forall_and]

/-- `cubeUnit d` is measurable. -/
theorem measurableSet_cubeUnit (d : ℕ) : MeasurableSet (cubeUnit d) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private lemma map_torusToCubePi (d : ℕ) :
    Measure.map (torusToCubePi d) (volume : Measure (UnitAddTorus (Fin d))) =
      ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) •
        (volume : Measure (Fin d → ℝ)).restrict (cubePi d) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  let e_scale : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) :=
    (Homeomorph.smulOfNeZero (2 * Real.pi) h2pi_pos.ne').toMeasurableEquiv
  have hsmul_set : (2 * Real.pi) •
      {u : Fin d → ℝ | ∀ i : Fin d, u i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)} = cubePiIoc d := by
    ext x
    simp only [Set.mem_smul_set, Set.mem_ofPred_eq, cubePiIoc, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_Ioc]
    constructor
    · rintro ⟨u, hu, rfl⟩ i
      have hi := hu i
      simp only [Pi.smul_apply, smul_eq_mul]
      constructor <;> nlinarith
    · intro hx
      refine ⟨(2 * Real.pi)⁻¹ • x, fun i ↦ ?_, ?_⟩
      · have hi := hx i
        simp only [Pi.smul_apply, smul_eq_mul]
        constructor
        · rw [lt_inv_mul_iff₀ h2pi_pos]; linarith
        · rw [inv_mul_le_iff₀ h2pi_pos]; linarith
      · rw [smul_smul, mul_inv_cancel₀ h2pi_pos.ne', one_smul]
  rw [restrict_cubePi_eq_cubePiIoc]
  ext s hs
  rw [Measure.map_apply (measurable_torusToCubePi d) hs, FunLike.coe_smul, Pi.smul_apply,
    Measure.restrict_apply hs, smul_eq_mul]
  have hind : (volume : Measure (UnitAddTorus (Fin d))) ((torusToCubePi d) ⁻¹' s) =
      ∫⁻ t : UnitAddTorus (Fin d), s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (torusToCubePi d t) := by
    rw [← lintegral_indicator_one (measurable_torusToCubePi d hs)]
    rfl
  rw [hind, TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  have hpre : ∫⁻ t : UnitAddTorus (Fin d),
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (torusToCubePi d t)
        ∂(Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle) =
      ∫⁻ u in {u : Fin d → ℝ | ∀ i : Fin d, u i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)},
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (torusToCubePi d (fun i ↦ (u i : UnitAddCircle))) :=
    UnitAddTorus.lintegral_preimage
      (fun t ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (torusToCubePi d t))
      (fun _ ↦ (-1 / 2 : ℝ))
  rw [hpre]
  have hpoint : ∀ u : Fin d → ℝ,
      u ∈ {u : Fin d → ℝ | ∀ i : Fin d, u i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)} →
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (torusToCubePi d (fun i ↦ (u i : UnitAddCircle))) =
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((2 * Real.pi) • u) := by
    intro u hu
    have hval : (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d ↦ (-1 / 2 : ℝ)))
        (fun i ↦ (u i : UnitAddCircle)) = ⟨u, hu⟩ := by
      have hsymm :=
        (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d ↦ (-1 / 2 : ℝ))).apply_symm_apply
          ⟨u, hu⟩
      simpa [UnitAddTorus.coe_symm_measurableEquivPiIoc_apply] using hsymm
    simp only [torusToCubePi, hval]
  let A : Set (Fin d → ℝ) := {u : Fin d → ℝ | ∀ i : Fin d, u i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)}
  have hmeasA : MeasurableSet A := by
    have : A = Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)) := by
      ext u; simp [A, Set.mem_pi]
    rw [this]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  rw [setLIntegral_congr_fun hmeasA hpoint, ← lintegral_indicator hmeasA]
  have hind_eq : ∀ u : Fin d → ℝ,
      A.indicator (fun u ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((2 * Real.pi) • u)) u =
        (s ∩ cubePiIoc d).indicator (fun _ ↦ (1 : ℝ≥0∞)) (e_scale u) := by
    intro u
    have heu : e_scale u = (2 * Real.pi) • u := rfl
    rw [heu]
    by_cases huA : u ∈ A
    · have hsc : (2 * Real.pi) • u ∈ cubePiIoc d := by
        rw [← hsmul_set]; exact ⟨u, huA, rfl⟩
      by_cases hsu : (2 * Real.pi) • u ∈ s
      · simp [huA, hsu, hsc]
      · simp [huA, hsu]
    · have hsc : (2 * Real.pi) • u ∉ cubePiIoc d := by
        rw [← hsmul_set]; rintro ⟨v, hv, heq⟩
        apply huA
        have : v = u := (Homeomorph.smulOfNeZero (2 * Real.pi) h2pi_pos.ne').injective heq
        rwa [← this]
      simp [huA, hsc]
  simp_rw [hind_eq]
  rw [← lintegral_map_equiv (f := (s ∩ cubePiIoc d).indicator (fun _ ↦ (1 : ℝ≥0∞))) e_scale]
  have hmap_scale : Measure.map e_scale (volume : Measure (Fin d → ℝ)) =
      ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) • volume := by
    have hm := Measure.map_addHaar_smul (μ := (volume : Measure (Fin d → ℝ))) h2pi_pos.ne'
    have hfin : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
    rw [hfin, abs_of_pos (inv_pos.mpr (pow_pos h2pi_pos d))] at hm
    exact hm
  have hs_meas : MeasurableSet (s ∩ cubePiIoc d) :=
    hs.inter (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)
  rw [hmap_scale, lintegral_smul_measure]
  have h1 : ∫⁻ a : Fin d → ℝ, (s ∩ cubePiIoc d).indicator (fun _ ↦ (1 : ℝ≥0∞)) a ∂volume =
      volume (s ∩ cubePiIoc d) := lintegral_indicator_one hs_meas
  rw [h1, smul_eq_mul]

private lemma measurePreserving_torusToCubePi (d : ℕ) :
    MeasurePreserving (torusToCubePi d) (volume : Measure (UnitAddTorus (Fin d)))
      (ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) •
        (volume : Measure (Fin d → ℝ)).restrict (cubePi d)) :=
  ⟨measurable_torusToCubePi d, map_torusToCubePi d⟩

/-- Exact `eLpNorm` scaling between `cubePi d` and `UnitAddTorus (Fin d)`. -/
theorem eLpNorm_comp_torusToCubePi (d : ℕ) {E : Type*} [NormedAddCommGroup E]
    {f : (Fin d → ℝ) → E} (hf : AEStronglyMeasurable f (volume.restrict (cubePi d))) :
    eLpNorm (f ∘ torusToCubePi d) 2 (volume : Measure (UnitAddTorus (Fin d))) =
      ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) ^ (1 / 2 : ℝ) *
        eLpNorm f 2 (volume.restrict (cubePi d)) := by
  have hmp := measurePreserving_torusToCubePi d
  have hf' : AEStronglyMeasurable f
      (ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) • (volume.restrict (cubePi d))) :=
    hf.mono_ac Measure.smul_absolutelyContinuous
  rw [eLpNorm_comp_measurePreserving hf' hmp]
  have hc_ne0 : ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  rw [eLpNorm_smul_measure_of_ne_zero hc_ne0]
  simp

/-- Pulling back an `L^2(cubePi d)` function along `torusToCubePi d` gives an `L^2(UnitAddTorus)`
function. -/
theorem memLp_comp_torusToCubePi (d : ℕ) {E : Type*} [NormedAddCommGroup E]
    {f : (Fin d → ℝ) → E} (hf : MemLp f 2 (volume.restrict (cubePi d))) :
    MemLp (f ∘ torusToCubePi d) 2 (volume : Measure (UnitAddTorus (Fin d))) := by
  rw [memLp_iff, eLpNorm_comp_torusToCubePi d hf.aestronglyMeasurable]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    hf.eLpNorm_lt_top

/-- Exact match between `UnitAddTorus.mFourier j` and `exp(i ⟨j, torusToCubePi d t⟩)`. -/
theorem mFourier_eq_exp_torusToCubePi (d : ℕ) (j : Fin d → ℤ) (t : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier j t =
      Complex.exp (Complex.I * ((∑ l : Fin d, (j l : ℝ) * torusToCubePi d t l : ℝ) : ℂ)) := by
  let u := (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d ↦ (-1 / 2 : ℝ)) t).1
  have ht : t = fun i ↦ (u i : UnitAddCircle) := by
    have h := (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d ↦ (-1 / 2 : ℝ))).symm_apply_apply t
    simp only [UnitAddTorus.coe_symm_measurableEquivPiIoc_apply] at h
    exact h.symm
  conv_lhs => rw [ht]
  rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
  congr 1
  simp only [torusToCubePi, u, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- `UnitAddTorus.mFourierCoeff (f ∘ torusToCubePi d) j` equals `fourierCoeffPi d f j`. -/
theorem mFourierCoeff_comp_torusToCubePi (d : ℕ) {f : (Fin d → ℝ) → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (cubePi d))) (j : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (f ∘ torusToCubePi d) j = fourierCoeffPi d f j := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have h_eq : ∀ t : UnitAddTorus (Fin d),
      UnitAddTorus.mFourier (-j) t • (f ∘ torusToCubePi d) t =
        (fun x ↦ f x * Complex.exp (-Complex.I * ((∑ l : Fin d, (j l : ℝ) * x l : ℝ) : ℂ)))
          (torusToCubePi d t) := by
    intro t
    rw [mFourier_eq_exp_torusToCubePi d (-j) t, smul_eq_mul, Function.comp_apply, mul_comm]
    congr 2
    simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, Complex.ofReal_neg]
    ring
  simp_rw [h_eq]
  have hmeas_g : AEStronglyMeasurable
      (fun x ↦ f x * Complex.exp (-Complex.I * ((∑ l : Fin d, (j l : ℝ) * x l : ℝ) : ℂ)))
      (Measure.map (torusToCubePi d) (volume : Measure (UnitAddTorus (Fin d)))) := by
    rw [map_torusToCubePi]
    refine (hf.mul ?_).mono_ac Measure.smul_absolutelyContinuous
    exact Continuous.aestronglyMeasurable (by fun_prop)
  rw [← integral_map (measurable_torusToCubePi d).aemeasurable hmeas_g, map_torusToCubePi,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), Complex.real_smul,
    Complex.ofReal_inv]
  rfl

/-! ### Lemma `lemma:approx`: Multivariate Fourier `L^2` Approximation (`main.tex:569-575`) -/

/-- **Lemma `lemma:approx`** (`main.tex:569-575`):
Every `f ∈ L^2([-\pi, \pi]^d, ℂ)` can be approximated to arbitrary accuracy `ε > 0` in `L^2` by
its `k`-truncated Fourier series (`k ≥ 1`) with coefficients `fourierCoeffPi d f`. -/
theorem lemma_fourier_approx (d : ℕ) (f : (Fin d → ℝ) → ℂ)
    (hf : MemLp f 2 (volume.restrict (cubePi d))) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧
      eLpNorm (fun x ↦ f x - fourierTrunc d k (fourierCoeffPi d f) x) 2
        (volume.restrict (cubePi d)) ≤ ENNReal.ofReal ε := by
  let μT : Measure (UnitAddTorus (Fin d)) := Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle
  have hvol_eq : (volume : Measure (UnitAddTorus (Fin d))) = μT :=
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle
  let g : UnitAddTorus (Fin d) → ℂ := f ∘ torusToCubePi d
  have hg : MemLp g 2 μT := hvol_eq ▸ memLp_comp_torusToCubePi d hf
  let gLp : Lp ℂ 2 μT := hg.toLp g
  have hsum : HasSum (fun j : Fin d → ℤ ↦
      UnitAddTorus.mFourierCoeff gLp j • UnitAddTorus.mFourierLp 2 j) gLp :=
    UnitAddTorus.hasSum_mFourier_series_L2 gLp
  have hscale_pos : 0 < (2 * Real.pi) ^ ((d : ℝ) / 2) := by positivity
  let δ : ℝ := ε / (2 * Real.pi) ^ ((d : ℝ) / 2)
  have hδ : 0 < δ := div_pos hε hscale_pos
  have hball : Metric.ball gLp δ ∈ 𝓝 gLp := Metric.ball_mem_nhds gLp hδ
  have hev : ∀ᶠ S : Finset (Fin d → ℤ) in Filter.atTop,
      ∑ j ∈ S, UnitAddTorus.mFourierCoeff gLp j • UnitAddTorus.mFourierLp 2 j ∈ Metric.ball gLp δ :=
    hsum.eventually hball
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨S₀, hS₀⟩
  let k : ℕ := max 1 (S₀.sup fun j ↦ Finset.univ.sup fun l : Fin d ↦ (j l).natAbs)
  have hk1 : 1 ≤ k := le_max_left _ _
  have hS_sub : S₀ ⊆ cubeFreqs d k := by
    intro j hj
    rw [mem_cubeFreqs_iff]
    intro l
    have hle : (j l).natAbs ≤ k := by
      refine le_trans ?_ (le_max_right 1 _)
      exact le_trans (Finset.le_sup (f := fun l : Fin d ↦ (j l).natAbs) (Finset.mem_univ l))
        (Finset.le_sup (f := fun j ↦ Finset.univ.sup fun l : Fin d ↦ (j l).natAbs) hj)
    constructor <;> omega
  have hdist : dist (∑ j ∈ cubeFreqs d k,
      UnitAddTorus.mFourierCoeff gLp j • UnitAddTorus.mFourierLp 2 j) gLp < δ :=
    hS₀ (cubeFreqs d k) hS_sub
  have hcoeff_eq : ∀ j : Fin d → ℤ, UnitAddTorus.mFourierCoeff gLp j = fourierCoeffPi d f j := by
    intro j
    rw [← mFourierCoeff_comp_torusToCubePi d hf.aestronglyMeasurable j]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with t ht
    change UnitAddTorus.mFourier (-j) t • (gLp : UnitAddTorus (Fin d) → ℂ) t = _
    rw [show (gLp : UnitAddTorus (Fin d) → ℂ) t = g t from ht]
  have htrunc_ae : (gLp - ∑ j ∈ cubeFreqs d k,
      UnitAddTorus.mFourierCoeff gLp j • UnitAddTorus.mFourierLp 2 j : Lp ℂ 2 μT) =ᵐ[μT]
      (fun x ↦ f x - fourierTrunc d k (fourierCoeffPi d f) x) ∘ torusToCubePi d := by
    have hsum_ae : (∑ j ∈ cubeFreqs d k,
        UnitAddTorus.mFourierCoeff gLp j • UnitAddTorus.mFourierLp 2 j : Lp ℂ 2 μT) =ᵐ[μT]
        fun t ↦ ∑ j ∈ cubeFreqs d k, fourierCoeffPi d f j * UnitAddTorus.mFourier j t := by
      have h1 : ∀ S : Finset (Fin d → ℤ),
          (∑ j ∈ S, UnitAddTorus.mFourierCoeff gLp j • UnitAddTorus.mFourierLp 2 j : Lp ℂ 2 μT)
            =ᵐ[μT]
          fun t ↦ ∑ j ∈ S,
            (UnitAddTorus.mFourierCoeff gLp j • UnitAddTorus.mFourierLp 2 j : Lp ℂ 2 μT) t := by
        intro S
        induction S using Finset.cons_induction with
        | empty =>
          filter_upwards [Lp.coeFn_zero ℂ 2 μT] with t ht
          rw [Finset.sum_empty, ht, Pi.zero_apply, Finset.sum_empty]
        | cons a s ha ih =>
          rw [Finset.sum_cons]
          filter_upwards [Lp.coeFn_add
            (UnitAddTorus.mFourierCoeff gLp a • UnitAddTorus.mFourierLp 2 a)
            (∑ j ∈ s, UnitAddTorus.mFourierCoeff gLp j • UnitAddTorus.mFourierLp 2 j),
            ih] with t hadd hs
          rw [hadd, Pi.add_apply, hs, Finset.sum_cons]
      have h2 : ∀ j ∈ cubeFreqs d k,
          (UnitAddTorus.mFourierCoeff gLp j • UnitAddTorus.mFourierLp 2 j : Lp ℂ 2 μT) =ᵐ[μT]
          fun t ↦ fourierCoeffPi d f j * UnitAddTorus.mFourier j t := by
        intro j _
        filter_upwards [Lp.coeFn_smul (UnitAddTorus.mFourierCoeff gLp j)
          (UnitAddTorus.mFourierLp 2 j), UnitAddTorus.coeFn_mFourierLp 2 j] with t ht1 ht2
        rw [ht1, Pi.smul_apply, smul_eq_mul, ht2, hcoeff_eq j]
      have h3 := (ae_ball_iff (Finset.countable_toSet (cubeFreqs d k))).mpr h2
      filter_upwards [h1 (cubeFreqs d k), h3] with t ht1 ht3
      rw [ht1]
      exact Finset.sum_congr rfl fun j hj ↦ ht3 j hj
    filter_upwards [Lp.coeFn_sub gLp _, hg.coeFn_toLp, hsum_ae] with t hsub hg_t hsum_t
    simp only [Function.comp_apply, fourierTrunc]
    have hgt : (gLp : UnitAddTorus (Fin d) → ℂ) t = f (torusToCubePi d t) := hg_t
    rw [hsub, Pi.sub_apply, hgt, hsum_t]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mFourier_eq_exp_torusToCubePi]
  have hmeas_diff : AEStronglyMeasurable (fun x ↦ f x - fourierTrunc d k (fourierCoeffPi d f) x)
      (volume.restrict (cubePi d)) :=
    hf.aestronglyMeasurable.sub (Continuous.aestronglyMeasurable (by unfold fourierTrunc; fun_prop))
  have hnorm_torus : eLpNorm ((fun x ↦ f x - fourierTrunc d k (fourierCoeffPi d f) x) ∘
      torusToCubePi d) 2 (volume : Measure (UnitAddTorus (Fin d))) ≤ ENNReal.ofReal δ := by
    rw [hvol_eq, ← eLpNorm_congr_ae htrunc_ae]
    let diffLp : Lp ℂ 2 μT :=
      gLp - ∑ j ∈ cubeFreqs d k, UnitAddTorus.mFourierCoeff gLp j • UnitAddTorus.mFourierLp 2 j
    have hnorm_eq : eLpNorm diffLp 2 μT = ENNReal.ofReal ‖diffLp‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top diffLp)]
    rw [hnorm_eq]
    have hle : ‖diffLp‖ ≤ δ := by
      rw [← dist_eq_norm, dist_comm]; exact hdist.le
    exact ENNReal.ofReal_le_ofReal hle
  refine ⟨k, hk1, ?_⟩
  rw [eLpNorm_comp_torusToCubePi d hmeas_diff] at hnorm_torus
  have hpow_eq : ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (((2 * Real.pi) ^ ((d : ℝ) / 2))⁻¹) := by
    rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
    congr 1
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    ring_nf
  rw [hpow_eq] at hnorm_torus
  have hmul : ENNReal.ofReal ((2 * Real.pi) ^ ((d : ℝ) / 2)) *
      (ENNReal.ofReal (((2 * Real.pi) ^ ((d : ℝ) / 2))⁻¹) *
        eLpNorm (fun x ↦ f x - fourierTrunc d k (fourierCoeffPi d f) x) 2
          (volume.restrict (cubePi d))) ≤
      ENNReal.ofReal ((2 * Real.pi) ^ ((d : ℝ) / 2)) * ENNReal.ofReal δ :=
    mul_le_mul_of_nonneg_left hnorm_torus zero_le
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ hscale_pos.ne',
    ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (by positivity)] at hmul
  simpa [δ, mul_div_cancel₀ _ hscale_pos.ne'] using hmul

/-! ### Theorem 1, Appendix A regulator, and Appendix B bounds -/

private lemma nat_clog_two_odd_pow_gt {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    let n := (2 * k + 1) ^ d
    1 ≤ Nat.clog 2 n ∧ n < 2 ^ Nat.clog 2 n := by
  intro n
  have hn3 : 3 ≤ n := by
    have h3 : 3 ≤ 2 * k + 1 := by omega
    calc 3 = 3 ^ 1 := by ring
      _ ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hd
      _ ≤ (2 * k + 1) ^ d := Nat.pow_le_pow_left h3 d
  have hm1 : 1 ≤ Nat.clog 2 n := by
    by_contra h0
    have hzero : Nat.clog 2 n = 0 := by omega
    have hle : n ≤ 2 ^ 0 := hzero ▸ Nat.le_pow_clog (by norm_num) n
    omega
  have hle : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
  have hodd : Odd n := Odd.pow ⟨k, rfl⟩
  have heven : Even (2 ^ Nat.clog 2 n) := by
    obtain ⟨m', hm'⟩ : ∃ m', Nat.clog 2 n = m' + 1 := ⟨Nat.clog 2 n - 1, by omega⟩
    rw [hm', pow_succ]
    exact ⟨2 ^ m', by ring⟩
  have hne : n ≠ 2 ^ Nat.clog 2 n := by
    intro heq
    rw [heq] at hodd
    exact Nat.not_even_iff_odd.mpr hodd heven
  exact ⟨hm1, lt_of_le_of_ne hle hne⟩

/-- **Theorem 1 (`\label{thm1}`, `main.tex:367-378, 926-1038`)**:
Universal approximation of SAQNN for any square-integrable `f : [-\pi, \pi]^d → [0, 1]`
(`d ≥ 1`, `ε > 0`), with `n = (2k + 1)^d`, `m = ⌈d log₂(2k + 1)⌉ = Nat.clog 2 n` (`n < 2^m`),
explicit state-preparation angles `θ`, phase angles `φ`, and rescale coefficient `a > 0`. -/
theorem theorem1_saqnn_uap {d : ℕ} (hd : 1 ≤ d) (f : (Fin d → ℝ) → ℝ)
    (hf_lp : MemLp f 2 (volume.restrict (cubePi d)))
    (hf_range : ∀ x ∈ cubePi d, f x ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (m : ℕ) (hn : (2 * k + 1) ^ d < 2 ^ m)
      (freqs : Fin ((2 * k + 1) ^ d) → Fin d → ℤ)
      (θ : StatePrepParams m) (φ : Fin ((2 * k + 1) ^ d) → ℝ) (a : ℝ),
      1 ≤ k ∧
      m = Nat.clog 2 ((2 * k + 1) ^ d) ∧
      0 < a ∧
      eLpNorm (fun x ↦
        saqnnOutput a (saqnnUnitary hd hn θ (fun r ↦ fourierTargetUnitary (freqs r) x) φ) - f x)
        2 (volume.restrict (cubePi d)) ≤ ENNReal.ofReal ε := by
  have hfc_lp : MemLp (fun x ↦ (f x : ℂ)) 2 (volume.restrict (cubePi d)) :=
    Complex.ofRealCLM.comp_memLp' hf_lp
  rcases lemma_fourier_approx d (fun x ↦ (f x : ℂ)) hfc_lp hε with ⟨k, hk, happrox⟩
  let n : ℕ := (2 * k + 1) ^ d
  let m : ℕ := Nat.clog 2 n
  rcases nat_clog_two_odd_pow_gt hd hk with ⟨hm1, hn_lt⟩
  let e : Fin n ≃ {j : Fin d → ℤ // j ∈ cubeFreqs d k} :=
    (Fintype.equivFinOfCardEq (by simp [n])).symm
  let freqs : Fin n → Fin d → ℤ := fun r ↦ (e r).1
  let coeffs : Fin n → ℂ := fun r ↦ fourierCoeffPi d (fun x ↦ (f x : ℂ)) (freqs r)
  let a : ℝ := max (∑ r : Fin n, ‖coeffs r‖) 1
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have ha_ge : ∑ r : Fin n, ‖coeffs r‖ ≤ a := le_max_left _ _
  rcases saqnnFourier_exists_params hm1 hd hn_lt freqs coeffs ha_pos ha_ge with ⟨θ, φ, hsaqnn⟩
  refine ⟨k, m, hn_lt, freqs, θ, φ, a, hk, rfl, ha_pos, ?_⟩
  have hsum_eq : ∀ x : Fin d → ℝ,
      (∑ r : Fin n,
        coeffs r * Complex.exp (Complex.I * ((∑ l : Fin d, (freqs r l : ℝ) * x l : ℝ) : ℂ))) =
      fourierTrunc d k (fourierCoeffPi d (fun x ↦ (f x : ℂ))) x := by
    intro x
    unfold fourierTrunc
    rw [← Finset.sum_coe_sort (cubeFreqs d k)]
    exact Equiv.sum_comp e fun j ↦
      fourierCoeffPi d (fun x ↦ (f x : ℂ)) j.1 *
        Complex.exp (Complex.I * ((∑ l : Fin d, (j.1 l : ℝ) * x l : ℝ) : ℂ))
  have hfn_eq : (fun x ↦
      saqnnOutput a (saqnnUnitary hd hn_lt θ (fun r ↦ fourierTargetUnitary (freqs r) x) φ) - f x) =
      fun x ↦ ‖fourierTrunc d k (fourierCoeffPi d (fun x ↦ (f x : ℂ))) x‖ - f x := by
    funext x; rw [hsaqnn x, hsum_eq x]
  have hmeas_lhs : AEStronglyMeasurable (fun x ↦
      saqnnOutput a (saqnnUnitary hd hn_lt θ (fun r ↦ fourierTargetUnitary (freqs r) x) φ) - f x)
      (volume.restrict (cubePi d)) := by
    rw [hfn_eq]
    exact (Continuous.aestronglyMeasurable
      (by unfold fourierTrunc; fun_prop)).sub hf_lp.aestronglyMeasurable
  have hpoint : ∀ᵐ x ∂(volume.restrict (cubePi d)),
      ‖saqnnOutput a (saqnnUnitary hd hn_lt θ (fun r ↦ fourierTargetUnitary (freqs r) x) φ) -
        f x‖ ≤ ‖(f x : ℂ) - fourierTrunc d k (fourierCoeffPi d (fun x ↦ (f x : ℂ))) x‖ := by
    have hmeas : MeasurableSet (cubePi d) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    filter_upwards [ae_restrict_mem hmeas] with x hx
    rw [hsaqnn x, hsum_eq x, Real.norm_eq_abs]
    have hf0 : 0 ≤ f x := (hf_range x hx).1
    have hnorm_f : ‖(f x : ℂ)‖ = f x := by
      rw [Complex.norm_real, Real.norm_of_nonneg hf0]
    conv_lhs => rw [← hnorm_f]
    rw [norm_sub_rev]
    exact abs_norm_sub_norm_le
      (fourierTrunc d k (fourierCoeffPi d (fun x ↦ (f x : ℂ))) x) (f x : ℂ)
  exact (eLpNorm_mono_ae hmeas_lhs hpoint).trans happrox

/-- **Appendix A Regulator Remark (`main.tex:1038`)**:
For any `k`-truncated Fourier approximation `f_k` of `f` (`f ≥ 0` on `[-\pi, \pi]^d`) and ANY
rescale coefficient `a' > 0` satisfying `a' ≥ ∑ |c_j|`, setting the padding amplitude
`|a_0|² = 1 - (∑ |c_j|)/a'` yields an `(m + d)`-qubit SAQNN achieving the same `L^2` error bound. -/
theorem theorem1_saqnn_of_rescale_ge {d k m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hn : (2 * k + 1) ^ d < 2 ^ m)
    (f : (Fin d → ℝ) → ℝ) (hf_meas : AEStronglyMeasurable f (volume.restrict (cubePi d)))
    (hf_nonneg : ∀ x ∈ cubePi d, 0 ≤ f x)
    (c : (Fin d → ℤ) → ℂ) {ε a' : ℝ}
    (happrox : eLpNorm (fun x ↦ (f x : ℂ) - fourierTrunc d k c x) 2
      (volume.restrict (cubePi d)) ≤ ENNReal.ofReal ε)
    (ha'_pos : 0 < a') (ha'_ge : ∑ j ∈ cubeFreqs d k, ‖c j‖ ≤ a') :
    ∃ (freqs : Fin ((2 * k + 1) ^ d) → Fin d → ℤ)
      (θ : StatePrepParams m) (φ : Fin ((2 * k + 1) ^ d) → ℝ),
      eLpNorm (fun x ↦
        saqnnOutput a' (saqnnUnitary hd hn θ (fun r ↦ fourierTargetUnitary (freqs r) x) φ) - f x)
        2 (volume.restrict (cubePi d)) ≤ ENNReal.ofReal ε := by
  let n : ℕ := (2 * k + 1) ^ d
  let e : Fin n ≃ {j : Fin d → ℤ // j ∈ cubeFreqs d k} :=
    (Fintype.equivFinOfCardEq (by simp [n])).symm
  let freqs : Fin n → Fin d → ℤ := fun r ↦ (e r).1
  let coeffs : Fin n → ℂ := fun r ↦ c (freqs r)
  have hge' : ∑ r : Fin n, ‖coeffs r‖ ≤ a' := by
    have heq : (∑ r : Fin n, ‖coeffs r‖) = ∑ j ∈ cubeFreqs d k, ‖c j‖ := by
      rw [← Finset.sum_coe_sort (cubeFreqs d k)]
      exact Equiv.sum_comp e (fun j ↦ ‖c j.1‖)
    rwa [heq]
  rcases saqnnFourier_exists_params hm hd hn freqs coeffs ha'_pos hge' with ⟨θ, φ, hsaqnn⟩
  refine ⟨freqs, θ, φ, ?_⟩
  have hsum_eq : ∀ x : Fin d → ℝ,
      (∑ r : Fin n,
        coeffs r * Complex.exp (Complex.I * ((∑ l : Fin d, (freqs r l : ℝ) * x l : ℝ) : ℂ))) =
      fourierTrunc d k c x := by
    intro x
    unfold fourierTrunc
    rw [← Finset.sum_coe_sort (cubeFreqs d k)]
    exact Equiv.sum_comp e fun j ↦
      c j.1 * Complex.exp (Complex.I * ((∑ l : Fin d, (j.1 l : ℝ) * x l : ℝ) : ℂ))
  have hfn_eq : (fun x ↦
      saqnnOutput a' (saqnnUnitary hd hn θ (fun r ↦ fourierTargetUnitary (freqs r) x) φ) - f x) =
      fun x ↦ ‖fourierTrunc d k c x‖ - f x := by
    funext x; rw [hsaqnn x, hsum_eq x]
  have hmeas_lhs : AEStronglyMeasurable (fun x ↦
      saqnnOutput a' (saqnnUnitary hd hn θ (fun r ↦ fourierTargetUnitary (freqs r) x) φ) - f x)
      (volume.restrict (cubePi d)) := by
    rw [hfn_eq]
    exact (Continuous.aestronglyMeasurable
      (by unfold fourierTrunc; fun_prop)).sub hf_meas
  have hpoint : ∀ᵐ x ∂(volume.restrict (cubePi d)),
      ‖saqnnOutput a' (saqnnUnitary hd hn θ (fun r ↦ fourierTargetUnitary (freqs r) x) φ) -
        f x‖ ≤ ‖(f x : ℂ) - fourierTrunc d k c x‖ := by
    have hmeas : MeasurableSet (cubePi d) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    filter_upwards [ae_restrict_mem hmeas] with x hx
    rw [hsaqnn x, hsum_eq x, Real.norm_eq_abs]
    have hnorm_f : ‖(f x : ℂ)‖ = f x := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hf_nonneg x hx)]
    conv_lhs => rw [← hnorm_f]
    rw [norm_sub_rev]
    exact abs_norm_sub_norm_le (fourierTrunc d k c x) (f x : ℂ)
  exact (eLpNorm_mono_ae hmeas_lhs hpoint).trans happrox

/-- **Appendix B coefficient `ℓ¹` bound (`main.tex:1045-1059`)**:
If `|f(x)| ≤ 1` on `[-\pi, \pi]^d`, then for any finite frequency set `S`,
`∑_{j ∈ S} |c_j| ≤ |S|` (in particular `≤ (2k + 1)^d` for `S = cubeFreqs d k`). -/
theorem appendixB_fourierCoeff_l1_le (d : ℕ) (f : (Fin d → ℝ) → ℂ)
    (hf_bound : ∀ x ∈ cubePi d, ‖f x‖ ≤ 1) (S : Finset (Fin d → ℤ)) :
    ∑ j ∈ S, ‖fourierCoeffPi d f j‖ ≤ (S.card : ℝ) := by
  have hterm : ∀ j : Fin d → ℤ, ‖fourierCoeffPi d f j‖ ≤ 1 := by
    intro j
    unfold fourierCoeffPi
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h2pi : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
    rw [inv_mul_le_iff₀ h2pi, mul_one]
    have hint_le : ‖∫ x in cubePi d,
        f x * Complex.exp (-Complex.I * ((∑ l : Fin d, (j l : ℝ) * x l : ℝ) : ℂ))‖ ≤
        (1 : ℝ) * volume.real (cubePi d) := by
      refine norm_setIntegral_le_of_norm_le_const (C := (1 : ℝ)) ?_ ?_
      · rw [volume_cubePi]; exact ENNReal.ofReal_lt_top
      · intro x hx
        rw [norm_mul]
        have hexp : ‖Complex.exp (-Complex.I * ((∑ l : Fin d, (j l : ℝ) * x l : ℝ) : ℂ))‖ = 1 := by
          have : -Complex.I * ((∑ l : Fin d, (j l : ℝ) * x l : ℝ) : ℂ) =
              ((-(∑ l : Fin d, (j l : ℝ) * x l) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [hexp, mul_one]
        exact hf_bound x hx
    have hvol : volume.real (cubePi d) = (2 * Real.pi) ^ d := by
      rw [Measure.real, volume_cubePi, ENNReal.toReal_ofReal (by positivity)]
    simpa [hvol] using hint_le
  calc
    ∑ j ∈ S, ‖fourierCoeffPi d f j‖ ≤ ∑ _j ∈ S, (1 : ℝ) :=
      Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (S.card : ℝ) := by simp

/-- **Appendix B pointwise bound on truncated Fourier series (`main.tex:1069-1076`)**:
`|f_k(x)| ≤ ∑_{‖j‖_∞ ≤ k} |c_j|` for all `x ∈ ℝ^d`. -/
theorem appendixB_fourierSum_norm_le (d k : ℕ) (c : (Fin d → ℤ) → ℂ) (x : Fin d → ℝ) :
    ‖fourierTrunc d k c x‖ ≤ ∑ j ∈ cubeFreqs d k, ‖c j‖ := by
  unfold fourierTrunc
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [norm_mul]
  have hexp : ‖Complex.exp (Complex.I * ((∑ l : Fin d, (j l : ℝ) * x l : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, mul_one]

/-! ### Appendix C: Multivariate Chebyshev Approximation & Chebyshev-SAQNN (`main.tex:1081-1129`) -/

private abbrev UnitCubeSub (d : ℕ) := { x : Fin d → ℝ // x ∈ cubeUnit d }

private instance instCompactSpaceUnitCubeSub (d : ℕ) : CompactSpace (UnitCubeSub d) :=
  isCompact_iff_compactSpace.mp (isCompact_univ_pi fun _ ↦ isCompact_Icc)

private noncomputable def chebMonomial (d : ℕ) (j : Fin d → ℕ) : C(UnitCubeSub d, ℝ) where
  toFun x := ∏ l : Fin d, (Polynomial.Chebyshev.T ℝ (j l)).eval (x.1 l)
  continuous_toFun := by
    refine continuous_finsetProd _ fun l _ ↦ ?_
    exact (Polynomial.continuous_aeval _).comp ((continuous_apply l).comp continuous_subtype_val)

private lemma chebMonomial_mul_mem_span (d : ℕ) (j₁ j₂ : Fin d → ℕ) :
    chebMonomial d j₁ * chebMonomial d j₂ ∈ Submodule.span ℝ (Set.range (chebMonomial d)) := by
  let B := Polynomial.Chebyshev.chebyshevTBasis (R := ℝ)
  have hrep : ∀ l : Fin d,
      (Polynomial.Chebyshev.T ℝ (j₁ l)) * (Polynomial.Chebyshev.T ℝ (j₂ l)) =
        ∑ r ∈ (B.repr ((Polynomial.Chebyshev.T ℝ (j₁ l)) *
          (Polynomial.Chebyshev.T ℝ (j₂ l)))).support,
          (B.repr ((Polynomial.Chebyshev.T ℝ (j₁ l)) * (Polynomial.Chebyshev.T ℝ (j₂ l))) r) •
            Polynomial.Chebyshev.T ℝ r := by
    intro l
    have h := (B.linearCombination_repr ((Polynomial.Chebyshev.T ℝ (j₁ l)) *
      (Polynomial.Chebyshev.T ℝ (j₂ l)))).symm
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
    simpa [B, Polynomial.Chebyshev.chebyshevTBasis_apply] using h
  let supp : Fin d → Finset ℕ := fun l ↦
    (B.repr ((Polynomial.Chebyshev.T ℝ (j₁ l)) * (Polynomial.Chebyshev.T ℝ (j₂ l)))).support
  let coeff : ∀ l : Fin d, ℕ → ℝ := fun l r ↦
    B.repr ((Polynomial.Chebyshev.T ℝ (j₁ l)) * (Polynomial.Chebyshev.T ℝ (j₂ l))) r
  have hmul : chebMonomial d j₁ * chebMonomial d j₂ =
      ∑ j ∈ Fintype.piFinset supp, (∏ l : Fin d, coeff l (j l)) • chebMonomial d j := by
    ext x
    simp only [ContinuousMap.mul_apply, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, chebMonomial, ContinuousMap.coe_mk]
    rw [← Finset.prod_mul_distrib]
    have hprod_eval : (∏ l : Fin d,
        (Polynomial.Chebyshev.T ℝ (j₁ l)).eval (x.1 l) *
          (Polynomial.Chebyshev.T ℝ (j₂ l)).eval (x.1 l)) =
        ∏ l : Fin d, ∑ r ∈ supp l,
          coeff l r * (Polynomial.Chebyshev.T ℝ r).eval (x.1 l) := by
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      rw [← Polynomial.eval_mul, hrep l]
      change (Polynomial.evalRingHom (x.1 l)) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [coeff]
    rw [hprod_eval, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.prod_mul_distrib]
  rw [hmul]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨j, rfl⟩

private lemma chebSubalgebra_le_span (d : ℕ) :
    (Algebra.adjoin ℝ (Set.range (chebMonomial d))).toSubmodule ≤
      Submodule.span ℝ (Set.range (chebMonomial d)) := by
  let S : Submodule ℝ C(UnitCubeSub d, ℝ) := Submodule.span ℝ (Set.range (chebMonomial d))
  have hone : (1 : C(UnitCubeSub d, ℝ)) ∈ S := by
    have h0 : chebMonomial d (fun _ ↦ 0) = 1 := by
      ext x; simp [chebMonomial, Polynomial.Chebyshev.T_zero]
    rw [← h0]; exact Submodule.subset_span ⟨fun _ ↦ 0, rfl⟩
  have hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by
    intro a ha
    refine Submodule.span_induction (p := fun a _ ↦ ∀ b ∈ S, a * b ∈ S) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨j₁, rfl⟩ b hb
      refine Submodule.span_induction (p := fun b _ ↦ chebMonomial d j₁ * b ∈ S) ?_ ?_ ?_ ?_ hb
      · rintro _ ⟨j₂, rfl⟩; exact chebMonomial_mul_mem_span d j₁ j₂
      · simp
      · intro x y _ _ hx hy; rw [mul_add]; exact S.add_mem hx hy
      · intro r x _ hx; rw [mul_smul_comm]; exact S.smul_mem r hx
    · intro b _; simp
    · intro x y _ _ hx hy b hb; rw [add_mul]; exact S.add_mem (hx b hb) (hy b hb)
    · intro r x _ hx b hb; rw [smul_mul_assoc]; exact S.smul_mem r (hx b hb)
  let A : Subalgebra ℝ C(UnitCubeSub d, ℝ) :=
    { S with
      one_mem' := hone
      mul_mem' := fun {a b} ha hb ↦ hmul a ha b hb
      algebraMap_mem' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact S.smul_mem r hone }
  have hle : Algebra.adjoin ℝ (Set.range (chebMonomial d)) ≤ A :=
    Algebra.adjoin_le fun _ hx ↦ Submodule.subset_span hx
  exact hle

private lemma chebSubalgebra_separatesPoints (d : ℕ) :
    (Algebra.adjoin ℝ (Set.range (chebMonomial d))).SeparatesPoints := by
  intro x y hxy
  have hne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
  have hex : ∃ l : Fin d, x.1 l ≠ y.1 l := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  rcases hex with ⟨l, hl⟩
  refine ⟨chebMonomial d (Pi.single l 1),
    ⟨chebMonomial d (Pi.single l 1), Algebra.subset_adjoin ⟨Pi.single l 1, rfl⟩, rfl⟩, ?_⟩
  have heval : ∀ z : UnitCubeSub d, chebMonomial d (Pi.single l 1) z = z.1 l := by
    intro z
    simp only [chebMonomial, ContinuousMap.coe_mk]
    rw [Finset.prod_eq_single l]
    · simp [Polynomial.Chebyshev.T_one]
    · intro i _ hi; simp [Pi.single_eq_of_ne hi, Polynomial.Chebyshev.T_zero]
    · intro hm; exact absurd (Finset.mem_univ l) hm
  rw [heval x, heval y]
  exact hl

/-- **Chebyshev Approximation Lemma** (`main.tex:1106-1111`):
For every `f ∈ L^2([-1, 1]^d, ℝ)` and `ε > 0`, there exists a `k`-truncated multivariate Chebyshev
series `chebyshevTrunc d k b` (`k ≥ 1`) with `‖f - f_k‖_{L^2([-1,1]^d)} ≤ ε`. -/
theorem lemma_chebyshev_approx (d : ℕ) (f : (Fin d → ℝ) → ℝ)
    (hf : MemLp f 2 (volume.restrict (cubeUnit d))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (b : (Fin d → ℕ) → ℝ), 1 ≤ k ∧
      eLpNorm (fun x ↦ f x - chebyshevTrunc d k b x) 2 (volume.restrict (cubeUnit d)) ≤
        ENNReal.ofReal ε := by
  let μK : Measure (UnitCubeSub d) := Measure.comap Subtype.val volume
  have hclosed : IsClosed (cubeUnit d) := (isCompact_univ_pi fun _ ↦ isCompact_Icc).isClosed
  have hmap_μK : Measure.map (Subtype.val : UnitCubeSub d → Fin d → ℝ) μK =
      volume.restrict (cubeUnit d) :=
    map_comap_subtype_coe hclosed.measurableSet volume
  have hmp_val : MeasurePreserving (Subtype.val : UnitCubeSub d → Fin d → ℝ)
      μK (volume.restrict (cubeUnit d)) := ⟨measurable_subtype_coe, hmap_μK⟩
  have hμK_univ : μK Set.univ = ENNReal.ofReal (2 ^ d) := by
    have hpre : (Subtype.val : UnitCubeSub d → Fin d → ℝ) ⁻¹' Set.univ = Set.univ := rfl
    rw [← hpre, ← Measure.map_apply measurable_subtype_coe MeasurableSet.univ, hmap_μK]
    simp [volume_cubeUnit]
  have : IsFiniteMeasure μK := ⟨by rw [hμK_univ]; exact ENNReal.ofReal_lt_top⟩
  have hfK : MemLp (f ∘ Subtype.val) 2 μK := hf.comp_measurePreserving hmp_val
  let fLp : Lp ℝ 2 μK := hfK.toLp (f ∘ Subtype.val)
  have hdense := ContinuousMap.toLp_denseRange (α := UnitCubeSub d) (E := ℝ) (𝕜 := ℝ)
    (p := 2) (μ := μK) (by norm_num)
  have hε2 : 0 < ε / 2 := half_pos hε
  rcases Metric.denseRange_iff.mp hdense fLp (ε / 2) hε2 with ⟨g, hg_dist⟩
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (Algebra.adjoin ℝ (Set.range (chebMonomial d))) (chebSubalgebra_separatesPoints d)
  have hscale_pos : 0 < Real.sqrt (2 ^ d) := Real.sqrt_pos.mpr (by positivity)
  let δ : ℝ := (ε / 2) / Real.sqrt (2 ^ d)
  have hδ : 0 < δ := div_pos hε2 hscale_pos
  have hg_mem : g ∈ (Algebra.adjoin ℝ (Set.range (chebMonomial d))).topologicalClosure := by
    rw [htop]; trivial
  have hcl : g ∈ closure
      (Algebra.adjoin ℝ (Set.range (chebMonomial d)) : Set C(UnitCubeSub d, ℝ)) :=
    hg_mem
  rcases Metric.mem_closure_iff.mp hcl δ hδ with ⟨P, hP_mem, hP_dist⟩
  have hP_span : P ∈ Submodule.span ℝ (Set.range (chebMonomial d)) :=
    chebSubalgebra_le_span d hP_mem
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hP_span
  rcases hP_span with ⟨c, hcP⟩
  let k : ℕ := max 1 (c.support.sup fun j ↦ Finset.univ.sup j)
  have hk1 : 1 ≤ k := le_max_left _ _
  have hsupp_sub : c.support ⊆ chebyshevFreqs d k := by
    intro j hj
    rw [mem_chebyshevFreqs_iff]
    intro l
    refine le_trans ?_ (le_max_right 1 _)
    exact le_trans (Finset.le_sup (f := j) (Finset.mem_univ l))
      (Finset.le_sup (f := fun j ↦ Finset.univ.sup j) hj)
  refine ⟨k, fun j ↦ c j, hk1, ?_⟩
  have hP_eq : ∀ x : UnitCubeSub d, P x = chebyshevTrunc d k (fun j ↦ c j) x.1 := by
    intro x
    rw [← hcP, Finsupp.sum]
    simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, chebMonomial, ContinuousMap.coe_mk, chebyshevTrunc]
    exact Finset.sum_subset hsupp_sub fun j _ hj ↦ by
      simp [Finsupp.notMem_support_iff.mp hj]
  have hP_toLp_dist : eLpNorm (fun x : UnitCubeSub d ↦ g x - P x) 2 μK ≤
      ENNReal.ofReal (ε / 2) := by
    have hpt : ∀ x : UnitCubeSub d, ‖g x - P x‖ ≤ δ := by
      intro x
      have h1 := ContinuousMap.norm_coe_le_norm (g - P) x
      rw [ContinuousMap.sub_apply] at h1
      exact h1.trans (by rw [← dist_eq_norm]; exact hP_dist.le)
    have hmeas_gp : AEStronglyMeasurable (fun x : UnitCubeSub d ↦ g x - P x) μK :=
      (g.continuous.sub P.continuous).aestronglyMeasurable
    have hle := eLpNorm_le_of_ae_bound (p := 2) (μ := μK) hmeas_gp (Filter.Eventually.of_forall hpt)
    refine hle.trans ?_
    rw [hμK_univ]
    simp only [ENNReal.toReal_ofNat]
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← one_div, ← Real.sqrt_eq_rpow, mul_comm, div_mul_cancel₀ _ hscale_pos.ne']
  have hfg_dist : eLpNorm (fun x : UnitCubeSub d ↦ f x.1 - g x) 2 μK ≤ ENNReal.ofReal (ε / 2) := by
    have hae : (fLp - ContinuousMap.toLp 2 μK ℝ g : Lp ℝ 2 μK) =ᵐ[μK]
        fun x : UnitCubeSub d ↦ f x.1 - g x := by
      filter_upwards [Lp.coeFn_sub fLp (ContinuousMap.toLp 2 μK ℝ g), hfK.coeFn_toLp,
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μK g] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]; rfl
    rw [← eLpNorm_congr_ae hae]
    let diffLp : Lp ℝ 2 μK := fLp - ContinuousMap.toLp 2 μK ℝ g
    have hnorm_eq : eLpNorm diffLp 2 μK = ENNReal.ofReal ‖diffLp‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top diffLp)]
    rw [hnorm_eq]
    have hle : ‖diffLp‖ ≤ ε / 2 := by
      rw [← dist_eq_norm]; exact hg_dist.le
    exact ENNReal.ofReal_le_ofReal hle
  have hmeas_diff : AEStronglyMeasurable (fun x ↦ f x - chebyshevTrunc d k (fun j ↦ c j) x)
      (volume.restrict (cubeUnit d)) :=
    hf.aestronglyMeasurable.sub (Continuous.aestronglyMeasurable (by
      unfold chebyshevTrunc
      refine continuous_finsetSum _ fun j _ ↦ continuous_const.mul ?_
      exact continuous_finsetProd _ fun l _ ↦
        (Polynomial.continuous_aeval _).comp (continuous_apply l)))
  rw [← eLpNorm_comp_measurePreserving hmeas_diff hmp_val]
  have hcomp_eq : (fun x ↦ f x - chebyshevTrunc d k (fun j ↦ c j) x) ∘
      (Subtype.val : UnitCubeSub d → Fin d → ℝ) =
      (fun x : UnitCubeSub d ↦ f x.1 - g x) + (fun x : UnitCubeSub d ↦ g x - P x) := by
    funext x; simp [hP_eq x]
  rw [hcomp_eq]
  have htri : eLpNorm ((fun x : UnitCubeSub d ↦ f x.1 - g x) +
      (fun x : UnitCubeSub d ↦ g x - P x)) 2 μK ≤
      eLpNorm (fun x : UnitCubeSub d ↦ f x.1 - g x) 2 μK +
        eLpNorm (fun x : UnitCubeSub d ↦ g x - P x) 2 μK :=
    eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  refine htri.trans ?_
  calc
    eLpNorm (fun x : UnitCubeSub d ↦ f x.1 - g x) 2 μK +
        eLpNorm (fun x : UnitCubeSub d ↦ g x - P x) 2 μK
        ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hfg_dist hP_toLp_dist
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add hε2.le hε2.le, add_halves]

/-- **Appendix C: Chebyshev-SAQNN Universal Approximation (`main.tex:1113-1129`)**:
For every square-integrable `f : [-1, 1]^d → [0, 1]` (`d ≥ 1`, `ε > 0`), there exists a
Chebyshev-SAQNN with binary phases `φ_r ∈ {0, π}` approximating `f` to `L^2([-1, 1]^d)` error
at most `ε`. -/
theorem appendixC_chebyshev_saqnn_uap {d : ℕ} (hd : 1 ≤ d) (f : (Fin d → ℝ) → ℝ)
    (hf_lp : MemLp f 2 (volume.restrict (cubeUnit d)))
    (hf_range : ∀ x ∈ cubeUnit d, f x ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (m : ℕ) (hn : (k + 1) ^ d < 2 ^ m)
      (degs : Fin ((k + 1) ^ d) → Fin d → ℕ)
      (θ : StatePrepParams m) (φ : Fin ((k + 1) ^ d) → ℝ) (a : ℝ),
      1 ≤ k ∧
      0 < a ∧
      (∀ r, φ r = 0 ∨ φ r = Real.pi) ∧
      eLpNorm (fun x ↦
        saqnnOutput a (saqnnUnitary hd hn θ (fun r ↦ chebyshevTargetUnitary (degs r) x) φ) - f x)
        2 (volume.restrict (cubeUnit d)) ≤ ENNReal.ofReal ε := by
  rcases lemma_chebyshev_approx d f hf_lp hε with ⟨k, b, hk, happrox⟩
  let n : ℕ := (k + 1) ^ d
  let m : ℕ := Nat.clog 2 (n + 1)
  have hm1 : 1 ≤ m := by
    have hn1 : 1 ≤ n := Nat.one_le_pow d (k + 1) (by omega)
    by_contra h0
    have hzero : m = 0 := by omega
    have hle : n + 1 ≤ 2 ^ 0 := hzero ▸ Nat.le_pow_clog (by norm_num) (n + 1)
    omega
  have hn_lt : n < 2 ^ m := by
    have hle : n + 1 ≤ 2 ^ m := Nat.le_pow_clog (by norm_num) (n + 1)
    omega
  let e : Fin n ≃ {j : Fin d → ℕ // j ∈ chebyshevFreqs d k} :=
    (Fintype.equivFinOfCardEq (by simp [n])).symm
  let degs : Fin n → Fin d → ℕ := fun r ↦ (e r).1
  let coeffs : Fin n → ℝ := fun r ↦ b (degs r)
  let a : ℝ := max (∑ r : Fin n, |coeffs r|) 1
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have ha_ge : ∑ r : Fin n, |coeffs r| ≤ a := le_max_left _ _
  rcases saqnnChebyshev_exists_params hm1 hd hn_lt degs coeffs ha_pos ha_ge with
    ⟨θ, φ, hφ_bin, hsaqnn⟩
  refine ⟨k, m, hn_lt, degs, θ, φ, a, hk, ha_pos, hφ_bin, ?_⟩
  have hsum_eq : ∀ x : Fin d → ℝ,
      (∑ r : Fin n, coeffs r * ∏ l : Fin d, (Polynomial.Chebyshev.T ℝ (degs r l)).eval (x l)) =
        chebyshevTrunc d k b x := by
    intro x
    unfold chebyshevTrunc
    rw [← Finset.sum_coe_sort (chebyshevFreqs d k)]
    exact Equiv.sum_comp e fun j ↦
      b j.1 * ∏ l : Fin d, (Polynomial.Chebyshev.T ℝ (j.1 l)).eval (x l)
  have hmeas_lhs : AEStronglyMeasurable (fun x ↦
      saqnnOutput a (saqnnUnitary hd hn_lt θ (fun r ↦ chebyshevTargetUnitary (degs r) x) φ) - f x)
      (volume.restrict (cubeUnit d)) := by
    have hae : (fun x ↦
        saqnnOutput a (saqnnUnitary hd hn_lt θ (fun r ↦ chebyshevTargetUnitary (degs r) x) φ) -
          f x) =ᵐ[volume.restrict (cubeUnit d)]
        fun x ↦ |chebyshevTrunc d k b x| - f x := by
      have hmeas : MeasurableSet (cubeUnit d) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
      filter_upwards [ae_restrict_mem hmeas] with x hx
      have hx' : ∀ l : Fin d, x l ∈ Set.Icc (-1 : ℝ) 1 := fun l ↦ hx l (Set.mem_univ l)
      rw [hsaqnn x hx', hsum_eq x]
    refine AEStronglyMeasurable.congr ?_ hae.symm
    have hcont : Continuous (fun x ↦ |chebyshevTrunc d k b x|) := by
      refine continuous_abs.comp ?_
      unfold chebyshevTrunc
      refine continuous_finsetSum _ fun j _ ↦ continuous_const.mul ?_
      exact continuous_finsetProd _ fun l _ ↦
        (Polynomial.continuous_aeval _).comp (continuous_apply l)
    exact hcont.aestronglyMeasurable.sub hf_lp.aestronglyMeasurable
  have hpoint : ∀ᵐ x ∂(volume.restrict (cubeUnit d)),
      ‖saqnnOutput a (saqnnUnitary hd hn_lt θ (fun r ↦ chebyshevTargetUnitary (degs r) x) φ) -
        f x‖ ≤ ‖f x - chebyshevTrunc d k b x‖ := by
    have hmeas : MeasurableSet (cubeUnit d) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    filter_upwards [ae_restrict_mem hmeas] with x hx
    have hx' : ∀ l : Fin d, x l ∈ Set.Icc (-1 : ℝ) 1 := fun l ↦ hx l (Set.mem_univ l)
    rw [hsaqnn x hx', hsum_eq x, Real.norm_eq_abs, Real.norm_eq_abs]
    have hf0 : 0 ≤ f x := (hf_range x hx).1
    calc
      |(|chebyshevTrunc d k b x| - f x)| = |(|chebyshevTrunc d k b x| - |f x|)| := by
        rw [abs_of_nonneg hf0]
      _ ≤ |chebyshevTrunc d k b x - f x| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |f x - chebyshevTrunc d k b x| := abs_sub_comm _ _
  exact (eLpNorm_mono_ae hmeas_lhs hpoint).trans happrox

end Papers.arxiv_2602_09718
