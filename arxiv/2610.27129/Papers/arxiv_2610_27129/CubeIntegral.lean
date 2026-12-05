module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Yarovaya, "Supercritical Branching
   Random Walks on Nested Lattices", arXiv:2610.27129, https://arxiv.org/abs/2610.27129.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Fourier Cube Integrals, Trigonometric Bounds, and Dyadic Radial Integrability

This module provides the analytical infrastructure on the symmetric `d`-dimensional Fourier cube
`[-π, π] ^ d` needed for Green's functions of continuous-time lattice random walks on nested
lattices (`arXiv:2610.27129`): normalized cube averages, dimension-splitting Fubini identities,
orthogonality of Fourier cosine characters, quantitative `1 - cos u` bounds in terms of the
distance to `2πℤ`, and dyadic `ℓ^∞`-shell integrability and critical divergence of `|θ| ^ (-s)`.

## Main declarations

- `Papers.arxiv_2610_27129.fourierCube`, `Papers.arxiv_2610_27129.latticeNormSq`,
  `Papers.arxiv_2610_27129.realNormSq`, `Papers.arxiv_2610_27129.latticeInner`,
  `Papers.arxiv_2610_27129.cubeAvg`: the cube `[-π, π] ^ d`, Euclidean squared norms, discrete
  lattice inner product, and normalized `(2π) ^ (-d)` cube average.
- `Papers.arxiv_2610_27129.cubeAvg_init`: Fubini dimension reduction for functions of `Fin.init`.
- `Papers.arxiv_2610_27129.cubeAvg_cos_latticeInner`: orthogonality of `cos ⟨x, θ⟩` over
  `[-π, π] ^ d`.
- `Papers.arxiv_2610_27129.distToTwoPiZ`,
  `Papers.arxiv_2610_27129.one_sub_cos_ge_distToTwoPiZ_sq`,
  `Papers.arxiv_2610_27129.one_sub_cos_le_half_sq`: distance to `2πℤ` and two-sided quadratic
  bounds for `1 - cos u`.
- `Papers.arxiv_2610_27129.integrableOn_realNormSq_rpow_fourierCube`,
  `Papers.arxiv_2610_27129.tendsto_integral_inv_add_realNormSq_rpow_atTop`: dyadic shell
  integrability for `0 < s < d` and critical divergence for `d ≤ s` as `lam → 0⁺`.

## Source correspondence

- `Nestedlattices.tex` (`arXiv:2610.27129`):
  - Section `\label{S:0}` (`\eqref{Gxy}`, `\eqref{Glambda0}`): normalized Fourier cube integral
    `cubeAvg`, Green's function integrand bounds, and transience/recurrence regimes (`0 < s < d`
    vs. `d ≤ s`).
  - Section `\label{S:4}` (Lemmas `\label{L:Gd}`, Theorem `\label{T:7}` equation
    `\eqref{F:prime tau}`): dimension reduction `cubeAvg_init` and Fourier cosine orthogonality
    `cubeAvg_cos_latticeInner`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_27129

open MeasureTheory Filter Set
open scoped Topology ENNReal

/-! ### Cube, Norms, Inner Product, and Normalized Cube Integral -/

section CubeAndAvg

/-- The symmetric `d`-dimensional Fourier cube `[-π, π] ^ d` in `Fin d → ℝ`. -/
noncomputable def fourierCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi)

/-- Squared Euclidean norm `∑ i, (x i) ^ 2` of a lattice vector `x : Fin d → ℤ`. -/
def latticeNormSq {d : ℕ} (x : Fin d → ℤ) : ℝ :=
  ∑ i : Fin d, (x i : ℝ) ^ 2

/-- Squared Euclidean norm `∑ i, (θ i) ^ 2` of a frequency vector `θ : Fin d → ℝ`. -/
def realNormSq {d : ℕ} (θ : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, θ i ^ 2

/-- Lattice-frequency inner product `∑ i, (x i) * θ i` between `Fin d → ℤ` and `Fin d → ℝ`. -/
def latticeInner {d : ℕ} (x : Fin d → ℤ) (θ : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (x i : ℝ) * θ i

/-- Normalized integral `(2π) ^ (-d) * ∫ θ in [-π, π] ^ d, f θ`. -/
noncomputable def cubeAvg (d : ℕ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ)) * ∫ θ in fourierCube d, f θ

/-- Definitional unfolding of `latticeNormSq`. -/
theorem latticeNormSq_def {d : ℕ} (x : Fin d → ℤ) :
    latticeNormSq x = ∑ i : Fin d, (x i : ℝ) ^ 2 := rfl

/-- Definitional unfolding of `realNormSq`. -/
theorem realNormSq_def {d : ℕ} (θ : Fin d → ℝ) :
    realNormSq θ = ∑ i : Fin d, θ i ^ 2 := rfl

/-- Definitional unfolding of `latticeInner`. -/
theorem latticeInner_def {d : ℕ} (x : Fin d → ℤ) (θ : Fin d → ℝ) :
    latticeInner x θ = ∑ i : Fin d, (x i : ℝ) * θ i := rfl

/-- Definitional unfolding of `cubeAvg`. -/
theorem cubeAvg_def (d : ℕ) (f : (Fin d → ℝ) → ℝ) :
    cubeAvg d f = (2 * Real.pi) ^ (-(d : ℝ)) * ∫ θ in fourierCube d, f θ := rfl

/-- Additivity of `cubeAvg` on integrable functions. -/
theorem cubeAvg_add {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : IntegrableOn f (fourierCube d)) (hg : IntegrableOn g (fourierCube d)) :
    cubeAvg d (fun θ ↦ f θ + g θ) = cubeAvg d f + cubeAvg d g := by
  rw [cubeAvg_def, cubeAvg_def, cubeAvg_def, integral_add hf hg, mul_add]

/-- Subtractivity of `cubeAvg` on integrable functions. -/
theorem cubeAvg_sub {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : IntegrableOn f (fourierCube d)) (hg : IntegrableOn g (fourierCube d)) :
    cubeAvg d (fun θ ↦ f θ - g θ) = cubeAvg d f - cubeAvg d g := by
  rw [cubeAvg_def, cubeAvg_def, cubeAvg_def, integral_sub hf hg, mul_sub]

/-- Scalar multiplication identity for `cubeAvg`. -/
theorem cubeAvg_const_mul (d : ℕ) (c : ℝ) (f : (Fin d → ℝ) → ℝ) :
    cubeAvg d (fun θ ↦ c * f θ) = c * cubeAvg d f := by
  rw [cubeAvg_def, cubeAvg_def, integral_const_mul, mul_left_comm]

/-- Negation identity for `cubeAvg`. -/
theorem cubeAvg_neg (d : ℕ) (f : (Fin d → ℝ) → ℝ) :
    cubeAvg d (fun θ ↦ -f θ) = -cubeAvg d f := by
  rw [cubeAvg_def, cubeAvg_def, integral_neg, mul_neg]

/-- Membership in `fourierCube d` holds iff every coordinate lies in `[-π, π]`. -/
@[simp]
theorem mem_fourierCube_iff {d : ℕ} {θ : Fin d → ℝ} :
    θ ∈ fourierCube d ↔ ∀ i : Fin d, θ i ∈ Set.Icc (-Real.pi) Real.pi :=
  Set.mem_univ_pi

/-- The origin lies in `fourierCube d`. -/
theorem zero_mem_fourierCube (d : ℕ) : (0 : Fin d → ℝ) ∈ fourierCube d := by
  rw [mem_fourierCube_iff]
  intro _
  exact ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩

/-- `fourierCube d` is measurable. -/
theorem measurableSet_fourierCube (d : ℕ) : MeasurableSet (fourierCube d) :=
  MeasurableSet.univ_pi (fun _ ↦ measurableSet_Icc)

/-- `fourierCube d` is compact. -/
theorem isCompact_fourierCube (d : ℕ) : IsCompact (fourierCube d) :=
  isCompact_univ_pi (fun _ ↦ isCompact_Icc)

/-- The Lebesgue measure of `fourierCube d` is `ENNReal.ofReal ((2 * π) ^ d)`. -/
theorem volume_fourierCube (d : ℕ) :
    MeasureTheory.volume (fourierCube d) = ENNReal.ofReal ((2 * Real.pi) ^ d) := by
  rw [fourierCube, volume_pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow Real.two_pi_pos.le]

/-- The real-valued Lebesgue measure of `fourierCube d` is `(2 * π) ^ d`. -/
theorem volume_real_fourierCube (d : ℕ) :
    (MeasureTheory.volume (fourierCube d)).toReal = (2 * Real.pi) ^ d := by
  rw [volume_fourierCube, ENNReal.toReal_ofReal (pow_nonneg Real.two_pi_pos.le d)]

/-- `latticeNormSq x` is nonnegative. -/
theorem latticeNormSq_nonneg {d : ℕ} (x : Fin d → ℤ) : 0 ≤ latticeNormSq x :=
  Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)

/-- `realNormSq θ` is nonnegative. -/
theorem realNormSq_nonneg {d : ℕ} (θ : Fin d → ℝ) : 0 ≤ realNormSq θ :=
  Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)

/-- Left-zero identity for `latticeInner`. -/
@[simp]
theorem latticeInner_zero_left {d : ℕ} (θ : Fin d → ℝ) : latticeInner 0 θ = 0 := by
  simp [latticeInner]

/-- Right-zero identity for `latticeInner`. -/
@[simp]
theorem latticeInner_zero_right {d : ℕ} (x : Fin d → ℤ) : latticeInner x 0 = 0 := by
  simp [latticeInner]

/-- Left-negation identity for `latticeInner`. -/
@[simp]
theorem latticeInner_neg_left {d : ℕ} (x : Fin d → ℤ) (θ : Fin d → ℝ) :
    latticeInner (-x) θ = -latticeInner x θ := by
  simp [latticeInner, Finset.sum_neg_distrib]

/-- Right-negation identity for `latticeInner`. -/
@[simp]
theorem latticeInner_neg_right {d : ℕ} (x : Fin d → ℤ) (θ : Fin d → ℝ) :
    latticeInner x (-θ) = -latticeInner x θ := by
  simp [latticeInner, Finset.sum_neg_distrib]

/-- Appending `0` to a lattice vector drops the last coordinate of `θ` in `latticeInner`. -/
@[simp]
theorem latticeInner_snoc_zero {d : ℕ} (x : Fin d → ℤ) (θ : Fin (d + 1) → ℝ) :
    latticeInner (Fin.snoc x 0) θ = latticeInner x (Fin.init θ) := by
  simp [latticeInner, Fin.sum_univ_castSucc, Fin.init]

/-- The normalized cube average of a constant function equals that constant. -/
theorem cubeAvg_const (d : ℕ) (c : ℝ) : cubeAvg d (fun _ ↦ c) = c := by
  rw [cubeAvg, setIntegral_const, smul_eq_mul, Measure.real_def, volume_real_fourierCube]
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  rw [Real.rpow_neg hpi.le, Real.rpow_natCast, inv_mul_cancel_left₀ (pow_ne_zero d hpi.ne')]

/-- Nonnegativity of `cubeAvg` for functions nonnegative on `fourierCube d`. -/
theorem cubeAvg_nonneg {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ∀ θ ∈ fourierCube d, 0 ≤ f θ) : 0 ≤ cubeAvg d f := by
  rw [cubeAvg]
  refine mul_nonneg (Real.rpow_nonneg Real.two_pi_pos.le _) ?_
  exact setIntegral_nonneg (measurableSet_fourierCube d) hf

/-- Monotonicity of `cubeAvg` for integrable functions ordered pointwise on `fourierCube d`. -/
theorem cubeAvg_mono {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : IntegrableOn f (fourierCube d)) (hg : IntegrableOn g (fourierCube d))
    (hfg : ∀ θ ∈ fourierCube d, f θ ≤ g θ) : cubeAvg d f ≤ cubeAvg d g := by
  rw [cubeAvg, cubeAvg]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg Real.two_pi_pos.le _)
  exact setIntegral_mono_on hf hg (measurableSet_fourierCube d) hfg

/-- Strict monotonicity of `cubeAvg` for functions continuous on `fourierCube d` with `f ≤ g`
everywhere on the cube and strict inequality at one point of the cube. -/
theorem cubeAvg_strictMono_of_continuousOn {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : ContinuousOn f (fourierCube d)) (hg : ContinuousOn g (fourierCube d))
    (hfg : ∀ θ ∈ fourierCube d, f θ ≤ g θ)
    (hstrict : ∃ θ₀ ∈ fourierCube d, f θ₀ < g θ₀) : cubeAvg d f < cubeAvg d g := by
  rcases hstrict with ⟨θ₀, hθ₀_mem, hθ₀_lt⟩
  have h_pos_const : 0 < (2 * Real.pi) ^ (-(d : ℝ)) :=
    Real.rpow_pos_of_pos Real.two_pi_pos _
  rw [cubeAvg, cubeAvg]
  refine mul_lt_mul_of_pos_left ?_ h_pos_const
  have hf_int : IntegrableOn f (fourierCube d) :=
    hf.integrableOn_compact (isCompact_fourierCube d)
  have hg_int : IntegrableOn g (fourierCube d) :=
    hg.integrableOn_compact (isCompact_fourierCube d)
  have hdiff_int : IntegrableOn (fun θ ↦ g θ - f θ) (fourierCube d) := hg_int.sub hf_int
  have hdiff_cont : ContinuousOn (fun θ ↦ g θ - f θ) (fourierCube d) := hg.sub hf
  have hdiff_nonneg : 0 ≤ᵐ[volume.restrict (fourierCube d)] (fun θ ↦ g θ - f θ) :=
    (ae_restrict_iff' (measurableSet_fourierCube d)).mpr
      (Filter.Eventually.of_forall fun θ hθ ↦ sub_nonneg.mpr (hfg θ hθ))
  have hdiff_pos : 0 < ∫ θ in fourierCube d, (g θ - f θ) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hdiff_nonneg hdiff_int]
    have hnhds : {θ : Fin d → ℝ | 0 < g θ - f θ} ∈ 𝓝[fourierCube d] θ₀ :=
      (hdiff_cont θ₀ hθ₀_mem).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds (sub_pos.mpr hθ₀_lt))
    rcases mem_nhdsWithin.mp hnhds with ⟨U, hU_open, hθ₀_U, hU_sub⟩
    have h_open_cube_inter :
        (U ∩ Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioo (-Real.pi) Real.pi)).Nonempty := by
      have hU_mem : U ∈ 𝓝 θ₀ := hU_open.mem_nhds hθ₀_U
      rw [Metric.mem_nhds_iff] at hU_mem
      rcases hU_mem with ⟨ε, hε_pos, hball⟩
      let r : ℝ := min (ε / 2) (Real.pi / 2)
      have hr_pos : 0 < r := lt_min (half_pos hε_pos) (half_pos Real.pi_pos)
      let θ₁ : Fin d → ℝ := fun i ↦
        if θ₀ i ≤ 0 then min (θ₀ i + r) 0 else max (θ₀ i - r) 0
      refine ⟨θ₁, hball ?_, ?_⟩
      · rw [Metric.mem_ball, dist_pi_lt_iff hε_pos]
        intro i
        dsimp [θ₁]
        split_ifs with hle
        · rw [Real.dist_eq, abs_of_nonneg (by simp [hr_pos.le, hle]), sub_lt_iff_lt_add]
          have h1 : min (θ₀ i + r) 0 ≤ θ₀ i + r := min_le_left _ _
          have h2 : r ≤ ε / 2 := min_le_left _ _
          linarith [half_lt_self hε_pos]
        · push Not at hle
          have hsub : θ₀ i - r ≤ max (θ₀ i - r) 0 := le_max_left _ _
          have hmax_le : max (θ₀ i - r) 0 ≤ θ₀ i := max_le (by linarith) hle.le
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hmax_le), neg_sub, sub_lt_iff_lt_add]
          have h2 : r ≤ ε / 2 := min_le_left _ _
          linarith [half_lt_self hε_pos]
      · intro i _
        have hmem_i := (mem_fourierCube_iff.mp hθ₀_mem) i
        dsimp [θ₁]
        split_ifs with hle
        · refine ⟨?_, ?_⟩
          · exact lt_min (lt_add_of_le_of_pos hmem_i.1 hr_pos) (neg_lt_zero.mpr Real.pi_pos)
          · exact lt_of_le_of_lt (min_le_right _ _) Real.pi_pos
        · push Not at hle
          refine ⟨lt_of_lt_of_le (neg_lt_zero.mpr Real.pi_pos) (le_max_right _ _), ?_⟩
          exact max_lt (by linarith [hmem_i.2]) Real.pi_pos
    have hV_open : IsOpen (U ∩ Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioo (-Real.pi) Real.pi)) :=
      hU_open.inter (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
    have hV_sub : U ∩ Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioo (-Real.pi) Real.pi) ⊆
        Function.support (fun θ ↦ g θ - f θ) ∩ fourierCube d := by
      intro θ ⟨hU, hIoo⟩
      have hcube : θ ∈ fourierCube d :=
        mem_fourierCube_iff.mpr fun i ↦ Set.Ioo_subset_Icc_self (hIoo i trivial)
      exact ⟨ne_of_gt (hU_sub ⟨hU, hcube⟩), hcube⟩
    exact (hV_open.measure_pos volume h_open_cube_inter).trans_le (measure_mono hV_sub)
  rw [integral_sub hg_int hf_int] at hdiff_pos
  linarith

end CubeAndAvg

/-! ### Dimension-Splitting Fubini Identity and Fourier Cosine Orthogonality -/

section FubiniAndCos

/-- Integrating `f (Fin.init θ)` over the `(d + 1)`-cube reduces to `cubeAvg d f`. -/
theorem cubeAvg_init (d : ℕ) (f : (Fin d → ℝ) → ℝ)
    (hf : IntegrableOn f (fourierCube d)) :
    cubeAvg (d + 1) (fun θ ↦ f (Fin.init θ)) = cubeAvg d f := by
  let e : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) (Fin.last d)
  have hem : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)).symm _
  have hpre : e.symm ⁻¹' fourierCube (d + 1) =
      Set.Icc (-Real.pi) Real.pi ×ˢ fourierCube d := by
    ext ⟨t, η⟩
    simp only [Set.mem_preimage, mem_fourierCube_iff, Set.mem_prod, e,
      MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    constructor
    · intro h
      refine ⟨by simpa using h (Fin.last d), fun i ↦ ?_⟩
      simpa using h i.castSucc
    · intro ⟨ht, hη⟩ j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa using ht
      · simpa using hη i
  have hf_int_prod :
      IntegrableOn (fun p : ℝ × (Fin d → ℝ) ↦ f (Fin.init (e.symm p)))
        (Set.Icc (-Real.pi) Real.pi ×ˢ fourierCube d) := by
    have hcomp : (fun p : ℝ × (Fin d → ℝ) ↦ f (Fin.init (e.symm p))) =
        fun p : ℝ × (Fin d → ℝ) ↦ f p.2 := by
      funext ⟨t, η⟩
      congr 1
      ext i
      simp [e, Fin.init]
    rw [hcomp]
    have hIcc : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (-Real.pi) Real.pi) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hmul : Integrable (fun p : ℝ × (Fin d → ℝ) ↦ (1 : ℝ) * f p.2)
        ((volume.restrict (Set.Icc (-Real.pi) Real.pi)).prod (volume.restrict (fourierCube d))) :=
      hIcc.mul_prod hf
    simpa [IntegrableOn, Measure.volume_eq_prod, Measure.prod_restrict] using hmul
  have hint_eq :
      ∫ θ in fourierCube (d + 1), f (Fin.init θ) =
        2 * Real.pi * ∫ η in fourierCube d, f η := by
    rw [← hem.setIntegral_preimage_emb e.symm.measurableEmbedding _ (fourierCube (d + 1)),
      hpre, Measure.volume_eq_prod, setIntegral_prod _ hf_int_prod]
    have hinner : ∀ t : ℝ, ∫ η in fourierCube d, f (Fin.init (e.symm (t, η))) =
        ∫ η in fourierCube d, f η := by
      intro t
      congr 1
      funext η
      congr 1
      ext i
      simp [e, Fin.init]
    simp_rw [hinner, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      sub_neg_eq_add, ← two_mul, ENNReal.toReal_ofReal Real.two_pi_pos.le]
  rw [cubeAvg, cubeAvg, hint_eq]
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  rw [Nat.cast_add, Nat.cast_one, neg_add, Real.rpow_add hpi, Real.rpow_neg_one]
  field_simp [hpi.ne']

/-- Helper: one-dimensional integral `∫ t in -π..π, cos (c + k * t)` vanishes for `k : ℤ, k ≠ 0`. -/
private lemma intervalIntegral_cos_add_int_mul_eq_zero (c : ℝ) {k : ℤ} (hk : k ≠ 0) :
    ∫ t in (-Real.pi)..Real.pi, Real.cos (c + (k : ℝ) * t) = 0 := by
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun s ↦ Real.sin (c + (k : ℝ) * s) / (k : ℝ))
        (Real.cos (c + (k : ℝ) * t)) t := by
    intro t _
    have hinner : HasDerivAt (fun s ↦ c + (k : ℝ) * s) (k : ℝ) t := by
      have h1 : HasDerivAt (fun _ : ℝ ↦ c) 0 t := hasDerivAt_const t c
      have h2 : HasDerivAt (fun s : ℝ ↦ (k : ℝ) * s) (k : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (k : ℝ)
      simpa [zero_add] using HasDerivAt.fun_add h1 h2
    have hsin : HasDerivAt (fun s ↦ Real.sin (c + (k : ℝ) * s))
        (Real.cos (c + (k : ℝ) * t) * (k : ℝ)) t :=
      hinner.sin
    simpa [mul_div_cancel_right₀ _ hkR] using hsin.div_const (k : ℝ)
  have hint : IntervalIntegrable (fun t ↦ Real.cos (c + (k : ℝ) * t)) volume (-Real.pi) Real.pi :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hper : Real.sin (c + (k : ℝ) * Real.pi) = Real.sin (c + (k : ℝ) * (-Real.pi)) := by
    have heq : c + (k : ℝ) * Real.pi = (c + (k : ℝ) * (-Real.pi)) + (k : ℤ) * (2 * Real.pi) := by
      ring
    rw [heq, Real.sin_add_int_mul_two_pi]
  rw [hper, sub_self]

/-- Fourier cosine orthogonality on `fourierCube d`: `cubeAvg d (fun θ ↦ cos ⟨x, θ⟩)` equals `1`
when `x = 0` and `0` otherwise. -/
theorem cubeAvg_cos_latticeInner (d : ℕ) (x : Fin d → ℤ) :
    cubeAvg d (fun θ ↦ Real.cos (latticeInner x θ)) = if x = 0 then 1 else 0 := by
  split_ifs with hx
  · subst hx
    simp only [latticeInner_zero_left, Real.cos_zero]
    exact cubeAvg_const d 1
  · have hex : ∃ i : Fin d, x i ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    rcases hex with ⟨i, hi⟩
    cases d with
    | zero => exact False.elim (Fin.elim0 i)
    | succ n =>
      let e' : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i
      have hem : MeasurePreserving e'.symm volume volume :=
        (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm _
      have hpre : e'.symm ⁻¹' fourierCube (n + 1) =
          Set.Icc (-Real.pi) Real.pi ×ˢ fourierCube n := by
        ext ⟨t, η⟩
        simp only [Set.mem_preimage, mem_fourierCube_iff, Set.mem_prod, e',
          MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
        constructor
        · intro h
          exact ⟨by simpa using h i, fun j ↦ by simpa using h (i.succAbove j)⟩
        · intro ⟨ht, hη⟩ j
          rcases i.eq_self_or_eq_succAbove j with rfl | ⟨k, rfl⟩
          · simpa using ht
          · simpa using hη k
      have hcont_e : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ e'.symm p) := by
        rw [continuous_pi_iff]
        intro j
        rcases i.eq_self_or_eq_succAbove j with rfl | ⟨k, rfl⟩
        · simpa [e', MeasurableEquiv.piFinSuccAbove_symm_apply] using continuous_fst
        · have hk : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ p.2 k) :=
            (continuous_apply k).comp continuous_snd
          simpa [e', MeasurableEquiv.piFinSuccAbove_symm_apply] using hk
      have hcont : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ Real.cos (latticeInner x (e'.symm p))) :=
        Real.continuous_cos.comp <| continuous_finsetSum Finset.univ fun j _ ↦
          continuous_const.mul ((continuous_apply j).comp hcont_e)
      have hcomp : IsCompact (Set.Icc (-Real.pi) Real.pi ×ˢ fourierCube n) :=
        isCompact_Icc.prod (isCompact_fourierCube n)
      have hint : IntegrableOn (fun p : ℝ × (Fin n → ℝ) ↦
          Real.cos (latticeInner x (e'.symm p)))
          (Set.Icc (-Real.pi) Real.pi ×ˢ fourierCube n) :=
        hcont.continuousOn.integrableOn_compact hcomp
      have hswap :
          ∫ θ in fourierCube (n + 1), Real.cos (latticeInner x θ) =
            ∫ η in fourierCube n, ∫ t in Set.Icc (-Real.pi) Real.pi,
              Real.cos (latticeInner x (e'.symm (t, η))) := by
        have h1 :
            ∫ θ in fourierCube (n + 1), Real.cos (latticeInner x θ) =
              ∫ z in Set.Icc (-Real.pi) Real.pi ×ˢ fourierCube n,
                Real.cos (latticeInner x (e'.symm z)) := by
          rw [← hem.setIntegral_preimage_emb e'.symm.measurableEmbedding _ (fourierCube (n + 1)),
            hpre]
        rw [h1, Measure.volume_eq_prod]
        have hswap' := setIntegral_prod_swap (μ := (volume : Measure ℝ))
          (ν := (volume : Measure (Fin n → ℝ)))
          (Set.Icc (-Real.pi) Real.pi) (fourierCube n)
          (fun p : ℝ × (Fin n → ℝ) ↦ Real.cos (latticeInner x (e'.symm p)))
        rw [← hswap']
        exact setIntegral_prod (fun z : (Fin n → ℝ) × ℝ ↦
          Real.cos (latticeInner x (e'.symm z.swap))) hint.swap
      have hinner_zero : ∀ η : Fin n → ℝ,
          ∫ t in Set.Icc (-Real.pi) Real.pi,
            Real.cos (latticeInner x (e'.symm (t, η))) = 0 := by
        intro η
        have hdecomp : ∀ t : ℝ,
            latticeInner x (e'.symm (t, η)) =
              (∑ j : Fin n, (x (i.succAbove j) : ℝ) * η j) + (x i : ℝ) * t := by
          intro t
          change (∑ j : Fin (n + 1),
            (x j : ℝ) * (i.insertNth (α := fun _ ↦ ℝ) t η) j) = _
          rw [Fin.sum_univ_succAbove
            (fun j ↦ (x j : ℝ) * (i.insertNth (α := fun _ ↦ ℝ) t η) j) i]
          simp [add_comm]
        simp_rw [hdecomp]
        rw [← setIntegral_congr_set Ioc_ae_eq_Icc,
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
        exact intervalIntegral_cos_add_int_mul_eq_zero _ hi
      rw [cubeAvg, hswap]
      simp [hinner_zero]

end FubiniAndCos

/-! ### Trigonometric Distance-to-`2πℤ` Estimates -/

section TrigDistBounds

/-- Distance from a real angle `u` to the lattice `2πℤ`. -/
noncomputable def distToTwoPiZ (u : ℝ) : ℝ :=
  |u - 2 * Real.pi * (round (u / (2 * Real.pi)) : ℝ)|

/-- `distToTwoPiZ u` is nonnegative. -/
theorem distToTwoPiZ_nonneg (u : ℝ) : 0 ≤ distToTwoPiZ u :=
  abs_nonneg _

/-- On `[-π, π]`, the distance to `2πℤ` equals `|u|`. -/
theorem distToTwoPiZ_eq_abs_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (-Real.pi) Real.pi) :
    distToTwoPiZ u = |u| := by
  rw [distToTwoPiZ]
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have h1 : -(1 / 2 : ℝ) ≤ u / (2 * Real.pi) := by
    rw [le_div_iff₀ h2pi]
    linarith [hu.1]
  have hround_zero_or_one :
      round (u / (2 * Real.pi)) = 0 ∨
        (u = Real.pi ∧ round (u / (2 * Real.pi)) = 1) := by
    rcases lt_or_eq_of_le hu.2 with hlt | rfl
    · left
      rw [round_eq_zero_iff]
      refine ⟨h1, ?_⟩
      rw [div_lt_iff₀ h2pi]
      linarith
    · right
      refine ⟨rfl, ?_⟩
      have hhalf : Real.pi / (2 * Real.pi) = 2⁻¹ := by
        field_simp [Real.pi_pos.ne']
      rw [hhalf, round_two_inv]
  rcases hround_zero_or_one with hr | ⟨rfl, hr⟩
  · simp [hr]
  · rw [hr, Int.cast_one, mul_one, show Real.pi - 2 * Real.pi = -Real.pi by ring,
      abs_neg, abs_of_pos Real.pi_pos]

/-- Triangle-like subadditivity for `distToTwoPiZ`. -/
theorem distToTwoPiZ_add_le (u v : ℝ) :
    distToTwoPiZ (u + v) ≤ distToTwoPiZ u + distToTwoPiZ v := by
  let m : ℤ := round (u / (2 * Real.pi))
  let n : ℤ := round (v / (2 * Real.pi))
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hround :
      |(u + v) / (2 * Real.pi) - (round ((u + v) / (2 * Real.pi)) : ℝ)| ≤
        |(u + v) / (2 * Real.pi) - ((m + n : ℤ) : ℝ)| :=
    round_le ((u + v) / (2 * Real.pi)) (m + n)
  have hscaled := mul_le_mul_of_nonneg_left hround h2pi.le
  have h2pi_abs : |2 * Real.pi| = 2 * Real.pi := abs_of_pos h2pi
  have hscale_eq (a b : ℝ) :
      2 * Real.pi * |a / (2 * Real.pi) - b| = |a - 2 * Real.pi * b| := by
    rw [← h2pi_abs, ← abs_mul, h2pi_abs]
    congr 1
    field_simp [h2pi.ne']
  rw [hscale_eq, hscale_eq] at hscaled
  have hrhs :
      (u + v) - 2 * Real.pi * ((m + n : ℤ) : ℝ) =
        (u - 2 * Real.pi * (m : ℝ)) + (v - 2 * Real.pi * (n : ℝ)) := by
    push_cast
    ring
  rw [hrhs] at hscaled
  exact hscaled.trans (abs_add_le _ _)

/-- `distToTwoPiZ u = 0` if and only if `u` is an integer multiple of `2π`. -/
theorem distToTwoPiZ_eq_zero_iff (u : ℝ) :
    distToTwoPiZ u = 0 ↔ ∃ m : ℤ, u = 2 * Real.pi * m := by
  rw [distToTwoPiZ, abs_eq_zero, sub_eq_zero]
  constructor
  · intro h
    exact ⟨round (u / (2 * Real.pi)), h⟩
  · rintro ⟨m, rfl⟩
    have h2pi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
    have hdiv : 2 * Real.pi * (m : ℝ) / (2 * Real.pi) = (m : ℝ) := by
      field_simp [h2pi]
    rw [hdiv, round_intCast]

/-- Lower quadratic bound `2 / π ^ 2 * distToTwoPiZ u ^ 2 ≤ 1 - cos u` for all `u : ℝ`. -/
theorem one_sub_cos_ge_distToTwoPiZ_sq (u : ℝ) :
    (2 / Real.pi ^ 2) * distToTwoPiZ u ^ 2 ≤ 1 - Real.cos u := by
  let m : ℤ := round (u / (2 * Real.pi))
  let w : ℝ := u - 2 * Real.pi * (m : ℝ)
  have hw_le : |w| ≤ Real.pi := by
    have h := abs_sub_round (u / (2 * Real.pi))
    have hmul := mul_le_mul_of_nonneg_left h Real.two_pi_pos.le
    have h2pi_abs : |2 * Real.pi| = 2 * Real.pi := abs_of_pos Real.two_pi_pos
    have hscale : 2 * Real.pi * |u / (2 * Real.pi) - (m : ℝ)| = |w| := by
      rw [← h2pi_abs, ← abs_mul, h2pi_abs]
      congr 1
      dsimp [w]
      field_simp [Real.two_pi_pos.ne']
    rw [hscale] at hmul
    linarith [Real.pi_pos]
  have hcos_eq : Real.cos u = Real.cos w := by
    have hu_eq : u = w + (m : ℤ) * (2 * Real.pi) := by
      dsimp [w]
      ring
    rw [hu_eq, Real.cos_add_int_mul_two_pi]
  have hcos_bound := Real.cos_le_one_sub_mul_cos_sq hw_le
  rw [distToTwoPiZ, sq_abs]
  change 2 / Real.pi ^ 2 * w ^ 2 ≤ 1 - Real.cos u
  rw [hcos_eq]
  linarith

/-- Upper quadratic bound `1 - cos u ≤ u ^ 2 / 2` for all `u : ℝ`. -/
theorem one_sub_cos_le_half_sq (u : ℝ) : 1 - Real.cos u ≤ u ^ 2 / 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := u)]

end TrigDistBounds

/-! ### Dyadic Shell Integrability and Critical Divergence on `fourierCube d` -/

section DyadicShells

/-- Sup-norm (ℓ^∞ norm) of a vector in `Fin d → ℝ`, written using `‖θ‖`. -/
private def supCube (d : ℕ) (r : ℝ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-r) r)

private lemma mem_supCube_iff {d : ℕ} {r : ℝ} (hr : 0 ≤ r) {θ : Fin d → ℝ} :
    θ ∈ supCube d r ↔ ‖θ‖ ≤ r := by
  rw [supCube, Set.mem_univ_pi, pi_norm_le_iff_of_nonneg hr]
  refine forall_congr' fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_le, Set.mem_Icc]

private lemma measurableSet_supCube (d : ℕ) (r : ℝ) : MeasurableSet (supCube d r) :=
  MeasurableSet.univ_pi (fun _ ↦ measurableSet_Icc)

private lemma volume_supCube (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    MeasureTheory.volume (supCube d r) = ENNReal.ofReal ((2 * r) ^ d) := by
  rw [supCube, volume_pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]

/-- Dyadic `ℓ^∞` shell
`{θ : Fin d → ℝ | 2 ^ (-(k + 1 : ℤ)) * π < ‖θ‖ ∧ ‖θ‖ ≤ 2 ^ (-(k : ℤ)) * π}`. -/
private noncomputable def dyadicShell (d : ℕ) (k : ℕ) : Set (Fin d → ℝ) :=
  {θ : Fin d → ℝ | (2 : ℝ) ^ (-(k + 1 : ℤ)) * Real.pi < ‖θ‖ ∧ ‖θ‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) * Real.pi}

private lemma measurableSet_dyadicShell (d k : ℕ) : MeasurableSet (dyadicShell d k) := by
  have h1 : MeasurableSet {θ : Fin d → ℝ | (2 : ℝ) ^ (-(k + 1 : ℤ)) * Real.pi < ‖θ‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have h2 : MeasurableSet {θ : Fin d → ℝ | ‖θ‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) * Real.pi} :=
    measurableSet_le continuous_norm.measurable measurable_const
  exact h1.inter h2

private lemma dyadicShell_subset_fourierCube (d k : ℕ) :
    dyadicShell d k ⊆ fourierCube d := by
  intro θ hθ
  have hle : ‖θ‖ ≤ Real.pi := by
    have hpow : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    exact hθ.2.trans (mul_le_of_le_one_left Real.pi_pos.le hpow)
  rw [mem_fourierCube_iff]
  intro i
  rw [Set.mem_Icc, ← abs_le, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm θ i).trans hle

private lemma fourierCube_diff_zero_subset_iUnion_dyadicShell {d : ℕ} :
    fourierCube d \ {(0 : Fin d → ℝ)} ⊆ ⋃ k : ℕ, dyadicShell d k := by
  intro θ ⟨hcube, hne⟩
  have hnorm_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hne
  have hnorm_le_pi : ‖θ‖ ≤ Real.pi := by
    rw [pi_norm_le_iff_of_nonneg Real.pi_pos.le]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    exact mem_fourierCube_iff.mp hcube i
  have h_tendsto : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (-(k + 1 : ℤ)) * Real.pi) atTop (𝓝 0) := by
    have hinv : (fun k : ℕ ↦ (2 : ℝ) ^ (-(k + 1 : ℤ)) * Real.pi) =
        fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 1) * Real.pi := by
      funext k
      rw [show -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast, inv_pow]
    have hpow_lim : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    rw [hinv]
    simpa only [zero_mul] using hpow_lim.mul_const Real.pi
  have hex : ∃ k : ℕ, (2 : ℝ) ^ (-(k + 1 : ℤ)) * Real.pi < ‖θ‖ :=
    (h_tendsto.eventually (gt_mem_nhds hnorm_pos)).exists
  refine Set.mem_iUnion.mpr ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with hk0 | hkpos
  · rw [hk0]
    simpa using hnorm_le_pi
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
    have hnot := Nat.find_min hex (show m < Nat.find hex by omega)
    push Not at hnot
    rw [hm]
    simpa [Int.natCast_succ] using hnot

private lemma dyadicShell_eq_sdiff (d k : ℕ) :
    dyadicShell d k =
      supCube d ((2 : ℝ) ^ (-(k : ℤ)) * Real.pi) \
        supCube d ((2 : ℝ) ^ (-(k + 1 : ℤ)) * Real.pi) := by
  have hr1 : 0 ≤ (2 : ℝ) ^ (-(k : ℤ)) * Real.pi := by positivity
  have hr2 : 0 ≤ (2 : ℝ) ^ (-(k + 1 : ℤ)) * Real.pi := by positivity
  ext θ
  simp only [dyadicShell, Set.mem_ofPred_eq, Set.mem_sdiff, mem_supCube_iff hr1,
    mem_supCube_iff hr2, not_le]
  tauto

private lemma volume_dyadicShell (d k : ℕ) :
    MeasureTheory.volume (dyadicShell d k) =
      ENNReal.ofReal ((2 * Real.pi) ^ d * ((2 : ℝ) ^ (-(k * d : ℤ)) -
        (2 : ℝ) ^ (-((k + 1) * d : ℤ)))) := by
  have hr1 : 0 ≤ (2 : ℝ) ^ (-(k : ℤ)) * Real.pi := by positivity
  have hr2 : 0 ≤ (2 : ℝ) ^ (-(k + 1 : ℤ)) * Real.pi := by positivity
  have hsub : supCube d ((2 : ℝ) ^ (-(k + 1 : ℤ)) * Real.pi) ⊆
      supCube d ((2 : ℝ) ^ (-(k : ℤ)) * Real.pi) := by
    intro θ hθ
    rw [mem_supCube_iff hr2] at hθ
    rw [mem_supCube_iff hr1]
    refine hθ.trans ?_
    gcongr
    · norm_num
    · omega
  rw [dyadicShell_eq_sdiff, measure_sdiff hsub (measurableSet_supCube _ _).nullMeasurableSet
    (by rw [volume_supCube _ hr2]; exact ENNReal.ofReal_ne_top),
    volume_supCube _ hr1, volume_supCube _ hr2]
  have h1 : (2 * ((2 : ℝ) ^ (-(k : ℤ)) * Real.pi)) ^ d =
      (2 * Real.pi) ^ d * (2 : ℝ) ^ (-(k * d : ℤ)) := by
    rw [show 2 * ((2 : ℝ) ^ (-(k : ℤ)) * Real.pi) = (2 * Real.pi) * (2 : ℝ) ^ (-(k : ℤ)) by ring,
      mul_pow, ← zpow_natCast ((2 : ℝ) ^ (-(k : ℤ))) d, ← zpow_mul]
    ring_nf
  have h2 : (2 * ((2 : ℝ) ^ (-(k + 1 : ℤ)) * Real.pi)) ^ d =
      (2 * Real.pi) ^ d * (2 : ℝ) ^ (-((k + 1) * d : ℤ)) := by
    rw [show 2 * ((2 : ℝ) ^ (-(k + 1 : ℤ)) * Real.pi) =
        (2 * Real.pi) * (2 : ℝ) ^ (-(k + 1 : ℤ)) by ring,
      mul_pow, ← zpow_natCast ((2 : ℝ) ^ (-(k + 1 : ℤ))) d, ← zpow_mul]
    ring_nf
  have hle : (2 * ((2 : ℝ) ^ (-(k + 1 : ℤ)) * Real.pi)) ^ d ≤
      (2 * ((2 : ℝ) ^ (-(k : ℤ)) * Real.pi)) ^ d := by
    gcongr
    · norm_num
    · omega
  rw [← ENNReal.ofReal_sub _ (pow_nonneg (by positivity) d), h1, h2, mul_sub]

private lemma norm_sq_le_realNormSq {d : ℕ} (hd : 1 ≤ d) (θ : Fin d → ℝ) :
    ‖θ‖ ^ 2 ≤ realNormSq θ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i, _, hi⟩ := (Finset.univ : Finset (Fin d)).exists_mem_eq_sup
    Finset.univ_nonempty (fun j ↦ ‖θ j‖₊)
  have hnorm_eq : ‖θ‖ = |θ i| := by
    rw [Pi.norm_def, hi]
    exact Real.norm_eq_abs (θ i)
  rw [hnorm_eq, sq_abs, realNormSq]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (θ j)) (Finset.mem_univ i)

private lemma realNormSq_le_card_mul_norm_sq {d : ℕ} (θ : Fin d → ℝ) :
    realNormSq θ ≤ (d : ℝ) * ‖θ‖ ^ 2 := by
  rw [realNormSq]
  calc
    ∑ i : Fin d, θ i ^ 2 ≤ ∑ _i : Fin d, ‖θ‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← sq_abs (θ i), ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm θ i) 2
    _ = (d : ℝ) * ‖θ‖ ^ 2 := by simp [nsmul_eq_mul]

/-- Integrability of `(realNormSq θ) ^ (-(s / 2))` on `fourierCube d` whenever `0 < s < d`. -/
theorem integrableOn_realNormSq_rpow_fourierCube {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs₀ : 0 < s) (hsd : s < d) :
    IntegrableOn (fun θ ↦ realNormSq θ ^ (-(s / 2))) (fourierCube d) := by
  have hmeas_normSq : Measurable (fun θ : Fin d → ℝ ↦ realNormSq θ) :=
    continuous_finsetSum Finset.univ (fun i _ ↦ (continuous_apply i).pow 2) |>.measurable
  have hmeas_f : Measurable (fun θ : Fin d → ℝ ↦ realNormSq θ ^ (-(s / 2))) :=
    hmeas_normSq.pow_const _
  refine ⟨hmeas_f.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have h_vol_zero : MeasureTheory.volume {(0 : Fin d → ℝ)} = 0 := by
    have hsing : ({(0 : Fin d → ℝ)} : Set (Fin d → ℝ)) = supCube d 0 := by
      ext θ
      simp only [Set.mem_singleton_iff, mem_supCube_iff le_rfl, norm_le_zero_iff]
    rw [hsing, volume_supCube d le_rfl, mul_zero, zero_pow (by omega), ENNReal.ofReal_zero]
  have h_ae : fourierCube d =ᵐ[volume] fourierCube d \ {(0 : Fin d → ℝ)} := by
    symm
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · rw [show (fourierCube d \ {(0 : Fin d → ℝ)}) \ fourierCube d = ∅ by ext; simp,
        measure_empty]
    · have hsub : fourierCube d \ (fourierCube d \ {(0 : Fin d → ℝ)}) ⊆ {(0 : Fin d → ℝ)} := by
        intro x ⟨hx, hnot⟩
        by_contra hne
        exact hnot ⟨hx, hne⟩
      exact measure_mono_null hsub h_vol_zero
  have h_restrict_eq :
      ∫⁻ θ in fourierCube d, ‖realNormSq θ ^ (-(s / 2))‖ₑ ≤
        ∑' k : ℕ, ∫⁻ θ in dyadicShell d k, ‖realNormSq θ ^ (-(s / 2))‖ₑ := by
    calc
      ∫⁻ θ in fourierCube d, ‖realNormSq θ ^ (-(s / 2))‖ₑ
        = ∫⁻ θ in fourierCube d \ {(0 : Fin d → ℝ)}, ‖realNormSq θ ^ (-(s / 2))‖ₑ :=
          setLIntegral_congr h_ae
      _ ≤ ∫⁻ θ in ⋃ k : ℕ, dyadicShell d k, ‖realNormSq θ ^ (-(s / 2))‖ₑ :=
          lintegral_mono_set fourierCube_diff_zero_subset_iUnion_dyadicShell
      _ ≤ ∑' k : ℕ, ∫⁻ θ in dyadicShell d k, ‖realNormSq θ ^ (-(s / 2))‖ₑ :=
          lintegral_iUnion_le _ _
  have h_shell_le : ∀ k : ℕ,
      ∫⁻ θ in dyadicShell d k, ‖realNormSq θ ^ (-(s / 2))‖ₑ ≤
        ENNReal.ofReal ((2 * Real.pi) ^ d * Real.pi ^ (-s)) *
          ((2 : ℝ≥0∞) ^ (-(d - s : ℝ))) ^ k * ENNReal.ofReal ((2 : ℝ) ^ s) := by
    intro k
    have h_shell_bound : ∀ θ ∈ dyadicShell d k,
        ‖realNormSq θ ^ (-(s / 2))‖ₑ ≤
          ENNReal.ofReal (Real.pi ^ (-s) * (2 : ℝ) ^ (s * ((k + 1 : ℕ) : ℝ))) := by
      intro θ hθ
      have hr_pos : 0 < (2 : ℝ) ^ (-(k + 1 : ℤ)) * Real.pi := by positivity
      have h_lt : (2 : ℝ) ^ (-(k + 1 : ℤ)) * Real.pi < ‖θ‖ := hθ.1
      have h_sq_ge : ((2 : ℝ) ^ (-(k + 1 : ℤ)) * Real.pi) ^ 2 ≤ realNormSq θ :=
        (pow_le_pow_left₀ hr_pos.le h_lt.le 2).trans (norm_sq_le_realNormSq hd θ)
      have h_rpow_le : realNormSq θ ^ (-(s / 2)) ≤
          (((2 : ℝ) ^ (-(k + 1 : ℤ)) * Real.pi) ^ 2) ^ (-(s / 2)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h_sq_ge
          (neg_nonpos.mpr (half_pos hs₀).le)
      have h_simp : (((2 : ℝ) ^ (-(k + 1 : ℤ)) * Real.pi) ^ 2) ^ (-(s / 2)) =
          Real.pi ^ (-s) * (2 : ℝ) ^ (s * ((k + 1 : ℕ) : ℝ)) := by
        have h_exp : ((2 : ℕ) : ℝ) * -(s / 2) = -s := by push_cast; ring
        rw [← Real.rpow_natCast (((2 : ℝ) ^ (-(k + 1 : ℤ)) * Real.pi)) 2,
          ← Real.rpow_mul (by positivity), h_exp,
          Real.mul_rpow (by positivity) Real.pi_pos.le,
          ← Real.rpow_intCast 2 (-(k + 1 : ℤ)), ← Real.rpow_mul zero_le_two]
        push_cast
        ring_nf
      rw [h_simp] at h_rpow_le
      have h_nonneg : 0 ≤ realNormSq θ ^ (-(s / 2)) := Real.rpow_nonneg (realNormSq_nonneg θ) _
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg h_nonneg]
      exact ENNReal.ofReal_le_ofReal h_rpow_le
    calc
      ∫⁻ θ in dyadicShell d k, ‖realNormSq θ ^ (-(s / 2))‖ₑ
        ≤ ∫⁻ _θ in dyadicShell d k,
            ENNReal.ofReal (Real.pi ^ (-s) * (2 : ℝ) ^ (s * ((k + 1 : ℕ) : ℝ))) :=
          setLIntegral_mono' (measurableSet_dyadicShell d k) h_shell_bound
      _ = ENNReal.ofReal (Real.pi ^ (-s) * (2 : ℝ) ^ (s * ((k + 1 : ℕ) : ℝ))) *
            MeasureTheory.volume (dyadicShell d k) :=
          setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (Real.pi ^ (-s) * (2 : ℝ) ^ (s * ((k + 1 : ℕ) : ℝ))) *
            ENNReal.ofReal ((2 * Real.pi) ^ d * (2 : ℝ) ^ (-(k * d : ℤ))) := by
          gcongr
          rw [volume_dyadicShell]
          refine ENNReal.ofReal_le_ofReal ?_
          have hsub_nonneg : 0 ≤ (2 : ℝ) ^ (-((k + 1) * d : ℤ)) := by positivity
          nlinarith [pow_nonneg Real.two_pi_pos.le d]
      _ = ENNReal.ofReal ((2 * Real.pi) ^ d * Real.pi ^ (-s)) *
            ENNReal.ofReal (((2 : ℝ) ^ (-(d - s : ℝ))) ^ k) * ENNReal.ofReal ((2 : ℝ) ^ s) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow1 : (2 : ℝ) ^ (s * ((k + 1 : ℕ) : ℝ)) =
              (2 : ℝ) ^ (s * (k : ℝ)) * (2 : ℝ) ^ s := by
            push_cast
            rw [mul_add, mul_one, Real.rpow_add zero_lt_two]
          have hpow2 : (2 : ℝ) ^ (-(k * d : ℤ)) = (2 : ℝ) ^ (-((d : ℝ) * (k : ℝ))) := by
            rw [← Real.rpow_intCast 2 (-(k * d : ℤ))]
            congr 1
            push_cast
            ring
          have hpow3 : ((2 : ℝ) ^ (-(d - s : ℝ))) ^ k =
              (2 : ℝ) ^ (s * (k : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) * (k : ℝ))) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(d - s : ℝ))) k,
              ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
            congr 1
            ring
          rw [hpow1, hpow2, hpow3]
          ring
      _ = ENNReal.ofReal ((2 * Real.pi) ^ d * Real.pi ^ (-s)) *
            ((2 : ℝ≥0∞) ^ (-(d - s : ℝ))) ^ k * ENNReal.ofReal ((2 : ℝ) ^ s) := by
          rw [ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_rpow_of_pos zero_lt_two]
          simp
  refine h_restrict_eq.trans_lt ?_
  have hr_lt : (2 : ℝ≥0∞) ^ (-(d - s : ℝ)) < 1 := by
    have hr_real : (2 : ℝ) ^ (-(d - s : ℝ)) < 1 := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
    have h_base : (2 : ℝ≥0∞) ^ (-(d - s : ℝ)) = ENNReal.ofReal ((2 : ℝ) ^ (-(d - s : ℝ))) := by
      rw [← ENNReal.ofReal_rpow_of_pos zero_lt_two]
      simp
    rw [h_base]
    exact ENNReal.ofReal_lt_one.mpr hr_real
  have hsum_le :
      (∑' k : ℕ, ∫⁻ θ in dyadicShell d k, ‖realNormSq θ ^ (-(s / 2))‖ₑ) ≤
        ∑' k : ℕ, ENNReal.ofReal ((2 * Real.pi) ^ d * Real.pi ^ (-s)) *
          ((2 : ℝ≥0∞) ^ (-(d - s : ℝ))) ^ k * ENNReal.ofReal ((2 : ℝ) ^ s) :=
    tsum_le_tsum h_shell_le
  refine hsum_le.trans_lt ?_
  simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_) ENNReal.ofReal_lt_top
  rw [ENNReal.inv_lt_top, tsub_pos_iff_lt]
  exact hr_lt

/-- Critical and supercritical divergence of the regularized integral
`∫ θ in fourierCube d, (lam + C * (realNormSq θ) ^ (s / 2))⁻¹` as `lam → 0⁺` for `d ≤ s`. -/
theorem tendsto_integral_inv_add_realNormSq_rpow_atTop {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs₀ : 0 < s) (hds : (d : ℝ) ≤ s) {C : ℝ} (hC : 0 < C) :
    Tendsto (fun lam : ℝ ↦ ∫ θ in fourierCube d, (lam + C * realNormSq θ ^ (s / 2))⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  have h_shell_vol_pos : (0 : ℝ) < (2 * Real.pi) ^ d * (1 - (2 : ℝ) ^ (-(d : ℤ))) := by
    have h2 : (2 : ℝ) ^ (-(d : ℤ)) < 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by omega))
    exact mul_pos (pow_pos Real.two_pi_pos d) (sub_pos.mpr h2)
  let c0 : ℝ := ((2 * Real.pi) ^ d * (1 - (2 : ℝ) ^ (-(d : ℤ)))) /
    (2 * (C * (d : ℝ) ^ (s / 2) * Real.pi ^ s))
  have hc0_pos : 0 < c0 := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    exact div_pos h_shell_vol_pos (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (M / c0)
  let K : ℕ := N + 1
  let δ : ℝ := C * (d : ℝ) ^ (s / 2) * ((2 : ℝ) ^ (-(K : ℤ)) * Real.pi) ^ s
  have hδ_pos : 0 < δ := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hpi_pow : 0 < ((2 : ℝ) ^ (-(K : ℤ)) * Real.pi) ^ s := by positivity
    exact mul_pos (mul_pos hC (Real.rpow_pos_of_pos hd_pos _)) hpi_pow
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun {lam} hlam_dist hlam_mem ↦ ?_⟩
  have hlam_pos : 0 < lam := hlam_mem
  have hlam_le : lam ≤ δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hlam_pos] at hlam_dist
    exact hlam_dist.le
  have h_integrand_cont : ∀ θ : Fin d → ℝ,
      ContinuousAt (fun η : Fin d → ℝ ↦ (lam + C * realNormSq η ^ (s / 2))⁻¹) θ := by
    intro θ
    have hcont_rns : Continuous (fun η : Fin d → ℝ ↦ realNormSq η) :=
      continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).pow 2
    have hcont_pow : Continuous (fun η : Fin d → ℝ ↦ realNormSq η ^ (s / 2)) :=
      hcont_rns.rpow_const (fun η ↦ Or.inr (by positivity))
    have hne : lam + C * realNormSq θ ^ (s / 2) ≠ 0 := by
      have hnonneg : 0 ≤ C * realNormSq θ ^ (s / 2) :=
        mul_nonneg hC.le (Real.rpow_nonneg (realNormSq_nonneg θ) _)
      linarith
    exact ((continuous_const.add (continuous_const.mul hcont_pow)).continuousAt).inv₀ hne
  have h_int_cube :
      IntegrableOn (fun θ ↦ (lam + C * realNormSq θ ^ (s / 2))⁻¹) (fourierCube d) := by
    refine ContinuousOn.integrableOn_compact (isCompact_fourierCube d) ?_
    exact (continuous_iff_continuousAt.mpr h_integrand_cont).continuousOn
  let U : Set (Fin d → ℝ) := ⋃ k ∈ Finset.range K, dyadicShell d k
  have hU_sub : U ⊆ fourierCube d := by
    intro θ hθ
    rcases Set.mem_iUnion₂.mp hθ with ⟨k, _, hk⟩
    exact dyadicShell_subset_fourierCube d k hk
  have h_disj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) (dyadicShell d) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro θ hθ₁ hθ₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hk1 : k₁ + 1 ≤ k₂ := hlt
      have hle_exp : -(k₂ : ℤ) ≤ -(k₁ + 1 : ℤ) := by omega
      have hpow : (2 : ℝ) ^ (-(k₂ : ℤ)) ≤ (2 : ℝ) ^ (-(k₁ + 1 : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) hle_exp
      have h1 := hθ₁.1
      have h2 := hθ₂.2
      linarith [mul_le_mul_of_nonneg_right hpow Real.pi_pos.le]
    · have hk2 : k₂ + 1 ≤ k₁ := hlt
      have hle_exp : -(k₁ : ℤ) ≤ -(k₂ + 1 : ℤ) := by omega
      have hpow : (2 : ℝ) ^ (-(k₁ : ℤ)) ≤ (2 : ℝ) ^ (-(k₂ + 1 : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) hle_exp
      have h1 := hθ₂.1
      have h2 := hθ₁.2
      linarith [mul_le_mul_of_nonneg_right hpow Real.pi_pos.le]
  have h_cube_ge_U :
      ∫ θ in U, (lam + C * realNormSq θ ^ (s / 2))⁻¹ ≤
        ∫ θ in fourierCube d, (lam + C * realNormSq θ ^ (s / 2))⁻¹ := by
    refine setIntegral_mono_set h_int_cube ?_ hU_sub.eventuallySubset
    refine (ae_restrict_iff' (measurableSet_fourierCube d)).mpr
      (Filter.Eventually.of_forall fun θ _ ↦ ?_)
    have hnonneg : 0 ≤ lam + C * realNormSq θ ^ (s / 2) :=
      add_nonneg hlam_pos.le (mul_nonneg hC.le (Real.rpow_nonneg (realNormSq_nonneg θ) _))
    exact inv_nonneg.mpr hnonneg
  have h_sum_eq :
      ∫ θ in U, (lam + C * realNormSq θ ^ (s / 2))⁻¹ =
        ∑ k ∈ Finset.range K,
          ∫ θ in dyadicShell d k, (lam + C * realNormSq θ ^ (s / 2))⁻¹ :=
    integral_biUnion_finset (Finset.range K)
      (fun k _ ↦ measurableSet_dyadicShell d k) h_disj
      (fun k _ ↦ h_int_cube.mono_set (dyadicShell_subset_fourierCube d k))
  have h_shell_lower : ∀ k ∈ Finset.range K,
      c0 ≤ ∫ θ in dyadicShell d k, (lam + C * realNormSq θ ^ (s / 2))⁻¹ := by
    intro k hk
    have hk_lt : k < K := Finset.mem_range.mp hk
    have h_int_shell : IntegrableOn
        (fun θ ↦ (lam + C * realNormSq θ ^ (s / 2))⁻¹) (dyadicShell d k) :=
      h_int_cube.mono_set (dyadicShell_subset_fourierCube d k)
    have h_denom_le : ∀ θ ∈ dyadicShell d k,
        lam + C * realNormSq θ ^ (s / 2) ≤
          2 * (C * (d : ℝ) ^ (s / 2) * ((2 : ℝ) ^ (-(k : ℤ)) * Real.pi) ^ s) := by
      intro θ hθ
      have h_rns : realNormSq θ ≤ (d : ℝ) * ((2 : ℝ) ^ (-(k : ℤ)) * Real.pi) ^ 2 :=
        (realNormSq_le_card_mul_norm_sq θ).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hθ.2 2)
            (Nat.cast_nonneg d))
      have h_pow_rns : realNormSq θ ^ (s / 2) ≤
          ((d : ℝ) * ((2 : ℝ) ^ (-(k : ℤ)) * Real.pi) ^ 2) ^ (s / 2) :=
        Real.rpow_le_rpow (realNormSq_nonneg θ) h_rns (by positivity)
      have h_eq : ((d : ℝ) * ((2 : ℝ) ^ (-(k : ℤ)) * Real.pi) ^ 2) ^ (s / 2) =
          (d : ℝ) ^ (s / 2) * ((2 : ℝ) ^ (-(k : ℤ)) * Real.pi) ^ s := by
        rw [Real.mul_rpow (Nat.cast_nonneg d) (sq_nonneg _),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-(k : ℤ)) * Real.pi) 2,
          ← Real.rpow_mul (by positivity)]
        congr 2
        push_cast
        ring
      rw [h_eq] at h_pow_rns
      have h_lam_le : lam ≤ C * (d : ℝ) ^ (s / 2) * ((2 : ℝ) ^ (-(k : ℤ)) * Real.pi) ^ s := by
        have h_base_le : (2 : ℝ) ^ (-(K : ℤ)) * Real.pi ≤ (2 : ℝ) ^ (-(k : ℤ)) * Real.pi :=
          mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega))
            Real.pi_pos.le
        have h_pow_le : ((2 : ℝ) ^ (-(K : ℤ)) * Real.pi) ^ s ≤
            ((2 : ℝ) ^ (-(k : ℤ)) * Real.pi) ^ s :=
          Real.rpow_le_rpow (by positivity) h_base_le hs₀.le
        have hd_pos : 0 ≤ C * (d : ℝ) ^ (s / 2) := by positivity
        exact hlam_le.trans (mul_le_mul_of_nonneg_left h_pow_le hd_pos)
      have h_C_le : C * realNormSq θ ^ (s / 2) ≤
          C * (d : ℝ) ^ (s / 2) * ((2 : ℝ) ^ (-(k : ℤ)) * Real.pi) ^ s := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h_pow_rns hC.le
      linarith
    have h_inv_ge : ∀ θ ∈ dyadicShell d k,
        (2 * (C * (d : ℝ) ^ (s / 2) * ((2 : ℝ) ^ (-(k : ℤ)) * Real.pi) ^ s))⁻¹ ≤
          (lam + C * realNormSq θ ^ (s / 2))⁻¹ := by
      intro θ hθ
      have h_pos : 0 < lam + C * realNormSq θ ^ (s / 2) :=
        add_pos_of_pos_of_nonneg hlam_pos
          (mul_nonneg hC.le (Real.rpow_nonneg (realNormSq_nonneg θ) _))
      exact inv_anti₀ h_pos (h_denom_le θ hθ)
    have h_const_int :
        IntegrableOn (fun _ : Fin d → ℝ ↦
          (2 * (C * (d : ℝ) ^ (s / 2) * ((2 : ℝ) ^ (-(k : ℤ)) * Real.pi) ^ s))⁻¹)
          (dyadicShell d k) := by
      refine integrableOn_const (hs := ?_)
      have h_lt := (measure_mono (dyadicShell_subset_fourierCube d k)).trans_lt
        (by rw [volume_fourierCube]; exact ENNReal.ofReal_lt_top)
      exact h_lt.ne
    have h_shell_mono :=
      setIntegral_mono_on h_const_int h_int_shell (measurableSet_dyadicShell d k) h_inv_ge
    have h_const_val :
        ∫ _ in dyadicShell d k,
          (2 * (C * (d : ℝ) ^ (s / 2) * ((2 : ℝ) ^ (-(k : ℤ)) * Real.pi) ^ s))⁻¹ =
          ((2 * Real.pi) ^ d * ((2 : ℝ) ^ (-(k * d : ℤ)) -
            (2 : ℝ) ^ (-((k + 1) * d : ℤ)))) /
            (2 * (C * (d : ℝ) ^ (s / 2) * ((2 : ℝ) ^ (-(k : ℤ)) * Real.pi) ^ s)) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_dyadicShell,
        ENNReal.toReal_ofReal (by
          refine mul_nonneg (pow_nonneg Real.two_pi_pos.le d) ?_
          have : (2 : ℝ) ^ (-((k + 1) * d : ℤ)) ≤ (2 : ℝ) ^ (-(k * d : ℤ)) := by
            gcongr
            · norm_num
            · omega
          linarith)]
      ring
    rw [h_const_val] at h_shell_mono
    have h_factor_ge : c0 ≤
        ((2 * Real.pi) ^ d * ((2 : ℝ) ^ (-(k * d : ℤ)) -
          (2 : ℝ) ^ (-((k + 1) * d : ℤ)))) /
          (2 * (C * (d : ℝ) ^ (s / 2) * ((2 : ℝ) ^ (-(k : ℤ)) * Real.pi) ^ s)) := by
      have h_vol_factor :
          (2 : ℝ) ^ (-(k * d : ℤ)) - (2 : ℝ) ^ (-((k + 1) * d : ℤ)) =
            (2 : ℝ) ^ (-(k * d : ℤ)) * (1 - (2 : ℝ) ^ (-(d : ℤ))) := by
        have h_add : -((k + 1) * d : ℤ) = -(k * d : ℤ) + -(d : ℤ) := by ring
        rw [h_add, zpow_add₀ two_ne_zero]
        ring
      have h_denom_factor :
          ((2 : ℝ) ^ (-(k : ℤ)) * Real.pi) ^ s =
            (2 : ℝ) ^ (-s * (k : ℝ)) * Real.pi ^ s := by
        rw [Real.mul_rpow (by positivity) Real.pi_pos.le,
          ← Real.rpow_intCast 2 (-(k : ℤ)), ← Real.rpow_mul zero_le_two]
        congr 2
        push_cast
        ring
      have h_2kd : (2 : ℝ) ^ (-(k * d : ℤ)) = (2 : ℝ) ^ (-(d : ℝ) * (k : ℝ)) := by
        rw [← Real.rpow_intCast 2 (-(k * d : ℤ))]
        congr 1
        push_cast
        ring
      have h_ratio : (2 : ℝ) ^ (-(d : ℝ) * (k : ℝ)) / (2 : ℝ) ^ (-s * (k : ℝ)) =
          (2 : ℝ) ^ ((s - d : ℝ) * (k : ℝ)) := by
        rw [← Real.rpow_sub zero_lt_two]
        congr 1
        ring
      have h_ratio_ge : 1 ≤ (2 : ℝ) ^ ((s - d : ℝ) * (k : ℝ)) :=
        Real.one_le_rpow one_le_two (mul_nonneg (sub_nonneg.mpr hds) (Nat.cast_nonneg k))
      rw [h_vol_factor, h_denom_factor, h_2kd]
      have h_eq_lhs :
          ((2 * Real.pi) ^ d * ((2 : ℝ) ^ (-(d : ℝ) * (k : ℝ)) * (1 - (2 : ℝ) ^ (-(d : ℤ))))) /
            (2 * (C * (d : ℝ) ^ (s / 2) * ((2 : ℝ) ^ (-s * (k : ℝ)) * Real.pi ^ s))) =
          c0 * ((2 : ℝ) ^ (-(d : ℝ) * (k : ℝ)) / (2 : ℝ) ^ (-s * (k : ℝ))) := by
        dsimp [c0]
        ring
      rw [h_eq_lhs, h_ratio]
      exact le_mul_of_one_le_right hc0_pos.le h_ratio_ge
    exact h_factor_ge.trans h_shell_mono
  have h_sum_lower : (K : ℝ) * c0 ≤
      ∑ k ∈ Finset.range K,
        ∫ θ in dyadicShell d k, (lam + C * realNormSq θ ^ (s / 2))⁻¹ := by
    calc
      (K : ℝ) * c0 = ∑ _k ∈ Finset.range K, c0 := by simp [nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range K,
            ∫ θ in dyadicShell d k, (lam + C * realNormSq θ ^ (s / 2))⁻¹ :=
          Finset.sum_le_sum h_shell_lower
  have h_M_le : M ≤ (K : ℝ) * c0 := by
    have hK_gt : M / c0 < (K : ℝ) := by
      have hN1 : (N : ℝ) < (K : ℝ) := by
        dsimp [K]
        exact_mod_cast Nat.lt_succ_self N
      exact hN.trans hN1
    exact (div_lt_iff₀ hc0_pos).mp hK_gt |>.le
  exact h_M_le.trans (h_sum_lower.trans (h_sum_eq.symm ▸ h_cube_ge_U))

end DyadicShells

end Papers.arxiv_2610_27129
