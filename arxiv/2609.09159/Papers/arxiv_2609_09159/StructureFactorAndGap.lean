module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Loftus, "Spectral origin of the
   topological gap exponent d + η: mechanism, kernel, decomposition, and scope",
   arXiv:2609.09159 (v1), https://arxiv.org/abs/2609.09159. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.TotalPersistence
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Papers.arxiv_2609_09159.SpectralScaling
public import Papers.arxiv_2609_09159.StatisticalAnalysis

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Connected Structure Factor, Discrete Parseval Identity, and Topological Gap

Formalizes the lattice discrete Fourier transform, connected structure factor
$S_{\mathrm{conn}}(k)$, spectral integral $I(\alpha)$, shape factor $I_{\mathrm{shape}}$,
discrete Parseval identity $I_0 = \sum_x (\delta\rho(x))^2$, majority-spin point clouds for Ising
configurations with $\bar{\rho} = (1 + |m|)/2$ and $I_0 = \frac{L^d}{4}(1 - m^2)$, and the
persistent-homology topological gap
$\Delta = \mathrm{TP}_{H_1}^{\mathrm{real}} - \mathrm{TP}_{H_1}^{\mathrm{shuf}}$
built from `AbstractSimplicialComplex.alphaTotalPersistence`.

## Main declarations

* `latticeRoot`, `latticeChar`, `isPrimitive_latticeChar`, `sum_fourierMode`: primitive
  $L$-th root of unity additive character on `ZMod L` and $d$-dimensional discrete Fourier
  orthogonality on `Fin d → ZMod L`.
* `latticeMeanDensity`, `centeredDensity`, `latticeDFT`, `connectedStructureFactor`,
  `spectralIntegral`, `shapeFactor`: connected per-site structure factor
  $S_{\mathrm{conn}}(\rho, k) = \|\widehat{\delta\rho}(k)\|^2 / L^d$, spectral integral
  $I(\rho, \alpha) = \sum_{k \neq 0} S_{\mathrm{conn}}(\rho, k) |k|^\alpha$, and shape factor
  $I_{\mathrm{shape}}(\rho, \eta) = I(\rho, -2\eta) / I(\rho, 0)$.
* `parseval_latticeDFT`, `spectralIntegral_zero_eq_parseval`,
  `spectralIntegral_eq_mul_shapeFactor`, `spectralIntegral_zero_eq_of_isZeroOne`: discrete Parseval
  identity $I_0(\rho) = \sum_x (\delta\rho(x))^2 = L^d \bar{\rho}(1 - \bar{\rho})$ for binary
  indicator fields and multiplicative decomposition $I(-2\eta) = I_0 \cdot I_{\mathrm{shape}}$.
* `isingTotalMagnetization`, `isingMagnetization`, `isingMajoritySpin`,
  `isingMajorityIndicator`, `latticeMeanDensity_isingMajorityIndicator`,
  `spectralIntegral_zero_isingMajorityIndicator`, `quadMagnetizationSpan`,
  `linearMagnetizationSpan`, `partialRSquared_isingMajority_quad_magnetization_eq_zero`,
  `olsResidual_isingMajority_linear_magnetization_ne_zero`,
  `pearsonCorr_isingMagnetizationSq_spectralIntegral_zero`: exact Ising majority-spin fraction
  $\bar{\rho} = (1 + |m|)/2$, Parseval amplitude $I_0 = \frac{L^d}{4}(1 - m^2)$, vanishing
  quadratic-$|M|$ partial $R^2$, nonzero linear-$|M|$ curvature residual, and Pearson $r = -1$.
* `latticeSitePoint`, `latticePointSet`, `isingMajoritySites`, `isingMajorityCloud`,
  `shuffledNullAlphaTP`, `shuffledNullVRTP`, `topologicalGap`, `isingTopologicalGap`,
  `topologicalGap_eq_zero_of_card_le_two`, `isingTopologicalGap_eq_zero_of_card_le_two`,
  `alphaTotalPersistence_isingMajorityCloud_allTrue_two_two`,
  `vietorisRipsTotalPersistence_isingMajorityCloud_allTrue_two_two_eq_two_mul_alpha`: majority-spin
  point clouds in `EuclideanSpace ℝ (Fin d)`, density-matched shuffled null, topological gap
  $\Delta$, small-cloud vanishing, and unit-square Alpha/Vietoris–Rips filtration comparison.

## Source correspondence

Formalizes Sections 1, 2,
3.3, 5, 6.2 (`Filtration robustness`),
and 7.3 of Matthew Loftus, "Spectral origin of the topological gap
exponent $d + \eta$: mechanism, kernel, decomposition, and scope", `arXiv:2609.09159v1`
(`spectral_integral_mechanism.tex`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_09159

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Periodic Lattice Additive Characters and Discrete Fourier Orthogonality -/

section LatticeFourier

/-- Principal $L$-th root of unity $\zeta_L = \exp(2\pi i / L) \in \mathbb{C}$. -/
noncomputable def latticeRoot (L : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (L : ℂ))

/-- Definitional unfolding of `latticeRoot`. -/
theorem latticeRoot_def (L : ℕ) :
    latticeRoot L = Complex.exp (2 * Real.pi * Complex.I / (L : ℂ)) :=
  rfl

/-- For `L ≥ 1` (`[NeZero L]`), `(latticeRoot L) ^ L = 1`. -/
theorem latticeRoot_pow_card (L : ℕ) [NeZero L] : latticeRoot L ^ L = 1 := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [latticeRoot_def, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hL, Complex.exp_two_pi_mul_I]

/-- Canonical primitive additive character $\psi_L : \mathrm{ZMod}\, L \to \mathbb{C}$ sending
$a \mapsto \exp(2\pi i a / L)$. -/
noncomputable def latticeChar (L : ℕ) [NeZero L] : AddChar (ZMod L) ℂ :=
  AddChar.zmodChar L (latticeRoot_pow_card L)

/-- Definitional unfolding of `latticeChar`. -/
theorem latticeChar_def (L : ℕ) [NeZero L] :
    latticeChar L = AddChar.zmodChar L (latticeRoot_pow_card L) :=
  rfl

/-- Explicit exponential formula for `latticeChar L a`. -/
theorem latticeChar_apply (L : ℕ) [NeZero L] (a : ZMod L) :
    latticeChar L a = Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (L : ℂ)) := by
  rw [latticeChar_def, AddChar.zmodChar_apply, latticeRoot_def, ← Complex.exp_nat_mul]
  congr 1; ring

/-- The additive character `latticeChar L` has unit complex norm on every residue class. -/
theorem norm_latticeChar (L : ℕ) [NeZero L] (a : ZMod L) : ‖latticeChar L a‖ = 1 := by
  rw [latticeChar_apply,
    show 2 * Real.pi * Complex.I * (a.val : ℂ) / (L : ℂ) =
      ((2 * Real.pi * (a.val : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Complex conjugation inverts the argument of `latticeChar L`. -/
theorem star_latticeChar (L : ℕ) [NeZero L] (a : ZMod L) :
    starRingEnd ℂ (latticeChar L a) = latticeChar L (-a) := by
  rw [← Complex.inv_eq_conj (norm_latticeChar L a)]
  exact inv_eq_of_mul_eq_one_right
    (by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one])

/-- `latticeChar L` is a primitive additive character on `ZMod L`. -/
theorem isPrimitive_latticeChar (L : ℕ) [NeZero L] : (latticeChar L).IsPrimitive := by
  refine AddChar.zmod_char_primitive_of_eq_one_only_at_zero L (latticeChar L) fun a ha ↦ ?_
  rw [latticeChar_apply, Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (NeZero.ne L)] at ha
  exact (ZMod.val_eq_zero a).mp (Nat.eq_zero_of_dvd_of_lt ha (ZMod.val_lt a))

private lemma latticeChar_sum_finset {L : ℕ} [NeZero L] {ι : Type*}
    (s : Finset ι) (f : ι → ZMod L) :
    latticeChar L (∑ i ∈ s, f i) = ∏ i ∈ s, latticeChar L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert a s ha ih =>
    simp [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- $d$-dimensional discrete Fourier orthogonality on `Fin d → ZMod L`:
$\sum_{x} \exp(2\pi i (k \cdot x)/L) = L^d$ if $k = 0$ and $0$ otherwise. -/
theorem sum_fourierMode (d L : ℕ) [NeZero L] (k : Fin d → ZMod L) :
    (∑ x : Fin d → ZMod L, latticeChar L (∑ i : Fin d, k i * x i)) =
      if k = 0 then (L : ℂ) ^ d else 0 := by
  have hprod :
      (∑ x : Fin d → ZMod L, latticeChar L (∑ i : Fin d, k i * x i)) =
        ∏ i : Fin d, ∑ y : ZMod L, latticeChar L (y * k i) := by
    simp_rw [latticeChar_sum_finset]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    rw [mul_comm]
  rw [hprod]
  simp_rw [AddChar.sum_mulShift _ (isPrimitive_latticeChar L), ZMod.card]
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hk
    have hi₀' : k i₀ ≠ 0 := hi₀
    exact Finset.prod_eq_zero (Finset.mem_univ i₀)
      (by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi₀'), Nat.cast_zero])

end LatticeFourier

/-! ### 2. Connected Structure Factor, Spectral Integral, and Discrete Parseval Identity -/

section StructureFactorAndParseval

/-- Spatial average $\bar{\rho} = L^{-d} \sum_x \rho(x)$ of a lattice scalar field on
`Fin d → ZMod L`. -/
noncomputable def latticeMeanDensity {d L : ℕ} [NeZero L] (ρ : (Fin d → ZMod L) → ℝ) : ℝ :=
  (∑ x : Fin d → ZMod L, ρ x) / (L : ℝ) ^ d

/-- Definitional unfolding of `latticeMeanDensity`. -/
theorem latticeMeanDensity_def {d L : ℕ} [NeZero L] (ρ : (Fin d → ZMod L) → ℝ) :
    latticeMeanDensity ρ = (∑ x : Fin d → ZMod L, ρ x) / (L : ℝ) ^ d :=
  rfl

/-- Centered density fluctuation $\delta\rho(x) = \rho(x) - \bar{\rho}$. -/
noncomputable def centeredDensity {d L : ℕ} [NeZero L] (ρ : (Fin d → ZMod L) → ℝ)
    (x : Fin d → ZMod L) : ℝ :=
  ρ x - latticeMeanDensity ρ

/-- Definitional unfolding of `centeredDensity`. -/
theorem centeredDensity_def {d L : ℕ} [NeZero L] (ρ : (Fin d → ZMod L) → ℝ)
    (x : Fin d → ZMod L) :
    centeredDensity ρ x = ρ x - latticeMeanDensity ρ :=
  rfl

/-- The centered density fluctuation sums to zero over the periodic box (`[NeZero L]`). -/
theorem sum_centeredDensity_eq_zero {d L : ℕ} [NeZero L] (ρ : (Fin d → ZMod L) → ℝ) :
    (∑ x : Fin d → ZMod L, centeredDensity ρ x) = 0 := by
  have hL : (L : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne L))
  simp only [centeredDensity_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul, Nat.cast_pow,
    latticeMeanDensity_def]
  rw [mul_div_cancel₀ _ hL, sub_self]

/-- Discrete Fourier transform $\widehat{f}(k) = \sum_x f(x) \exp(-2\pi i (k \cdot x)/L)$ on
`Fin d → ZMod L`. -/
noncomputable def latticeDFT {d L : ℕ} [NeZero L] (f : (Fin d → ZMod L) → ℝ)
    (k : Fin d → ZMod L) : ℂ :=
  ∑ x : Fin d → ZMod L, (f x : ℂ) * latticeChar L (-(∑ i : Fin d, k i * x i))

/-- Definitional unfolding of `latticeDFT`. -/
theorem latticeDFT_def {d L : ℕ} [NeZero L] (f : (Fin d → ZMod L) → ℝ)
    (k : Fin d → ZMod L) :
    latticeDFT f k =
      ∑ x : Fin d → ZMod L, (f x : ℂ) * latticeChar L (-(∑ i : Fin d, k i * x i)) :=
  rfl

/-- The $k = 0$ mode of `latticeDFT (centeredDensity ρ)` vanishes identically. -/
theorem latticeDFT_centeredDensity_zero {d L : ℕ} [NeZero L] (ρ : (Fin d → ZMod L) → ℝ) :
    latticeDFT (centeredDensity ρ) 0 = 0 := by
  simp only [latticeDFT_def, Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero,
    AddChar.map_zero_eq_one, mul_one]
  exact_mod_cast sum_centeredDensity_eq_zero ρ

/-- Discrete Parseval / Plancherel identity for `latticeDFT`:
$\sum_k \|\widehat{f}(k)\|^2 = L^d \sum_x f(x)^2$. -/
theorem parseval_latticeDFT {d L : ℕ} [NeZero L] (f : (Fin d → ZMod L) → ℝ) :
    (∑ k : Fin d → ZMod L, ‖latticeDFT f k‖ ^ 2) =
      (L : ℝ) ^ d * ∑ x : Fin d → ZMod L, f x ^ 2 := by
  have hsum_c :
      (∑ k : Fin d → ZMod L, latticeDFT f k * starRingEnd ℂ (latticeDFT f k)) =
        (L : ℂ) ^ d * ∑ x : Fin d → ZMod L, (f x : ℂ) ^ 2 := by
    have hexpand :
        ∀ k : Fin d → ZMod L,
          latticeDFT f k * starRingEnd ℂ (latticeDFT f k) =
            ∑ x : Fin d → ZMod L, ∑ y : Fin d → ZMod L,
              ((f x : ℂ) * (f y : ℂ)) *
                latticeChar L (∑ i : Fin d, k i * (y i - x i)) := by
      intro k
      simp only [latticeDFT_def, map_sum, map_mul, Complex.conj_ofReal, star_latticeChar, neg_neg]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have harg : -(∑ i : Fin d, k i * x i) + (∑ i : Fin d, k i * y i) =
          ∑ i : Fin d, k i * (y i - x i) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        ring
      calc
        (f x : ℂ) * latticeChar L (-(∑ i : Fin d, k i * x i)) *
            ((f y : ℂ) * latticeChar L (∑ i : Fin d, k i * y i))
          = ((f x : ℂ) * (f y : ℂ)) *
              (latticeChar L (-(∑ i : Fin d, k i * x i)) *
                latticeChar L (∑ i : Fin d, k i * y i)) := by ring
        _ = ((f x : ℂ) * (f y : ℂ)) *
              latticeChar L (-(∑ i : Fin d, k i * x i) + ∑ i : Fin d, k i * y i) := by
              rw [← AddChar.map_add_eq_mul]
        _ = ((f x : ℂ) * (f y : ℂ)) *
              latticeChar L (∑ i : Fin d, k i * (y i - x i)) := by rw [harg]
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hswap :
        (∑ x : Fin d → ZMod L, ∑ k : Fin d → ZMod L, ∑ y : Fin d → ZMod L,
            ((f x : ℂ) * (f y : ℂ)) * latticeChar L (∑ i : Fin d, k i * (y i - x i))) =
          ∑ x : Fin d → ZMod L, ∑ y : Fin d → ZMod L,
            ((f x : ℂ) * (f y : ℂ)) *
              (∑ k : Fin d → ZMod L, latticeChar L (∑ i : Fin d, k i * (y i - x i))) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.mul_sum]
    rw [hswap]
    have hdiag :
        ∀ x : Fin d → ZMod L,
          (∑ y : Fin d → ZMod L,
              ((f x : ℂ) * (f y : ℂ)) *
                (∑ k : Fin d → ZMod L, latticeChar L (∑ i : Fin d, k i * (y i - x i)))) =
            (L : ℂ) ^ d * (f x : ℂ) ^ 2 := by
      intro x
      have hsum_k :
          ∀ y : Fin d → ZMod L,
            (∑ k : Fin d → ZMod L, latticeChar L (∑ i : Fin d, k i * (y i - x i))) =
              if y - x = 0 then (L : ℂ) ^ d else 0 := by
        intro y
        simpa [mul_comm] using sum_fourierMode d L (y - x)
      simp_rw [hsum_k]
      rw [Finset.sum_eq_single x]
      · simp [sub_self, sq, mul_comm]
      · intro y _ hyx
        have hsub : y - x ≠ 0 := sub_ne_zero.mpr hyx
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsub), mul_zero]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    simp_rw [hdiag, ← Finset.mul_sum]
  have hre := congrArg Complex.re hsum_c
  have hlhs :
      (∑ k : Fin d → ZMod L, latticeDFT f k * starRingEnd ℂ (latticeDFT f k)).re =
        ∑ k : Fin d → ZMod L, ‖latticeDFT f k‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact_mod_cast congrArg Complex.re (RCLike.mul_conj (latticeDFT f k))
  have hrhs :
      ((L : ℂ) ^ d * ∑ x : Fin d → ZMod L, (f x : ℂ) ^ 2).re =
        (L : ℝ) ^ d * ∑ x : Fin d → ZMod L, f x ^ 2 := by
    have hcast :
        ((L : ℂ) ^ d * ∑ x : Fin d → ZMod L, (f x : ℂ) ^ 2) =
          (((L : ℝ) ^ d * ∑ x : Fin d → ZMod L, f x ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  linarith

/-- Per-site connected structure factor
$S_{\mathrm{conn}}(\rho, k) = \|\widehat{\delta\rho}(k)\|^2 / L^d$ (Section 2). -/
noncomputable def connectedStructureFactor {d L : ℕ} [NeZero L]
    (ρ : (Fin d → ZMod L) → ℝ) (k : Fin d → ZMod L) : ℝ :=
  ‖latticeDFT (centeredDensity ρ) k‖ ^ 2 / (L : ℝ) ^ d

/-- Definitional unfolding of `connectedStructureFactor`. -/
theorem connectedStructureFactor_def {d L : ℕ} [NeZero L]
    (ρ : (Fin d → ZMod L) → ℝ) (k : Fin d → ZMod L) :
    connectedStructureFactor ρ k =
      ‖latticeDFT (centeredDensity ρ) k‖ ^ 2 / (L : ℝ) ^ d :=
  rfl

/-- The connected structure factor is nonnegative at every wavevector mode. -/
theorem connectedStructureFactor_nonneg {d L : ℕ} [NeZero L]
    (ρ : (Fin d → ZMod L) → ℝ) (k : Fin d → ZMod L) :
    0 ≤ connectedStructureFactor ρ k := by
  rw [connectedStructureFactor_def]
  positivity

/-- The connected structure factor vanishes at the zero wavevector $k = 0$. -/
@[simp, grind =]
theorem connectedStructureFactor_zero {d L : ℕ} [NeZero L] (ρ : (Fin d → ZMod L) → ℝ) :
    connectedStructureFactor ρ 0 = 0 := by
  rw [connectedStructureFactor_def, latticeDFT_centeredDensity_zero, norm_zero, sq, zero_mul,
    zero_div]

/-- Spectral integral $I(\rho, \alpha) = \sum_{k \neq 0} S_{\mathrm{conn}}(\rho, k)\, |k|^\alpha$
(Section 2 and Eq. (3)). -/
noncomputable def spectralIntegral {d L : ℕ} [NeZero L]
    (ρ : (Fin d → ZMod L) → ℝ) (α : ℝ) : ℝ :=
  ∑ k ∈ Finset.univ.erase (0 : Fin d → ZMod L),
    connectedStructureFactor ρ k * (wavevecNorm k) ^ α

/-- Definitional unfolding of `spectralIntegral`. -/
theorem spectralIntegral_def {d L : ℕ} [NeZero L]
    (ρ : (Fin d → ZMod L) → ℝ) (α : ℝ) :
    spectralIntegral ρ α =
      ∑ k ∈ Finset.univ.erase (0 : Fin d → ZMod L),
        connectedStructureFactor ρ k * (wavevecNorm k) ^ α :=
  rfl

/-- The spectral integral $I(\rho, \alpha)$ is nonnegative for every exponent
$\alpha \in \mathbb{R}$. -/
theorem spectralIntegral_nonneg {d L : ℕ} [NeZero L]
    (ρ : (Fin d → ZMod L) → ℝ) (α : ℝ) :
    0 ≤ spectralIntegral ρ α := by
  rw [spectralIntegral_def]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (connectedStructureFactor_nonneg ρ k)
      (Real.rpow_nonneg (by rw [wavevecNorm_def]; positivity) α)

/-- Spectral shape factor $I_{\mathrm{shape}}(\rho, \eta) = I(\rho, -2\eta) / I(\rho, 0)$
(Section 3.3, Eq. (8)). -/
noncomputable def shapeFactor {d L : ℕ} [NeZero L]
    (ρ : (Fin d → ZMod L) → ℝ) (η : ℝ) : ℝ :=
  spectralIntegral ρ (-2 * η) / spectralIntegral ρ 0

/-- Definitional unfolding of `shapeFactor`. -/
theorem shapeFactor_def {d L : ℕ} [NeZero L]
    (ρ : (Fin d → ZMod L) → ℝ) (η : ℝ) :
    shapeFactor ρ η = spectralIntegral ρ (-2 * η) / spectralIntegral ρ 0 :=
  rfl

/-- Discrete Parseval identity for the zeroth spectral integral (Section 3.3):
$I_0(\rho) \equiv I(\rho, 0) = \sum_{k \neq 0} S_{\mathrm{conn}}(\rho, k)
  = \sum_x (\delta\rho(x))^2$. -/
theorem spectralIntegral_zero_eq_parseval {d L : ℕ} [NeZero L] (ρ : (Fin d → ZMod L) → ℝ) :
    spectralIntegral ρ 0 = ∑ x : Fin d → ZMod L, (centeredDensity ρ x) ^ 2 := by
  have hL : (L : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne L))
  rw [spectralIntegral_def]
  simp_rw [Real.rpow_zero, mul_one]
  rw [← add_zero (∑ k ∈ Finset.univ.erase (0 : Fin d → ZMod L), connectedStructureFactor ρ k),
    ← connectedStructureFactor_zero ρ,
    Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (0 : Fin d → ZMod L))]
  simp_rw [connectedStructureFactor_def, ← Finset.sum_div]
  rw [parseval_latticeDFT, mul_div_cancel_left₀ _ hL]

/-- Multiplicative volume–shape decomposition
$I(\rho, -2\eta) = I_0(\rho) \cdot I_{\mathrm{shape}}(\rho, \eta)$ whenever $I_0(\rho) \neq 0$
(Section 3.3, Eq. (8)). -/
theorem spectralIntegral_eq_mul_shapeFactor {d L : ℕ} [NeZero L]
    {ρ : (Fin d → ZMod L) → ℝ} (hI₀ : spectralIntegral ρ 0 ≠ 0) (η : ℝ) :
    spectralIntegral ρ (-2 * η) = spectralIntegral ρ 0 * shapeFactor ρ η := by
  rw [shapeFactor_def, mul_div_cancel₀ _ hI₀]

/-- For any binary indicator field $\rho : (\mathrm{Fin}\, d \to \mathrm{ZMod}\, L) \to \{0, 1\}$,
$I_0(\rho) = L^d \bar{\rho}(1 - \bar{\rho})$ (Section 3.3). -/
theorem spectralIntegral_zero_eq_of_isZeroOne {d L : ℕ} [NeZero L]
    {ρ : (Fin d → ZMod L) → ℝ} (h01 : ∀ x, ρ x = 0 ∨ ρ x = 1) :
    spectralIntegral ρ 0 =
      (L : ℝ) ^ d * latticeMeanDensity ρ * (1 - latticeMeanDensity ρ) := by
  have hL : (L : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have hsq : ∀ x : Fin d → ZMod L, ρ x ^ 2 = ρ x := by
    intro x; rcases h01 x with hx | hx <;> simp [hx]
  have hsum : (∑ x : Fin d → ZMod L, ρ x) = (L : ℝ) ^ d * latticeMeanDensity ρ := by
    rw [latticeMeanDensity_def, mul_div_cancel₀ _ hL]
  rw [spectralIntegral_zero_eq_parseval]
  have hpt :
      ∀ x : Fin d → ZMod L,
        (centeredDensity ρ x) ^ 2 =
          ρ x * (1 - 2 * latticeMeanDensity ρ) + latticeMeanDensity ρ ^ 2 := by
    intro x
    rw [centeredDensity_def]
    calc
      (ρ x - latticeMeanDensity ρ) ^ 2
        = ρ x ^ 2 - 2 * ρ x * latticeMeanDensity ρ + latticeMeanDensity ρ ^ 2 := by ring
      _ = ρ x - 2 * ρ x * latticeMeanDensity ρ + latticeMeanDensity ρ ^ 2 := by rw [hsq x]
      _ = ρ x * (1 - 2 * latticeMeanDensity ρ) + latticeMeanDensity ρ ^ 2 := by ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul, Nat.cast_pow, hsum]
  ring

end StructureFactorAndParseval

/-! ### 3. Ising Majority-Spin Indicator, Parseval Amplitude, and Magnetization Regression -/

section IsingMajoritySpin

/-- Total Ising magnetization $M(\sigma) = \sum_x s(\sigma_x)$ on `Fin d → ZMod L`. -/
noncomputable def isingTotalMagnetization {d L : ℕ} [NeZero L]
    (σ : (Fin d → ZMod L) → Bool) : ℝ :=
  ∑ x : Fin d → ZMod L, ProbabilityTheory.isingSpin (σ x)

/-- Definitional unfolding of `isingTotalMagnetization`. -/
theorem isingTotalMagnetization_def {d L : ℕ} [NeZero L]
    (σ : (Fin d → ZMod L) → Bool) :
    isingTotalMagnetization σ = ∑ x : Fin d → ZMod L, ProbabilityTheory.isingSpin (σ x) :=
  rfl

/-- Per-site Ising magnetization $m(\sigma) = M(\sigma) / L^d$. -/
noncomputable def isingMagnetization {d L : ℕ} [NeZero L]
    (σ : (Fin d → ZMod L) → Bool) : ℝ :=
  isingTotalMagnetization σ / (L : ℝ) ^ d

/-- Definitional unfolding of `isingMagnetization`. -/
theorem isingMagnetization_def {d L : ℕ} [NeZero L]
    (σ : (Fin d → ZMod L) → Bool) :
    isingMagnetization σ = isingTotalMagnetization σ / (L : ℝ) ^ d :=
  rfl

/-- Majority spin orientation `true` ($+1$) when $M(\sigma) \ge 0$, and `false` ($-1$) when
$M(\sigma) < 0$. -/
noncomputable def isingMajoritySpin {d L : ℕ} [NeZero L]
    (σ : (Fin d → ZMod L) → Bool) : Bool :=
  decide (0 ≤ isingTotalMagnetization σ)

/-- Definitional unfolding of `isingMajoritySpin`. -/
theorem isingMajoritySpin_def {d L : ℕ} [NeZero L]
    (σ : (Fin d → ZMod L) → Bool) :
    isingMajoritySpin σ = decide (0 ≤ isingTotalMagnetization σ) :=
  rfl

/-- Binary majority-spin site indicator $\rho_{\mathrm{maj}}(\sigma)(x) \in \{0, 1\}$. -/
noncomputable def isingMajorityIndicator {d L : ℕ} [NeZero L]
    (σ : (Fin d → ZMod L) → Bool) (x : Fin d → ZMod L) : ℝ :=
  if σ x = isingMajoritySpin σ then 1 else 0

/-- Definitional unfolding of `isingMajorityIndicator`. -/
theorem isingMajorityIndicator_def {d L : ℕ} [NeZero L]
    (σ : (Fin d → ZMod L) → Bool) (x : Fin d → ZMod L) :
    isingMajorityIndicator σ x = if σ x = isingMajoritySpin σ then 1 else 0 :=
  rfl

/-- Every value of `isingMajorityIndicator σ` is `0` or `1`. -/
theorem isingMajorityIndicator_eq_zero_or_one {d L : ℕ} [NeZero L]
    (σ : (Fin d → ZMod L) → Bool) (x : Fin d → ZMod L) :
    isingMajorityIndicator σ x = 0 ∨ isingMajorityIndicator σ x = 1 := by
  rw [isingMajorityIndicator_def]
  split_ifs <;> simp

/-- Pointwise identity relating the majority indicator to Ising spins:
$\mathbf{1}_{\sigma_x = b_0} = \frac{1 + s(b_0) s(\sigma_x)}{2}$. -/
private lemma indicator_eq_one_add_isingSpin_mul (b b₀ : Bool) :
    (if b = b₀ then (1 : ℝ) else 0) =
      (1 + ProbabilityTheory.isingSpin b₀ * ProbabilityTheory.isingSpin b) / 2 := by
  cases b <;> cases b₀ <;> norm_num

/-- Total count of majority-spin sites equals $\frac{L^d + |M(\sigma)|}{2}$. -/
theorem sum_isingMajorityIndicator_eq {d L : ℕ} [NeZero L]
    (σ : (Fin d → ZMod L) → Bool) :
    (∑ x : Fin d → ZMod L, isingMajorityIndicator σ x) =
      ((L : ℝ) ^ d + |isingTotalMagnetization σ|) / 2 := by
  simp_rw [isingMajorityIndicator_def, indicator_eq_one_add_isingSpin_mul, ← Finset.sum_div,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, nsmul_eq_mul, Nat.cast_pow, mul_one, ← Finset.mul_sum,
    ← isingTotalMagnetization_def]
  have habs :
      ProbabilityTheory.isingSpin (isingMajoritySpin σ) * isingTotalMagnetization σ =
        |isingTotalMagnetization σ| := by
    rw [isingMajoritySpin_def]
    by_cases hM : 0 ≤ isingTotalMagnetization σ
    · simp [hM, abs_of_nonneg hM]
    · push Not at hM
      simp [not_le.mpr hM, abs_of_neg hM]
  rw [habs]

/-- Exact majority-spin site fraction $\bar{\rho} = \frac{1 + |m|}{2}$ (Section 3.3). -/
theorem latticeMeanDensity_isingMajorityIndicator {d L : ℕ} [NeZero L]
    (σ : (Fin d → ZMod L) → Bool) :
    latticeMeanDensity (isingMajorityIndicator σ) = (1 + |isingMagnetization σ|) / 2 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) d
  rw [latticeMeanDensity_def, sum_isingMajorityIndicator_eq, isingMagnetization_def,
    abs_div, abs_of_pos hL_pos]
  field_simp [hL_pos.ne']

/-- Exact Ising Parseval amplitude $I_0(\sigma) = \frac{L^d}{4}(1 - m(\sigma)^2)$ (Section 3.3). -/
theorem spectralIntegral_zero_isingMajorityIndicator {d L : ℕ} [NeZero L]
    (σ : (Fin d → ZMod L) → Bool) :
    spectralIntegral (isingMajorityIndicator σ) 0 =
      ((L : ℝ) ^ d / 4) * (1 - isingMagnetization σ ^ 2) := by
  rw [spectralIntegral_zero_eq_of_isZeroOne (isingMajorityIndicator_eq_zero_or_one σ),
    latticeMeanDensity_isingMajorityIndicator]
  have habs_sq : |isingMagnetization σ| ^ 2 = isingMagnetization σ ^ 2 := sq_abs _
  calc
    (L : ℝ) ^ d * ((1 + |isingMagnetization σ|) / 2) *
        (1 - (1 + |isingMagnetization σ|) / 2)
      = ((L : ℝ) ^ d / 4) * (1 - |isingMagnetization σ| ^ 2) := by ring
    _ = ((L : ℝ) ^ d / 4) * (1 - isingMagnetization σ ^ 2) := by rw [habs_sq]

/-- Linear magnetization control subspace $\mathrm{span}\{1, |M|\} \subseteq \mathbb{R}^n$
(Section 5, Footnote 1). -/
noncomputable def linearMagnetizationSpan {n : ℕ} (M : Fin n → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ
    ({WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), WithLp.toLp 2 (fun i ↦ |M i|)} :
      Set (EuclideanSpace ℝ (Fin n)))

/-- Definitional unfolding of `linearMagnetizationSpan`. -/
theorem linearMagnetizationSpan_def {n : ℕ} (M : Fin n → ℝ) :
    linearMagnetizationSpan M =
      Submodule.span ℝ
        ({WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), WithLp.toLp 2 (fun i ↦ |M i|)} :
          Set (EuclideanSpace ℝ (Fin n))) :=
  rfl

/-- Quadratic magnetization control subspace $\mathrm{span}\{1, |M|, M^2\} \subseteq \mathbb{R}^n$
(Section 5, Table III and Footnote 1). -/
noncomputable def quadMagnetizationSpan {n : ℕ} (M : Fin n → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ
    ({WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), WithLp.toLp 2 (fun i ↦ |M i|),
      WithLp.toLp 2 (fun i ↦ M i ^ 2)} : Set (EuclideanSpace ℝ (Fin n)))

/-- Definitional unfolding of `quadMagnetizationSpan`. -/
theorem quadMagnetizationSpan_def {n : ℕ} (M : Fin n → ℝ) :
    quadMagnetizationSpan M =
      Submodule.span ℝ
        ({WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), WithLp.toLp 2 (fun i ↦ |M i|),
          WithLp.toLp 2 (fun i ↦ M i ^ 2)} : Set (EuclideanSpace ℝ (Fin n))) :=
  rfl

/-- Across any finite ensemble of Ising configurations on `Fin d → ZMod L`, partialing out the
quadratic magnetization span $\{1, |M|, M^2\}$ reduces the residual variance of $I_0$ against any
response vector $Y \in \mathbb{R}^n$ to zero (Section 5, Table III and Footnote 1). -/
theorem partialRSquared_isingMajority_quad_magnetization_eq_zero {d L n : ℕ} [NeZero L]
    (configs : Fin n → (Fin d → ZMod L) → Bool) (Y : EuclideanSpace ℝ (Fin n)) :
    partialRSquared
      (quadMagnetizationSpan (fun i ↦ isingTotalMagnetization (configs i)))
      (WithLp.toLp 2 (fun i ↦ spectralIntegral (isingMajorityIndicator (configs i)) 0)) Y = 0 := by
  have hL : (L : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have hfun :
      (fun i : Fin n ↦ spectralIntegral (isingMajorityIndicator (configs i)) 0) =
        fun i : Fin n ↦
          ((L : ℝ) ^ d) / 4 * (1 - (isingTotalMagnetization (configs i) / (L : ℝ) ^ d) ^ 2) := by
    ext i
    rw [spectralIntegral_zero_isingMajorityIndicator, isingMagnetization_def]
  rw [quadMagnetizationSpan_def, hfun]
  exact partialRSquared_quad_magnetization_eq_zero _ hL Y

/-- Across any finite ensemble of Ising configurations with three distinct magnetization magnitudes
$|M_1| < |M_2| < |M_3|$, a purely linear regression of $I_0$ on $\{1, |M|\}$ leaves a strictly
nonzero curvature residual (Section 5, Footnote 1). -/
theorem olsResidual_isingMajority_linear_magnetization_ne_zero {d L n : ℕ} [NeZero L]
    (configs : Fin n → (Fin d → ZMod L) → Bool)
    {i₁ i₂ i₃ : Fin n}
    (h12 : |isingTotalMagnetization (configs i₁)| < |isingTotalMagnetization (configs i₂)|)
    (h23 : |isingTotalMagnetization (configs i₂)| < |isingTotalMagnetization (configs i₃)|) :
    olsResidual
      (linearMagnetizationSpan (fun i ↦ isingTotalMagnetization (configs i)))
      (WithLp.toLp 2 (fun i ↦ spectralIntegral (isingMajorityIndicator (configs i)) 0)) ≠ 0 := by
  have hL : (L : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have hfun :
      (fun i : Fin n ↦ spectralIntegral (isingMajorityIndicator (configs i)) 0) =
        fun i : Fin n ↦
          ((L : ℝ) ^ d) / 4 * (1 - (isingTotalMagnetization (configs i) / (L : ℝ) ^ d) ^ 2) := by
    ext i
    rw [spectralIntegral_zero_isingMajorityIndicator, isingMagnetization_def]
  rw [linearMagnetizationSpan_def, hfun]
  exact olsResidual_linear_magnetization_ne_zero _ hL h12 h23

/-- On a probability space of Ising configurations, the squared magnetization $m^2$ and the
Parseval amplitude $I_0 = \frac{L^d}{4}(1 - m^2)$ have exact Pearson correlation $r(m^2, I_0) = -1$
whenever $\mathrm{Var}(m^2) > 0$ (Section 7.3). -/
theorem pearsonCorr_isingMagnetizationSq_spectralIntegral_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d L : ℕ} [NeZero L] (cfg : Ω → (Fin d → ZMod L) → Bool)
    (hmSq : MemLp (fun ω ↦ isingMagnetization (cfg ω) ^ 2) 2 μ)
    (hvar : 0 < ProbabilityTheory.variance (fun ω ↦ isingMagnetization (cfg ω) ^ 2) μ) :
    pearsonCorr
      (fun ω ↦ isingMagnetization (cfg ω) ^ 2)
      (fun ω ↦ spectralIntegral (isingMajorityIndicator (cfg ω)) 0) μ = -1 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) ^ d / 4 := by
    have : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) d
    positivity
  have hfun :
      (fun ω ↦ spectralIntegral (isingMajorityIndicator (cfg ω)) 0) =
        fun ω ↦ ((L : ℝ) ^ d / 4) * (1 - isingMagnetization (cfg ω) ^ 2) := by
    ext ω
    exact spectralIntegral_zero_isingMajorityIndicator (cfg ω)
  rw [hfun]
  exact pearsonCorr_sub_const_mul_sq_eq_neg_one hmSq hL_pos hvar

end IsingMajoritySpin

/-! ### 4. Majority-Spin Point Clouds, Density-Matched Shuffled Null, and Topological Gap -/

section TopologicalGap

/-- Canonical Euclidean embedding of a periodic lattice site
$x \in \mathrm{Fin}\, d \to \mathrm{ZMod}\, L$ into $\mathbb{R}^d$. -/
noncomputable def latticeSitePoint {d L : ℕ} (x : Fin d → ZMod L) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ ((x i).val : ℝ))

/-- Definitional unfolding of `latticeSitePoint`. -/
theorem latticeSitePoint_def {d L : ℕ} (x : Fin d → ZMod L) :
    latticeSitePoint x = WithLp.toLp 2 (fun i : Fin d ↦ ((x i).val : ℝ)) :=
  rfl

/-- `latticeSitePoint` is injective on `Fin d → ZMod L` (`[NeZero L]`). -/
theorem injective_latticeSitePoint (d L : ℕ) [NeZero L] :
    Function.Injective (latticeSitePoint (d := d) (L := L)) := by
  intro x y hxy
  ext i
  have hi : ((x i).val : ℝ) = ((y i).val : ℝ) :=
    congrFun (congrArg WithLp.ofLp hxy) i
  exact ZMod.val_injective L (Nat.cast_injective hi)

/-- Finite set of all $L^d$ lattice points in $\mathbb{R}^d$. -/
noncomputable def latticePointSet (d L : ℕ) [NeZero L] : Finset (EuclideanSpace ℝ (Fin d)) :=
  Finset.univ.image (latticeSitePoint (d := d) (L := L))

/-- Definitional unfolding of `latticePointSet`. -/
theorem latticePointSet_def (d L : ℕ) [NeZero L] :
    latticePointSet d L = Finset.univ.image (latticeSitePoint (d := d) (L := L)) :=
  rfl

/-- The ambient lattice box `latticePointSet d L` has cardinality $L^d$. -/
theorem card_latticePointSet (d L : ℕ) [NeZero L] :
    (latticePointSet d L).card = L ^ d := by
  rw [latticePointSet_def, Finset.card_image_of_injective _ (injective_latticeSitePoint d L),
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- Finite set of lattice sites carrying the majority spin of `σ`. -/
noncomputable def isingMajoritySites {d L : ℕ} [NeZero L] (σ : (Fin d → ZMod L) → Bool) :
    Finset (Fin d → ZMod L) :=
  Finset.univ.filter (fun x ↦ σ x = isingMajoritySpin σ)

/-- Definitional unfolding of `isingMajoritySites`. -/
theorem isingMajoritySites_def {d L : ℕ} [NeZero L] (σ : (Fin d → ZMod L) → Bool) :
    isingMajoritySites σ = Finset.univ.filter (fun x ↦ σ x = isingMajoritySpin σ) :=
  rfl

/-- Majority-spin point cloud $P(\sigma) \subset \mathbb{R}^d$ (Section 2). -/
noncomputable def isingMajorityCloud {d L : ℕ} [NeZero L] (σ : (Fin d → ZMod L) → Bool) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  (isingMajoritySites σ).image latticeSitePoint

/-- Definitional unfolding of `isingMajorityCloud`. -/
theorem isingMajorityCloud_def {d L : ℕ} [NeZero L] (σ : (Fin d → ZMod L) → Bool) :
    isingMajorityCloud σ = (isingMajoritySites σ).image latticeSitePoint :=
  rfl

/-- Every majority-spin point cloud is a subset of `latticePointSet d L`. -/
theorem isingMajorityCloud_subset {d L : ℕ} [NeZero L] (σ : (Fin d → ZMod L) → Bool) :
    isingMajorityCloud σ ⊆ latticePointSet d L := by
  rw [isingMajorityCloud_def, latticePointSet_def]
  exact Finset.image_subset_image (Finset.subset_univ _)

/-- The cardinality of `isingMajorityCloud σ` equals the number of majority-spin lattice sites. -/
theorem card_isingMajorityCloud_eq {d L : ℕ} [NeZero L] (σ : (Fin d → ZMod L) → Bool) :
    (isingMajorityCloud σ).card = (isingMajoritySites σ).card :=
  Finset.card_image_of_injective _ (injective_latticeSitePoint d L)

/-- The real cardinality of `isingMajorityCloud σ` equals $\frac{L^d + |M(\sigma)|}{2}$. -/
theorem card_isingMajorityCloud_cast {d L : ℕ} [NeZero L] (σ : (Fin d → ZMod L) → Bool) :
    ((isingMajorityCloud σ).card : ℝ) = ((L : ℝ) ^ d + |isingTotalMagnetization σ|) / 2 := by
  rw [card_isingMajorityCloud_eq, isingMajoritySites_def, Finset.card_filter, Nat.cast_sum]
  simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, isingMajorityIndicator_def] using
    sum_isingMajorityIndicator_eq σ

/-- Density-matched uniform shuffled-null $H_1$ Alpha total persistence over all $m$-site
subsets of a finite point set $\Lambda \subset \mathbb{R}^d$ (Sections 1 and 2). -/
noncomputable def shuffledNullAlphaTP {d : ℕ} (Λ : Finset (EuclideanSpace ℝ (Fin d)))
    (m : ℕ) : ℝ :=
  (∑ Q ∈ Λ.powersetCard m, AbstractSimplicialComplex.alphaTotalPersistence Q 1) /
    ((Λ.powersetCard m).card : ℝ)

/-- Definitional unfolding of `shuffledNullAlphaTP`. -/
theorem shuffledNullAlphaTP_def {d : ℕ} (Λ : Finset (EuclideanSpace ℝ (Fin d))) (m : ℕ) :
    shuffledNullAlphaTP Λ m =
      (∑ Q ∈ Λ.powersetCard m, AbstractSimplicialComplex.alphaTotalPersistence Q 1) /
        ((Λ.powersetCard m).card : ℝ) :=
  rfl

/-- Density-matched uniform shuffled-null $H_1$ Vietoris–Rips total persistence over all $m$-site
subsets of $\Lambda \subset \mathbb{R}^d$ (Section 6.2). -/
noncomputable def shuffledNullVRTP {d : ℕ} (Λ : Finset (EuclideanSpace ℝ (Fin d)))
    (m : ℕ) : ℝ :=
  (∑ Q ∈ Λ.powersetCard m, AbstractSimplicialComplex.vietorisRipsTotalPersistence Q 1) /
    ((Λ.powersetCard m).card : ℝ)

/-- Definitional unfolding of `shuffledNullVRTP`. -/
theorem shuffledNullVRTP_def {d : ℕ} (Λ : Finset (EuclideanSpace ℝ (Fin d))) (m : ℕ) :
    shuffledNullVRTP Λ m =
      (∑ Q ∈ Λ.powersetCard m, AbstractSimplicialComplex.vietorisRipsTotalPersistence Q 1) /
        ((Λ.powersetCard m).card : ℝ) :=
  rfl

/-- The density-matched shuffled-null Alpha total persistence is nonnegative. -/
theorem shuffledNullAlphaTP_nonneg {d : ℕ} (Λ : Finset (EuclideanSpace ℝ (Fin d))) (m : ℕ) :
    0 ≤ shuffledNullAlphaTP Λ m := by
  rw [shuffledNullAlphaTP_def]
  exact div_nonneg
    (Finset.sum_nonneg fun Q _ ↦ AbstractSimplicialComplex.alphaTotalPersistence_nonneg Q 1)
    (Nat.cast_nonneg _)

/-- The density-matched shuffled-null Alpha total persistence vanishes whenever $m \le 2$. -/
theorem shuffledNullAlphaTP_eq_zero_of_le_two {d : ℕ}
    (Λ : Finset (EuclideanSpace ℝ (Fin d))) {m : ℕ} (hm : m ≤ 2) :
    shuffledNullAlphaTP Λ m = 0 := by
  rw [shuffledNullAlphaTP_def]
  have hsum :
      (∑ Q ∈ Λ.powersetCard m, AbstractSimplicialComplex.alphaTotalPersistence Q 1) = 0 := by
    refine Finset.sum_eq_zero fun Q hQ ↦ ?_
    have hcard : Q.card ≤ 2 := (Finset.mem_powersetCard.mp hQ).2.le.trans hm
    exact AbstractSimplicialComplex.alphaTotalPersistence_eq_zero_of_card_le_two Q hcard
  rw [hsum, zero_div]

/-- Topological gap
$\Delta(\Lambda, P) = \mathrm{TP}_{H_1}^{\alpha}(P)
  - \mathrm{TP}_{H_1}^{\mathrm{shuf}}(\Lambda, |P|)$
measuring the excess $H_1$ Alpha total persistence over the density-matched shuffled null
(Section 1, Eq. (1)). -/
noncomputable def topologicalGap {d : ℕ} (Λ P : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  AbstractSimplicialComplex.alphaTotalPersistence P 1 - shuffledNullAlphaTP Λ P.card

/-- Definitional unfolding of `topologicalGap`. -/
theorem topologicalGap_def {d : ℕ} (Λ P : Finset (EuclideanSpace ℝ (Fin d))) :
    topologicalGap Λ P =
      AbstractSimplicialComplex.alphaTotalPersistence P 1 - shuffledNullAlphaTP Λ P.card :=
  rfl

/-- Topological gap $\Delta(\sigma)$ of an Ising spin configuration $\sigma$ on `Fin d → ZMod L`
(Sections 1 and 2). -/
noncomputable def isingTopologicalGap {d L : ℕ} [NeZero L]
    (σ : (Fin d → ZMod L) → Bool) : ℝ :=
  topologicalGap (latticePointSet d L) (isingMajorityCloud σ)

/-- Definitional unfolding of `isingTopologicalGap`. -/
theorem isingTopologicalGap_def {d L : ℕ} [NeZero L]
    (σ : (Fin d → ZMod L) → Bool) :
    isingTopologicalGap σ = topologicalGap (latticePointSet d L) (isingMajorityCloud σ) :=
  rfl

/-- The topological gap vanishes whenever the point cloud has at most two points. -/
theorem topologicalGap_eq_zero_of_card_le_two {d : ℕ}
    (Λ P : Finset (EuclideanSpace ℝ (Fin d))) (hcard : P.card ≤ 2) :
    topologicalGap Λ P = 0 := by
  rw [topologicalGap_def,
    AbstractSimplicialComplex.alphaTotalPersistence_eq_zero_of_card_le_two P hcard,
    shuffledNullAlphaTP_eq_zero_of_le_two Λ hcard, sub_zero]

/-- The Ising topological gap vanishes whenever the majority-spin cloud has at most two sites. -/
theorem isingTopologicalGap_eq_zero_of_card_le_two {d L : ℕ} [NeZero L]
    (σ : (Fin d → ZMod L) → Bool) (hcard : (isingMajorityCloud σ).card ≤ 2) :
    isingTopologicalGap σ = 0 :=
  topologicalGap_eq_zero_of_card_le_two _ _ hcard

/-- On the $2 \times 2$ lattice (`d = 2, L = 2`), the ambient lattice point set equals the
four-vertex unit square `AbstractSimplicialComplex.unitSquareFour`. -/
theorem latticePointSet_two_two_eq_unitSquareFour :
    latticePointSet 2 2 = AbstractSimplicialComplex.unitSquareFour := by
  have hcast1 : (ZMod.cast (1 : ZMod 2) : ℝ) = 1 := by
    rw [← ZMod.natCast_val, ZMod.val_one, Nat.cast_one]
  ext p
  rw [latticePointSet_def, Finset.mem_image, AbstractSimplicialComplex.mem_unitSquareFour_iff]
  constructor
  · rintro ⟨x, -, rfl⟩
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by
      intro z
      have hlt : z.val < 2 := ZMod.val_lt z
      have h01 : z.val = 0 ∨ z.val = 1 := by omega
      rcases h01 with h0 | h1
      · exact Or.inl ((ZMod.val_eq_zero z).mp h0)
      · exact Or.inr (by rw [← ZMod.natCast_zmod_val z, h1, Nat.cast_one])
    rcases hz2 (x 0) with h0 | h0 <;> rcases hz2 (x 1) with h1 | h1
    · left; ext i; fin_cases i <;> simp [latticeSitePoint_def, h0, h1]
    · right; right; left; ext i; fin_cases i <;> simp [latticeSitePoint_def, h0, h1, hcast1]
    · right; left; ext i; fin_cases i <;> simp [latticeSitePoint_def, h0, h1, hcast1]
    · right; right; right; ext i; fin_cases i <;> simp [latticeSitePoint_def, h0, h1, hcast1]
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨fun i : Fin 2 ↦ if i = 0 then (0 : ZMod 2) else 0, Finset.mem_univ _, ?_⟩
      ext i; fin_cases i <;> simp [latticeSitePoint_def]
    · refine ⟨fun i : Fin 2 ↦ if i = 0 then (1 : ZMod 2) else 0, Finset.mem_univ _, ?_⟩
      ext i; fin_cases i <;> simp [latticeSitePoint_def, hcast1]
    · refine ⟨fun i : Fin 2 ↦ if i = 0 then (0 : ZMod 2) else 1, Finset.mem_univ _, ?_⟩
      ext i; fin_cases i <;> simp [latticeSitePoint_def, hcast1]
    · refine ⟨fun i : Fin 2 ↦ if i = 0 then (1 : ZMod 2) else 1, Finset.mem_univ _, ?_⟩
      ext i; fin_cases i <;> simp [latticeSitePoint_def, hcast1]

/-- For the all-`true` configuration on the $2 \times 2$ lattice, the majority-spin point cloud
equals `AbstractSimplicialComplex.unitSquareFour`. -/
theorem isingMajorityCloud_allTrue_two_two :
    isingMajorityCloud (fun _ : Fin 2 → ZMod 2 ↦ true) =
      AbstractSimplicialComplex.unitSquareFour := by
  have hmaj : isingMajoritySpin (fun _ : Fin 2 → ZMod 2 ↦ true) = true := by
    rw [isingMajoritySpin_def, decide_eq_true_iff, isingTotalMagnetization_def]
    exact Finset.sum_nonneg fun _ _ ↦ by simp
  have hsites : isingMajoritySites (fun _ : Fin 2 → ZMod 2 ↦ true) = Finset.univ := by
    ext x
    simp [isingMajoritySites_def, hmaj]
  rw [isingMajorityCloud_def, hsites, ← latticePointSet_def,
    latticePointSet_two_two_eq_unitSquareFour]

/-- Exact degree-`1` Alpha total persistence of the all-`true` $2 \times 2$ Ising majority cloud:
$\mathrm{TP}_{H_1}^{\alpha} = \frac{\sqrt{2} - 1}{2} > 0$. -/
theorem alphaTotalPersistence_isingMajorityCloud_allTrue_two_two :
    AbstractSimplicialComplex.alphaTotalPersistence
        (isingMajorityCloud (fun _ : Fin 2 → ZMod 2 ↦ true)) 1 =
      Real.sqrt 2 / 2 - 1 / 2 ∧
    0 < AbstractSimplicialComplex.alphaTotalPersistence
        (isingMajorityCloud (fun _ : Fin 2 → ZMod 2 ↦ true)) 1 := by
  rw [isingMajorityCloud_allTrue_two_two]
  exact ⟨AbstractSimplicialComplex.alphaTotalPersistence_unitSquareFour_one,
    AbstractSimplicialComplex.alphaTotalPersistence_unitSquareFour_one_pos⟩

/-- Filtration comparison on the $2 \times 2$ unit-square Ising cloud (Section 6.2):
the Vietoris–Rips $H_1$ total persistence equals $2 \cdot \mathrm{TP}_{H_1}^{\alpha} > 0$. -/
theorem vietorisRipsTotalPersistence_isingMajorityCloud_allTrue_two_two_eq_two_mul_alpha :
    AbstractSimplicialComplex.vietorisRipsTotalPersistence
        (isingMajorityCloud (fun _ : Fin 2 → ZMod 2 ↦ true)) 1 =
      2 * AbstractSimplicialComplex.alphaTotalPersistence
        (isingMajorityCloud (fun _ : Fin 2 → ZMod 2 ↦ true)) 1 := by
  rw [isingMajorityCloud_allTrue_two_two,
    AbstractSimplicialComplex.vietorisRipsTotalPersistence_unitSquareFour_one,
    AbstractSimplicialComplex.alphaTotalPersistence_unitSquareFour_one]
  ring

end TopologicalGap

end Papers.arxiv_2609_09159
