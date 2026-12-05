module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elana F Todd-Miller, Eva-Maria Graefe,
   "Action on the Sphere: An Interfering Mean-Field Propagator for the Bose-Hubbard Dimer",
   arXiv:2606.30276 (v2), https://arxiv.org/abs/2606.30276v2, DOI:
   https://doi.org/10.1088/1751-8121/aea277. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30276.CoherentStates
public import Papers.arxiv_2606_30276.SaddlePointAsymptotics
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Interfering Mean-Field Propagator and Quadrature Discretization

Formalizes Sections 3, 3.1, and 3.2 (`\label{sec-MFP}`, `RESUMBIT.tex`, lines 201–372; Appendix D
`\label{app-saddle}`, lines 744–804) of *Action on the Sphere: An Interfering Mean-Field Propagator
for the Bose-Hubbard Dimer* (`arXiv:2606.30276v2`):

* General interfering mean-field (IMF) propagator `imfPropagator` (`\label{U_IM_general}`, line
  220) and exact identity reduction at $t = 0$ (`imfPropagator_zero_eq_id`, line 229 and
  `\label{resofidentity_zphi}`, line 116).
* Pure-interaction (Kerr) mean-field trajectories (`kerrZ`, `kerrPhi`, `kerrAmp`, lines 270–272),
  exact true and IMF propagators (`trueKerrPropagator`, `imfKerrPropagator`, lines 260–265 and
  294–296), diagonal $\hat{J}_z$-matrix representation via `imfKernel`
  (`imfKerrPropagator_matrix`, lines 304–314), vanishing-interaction and $t = 0$ reductions
  (lines 330–336),
  interior and pole large-$j$ ratios (`tendsto_imfKerrPropagator_interior_matrix`,
  `tendsto_imfKerrPropagator_pole_matrix`, `\label{UIMlargejapprox}` line 342, Appendix D lines
  744–801), and strict non-unitarity / norm decay (`norm_imfKernel_lt_one`,
  `norm_imfKerrPropagator_lt_one`, `imfKerrPropagator_not_isometry`,
  `norm_asymptotic_imf_factor_lt_one`, lines 346 and 364).
* Spherical Gauss–Legendre × equispaced azimuthal quadrature discretization `imfPropagatorQuad`
  (Section 3.2, line 372), polynomial exactness (`sphereGL_eval_poly_eq_integral`), discrete
  azimuthal orthogonality (`azGrid_exp_sum`), and exact discrete resolution of the identity at
  $t = 0$ (`imfPropagatorQuad_zero_eq_id`).

All results hold under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_30276

open Complex Filter MeasureTheory Real intervalIntegral
open scoped InnerProductSpace Topology Polynomial

/-! ### 1. General Interfering Mean-Field (IMF) Propagator -/

/-- General interfering mean-field (IMF) propagator $\hat{U}^{\mathrm{IMF}}(t)$ in spherical
canonical coordinates $(z, \phi)$ (`RESUMBIT.tex`, Section 3, line 220). -/
def imfPropagator (N : ℕ) (z φ : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ → ℂ) (t : ℝ) :
    SpinSpace N →L[ℂ] SpinSpace N :=
  (((N + 1 : ℂ) / (4 * Real.pi)) •
    ∫ φ₀ in (0 : ℝ)..(2 * Real.pi),
      ∫ z₀ in (-1 : ℝ)..1,
        (c t z₀ φ₀) •
          InnerProductSpace.rankOne ℂ
            (sphereCoherentState N (z t z₀ φ₀) (φ t z₀ φ₀))
            (sphereCoherentState N z₀ φ₀))

theorem imfPropagator_def (N : ℕ) (z φ : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ → ℂ) (t : ℝ) :
    imfPropagator N z φ c t =
      (((N + 1 : ℂ) / (4 * Real.pi)) •
        ∫ φ₀ in (0 : ℝ)..(2 * Real.pi),
          ∫ z₀ in (-1 : ℝ)..1,
            (c t z₀ φ₀) •
              InnerProductSpace.rankOne ℂ
                (sphereCoherentState N (z t z₀ φ₀) (φ t z₀ φ₀))
                (sphereCoherentState N z₀ φ₀)) := by unfold imfPropagator; rfl

theorem imfPropagator_apply (N : ℕ) (z φ : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ → ℂ) (t : ℝ)
    (ψ : SpinSpace N) :
    imfPropagator N z φ c t ψ =
      ((N + 1 : ℂ) / (4 * Real.pi)) •
        (∫ φ₀ in (0 : ℝ)..(2 * Real.pi),
          ∫ z₀ in (-1 : ℝ)..1,
            (c t z₀ φ₀) •
              InnerProductSpace.rankOne ℂ
                (sphereCoherentState N (z t z₀ φ₀) (φ t z₀ φ₀))
                (sphereCoherentState N z₀ φ₀)) ψ := by rw [imfPropagator_def, smul_apply]

/-- At $t = 0$ with initial conditions $z(0) = z_0$, $\phi(0) = \phi_0$, $c(0) = 1$, the IMF
propagator reduces to the identity via `resolution_of_identity_sphere` (`RESUMBIT.tex`, lines
116, 220, and 229). -/
theorem imfPropagator_zero_eq_id (N : ℕ) (z φ : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ → ℂ)
    (hz : ∀ z₀ φ₀, z 0 z₀ φ₀ = z₀) (hφ : ∀ z₀ φ₀, φ 0 z₀ φ₀ = φ₀)
    (hc : ∀ z₀ φ₀, c 0 z₀ φ₀ = 1) :
    imfPropagator N z φ c 0 = ContinuousLinearMap.id ℂ (SpinSpace N) := by
  rw [imfPropagator_def]; simp only [hz, hφ, hc, one_smul]; exact resolution_of_identity_sphere N

/-! ### 2. Pure Interaction (Kerr) IMF Propagator -/

/-- Kerr mean-field polar coordinate trajectory $z(t; z_0, \phi_0) = z_0$
(`RESUMBIT.tex`, Section 3.1, line 270). -/
def kerrZ (_ z₀ _ : ℝ) : ℝ := z₀

theorem kerrZ_def : kerrZ = fun (_ z₀ _ : ℝ) ↦ z₀ := by unfold kerrZ; rfl

@[simp] theorem kerrZ_apply (t z₀ φ₀ : ℝ) : kerrZ t z₀ φ₀ = z₀ := by rw [kerrZ_def]

/-- Kerr mean-field azimuthal trajectory $\phi(t; z_0, \phi_0) = 4 \kappa z_0 t + \phi_0$
(`RESUMBIT.tex`, Section 3.1, line 271). -/
def kerrPhi (κ t z₀ φ₀ : ℝ) : ℝ := 4 * κ * z₀ * t + φ₀

theorem kerrPhi_def (κ : ℝ) :
    kerrPhi κ = fun t z₀ φ₀ ↦ 4 * κ * z₀ * t + φ₀ := by unfold kerrPhi; rfl

@[simp] theorem kerrPhi_apply (κ t z₀ φ₀ : ℝ) :
    kerrPhi κ t z₀ φ₀ = 4 * κ * z₀ * t + φ₀ := by rw [kerrPhi_def]

/-- Kerr mean-field phase-amplitude trajectory
$c(t; z_0, \phi_0) = e^{\mathrm{i} N \kappa z_0 (z_0 - 2) t}$ (`RESUMBIT.tex`, line 272, using
$2j = N$). -/
def kerrAmp (N : ℕ) (κ t z₀ _ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (N : ℂ) * (κ : ℂ) * (z₀ : ℂ) * ((z₀ : ℂ) - 2) * (t : ℂ))

theorem kerrAmp_def (N : ℕ) (κ : ℝ) :
    kerrAmp N κ = fun (t z₀ _ : ℝ) ↦
      Complex.exp (Complex.I * (N : ℂ) * (κ : ℂ) * (z₀ : ℂ) * ((z₀ : ℂ) - 2) * (t : ℂ)) := by
  unfold kerrAmp; rfl

@[simp] theorem kerrAmp_apply (N : ℕ) (κ t z₀ φ₀ : ℝ) :
    kerrAmp N κ t z₀ φ₀ =
      Complex.exp (Complex.I * (N : ℂ) * (κ : ℂ) * (z₀ : ℂ) * ((z₀ : ℂ) - 2) * (t : ℂ)) := by
  rw [kerrAmp_def]

/-- Exact quantum Kerr propagator
$\hat{U}^{\mathrm{True}}(t) = e^{-\mathrm{i} t \hat{H}_{\mathrm{Kerr}}}$ on `SpinSpace N`
(`RESUMBIT.tex`, Section 3.1, lines 260 and 263–265). -/
def trueKerrPropagator (N : ℕ) (κ t : ℝ) : SpinSpace N →L[ℂ] SpinSpace N :=
  NormedSpace.exp ((-(Complex.I * t)) • kerrHam N κ)

theorem trueKerrPropagator_def (N : ℕ) (κ t : ℝ) :
    trueKerrPropagator N κ t =
      NormedSpace.exp ((-(Complex.I * t)) • kerrHam N κ) := by unfold trueKerrPropagator; rfl

theorem trueKerrPropagator_apply (N : ℕ) (κ t : ℝ) (ψ : SpinSpace N) :
    trueKerrPropagator N κ t ψ =
      NormedSpace.exp ((-(Complex.I * t)) • kerrHam N κ) ψ := by rw [trueKerrPropagator_def]

/-- Exact $\hat{J}_z$-matrix elements of the true Kerr propagator (`RESUMBIT.tex`, line 264). -/
theorem trueKerrPropagator_matrix (N : ℕ) (κ t : ℝ) (k' k : Fin (N + 1)) :
    ⟪spinBasis N k', trueKerrPropagator N κ t (spinBasis N k)⟫_ℂ =
      if k' = k then
        Complex.exp (-Complex.I * (2 * κ * t * (spinM N k) ^ 2 / spinVal N))
      else 0 := by
  rw [trueKerrPropagator_def, exp_kerrHam_spinBasis, inner_smul_right,
    orthonormal_iff_ite.mp (spinBasis N).orthonormal]
  split_ifs <;> simp

/-- Pure-interaction (Kerr) interfering mean-field propagator $\hat{U}^{\mathrm{IMF}}(t)$
(`RESUMBIT.tex`, Section 3.1, lines 294–296). -/
def imfKerrPropagator (N : ℕ) (κ t : ℝ) : SpinSpace N →L[ℂ] SpinSpace N :=
  imfPropagator N kerrZ (kerrPhi κ) (kerrAmp N κ) t

theorem imfKerrPropagator_def (N : ℕ) (κ t : ℝ) :
    imfKerrPropagator N κ t =
      imfPropagator N kerrZ (kerrPhi κ) (kerrAmp N κ) t := by unfold imfKerrPropagator; rfl

private noncomputable def sphereCoeff (N : ℕ) (k : Fin (N + 1)) (z : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(N : ℝ) / 2) * Real.sqrt (N.choose k.val : ℝ) *
    (max 0 (1 + z)) ^ ((N - k.val : ℝ) / 2) * (max 0 (1 - z)) ^ ((k.val : ℝ) / 2)

private lemma continuous_sphereCoeff (N : ℕ) (k : Fin (N + 1)) :
    Continuous (sphereCoeff N k) := by
  have hk_le : (k.val : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)
  exact (continuous_const.mul ((continuous_const.max (continuous_const.add
    continuous_id)).rpow_const fun _ ↦ Or.inr (by linarith))).mul
    ((continuous_const.max (continuous_const.sub continuous_id)).rpow_const
      fun _ ↦ Or.inr (by positivity))

private lemma sphereCoherentState_eq_sum_sphereCoeff (N : ℕ) (z φ : ℝ) :
    sphereCoherentState N z φ =
      ∑ k : Fin (N + 1),
        ((sphereCoeff N k z : ℂ) * Complex.exp (Complex.I * (φ : ℂ) * (k.val : ℂ))) •
          spinBasis N k := by
  rw [sphereCoherentState_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul]; congr 1; simp only [sphereCoeff, Complex.ofReal_mul]; ring

private lemma rankOne_sum_smul {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset ι) (a b : ι → ℂ) (e : ι → E) :
    InnerProductSpace.rankOne ℂ (∑ k ∈ s, a k • e k) (∑ l ∈ s, b l • e l) =
      ∑ k ∈ s, ∑ l ∈ s, (a k * star (b l)) • InnerProductSpace.rankOne ℂ (e k) (e l) := by
  ext u
  simp only [InnerProductSpace.rankOne_apply, sum_apply, smul_apply, sum_inner, inner_smul_left,
    Finset.smul_sum, Finset.sum_mul, Finset.sum_smul, smul_smul, Complex.star_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1; ring

private lemma rankOne_sphereCoherentState_eq_sum (N : ℕ) (z₁ φ₁ z₂ φ₂ : ℝ) :
    InnerProductSpace.rankOne ℂ (sphereCoherentState N z₁ φ₁) (sphereCoherentState N z₂ φ₂) =
      ∑ p : Fin (N + 1) × Fin (N + 1),
        ((sphereCoeff N p.1 z₁ : ℂ) * (sphereCoeff N p.2 z₂ : ℂ) *
          Complex.exp (Complex.I * ((φ₁ : ℂ) * (p.1.val : ℂ) -
            (φ₂ : ℂ) * (p.2.val : ℂ)))) •
          InnerProductSpace.rankOne ℂ (spinBasis N p.1) (spinBasis N p.2) := by
  rw [sphereCoherentState_eq_sum_sphereCoeff N z₁ φ₁,
    sphereCoherentState_eq_sum_sphereCoeff N z₂ φ₂, rankOne_sum_smul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_; congr 1
  have hconj : star ((sphereCoeff N p₂ z₂ : ℂ) *
      Complex.exp (Complex.I * (φ₂ : ℂ) * (p₂.val : ℂ))) =
      (sphereCoeff N p₂ z₂ : ℂ) * Complex.exp (-(Complex.I * (φ₂ : ℂ) * (p₂.val : ℂ))) := by
    rw [star_mul, mul_comm, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    simp [map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast, mul_assoc]
  rw [hconj, mul_mul_mul_comm, ← Complex.exp_add]; congr 2; ring

private lemma rpow_half_mul_self {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ ((n : ℝ) / 2) * x ^ ((n : ℝ) / 2) = x ^ n := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · cases n with
    | zero => simp
    | succ m => rw [Real.zero_rpow (by positivity), mul_zero, zero_pow (Nat.succ_ne_zero m)]
  · rw [← Real.rpow_add hx_pos, add_halves, Real.rpow_natCast]

private lemma sphereCoeff_sq_on_Icc (N : ℕ) (k : Fin (N + 1)) {z : ℝ}
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    sphereCoeff N k z * sphereCoeff N k z =
      (2 : ℝ) ^ (-(N : ℝ)) * (N.choose k.val : ℝ) *
        ((1 + z) ^ (N - k.val) * (1 - z) ^ k.val) := by
  have hk_le : k.val ≤ N := Nat.le_of_lt_succ k.isLt
  have hz1 : 0 ≤ 1 + z := by linarith [hz.1]
  have hz2 : 0 ≤ 1 - z := by linarith [hz.2]
  have h2 : (2 : ℝ) ^ (-(N : ℝ) / 2) * (2 : ℝ) ^ (-(N : ℝ) / 2) = (2 : ℝ) ^ (-(N : ℝ)) := by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  have h1pz : (1 + z) ^ ((N - k.val : ℝ) / 2) * (1 + z) ^ ((N - k.val : ℝ) / 2) =
      (1 + z) ^ (N - k.val) := by
    rw [← Nat.cast_sub hk_le]; exact rpow_half_mul_self hz1 (N - k.val)
  simp only [sphereCoeff, max_eq_right hz1, max_eq_right hz2]
  calc
    _ = ((2 : ℝ) ^ (-(N : ℝ) / 2) * (2 : ℝ) ^ (-(N : ℝ) / 2)) *
          (Real.sqrt (N.choose k.val : ℝ) * Real.sqrt (N.choose k.val : ℝ)) *
          (((1 + z) ^ ((N - k.val : ℝ) / 2) * (1 + z) ^ ((N - k.val : ℝ) / 2)) *
            ((1 - z) ^ ((k.val : ℝ) / 2) * (1 - z) ^ ((k.val : ℝ) / 2))) := by ring
    _ = _ := by rw [h2, Real.mul_self_sqrt (Nat.cast_nonneg _), h1pz, rpow_half_mul_self hz2 k.val]

private lemma integral_exp_I_mul_sub_nat (a b : ℝ) (hab : b - a = 2 * Real.pi) (k l : ℕ) :
    ∫ φ in a..b, Complex.exp (Complex.I * (φ : ℂ) * ((k : ℂ) - (l : ℂ))) =
      if k = l then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hkl : k = l
  · subst hkl; simp [hab]
  · simp only [hkl, ↓reduceIte]
    let c : ℂ := Complex.I * ((k : ℂ) - (l : ℂ))
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero
      (fun h0 ↦ hkl (Nat.cast_injective (sub_eq_zero.mp h0)))
    rw [intervalIntegral.integral_congr (fun φ _ ↦ by dsimp only [c]; ring_nf :
        Set.EqOn (fun φ : ℝ ↦ Complex.exp (Complex.I * (φ : ℂ) * ((k : ℂ) - (l : ℂ))))
          (fun φ : ℝ ↦ Complex.exp (c * (φ : ℂ))) _),
      integral_exp_mul_complex hc]
    have hexp : Complex.exp (c * (b : ℂ)) = Complex.exp (c * (a : ℂ)) := by
      rw [show b = a + 2 * Real.pi by linarith, Complex.ofReal_add, mul_add, Complex.exp_add,
        show c * ((2 * Real.pi : ℝ) : ℂ) =
          (((k : ℤ) - (l : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          simp only [c, Complex.ofReal_mul, Complex.ofReal_ofNat]; push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp, sub_self, zero_div]

/-- Exact $\hat{J}_z$-matrix elements of the pure-interaction (Kerr) IMF propagator in terms of
`imfKernel` (`RESUMBIT.tex`, Section 3.1, lines 295, 304, 308, and 312). -/
theorem imfKerrPropagator_matrix (N : ℕ) (hN : 1 ≤ N) (κ t : ℝ) (k' k : Fin (N + 1)) :
    ⟪spinBasis N k', imfKerrPropagator N κ t (spinBasis N k)⟫_ℂ =
      if k' = k then
        Complex.exp (-Complex.I * (2 * κ * t * (spinM N k) ^ 2 / spinVal N)) *
          imfKernel N k (2 * κ * t)
      else 0 := by
  let zPart : Fin (N + 1) → Fin (N + 1) → ℝ → ℂ := fun p₁ p₂ z₀ ↦
    (sphereCoeff N p₁ z₀ : ℂ) * (sphereCoeff N p₂ z₀ : ℂ) *
      Complex.exp (Complex.I * (κ : ℂ) * (t : ℂ) *
        ((N : ℂ) * (z₀ : ℂ) ^ 2 - 2 * ((N : ℂ) - 2 * (p₁.val : ℂ)) * (z₀ : ℂ)))
  have hzPart_cont : ∀ p₁ p₂ : Fin (N + 1), Continuous (zPart p₁ p₂) := fun p₁ p₂ ↦
    ((Complex.continuous_ofReal.comp (continuous_sphereCoeff N p₁)).mul
      (Complex.continuous_ofReal.comp (continuous_sphereCoeff N p₂))).mul
      (Complex.continuous_exp.comp (by fun_prop))
  have hexpand : ∀ z₀ φ₀ : ℝ, (kerrAmp N κ t z₀ φ₀) •
      InnerProductSpace.rankOne ℂ
        (sphereCoherentState N (kerrZ t z₀ φ₀) (kerrPhi κ t z₀ φ₀))
        (sphereCoherentState N z₀ φ₀) =
      ∑ p : Fin (N + 1) × Fin (N + 1), (zPart p.1 p.2 z₀ *
        Complex.exp (Complex.I * (φ₀ : ℂ) * ((p.1.val : ℂ) - (p.2.val : ℂ)))) •
        InnerProductSpace.rankOne ℂ (spinBasis N p.1) (spinBasis N p.2) := fun z₀ φ₀ ↦ by
    rw [kerrZ_apply, kerrPhi_apply, kerrAmp_apply,
      rankOne_sphereCoherentState_eq_sum N z₀ (4 * κ * z₀ * t + φ₀) z₀ φ₀, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_smul]; congr 1; dsimp only [zPart]
    rw [mul_comm (Complex.exp _), mul_assoc ((sphereCoeff N p.1 z₀ : ℂ) * _), ← Complex.exp_add,
      mul_assoc ((sphereCoeff N p.1 z₀ : ℂ) * _), ← Complex.exp_add]
    congr 2; push_cast; ring
  have hz_int : ∀ φ₀ : ℝ, (∫ z₀ in (-1 : ℝ)..1, (kerrAmp N κ t z₀ φ₀) •
      InnerProductSpace.rankOne ℂ
        (sphereCoherentState N (kerrZ t z₀ φ₀) (kerrPhi κ t z₀ φ₀))
        (sphereCoherentState N z₀ φ₀)) =
      ∑ p : Fin (N + 1) × Fin (N + 1), ((∫ z₀ in (-1 : ℝ)..1, zPart p.1 p.2 z₀) *
        Complex.exp (Complex.I * (φ₀ : ℂ) * ((p.1.val : ℂ) - (p.2.val : ℂ)))) •
        InnerProductSpace.rankOne ℂ (spinBasis N p.1) (spinBasis N p.2) := fun φ₀ ↦ by
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum fun p _ ↦
      (((hzPart_cont p.1 p.2).mul continuous_const).smul continuous_const).intervalIntegrable _ _]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_mul_const]
  have hphi_int : (∫ φ₀ in (0 : ℝ)..(2 * Real.pi), ∫ z₀ in (-1 : ℝ)..1,
      (kerrAmp N κ t z₀ φ₀) •
        InnerProductSpace.rankOne ℂ
          (sphereCoherentState N (kerrZ t z₀ φ₀) (kerrPhi κ t z₀ φ₀))
          (sphereCoherentState N z₀ φ₀)) =
      ∑ p : Fin (N + 1) × Fin (N + 1), ((if p.1 = p.2 then ((2 * Real.pi : ℝ) : ℂ) else 0) *
        (∫ z₀ in (-1 : ℝ)..1, zPart p.1 p.2 z₀)) •
        InnerProductSpace.rankOne ℂ (spinBasis N p.1) (spinBasis N p.2) := by
    simp_rw [hz_int]
    rw [intervalIntegral.integral_finsetSum]; swap
    · intro p _
      exact ((continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))).smul
        continuous_const).intervalIntegrable 0 (2 * Real.pi)
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul,
      integral_exp_I_mul_sub_nat 0 (2 * Real.pi) (sub_zero _) p.1.val p.2.val]
    by_cases h12 : p.1 = p.2
    · simp [h12, mul_comm]
    · simp [h12, Fin.val_eq_val]
  rw [imfKerrPropagator_def, imfPropagator_apply, hphi_int, sum_apply, inner_smul_right, inner_sum]
  have hbasis_eval : ∀ p : Fin (N + 1) × Fin (N + 1),
      ⟪spinBasis N k', (((if p.1 = p.2 then ((2 * Real.pi : ℝ) : ℂ) else 0) *
        (∫ z₀ in (-1 : ℝ)..1, zPart p.1 p.2 z₀)) •
        InnerProductSpace.rankOne ℂ (spinBasis N p.1) (spinBasis N p.2))
          (spinBasis N k)⟫_ℂ =
      if p = (k', k) then (if k' = k then ((2 * Real.pi : ℝ) : ℂ) else 0) *
        (∫ z₀ in (-1 : ℝ)..1, zPart k' k z₀) else 0 := fun ⟨p₁, p₂⟩ ↦ by
    rw [smul_apply, InnerProductSpace.rankOne_apply, inner_smul_right, inner_smul_right,
      orthonormal_iff_ite.mp (spinBasis N).orthonormal,
      orthonormal_iff_ite.mp (spinBasis N).orthonormal]
    by_cases h1 : p₁ = k' <;> by_cases h2 : p₂ = k <;> simp [h1, h2, Prod.ext_iff, Ne.symm]
  simp_rw [hbasis_eval]
  rw [Finset.sum_eq_single (k', k) (fun p _ hp ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hp)
      (fun hk ↦ absurd (Finset.mem_univ _) hk), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  by_cases hkk : k' = k
  · rcases hkk.symm with rfl
    simp only [↓reduceIte]
    have hk_le : k.val ≤ N := Nat.le_of_lt_succ k.isLt
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hchC : (N.choose k.val : ℂ) * ((N - k.val).factorial : ℂ) * (k.val.factorial : ℂ) =
        (N.factorial : ℂ) := by
      exact_mod_cast (by rw [mul_right_comm, Nat.choose_mul_factorial_mul_factorial hk_le])
    have hpref : ((N + 1 : ℂ) / (4 * (Real.pi : ℂ))) * ((2 * (Real.pi : ℂ)) *
          ((2 : ℂ) ^ (-(N : ℂ)) * (N.choose k.val : ℂ))) = ((N + 1).factorial : ℂ) /
          ((2 : ℂ) ^ (N + 1) * ((N - k.val).factorial : ℂ) * (k.val.factorial : ℂ)) := by
      rw [Nat.factorial_succ N, pow_succ, show (2 : ℂ) ^ (-(N : ℂ)) = ((2 : ℂ) ^ N)⁻¹ from by
        rw [Complex.cpow_neg, Complex.cpow_natCast]]
      push_cast; rw [← hchC]
      field_simp [hpi, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - k.val)),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k.val),
        (pow_ne_zero N two_ne_zero : (2 : ℂ) ^ N ≠ 0)]
      ring
    have hz_eq : ∫ z₀ in (-1 : ℝ)..1, zPart k k z₀ =
        ((2 : ℂ) ^ (-(N : ℂ)) * (N.choose k.val : ℂ)) *
          Complex.exp (-Complex.I * (2 * (κ : ℂ) * (t : ℂ) * ((spinM N k : ℝ) : ℂ) ^ 2 /
            ((spinVal N : ℝ) : ℂ))) *
          ∫ z₀ in (-1 : ℝ)..1, ((1 + z₀ : ℝ) : ℂ) ^ (N - k.val) * ((1 - z₀ : ℝ) : ℂ) ^ k.val *
            Complex.exp (Complex.I * ((2 * κ * t : ℝ) : ℂ) * ((N : ℂ) / 2) *
              (((z₀ : ℂ) - (((N : ℂ) - 2 * (k.val : ℂ)) / (N : ℂ))) ^ 2)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z₀ hz₀ ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hz₀
      have hsq := congrArg ((↑) : ℝ → ℂ) (sphereCoeff_sq_on_Icc N k hz₀)
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_natCast] at hsq
      rw [show (((2 : ℝ) ^ (-(N : ℝ)) : ℝ) : ℂ) = (2 : ℂ) ^ (-(N : ℂ)) by
        rw [Complex.ofReal_cpow two_pos.le]; push_cast; rfl] at hsq
      dsimp only [zPart]; rw [hsq]
      rw [show Complex.exp (Complex.I * (κ : ℂ) * (t : ℂ) *
            ((N : ℂ) * (z₀ : ℂ) ^ 2 - 2 * ((N : ℂ) - 2 * (k.val : ℂ)) * (z₀ : ℂ))) =
          Complex.exp (-Complex.I * (2 * (κ : ℂ) * (t : ℂ) * ((spinM N k : ℝ) : ℂ) ^ 2 /
            ((spinVal N : ℝ) : ℂ))) * Complex.exp (Complex.I * ((2 * κ * t : ℝ) : ℂ) *
              ((N : ℂ) / 2) * (((z₀ : ℂ) - (((N : ℂ) - 2 * (k.val : ℂ)) / (N : ℂ))) ^ 2)) by
        rw [← Complex.exp_add]; congr 1; rw [spinM_apply, spinVal_apply]; push_cast
        field_simp [hN0]; ring]
      push_cast; ring
    rw [hz_eq, imfKernel_def]
    set I := ∫ z₀ in (-1 : ℝ)..1,
      ((1 + z₀ : ℝ) : ℂ) ^ (N - k.val) * ((1 - z₀ : ℝ) : ℂ) ^ k.val *
        Complex.exp (Complex.I * ((2 * κ * t : ℝ) : ℂ) * ((N : ℂ) / 2) *
          (((z₀ : ℂ) - (((N : ℂ) - 2 * (k.val : ℂ)) / (N : ℂ))) ^ 2))
    calc ((N + 1 : ℂ) / (4 * (Real.pi : ℂ))) * (((2 * Real.pi : ℝ) : ℂ) *
          (((2 : ℂ) ^ (-(N : ℂ)) * (N.choose k.val : ℂ)) * Complex.exp (-Complex.I *
            (2 * (κ : ℂ) * (t : ℂ) * ((spinM N k : ℝ) : ℂ) ^ 2 / ((spinVal N : ℝ) : ℂ))) * I))
        = Complex.exp (-Complex.I * (2 * (κ : ℂ) * (t : ℂ) * ((spinM N k : ℝ) : ℂ) ^ 2 /
            ((spinVal N : ℝ) : ℂ))) * ((((N + 1 : ℂ) / (4 * (Real.pi : ℂ))) *
              ((2 * (Real.pi : ℂ)) * ((2 : ℂ) ^ (-(N : ℂ)) * (N.choose k.val : ℂ)))) * I) := by
          push_cast; ring
      _ = _ := by rw [hpref]
  · simp [hkk]

/-- Action of `imfKerrPropagator` on a $\hat{J}_z$-eigenbasis vector for $N \ge 1$. -/
theorem imfKerrPropagator_spinBasis (N : ℕ) (hN : 1 ≤ N) (κ t : ℝ) (k : Fin (N + 1)) :
    imfKerrPropagator N κ t (spinBasis N k) =
      (Complex.exp (-Complex.I * (2 * κ * t * (spinM N k) ^ 2 / spinVal N)) *
        imfKernel N k (2 * κ * t)) • spinBasis N k := by
  rw [((spinBasis N).sum_repr (imfKerrPropagator N κ t (spinBasis N k))).symm]
  have hterm : ∀ k' : Fin (N + 1),
      (spinBasis N).repr (imfKerrPropagator N κ t (spinBasis N k)) k' • spinBasis N k' =
        (if k' = k then Complex.exp (-Complex.I * (2 * κ * t * (spinM N k) ^ 2 / spinVal N)) *
          imfKernel N k (2 * κ * t) else 0) • spinBasis N k' := fun k' ↦ by
    rw [spinBasis_repr, ← inner_spinBasis_left, imfKerrPropagator_matrix N hN κ t k' k]
  simp_rw [hterm, ite_smul, zero_smul]; simp

/-- At $t = 0$, `imfKerrPropagator N κ 0 = id` for all $N$ (`RESUMBIT.tex`, lines 308, 312). -/
@[simp] theorem imfKerrPropagator_zero (N : ℕ) (κ : ℝ) :
    imfKerrPropagator N κ 0 = ContinuousLinearMap.id ℂ (SpinSpace N) := by
  rw [imfKerrPropagator_def]
  exact imfPropagator_zero_eq_id N kerrZ (kerrPhi κ) (kerrAmp N κ)
    (fun _ _ ↦ rfl) (fun z₀ φ₀ ↦ by simp) (fun z₀ φ₀ ↦ by simp)

/-- At vanishing interaction $\kappa = 0$, `imfKerrPropagator N 0 t = id` for all $N$
(`RESUMBIT.tex`, Section 3.1, lines 330–335). -/
@[simp] theorem imfKerrPropagator_kappa_zero (N : ℕ) (t : ℝ) :
    imfKerrPropagator N 0 t = ContinuousLinearMap.id ℂ (SpinSpace N) := by
  rw [imfKerrPropagator_def, imfPropagator_def]
  simp only [kerrZ_apply, kerrPhi_apply, kerrAmp_apply, Complex.ofReal_zero, mul_zero, zero_mul,
    zero_add, Complex.exp_zero, one_smul]
  exact resolution_of_identity_sphere N

/-- In the trivial spin-$0$ sector ($N = 0$), `imfKerrPropagator 0 κ t = id`. -/
@[simp] theorem imfKerrPropagator_N_zero (κ t : ℝ) :
    imfKerrPropagator 0 κ t = ContinuousLinearMap.id ℂ (SpinSpace 0) := by
  rw [imfKerrPropagator_def, imfPropagator_def]
  have hsc : ∀ z φ : ℝ, sphereCoherentState 0 z φ = spinBasis 0 0 := fun z φ ↦ by
    rw [sphereCoherentState_eq_sum_sphereCoeff]; simp [sphereCoeff]
  simp only [Nat.cast_zero, zero_add, kerrAmp_apply, mul_zero, zero_mul, Complex.exp_zero,
    one_smul, kerrZ_apply, hsc, intervalIntegral.integral_const, sub_neg_eq_add, one_add_one_eq_two,
    sub_zero, ← Complex.coe_smul, Complex.ofReal_ofNat, smul_smul]
  have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (1 : ℂ) / (4 * (Real.pi : ℂ)) * (((2 * Real.pi : ℝ) : ℂ) * 2) = 1 by
    push_cast; field_simp [hpi]; norm_num, one_smul]
  simpa using sum_rankOne_spinBasis 0

/-- Large-$j$ interior saddle-point ratio $U^{\mathrm{IMF}}_{k,k} / U^{\mathrm{True}}_{k,k}
\to (1 - 2\mathrm{i}\kappa t (1 - B^2))^{-1/2}$ for $m/j \to B \in (-1, 1)$ (`RESUMBIT.tex`, line
342 `\label{UIMlargejapprox}`; Appendix D `\label{app-saddle}`, lines 744–785). -/
theorem tendsto_imfKerrPropagator_interior_matrix {B : ℝ} (hB : B ∈ Set.Ioo (-1 : ℝ) 1)
    (kseq : ∀ N : ℕ, Fin (N + 1))
    (hk_lim : Tendsto (fun N : ℕ ↦ spinM N (kseq N) / spinVal N) atTop (𝓝 B)) (κ t : ℝ) :
    Tendsto (fun N : ℕ ↦
        ⟪spinBasis N (kseq N), imfKerrPropagator N κ t (spinBasis N (kseq N))⟫_ℂ /
          ⟪spinBasis N (kseq N), trueKerrPropagator N κ t (spinBasis N (kseq N))⟫_ℂ) atTop
      (𝓝 ((1 - 2 * Complex.I * (κ : ℂ) * (t : ℂ) * (1 - (B : ℂ) ^ 2)) ^ (-1 / 2 : ℂ))) := by
  have hm_le : ∀ᶠ N in atTop, (kseq N).val ≤ N :=
    Eventually.of_forall fun N ↦ Nat.le_of_lt_succ (kseq N).isLt
  have hm_lim :
      Tendsto (fun N : ℕ ↦ ((N : ℝ) - 2 * ((kseq N).val : ℝ)) / (N : ℝ)) atTop (𝓝 B) := by
    refine hk_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [spinM_apply, spinVal_apply]; field_simp
  have hker := tendsto_imfKernel_interior hB hm_le hm_lim (2 * κ * t)
  rw [show (1 - Complex.I * ((2 * κ * t : ℝ) : ℂ) * (1 - (B : ℂ) ^ 2)) ^ (-1 / 2 : ℂ) =
      (1 - 2 * Complex.I * (κ : ℂ) * (t : ℂ) * (1 - (B : ℂ) ^ 2)) ^ (-1 / 2 : ℂ) by
    push_cast; ring_nf] at hker
  refine hker.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [imfKerrPropagator_matrix N hN κ t (kseq N) (kseq N),
    trueKerrPropagator_matrix N κ t (kseq N) (kseq N)]
  simp only [↓reduceIte]; exact (mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)).symm

/-- Large-$j$ pole limit $U^{\mathrm{IMF}}_{k,k} / U^{\mathrm{True}}_{k,k} \to 1$ at both the
north pole ($k = 0$, $m = j$) and the south pole ($k = N$, $m = -j$) (`RESUMBIT.tex`, line 342;
Appendix D `\label{app-saddle}`, lines 788–801). -/
theorem tendsto_imfKerrPropagator_pole_matrix (κ t : ℝ) :
    Tendsto (fun N : ℕ ↦ ⟪spinBasis N 0, imfKerrPropagator N κ t (spinBasis N 0)⟫_ℂ /
        ⟪spinBasis N 0, trueKerrPropagator N κ t (spinBasis N 0)⟫_ℂ) atTop (𝓝 1) ∧
    Tendsto (fun N : ℕ ↦
        ⟪spinBasis N (Fin.last N), imfKerrPropagator N κ t (spinBasis N (Fin.last N))⟫_ℂ /
          ⟪spinBasis N (Fin.last N), trueKerrPropagator N κ t (spinBasis N (Fin.last N))⟫_ℂ)
      atTop (𝓝 1) := by
  constructor
  · refine (tendsto_imfKernel_top (2 * κ * t)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [imfKerrPropagator_matrix N hN κ t 0 0, trueKerrPropagator_matrix N κ t 0 0]
    simp only [↓reduceIte, Fin.val_zero]
    exact (mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)).symm
  · refine (tendsto_imfKernel_bot (2 * κ * t)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [imfKerrPropagator_matrix N hN κ t (Fin.last N) (Fin.last N),
      trueKerrPropagator_matrix N κ t (Fin.last N) (Fin.last N)]
    simp only [↓reduceIte, Fin.val_last]
    exact (mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)).symm

private noncomputable def imfKernelWeight (N k : ℕ) (z₀ : ℝ) : ℝ :=
  (((N + 1).factorial : ℝ) /
      ((2 : ℝ) ^ (N + 1) * ((N - k).factorial : ℝ) * (k.factorial : ℝ))) *
    ((1 + z₀) ^ (N - k) * (1 - z₀) ^ k)

private lemma imfKernel_eq_integral_weight (N k : ℕ) (A : ℝ) :
    imfKernel N k A = ∫ z₀ in (-1 : ℝ)..1, (imfKernelWeight N k z₀ : ℂ) *
      Complex.exp (Complex.I * ((A * ((N : ℝ) / 2) *
        (z₀ - ((N : ℝ) - 2 * (k : ℝ)) / (N : ℝ)) ^ 2 : ℝ) : ℂ)) := by
  rw [imfKernel_def, show ((N + 1).factorial : ℂ) /
      ((2 : ℂ) ^ (N + 1) * ((N - k).factorial : ℂ) * (k.factorial : ℂ)) =
      (((N + 1).factorial : ℝ) / ((2 : ℝ) ^ (N + 1) * ((N - k).factorial : ℝ) *
        (k.factorial : ℝ)) : ℝ) by push_cast; rfl, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun z₀ _ ↦ by dsimp only [imfKernelWeight]; push_cast; ring

private lemma integral_imfKernelWeight_eq_one (N k : ℕ) (hk : k ≤ N) :
    ∫ z₀ in (-1 : ℝ)..1, imfKernelWeight N k z₀ = 1 := by
  have h0 := congrArg Complex.re (imfKernel_zero N k hk)
  rw [imfKernel_eq_integral_weight N k 0, Complex.one_re,
    show (∫ z₀ in (-1 : ℝ)..1, (imfKernelWeight N k z₀ : ℂ) * Complex.exp (Complex.I *
        (((0 : ℝ) * ((N : ℝ) / 2) * (z₀ - ((N : ℝ) - 2 * (k : ℝ)) / (N : ℝ)) ^ 2 : ℝ) : ℂ))) =
      ((∫ z₀ in (-1 : ℝ)..1, imfKernelWeight N k z₀ : ℝ) : ℂ) from by
      rw [← intervalIntegral.integral_ofReal]
      exact intervalIntegral.integral_congr fun z₀ _ ↦ by simp,
    Complex.ofReal_re] at h0
  exact h0

/-- Non-expansiveness of the Beta-phase integral `‖imfKernel N k A‖ ≤ 1` for `k ≤ N`. -/
theorem norm_imfKernel_le_one (N k : ℕ) (hk : k ≤ N) (A : ℝ) : ‖imfKernel N k A‖ ≤ 1 := by
  rw [imfKernel_eq_integral_weight N k A]
  refine (intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (by norm_num : (-1 : ℝ) ≤ 1)).trans_eq ?_
  rw [intervalIntegral.integral_congr (fun z₀ hz₀ ↦ by
    dsimp only
    rw [Set.uIcc_of_le (by norm_num)] at hz₀
    have hw_nn : 0 ≤ imfKernelWeight N k z₀ := mul_nonneg (by positivity)
      (mul_nonneg (pow_nonneg (by linarith [hz₀.1]) _) (pow_nonneg (by linarith [hz₀.2]) _))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw_nn,
      mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one] :
    Set.EqOn (fun z₀ ↦ ‖(imfKernelWeight N k z₀ : ℂ) * Complex.exp (Complex.I *
        ((A * ((N : ℝ) / 2) * (z₀ - ((N : ℝ) - 2 * (k : ℝ)) / (N : ℝ)) ^ 2 : ℝ) : ℂ))‖)
      (imfKernelWeight N k) _)]
  exact integral_imfKernelWeight_eq_one N k hk

/-- Strict modulus decay `‖imfKernel N k A‖ < 1` for all `1 ≤ N`, `k ≤ N`, and nonzero
interaction parameter `A ≠ 0` (`RESUMBIT.tex`, Section 3.1, lines 346 and 364). -/
theorem norm_imfKernel_lt_one (N k : ℕ) (hN : 1 ≤ N) (hk : k ≤ N)
    {A : ℝ} (hA : A ≠ 0) : ‖imfKernel N k A‖ < 1 := by
  refine lt_of_le_of_ne (norm_imfKernel_le_one N k hk A) fun hnorm1 ↦ ?_
  let B : ℝ := ((N : ℝ) - 2 * (k : ℝ)) / (N : ℝ)
  let θ : ℝ → ℝ := fun z₀ ↦ A * ((N : ℝ) / 2) * (z₀ - B) ^ 2
  have hw_cont : Continuous (imfKernelWeight N k) := by unfold imfKernelWeight; fun_prop
  have hw_pos : ∀ z₀ ∈ Set.Ioo (-1 : ℝ) 1, 0 < imfKernelWeight N k z₀ := fun z₀ hz₀ ↦
    mul_pos (by positivity) (mul_pos (pow_pos (by linarith [hz₀.1]) _)
      (pow_pos (by linarith [hz₀.2]) _))
  have hw_nn : ∀ z₀ ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ imfKernelWeight N k z₀ := fun z₀ hz₀ ↦
    mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (by linarith [hz₀.1]) _)
      (pow_nonneg (by linarith [hz₀.2]) _))
  let u : ℂ := star (imfKernel N k A)
  have hu_norm : ‖u‖ = 1 := by simp [u, hnorm1]
  have hu_mul : (u * imfKernel N k A).re = 1 := by
    have hmul : u * imfKernel N k A = ((‖imfKernel N k A‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [u]; rw [← starRingEnd_apply, Complex.conj_mul']; norm_cast
    rw [hmul, hnorm1, one_pow, Complex.ofReal_one, Complex.one_re]
  let f : ℝ → ℂ := fun z₀ ↦
    (imfKernelWeight N k z₀ : ℂ) * (u * Complex.exp (Complex.I * (θ z₀ : ℂ)))
  have hf_cont : Continuous f := by dsimp only [f, imfKernelWeight, θ]; fun_prop
  have hu_int : (u * imfKernel N k A).re = ∫ z₀ in (-1 : ℝ)..1, (f z₀).re := by
    rw [imfKernel_eq_integral_weight N k A, ← intervalIntegral.integral_const_mul,
      show (∫ z₀ in (-1 : ℝ)..1, u * ((imfKernelWeight N k z₀ : ℂ) * Complex.exp (Complex.I *
          ((A * ((N : ℝ) / 2) * (z₀ - ((N : ℝ) - 2 * (k : ℝ)) / (N : ℝ)) ^ 2 : ℝ) : ℂ)))) =
        ∫ z₀ in (-1 : ℝ)..1, f z₀ from
      intervalIntegral.integral_congr fun z₀ _ ↦ by dsimp only [f, θ, B]; ring]
    exact (Complex.reCLM.intervalIntegral_comp_comm (hf_cont.intervalIntegrable (-1) 1)).symm
  have hre_cont : Continuous fun z₀ ↦ (f z₀).re := Complex.continuous_re.comp hf_cont
  let g : ℝ → ℝ := fun z₀ ↦ imfKernelWeight N k z₀ - (f z₀).re
  have hg_cont : Continuous g := hw_cont.sub hre_cont
  have hg_eq : ∀ z₀, g z₀ =
      imfKernelWeight N k z₀ * (1 - (u * Complex.exp (Complex.I * (θ z₀ : ℂ))).re) := fun z₀ ↦ by
    dsimp only [g, f]; simp [Complex.mul_re]; ring
  have hg_int : ∫ z₀ in (-1 : ℝ)..1, g z₀ = 0 := by
    change ∫ z₀ in (-1 : ℝ)..1, (imfKernelWeight N k z₀ - (f z₀).re) = 0
    rw [intervalIntegral.integral_sub (hw_cont.intervalIntegrable _ _)
      (hre_cont.intervalIntegrable _ _), integral_imfKernelWeight_eq_one N k hk, ← hu_int, hu_mul,
      sub_self]
  have hge_ae : 0 ≤ᵐ[volume.restrict (Set.Ioc (-1 : ℝ) 1 ∪ Set.Ioc 1 (-1 : ℝ))] g := by
    rw [show Set.Ioc (-1 : ℝ) 1 ∪ Set.Ioc (1 : ℝ) (-1) = Set.Ioc (-1 : ℝ) 1 by
        rw [Set.Ioc_eq_empty (by norm_num : ¬ (1 : ℝ) < -1), Set.union_empty],
      Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun z₀ hz₀ ↦ ?_
    rw [hg_eq]
    exact mul_nonneg (hw_nn z₀ ⟨hz₀.1.le, hz₀.2⟩) (sub_nonneg.mpr <|
      (Complex.re_le_norm _).trans_eq <| by
        rw [norm_mul, hu_norm, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one])
  have hae0 := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hge_ae
    (hg_cont.intervalIntegrable (-1) 1)).mp hg_int
  have hconst_one : ∀ z₀ ∈ Set.Ioo (-1 : ℝ) 1,
      u * Complex.exp (Complex.I * (θ z₀ : ℂ)) = 1 := fun z₀ hz₀ ↦ by
    have hg0 : g z₀ = 0 := by
      by_contra hne
      let U : Set ℝ := Set.Ioo (-1 : ℝ) 1 ∩ {x : ℝ | g x ≠ 0}
      have hU_open : IsOpen U := isOpen_Ioo.inter (isOpen_ne_fun hg_cont continuous_const)
      have hres : volume.restrict (Set.Ioc (-1 : ℝ) 1 ∪ Set.Ioc 1 (-1 : ℝ)) U = 0 :=
        measure_mono_null Set.inter_subset_right (ae_iff.mp hae0)
      rw [Measure.restrict_apply hU_open.measurableSet,
        Set.inter_eq_left.mpr fun x hx ↦ Or.inl ⟨hx.1.1, hx.1.2.le⟩] at hres
      exact (not_le_of_gt (hU_open.measure_pos volume ⟨z₀, hz₀, hne⟩)) hres.le
    have hre1 : (u * Complex.exp (Complex.I * (θ z₀ : ℂ))).re = 1 := by
      rw [hg_eq] at hg0
      rcases mul_eq_zero.mp hg0 with hw0 | h10
      · exact absurd hw0 (hw_pos z₀ hz₀).ne'
      · linarith
    have hn1 : ‖u * Complex.exp (Complex.I * (θ z₀ : ℂ))‖ ^ 2 = 1 := by
      rw [norm_mul, hu_norm, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]; norm_num
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre1] at hn1
    exact Complex.ext hre1 (by nlinarith : (u * Complex.exp (Complex.I * (θ z₀ : ℂ))).im = 0)
  have hB_eq : ∀ z₀ ∈ Set.Ioo (-1 : ℝ) 1, z₀ = B := fun z₀ hz₀ ↦ by
    let F : ℝ → ℂ := fun z ↦ u * Complex.exp (Complex.I * (θ z : ℂ))
    have hθ_deriv : HasDerivAt θ (A * (N : ℝ) * (z₀ - B)) z₀ := by
      convert (((hasDerivAt_pow 2 (z₀ - B)).comp z₀ ((hasDerivAt_id z₀).sub_const B)).const_mul
        (A * ((N : ℝ) / 2))) using 1
      · ext z; simp [θ]
      · ring
    have hF_deriv : HasDerivAt F (u * Complex.exp (Complex.I * (θ z₀ : ℂ)) *
        (Complex.I * ((A * (N : ℝ) * (z₀ - B) : ℝ) : ℂ))) z₀ := by
      convert ((hθ_deriv.ofReal_comp.const_mul Complex.I).cexp).const_mul u using 1; ring
    have heq0 := hF_deriv.unique ((hasDerivAt_const z₀ (1 : ℂ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hz₀.1 hz₀.2) hconst_one))
    rw [hconst_one z₀ hz₀, one_mul, mul_eq_zero] at heq0
    rcases heq0 with hI | hreal0
    · exact absurd hI Complex.I_ne_zero
    · have hR : A * (N : ℝ) * (z₀ - B) = 0 := Complex.ofReal_eq_zero.mp hreal0
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hzB : z₀ - B = 0 := (mul_eq_zero.mp hR).resolve_left (mul_ne_zero hA hN0)
      exact sub_eq_zero.mp hzB
  linarith [hB_eq (1 / 2 : ℝ) (by norm_num), hB_eq (-1 / 2 : ℝ) (by norm_num)]

/-- Strict norm decay `‖imfKerrPropagator N κ t (spinBasis N k₁)‖ < 1` for `2 ≤ N`, `κ * t ≠ 0`,
and `k₁ = ⟨1, _⟩` (`RESUMBIT.tex`, Section 3.1, lines 346 and 364). -/
theorem norm_imfKerrPropagator_lt_one (N : ℕ) (hN : 2 ≤ N) {κ t : ℝ} (hkt : κ * t ≠ 0) :
    ‖imfKerrPropagator N κ t (spinBasis N ⟨1, by omega⟩)‖ < 1 := by
  let k₁ : Fin (N + 1) := ⟨1, by omega⟩
  rw [imfKerrPropagator_spinBasis N (by omega) κ t k₁, norm_smul,
    (spinBasis N).orthonormal.norm_eq_one, mul_one, norm_mul,
    show -Complex.I * (2 * (κ : ℂ) * (t : ℂ) * ((spinM N k₁ : ℝ) : ℂ) ^ 2 /
        ((spinVal N : ℝ) : ℂ)) =
      ((-(2 * κ * t * (spinM N k₁) ^ 2 / spinVal N) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, mul_assoc]
  exact norm_imfKernel_lt_one N 1 (by omega) (by omega) (mul_ne_zero two_ne_zero hkt)

/-- Non-unitarity of the Kerr IMF propagator: `imfKerrPropagator N κ t` is not an isometry for
`2 ≤ N` and `κ * t ≠ 0` (`RESUMBIT.tex`, Section 3.1, lines 346 and 364). -/
theorem imfKerrPropagator_not_isometry (N : ℕ) (hN : 2 ≤ N) {κ t : ℝ} (hkt : κ * t ≠ 0) :
    ¬ Isometry (imfKerrPropagator N κ t) := by
  intro hiso
  have hnorm := hiso.norm_map_of_map_zero (map_zero (imfKerrPropagator N κ t))
    (spinBasis N ⟨1, by omega⟩)
  rw [(spinBasis N).orthonormal.norm_eq_one] at hnorm
  exact (norm_imfKerrPropagator_lt_one N hN hkt).ne hnorm

/-- Strict asymptotic modulus decay
`‖(1 - 2 i κ t (1 - B²))^(-1/2)‖ < 1` for `B ∈ (-1, 1)` and `κ * t ≠ 0` (`RESUMBIT.tex`, line
342 `\label{UIMlargejapprox}`, line 346). -/
theorem norm_asymptotic_imf_factor_lt_one {B : ℝ} (hB : B ∈ Set.Ioo (-1 : ℝ) 1)
    {κ t : ℝ} (hkt : κ * t ≠ 0) :
    ‖(1 - 2 * Complex.I * (κ : ℂ) * (t : ℂ) * (1 - (B : ℂ) ^ 2)) ^ (-1 / 2 : ℂ)‖ < 1 := by
  let r : ℝ := -2 * κ * t * (1 - B ^ 2)
  let w : ℂ := 1 - 2 * Complex.I * (κ : ℂ) * (t : ℂ) * (1 - (B : ℂ) ^ 2)
  have hw_eq : w = 1 + (r : ℂ) * Complex.I := by dsimp only [w, r]; push_cast; ring
  have hw_re : w.re = 1 := by rw [hw_eq]; simp [Complex.add_re, Complex.mul_re]
  have hw_im : w.im = r := by rw [hw_eq]; simp [Complex.add_im, Complex.mul_im]
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hw_re; norm_num at hw_re
  have hr_ne : r ≠ 0 := by
    rw [show r = (-2 * (κ * t)) * (1 - B ^ 2) by dsimp only [r]; ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hkt) (by nlinarith [hB.1, hB.2] : 1 - B ^ 2 ≠ 0)
  have hnorm_sq : 1 < ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hw_re, hw_im]
    nlinarith [sq_pos_of_ne_zero hr_ne]
  rw [show (1 - 2 * Complex.I * (κ : ℂ) * (t : ℂ) * (1 - (B : ℂ) ^ 2)) = w from rfl,
    Complex.norm_cpow_of_ne_zero hw_ne, show (-1 / 2 : ℂ).im = 0 by norm_num, mul_zero,
    Real.exp_zero, div_one, show (-1 / 2 : ℂ).re = (-1 / 2 : ℝ) by norm_num]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by nlinarith [norm_nonneg w]) (by norm_num)

/-! ### 3. Spherical Gauss-Legendre Quadrature Discretization -/

/-- Gauss–Legendre polar nodes $z_i \in (-1, 1)$ mapped from `Quadrature.gaussLegendreUnitNodes`
on $(0, 1)$ (Section 3.2, `RESUMBIT.tex`, line 372). -/
def sphereGLNodes (M_z : ℕ) (i : Fin (M_z + 1)) : ℝ :=
  2 * Quadrature.gaussLegendreUnitNodes M_z i - 1

theorem sphereGLNodes_def (M_z : ℕ) :
    sphereGLNodes M_z = fun i ↦ 2 * Quadrature.gaussLegendreUnitNodes M_z i - 1 := by
  unfold sphereGLNodes; rfl

@[simp] theorem sphereGLNodes_apply (M_z : ℕ) (i : Fin (M_z + 1)) :
    sphereGLNodes M_z i = 2 * Quadrature.gaussLegendreUnitNodes M_z i - 1 := by
  rw [sphereGLNodes_def]

theorem sphereGLNodes_mem_Ioo (M_z : ℕ) (i : Fin (M_z + 1)) :
    sphereGLNodes M_z i ∈ Set.Ioo (-1 : ℝ) 1 := by
  have h := Quadrature.gaussLegendreUnitNodes_mem_Ioo M_z i
  rw [sphereGLNodes_apply]; exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem sphereGLNodes_mem_Icc (M_z : ℕ) (i : Fin (M_z + 1)) :
    sphereGLNodes M_z i ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (sphereGLNodes_mem_Ioo M_z i)

theorem strictMono_sphereGLNodes (M_z : ℕ) : StrictMono (sphereGLNodes M_z) := fun _ _ h ↦ by
  simp only [sphereGLNodes_apply]; linarith [Quadrature.strictMono_gaussLegendreUnitNodes M_z h]

/-- Gauss–Legendre polar weights on $[-1, 1]$ mapped from `Quadrature.gaussLegendreUnitRule`
(Section 3.2, `RESUMBIT.tex`, line 372). -/
def sphereGLWeights (M_z : ℕ) (i : Fin (M_z + 1)) : ℝ :=
  2 * (Quadrature.gaussLegendreUnitRule M_z).weights i

theorem sphereGLWeights_def (M_z : ℕ) :
    sphereGLWeights M_z = fun i ↦ 2 * (Quadrature.gaussLegendreUnitRule M_z).weights i := by
  unfold sphereGLWeights; rfl

@[simp] theorem sphereGLWeights_apply (M_z : ℕ) (i : Fin (M_z + 1)) :
    sphereGLWeights M_z i = 2 * (Quadrature.gaussLegendreUnitRule M_z).weights i := by
  rw [sphereGLWeights_def]

theorem sphereGLWeights_pos (M_z : ℕ) (i : Fin (M_z + 1)) : 0 < sphereGLWeights M_z i := by
  rw [sphereGLWeights_apply]
  exact mul_pos two_pos (Quadrature.isPositive_gaussLegendreUnitRule M_z i)

theorem sum_sphereGLWeights (M_z : ℕ) :
    ∑ i : Fin (M_z + 1), sphereGLWeights M_z i = 2 := by
  simp_rw [sphereGLWeights_apply, ← Finset.mul_sum,
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule M_z).sum_weights, mul_one]

/-- Equispaced azimuthal quadrature grid $\phi_l = \frac{2\pi l}{M_\phi + 1}$ on $[0, 2\pi)$
(Section 3.2, `RESUMBIT.tex`, line 372). -/
def azGridNode (M_phi : ℕ) (l : Fin (M_phi + 1)) : ℝ :=
  2 * Real.pi * (l.val : ℝ) / ((M_phi : ℝ) + 1)

theorem azGridNode_def (M_phi : ℕ) :
    azGridNode M_phi = fun l ↦ 2 * Real.pi * (l.val : ℝ) / ((M_phi : ℝ) + 1) := by
  unfold azGridNode; rfl

@[simp] theorem azGridNode_apply (M_phi : ℕ) (l : Fin (M_phi + 1)) :
    azGridNode M_phi l = 2 * Real.pi * (l.val : ℝ) / ((M_phi : ℝ) + 1) := by rw [azGridNode_def]

/-- Spherical Gauss–Legendre × equispaced azimuthal quadrature discretization of the IMF propagator
(Section 3.2, `RESUMBIT.tex`, line 372). -/
def imfPropagatorQuad (N M_z M_phi : ℕ) (z φ : ℝ → ℝ → ℝ → ℝ)
    (c : ℝ → ℝ → ℝ → ℂ) (t : ℝ) : SpinSpace N →L[ℂ] SpinSpace N :=
  (((N + 1 : ℂ) / (2 * ((M_phi : ℂ) + 1))) •
    ∑ l : Fin (M_phi + 1), ∑ i : Fin (M_z + 1),
      (sphereGLWeights M_z i : ℂ) • (c t (sphereGLNodes M_z i) (azGridNode M_phi l)) •
        InnerProductSpace.rankOne ℂ
          (sphereCoherentState N (z t (sphereGLNodes M_z i) (azGridNode M_phi l))
            (φ t (sphereGLNodes M_z i) (azGridNode M_phi l)))
          (sphereCoherentState N (sphereGLNodes M_z i) (azGridNode M_phi l)))

theorem imfPropagatorQuad_def (N M_z M_phi : ℕ) (z φ : ℝ → ℝ → ℝ → ℝ)
    (c : ℝ → ℝ → ℝ → ℂ) (t : ℝ) :
    imfPropagatorQuad N M_z M_phi z φ c t =
      (((N + 1 : ℂ) / (2 * ((M_phi : ℂ) + 1))) •
        ∑ l : Fin (M_phi + 1), ∑ i : Fin (M_z + 1),
          (sphereGLWeights M_z i : ℂ) • (c t (sphereGLNodes M_z i) (azGridNode M_phi l)) •
            InnerProductSpace.rankOne ℂ
              (sphereCoherentState N (z t (sphereGLNodes M_z i) (azGridNode M_phi l))
                (φ t (sphereGLNodes M_z i) (azGridNode M_phi l)))
              (sphereCoherentState N (sphereGLNodes M_z i) (azGridNode M_phi l))) := by
  unfold imfPropagatorQuad; rfl

theorem imfPropagatorQuad_apply (N M_z M_phi : ℕ) (z φ : ℝ → ℝ → ℝ → ℝ)
    (c : ℝ → ℝ → ℝ → ℂ) (t : ℝ) (ψ : SpinSpace N) :
    imfPropagatorQuad N M_z M_phi z φ c t ψ =
      ((N + 1 : ℂ) / (2 * ((M_phi : ℂ) + 1))) •
        (∑ l : Fin (M_phi + 1), ∑ i : Fin (M_z + 1),
          (sphereGLWeights M_z i : ℂ) • (c t (sphereGLNodes M_z i) (azGridNode M_phi l)) •
            InnerProductSpace.rankOne ℂ
              (sphereCoherentState N (z t (sphereGLNodes M_z i) (azGridNode M_phi l))
                (φ t (sphereGLNodes M_z i) (azGridNode M_phi l)))
              (sphereCoherentState N (sphereGLNodes M_z i) (azGridNode M_phi l))) ψ := by
  rw [imfPropagatorQuad_def, smul_apply]

/-- Exactness of `(sphereGLNodes M_z, sphereGLWeights M_z)` on `[-1, 1]` for polynomials of
degree `≤ 2 * M_z + 1`. -/
theorem sphereGL_eval_poly_eq_integral (M_z : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ 2 * M_z + 1) :
    ∑ i : Fin (M_z + 1), sphereGLWeights M_z i * p.eval (sphereGLNodes M_z i) =
      ∫ z in (-1 : ℝ)..1, p.eval z := by
  have hex := (Quadrature.isExactOfDegree_gaussLegendreUnitRule M_z).evalInterval_poly (-1 : ℝ) 2 hp
  rw [Quadrature.UnitRule.evalInterval_apply, smul_eq_mul, Finset.mul_sum,
    show (-1 : ℝ) + 2 = 1 by norm_num] at hex
  rw [← hex]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sphereGLWeights_apply, sphereGLNodes_apply, Quadrature.gaussLegendreUnitRule_nodes,
    smul_eq_mul]; ring_nf

/-- Discrete azimuthal orthogonality on the equispaced `(M_phi + 1)`-point grid for `N ≤ M_phi`. -/
theorem azGrid_exp_sum {N M_phi : ℕ} (hNM : N ≤ M_phi) (k k' : Fin (N + 1)) :
    ∑ l : Fin (M_phi + 1),
        Complex.exp (Complex.I * (azGridNode M_phi l : ℂ) * ((k.val : ℂ) - (k'.val : ℂ))) =
      if k = k' then ((M_phi : ℂ) + 1) else 0 := by
  by_cases hkk : k = k'
  · subst hkk; simp
  · simp only [hkk, ↓reduceIte]
    let ω : ℂ := Complex.exp
      (Complex.I * (2 * (Real.pi : ℂ) * ((k.val : ℂ) - (k'.val : ℂ)) / ((M_phi : ℂ) + 1)))
    have hsum : (∑ l : Fin (M_phi + 1), Complex.exp
        (Complex.I * (azGridNode M_phi l : ℂ) * ((k.val : ℂ) - (k'.val : ℂ)))) =
        ∑ l ∈ Finset.range (M_phi + 1), ω ^ l := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [ω]; rw [← Complex.exp_nat_mul, azGridNode_apply]; congr 1; push_cast; ring
    have hpow : ω ^ (M_phi + 1) = 1 := by
      have hM : ((M_phi : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero M_phi
      dsimp only [ω]
      rw [← Complex.exp_nat_mul, show ((M_phi + 1 : ℕ) : ℂ) * (Complex.I * (2 * (Real.pi : ℂ) *
            ((k.val : ℂ) - (k'.val : ℂ)) / ((M_phi : ℂ) + 1))) =
          (((k.val : ℤ) - (k'.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; field_simp [hM],
        Complex.exp_int_mul_two_pi_mul_I]
    have hω_ne : ω ≠ 1 := fun h1 ↦ by
      rcases Complex.exp_eq_one_iff.mp h1 with ⟨n, hn⟩
      have hθ : (2 * Real.pi * ((k.val : ℝ) - (k'.val : ℝ)) / ((M_phi : ℝ) + 1) : ℂ) =
          (n : ℂ) * (2 * Real.pi) := mul_left_cancel₀ Complex.I_ne_zero (by
        calc Complex.I * (2 * (Real.pi : ℂ) * ((k.val : ℂ) - (k'.val : ℂ)) / ((M_phi : ℂ) + 1))
            = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
          _ = Complex.I * ((n : ℂ) * (2 * Real.pi)) := by ring)
      have hθR : 2 * Real.pi * ((k.val : ℝ) - (k'.val : ℝ)) / ((M_phi : ℝ) + 1) =
          (n : ℝ) * (2 * Real.pi) := by exact_mod_cast hθ
      have hdiv : ((k.val : ℝ) - (k'.val : ℝ)) / ((M_phi : ℝ) + 1) = (n : ℝ) := by
        have hpi : 2 * Real.pi ≠ 0 := by positivity
        field_simp [hpi] at hθR ⊢; linarith
      have hk1 : (k.val : ℝ) ≤ (M_phi : ℝ) := by
        exact_mod_cast (Nat.le_of_lt_succ k.isLt).trans hNM
      have hk2 : (k'.val : ℝ) ≤ (M_phi : ℝ) := by
        exact_mod_cast (Nat.le_of_lt_succ k'.isLt).trans hNM
      have hlt : |((k.val : ℝ) - (k'.val : ℝ)) / ((M_phi : ℝ) + 1)| < 1 := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (M_phi : ℝ) + 1),
          div_lt_one (by positivity), abs_lt]
        constructor <;> linarith
      rw [hdiv] at hlt
      have hn0 : n = 0 := by
        have h1 : (-1 : ℤ) < n := by exact_mod_cast (abs_lt.mp hlt).1
        have h2 : n < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hlt).2
        omega
      rw [hn0, Int.cast_zero, div_eq_zero_iff] at hdiv
      rcases hdiv with hsub | hden
      · exact hkk (Fin.ext (Nat.cast_injective (sub_eq_zero.mp hsub)))
      · linarith [show (0 : ℝ) < (M_phi : ℝ) + 1 by positivity]
    have hmul := geom_sum_mul ω (M_phi + 1)
    rw [hpow, sub_self, mul_eq_zero] at hmul
    exact hmul.elim (fun h0 ↦ hsum.trans h0) (fun h0 ↦ absurd (sub_eq_zero.mp h0) hω_ne)

/-- Exact discrete resolution of the identity: for `N ≤ 2 * M_z + 1` and `N ≤ M_phi`, at `t = 0`
with identity flow, `imfPropagatorQuad` equals `ContinuousLinearMap.id ℂ (SpinSpace N)`
exactly (Section 3.2, `RESUMBIT.tex`, line 372). -/
theorem imfPropagatorQuad_zero_eq_id {N M_z M_phi : ℕ} (hNz : N ≤ 2 * M_z + 1) (hNp : N ≤ M_phi)
    (z φ : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ → ℂ)
    (hz : ∀ z₀ φ₀, z 0 z₀ φ₀ = z₀) (hφ : ∀ z₀ φ₀, φ 0 z₀ φ₀ = φ₀)
    (hc : ∀ z₀ φ₀, c 0 z₀ φ₀ = 1) :
    imfPropagatorQuad N M_z M_phi z φ c 0 = ContinuousLinearMap.id ℂ (SpinSpace N) := by
  rw [imfPropagatorQuad_def]; simp only [hz, hφ, hc, one_smul]
  have hexpand : ∀ i : Fin (M_z + 1), ∀ l : Fin (M_phi + 1), (sphereGLWeights M_z i : ℂ) •
      InnerProductSpace.rankOne ℂ
        (sphereCoherentState N (sphereGLNodes M_z i) (azGridNode M_phi l))
        (sphereCoherentState N (sphereGLNodes M_z i) (azGridNode M_phi l)) =
      ∑ p : Fin (N + 1) × Fin (N + 1), ((sphereGLWeights M_z i : ℂ) *
        ((sphereCoeff N p.1 (sphereGLNodes M_z i) : ℂ) *
          (sphereCoeff N p.2 (sphereGLNodes M_z i) : ℂ)) * Complex.exp (Complex.I *
          (azGridNode M_phi l : ℂ) * ((p.1.val : ℂ) - (p.2.val : ℂ)))) •
        InnerProductSpace.rankOne ℂ (spinBasis N p.1) (spinBasis N p.2) := fun i l ↦ by
    rw [rankOne_sphereCoherentState_eq_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [smul_smul]; congr 1; ring_nf
  simp_rw [hexpand]; rw [Finset.sum_comm]
  have hsum_swap :
      (∑ i : Fin (M_z + 1), ∑ l : Fin (M_phi + 1), ∑ p : Fin (N + 1) × Fin (N + 1),
        ((sphereGLWeights M_z i : ℂ) * ((sphereCoeff N p.1 (sphereGLNodes M_z i) : ℂ) *
          (sphereCoeff N p.2 (sphereGLNodes M_z i) : ℂ)) * Complex.exp (Complex.I *
            (azGridNode M_phi l : ℂ) * ((p.1.val : ℂ) - (p.2.val : ℂ)))) •
          InnerProductSpace.rankOne ℂ (spinBasis N p.1) (spinBasis N p.2)) =
      ∑ p : Fin (N + 1) × Fin (N + 1), ((∑ i : Fin (M_z + 1), (sphereGLWeights M_z i : ℂ) *
          ((sphereCoeff N p.1 (sphereGLNodes M_z i) : ℂ) *
            (sphereCoeff N p.2 (sphereGLNodes M_z i) : ℂ))) * (∑ l : Fin (M_phi + 1),
          Complex.exp (Complex.I * (azGridNode M_phi l : ℂ) * ((p.1.val : ℂ) - (p.2.val : ℂ))))) •
        InnerProductSpace.rankOne ℂ (spinBasis N p.1) (spinBasis N p.2) := by
    conv_lhs => enter [2, i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp_rw [← Finset.sum_smul]; congr 1
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hsum_swap]; simp_rw [azGrid_exp_sum hNp]; rw [Fintype.sum_prod_type]
  have hcollapse : (∑ k : Fin (N + 1), ∑ k' : Fin (N + 1), ((∑ i : Fin (M_z + 1),
      (sphereGLWeights M_z i : ℂ) * ((sphereCoeff N k (sphereGLNodes M_z i) : ℂ) *
        (sphereCoeff N k' (sphereGLNodes M_z i) : ℂ))) *
      (if k = k' then ((M_phi : ℂ) + 1) else 0)) •
        InnerProductSpace.rankOne ℂ (spinBasis N k) (spinBasis N k')) =
      ∑ k : Fin (N + 1), ((2 * ((M_phi : ℂ) + 1)) / (N + 1 : ℂ)) •
        InnerProductSpace.rankOne ℂ (spinBasis N k) (spinBasis N k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k (fun k' _ hne ↦ by simp [Ne.symm hne])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp only [↓reduceIte]; congr 1
    have hpoly_val : ∑ i : Fin (M_z + 1), sphereGLWeights M_z i *
        (sphereCoeff N k (sphereGLNodes M_z i) * sphereCoeff N k (sphereGLNodes M_z i)) =
        (2 : ℝ) / ((N : ℝ) + 1) := by
      let p : ℝ[X] := (1 + Polynomial.X : ℝ[X]) ^ (N - k.val) *
        (1 - Polynomial.X : ℝ[X]) ^ k.val
      have hcongr : ∀ i : Fin (M_z + 1), sphereGLWeights M_z i *
          (sphereCoeff N k (sphereGLNodes M_z i) * sphereCoeff N k (sphereGLNodes M_z i)) =
          ((2 : ℝ) ^ (-(N : ℝ)) * (N.choose k.val : ℝ)) *
            (sphereGLWeights M_z i * p.eval (sphereGLNodes M_z i)) := fun i ↦ by
        rw [sphereCoeff_sq_on_Icc N k (sphereGLNodes_mem_Icc M_z i)]
        simp only [p, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]; ring
      simp_rw [hcongr, ← Finset.mul_sum]
      have hk_le : k.val ≤ N := Nat.le_of_lt_succ k.isLt
      have hp_deg : p.natDegree ≤ 2 * M_z + 1 := by
        have h1 : (1 + Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
          (Polynomial.natDegree_add_le _ _).trans (by simp)
        have h2 : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (by simp)
        exact (Polynomial.natDegree_mul_le.trans (Nat.add_le_add
          (Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left _ h1).trans_eq (mul_one _)))
          (Polynomial.natDegree_pow_le.trans
            ((Nat.mul_le_mul_left _ h2).trans_eq (mul_one _))))).trans (by omega)
      rw [sphereGL_eval_poly_eq_integral M_z hp_deg,
        show ∫ z in (-1 : ℝ)..1, p.eval z = ∫ z in (-1 : ℝ)..1,
          (1 + z) ^ (N - k.val) * (1 - z) ^ k.val from intervalIntegral.integral_congr fun z _ ↦ by
          simp only [p, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
            Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X],
        integral_one_add_pow_mul_one_sub_pow (N - k.val) k.val,
        show N - k.val + k.val + 1 = N + 1 by omega, Nat.factorial_succ N]
      have h2pow : (2 : ℝ) ^ (-(N : ℝ)) * (2 : ℝ) ^ (N + 1) = 2 := by
        rw [← Real.rpow_natCast (2 : ℝ) (N + 1), ← Real.rpow_add two_pos,
          show -(N : ℝ) + ((N + 1 : ℕ) : ℝ) = 1 by push_cast; ring, Real.rpow_one]
      have hchR : (N.choose k.val : ℝ) * ((k.val.factorial : ℝ) *
          ((N - k.val).factorial : ℝ)) = (N.factorial : ℝ) := by
        exact_mod_cast (by rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hk_le)
      have hNfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      calc (2 : ℝ) ^ (-(N : ℝ)) * (N.choose k.val : ℝ) * ((2 : ℝ) ^ (N + 1) *
            (((N - k.val).factorial : ℝ) * (k.val.factorial : ℝ)) /
            (((N : ℝ) + 1) * (N.factorial : ℝ)))
          = ((2 : ℝ) ^ (-(N : ℝ)) * (2 : ℝ) ^ (N + 1)) * ((N.choose k.val : ℝ) *
              ((k.val.factorial : ℝ) * ((N - k.val).factorial : ℝ))) /
              (((N : ℝ) + 1) * (N.factorial : ℝ)) := by ring
        _ = 2 / ((N : ℝ) + 1) := by rw [h2pow, hchR]; field_simp [hNfac_ne]
    have hpolyC := congrArg ((↑) : ℝ → ℂ) hpoly_val
    push_cast at hpolyC; rw [hpolyC]; ring
  rw [hcollapse, ← Finset.smul_sum, smul_smul]
  have hN1 : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  have hMp : (M_phi : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero M_phi
  rw [show ((N + 1 : ℂ) / (2 * ((M_phi : ℂ) + 1))) * ((2 * ((M_phi : ℂ) + 1)) / (N + 1 : ℂ)) = 1
    by field_simp [hN1, hMp], one_smul, sum_rankOne_spinBasis]

end Papers.arxiv_2606_30276

end
