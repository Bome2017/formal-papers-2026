module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Muolo, Hiroya Nakao, Christian
   Bick, "Physical and emergent nonpairwise interactions in oscillator networks: from
   higher-order phase reduction to coupling design", arXiv:2609.20632,
   https://arxiv.org/abs/2609.20632. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Papers.arxiv_2609_20632.Defs
public import Papers.arxiv_2609_20632.Parametrization

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# First-Order Phase Reduction for Nonlinear and Cubic Couplings in Stuart–Landau Networks

First-order invariant-torus phase reduction of polynomial and resonant cubic physical couplings in
supercritical Stuart–Landau oscillator networks, establishing the $U(1)$ resonance condition, the
parity obstruction for even-degree couplings, the cubic minimal degree of resonant three-body
interactions, the taxonomy of resonant cubic monomials on three oscillators, and the physical
nonpairwise (PN) asymmetric $(2, -1, -1)$ and symmetric $(1, 1, -2)$ reduced phase models of
Riccardo Muolo, Hiroya Nakao, and Christian Bick, *Physical and emergent nonpairwise interactions in
oscillator networks: from higher-order phase reduction to coupling design* (`arXiv:2609.20632`).

## Main declarations

- `monomialTerm`, `monomialDegree`, `monomialNetCharge`, `slTangentInv_proj_monomialTerm`,
  `odd_monomialDegree_of_monomialNetCharge_eq_zero`, `phaseAverage_monomialTerm_eq_zero_of_even`,
  `three_le_monomialDegree_of_resonant_threeBody`: polynomial monomial resonance, parity
  obstruction, normal-form averaging, and cubic three-body lower bound.
- `cubicBasisTerm`, `cubicSLCoupling`, `slCubicPhase1`, `slCubicNormalCoord1`,
  `slCubicEmbedding1`, `slNetworkTangentInv_proj_cubicSLCoupling`,
  `homologicalLHS_stuartLandau_cubic1`, `isBigO_conjugacyResidual_stuartLandau_cubic1`: general
  resonant cubic coupling, reduced phase velocity, Floquet-normal deformation, and
  $O(\varepsilon^2)$ conjugacy residual.
- `slTangentInv_proj_cubicBasisTerm_self`, `slTangentInv_proj_cubicBasisTerm_pairwise_repulsive`,
  `slTangentInv_proj_cubicBasisTerm_pairwise_attractive`,
  `slTangentInv_proj_cubicBasisTerm_noPhaseDep`, `slTangentInv_proj_cubicBasisTerm_noSelfDep`,
  `fin3_cubic_index_trichotomy`, `fin3_cubic_threeBody_index_trichotomy`: six-class cubic monomial
  taxonomy on `Fin 3`.
- `asymmetricCubicSLCoupling`, `slAsymmetricCubicPhase1`,
  `slAsymmetricCubicPhase1_fin3_of_d_eq_zero`, `slAsymmetricCubicPhase1_fin3_of_unitRadius`,
  `not_slAsymmetricCubicPhase1_eq_unscaled`, `symmetricCubicSLCoupling`,
  `slSymmetricCubicPhase1`, `slSymmetricCubicPhase1_fin3_of_d_eq_zero`,
  `slSymmetricCubicPhase1_fin3_of_unitRadius`, `not_slSymmetricCubicPhase1_eq_unscaled`:
  asymmetric $(2, -1, -1)$ and symmetric $(1, 1, -2)$ PN couplings, three-component reductions,
  and non-unit-radius counterexamples.

## Source correspondence

- `main.tex` Methods lines 1351–1364: `monomialTerm`,
  `monomialDegree`, `monomialNetCharge`, `slTangentInv_proj_monomialTerm`,
  `odd_monomialDegree_of_monomialNetCharge_eq_zero`, `phaseAverage_monomialTerm_eq_zero_of_even`,
  `three_le_monomialDegree_of_resonant_threeBody`.
- `main.tex` `\label{eq:cubic-general}`, `\label{eq:pairwise_nlnb}`
  (Methods lines 1365–1432): `cubicSLCoupling`, `slCubicPhase1`,
  `slNetworkTangentInv_proj_cubicSLCoupling`, `isBigO_conjugacyResidual_stuartLandau_cubic1`,
  `fin3_cubic_index_trichotomy`, `fin3_cubic_threeBody_index_trichotomy`.
- `main.tex` `\label{eq:cubic1}`, `\label{eq:PN_112}`
  (Results lines 348–379, Methods lines 1413–1432): `asymmetricCubicSLCoupling`,
  `slAsymmetricCubicPhase1`, `slAsymmetricCubicPhase1_fin3_of_unitRadius`,
  `not_slAsymmetricCubicPhase1_eq_unscaled`, `symmetricCubicSLCoupling`,
  `slSymmetricCubicPhase1`, `slSymmetricCubicPhase1_fin3_of_unitRadius`,
  `not_slSymmetricCubicPhase1_eq_unscaled`.

## Formalization Notes

- Limit-cycle radius factor $R^2 = -a/c$ in `\label{eq:reduced_cubic1}` and
  `\label{eq:reduced_cubic2}`: Each cubic term $z_p z_q \bar{z}_r$ on $|z_m| = R = \sqrt{-a/c}$ has
  amplitude $R^3$ and $\mathbf{T}^+ = \mathrm{diag}((iR)^{-1}e^{-i\theta_j})$ divides by $R$,
  leaving $R^2 = -a/c$ omitted outside $a = -c$; see `not_slAsymmetricCubicPhase1_eq_unscaled` and
  `not_slSymmetricCubicPhase1_eq_unscaled`.
- Two-oscillator cubic cases on `Fin 3`: Methods lines 1390–1396 list $z_j^2\bar{z}_k$ and
  $z_j z_k \bar{z}_j$ on $\{j, k\}$, leaving implicit $z_k^2\bar{z}_k$ ($p = r$) and
  $z_k^2\bar{z}_j$ ($p = q \wedge r = j$); see `fin3_cubic_index_trichotomy`.
-/

@[expose] public section

namespace Papers.arxiv_2609_20632

open scoped BigOperators
open Dynamics Filter Topology Asymptotics MeasureTheory

/-! ### Internal complex-exponential, projection, and Floquet-splitting helpers -/

private lemma conj_stuartLandauCircle (p : StuartLandauOscillator) (θ : ℝ) :
    star (stuartLandauCircle p θ) =
      (p.limitCycleRadius : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) := by
  rw [stuartLandauCircle_def, star_mul', Complex.star_def, Complex.conj_ofReal,
    ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
private lemma cexp_I_mul_pow (θ : ℝ) (m : ℕ) :
    Complex.exp (Complex.I * (θ : ℂ)) ^ m = Complex.exp (Complex.I * (((m : ℝ) * θ : ℝ) : ℂ)) := by
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
private lemma cexp_neg_I_mul_pow (θ : ℝ) (m : ℕ) :
    Complex.exp (-Complex.I * (θ : ℂ)) ^ m =
      Complex.exp (Complex.I * ((-((m : ℝ) * θ) : ℝ) : ℂ)) := by
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
private lemma re_real_mul_cexp_I (r φ : ℝ) :
    ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))).re = r * Real.cos φ := by
  rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
private lemma im_real_mul_cexp_I (r φ : ℝ) :
    ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))).im = r * Real.sin φ := by
  rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I]
  simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
private lemma cexp_neg_mul_real_mul_cexp (θ r φ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) * ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) =
      (r : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ)) := by
  rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring

private lemma slTangentInv_slProj_real_mul_cexp (p : StuartLandauOscillator) (θ r ψ ξ : ℝ) :
    slTangentInv p θ (slProj p θ ((r : ℂ) * Complex.exp (Complex.I * ((ψ + ξ : ℝ) : ℂ)))) =
      r / p.limitCycleRadius * p.phaseGain * Real.sin (ψ - θ + p.phaseShift ξ) := by
  rw [slTangentInv_slProj_apply, cexp_neg_mul_real_mul_cexp, im_real_mul_cexp_I,
    re_real_mul_cexp_I, show ψ + ξ - θ = ξ + (ψ - θ) by ring]
  linear_combination
    r / p.limitCycleRadius * sin_sub_div_mul_cos_eq_phaseGain_mul_sin p ξ (ψ - θ)

private lemma slNormalInv_sub_slProj_real_mul_cexp (p : StuartLandauOscillator) (θ r ψ ξ : ℝ) :
    slNormalInv p θ ((r : ℂ) * Complex.exp (Complex.I * ((ψ + ξ : ℝ) : ℂ)) -
        slProj p θ ((r : ℂ) * Complex.exp (Complex.I * ((ψ + ξ : ℝ) : ℂ)))) =
      r / p.c * Real.cos (ψ - θ + ξ) := by
  rw [slNormalInv_sub_slProj_apply, cexp_neg_mul_real_mul_cexp, re_real_mul_cexp_I,
    show ψ + ξ - θ = ψ - θ + ξ by ring]
  ring

private lemma isFloquetSplitting_slNetwork (n : ℕ) (p : StuartLandauOscillator) :
    IsFloquetSplitting (stuartLandauNetworkField n p) (stuartLandauTorus n p)
      (fun _ ↦ p.limitCycleFreq) (slNetworkTangent n p) (slNetworkNormal n p)
      (slNetworkFloquet n p) (slNetworkProj n p) (slNetworkTangentInv n p)
      (slNetworkNormalInv n p) := by
  rw [isFloquetSplitting_def]; intro θ
  exact ⟨hasFDerivAt_stuartLandauTorus n p θ, slNetworkTangent_omega n p θ,
    slNetworkProj_slNetworkTangent n p θ, slNetworkProj_slNetworkNormal n p θ,
    slNetworkTangentInv_slNetworkTangent n p θ, slNetworkNormalInv_slNetworkNormal n p θ,
    slNetworkTangent_slNetworkNormal_decomp n p θ,
    ⟨differentiableAt_slNetworkTangent n p θ, fderiv_slNetworkTangent_omega n p θ⟩,
    ⟨differentiableAt_slNetworkNormal n p θ, fderiv_slNetworkNormal_omega n p θ⟩⟩

/-! ### 1. General Monomial Coupling Resonance, Parity Obstruction & Minimal 3-Body Degree -/

section MonomialResonance
variable {n : ℕ}

/-- General complex polynomial monomial coupling $e^{i\xi}\prod_{m} z_m^{p_m}\bar{z}_m^{q_m}$. -/
noncomputable def monomialTerm (ξ : ℝ) (pExp qExp : Fin n → ℕ) (z : Fin n → ℂ) : ℂ :=
  Complex.exp (Complex.I * (ξ : ℂ)) * ∏ m, z m ^ pExp m * star (z m) ^ qExp m
theorem monomialTerm_def (ξ : ℝ) (pExp qExp : Fin n → ℕ) (z : Fin n → ℂ) :
    monomialTerm ξ pExp qExp z =
      Complex.exp (Complex.I * (ξ : ℂ)) * ∏ m, z m ^ pExp m * star (z m) ^ qExp m := rfl
@[simp, grind =] theorem monomialTerm_apply (ξ : ℝ) (pExp qExp : Fin n → ℕ) (z : Fin n → ℂ) :
    monomialTerm ξ pExp qExp z =
      Complex.exp (Complex.I * (ξ : ℂ)) * ∏ m, z m ^ pExp m * star (z m) ^ qExp m := rfl

/-- Total polynomial degree $\sum_m p_m + \sum_m q_m$ of a complex monomial coupling term. -/
def monomialDegree (pExp qExp : Fin n → ℕ) : ℕ := (∑ m, pExp m) + (∑ m, qExp m)
theorem monomialDegree_def (pExp qExp : Fin n → ℕ) :
    monomialDegree pExp qExp = (∑ m, pExp m) + (∑ m, qExp m) := rfl
/-- Sum-over-oscillators representation $\sum_m (p_m + q_m)$ of `Dynamics.monomialDegree`. -/
theorem monomialDegree_eq_sum (pExp qExp : Fin n → ℕ) :
    monomialDegree pExp qExp = ∑ m, (pExp m + qExp m) := Finset.sum_add_distrib.symm

/-- Net $U(1)$ resonance charge $\sum_m p_m - \sum_m q_m - 1 \in \mathbb{Z}$ of a monomial term. -/
def monomialNetCharge (pExp qExp : Fin n → ℕ) : ℤ :=
  (∑ m, (pExp m : ℤ)) - (∑ m, (qExp m : ℤ)) - 1
theorem monomialNetCharge_def (pExp qExp : Fin n → ℕ) :
    monomialNetCharge pExp qExp = (∑ m, (pExp m : ℤ)) - (∑ m, (qExp m : ℤ)) - 1 := rfl

/-- Every resonant monomial coupling (`monomialNetCharge pExp qExp = 0`) has odd total degree. -/
theorem odd_monomialDegree_of_monomialNetCharge_eq_zero {pExp qExp : Fin n → ℕ}
    (hres : monomialNetCharge pExp qExp = 0) : Odd (monomialDegree pExp qExp) := by
  rw [monomialNetCharge_def, ← Nat.cast_sum, ← Nat.cast_sum] at hres
  exact ⟨∑ m, qExp m, by rw [monomialDegree_def]; omega⟩

/-- Parity obstruction: any even-degree monomial coupling has nonzero resonance charge. -/
theorem monomialNetCharge_ne_zero_of_even_monomialDegree {pExp qExp : Fin n → ℕ}
    (heven : Even (monomialDegree pExp qExp)) : monomialNetCharge pExp qExp ≠ 0 := fun hres ↦
  (Nat.not_odd_iff_even.mpr heven) (odd_monomialDegree_of_monomialNetCharge_eq_zero hres)

/-- Minimal three-body degree bound: any resonant monomial coupling at oscillator $j$ depending
nontrivially on two distinct other oscillators $k \neq l$ ($k \neq j$, $l \neq j$) has degree
at least $3$. -/
theorem three_le_monomialDegree_of_resonant_threeBody {pExp qExp : Fin n → ℕ}
    (hres : monomialNetCharge pExp qExp = 0) {j : Fin n}
    (h3 : ∃ k l : Fin n, k ≠ l ∧ k ≠ j ∧ l ≠ j ∧ 1 ≤ pExp k + qExp k ∧ 1 ≤ pExp l + qExp l) :
    3 ≤ monomialDegree pExp qExp := by
  obtain ⟨k, l, hkl, -, -, hk, hl⟩ := h3
  have htwo : 2 ≤ monomialDegree pExp qExp := by
    rw [monomialDegree_eq_sum]
    calc
      2 ≤ (pExp k + qExp k) + (pExp l + qExp l) := Nat.add_le_add hk hl
      _ = ∑ m ∈ ({k, l} : Finset (Fin n)), (pExp m + qExp m) := by rw [Finset.sum_pair hkl]
      _ ≤ ∑ m, (pExp m + qExp m) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  obtain ⟨m, hm⟩ := odd_monomialDegree_of_monomialNetCharge_eq_zero hres; omega

private lemma phaseAverage_sin_add_int_mul (φ₀ : ℝ) {k : ℤ} (hk : k ≠ 0) :
    phaseAverage (fun α ↦ Real.sin (φ₀ + (k : ℝ) * α)) = 0 := by
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  let F : ℝ → ℝ := fun α ↦ -Real.cos (φ₀ + (k : ℝ) * α) / (k : ℝ)
  have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt F (Real.sin (φ₀ + (k : ℝ) * α)) α := fun α _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ φ₀ + (k : ℝ) * s) (k : ℝ) α :=
      (((hasDerivAt_id' α).const_mul (k : ℝ)).congr_deriv (mul_one _)).const_add φ₀
    exact ((hlin.cos.neg).div_const (k : ℝ)).congr_deriv (by field_simp [hkR])
  have hint : IntervalIntegrable (fun α ↦ Real.sin (φ₀ + (k : ℝ) * α)) volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.comp
      (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [phaseAverage_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hper : Real.cos (φ₀ + (k : ℝ) * (2 * Real.pi)) = Real.cos (φ₀ + (k : ℝ) * 0) := by
    rw [mul_zero, add_zero]; exact Real.cos_add_int_mul_two_pi φ₀ k
  simp only [F, hper, sub_self, mul_zero]

section MonomialProjection
variable (p : StuartLandauOscillator) (ξ : ℝ)

/-- Exact evaluation of `Dynamics.monomialTerm` on `Dynamics.stuartLandauTorus`. -/
theorem monomialTerm_stuartLandauTorus (pExp qExp : Fin n → ℕ) (θ : Fin n → ℝ) :
    monomialTerm ξ pExp qExp (stuartLandauTorus n p θ) =
      ((p.limitCycleRadius ^ monomialDegree pExp qExp : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((∑ m, ((pExp m : ℝ) - (qExp m : ℝ)) * θ m) + ξ : ℝ) : ℂ)) := by
  rw [monomialTerm_def]
  have hfactor : ∀ m : Fin n,
      stuartLandauTorus n p θ m ^ pExp m * star (stuartLandauTorus n p θ m) ^ qExp m =
        (p.limitCycleRadius : ℂ) ^ (pExp m + qExp m) *
          Complex.exp (Complex.I * ((((pExp m : ℝ) - (qExp m : ℝ)) * θ m : ℝ) : ℂ)) := fun m ↦ by
    rw [stuartLandauTorus_apply, conj_stuartLandauCircle, stuartLandauCircle_def, mul_pow, mul_pow,
      cexp_I_mul_pow, cexp_neg_I_mul_pow,
      show ((p.limitCycleRadius : ℂ) ^ pExp m *
          Complex.exp (Complex.I * (((pExp m : ℝ) * θ m : ℝ) : ℂ))) *
        ((p.limitCycleRadius : ℂ) ^ qExp m *
          Complex.exp (Complex.I * ((-((qExp m : ℝ) * θ m) : ℝ) : ℂ))) =
        ((p.limitCycleRadius : ℂ) ^ pExp m * (p.limitCycleRadius : ℂ) ^ qExp m) *
          (Complex.exp (Complex.I * (((pExp m : ℝ) * θ m : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((-((qExp m : ℝ) * θ m) : ℝ) : ℂ))) by ring,
      ← pow_add, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← monomialDegree_eq_sum,
    ← Complex.exp_sum, mul_left_comm, ← Complex.ofReal_pow, ← Complex.exp_add]
  congr 2; rw [← Finset.mul_sum]; push_cast; ring

/-- First-order tangential phase projection of `Dynamics.monomialTerm` on
`Dynamics.stuartLandauTorus` at oscillator $j$. -/
theorem slTangentInv_proj_monomialTerm (pExp qExp : Fin n → ℕ) (θ : Fin n → ℝ) (j : Fin n) :
    slTangentInv p (θ j) (slProj p (θ j) (monomialTerm ξ pExp qExp (stuartLandauTorus n p θ))) =
      p.limitCycleRadius ^ monomialDegree pExp qExp / p.limitCycleRadius * p.phaseGain *
        Real.sin ((∑ m, ((pExp m : ℝ) - (qExp m : ℝ)) * θ m) - θ j + p.phaseShift ξ) := by
  rw [monomialTerm_stuartLandauTorus, slTangentInv_slProj_real_mul_cexp]

private lemma monomial_shifted_phase_arg (pExp qExp : Fin n → ℕ) (θ : Fin n → ℝ) (j : Fin n)
    (α : ℝ) :
    (∑ m, ((pExp m : ℝ) - (qExp m : ℝ)) * (θ m + α)) - (θ j + α) + p.phaseShift ξ =
      ((∑ m, ((pExp m : ℝ) - (qExp m : ℝ)) * θ m) - θ j + p.phaseShift ξ) +
        (monomialNetCharge pExp qExp : ℝ) * α := by
  have hmul : (∑ m, ((pExp m : ℝ) - (qExp m : ℝ)) * (θ m + α)) =
      (∑ m, ((pExp m : ℝ) - (qExp m : ℝ)) * θ m) + (∑ m, ((pExp m : ℝ) - (qExp m : ℝ))) * α := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmul, Finset.sum_sub_distrib, monomialNetCharge_def]; push_cast; ring

/-- Resonant monomial couplings (`monomialNetCharge pExp qExp = 0`) produce uniform phase-shift
invariant first-order phase terms. -/
theorem slTangentInv_proj_monomialTerm_shift_of_monomialNetCharge_eq_zero {pExp qExp : Fin n → ℕ}
    (hres : monomialNetCharge pExp qExp = 0) (θ : Fin n → ℝ) (j : Fin n) (α : ℝ) :
    slTangentInv p (θ j + α) (slProj p (θ j + α)
        (monomialTerm ξ pExp qExp (stuartLandauTorus n p (fun m ↦ θ m + α)))) =
      slTangentInv p (θ j)
        (slProj p (θ j) (monomialTerm ξ pExp qExp (stuartLandauTorus n p θ))) := by
  rw [slTangentInv_proj_monomialTerm p ξ pExp qExp (fun m ↦ θ m + α) j,
    slTangentInv_proj_monomialTerm p ξ pExp qExp θ j, monomial_shifted_phase_arg, hres]
  simp

/-- A resonant monomial coupling (`monomialNetCharge pExp qExp = 0`) equals its phase average along
uniform phase shifts. -/
theorem phaseAverage_monomialTerm_of_monomialNetCharge_eq_zero {pExp qExp : Fin n → ℕ}
    (hres : monomialNetCharge pExp qExp = 0) (θ : Fin n → ℝ) (j : Fin n) :
    phaseAverage (fun α ↦ slTangentInv p (θ j + α) (slProj p (θ j + α)
        (monomialTerm ξ pExp qExp (stuartLandauTorus n p (fun m ↦ θ m + α))))) =
      slTangentInv p (θ j)
        (slProj p (θ j) (monomialTerm ξ pExp qExp (stuartLandauTorus n p θ))) := by
  simp_rw [slTangentInv_proj_monomialTerm_shift_of_monomialNetCharge_eq_zero p ξ hres θ j]
  exact phaseAverage_const _

/-- Any nonresonant monomial coupling (`monomialNetCharge pExp qExp ≠ 0`) averages to zero along
uniform phase rotations. -/
theorem phaseAverage_monomialTerm_eq_zero_of_monomialNetCharge_ne_zero {pExp qExp : Fin n → ℕ}
    (hne : monomialNetCharge pExp qExp ≠ 0) (θ : Fin n → ℝ) (j : Fin n) :
    phaseAverage (fun α ↦ slTangentInv p (θ j + α) (slProj p (θ j + α)
        (monomialTerm ξ pExp qExp (stuartLandauTorus n p (fun m ↦ θ m + α))))) = 0 := by
  have hfun : (fun α ↦ slTangentInv p (θ j + α) (slProj p (θ j + α)
        (monomialTerm ξ pExp qExp (stuartLandauTorus n p (fun m ↦ θ m + α))))) =
      fun α ↦ (p.limitCycleRadius ^ monomialDegree pExp qExp / p.limitCycleRadius * p.phaseGain) *
        Real.sin (((∑ m, ((pExp m : ℝ) - (qExp m : ℝ)) * θ m) - θ j + p.phaseShift ξ) +
          (monomialNetCharge pExp qExp : ℝ) * α) := by
    ext α; rw [slTangentInv_proj_monomialTerm p ξ pExp qExp (fun m ↦ θ m + α) j,
      monomial_shifted_phase_arg]
  rw [hfun, phaseAverage_smul, phaseAverage_sin_add_int_mul _ hne, mul_zero]

/-- Even-degree polynomial couplings vanish identically under first-order normal-form averaging on
the Stuart–Landau torus. -/
theorem phaseAverage_monomialTerm_eq_zero_of_even {pExp qExp : Fin n → ℕ}
    (heven : Even (monomialDegree pExp qExp)) (θ : Fin n → ℝ) (j : Fin n) :
    phaseAverage (fun α ↦ slTangentInv p (θ j + α) (slProj p (θ j + α)
        (monomialTerm ξ pExp qExp (stuartLandauTorus n p (fun m ↦ θ m + α))))) = 0 :=
  phaseAverage_monomialTerm_eq_zero_of_monomialNetCharge_ne_zero p ξ
    (monomialNetCharge_ne_zero_of_even_monomialDegree heven) θ j

end MonomialProjection
end MonomialResonance

/-! ### 2. General Resonant Cubic Coupling, First-Order Homological Solution & 6-Class Taxonomy -/

section GeneralCubicCoupling
variable {n : ℕ}

/-- Elementary resonant cubic basis monomial $e^{i\xi} z_{p} z_{q} \bar{z}_{r}$ on `Fin n → ℂ`. -/
noncomputable def cubicBasisTerm (ξ : ℝ) (pIdx qIdx rIdx : Fin n) (z : Fin n → ℂ) : ℂ :=
  Complex.exp (Complex.I * (ξ : ℂ)) * z pIdx * z qIdx * star (z rIdx)
theorem cubicBasisTerm_def (ξ : ℝ) (pIdx qIdx rIdx : Fin n) (z : Fin n → ℂ) :
    cubicBasisTerm ξ pIdx qIdx rIdx z =
      Complex.exp (Complex.I * (ξ : ℂ)) * z pIdx * z qIdx * star (z rIdx) := rfl
@[simp, grind =] theorem cubicBasisTerm_apply (ξ : ℝ) (pIdx qIdx rIdx : Fin n) (z : Fin n → ℂ) :
    cubicBasisTerm ξ pIdx qIdx rIdx z =
      Complex.exp (Complex.I * (ξ : ℂ)) * z pIdx * z qIdx * star (z rIdx) := rfl

private lemma cubicBasisTerm_stuartLandauTorus (p : StuartLandauOscillator) (ξ : ℝ)
    (pIdx qIdx rIdx : Fin n) (θ : Fin n → ℝ) :
    cubicBasisTerm ξ pIdx qIdx rIdx (stuartLandauTorus n p θ) =
      ((p.limitCycleRadius ^ 3 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((θ pIdx + θ qIdx - θ rIdx + ξ : ℝ) : ℂ)) := by
  rw [cubicBasisTerm_def, stuartLandauTorus_apply, stuartLandauTorus_apply, stuartLandauTorus_apply,
    conj_stuartLandauCircle, stuartLandauCircle_def, stuartLandauCircle_def,
    show Complex.exp (Complex.I * (ξ : ℂ)) *
        ((p.limitCycleRadius : ℂ) * Complex.exp (Complex.I * (θ pIdx : ℂ))) *
        ((p.limitCycleRadius : ℂ) * Complex.exp (Complex.I * (θ qIdx : ℂ))) *
        ((p.limitCycleRadius : ℂ) * Complex.exp (-Complex.I * (θ rIdx : ℂ))) =
      (p.limitCycleRadius : ℂ) ^ 3 * (Complex.exp (Complex.I * (ξ : ℂ)) *
        (Complex.exp (Complex.I * (θ pIdx : ℂ)) * (Complex.exp (Complex.I * (θ qIdx : ℂ)) *
          Complex.exp (-Complex.I * (θ rIdx : ℂ))))) by ring,
    ← Complex.ofReal_pow, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Tangential phase projection of `Dynamics.cubicBasisTerm` on `Dynamics.stuartLandauTorus`. -/
theorem slTangentInv_proj_cubicBasisTerm (p : StuartLandauOscillator) (ξ : ℝ)
    (j pIdx qIdx rIdx : Fin n) (θ : Fin n → ℝ) :
    slTangentInv p (θ j)
        (slProj p (θ j) (cubicBasisTerm ξ pIdx qIdx rIdx (stuartLandauTorus n p θ))) =
      p.limitCycleRadius ^ 2 * p.phaseGain *
        Real.sin (θ pIdx + θ qIdx - θ rIdx - θ j + p.phaseShift ξ) := by
  have hR : p.limitCycleRadius ≠ 0 := limitCycleRadius_ne_zero p
  rw [cubicBasisTerm_stuartLandauTorus, slTangentInv_slProj_real_mul_cexp,
    show p.limitCycleRadius ^ 3 / p.limitCycleRadius = p.limitCycleRadius ^ 2 by field_simp [hR]]

private lemma slNormalInv_sub_proj_cubicBasisTerm (p : StuartLandauOscillator) (ξ : ℝ)
    (j pIdx qIdx rIdx : Fin n) (θ : Fin n → ℝ) :
    slNormalInv p (θ j) (cubicBasisTerm ξ pIdx qIdx rIdx (stuartLandauTorus n p θ) -
        slProj p (θ j) (cubicBasisTerm ξ pIdx qIdx rIdx (stuartLandauTorus n p θ))) =
      p.limitCycleRadius ^ 3 / p.c * Real.cos (θ pIdx + θ qIdx - θ rIdx - θ j + ξ) := by
  rw [cubicBasisTerm_stuartLandauTorus, slNormalInv_sub_slProj_real_mul_cexp]

/-- General resonant cubic coupling vector field. -/
noncomputable def cubicSLCoupling (wCub : Fin n → Fin n → Fin n → Fin n → ℝ) (ξ : ℝ)
    (z : Fin n → ℂ) : Fin n → ℂ :=
  fun j ↦ Complex.exp (Complex.I * (ξ : ℂ)) *
    ∑ pIdx, ∑ qIdx, ∑ rIdx, (wCub j pIdx qIdx rIdx : ℂ) * z pIdx * z qIdx * star (z rIdx)
theorem cubicSLCoupling_def (wCub : Fin n → Fin n → Fin n → Fin n → ℝ) (ξ : ℝ) (z : Fin n → ℂ) :
    cubicSLCoupling wCub ξ z = fun j ↦ Complex.exp (Complex.I * (ξ : ℂ)) *
      ∑ pIdx, ∑ qIdx, ∑ rIdx, (wCub j pIdx qIdx rIdx : ℂ) * z pIdx * z qIdx * star (z rIdx) := rfl
@[simp, grind =] theorem cubicSLCoupling_apply (wCub : Fin n → Fin n → Fin n → Fin n → ℝ) (ξ : ℝ)
    (z : Fin n → ℂ) (j : Fin n) :
    cubicSLCoupling wCub ξ z j = Complex.exp (Complex.I * (ξ : ℂ)) *
      ∑ pIdx, ∑ qIdx, ∑ rIdx, (wCub j pIdx qIdx rIdx : ℂ) * z pIdx * z qIdx * star (z rIdx) := rfl

private lemma cubicSLCoupling_eq_sum_cubicBasisTerm (wCub : Fin n → Fin n → Fin n → Fin n → ℝ)
    (ξ : ℝ) (z : Fin n → ℂ) (j : Fin n) :
    cubicSLCoupling wCub ξ z j =
      ∑ pIdx, ∑ qIdx, ∑ rIdx, (wCub j pIdx qIdx rIdx : ℂ) * cubicBasisTerm ξ pIdx qIdx rIdx z := by
  rw [cubicSLCoupling_apply]; simp only [Finset.mul_sum, cubicBasisTerm_def]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Global $U(1)$ phase-rotation equivariance of `Dynamics.cubicSLCoupling`. -/
theorem cubicSLCoupling_exp_mul (wCub : Fin n → Fin n → Fin n → Fin n → ℝ) (ξ α : ℝ)
    (z : Fin n → ℂ) :
    cubicSLCoupling wCub ξ (fun m ↦ Complex.exp (Complex.I * (α : ℂ)) * z m) =
      fun j ↦ Complex.exp (Complex.I * (α : ℂ)) * cubicSLCoupling wCub ξ z j := by
  have hunit :
      Complex.exp (Complex.I * (α : ℂ)) * star (Complex.exp (Complex.I * (α : ℂ))) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add]
    ring_nf; exact Complex.exp_zero
  ext j; simp only [cubicSLCoupling_apply, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun pIdx _ ↦ Finset.sum_congr rfl fun qIdx _ ↦
    Finset.sum_congr rfl fun rIdx _ ↦ ?_
  linear_combination Complex.exp (Complex.I * (ξ : ℂ)) * (wCub j pIdx qIdx rIdx : ℂ) *
    Complex.exp (Complex.I * (α : ℂ)) * z pIdx * z qIdx * star (z rIdx) * hunit

/-- Smoothness (`C^∞` over `ℝ`) of `Dynamics.cubicSLCoupling`. -/
theorem contDiff_cubicSLCoupling (wCub : Fin n → Fin n → Fin n → Fin n → ℝ) (ξ : ℝ) :
    ContDiff ℝ ⊤ (cubicSLCoupling wCub ξ) := by
  refine contDiff_pi.mpr fun j ↦ contDiff_const.mul
    (ContDiff.sum fun pIdx _ ↦ ContDiff.sum fun qIdx _ ↦ ContDiff.sum fun rIdx _ ↦ ?_)
  have hp : ContDiff ℝ ⊤ (fun z : Fin n → ℂ ↦ z pIdx) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) pIdx).contDiff
  have hq : ContDiff ℝ ⊤ (fun z : Fin n → ℂ ↦ z qIdx) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) qIdx).contDiff
  have hr : ContDiff ℝ ⊤ (fun z : Fin n → ℂ ↦ star (z rIdx)) :=
    (Complex.conjCLE.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) rIdx)).contDiff
  exact ((contDiff_const.mul hp).mul hq).mul hr

section CubicReduction
variable (p : StuartLandauOscillator) (wCub : Fin n → Fin n → Fin n → Fin n → ℝ) (ξ : ℝ)

/-- Reduced phase velocity of `Dynamics.cubicSLCoupling`. -/
noncomputable def slCubicPhase1 (θ : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ p.limitCycleRadius ^ 2 * p.phaseGain *
    ∑ pIdx, ∑ qIdx, ∑ rIdx,
      wCub j pIdx qIdx rIdx * Real.sin (θ pIdx + θ qIdx - θ rIdx - θ j + p.phaseShift ξ)
theorem slCubicPhase1_def (θ : Fin n → ℝ) :
    slCubicPhase1 p wCub ξ θ = fun j ↦ p.limitCycleRadius ^ 2 * p.phaseGain *
      ∑ pIdx, ∑ qIdx, ∑ rIdx,
        wCub j pIdx qIdx rIdx * Real.sin (θ pIdx + θ qIdx - θ rIdx - θ j + p.phaseShift ξ) := rfl
@[simp, grind =] theorem slCubicPhase1_apply (θ : Fin n → ℝ) (j : Fin n) :
    slCubicPhase1 p wCub ξ θ j = p.limitCycleRadius ^ 2 * p.phaseGain *
      ∑ pIdx, ∑ qIdx, ∑ rIdx,
        wCub j pIdx qIdx rIdx * Real.sin (θ pIdx + θ qIdx - θ rIdx - θ j + p.phaseShift ξ) := rfl

/-- Uniform phase-shift invariance of `Dynamics.slCubicPhase1`. -/
@[simp] theorem slCubicPhase1_add_const (θ : Fin n → ℝ) (α : ℝ) :
    slCubicPhase1 p wCub ξ (fun m ↦ θ m + α) = slCubicPhase1 p wCub ξ θ := by
  ext j; simp only [slCubicPhase1_apply]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by congr 2; ring

/-- Projecting `Dynamics.cubicSLCoupling` on `Dynamics.stuartLandauTorus` yields
`Dynamics.slCubicPhase1`. -/
theorem slNetworkTangentInv_proj_cubicSLCoupling (θ : Fin n → ℝ) :
    slNetworkTangentInv n p θ
        (slNetworkProj n p θ (cubicSLCoupling wCub ξ (stuartLandauTorus n p θ))) =
      slCubicPhase1 p wCub ξ θ := by
  ext j; rw [slNetworkTangentInv_apply, slNetworkProj_apply, cubicSLCoupling_eq_sum_cubicBasisTerm]
  simp_rw [← Complex.real_smul, map_sum, map_smul, smul_eq_mul, slTangentInv_proj_cubicBasisTerm,
    slCubicPhase1_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- First-order Floquet-normal coordinate $h^{(1)}(\theta)$ for `Dynamics.cubicSLCoupling`. -/
noncomputable def slCubicNormalCoord1 (θ : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ p.limitCycleRadius ^ 3 / (2 * p.a * p.c) *
    ∑ pIdx, ∑ qIdx, ∑ rIdx, wCub j pIdx qIdx rIdx * Real.cos (θ pIdx + θ qIdx - θ rIdx - θ j + ξ)
theorem slCubicNormalCoord1_def (θ : Fin n → ℝ) :
    slCubicNormalCoord1 p wCub ξ θ = fun j ↦ p.limitCycleRadius ^ 3 / (2 * p.a * p.c) *
      ∑ pIdx, ∑ qIdx, ∑ rIdx,
        wCub j pIdx qIdx rIdx * Real.cos (θ pIdx + θ qIdx - θ rIdx - θ j + ξ) := rfl
@[simp, grind =] theorem slCubicNormalCoord1_apply (θ : Fin n → ℝ) (j : Fin n) :
    slCubicNormalCoord1 p wCub ξ θ j = p.limitCycleRadius ^ 3 / (2 * p.a * p.c) *
      ∑ pIdx, ∑ qIdx, ∑ rIdx,
        wCub j pIdx qIdx rIdx * Real.cos (θ pIdx + θ qIdx - θ rIdx - θ j + ξ) := rfl

/-- Smoothness (`C^∞` over `ℝ`) of `Dynamics.slCubicNormalCoord1`. -/
theorem contDiff_slCubicNormalCoord1 : ContDiff ℝ ⊤ (slCubicNormalCoord1 p wCub ξ) := by
  refine contDiff_pi.mpr fun j ↦ contDiff_const.mul
    (ContDiff.sum fun pIdx _ ↦ ContDiff.sum fun qIdx _ ↦ ContDiff.sum fun rIdx _ ↦ ?_)
  have hproj : ∀ m : Fin n, ContDiff ℝ ⊤ (fun θ : Fin n → ℝ ↦ θ m) := fun m ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) m).contDiff
  exact contDiff_const.mul (Real.contDiff_cos.comp
    (((((hproj pIdx).add (hproj qIdx)).sub (hproj rIdx)).sub (hproj j)).add contDiff_const))

private lemma slCubicNormalCoord1_shift (θ : Fin n → ℝ) (α : ℝ) :
    slCubicNormalCoord1 p wCub ξ (fun m ↦ θ m + α) = slCubicNormalCoord1 p wCub ξ θ := by
  ext j; simp only [slCubicNormalCoord1_apply]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by congr 2; ring

private lemma fderiv_slCubicNormalCoord1_const (θ : Fin n → ℝ) (ω : ℝ) :
    fderiv ℝ (slCubicNormalCoord1 p wCub ξ) θ (fun _ ↦ ω) = 0 := by
  have hh := (contDiff_slCubicNormalCoord1 p wCub ξ).differentiable (by simp) θ
  let γ : ℝ → (Fin n → ℝ) := fun s ↦ θ + s • (fun _ : Fin n ↦ ω)
  have hγ0 : γ 0 = θ := by simp [γ]
  have hγ : HasDerivAt γ (fun _ ↦ ω) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).smul_const (fun _ : Fin n ↦ ω)).congr_deriv
      (one_smul _ _)).const_add θ
  have hF0 : HasFDerivAt (slCubicNormalCoord1 p wCub ξ)
      (fderiv ℝ (slCubicNormalCoord1 p wCub ξ) θ) (γ 0) := hγ0.symm ▸ hh.hasFDerivAt
  have hconst_eq : slCubicNormalCoord1 p wCub ξ ∘ γ = fun _ ↦ slCubicNormalCoord1 p wCub ξ θ := by
    ext s j; exact congrFun (slCubicNormalCoord1_shift p wCub ξ θ (s * ω)) j
  exact (hF0.comp_hasDerivAt (0 : ℝ) hγ).unique
    (hconst_eq ▸ hasDerivAt_const (0 : ℝ) (slCubicNormalCoord1 p wCub ξ θ))

/-- First-order invariant-torus deformation $e^{(1)}(\theta) = N(\theta)h^{(1)}(\theta)$ in the
uncoupled-phase gauge ($g^{(1)} = 0$) for `Dynamics.cubicSLCoupling`. -/
noncomputable def slCubicEmbedding1 (θ : Fin n → ℝ) : Fin n → ℂ :=
  splitEmbedding (slNetworkTangent n p) (slNetworkNormal n p) 0 (slCubicNormalCoord1 p wCub ξ) θ
theorem slCubicEmbedding1_def : slCubicEmbedding1 p wCub ξ =
    splitEmbedding (slNetworkTangent n p) (slNetworkNormal n p) 0
      (slCubicNormalCoord1 p wCub ξ) := rfl
@[simp, grind =] theorem slCubicEmbedding1_apply (θ : Fin n → ℝ) :
    slCubicEmbedding1 p wCub ξ θ = slNetworkNormal n p θ (slCubicNormalCoord1 p wCub ξ θ) := by
  rw [slCubicEmbedding1_def, splitEmbedding_zero_left]

/-- Exact solution of the $\ell = 1$ homological equation for `Dynamics.cubicSLCoupling`. -/
theorem homologicalLHS_stuartLandau_cubic1 (θ : Fin n → ℝ) :
    homologicalLHS (stuartLandauNetworkField n p) (stuartLandauTorus n p)
        (fun _ _ ↦ p.limitCycleFreq) (slCubicEmbedding1 p wCub ξ)
        (slCubicPhase1 p wCub ξ) θ =
      inhomogeneity1 (cubicSLCoupling wCub ξ) (stuartLandauTorus n p) θ := by
  have hh₁ := (contDiff_slCubicNormalCoord1 p wCub ξ).differentiable (by simp) θ
  rw [slCubicEmbedding1_def,
    homologicalLHS_splitEmbedding_zero_tangential_iff (isFloquetSplitting_slNetwork n p)
      (slCubicPhase1 p wCub ξ) (inhomogeneity1 (cubicSLCoupling wCub ξ) (stuartLandauTorus n p))
      hh₁]
  refine ⟨by rw [inhomogeneity1_apply, slNetworkTangentInv_proj_cubicSLCoupling], ?_⟩
  rw [fderiv_slCubicNormalCoord1_const, zero_sub, inhomogeneity1_apply]; ext j
  rw [Pi.neg_apply, slNetworkFloquet_apply, floquetExp_def, slCubicNormalCoord1_apply,
    slNetworkNormalInv_apply, Pi.sub_apply, slNetworkProj_apply,
    cubicSLCoupling_eq_sum_cubicBasisTerm]
  have hsub_sum :
      (∑ pIdx, ∑ qIdx, ∑ rIdx,
          (wCub j pIdx qIdx rIdx : ℂ) *
            cubicBasisTerm ξ pIdx qIdx rIdx (stuartLandauTorus n p θ)) -
        slProj p (θ j) (∑ pIdx, ∑ qIdx, ∑ rIdx,
          (wCub j pIdx qIdx rIdx : ℂ) *
            cubicBasisTerm ξ pIdx qIdx rIdx (stuartLandauTorus n p θ)) =
      ∑ pIdx, ∑ qIdx, ∑ rIdx, wCub j pIdx qIdx rIdx •
        (cubicBasisTerm ξ pIdx qIdx rIdx (stuartLandauTorus n p θ) -
          slProj p (θ j) (cubicBasisTerm ξ pIdx qIdx rIdx (stuartLandauTorus n p θ))) := by
    simp_rw [← Complex.real_smul, map_sum, map_smul, ← Finset.sum_sub_distrib, smul_sub]
  rw [hsub_sum]
  simp_rw [map_sum, map_smul, smul_eq_mul, slNormalInv_sub_proj_cubicBasisTerm]
  have hpref : -(-2 * p.a * (p.limitCycleRadius ^ 3 / (2 * p.a * p.c))) =
      p.limitCycleRadius ^ 3 / p.c := by field_simp [p.a_pos.ne', p.c_ne_zero]
  rw [show -(-2 * p.a * (p.limitCycleRadius ^ 3 / (2 * p.a * p.c) *
        ∑ pIdx, ∑ qIdx, ∑ rIdx,
          wCub j pIdx qIdx rIdx * Real.cos (θ pIdx + θ qIdx - θ rIdx - θ j + ξ))) =
      -(-2 * p.a * (p.limitCycleRadius ^ 3 / (2 * p.a * p.c))) *
        ∑ pIdx, ∑ qIdx, ∑ rIdx,
          wCub j pIdx qIdx rIdx * Real.cos (θ pIdx + θ qIdx - θ rIdx - θ j + ξ) by ring, hpref]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma differentiableAt_slCubicEmbedding1 (θ : Fin n → ℝ) :
    DifferentiableAt ℝ (slCubicEmbedding1 p wCub ξ) θ := by
  have heq : slCubicEmbedding1 p wCub ξ =
      fun ϑ ↦ slNetworkNormal n p ϑ (slCubicNormalCoord1 p wCub ξ ϑ) := by
    ext ϑ k; rw [slCubicEmbedding1_apply]
  have hh := (contDiff_slCubicNormalCoord1 p wCub ξ).differentiable (by simp) θ
  rw [heq]
  exact ((differentiableAt_slNetworkNormal n p θ).hasFDerivAt.clm_apply
    hh.hasFDerivAt).differentiableAt

/-- First-order $O(\varepsilon^2)$ conjugacy residual estimate for `Dynamics.slCubicPhase1` and
`Dynamics.slCubicEmbedding1`. -/
theorem isBigO_conjugacyResidual_stuartLandau_cubic1 (θ : Fin n → ℝ) :
    (fun ε : ℝ ↦ conjugacyResidual
        (coupledOscillatorField (stuartLandauField p) (cubicSLCoupling wCub ξ) ε)
        (truncSeries1 (stuartLandauTorus n p) (slCubicEmbedding1 p wCub ξ) ε)
        (truncSeries1 (fun _ _ ↦ p.limitCycleFreq) (slCubicPhase1 p wCub ξ) ε) θ)
      =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 := by
  have hfield : ∀ ε : ℝ,
      coupledOscillatorField (stuartLandauField p) (cubicSLCoupling wCub ξ) ε =
        fun z ↦ stuartLandauNetworkField n p z + ε • cubicSLCoupling wCub ξ z := fun ε ↦ by
    ext z k; rw [coupledOscillatorField_apply, Pi.add_apply, Pi.smul_apply,
      stuartLandauNetworkField_apply]
  simp_rw [hfield]
  have hconj₀ : conjugacyResidual (stuartLandauNetworkField n p) (stuartLandauTorus n p)
      (fun _ _ ↦ p.limitCycleFreq) θ = 0 := by
    have hcp := (isFloquetSplitting_slNetwork n p).isConjugateParametrization
    rw [isConjugateParametrization_def] at hcp; exact hcp θ
  exact (isBigO_conjugacyResidual_truncSeries1_iff
    ((contDiff_stuartLandauNetworkField n p).of_le le_top)
    ((contDiff_cubicSLCoupling wCub ξ).of_le le_top)
    (hasFDerivAt_stuartLandauTorus n p θ).differentiableAt
    (differentiableAt_slCubicEmbedding1 p wCub ξ θ) hconj₀).mpr
    (homologicalLHS_stuartLandau_cubic1 p wCub ξ θ)

end CubicReduction

/-- Straight-isochron ($d = 0$) specialization of `Dynamics.slCubicPhase1`. -/
theorem slCubicPhase1_of_d_eq_zero {p : StuartLandauOscillator} (hd : p.d = 0)
    (wCub : Fin n → Fin n → Fin n → Fin n → ℝ) (ξ : ℝ) (θ : Fin n → ℝ) (j : Fin n) :
    slCubicPhase1 p wCub ξ θ j = p.limitCycleRadius ^ 2 *
      ∑ pIdx, ∑ qIdx, ∑ rIdx,
        wCub j pIdx qIdx rIdx * Real.sin (θ pIdx + θ qIdx - θ rIdx - θ j + ξ) := by
  rw [slCubicPhase1_apply, phaseGain_of_d_eq_zero hd, phaseShift_of_d_eq_zero hd, mul_one]

/-! #### Six-class taxonomy of cubic monomials on `stuartLandauTorus` -/

section CubicTaxonomyGeneral
variable (p : StuartLandauOscillator) (ξ : ℝ)
/-- Class 1 (self-coupling, $(j, j, j)$) on `stuartLandauTorus`. -/
theorem slTangentInv_proj_cubicBasisTerm_self (j : Fin n) (θ : Fin n → ℝ) :
    slTangentInv p (θ j) (slProj p (θ j) (cubicBasisTerm ξ j j j (stuartLandauTorus n p θ))) =
      p.limitCycleRadius ^ 2 * p.phaseGain * Real.sin (p.phaseShift ξ) := by
  rw [slTangentInv_proj_cubicBasisTerm]; congr 2; ring
/-- Class 2 (repulsive nonlinear pairwise, $(j, j, k)$) on `stuartLandauTorus`. -/
theorem slTangentInv_proj_cubicBasisTerm_pairwise_repulsive (j k : Fin n) (θ : Fin n → ℝ) :
    slTangentInv p (θ j) (slProj p (θ j) (cubicBasisTerm ξ j j k (stuartLandauTorus n p θ))) =
      p.limitCycleRadius ^ 2 * p.phaseGain * Real.sin (θ j - θ k + p.phaseShift ξ) := by
  rw [slTangentInv_proj_cubicBasisTerm]; congr 2; ring
/-- Class 3 (attractive nonlinear pairwise, $(j, k, j)$) on `stuartLandauTorus`. -/
theorem slTangentInv_proj_cubicBasisTerm_pairwise_attractive (j k : Fin n) (θ : Fin n → ℝ) :
    slTangentInv p (θ j) (slProj p (θ j) (cubicBasisTerm ξ j k j (stuartLandauTorus n p θ))) =
      p.limitCycleRadius ^ 2 * p.phaseGain * Real.sin (θ k - θ j + p.phaseShift ξ) := by
  rw [slTangentInv_proj_cubicBasisTerm]; congr 2; ring
/-- Class 4 (phase-independent coupling, $(j, k, k)$) on `stuartLandauTorus`. -/
theorem slTangentInv_proj_cubicBasisTerm_noPhaseDep (j k : Fin n) (θ : Fin n → ℝ) :
    slTangentInv p (θ j) (slProj p (θ j) (cubicBasisTerm ξ j k k (stuartLandauTorus n p θ))) =
      p.limitCycleRadius ^ 2 * p.phaseGain * Real.sin (p.phaseShift ξ) := by
  rw [slTangentInv_proj_cubicBasisTerm]; congr 2; ring
/-- Class 5 (no self-phase dependence, $(j, k, l)$) on `stuartLandauTorus`. -/
theorem slTangentInv_proj_cubicBasisTerm_noSelfDep (j k l : Fin n) (θ : Fin n → ℝ) :
    slTangentInv p (θ j) (slProj p (θ j) (cubicBasisTerm ξ j k l (stuartLandauTorus n p θ))) =
      p.limitCycleRadius ^ 2 * p.phaseGain * Real.sin (θ k - θ l + p.phaseShift ξ) := by
  rw [slTangentInv_proj_cubicBasisTerm]; congr 2; ring
end CubicTaxonomyGeneral

section CubicTaxonomyStraight
variable {p : StuartLandauOscillator} (hd : p.d = 0) (ξ : ℝ)
include hd
/-- Straight-isochron ($d = 0$) specialization of Class 1 (self-coupling, $(j, j, j)$). -/
theorem slTangentInv_proj_cubicBasisTerm_self_of_d_eq_zero (j : Fin n) (θ : Fin n → ℝ) :
    slTangentInv p (θ j) (slProj p (θ j) (cubicBasisTerm ξ j j j (stuartLandauTorus n p θ))) =
      p.limitCycleRadius ^ 2 * Real.sin ξ := by
  rw [slTangentInv_proj_cubicBasisTerm_self, phaseGain_of_d_eq_zero hd,
    phaseShift_of_d_eq_zero hd, mul_one]
/-- Straight-isochron ($d = 0$) specialization of Class 2. -/
theorem slTangentInv_proj_cubicBasisTerm_pairwise_repulsive_of_d_eq_zero
    (j k : Fin n) (θ : Fin n → ℝ) :
    slTangentInv p (θ j) (slProj p (θ j) (cubicBasisTerm ξ j j k (stuartLandauTorus n p θ))) =
      p.limitCycleRadius ^ 2 * Real.sin (θ j - θ k + ξ) := by
  rw [slTangentInv_proj_cubicBasisTerm_pairwise_repulsive, phaseGain_of_d_eq_zero hd,
    phaseShift_of_d_eq_zero hd, mul_one]
/-- Straight-isochron ($d = 0$) specialization of Class 3. -/
theorem slTangentInv_proj_cubicBasisTerm_pairwise_attractive_of_d_eq_zero
    (j k : Fin n) (θ : Fin n → ℝ) :
    slTangentInv p (θ j) (slProj p (θ j) (cubicBasisTerm ξ j k j (stuartLandauTorus n p θ))) =
      p.limitCycleRadius ^ 2 * Real.sin (θ k - θ j + ξ) := by
  rw [slTangentInv_proj_cubicBasisTerm_pairwise_attractive, phaseGain_of_d_eq_zero hd,
    phaseShift_of_d_eq_zero hd, mul_one]
/-- Straight-isochron ($d = 0$) specialization of Class 4 (phase-independent, $(j, k, k)$). -/
theorem slTangentInv_proj_cubicBasisTerm_noPhaseDep_of_d_eq_zero (j k : Fin n) (θ : Fin n → ℝ) :
    slTangentInv p (θ j) (slProj p (θ j) (cubicBasisTerm ξ j k k (stuartLandauTorus n p θ))) =
      p.limitCycleRadius ^ 2 * Real.sin ξ := by
  rw [slTangentInv_proj_cubicBasisTerm_noPhaseDep, phaseGain_of_d_eq_zero hd,
    phaseShift_of_d_eq_zero hd, mul_one]
/-- Straight-isochron ($d = 0$) specialization of Class 5 (no self-dependence, $(j, k, l)$). -/
theorem slTangentInv_proj_cubicBasisTerm_noSelfDep_of_d_eq_zero (j k l : Fin n) (θ : Fin n → ℝ) :
    slTangentInv p (θ j) (slProj p (θ j) (cubicBasisTerm ξ j k l (stuartLandauTorus n p θ))) =
      p.limitCycleRadius ^ 2 * Real.sin (θ k - θ l + ξ) := by
  rw [slTangentInv_proj_cubicBasisTerm_noSelfDep, phaseGain_of_d_eq_zero hd,
    phaseShift_of_d_eq_zero hd, mul_one]
end CubicTaxonomyStraight

/-- Exhaustive index trichotomy for cubic monomials on `Fin 3` into non-PN classes, the asymmetric
$(2, -1, -1)$ PN class, or the symmetric $(1, 1, -2)$ PN class. -/
theorem fin3_cubic_index_trichotomy (j pIdx qIdx rIdx : Fin 3) :
    (j ∈ ({pIdx, qIdx} : Finset (Fin 3)) ∨ pIdx = rIdx ∨ qIdx = rIdx ∨ (pIdx = qIdx ∧ rIdx = j)) ∨
      (pIdx = qIdx ∧ pIdx ≠ j ∧ rIdx ≠ j ∧ pIdx ≠ rIdx) ∨
      (pIdx ≠ qIdx ∧ pIdx ≠ j ∧ qIdx ≠ j ∧ rIdx = j) := by
  fin_cases j <;> fin_cases pIdx <;> fin_cases qIdx <;> fin_cases rIdx <;> decide

/-- Sharp three-oscillator cubic index classification on `Fin 3` when `{j, pIdx, qIdx, rIdx}` spans
all three oscillators. -/
theorem fin3_cubic_threeBody_index_trichotomy {j pIdx qIdx rIdx : Fin 3}
    (hcard : ({j, pIdx, qIdx, rIdx} : Finset (Fin 3)).card = 3) :
    (j ∈ ({pIdx, qIdx} : Finset (Fin 3)) ∨ pIdx = rIdx ∨ qIdx = rIdx) ∨
      (pIdx = qIdx ∧ pIdx ≠ j ∧ rIdx ≠ j ∧ pIdx ≠ rIdx) ∨
      (pIdx ≠ qIdx ∧ pIdx ≠ j ∧ qIdx ≠ j ∧ rIdx = j) := by
  revert hcard; fin_cases j <;> fin_cases pIdx <;> fin_cases qIdx <;> fin_cases rIdx <;> decide

end GeneralCubicCoupling

/-! ### 3. Physical Nonpairwise (PN) Couplings on 3 Stuart–Landau Oscillators & Erratum 2A -/

private lemma sum_erase_fin3_zero {M : Type*} [AddCommMonoid M] (f : Fin 3 → Fin 3 → M) :
    (∑ k ∈ Finset.univ.erase (0 : Fin 3),
        ∑ l ∈ (Finset.univ.erase (0 : Fin 3)).erase k, f k l) = f 1 2 + f 2 1 := by
  rw [show (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} by decide, Finset.sum_pair (by decide),
    show ({1, 2} : Finset (Fin 3)).erase 1 = {2} by decide,
    show ({1, 2} : Finset (Fin 3)).erase 2 = {1} by decide, Finset.sum_singleton,
    Finset.sum_singleton]
private lemma sum_erase_fin3_one {M : Type*} [AddCommMonoid M] (f : Fin 3 → Fin 3 → M) :
    (∑ k ∈ Finset.univ.erase (1 : Fin 3),
        ∑ l ∈ (Finset.univ.erase (1 : Fin 3)).erase k, f k l) = f 0 2 + f 2 0 := by
  rw [show (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} by decide, Finset.sum_pair (by decide),
    show ({0, 2} : Finset (Fin 3)).erase 0 = {2} by decide,
    show ({0, 2} : Finset (Fin 3)).erase 2 = {0} by decide, Finset.sum_singleton,
    Finset.sum_singleton]
private lemma sum_erase_fin3_two {M : Type*} [AddCommMonoid M] (f : Fin 3 → Fin 3 → M) :
    (∑ k ∈ Finset.univ.erase (2 : Fin 3),
        ∑ l ∈ (Finset.univ.erase (2 : Fin 3)).erase k, f k l) = f 0 1 + f 1 0 := by
  rw [show (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} by decide, Finset.sum_pair (by decide),
    show ({0, 1} : Finset (Fin 3)).erase 0 = {1} by decide,
    show ({0, 1} : Finset (Fin 3)).erase 1 = {0} by decide, Finset.sum_singleton,
    Finset.sum_singleton]
private lemma sum_asymmetric_fin3 {M : Type*} [AddCommMonoid M] (j : Fin 3)
    (F : Fin 3 → Fin 3 → Fin 3 → M) :
    (∑ pIdx, ∑ qIdx, ∑ rIdx,
        if pIdx = qIdx ∧ pIdx ≠ j ∧ rIdx ≠ j ∧ rIdx ≠ pIdx then F pIdx qIdx rIdx else 0) =
      ∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k, F k k l := by
  match j with
  | 0 => rw [sum_erase_fin3_zero]; simp [Fin.sum_univ_three]
  | 1 => rw [sum_erase_fin3_one]; simp [Fin.sum_univ_three]
  | 2 => rw [sum_erase_fin3_two]; simp [Fin.sum_univ_three]
private lemma sum_symmetric_fin3 {M : Type*} [AddCommMonoid M] (j : Fin 3)
    (F : Fin 3 → Fin 3 → Fin 3 → M) :
    (∑ pIdx, ∑ qIdx, ∑ rIdx,
        if pIdx ≠ j ∧ qIdx ≠ j ∧ qIdx ≠ pIdx ∧ rIdx = j then F pIdx qIdx rIdx else 0) =
      ∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k, F k l j := by
  match j with
  | 0 => rw [sum_erase_fin3_zero]; simp [Fin.sum_univ_three]
  | 1 => rw [sum_erase_fin3_one]; simp [Fin.sum_univ_three]
  | 2 => rw [sum_erase_fin3_two]; simp [Fin.sum_univ_three]

/-! #### Asymmetric $(2, -1, -1)$ physical nonpairwise coupling -/

section AsymmetricPNCoupling
section AsymmetricDefs
variable (p : StuartLandauOscillator) (wAsym : Fin 3 → Fin 3 → Fin 3 → ℝ) (ξ : ℝ)

/-- Asymmetric $(2, -1, -1)$ physical nonpairwise cubic coupling. -/
noncomputable def asymmetricCubicSLCoupling (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun j ↦ Complex.exp (Complex.I * (ξ : ℂ)) *
    ∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
      (wAsym j k l : ℂ) * z k ^ 2 * star (z l)
theorem asymmetricCubicSLCoupling_def (z : Fin 3 → ℂ) :
    asymmetricCubicSLCoupling wAsym ξ z = fun j ↦ Complex.exp (Complex.I * (ξ : ℂ)) *
      ∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
        (wAsym j k l : ℂ) * z k ^ 2 * star (z l) := rfl
@[simp, grind =] theorem asymmetricCubicSLCoupling_apply (z : Fin 3 → ℂ) (j : Fin 3) :
    asymmetricCubicSLCoupling wAsym ξ z j = Complex.exp (Complex.I * (ξ : ℂ)) *
      ∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
        (wAsym j k l : ℂ) * z k ^ 2 * star (z l) := rfl

/-- Four-index weight tensor embedding `Dynamics.asymmetricCubicSLCoupling` into
`Dynamics.cubicSLCoupling`. -/
def asymmetricCubicWeights (j pIdx qIdx rIdx : Fin 3) : ℝ :=
  if pIdx = qIdx ∧ pIdx ≠ j ∧ rIdx ≠ j ∧ rIdx ≠ pIdx then wAsym j pIdx rIdx else 0
theorem asymmetricCubicWeights_def (j pIdx qIdx rIdx : Fin 3) :
    asymmetricCubicWeights wAsym j pIdx qIdx rIdx =
      if pIdx = qIdx ∧ pIdx ≠ j ∧ rIdx ≠ j ∧ rIdx ≠ pIdx then wAsym j pIdx rIdx else 0 := rfl

/-- First-order reduced phase velocity of `Dynamics.asymmetricCubicSLCoupling`. -/
noncomputable def slAsymmetricCubicPhase1 (θ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j ↦ p.limitCycleRadius ^ 2 * p.phaseGain *
    ∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
      wAsym j k l * Real.sin (2 * θ k - θ l - θ j + p.phaseShift ξ)
theorem slAsymmetricCubicPhase1_def (θ : Fin 3 → ℝ) :
    slAsymmetricCubicPhase1 p wAsym ξ θ = fun j ↦ p.limitCycleRadius ^ 2 * p.phaseGain *
      ∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
        wAsym j k l * Real.sin (2 * θ k - θ l - θ j + p.phaseShift ξ) := rfl
@[simp, grind =] theorem slAsymmetricCubicPhase1_apply (θ : Fin 3 → ℝ) (j : Fin 3) :
    slAsymmetricCubicPhase1 p wAsym ξ θ j = p.limitCycleRadius ^ 2 * p.phaseGain *
      ∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
        wAsym j k l * Real.sin (2 * θ k - θ l - θ j + p.phaseShift ξ) := rfl

/-- Identification of `Dynamics.asymmetricCubicSLCoupling` via `Dynamics.cubicSLCoupling`. -/
theorem cubicSLCoupling_asymmetricCubicWeights :
    cubicSLCoupling (asymmetricCubicWeights wAsym) ξ = asymmetricCubicSLCoupling wAsym ξ := by
  ext z j; rw [cubicSLCoupling_apply, asymmetricCubicSLCoupling_apply]; congr 1
  simp_rw [asymmetricCubicWeights_def, apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul,
    zero_mul]
  rw [sum_asymmetric_fin3]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Identification of `Dynamics.slAsymmetricCubicPhase1` via `Dynamics.slCubicPhase1`. -/
theorem slCubicPhase1_asymmetricCubicWeights :
    slCubicPhase1 p (asymmetricCubicWeights wAsym) ξ = slAsymmetricCubicPhase1 p wAsym ξ := by
  ext θ j; rw [slCubicPhase1_apply, slAsymmetricCubicPhase1_apply]; congr 1
  simp_rw [asymmetricCubicWeights_def, ite_mul, zero_mul]; rw [sum_asymmetric_fin3]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [two_mul]
/-- Smoothness (`C^∞` over `ℝ`) of `Dynamics.asymmetricCubicSLCoupling`. -/
theorem contDiff_asymmetricCubicSLCoupling : ContDiff ℝ ⊤ (asymmetricCubicSLCoupling wAsym ξ) := by
  rw [← cubicSLCoupling_asymmetricCubicWeights]; exact contDiff_cubicSLCoupling _ _
/-- First-order phase projection of `Dynamics.asymmetricCubicSLCoupling` on the three-torus. -/
theorem slNetworkTangentInv_proj_asymmetricCubicSLCoupling (θ : Fin 3 → ℝ) :
    slNetworkTangentInv 3 p θ
        (slNetworkProj 3 p θ (asymmetricCubicSLCoupling wAsym ξ (stuartLandauTorus 3 p θ))) =
      slAsymmetricCubicPhase1 p wAsym ξ θ := by
  rw [← cubicSLCoupling_asymmetricCubicWeights, ← slCubicPhase1_asymmetricCubicWeights]
  exact slNetworkTangentInv_proj_cubicSLCoupling p (asymmetricCubicWeights wAsym) ξ θ
/-- First-order $O(\varepsilon^2)$ conjugacy residual estimate for the asymmetric $(2, -1, -1)$ PN
phase reduction. -/
theorem isBigO_conjugacyResidual_stuartLandau_asymmetricCubic1 (θ : Fin 3 → ℝ) :
    (fun ε : ℝ ↦ conjugacyResidual
        (coupledOscillatorField (stuartLandauField p) (asymmetricCubicSLCoupling wAsym ξ) ε)
        (truncSeries1 (stuartLandauTorus 3 p)
          (slCubicEmbedding1 p (asymmetricCubicWeights wAsym) ξ) ε)
        (truncSeries1 (fun _ _ ↦ p.limitCycleFreq) (slAsymmetricCubicPhase1 p wAsym ξ) ε) θ)
      =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 := by
  rw [← cubicSLCoupling_asymmetricCubicWeights, ← slCubicPhase1_asymmetricCubicWeights]
  exact isBigO_conjugacyResidual_stuartLandau_cubic1 p (asymmetricCubicWeights wAsym) ξ θ
end AsymmetricDefs

/-- Explicit three-component formulas for `Dynamics.slAsymmetricCubicPhase1` at $d = 0$. -/
theorem slAsymmetricCubicPhase1_fin3_of_d_eq_zero {p : StuartLandauOscillator} (hd : p.d = 0)
    (wAsym : Fin 3 → Fin 3 → Fin 3 → ℝ) (ξ : ℝ) (θ : Fin 3 → ℝ) :
    slAsymmetricCubicPhase1 p wAsym ξ θ 0 = (-p.a / p.c) *
        (wAsym 0 1 2 * Real.sin (2 * θ 1 - θ 2 - θ 0 + ξ) +
          wAsym 0 2 1 * Real.sin (2 * θ 2 - θ 1 - θ 0 + ξ)) ∧
      slAsymmetricCubicPhase1 p wAsym ξ θ 1 = (-p.a / p.c) *
        (wAsym 1 0 2 * Real.sin (2 * θ 0 - θ 2 - θ 1 + ξ) +
          wAsym 1 2 0 * Real.sin (2 * θ 2 - θ 0 - θ 1 + ξ)) ∧
      slAsymmetricCubicPhase1 p wAsym ξ θ 2 = (-p.a / p.c) *
        (wAsym 2 0 1 * Real.sin (2 * θ 0 - θ 1 - θ 2 + ξ) +
          wAsym 2 1 0 * Real.sin (2 * θ 1 - θ 0 - θ 2 + ξ)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [slAsymmetricCubicPhase1_apply, sq_limitCycleRadius, phaseGain_of_d_eq_zero hd,
      phaseShift_of_d_eq_zero hd, mul_one, sum_erase_fin3_zero, sum_erase_fin3_one,
      sum_erase_fin3_two]

/-- Unit-radius ($a = -c$, $d = 0$) specialization matching `\label{eq:reduced_cubic1}`. -/
theorem slAsymmetricCubicPhase1_fin3_of_unitRadius {p : StuartLandauOscillator} (hd : p.d = 0)
    (hR : p.a = -p.c) (wAsym : Fin 3 → Fin 3 → Fin 3 → ℝ) (ξ : ℝ) (θ : Fin 3 → ℝ) :
    slAsymmetricCubicPhase1 p wAsym ξ θ 0 = wAsym 0 1 2 * Real.sin (2 * θ 1 - θ 2 - θ 0 + ξ) +
        wAsym 0 2 1 * Real.sin (2 * θ 2 - θ 1 - θ 0 + ξ) ∧
      slAsymmetricCubicPhase1 p wAsym ξ θ 1 = wAsym 1 0 2 * Real.sin (2 * θ 0 - θ 2 - θ 1 + ξ) +
        wAsym 1 2 0 * Real.sin (2 * θ 2 - θ 0 - θ 1 + ξ) ∧
      slAsymmetricCubicPhase1 p wAsym ξ θ 2 = wAsym 2 0 1 * Real.sin (2 * θ 0 - θ 1 - θ 2 + ξ) +
        wAsym 2 1 0 * Real.sin (2 * θ 1 - θ 0 - θ 2 + ξ) := by
  have hunit : -p.a / p.c = 1 := by rw [hR, neg_neg, div_self p.c_ne_zero]
  obtain ⟨h0, h1, h2⟩ := slAsymmetricCubicPhase1_fin3_of_d_eq_zero hd wAsym ξ θ
  rw [hunit, one_mul] at h0 h1 h2; exact ⟨h0, h1, h2⟩

/-- Counterexample on `Dynamics.radiusSqrtTwoStuartLandau` ($R^2 = 2$) refuting the unscaled
right-hand side of `\label{eq:reduced_cubic1}`. -/
theorem not_slAsymmetricCubicPhase1_eq_unscaled :
    let θ : Fin 3 → ℝ := ![0, Real.pi / 4, 0]
    slAsymmetricCubicPhase1 radiusSqrtTwoStuartLandau (fun _ _ _ ↦ 1) 0 θ 0 ≠
      Real.sin (2 * θ 1 - θ 2 - θ 0) + Real.sin (2 * θ 2 - θ 1 - θ 0) := by
  intro θ heq
  have h0 := (slAsymmetricCubicPhase1_fin3_of_d_eq_zero radiusSqrtTwoStuartLandau_d
    (fun _ _ _ ↦ 1) 0 θ).1
  rw [radiusSqrtTwoStuartLandau_a, radiusSqrtTwoStuartLandau_c] at h0
  simp only [add_zero, one_mul] at h0; rw [h0] at heq
  have hsum_zero : Real.sin (2 * θ 1 - θ 2 - θ 0) + Real.sin (2 * θ 2 - θ 1 - θ 0) = 0 := by
    linarith
  have ha1 : 2 * θ 1 - θ 2 - θ 0 = Real.pi / 2 := by
    rw [show θ 0 = 0 from rfl, show θ 1 = Real.pi / 4 from rfl, show θ 2 = 0 from rfl]; ring
  have ha2 : 2 * θ 2 - θ 1 - θ 0 = -(Real.pi / 4) := by
    rw [show θ 0 = 0 from rfl, show θ 1 = Real.pi / 4 from rfl, show θ 2 = 0 from rfl]; ring
  rw [ha1, ha2, Real.sin_pi_div_two, Real.sin_neg, Real.sin_pi_div_four] at hsum_zero
  nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
end AsymmetricPNCoupling

/-! #### Symmetric $(1, 1, -2)$ physical nonpairwise coupling -/

section SymmetricPNCoupling
section SymmetricDefs
variable (p : StuartLandauOscillator) (wSym : Fin 3 → Fin 3 → Fin 3 → ℝ) (ξ : ℝ)

/-- Symmetric $(1, 1, -2)$ physical nonpairwise cubic coupling. -/
noncomputable def symmetricCubicSLCoupling (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun j ↦ Complex.exp (Complex.I * (ξ : ℂ)) *
    ∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
      (wSym j k l : ℂ) * z k * z l * star (z j)
theorem symmetricCubicSLCoupling_def (z : Fin 3 → ℂ) :
    symmetricCubicSLCoupling wSym ξ z = fun j ↦ Complex.exp (Complex.I * (ξ : ℂ)) *
      ∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
        (wSym j k l : ℂ) * z k * z l * star (z j) := rfl
@[simp, grind =] theorem symmetricCubicSLCoupling_apply (z : Fin 3 → ℂ) (j : Fin 3) :
    symmetricCubicSLCoupling wSym ξ z j = Complex.exp (Complex.I * (ξ : ℂ)) *
      ∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
        (wSym j k l : ℂ) * z k * z l * star (z j) := rfl

/-- Four-index weight tensor embedding `Dynamics.symmetricCubicSLCoupling` into
`Dynamics.cubicSLCoupling`. -/
def symmetricCubicWeights (j pIdx qIdx rIdx : Fin 3) : ℝ :=
  if pIdx ≠ j ∧ qIdx ≠ j ∧ qIdx ≠ pIdx ∧ rIdx = j then wSym j pIdx qIdx else 0
theorem symmetricCubicWeights_def (j pIdx qIdx rIdx : Fin 3) :
    symmetricCubicWeights wSym j pIdx qIdx rIdx =
      if pIdx ≠ j ∧ qIdx ≠ j ∧ qIdx ≠ pIdx ∧ rIdx = j then wSym j pIdx qIdx else 0 := rfl

/-- First-order reduced phase velocity of `Dynamics.symmetricCubicSLCoupling`. -/
noncomputable def slSymmetricCubicPhase1 (θ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j ↦ p.limitCycleRadius ^ 2 * p.phaseGain *
    ∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
      wSym j k l * Real.sin (θ k + θ l - 2 * θ j + p.phaseShift ξ)
theorem slSymmetricCubicPhase1_def (θ : Fin 3 → ℝ) :
    slSymmetricCubicPhase1 p wSym ξ θ = fun j ↦ p.limitCycleRadius ^ 2 * p.phaseGain *
      ∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
        wSym j k l * Real.sin (θ k + θ l - 2 * θ j + p.phaseShift ξ) := rfl
@[simp, grind =] theorem slSymmetricCubicPhase1_apply (θ : Fin 3 → ℝ) (j : Fin 3) :
    slSymmetricCubicPhase1 p wSym ξ θ j = p.limitCycleRadius ^ 2 * p.phaseGain *
      ∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
        wSym j k l * Real.sin (θ k + θ l - 2 * θ j + p.phaseShift ξ) := rfl

/-- Identification of `Dynamics.symmetricCubicSLCoupling` via `Dynamics.cubicSLCoupling`. -/
theorem cubicSLCoupling_symmetricCubicWeights :
    cubicSLCoupling (symmetricCubicWeights wSym) ξ = symmetricCubicSLCoupling wSym ξ := by
  ext z j; rw [cubicSLCoupling_apply, symmetricCubicSLCoupling_apply]; congr 1
  simp_rw [symmetricCubicWeights_def, apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul,
    zero_mul]
  exact sum_symmetric_fin3 j _
/-- Identification of `Dynamics.slSymmetricCubicPhase1` via `Dynamics.slCubicPhase1`. -/
theorem slCubicPhase1_symmetricCubicWeights :
    slCubicPhase1 p (symmetricCubicWeights wSym) ξ = slSymmetricCubicPhase1 p wSym ξ := by
  ext θ j; rw [slCubicPhase1_apply, slSymmetricCubicPhase1_apply]; congr 1
  simp_rw [symmetricCubicWeights_def, ite_mul, zero_mul]; rw [sum_symmetric_fin3]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by congr 2; ring
/-- Smoothness (`C^∞` over `ℝ`) of `Dynamics.symmetricCubicSLCoupling`. -/
theorem contDiff_symmetricCubicSLCoupling : ContDiff ℝ ⊤ (symmetricCubicSLCoupling wSym ξ) := by
  rw [← cubicSLCoupling_symmetricCubicWeights]; exact contDiff_cubicSLCoupling _ _
/-- First-order phase projection of `Dynamics.symmetricCubicSLCoupling` on the three-torus. -/
theorem slNetworkTangentInv_proj_symmetricCubicSLCoupling (θ : Fin 3 → ℝ) :
    slNetworkTangentInv 3 p θ
        (slNetworkProj 3 p θ (symmetricCubicSLCoupling wSym ξ (stuartLandauTorus 3 p θ))) =
      slSymmetricCubicPhase1 p wSym ξ θ := by
  rw [← cubicSLCoupling_symmetricCubicWeights, ← slCubicPhase1_symmetricCubicWeights]
  exact slNetworkTangentInv_proj_cubicSLCoupling p (symmetricCubicWeights wSym) ξ θ
/-- First-order $O(\varepsilon^2)$ conjugacy residual estimate for the symmetric $(1, 1, -2)$ PN
phase reduction. -/
theorem isBigO_conjugacyResidual_stuartLandau_symmetricCubic1 (θ : Fin 3 → ℝ) :
    (fun ε : ℝ ↦ conjugacyResidual
        (coupledOscillatorField (stuartLandauField p) (symmetricCubicSLCoupling wSym ξ) ε)
        (truncSeries1 (stuartLandauTorus 3 p)
          (slCubicEmbedding1 p (symmetricCubicWeights wSym) ξ) ε)
        (truncSeries1 (fun _ _ ↦ p.limitCycleFreq) (slSymmetricCubicPhase1 p wSym ξ) ε) θ)
      =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 := by
  rw [← cubicSLCoupling_symmetricCubicWeights, ← slCubicPhase1_symmetricCubicWeights]
  exact isBigO_conjugacyResidual_stuartLandau_cubic1 p (symmetricCubicWeights wSym) ξ θ
end SymmetricDefs

/-- Explicit three-component formulas for `Dynamics.slSymmetricCubicPhase1` under weight symmetry
(`∀ j k l, wSym j k l = wSym j l k`) and straight isochrons ($d = 0$). -/
theorem slSymmetricCubicPhase1_fin3_of_d_eq_zero {p : StuartLandauOscillator} (hd : p.d = 0)
    {wSym : Fin 3 → Fin 3 → Fin 3 → ℝ} (hsym : ∀ j k l, wSym j k l = wSym j l k) (ξ : ℝ)
    (θ : Fin 3 → ℝ) :
    slSymmetricCubicPhase1 p wSym ξ θ 0 =
        2 * p.limitCycleRadius ^ 2 * wSym 0 1 2 * Real.sin (θ 1 + θ 2 - 2 * θ 0 + ξ) ∧
      slSymmetricCubicPhase1 p wSym ξ θ 1 =
        2 * p.limitCycleRadius ^ 2 * wSym 1 0 2 * Real.sin (θ 0 + θ 2 - 2 * θ 1 + ξ) ∧
      slSymmetricCubicPhase1 p wSym ξ θ 2 =
        2 * p.limitCycleRadius ^ 2 * wSym 2 0 1 * Real.sin (θ 0 + θ 1 - 2 * θ 2 + ξ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [slSymmetricCubicPhase1_apply, phaseGain_of_d_eq_zero hd, phaseShift_of_d_eq_zero hd,
      mul_one, sum_erase_fin3_zero, hsym 0 2 1,
      show θ 2 + θ 1 - 2 * θ 0 + ξ = θ 1 + θ 2 - 2 * θ 0 + ξ by ring]; ring
  · rw [slSymmetricCubicPhase1_apply, phaseGain_of_d_eq_zero hd, phaseShift_of_d_eq_zero hd,
      mul_one, sum_erase_fin3_one, hsym 1 2 0,
      show θ 2 + θ 0 - 2 * θ 1 + ξ = θ 0 + θ 2 - 2 * θ 1 + ξ by ring]; ring
  · rw [slSymmetricCubicPhase1_apply, phaseGain_of_d_eq_zero hd, phaseShift_of_d_eq_zero hd,
      mul_one, sum_erase_fin3_two, hsym 2 1 0,
      show θ 1 + θ 0 - 2 * θ 2 + ξ = θ 0 + θ 1 - 2 * θ 2 + ξ by ring]; ring

/-- Unit-radius ($a = -c$, $d = 0$) specialization matching `\label{eq:reduced_cubic2}`. -/
theorem slSymmetricCubicPhase1_fin3_of_unitRadius {p : StuartLandauOscillator} (hd : p.d = 0)
    (hR : p.a = -p.c) {wSym : Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hsym : ∀ j k l, wSym j k l = wSym j l k) (ξ : ℝ) (θ : Fin 3 → ℝ) :
    slSymmetricCubicPhase1 p wSym ξ θ 0 = 2 * wSym 0 1 2 * Real.sin (θ 1 + θ 2 - 2 * θ 0 + ξ) ∧
      slSymmetricCubicPhase1 p wSym ξ θ 1 = 2 * wSym 1 0 2 * Real.sin (θ 0 + θ 2 - 2 * θ 1 + ξ) ∧
      slSymmetricCubicPhase1 p wSym ξ θ 2 =
        2 * wSym 2 0 1 * Real.sin (θ 0 + θ 1 - 2 * θ 2 + ξ) := by
  have hsq : p.limitCycleRadius ^ 2 = 1 := by
    rw [sq_limitCycleRadius, hR, neg_neg, div_self p.c_ne_zero]
  obtain ⟨h0, h1, h2⟩ := slSymmetricCubicPhase1_fin3_of_d_eq_zero hd hsym ξ θ
  rw [hsq, mul_one] at h0 h1 h2; exact ⟨h0, h1, h2⟩

/-- Counterexample on `Dynamics.radiusSqrtTwoStuartLandau` ($R^2 = 2$) refuting the unscaled
right-hand side of `\label{eq:reduced_cubic2}`. -/
theorem not_slSymmetricCubicPhase1_eq_unscaled :
    let θ : Fin 3 → ℝ := ![0, Real.pi / 4, 0]
    slSymmetricCubicPhase1 radiusSqrtTwoStuartLandau (fun _ _ _ ↦ 1) 0 θ 0 ≠
      2 * Real.sin (θ 1 + θ 2 - 2 * θ 0) := by
  intro θ heq
  have h0 := (slSymmetricCubicPhase1_fin3_of_d_eq_zero radiusSqrtTwoStuartLandau_d
    (wSym := fun _ _ _ ↦ 1) (fun _ _ _ ↦ rfl) 0 θ).1
  rw [sq_limitCycleRadius_radiusSqrtTwoStuartLandau] at h0
  simp only [add_zero, mul_one] at h0; rw [h0] at heq
  have hsin_zero : Real.sin (θ 1 + θ 2 - 2 * θ 0) = 0 := by linarith
  have ha : θ 1 + θ 2 - 2 * θ 0 = Real.pi / 4 := by
    rw [show θ 0 = 0 from rfl, show θ 1 = Real.pi / 4 from rfl, show θ 2 = 0 from rfl]; ring
  rw [ha, Real.sin_pi_div_four] at hsin_zero
  linarith [show (0 : ℝ) < Real.sqrt 2 / 2 by positivity]
end SymmetricPNCoupling

end Papers.arxiv_2609_20632
