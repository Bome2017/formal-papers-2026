module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Y. Chitov, "Unwithered Majorana
   fermions in the bulk of a quantum chain", arXiv:2607.29615 (v1),
   https://arxiv.org/abs/2607.29615v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29615.Model
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fourier–Bogoliubov Diagonalization and Generating Symbol of the XY Chain

Formalization of Appendix A of Gennady Y. Chitov, *"Unwithered Majorana fermions in the bulk of a
quantum chain"* (`arXiv:2607.29615v1`) under standard Lean axioms:
1. Discrete Fourier transforms `fourierMajoranaAOp`, `fourierMajoranaBOp`, `fourierDiracCreateOp`,
   `fourierDiracAnnihilateOp` on `QubitSpace N`, Hermitian conjugation $a^\dagger(m) = a(-m)$,
   $b^\dagger(m) = b(-m)$, and canonical momentum-space anticommutation relations.
2. Periodic Majorana $XY$ Hamiltonian `xyMajoranaHamiltonianPeriodic` ($J = 1$), exact boundary
   parity relation to `xySpinHamiltonianPeriodic` (agreeing on the odd fermion-number parity
   sector $O_z(N) = -(-1)^N$), complex dispersion symbol `xyDispersionSymbol`, Fourier
   representation `xyMajoranaHamiltonianPeriodic_eq_fourier`, Dirac quadratic identity
   `majoranaFourierQuadratic_eq_dirac`, and Bogoliubov diagonalization
   `xyMajoranaHamiltonianPeriodic_eq_bogoliubov` under modulo-$2\pi$ odd/periodic phase hypotheses.
3. Rational Lee–Yang symbol ratio `leeYangSymbolRatio`, unit-circle identity
   `leeYangSymbolRatio_unitCircle`, inversion and field-reversal symmetries, disorder-line
   generating symbol `disorderLineGeneratingSymbol` with exact Fourier and unit-circle Cauchy
   contour integral evaluations `fourierIntegral_disorderLineGeneratingSymbol` and
   `circleIntegral_disorderLineGeneratingSymbol` (`\eqref{Gn}`).

## Main declarations

- `Papers.arxiv_2607_29615.waveNumber`, `Papers.arxiv_2607_29615.fourierMajoranaAOp`,
  `Papers.arxiv_2607_29615.fourierMajoranaBOp`, `Papers.arxiv_2607_29615.fourierDiracCreateOp`,
  `Papers.arxiv_2607_29615.fourierDiracAnnihilateOp`,
  `Papers.arxiv_2607_29615.adjoint_fourierMajoranaAOp`,
  `Papers.arxiv_2607_29615.adjoint_fourierMajoranaBOp`,
  `Papers.arxiv_2607_29615.anticommutatorOp_fourierMajoranaAOp`,
  `Papers.arxiv_2607_29615.anticommutatorOp_fourierMajoranaBOp`,
  `Papers.arxiv_2607_29615.anticommutatorOp_fourierMajoranaAOp_fourierMajoranaBOp`
- `Papers.arxiv_2607_29615.xyMajoranaHamiltonianPeriodic`,
  `Papers.arxiv_2607_29615.xySpinHamiltonianPeriodic_eq_majoranaOpen_add_parity_boundary`,
  `Papers.arxiv_2607_29615.xySpinHamiltonianPeriodic_eq_majoranaPeriodic_of_odd_parity`,
  `Papers.arxiv_2607_29615.xyDispersionSymbol`,
  `Papers.arxiv_2607_29615.normSq_xyDispersionSymbol`,
  `Papers.arxiv_2607_29615.xyMajoranaHamiltonianPeriodic_eq_fourier`,
  `Papers.arxiv_2607_29615.majoranaFourierQuadratic_eq_dirac`,
  `Papers.arxiv_2607_29615.bogoliubovMajoranaBOp`,
  `Papers.arxiv_2607_29615.bogoliubov_preserves_conj_and_CAR`,
  `Papers.arxiv_2607_29615.xyMajoranaHamiltonianPeriodic_eq_bogoliubov`
- `Papers.arxiv_2607_29615.leeYangSymbolRatio`,
  `Papers.arxiv_2607_29615.leeYangSymbolRatio_unitCircle`,
  `Papers.arxiv_2607_29615.leeYangSymbolRatio_inv`,
  `Papers.arxiv_2607_29615.leeYangSymbolRatio_neg_field`,
  `Papers.arxiv_2607_29615.disorderLineGeneratingSymbol`,
  `Papers.arxiv_2607_29615.leeYangSymbolRatio_disorderLine`,
  `Papers.arxiv_2607_29615.fourierIntegral_disorderLineGeneratingSymbol`,
  `Papers.arxiv_2607_29615.circleIntegral_div_two_pi_I_eq_fourierIntegral`,
  `Papers.arxiv_2607_29615.circleIntegral_disorderLineGeneratingSymbol`

## Source correspondence

- `Bulk-Majorana-DL.tex` (`arXiv:2607.29615v1`), Appendix A and
  equations `\label{XYMaj}`, `\label{DzDL}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_29615

open scoped InnerProductSpace
open QuantumInformation

section PrivateHelpers

private lemma inv_sqrt_nat_sq {N : ℕ} (hN : 1 ≤ N) :
    (((1 / Real.sqrt N : ℝ) : ℂ)) * (((1 / Real.sqrt N : ℝ) : ℂ)) * (N : ℂ) = 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hreal : (1 / Real.sqrt N) * (1 / Real.sqrt N) * (N : ℝ) = 1 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt hN_pos.le, one_div_mul_cancel hN_pos.ne']
  exact_mod_cast hreal

private lemma rootOfUnity_sum {N : ℕ} (hN : 1 ≤ N) (k : ℤ) :
    (∑ n : Fin N, Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) / (N : ℝ) * (n.1 : ℝ)))) =
      if k % (N : ℤ) = 0 then (N : ℂ) else 0 := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set ω : ℂ := Complex.exp (2 * Real.pi * (k : ℂ) / (N : ℂ) * Complex.I)
  have hterm : ∀ n : Fin N,
      Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) / (N : ℝ) * (n.1 : ℝ))) = ω ^ n.1 := by
    intro n; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hterm, Fin.sum_univ_eq_sum_range]
  split_ifs with hmod
  · obtain ⟨t, rfl⟩ := Int.dvd_of_emod_eq_zero hmod
    have hω : ω = 1 := by
      have harg : 2 * (Real.pi : ℂ) * ((N : ℤ) * t : ℤ) / (N : ℂ) * Complex.I =
          (t : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hNc]
      rw [show ω = Complex.exp (2 * Real.pi * ((N : ℤ) * t : ℤ) / (N : ℂ) * Complex.I) from rfl,
        harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hω]
  · have hω_ne : ω ≠ 1 := by
      intro hω1
      rw [Complex.exp_eq_one_iff] at hω1
      obtain ⟨t, ht⟩ := hω1
      have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hk_eq : (k : ℂ) = ((N : ℤ) * t : ℤ) := by
        push_cast
        calc (k : ℂ) = (2 * Real.pi * (k : ℂ) / (N : ℂ) * Complex.I) * (N : ℂ) /
              (2 * Real.pi * Complex.I) := by field_simp [hNc, hpi, hI]
          _ = ((t : ℂ) * (2 * Real.pi * Complex.I)) * (N : ℂ) /
              (2 * Real.pi * Complex.I) := by rw [ht]
          _ = (N : ℂ) * (t : ℂ) := by field_simp [hpi, hI]
      exact hmod (Int.emod_eq_zero_of_dvd ⟨t, Int.cast_injective hk_eq⟩)
    have hω_pow : ω ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (2 * Real.pi * (k : ℂ) / (N : ℂ) * Complex.I) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hNc]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom := geom_sum_mul ω N
    rw [hω_pow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne)

private lemma int_periodic_shift {α : Type*} (f : ℤ → α) {N : ℕ}
    (hper : ∀ m, f (m + N) = f m) (k x : ℤ) : f (x + k * (N : ℤ)) = f x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show x + ((k + 1 : ℤ) * (N : ℤ)) = (x + k * (N : ℤ)) + N by ring, hper, ih]
  | pred k ih =>
    have hs := hper (x + (-(k : ℤ) - 1) * (N : ℤ))
    rw [show (x + (-(k : ℤ) - 1) * (N : ℤ)) + N = x + (-(k : ℤ)) * (N : ℤ) by ring] at hs
    rw [← hs, ih]

private lemma int_periodic_emod {α : Type*} (f : ℤ → α) {N : ℕ}
    (hper : ∀ m, f (m + N) = f m) (x : ℤ) : f (x % (N : ℤ)) = f x := by
  have hx : x = x % (N : ℤ) + (x / (N : ℤ)) * (N : ℤ) := by
    linarith [Int.emod_add_mul_ediv x (N : ℤ)]
  conv_rhs => rw [hx]
  exact (int_periodic_shift f hper (x / (N : ℤ)) (x % (N : ℤ))).symm

private lemma dirac_from_majorana_pair {N : ℕ}
    (A₁ B₁ A₂ B₂ : QubitSpace N →ₗ[ℂ] QubitSpace N)
    (hAB : anticommutatorOp A₁ B₂ = 0) :
    ((1 / 2 : ℂ) • (A₁ + Complex.I • B₁)) ∘ₗ ((1 / 2 : ℂ) • (A₂ - Complex.I • B₂)) =
      (1 / 4 : ℂ) • (A₁ ∘ₗ A₂) + (1 / 4 : ℂ) • (B₁ ∘ₗ B₂) +
        (Complex.I / 4) • (B₁ ∘ₗ A₂) + (Complex.I / 4) • (B₂ ∘ₗ A₁) := by
  have hanti : A₁ ∘ₗ B₂ = -(B₂ ∘ₗ A₁) := eq_neg_of_add_eq_zero_left hAB
  refine LinearMap.ext fun ψ ↦ ?_
  have hanti_ψ := DFunLike.congr_fun hanti ψ
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.neg_apply, map_sub, LinearMap.map_smul] at hanti_ψ ⊢
  calc (1 / 2 : ℂ) • ((1 / 2 : ℂ) • (A₁ (A₂ ψ) - Complex.I • A₁ (B₂ ψ)) +
          Complex.I • ((1 / 2 : ℂ) • (B₁ (A₂ ψ) - Complex.I • B₁ (B₂ ψ))))
      = (1 / 4 : ℂ) • A₁ (A₂ ψ) + (-(Complex.I ^ 2) * (1 / 4 : ℂ)) • B₁ (B₂ ψ) +
          (Complex.I * (1 / 4 : ℂ)) • B₁ (A₂ ψ) - (Complex.I * (1 / 4 : ℂ)) • A₁ (B₂ ψ) := by
        module
    _ = (1 / 4 : ℂ) • A₁ (A₂ ψ) + (1 / 4 : ℂ) • B₁ (B₂ ψ) +
          (Complex.I / 4) • B₁ (A₂ ψ) + (Complex.I / 4) • B₂ (A₁ ψ) := by
        rw [hanti_ψ, Complex.I_sq]; module

private lemma dirac_quad_sum_identity {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (s : Finset ι) (E : ι → ℂ) (AA BB BA BA' ID : ι → V)
    (hAA : ∑ m ∈ s, E m • AA m = ∑ m ∈ s, E m • ID m)
    (hBB : ∑ m ∈ s, E m • BB m = ∑ m ∈ s, E m • ID m)
    (hBA : ∑ m ∈ s, E m • BA' m = ∑ m ∈ s, E m • BA m) :
    (Complex.I / 2) • ∑ m ∈ s, E m • BA m =
      ∑ m ∈ s, E m • (((1 / 4 : ℂ) • AA m + (1 / 4 : ℂ) • BB m +
        (Complex.I / 4) • BA m + (Complex.I / 4) • BA' m) - (1 / 2 : ℂ) • ID m) := by
  have hsplit : ∀ m ∈ s,
      E m • (((1 / 4 : ℂ) • AA m + (1 / 4 : ℂ) • BB m +
        (Complex.I / 4) • BA m + (Complex.I / 4) • BA' m) - (1 / 2 : ℂ) • ID m) =
      (1 / 4 : ℂ) • (E m • AA m) + (1 / 4 : ℂ) • (E m • BB m) +
        (Complex.I / 4) • (E m • BA m) + (Complex.I / 4) • (E m • BA' m) -
        (1 / 2 : ℂ) • (E m • ID m) := fun _ _ ↦ by module
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
    ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum, hAA, hBB, hBA]
  module

lemma integral_cexp_int_mul (n : ℤ) :
    ∫ k in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (k : ℂ) * (n : ℂ)) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hn
  · subst hn; simp [two_mul]
  · have hn_ne : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hI_ne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hderiv : ∀ k ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (n : ℂ)) /
          (Complex.I * (n : ℂ)))
          (Complex.exp (Complex.I * (k : ℂ) * (n : ℂ))) k := by
      intro k _
      have h1 : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ) * (n : ℂ))
          (Complex.I * (1 : ℂ) * (n : ℂ)) k := by
        simpa using ((Complex.ofRealCLM.hasDerivAt).const_mul Complex.I).mul_const (n : ℂ)
      have h2 := ((Complex.hasDerivAt_exp _).comp k h1).div_const (Complex.I * (n : ℂ))
      exact h2.congr_deriv (by field_simp [hI_ne, hn_ne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have htop : Complex.I * (Real.pi : ℂ) * (n : ℂ) = (n : ℂ) * (Real.pi * Complex.I) := by ring
    have hbot : Complex.I * ((-Real.pi : ℝ) : ℂ) * (n : ℂ) =
        (-n : ℤ) * (Real.pi * Complex.I) := by push_cast; ring
    rw [htop, hbot, Complex.exp_int_mul, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    simp [← inv_zpow]

lemma integral_cos_int_mul_symm (n : ℤ) :
    ∫ k in (-Real.pi)..Real.pi, Real.cos ((n : ℝ) * k) =
      if n = 0 then 2 * Real.pi else 0 := by
  have hre : ∀ k : ℝ,
      (Complex.exp (Complex.I * (k : ℂ) * (n : ℂ))).re = Real.cos ((n : ℝ) * k) := by
    intro k
    have harg : Complex.I * (k : ℂ) * (n : ℂ) = (((n : ℝ) * k : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  have hint : IntervalIntegrable (fun k : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (n : ℂ)))
      MeasureTheory.volume (-Real.pi) Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm hint
  simp only [Complex.reCLM_apply] at hcomm
  rw [← funext hre, hcomm, integral_cexp_int_mul]
  split_ifs <;> simp [Complex.mul_re]

end PrivateHelpers

section FourierFermions

/-- Discrete momentum wave number $k_m = 2\pi m / N$ on a periodic $N$-site chain. -/
noncomputable def waveNumber (N : ℕ) (m : ℤ) : ℝ := 2 * Real.pi * (m : ℝ) / (N : ℝ)

/-- Definitional expansion of `waveNumber`. -/
@[simp, grind =]
lemma waveNumber_def (N : ℕ) (m : ℤ) : waveNumber N m = 2 * Real.pi * (m : ℝ) / (N : ℝ) := by
  dsimp only [waveNumber]

/-- Wave number negation: $k_{-m} = -k_m$. -/
lemma waveNumber_neg (N : ℕ) (m : ℤ) : waveNumber N (-m) = -waveNumber N m := by
  simp only [waveNumber_def, Int.cast_neg]; ring

/-- Brillouin-zone periodicity of wave numbers: $k_{m + N} = k_m + 2\pi$ for $N \ge 1$. -/
lemma waveNumber_add_nat {N : ℕ} (hN : 1 ≤ N) (m : ℤ) :
    waveNumber N (m + N) = waveNumber N m + 2 * Real.pi := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [waveNumber_def, Int.cast_add, Int.cast_natCast]; field_simp [hN_ne]

/-- Discrete Fourier transform of the $a$-type Majorana fermion operators:
$$a(m) = \frac{1}{\sqrt{N}} \sum_{n=0}^{N-1} e^{i k_m n} a_n.$$ -/
noncomputable def fourierMajoranaAOp (N : ℕ) (m : ℤ) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  ((1 / Real.sqrt N : ℝ) : ℂ) •
    ∑ n : Fin N, Complex.exp (Complex.I * (waveNumber N m * (n.1 : ℝ))) • majoranaAOp n

/-- Definitional expansion of `fourierMajoranaAOp`. -/
lemma fourierMajoranaAOp_def (N : ℕ) (m : ℤ) :
    fourierMajoranaAOp N m =
      ((1 / Real.sqrt N : ℝ) : ℂ) •
        ∑ n : Fin N, Complex.exp (Complex.I * (waveNumber N m * (n.1 : ℝ))) • majoranaAOp n := by
  dsimp only [fourierMajoranaAOp]

/-- Application of `fourierMajoranaAOp` to a state vector. -/
@[simp, grind =]
lemma fourierMajoranaAOp_apply (N : ℕ) (m : ℤ) (ψ : QubitSpace N) :
    fourierMajoranaAOp N m ψ =
      ((1 / Real.sqrt N : ℝ) : ℂ) •
        ∑ n : Fin N, Complex.exp (Complex.I * (waveNumber N m * (n.1 : ℝ))) • majoranaAOp n ψ := by
  rw [fourierMajoranaAOp_def]; simp only [LinearMap.smul_apply, LinearMap.sum_apply]

/-- Discrete Fourier transform of the $b$-type Majorana fermion operators:
$$b(m) = \frac{1}{\sqrt{N}} \sum_{n=0}^{N-1} e^{i k_m n} b_n.$$ -/
noncomputable def fourierMajoranaBOp (N : ℕ) (m : ℤ) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  ((1 / Real.sqrt N : ℝ) : ℂ) •
    ∑ n : Fin N, Complex.exp (Complex.I * (waveNumber N m * (n.1 : ℝ))) • majoranaBOp n

/-- Definitional expansion of `fourierMajoranaBOp`. -/
lemma fourierMajoranaBOp_def (N : ℕ) (m : ℤ) :
    fourierMajoranaBOp N m =
      ((1 / Real.sqrt N : ℝ) : ℂ) •
        ∑ n : Fin N, Complex.exp (Complex.I * (waveNumber N m * (n.1 : ℝ))) • majoranaBOp n := by
  dsimp only [fourierMajoranaBOp]

/-- Application of `fourierMajoranaBOp` to a state vector. -/
@[simp, grind =]
lemma fourierMajoranaBOp_apply (N : ℕ) (m : ℤ) (ψ : QubitSpace N) :
    fourierMajoranaBOp N m ψ =
      ((1 / Real.sqrt N : ℝ) : ℂ) •
        ∑ n : Fin N, Complex.exp (Complex.I * (waveNumber N m * (n.1 : ℝ))) • majoranaBOp n ψ := by
  rw [fourierMajoranaBOp_def]; simp only [LinearMap.smul_apply, LinearMap.sum_apply]

/-- Momentum-space Dirac operator $\tilde c(m) = \frac{1}{2}(a(m) - i b(m))$, satisfying
$\tilde c(-m) = (c^\dagger(m))^\dagger = c(m)$. -/
noncomputable def fourierDiracAnnihilateOp (N : ℕ) (m : ℤ) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  (1 / 2 : ℂ) • (fourierMajoranaAOp N m - Complex.I • fourierMajoranaBOp N m)

/-- Definitional expansion of `fourierDiracAnnihilateOp`. -/
lemma fourierDiracAnnihilateOp_def (N : ℕ) (m : ℤ) :
    fourierDiracAnnihilateOp N m =
      (1 / 2 : ℂ) • (fourierMajoranaAOp N m - Complex.I • fourierMajoranaBOp N m) := by
  dsimp only [fourierDiracAnnihilateOp]

/-- Application of `fourierDiracAnnihilateOp` to a state vector. -/
@[simp, grind =]
lemma fourierDiracAnnihilateOp_apply (N : ℕ) (m : ℤ) (ψ : QubitSpace N) :
    fourierDiracAnnihilateOp N m ψ =
      (1 / 2 : ℂ) • (fourierMajoranaAOp N m ψ - Complex.I • fourierMajoranaBOp N m ψ) := by
  rw [fourierDiracAnnihilateOp_def]; simp only [LinearMap.smul_apply, LinearMap.sub_apply]

/-- Momentum-space Dirac creation operator $c^\dagger(m) = \frac{1}{2}(a(m) + i b(m))$. -/
noncomputable def fourierDiracCreateOp (N : ℕ) (m : ℤ) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  (1 / 2 : ℂ) • (fourierMajoranaAOp N m + Complex.I • fourierMajoranaBOp N m)

/-- Definitional expansion of `fourierDiracCreateOp`. -/
lemma fourierDiracCreateOp_def (N : ℕ) (m : ℤ) :
    fourierDiracCreateOp N m =
      (1 / 2 : ℂ) • (fourierMajoranaAOp N m + Complex.I • fourierMajoranaBOp N m) := by
  dsimp only [fourierDiracCreateOp]

/-- Application of `fourierDiracCreateOp` to a state vector. -/
@[simp, grind =]
lemma fourierDiracCreateOp_apply (N : ℕ) (m : ℤ) (ψ : QubitSpace N) :
    fourierDiracCreateOp N m ψ =
      (1 / 2 : ℂ) • (fourierMajoranaAOp N m ψ + Complex.I • fourierMajoranaBOp N m ψ) := by
  rw [fourierDiracCreateOp_def]; simp only [LinearMap.smul_apply, LinearMap.add_apply]

private lemma cexp_waveNumber_add_nat {N : ℕ} (hN : 1 ≤ N) (m : ℤ) (n : Fin N) :
    Complex.exp (Complex.I * (waveNumber N (m + N) * (n.1 : ℝ))) =
      Complex.exp (Complex.I * (waveNumber N m * (n.1 : ℝ))) := by
  have harg : Complex.I * ((waveNumber N (m + N) : ℂ) * (n.1 : ℂ)) =
      Complex.I * ((waveNumber N m : ℂ) * (n.1 : ℂ)) +
        (n.1 : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [waveNumber_add_nat hN]; push_cast; ring
  push_cast
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Brillouin-zone periodicity $a(m + N) = a(m)$ for $N \ge 1$. -/
theorem fourierMajoranaAOp_add_nat {N : ℕ} (hN : 1 ≤ N) (m : ℤ) :
    fourierMajoranaAOp N (m + N) = fourierMajoranaAOp N m := by
  rw [fourierMajoranaAOp_def, fourierMajoranaAOp_def]
  congr 1; exact Finset.sum_congr rfl fun n _ ↦ by rw [cexp_waveNumber_add_nat hN]

/-- Brillouin-zone periodicity $b(m + N) = b(m)$ for $N \ge 1$. -/
theorem fourierMajoranaBOp_add_nat {N : ℕ} (hN : 1 ≤ N) (m : ℤ) :
    fourierMajoranaBOp N (m + N) = fourierMajoranaBOp N m := by
  rw [fourierMajoranaBOp_def, fourierMajoranaBOp_def]
  congr 1; exact Finset.sum_congr rfl fun n _ ↦ by rw [cexp_waveNumber_add_nat hN]

private lemma star_cexp_waveNumber (N : ℕ) (m : ℤ) (n : Fin N) :
    starRingEnd ℂ (Complex.exp (Complex.I * (waveNumber N m * (n.1 : ℝ)))) =
      Complex.exp (Complex.I * (waveNumber N (-m) * (n.1 : ℝ))) := by
  rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, waveNumber_neg]
  push_cast; ring

/-- Inner-product adjoint relation for $a(m)$:
$\langle a(m)\psi, \varphi \rangle_{\mathbb{C}} =
  \langle \psi, a(-m)\varphi \rangle_{\mathbb{C}}$. -/
theorem inner_fourierMajoranaAOp_left (N : ℕ) (m : ℤ) (ψ φ : QubitSpace N) :
    ⟪fourierMajoranaAOp N m ψ, φ⟫_ℂ = ⟪ψ, fourierMajoranaAOp N (-m) φ⟫_ℂ := by
  simp only [fourierMajoranaAOp_apply, inner_smul_left, inner_smul_right, sum_inner, inner_sum,
    Complex.conj_ofReal]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [star_cexp_waveNumber, isSymmetric_majoranaAOp n ψ φ]

/-- Hermitian conjugation of Fourier Majorana operators: $a^\dagger(m) = a(-m)$. -/
theorem adjoint_fourierMajoranaAOp (N : ℕ) (m : ℤ) :
    LinearMap.adjoint (fourierMajoranaAOp N m) = fourierMajoranaAOp N (-m) :=
  ((LinearMap.eq_adjoint_iff (fourierMajoranaAOp N (-m)) (fourierMajoranaAOp N m)).mpr
    (fun ψ φ ↦ by rw [inner_fourierMajoranaAOp_left, neg_neg])).symm

/-- Inner-product adjoint relation for $b(m)$:
$\langle b(m)\psi, \varphi \rangle_{\mathbb{C}} =
  \langle \psi, b(-m)\varphi \rangle_{\mathbb{C}}$. -/
theorem inner_fourierMajoranaBOp_left (N : ℕ) (m : ℤ) (ψ φ : QubitSpace N) :
    ⟪fourierMajoranaBOp N m ψ, φ⟫_ℂ = ⟪ψ, fourierMajoranaBOp N (-m) φ⟫_ℂ := by
  simp only [fourierMajoranaBOp_apply, inner_smul_left, inner_smul_right, sum_inner, inner_sum,
    Complex.conj_ofReal]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [star_cexp_waveNumber, isSymmetric_majoranaBOp n ψ φ]

/-- Hermitian conjugation of Fourier Majorana operators: $b^\dagger(m) = b(-m)$. -/
theorem adjoint_fourierMajoranaBOp (N : ℕ) (m : ℤ) :
    LinearMap.adjoint (fourierMajoranaBOp N m) = fourierMajoranaBOp N (-m) :=
  ((LinearMap.eq_adjoint_iff (fourierMajoranaBOp N (-m)) (fourierMajoranaBOp N m)).mpr
    (fun ψ φ ↦ by rw [inner_fourierMajoranaBOp_left, neg_neg])).symm

private lemma fourier_diag_anticommutator {N : ℕ} (hN : 1 ≤ N)
    (op : Fin N → QubitSpace N →ₗ[ℂ] QubitSpace N)
    (hop : ∀ n l, anticommutatorOp (op n) (op l) = if n = l then (2 : ℂ) • LinearMap.id else 0)
    (m q : ℤ) :
    anticommutatorOp
        (((1 / Real.sqrt N : ℝ) : ℂ) •
          ∑ n : Fin N, Complex.exp (Complex.I * (waveNumber N m * (n.1 : ℝ))) • op n)
        (((1 / Real.sqrt N : ℝ) : ℂ) •
          ∑ n : Fin N, Complex.exp (Complex.I * (waveNumber N q * (n.1 : ℝ))) • op n) =
      if (m + q) % (N : ℤ) = 0 then (2 : ℂ) • LinearMap.id else 0 := by
  have hsum :
      anticommutatorOp
          (((1 / Real.sqrt N : ℝ) : ℂ) •
            ∑ n : Fin N, Complex.exp (Complex.I * (waveNumber N m * (n.1 : ℝ))) • op n)
          (((1 / Real.sqrt N : ℝ) : ℂ) •
            ∑ n : Fin N, Complex.exp (Complex.I * (waveNumber N q * (n.1 : ℝ))) • op n) =
        (((1 / Real.sqrt N : ℝ) : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ)) •
          ∑ n : Fin N, ∑ l : Fin N,
            (Complex.exp (Complex.I * (waveNumber N m * (n.1 : ℝ))) *
              Complex.exp (Complex.I * (waveNumber N q * (l.1 : ℝ)))) •
            anticommutatorOp (op n) (op l) := by
    refine LinearMap.ext fun ψ ↦ ?_
    simp only [anticommutatorOp_apply, map_sum, LinearMap.map_smul, LinearMap.smul_apply,
      LinearMap.sum_apply, Finset.smul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun l n ↦ _),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [smul_smul, smul_add]; congr 1 <;> (congr 1; ring)
  rw [hsum]
  have hdiag : (∑ n : Fin N, ∑ l : Fin N,
      (Complex.exp (Complex.I * (waveNumber N m * (n.1 : ℝ))) *
        Complex.exp (Complex.I * (waveNumber N q * (l.1 : ℝ)))) •
      anticommutatorOp (op n) (op l)) =
      (∑ n : Fin N,
        Complex.exp (Complex.I * (2 * Real.pi * ((m + q : ℤ) : ℝ) / (N : ℝ) * (n.1 : ℝ)))) •
        ((2 : ℂ) • LinearMap.id) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp_rw [hop]
    rw [Finset.sum_eq_single n]
    · simp only [↓reduceIte, ← Complex.exp_add, smul_smul]
      congr 1; push_cast [waveNumber_def]; ring
    · intro l _ hln; simp [Ne.symm hln]
    · intro hn; exact absurd (Finset.mem_univ n) hn
  rw [hdiag, rootOfUnity_sum hN (m + q)]
  split_ifs with hmod
  · rw [smul_smul, smul_smul, inv_sqrt_nat_sq hN, one_mul]
  · simp

/-- Canonical Fourier anticommutation relation $\{a(m), a(q)\} = 2\delta_{m \equiv -q \pmod N}$. -/
theorem anticommutatorOp_fourierMajoranaAOp {N : ℕ} (hN : 1 ≤ N) (m q : ℤ) :
    anticommutatorOp (fourierMajoranaAOp N m) (fourierMajoranaAOp N q) =
      if (m + q) % (N : ℤ) = 0 then (2 : ℂ) • LinearMap.id else 0 := by
  rw [fourierMajoranaAOp_def, fourierMajoranaAOp_def]
  exact fourier_diag_anticommutator hN majoranaAOp anticommutatorOp_majoranaAOp m q

/-- Canonical Fourier anticommutation relation $\{b(m), b(q)\} = 2\delta_{m \equiv -q \pmod N}$. -/
theorem anticommutatorOp_fourierMajoranaBOp {N : ℕ} (hN : 1 ≤ N) (m q : ℤ) :
    anticommutatorOp (fourierMajoranaBOp N m) (fourierMajoranaBOp N q) =
      if (m + q) % (N : ℤ) = 0 then (2 : ℂ) • LinearMap.id else 0 := by
  rw [fourierMajoranaBOp_def, fourierMajoranaBOp_def]
  exact fourier_diag_anticommutator hN majoranaBOp anticommutatorOp_majoranaBOp m q

/-- Mutual anticommutation of Fourier Majorana modes: $\{a(m), b(q)\} = 0$. -/
theorem anticommutatorOp_fourierMajoranaAOp_fourierMajoranaBOp (N : ℕ) (m q : ℤ) :
    anticommutatorOp (fourierMajoranaAOp N m) (fourierMajoranaBOp N q) = 0 := by
  refine LinearMap.ext fun ψ ↦ ?_
  have hzero : ∀ n l : Fin N,
      majoranaAOp n (majoranaBOp l ψ) + majoranaBOp l (majoranaAOp n ψ) = 0 := fun n l ↦ by
    have h := DFunLike.congr_fun (anticommutatorOp_majoranaAOp_majoranaBOp n l) ψ
    simp only [anticommutatorOp_apply, LinearMap.zero_apply] at h; exact h
  have h1 : (∑ n : Fin N, Complex.exp (Complex.I * (waveNumber N m * (n.1 : ℝ))) •
      majoranaAOp n (∑ l : Fin N, Complex.exp (Complex.I * (waveNumber N q * (l.1 : ℝ))) •
        majoranaBOp l ψ)) +
      (∑ l : Fin N, Complex.exp (Complex.I * (waveNumber N q * (l.1 : ℝ))) •
        majoranaBOp l (∑ n : Fin N, Complex.exp (Complex.I * (waveNumber N m * (n.1 : ℝ))) •
          majoranaAOp n ψ)) = 0 := by
    simp only [map_sum, LinearMap.map_smul, Finset.smul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun l n ↦ Complex.exp (Complex.I * (waveNumber N q * (l.1 : ℝ))) •
        (Complex.exp (Complex.I * (waveNumber N m * (n.1 : ℝ))) •
          majoranaBOp l (majoranaAOp n ψ))),
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [smul_smul, smul_smul, mul_comm (Complex.exp _), ← smul_add, hzero n l, smul_zero]
  simp only [anticommutatorOp_apply, fourierMajoranaAOp_apply, fourierMajoranaBOp_apply,
    LinearMap.map_smul, LinearMap.zero_apply]
  rw [← smul_add, ← smul_add, h1, smul_zero, smul_zero]

end FourierFermions

section BogoliubovDiagonalization

/-- Periodic-boundary Majorana fermion Hamiltonian of the $XY$ chain at $J = 1$ with cyclic
nearest-neighbor coupling $n' = (n + 1) \bmod N$. -/
noncomputable def xyMajoranaHamiltonianPeriodic {N : ℕ} (γ h : ℝ) :
    QubitSpace N →ₗ[ℂ] QubitSpace N :=
  (∑ n : Fin N,
    -(Complex.I / 4) •
      (((1 + γ : ℂ) •
          (majoranaBOp n ∘ₗ majoranaAOp ⟨(n.1 + 1) % N, Nat.mod_lt _ (Fin.pos n)⟩)) -
        ((1 - γ : ℂ) •
          (majoranaAOp n ∘ₗ majoranaBOp ⟨(n.1 + 1) % N, Nat.mod_lt _ (Fin.pos n)⟩)))) -
    ∑ i : Fin N, (Complex.I / 4) • ((2 * h : ℂ) • (majoranaBOp i ∘ₗ majoranaAOp i))

/-- Definitional expansion of `xyMajoranaHamiltonianPeriodic`. -/
lemma xyMajoranaHamiltonianPeriodic_def {N : ℕ} (γ h : ℝ) :
    xyMajoranaHamiltonianPeriodic (N := N) γ h =
      (∑ n : Fin N,
        -(Complex.I / 4) •
          (((1 + γ : ℂ) •
              (majoranaBOp n ∘ₗ majoranaAOp ⟨(n.1 + 1) % N, Nat.mod_lt _ (Fin.pos n)⟩)) -
            ((1 - γ : ℂ) •
              (majoranaAOp n ∘ₗ majoranaBOp ⟨(n.1 + 1) % N, Nat.mod_lt _ (Fin.pos n)⟩)))) -
        ∑ i : Fin N, (Complex.I / 4) • ((2 * h : ℂ) • (majoranaBOp i ∘ₗ majoranaAOp i)) := by
  dsimp only [xyMajoranaHamiltonianPeriodic]

private lemma xyMajoranaHamiltonianPeriodic_eq_open_sub_boundary (M : ℕ) (γ h : ℝ) :
    let last : Fin (M + 2) := Fin.last (M + 1)
    xyMajoranaHamiltonianPeriodic (N := M + 2) γ h =
      xyMajoranaHamiltonianOpen (N := M + 2) γ h -
        (((1 + γ) / 4 : ℂ) • (Complex.I • (majoranaBOp last ∘ₗ majoranaAOp 0)) +
          ((1 - γ) / 4 : ℂ) • ((-Complex.I) • (majoranaAOp last ∘ₗ majoranaBOp 0))) := by
  dsimp only
  rw [xyMajoranaHamiltonianPeriodic_def, xyMajoranaHamiltonianOpen_def,
    Fin.sum_univ_castSucc (f := fun n : Fin (M + 2) ↦ -(Complex.I / 4) •
      (((1 + γ : ℂ) • (majoranaBOp n ∘ₗ majoranaAOp ⟨(n.1 + 1) % (M + 2), _⟩)) -
        ((1 - γ : ℂ) • (majoranaAOp n ∘ₗ majoranaBOp ⟨(n.1 + 1) % (M + 2), _⟩))))]
  have hlast : (⟨((Fin.last (M + 1)).1 + 1) % (M + 2),
      Nat.mod_lt _ (Fin.pos (Fin.last (M + 1)))⟩ : Fin (M + 2)) = 0 := by
    ext; simp
  have hbulk : (∑ k : Fin (M + 1), -(Complex.I / 4) •
      (((1 + γ : ℂ) • (majoranaBOp k.castSucc ∘ₗ
        majoranaAOp ⟨(k.castSucc.1 + 1) % (M + 2), Nat.mod_lt _ (Fin.pos k.castSucc)⟩)) -
        ((1 - γ : ℂ) • (majoranaAOp k.castSucc ∘ₗ
          majoranaBOp ⟨(k.castSucc.1 + 1) % (M + 2), Nat.mod_lt _ (Fin.pos k.castSucc)⟩)))) =
      ∑ k : Fin (M + 2 - 1), -(Complex.I / 4) •
        (((1 + γ : ℂ) • (majoranaBOp ⟨k.1, by omega⟩ ∘ₗ majoranaAOp ⟨k.1 + 1, by omega⟩)) -
          ((1 - γ : ℂ) • (majoranaAOp ⟨k.1, by omega⟩ ∘ₗ
            majoranaBOp ⟨k.1 + 1, by omega⟩))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (⟨(k.castSucc.1 + 1) % (M + 2), Nat.mod_lt _ (Fin.pos k.castSucc)⟩ :
        Fin (M + 2)) = ⟨k.1 + 1, by omega⟩ := by
      ext; simp only [Fin.val_castSucc]; exact Nat.mod_eq_of_lt (by omega)
    rw [hk]; rfl
  rw [hbulk, hlast, add_sub_right_comm, sub_eq_add_neg]
  ext ψ x
  simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    PiLp.neg_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **Periodic Spin–Majorana Boundary Parity Decomposition**: for $N = M + 2 \ge 2$, the
periodic spin-$1/2$ $XY$ Hamiltonian equals the open Majorana Hamiltonian plus the parity-twisted
Majorana boundary coupling involving $\hat\pi_2 = O_z(N)$. -/
theorem xySpinHamiltonianPeriodic_eq_majoranaOpen_add_parity_boundary
    {M : ℕ} (γ h : ℝ) :
    let last : Fin (M + 2) := Fin.last (M + 1)
    xySpinHamiltonianPeriodic (N := M + 2) γ h =
      xyMajoranaHamiltonianOpen (N := M + 2) γ h +
        ((-1 : ℂ) ^ (M + 2)) • (xyParityOp (M + 2) ∘ₗ
          (((1 + γ) / 4 : ℂ) • (Complex.I • (majoranaBOp last ∘ₗ majoranaAOp 0)) +
            ((1 - γ) / 4 : ℂ) • ((-Complex.I) • (majoranaAOp last ∘ₗ majoranaBOp 0)))) := by
  dsimp only
  rw [xySpinHamiltonianPeriodic_eq_xyMajoranaHamiltonianOpen_add_boundary,
    pauliXOp_last_comp_zero_eq, pauliYOp_last_comp_zero_eq, sub_eq_add_neg]
  ext ψ x
  simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    map_add, LinearMap.map_smul, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma jordanWignerStringOp_comm {N : ℕ} (k₁ k₂ : ℕ) :
    jordanWignerStringOp (N := N) k₁ ∘ₗ jordanWignerStringOp k₂ =
      jordanWignerStringOp k₂ ∘ₗ jordanWignerStringOp k₁ := by
  ext ψ x; simp only [LinearMap.comp_apply, jordanWignerStringOp_apply]; ring

private lemma xyParityOp_comp_majoranaAOp {N : ℕ} (i : Fin N) :
    xyParityOp N ∘ₗ majoranaAOp i = -(majoranaAOp i ∘ₗ xyParityOp N) := by
  rw [majoranaAOp_def, LinearMap.comp_smul, LinearMap.smul_comp, ← smul_neg]
  congr 1
  calc xyParityOp N ∘ₗ (jordanWignerStringOp i.1 ∘ₗ pauliXOp i)
      = jordanWignerStringOp i.1 ∘ₗ (xyParityOp N ∘ₗ pauliXOp i) := by
        rw [← LinearMap.comp_assoc, xyParityOp_def, jordanWignerStringOp_comm,
          LinearMap.comp_assoc, ← xyParityOp_def]
    _ = jordanWignerStringOp i.1 ∘ₗ (-(pauliXOp i ∘ₗ xyParityOp N)) := by
        rw [xyParityOp_def, jordanWignerStringOp_comp_pauliXOp_of_lt i.2]
    _ = -((jordanWignerStringOp i.1 ∘ₗ pauliXOp i) ∘ₗ xyParityOp N) := by
        rw [LinearMap.comp_neg, LinearMap.comp_assoc]

private lemma xyParityOp_comp_majoranaBOp {N : ℕ} (i : Fin N) :
    xyParityOp N ∘ₗ majoranaBOp i = -(majoranaBOp i ∘ₗ xyParityOp N) := by
  rw [majoranaBOp_def, LinearMap.comp_smul, LinearMap.smul_comp, ← smul_neg]
  congr 1
  calc xyParityOp N ∘ₗ (jordanWignerStringOp i.1 ∘ₗ pauliYOp i)
      = jordanWignerStringOp i.1 ∘ₗ (xyParityOp N ∘ₗ pauliYOp i) := by
        rw [← LinearMap.comp_assoc, xyParityOp_def, jordanWignerStringOp_comm,
          LinearMap.comp_assoc, ← xyParityOp_def]
    _ = jordanWignerStringOp i.1 ∘ₗ (-(pauliYOp i ∘ₗ xyParityOp N)) := by
        rw [xyParityOp_def, jordanWignerStringOp_comp_pauliYOp_of_lt i.2]
    _ = -((jordanWignerStringOp i.1 ∘ₗ pauliYOp i) ∘ₗ xyParityOp N) := by
        rw [LinearMap.comp_neg, LinearMap.comp_assoc]

private lemma xyParityOp_comm_boundary_majorana (M : ℕ) (γ : ℝ) :
    let last : Fin (M + 2) := Fin.last (M + 1)
    let B : QubitSpace (M + 2) →ₗ[ℂ] QubitSpace (M + 2) :=
      ((1 + γ) / 4 : ℂ) • (Complex.I • (majoranaBOp last ∘ₗ majoranaAOp 0)) +
        ((1 - γ) / 4 : ℂ) • ((-Complex.I) • (majoranaAOp last ∘ₗ majoranaBOp 0))
    xyParityOp (M + 2) ∘ₗ B = B ∘ₗ xyParityOp (M + 2) := by
  intro last B
  have hba : xyParityOp (M + 2) ∘ₗ (majoranaBOp last ∘ₗ majoranaAOp 0) =
      (majoranaBOp last ∘ₗ majoranaAOp 0) ∘ₗ xyParityOp (M + 2) := by
    calc xyParityOp (M + 2) ∘ₗ (majoranaBOp last ∘ₗ majoranaAOp 0)
        = (-(majoranaBOp last ∘ₗ xyParityOp (M + 2))) ∘ₗ majoranaAOp 0 := by
          rw [← LinearMap.comp_assoc, xyParityOp_comp_majoranaBOp]
      _ = -(majoranaBOp last ∘ₗ (-(majoranaAOp 0 ∘ₗ xyParityOp (M + 2)))) := by
          rw [LinearMap.neg_comp, LinearMap.comp_assoc, xyParityOp_comp_majoranaAOp]
      _ = (majoranaBOp last ∘ₗ majoranaAOp 0) ∘ₗ xyParityOp (M + 2) := by
          rw [LinearMap.comp_neg, neg_neg, LinearMap.comp_assoc]
  have hab : xyParityOp (M + 2) ∘ₗ (majoranaAOp last ∘ₗ majoranaBOp 0) =
      (majoranaAOp last ∘ₗ majoranaBOp 0) ∘ₗ xyParityOp (M + 2) := by
    calc xyParityOp (M + 2) ∘ₗ (majoranaAOp last ∘ₗ majoranaBOp 0)
        = (-(majoranaAOp last ∘ₗ xyParityOp (M + 2))) ∘ₗ majoranaBOp 0 := by
          rw [← LinearMap.comp_assoc, xyParityOp_comp_majoranaAOp]
      _ = -(majoranaAOp last ∘ₗ (-(majoranaBOp 0 ∘ₗ xyParityOp (M + 2)))) := by
          rw [LinearMap.neg_comp, LinearMap.comp_assoc, xyParityOp_comp_majoranaBOp]
      _ = (majoranaAOp last ∘ₗ majoranaBOp 0) ∘ₗ xyParityOp (M + 2) := by
          rw [LinearMap.comp_neg, neg_neg, LinearMap.comp_assoc]
  dsimp [B]
  simp only [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_smul, LinearMap.smul_comp,
    hba, hab]

/-- **Periodic Spin–Majorana Parity-Sector Equivalence**: on the odd fermion-number parity sector
$O_z(N) \psi = -(-1)^N \psi$ ($N = M + 2 \ge 2$), the periodic spin-$1/2$ $XY$ Hamiltonian equals
the periodic Majorana Hamiltonian `xyMajoranaHamiltonianPeriodic`. -/
theorem xySpinHamiltonianPeriodic_eq_majoranaPeriodic_of_odd_parity
    {M : ℕ} (γ h : ℝ) {ψ : QubitSpace (M + 2)}
    (hpar : xyParityOp (M + 2) ψ = -((-1 : ℂ) ^ (M + 2)) • ψ) :
    xySpinHamiltonianPeriodic (N := M + 2) γ h ψ =
      xyMajoranaHamiltonianPeriodic (N := M + 2) γ h ψ := by
  let last : Fin (M + 2) := Fin.last (M + 1)
  let B : QubitSpace (M + 2) →ₗ[ℂ] QubitSpace (M + 2) :=
    ((1 + γ) / 4 : ℂ) • (Complex.I • (majoranaBOp last ∘ₗ majoranaAOp 0)) +
      ((1 - γ) / 4 : ℂ) • ((-Complex.I) • (majoranaAOp last ∘ₗ majoranaBOp 0))
  have hstep : (xyParityOp (M + 2) ∘ₗ B) ψ = -((-1 : ℂ) ^ (M + 2)) • B ψ := by
    rw [xyParityOp_comm_boundary_majorana, LinearMap.comp_apply, hpar, LinearMap.map_smul]
  rw [xySpinHamiltonianPeriodic_eq_majoranaOpen_add_parity_boundary,
    xyMajoranaHamiltonianPeriodic_eq_open_sub_boundary, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply]
  change (xyMajoranaHamiltonianOpen (N := M + 2) γ h ψ) +
      ((-1 : ℂ) ^ (M + 2)) • ((xyParityOp (M + 2) ∘ₗ B) ψ) =
    xyMajoranaHamiltonianOpen (N := M + 2) γ h ψ - B ψ
  rw [hstep, smul_smul, mul_neg, show ((-1 : ℂ) ^ (M + 2)) * ((-1 : ℂ) ^ (M + 2)) = 1 by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num, neg_one_smul, sub_eq_add_neg]

/-- **Even-Chain $O_z(N) = -1$ Spin–Majorana Equivalence**: for even $N \ge 2$, any state in
the $O_z(N) = -1$ sector satisfies $H_{\mathrm{per}}^{\mathrm{spin}}\psi =
H_{\mathrm{per}}^{\mathrm{Maj}}\psi$. -/
theorem xySpinHamiltonianPeriodic_eq_majoranaPeriodic_even_neg_parity
    {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N) (γ h : ℝ) {ψ : QubitSpace N}
    (hpar : xyParityOp N ψ = -ψ) :
    xySpinHamiltonianPeriodic (N := N) γ h ψ =
      xyMajoranaHamiltonianPeriodic (N := N) γ h ψ := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  have h1 : (-1 : ℂ) ^ (M + 2) = 1 := hNeven.neg_one_pow
  exact xySpinHamiltonianPeriodic_eq_majoranaPeriodic_of_odd_parity γ h
    (by rw [h1, neg_one_smul]; exact hpar)

/-- Complex dispersion symbol $D(k) = h + \cos k + i \gamma \sin k$ of the $XY$ chain. -/
noncomputable def xyDispersionSymbol (γ h k : ℝ) : ℂ :=
  ((h + Real.cos k : ℝ) : ℂ) + Complex.I * ((γ * Real.sin k : ℝ) : ℂ)

/-- Definitional expansion of `xyDispersionSymbol`. -/
lemma xyDispersionSymbol_def (γ h k : ℝ) :
    xyDispersionSymbol γ h k =
      ((h + Real.cos k : ℝ) : ℂ) + Complex.I * ((γ * Real.sin k : ℝ) : ℂ) := by
  dsimp only [xyDispersionSymbol]

/-- Squared modulus of the dispersion symbol:
$|D(k)|^2 = (h + \cos k)^2 + \gamma^2 \sin^2 k$. -/
theorem normSq_xyDispersionSymbol (γ h k : ℝ) :
    Complex.normSq (xyDispersionSymbol γ h k) = (h + Real.cos k) ^ 2 + γ ^ 2 * Real.sin k ^ 2 := by
  rw [xyDispersionSymbol_def, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

/-- Exponential decomposition of the dispersion symbol:
$D(k) = h + \frac{1+\gamma}{2} e^{ik} + \frac{1-\gamma}{2} e^{-ik}$. -/
theorem xyDispersionSymbol_eq_exp (γ h k : ℝ) :
    xyDispersionSymbol γ h k =
      (h : ℂ) + ((1 + γ : ℂ) / 2) * Complex.exp (Complex.I * (k : ℂ)) +
        ((1 - γ : ℂ) / 2) * Complex.exp (-Complex.I * (k : ℂ)) := by
  rw [xyDispersionSymbol_def,
    show Complex.I * (k : ℂ) = (k : ℂ) * Complex.I by ring,
    show -Complex.I * (k : ℂ) = ((-k : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast [Real.cos_neg, Real.sin_neg]; ring

/-- **Fourier Representation of the Periodic Majorana XY Hamiltonian**:
$$H = -\frac{i}{2} \sum_{m=0}^{N-1} D(k_m)\, b(m) a(-m).$$ -/
theorem xyMajoranaHamiltonianPeriodic_eq_fourier {N : ℕ} (hN : 1 ≤ N) (γ h : ℝ) :
    xyMajoranaHamiltonianPeriodic (N := N) γ h =
      -(Complex.I / 2) •
        ∑ m : Fin N,
          xyDispersionSymbol γ h (waveNumber N m) •
            (fourierMajoranaBOp N m ∘ₗ fourierMajoranaAOp N (-m)) := by
  have hquad : ∀ m : Fin N,
      fourierMajoranaBOp N m ∘ₗ fourierMajoranaAOp N (-m) =
        (((1 / Real.sqrt N : ℝ) : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ)) •
          ∑ n : Fin N, ∑ l : Fin N,
            Complex.exp (Complex.I * (2 * Real.pi * ((m.1 : ℤ) : ℝ) / (N : ℝ) *
              (((n.1 : ℤ) - (l.1 : ℤ) : ℤ) : ℝ))) •
            (majoranaBOp n ∘ₗ majoranaAOp l) := by
    intro m
    refine LinearMap.ext fun ψ ↦ ?_
    simp only [LinearMap.comp_apply, fourierMajoranaBOp_apply, fourierMajoranaAOp_apply,
      map_sum, LinearMap.map_smul, LinearMap.smul_apply, LinearMap.sum_apply, Finset.smul_sum]
    rw [Finset.sum_comm]; congr 1; funext n
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [smul_smul]; congr 1
    calc ((1 / Real.sqrt N : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (waveNumber N (-m) * (l.1 : ℝ))) *
            (((1 / Real.sqrt N : ℝ) : ℂ) *
              Complex.exp (Complex.I * (waveNumber N m * (n.1 : ℝ)))))
        = (((1 / Real.sqrt N : ℝ) : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (waveNumber N (-m) * (l.1 : ℝ))) *
              Complex.exp (Complex.I * (waveNumber N m * (n.1 : ℝ)))) := by ring
      _ = (((1 / Real.sqrt N : ℝ) : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (2 * Real.pi * ((m.1 : ℤ) : ℝ) / (N : ℝ) *
              (((n.1 : ℤ) - (l.1 : ℤ) : ℤ) : ℝ))) := by
          congr 1; rw [← Complex.exp_add]; congr 1; push_cast [waveNumber_def]; ring
  have hmode : ∀ (shift : ℤ),
      (((1 / Real.sqrt N : ℝ) : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ)) •
        ∑ m : Fin N,
          Complex.exp (Complex.I * (waveNumber N m * (shift : ℝ))) •
            (∑ n : Fin N, ∑ l : Fin N,
              Complex.exp (Complex.I * (2 * Real.pi * ((m.1 : ℤ) : ℝ) / (N : ℝ) *
                (((n.1 : ℤ) - (l.1 : ℤ) : ℤ) : ℝ))) • (majoranaBOp n ∘ₗ majoranaAOp l)) =
      ∑ n : Fin N, ∑ l : Fin N,
        (if ((n.1 : ℤ) - (l.1 : ℤ) + shift) % (N : ℤ) = 0 then (1 : ℂ) else 0) •
          (majoranaBOp n ∘ₗ majoranaAOp l) := by
    intro shift
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_smul, ← Finset.mul_sum]
    congr 1
    have hexp : ∀ m : Fin N,
        Complex.exp (Complex.I * (waveNumber N m * (shift : ℝ))) *
          Complex.exp (Complex.I * (2 * Real.pi * ((m.1 : ℤ) : ℝ) / (N : ℝ) *
            (((n.1 : ℤ) - (l.1 : ℤ) : ℤ) : ℝ))) =
        Complex.exp (Complex.I * (2 * Real.pi * (((n.1 : ℤ) - (l.1 : ℤ) + shift : ℤ) : ℝ) /
          (N : ℝ) * (m.1 : ℝ))) := fun m ↦ by
      rw [← Complex.exp_add (Complex.I * _)]; congr 1; push_cast [waveNumber_def]; ring
    simp_rw [hexp]
    rw [rootOfUnity_sum hN ((n.1 : ℤ) - (l.1 : ℤ) + shift)]
    split_ifs
    · rw [inv_sqrt_nat_sq hN]
    · simp
  have hmod_eq : ∀ (a b : Fin N), ((a.1 : ℤ) - (b.1 : ℤ)) % (N : ℤ) = 0 ↔ a = b := by
    intro a b
    rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr a.2),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr b.2)]
    exact ⟨fun h ↦ Fin.ext (Int.ofNat_inj.mp h), fun h ↦ by subst h; rfl⟩
  have hmod_succ : ∀ (n l : Fin N),
      ((n.1 : ℤ) - (l.1 : ℤ) + 1) % (N : ℤ) = 0 ↔
        l = ⟨(n.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ := by
    intro n l
    rw [show (n.1 : ℤ) - (l.1 : ℤ) + 1 = (((n.1 + 1 : ℕ) : ℤ) - (l.1 : ℤ)) by push_cast; ring,
      ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr l.2), ← Int.natCast_emod]
    exact ⟨fun h ↦ Fin.ext (Int.ofNat_inj.mp h).symm,
      fun h ↦ by have := congr_arg Fin.val h; dsimp at this; exact Int.ofNat_inj.mpr this.symm⟩
  have hmod_pred : ∀ (n l : Fin N),
      ((n.1 : ℤ) - (l.1 : ℤ) + (-1)) % (N : ℤ) = 0 ↔
        n = ⟨(l.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ := by
    intro n l
    rw [show (n.1 : ℤ) - (l.1 : ℤ) + (-1) = -(((l.1 + 1 : ℕ) : ℤ) - (n.1 : ℤ)) by push_cast; ring,
      ← Int.dvd_iff_emod_eq_zero, dvd_neg, Int.dvd_iff_emod_eq_zero,
      ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr n.2), ← Int.natCast_emod]
    exact ⟨fun h ↦ Fin.ext (Int.ofNat_inj.mp h).symm,
      fun h ↦ by have := congr_arg Fin.val h; dsimp at this; exact Int.ofNat_inj.mpr this.symm⟩
  simp_rw [hquad, xyDispersionSymbol_eq_exp, add_smul, Finset.sum_add_distrib,
    ← Finset.smul_sum]
  rw [smul_add, smul_add]
  have hp0 : (h : ℂ) • (((1 / Real.sqrt N : ℝ) : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ)) •
      (∑ m : Fin N, ∑ n : Fin N, ∑ l : Fin N,
        Complex.exp (Complex.I * (2 * Real.pi * ((m.1 : ℤ) : ℝ) / (N : ℝ) *
          (((n.1 : ℤ) - (l.1 : ℤ) : ℤ) : ℝ))) • (majoranaBOp n ∘ₗ majoranaAOp l)) =
      (h : ℂ) • ((((1 / Real.sqrt N : ℝ) : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ)) •
        ∑ m : Fin N, Complex.exp (Complex.I * (waveNumber N m * ((0 : ℤ) : ℝ))) •
          ∑ n : Fin N, ∑ l : Fin N,
            Complex.exp (Complex.I * (2 * Real.pi * ((m.1 : ℤ) : ℝ) / (N : ℝ) *
              (((n.1 : ℤ) - (l.1 : ℤ) : ℤ) : ℝ))) • (majoranaBOp n ∘ₗ majoranaAOp l)) := by
    congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have hp1 : (∑ m : Fin N, (((1 + γ : ℂ) / 2) * Complex.exp (Complex.I * (waveNumber N m : ℂ))) •
      (((1 / Real.sqrt N : ℝ) : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ)) • ∑ n : Fin N, ∑ l : Fin N,
        Complex.exp (Complex.I * (2 * Real.pi * ((m.1 : ℤ) : ℝ) / (N : ℝ) *
          (((n.1 : ℤ) - (l.1 : ℤ) : ℤ) : ℝ))) • (majoranaBOp n ∘ₗ majoranaAOp l)) =
      ((1 + γ : ℂ) / 2) • ((((1 / Real.sqrt N : ℝ) : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ)) •
        ∑ m : Fin N, Complex.exp (Complex.I * (waveNumber N m * ((1 : ℤ) : ℝ))) •
          ∑ n : Fin N, ∑ l : Fin N,
            Complex.exp (Complex.I * (2 * Real.pi * ((m.1 : ℤ) : ℝ) / (N : ℝ) *
              (((n.1 : ℤ) - (l.1 : ℤ) : ℤ) : ℝ))) • (majoranaBOp n ∘ₗ majoranaAOp l)) := by
    calc _ = ∑ m : Fin N, ((1 + γ : ℂ) / 2) •
          ((((1 / Real.sqrt N : ℝ) : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ)) •
            (Complex.exp (Complex.I * (waveNumber N m * ((1 : ℤ) : ℝ))) •
              ∑ n : Fin N, ∑ l : Fin N,
                Complex.exp (Complex.I * (2 * Real.pi * ((m.1 : ℤ) : ℝ) / (N : ℝ) *
                  (((n.1 : ℤ) - (l.1 : ℤ) : ℤ) : ℝ))) • (majoranaBOp n ∘ₗ majoranaAOp l))) :=
        Finset.sum_congr rfl fun m _ ↦ by
          rw [mul_smul,
            smul_comm (Complex.exp _) (((1 / Real.sqrt N : ℝ) : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ))]
          congr 3; push_cast; ring
      _ = _ := by simp_rw [← Finset.smul_sum]
  have hpm1 : (∑ m : Fin N, (((1 - γ : ℂ) / 2) * Complex.exp (-Complex.I * (waveNumber N m : ℂ))) •
      (((1 / Real.sqrt N : ℝ) : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ)) • ∑ n : Fin N, ∑ l : Fin N,
        Complex.exp (Complex.I * (2 * Real.pi * ((m.1 : ℤ) : ℝ) / (N : ℝ) *
          (((n.1 : ℤ) - (l.1 : ℤ) : ℤ) : ℝ))) • (majoranaBOp n ∘ₗ majoranaAOp l)) =
      ((1 - γ : ℂ) / 2) • ((((1 / Real.sqrt N : ℝ) : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ)) •
        ∑ m : Fin N, Complex.exp (Complex.I * (waveNumber N m * ((-1 : ℤ) : ℝ))) •
          ∑ n : Fin N, ∑ l : Fin N,
            Complex.exp (Complex.I * (2 * Real.pi * ((m.1 : ℤ) : ℝ) / (N : ℝ) *
              (((n.1 : ℤ) - (l.1 : ℤ) : ℤ) : ℝ))) • (majoranaBOp n ∘ₗ majoranaAOp l)) := by
    calc _ = ∑ m : Fin N, ((1 - γ : ℂ) / 2) •
          ((((1 / Real.sqrt N : ℝ) : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ)) •
            (Complex.exp (Complex.I * (waveNumber N m * ((-1 : ℤ) : ℝ))) •
              ∑ n : Fin N, ∑ l : Fin N,
                Complex.exp (Complex.I * (2 * Real.pi * ((m.1 : ℤ) : ℝ) / (N : ℝ) *
                  (((n.1 : ℤ) - (l.1 : ℤ) : ℤ) : ℝ))) • (majoranaBOp n ∘ₗ majoranaAOp l))) :=
        Finset.sum_congr rfl fun m _ ↦ by
          rw [mul_smul,
            smul_comm (Complex.exp _) (((1 / Real.sqrt N : ℝ) : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ))]
          congr 3; push_cast; ring
      _ = _ := by simp_rw [← Finset.smul_sum]
  rw [hp0, hp1, hpm1, hmode 0, hmode 1, hmode (-1)]
  have hsum0 : (∑ n : Fin N, ∑ l : Fin N,
      (if ((n.1 : ℤ) - (l.1 : ℤ) + 0) % (N : ℤ) = 0 then (1 : ℂ) else 0) •
        (majoranaBOp n ∘ₗ majoranaAOp l)) =
      ∑ n : Fin N, majoranaBOp n ∘ₗ majoranaAOp n := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp_rw [add_zero, hmod_eq]; rw [Finset.sum_eq_single n]
    · simp
    · intro l _ hln; simp [Ne.symm hln]
    · intro hn; exact absurd (Finset.mem_univ n) hn
  have hsum1 : (∑ n : Fin N, ∑ l : Fin N,
      (if ((n.1 : ℤ) - (l.1 : ℤ) + 1) % (N : ℤ) = 0 then (1 : ℂ) else 0) •
        (majoranaBOp n ∘ₗ majoranaAOp l)) =
      ∑ n : Fin N,
        majoranaBOp n ∘ₗ majoranaAOp ⟨(n.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp_rw [hmod_succ]; rw [Finset.sum_eq_single ⟨(n.1 + 1) % N, Nat.mod_lt _ (by omega)⟩]
    · simp
    · intro l _ hln; simp [hln]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  have hsum_neg1 : (∑ n : Fin N, ∑ l : Fin N,
      (if ((n.1 : ℤ) - (l.1 : ℤ) + (-1)) % (N : ℤ) = 0 then (1 : ℂ) else 0) •
        (majoranaBOp n ∘ₗ majoranaAOp l)) =
      ∑ l : Fin N,
        -(majoranaAOp l ∘ₗ majoranaBOp ⟨(l.1 + 1) % N, Nat.mod_lt _ (by omega)⟩) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [hmod_pred]; rw [Finset.sum_eq_single ⟨(l.1 + 1) % N, Nat.mod_lt _ (by omega)⟩]
    · simp [majoranaBOp_comp_majoranaAOp]
    · intro n _ hnl; simp [hnl]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  rw [hsum0, hsum1, hsum_neg1, xyMajoranaHamiltonianPeriodic_def]
  simp only [smul_smul, Finset.smul_sum, ← Finset.sum_neg_distrib, sub_eq_add_neg,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [smul_add, smul_neg, smul_smul]
  module

private lemma fourier_even_sum_swap {N : ℕ} (hN : 1 ≤ N) (E : ℤ → ℝ)
    (hE_even : ∀ m, E (-m) = E m) (hE_per : ∀ m, E (m + N) = E m)
    (op₁ op₂ : ℤ → QubitSpace N →ₗ[ℂ] QubitSpace N)
    (hop₁ : ∀ m, op₁ (m + N) = op₁ m) (hop₂ : ∀ m, op₂ (m + N) = op₂ m) :
    (∑ m : Fin N, (E m : ℂ) • (op₁ m ∘ₗ op₂ (-m))) =
      ∑ m : Fin N, (E m : ℂ) • (op₁ (-m) ∘ₗ op₂ m) := by
  have hpos : (0 : ℤ) < (N : ℤ) := by omega
  have hneg_lt : ∀ m : Fin N, ((-(m.1 : ℤ)) % (N : ℤ)).toNat < N := fun m ↦
    (Int.toNat_lt (Int.emod_nonneg _ hpos.ne')).mpr (Int.emod_lt_of_pos _ hpos)
  have hneg_val : ∀ m : Fin N, ((((-(m.1 : ℤ)) % (N : ℤ)).toNat : ℤ)) = (-(m.1 : ℤ)) % (N : ℤ) :=
    fun m ↦ Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  have hneg_inv : ∀ m : Fin N,
      (-(((-(m.1 : ℤ)) % (N : ℤ)).toNat : ℤ)) % (N : ℤ) = (m.1 : ℤ) := fun m ↦ by
    rw [hneg_val m, Int.ModEq.neg (Int.mod_modEq (-(m.1 : ℤ)) (N : ℤ)), neg_neg,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr m.2)]
  refine Finset.sum_bij (fun (m : Fin N) _ ↦ (⟨((-(m.1 : ℤ)) % (N : ℤ)).toNat, hneg_lt m⟩ : Fin N))
    (fun _ _ ↦ Finset.mem_univ _) (fun a _ b _ hab ↦ ?_) (fun b _ ↦ ?_) (fun m _ ↦ ?_)
  · have h3 := congr_arg (fun z : ℤ ↦ (-z) % (N : ℤ))
      (Int.ofNat_inj.mpr (congr_arg Fin.val hab) :
        (((-(a.1 : ℤ)) % (N : ℤ)).toNat : ℤ) = (((-(b.1 : ℤ)) % (N : ℤ)).toNat : ℤ))
    rw [hneg_inv a, hneg_inv b] at h3; exact Fin.ext (Int.ofNat_inj.mp h3)
  · refine ⟨⟨((-(b.1 : ℤ)) % (N : ℤ)).toNat, hneg_lt b⟩, Finset.mem_univ _, Fin.ext ?_⟩
    exact Int.ofNat_inj.mp (by rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne'), hneg_inv b])
  · have hop₁_eq : op₁ (-(((-(m.1 : ℤ)) % (N : ℤ)).toNat : ℤ)) = op₁ m := by
      rw [← int_periodic_emod op₁ hop₁, hneg_inv m]
    rw [hop₁_eq, hneg_val m, int_periodic_emod E hE_per, hE_even, int_periodic_emod op₂ hop₂]

private lemma fourier_even_quad_diag {N : ℕ} (hN : 1 ≤ N) (E : ℤ → ℝ)
    (hE_even : ∀ m, E (-m) = E m) (hE_per : ∀ m, E (m + N) = E m)
    (op : ℤ → QubitSpace N →ₗ[ℂ] QubitSpace N) (hop_per : ∀ m, op (m + N) = op m)
    (hop_car : ∀ m q, anticommutatorOp (op m) (op q) =
      if (m + q) % (N : ℤ) = 0 then (2 : ℂ) • LinearMap.id else 0) :
    (∑ m : Fin N, (E m : ℂ) • (op m ∘ₗ op (-m))) =
      ∑ m : Fin N, (E m : ℂ) • LinearMap.id := by
  have hperm := fourier_even_sum_swap hN E hE_even hE_per op op hop_per hop_per
  have htwice : (2 : ℂ) • (∑ m : Fin N, (E m : ℂ) • (op m ∘ₗ op (-m))) =
      (2 : ℂ) • ∑ m : Fin N, (E m : ℂ) • LinearMap.id := by
    calc (2 : ℂ) • (∑ m : Fin N, (E m : ℂ) • (op m ∘ₗ op (-m)))
        = (∑ m : Fin N, (E m : ℂ) • (op m ∘ₗ op (-m))) +
          (∑ m : Fin N, (E m : ℂ) • (op (-m) ∘ₗ op m)) := by rw [two_smul, hperm]
      _ = ∑ m : Fin N, (E m : ℂ) • anticommutatorOp (op m) (op (-m)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun m _ ↦ by rw [anticommutatorOp_def, smul_add]
      _ = ∑ m : Fin N, (E m : ℂ) • ((2 : ℂ) • LinearMap.id) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [hop_car, add_neg_cancel, Int.zero_emod]; simp
      _ = (2 : ℂ) • ∑ m : Fin N, (E m : ℂ) • LinearMap.id := by
            rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun m _ ↦ smul_comm _ _ _
  exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) htwice

/-- **Quadratic Majorana-to-Dirac Momentum Identity**: for any even, $N$-periodic real dispersion
$E : \mathbb{Z} \to \mathbb{R}$,
$$\frac{i}{2}\sum_{m=0}^{N-1} E(m)\, b(m) a(-m) =
  \sum_{m=0}^{N-1} E(m)\Bigl(c^\dagger(m) c(m) - \frac{1}{2}\Bigr).$$ -/
theorem majoranaFourierQuadratic_eq_dirac {N : ℕ} (hN : 1 ≤ N) (E : ℤ → ℝ)
    (hE_even : ∀ m, E (-m) = E m) (hE_per : ∀ m, E (m + N) = E m) :
    (Complex.I / 2) •
        ∑ m : Fin N,
          (E m : ℂ) • (fourierMajoranaBOp N m ∘ₗ fourierMajoranaAOp N (-m)) =
      ∑ m : Fin N,
        (E m : ℂ) •
          (fourierDiracCreateOp N m ∘ₗ fourierDiracAnnihilateOp N (-m) -
            (1 / 2 : ℂ) • LinearMap.id) := by
  have hAA := fourier_even_quad_diag hN E hE_even hE_per (fourierMajoranaAOp N)
    (fourierMajoranaAOp_add_nat hN) (anticommutatorOp_fourierMajoranaAOp hN)
  have hBB := fourier_even_quad_diag hN E hE_even hE_per (fourierMajoranaBOp N)
    (fourierMajoranaBOp_add_nat hN) (anticommutatorOp_fourierMajoranaBOp hN)
  have hBA := (fourier_even_sum_swap hN E hE_even hE_per (fourierMajoranaBOp N)
    (fourierMajoranaAOp N) (fourierMajoranaBOp_add_nat hN) (fourierMajoranaAOp_add_nat hN)).symm
  have hterm : ∀ m : Fin N,
      fourierDiracCreateOp N m ∘ₗ fourierDiracAnnihilateOp N (-m) =
        (1 / 4 : ℂ) • (fourierMajoranaAOp N m ∘ₗ fourierMajoranaAOp N (-m)) +
        (1 / 4 : ℂ) • (fourierMajoranaBOp N m ∘ₗ fourierMajoranaBOp N (-m)) +
        (Complex.I / 4) • (fourierMajoranaBOp N m ∘ₗ fourierMajoranaAOp N (-m)) +
        (Complex.I / 4) • (fourierMajoranaBOp N (-m) ∘ₗ fourierMajoranaAOp N m) := fun m ↦ by
    rw [fourierDiracCreateOp_def, fourierDiracAnnihilateOp_def]
    exact dirac_from_majorana_pair (fourierMajoranaAOp N m) (fourierMajoranaBOp N m)
      (fourierMajoranaAOp N (-m)) (fourierMajoranaBOp N (-m))
      (anticommutatorOp_fourierMajoranaAOp_fourierMajoranaBOp N m (-m))
  simp_rw [hterm]
  exact dirac_quad_sum_identity Finset.univ (fun m : Fin N ↦ (E m : ℂ))
    (fun m : Fin N ↦ fourierMajoranaAOp N m ∘ₗ fourierMajoranaAOp N (-m))
    (fun m : Fin N ↦ fourierMajoranaBOp N m ∘ₗ fourierMajoranaBOp N (-m))
    (fun m : Fin N ↦ fourierMajoranaBOp N m ∘ₗ fourierMajoranaAOp N (-m))
    (fun m : Fin N ↦ fourierMajoranaBOp N (-m) ∘ₗ fourierMajoranaAOp N m)
    (fun _ ↦ LinearMap.id) hAA hBB hBA

/-- Bogoliubov-rotated $b$-type Majorana operator $\tilde b(m) = e^{i \vartheta(m)} b(m)$. -/
noncomputable def bogoliubovMajoranaBOp (N : ℕ) (ϑ : ℤ → ℝ) (m : ℤ) :
    QubitSpace N →ₗ[ℂ] QubitSpace N :=
  Complex.exp (Complex.I * (ϑ m : ℂ)) • fourierMajoranaBOp N m

/-- Definitional expansion of `bogoliubovMajoranaBOp`. -/
lemma bogoliubovMajoranaBOp_def (N : ℕ) (ϑ : ℤ → ℝ) (m : ℤ) :
    bogoliubovMajoranaBOp N ϑ m =
      Complex.exp (Complex.I * (ϑ m : ℂ)) • fourierMajoranaBOp N m := by
  dsimp only [bogoliubovMajoranaBOp]

/-- Application of `bogoliubovMajoranaBOp` to a state vector. -/
@[simp, grind =]
lemma bogoliubovMajoranaBOp_apply (N : ℕ) (ϑ : ℤ → ℝ) (m : ℤ) (ψ : QubitSpace N) :
    bogoliubovMajoranaBOp N ϑ m ψ =
      Complex.exp (Complex.I * (ϑ m : ℂ)) • fourierMajoranaBOp N m ψ := by
  rw [bogoliubovMajoranaBOp_def, LinearMap.smul_apply]

/-- Bogoliubov Dirac operator $\tilde\eta(m) = \frac{1}{2}(\tilde a(m) - i \tilde b(m))$,
satisfying $\tilde\eta(-m) = (\eta^\dagger(m))^\dagger = \eta(m)$. -/
noncomputable def bogoliubovDiracAnnihilateOp (N : ℕ) (ϑ : ℤ → ℝ) (m : ℤ) :
    QubitSpace N →ₗ[ℂ] QubitSpace N :=
  (1 / 2 : ℂ) • (fourierMajoranaAOp N m - Complex.I • bogoliubovMajoranaBOp N ϑ m)

/-- Definitional expansion of `bogoliubovDiracAnnihilateOp`. -/
lemma bogoliubovDiracAnnihilateOp_def (N : ℕ) (ϑ : ℤ → ℝ) (m : ℤ) :
    bogoliubovDiracAnnihilateOp N ϑ m =
      (1 / 2 : ℂ) • (fourierMajoranaAOp N m - Complex.I • bogoliubovMajoranaBOp N ϑ m) := by
  dsimp only [bogoliubovDiracAnnihilateOp]

/-- Application of `bogoliubovDiracAnnihilateOp` to a state vector. -/
@[simp, grind =]
lemma bogoliubovDiracAnnihilateOp_apply (N : ℕ) (ϑ : ℤ → ℝ) (m : ℤ) (ψ : QubitSpace N) :
    bogoliubovDiracAnnihilateOp N ϑ m ψ =
      (1 / 2 : ℂ) • (fourierMajoranaAOp N m ψ - Complex.I • bogoliubovMajoranaBOp N ϑ m ψ) := by
  rw [bogoliubovDiracAnnihilateOp_def]; simp only [LinearMap.smul_apply, LinearMap.sub_apply]

/-- Bogoliubov Dirac creation operator
$\eta^\dagger(m) = \frac{1}{2}(\tilde a(m) + i \tilde b(m))$. -/
noncomputable def bogoliubovDiracCreateOp (N : ℕ) (ϑ : ℤ → ℝ) (m : ℤ) :
    QubitSpace N →ₗ[ℂ] QubitSpace N :=
  (1 / 2 : ℂ) • (fourierMajoranaAOp N m + Complex.I • bogoliubovMajoranaBOp N ϑ m)

/-- Definitional expansion of `bogoliubovDiracCreateOp`. -/
lemma bogoliubovDiracCreateOp_def (N : ℕ) (ϑ : ℤ → ℝ) (m : ℤ) :
    bogoliubovDiracCreateOp N ϑ m =
      (1 / 2 : ℂ) • (fourierMajoranaAOp N m + Complex.I • bogoliubovMajoranaBOp N ϑ m) := by
  dsimp only [bogoliubovDiracCreateOp]

/-- Application of `bogoliubovDiracCreateOp` to a state vector. -/
@[simp, grind =]
lemma bogoliubovDiracCreateOp_apply (N : ℕ) (ϑ : ℤ → ℝ) (m : ℤ) (ψ : QubitSpace N) :
    bogoliubovDiracCreateOp N ϑ m ψ =
      (1 / 2 : ℂ) • (fourierMajoranaAOp N m ψ + Complex.I • bogoliubovMajoranaBOp N ϑ m ψ) := by
  rw [bogoliubovDiracCreateOp_def]; simp only [LinearMap.smul_apply, LinearMap.add_apply]

/-- Hermitian conjugation invariance $\tilde b^\dagger(m) = \tilde b(-m)$ for any Bogoliubov
phase satisfying $e^{i\vartheta(-m)} = e^{-i\vartheta(m)}$. -/
theorem adjoint_bogoliubovMajoranaBOp (N : ℕ) {ϑ : ℤ → ℝ}
    (hϑ_odd : ∀ m, Complex.exp (Complex.I * (ϑ (-m) : ℂ)) =
      Complex.exp (-Complex.I * (ϑ m : ℂ))) (m : ℤ) :
    LinearMap.adjoint (bogoliubovMajoranaBOp N ϑ m) = bogoliubovMajoranaBOp N ϑ (-m) := by
  refine ((LinearMap.eq_adjoint_iff (bogoliubovMajoranaBOp N ϑ (-m))
    (bogoliubovMajoranaBOp N ϑ m)).mpr fun ψ φ ↦ ?_).symm
  simp only [bogoliubovMajoranaBOp_apply, inner_smul_left, inner_smul_right]
  have hconj : starRingEnd ℂ (Complex.exp (Complex.I * (ϑ (-m) : ℂ))) =
      Complex.exp (Complex.I * (ϑ m : ℂ)) := by
    rw [hϑ_odd m, ← Complex.exp_conj]; congr 1
    simp [Complex.conj_I, Complex.conj_ofReal]
  rw [hconj, inner_fourierMajoranaBOp_left, neg_neg]

/-- **Canonical Bogoliubov Invariance**: for any modulo-$2\pi$ odd and $N$-periodic real angle
$\vartheta$ ($e^{i\vartheta(-m)} = e^{-i\vartheta(m)}$, $e^{i\vartheta(m+N)} = e^{i\vartheta(m)}$),
the Bogoliubov transformation $a(m) = \tilde a(m)$, $b(m) = e^{-i\vartheta(m)} \tilde b(m)$
preserves Hermitian conjugation and all canonical Majorana anticommutation relations. -/
theorem bogoliubov_preserves_conj_and_CAR {N : ℕ} (hN : 1 ≤ N) {ϑ : ℤ → ℝ}
    (hϑ_odd : ∀ m, Complex.exp (Complex.I * (ϑ (-m) : ℂ)) =
      Complex.exp (-Complex.I * (ϑ m : ℂ)))
    (hϑ_per : ∀ m, Complex.exp (Complex.I * (ϑ (m + N) : ℂ)) =
      Complex.exp (Complex.I * (ϑ m : ℂ))) :
    (∀ m, LinearMap.adjoint (bogoliubovMajoranaBOp N ϑ m) = bogoliubovMajoranaBOp N ϑ (-m)) ∧
    (∀ m q, anticommutatorOp (bogoliubovMajoranaBOp N ϑ m) (bogoliubovMajoranaBOp N ϑ q) =
      if (m + q) % (N : ℤ) = 0 then (2 : ℂ) • LinearMap.id else 0) ∧
    (∀ m q, anticommutatorOp (fourierMajoranaAOp N m) (bogoliubovMajoranaBOp N ϑ q) = 0) := by
  refine ⟨adjoint_bogoliubovMajoranaBOp N hϑ_odd, fun m q ↦ ?_, fun m q ↦ ?_⟩
  · have hscale :
        anticommutatorOp (bogoliubovMajoranaBOp N ϑ m) (bogoliubovMajoranaBOp N ϑ q) =
          (Complex.exp (Complex.I * (ϑ m : ℂ)) * Complex.exp (Complex.I * (ϑ q : ℂ))) •
            anticommutatorOp (fourierMajoranaBOp N m) (fourierMajoranaBOp N q) := by
      refine LinearMap.ext fun ψ ↦ ?_
      simp only [anticommutatorOp_apply, bogoliubovMajoranaBOp_apply, LinearMap.map_smul,
        LinearMap.smul_apply, smul_add, smul_smul]
      congr 1; ring
    rw [hscale, anticommutatorOp_fourierMajoranaBOp hN]
    split_ifs with hmod
    · obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hmod
      have hq : q = -m + t * (N : ℤ) := by linarith
      have hexp_q : Complex.exp (Complex.I * (ϑ q : ℂ)) =
          Complex.exp (-Complex.I * (ϑ m : ℂ)) := by
        rw [hq]
        exact (int_periodic_shift (fun r ↦ Complex.exp (Complex.I * (ϑ r : ℂ)))
          hϑ_per t (-m)).trans (hϑ_odd m)
      rw [hexp_q, ← Complex.exp_add,
        show Complex.I * (ϑ m : ℂ) + -Complex.I * (ϑ m : ℂ) = 0 by ring,
        Complex.exp_zero, one_smul]
    · rw [smul_zero]
  · refine LinearMap.ext fun ψ ↦ ?_
    have h0 := DFunLike.congr_fun
      (anticommutatorOp_fourierMajoranaAOp_fourierMajoranaBOp N m q) ψ
    simp only [anticommutatorOp_apply, bogoliubovMajoranaBOp_apply, LinearMap.map_smul,
      LinearMap.zero_apply] at h0 ⊢
    rw [← smul_add, h0, smul_zero]

/-- **Bogoliubov Diagonalization of the Periodic XY Hamiltonian**:
$$H = -\sum_{m=0}^{N-1} |D(k_m)|\Bigl(\eta^\dagger(m) \eta(m) - \frac{1}{2}\Bigr).$$ -/
theorem xyMajoranaHamiltonianPeriodic_eq_bogoliubov {N : ℕ} (hN : 1 ≤ N) (γ h : ℝ)
    {ϑ : ℤ → ℝ}
    (hϑ_odd : ∀ m, Complex.exp (Complex.I * (ϑ (-m) : ℂ)) =
      Complex.exp (-Complex.I * (ϑ m : ℂ)))
    (hϑ_per : ∀ m, Complex.exp (Complex.I * (ϑ (m + N) : ℂ)) =
      Complex.exp (Complex.I * (ϑ m : ℂ)))
    (hD : ∀ m : Fin N, xyDispersionSymbol γ h (waveNumber N m) =
      (Real.sqrt (Complex.normSq (xyDispersionSymbol γ h (waveNumber N m))) : ℂ) *
        Complex.exp (Complex.I * (ϑ m : ℂ))) :
    xyMajoranaHamiltonianPeriodic (N := N) γ h =
      -∑ m : Fin N,
        (Real.sqrt (Complex.normSq (xyDispersionSymbol γ h (waveNumber N m))) : ℂ) •
          (bogoliubovDiracCreateOp N ϑ m ∘ₗ bogoliubovDiracAnnihilateOp N ϑ (-m) -
            (1 / 2 : ℂ) • LinearMap.id) := by
  let E : ℤ → ℝ := fun m ↦ Real.sqrt (Complex.normSq (xyDispersionSymbol γ h (waveNumber N m)))
  have hE_even : ∀ m, E (-m) = E m := fun m ↦ by
    dsimp only [E]
    rw [waveNumber_neg, normSq_xyDispersionSymbol, normSq_xyDispersionSymbol, Real.cos_neg,
      Real.sin_neg]; ring_nf
  have hE_per : ∀ m, E (m + N) = E m := fun m ↦ by
    dsimp only [E]
    rw [waveNumber_add_nat hN, normSq_xyDispersionSymbol, normSq_xyDispersionSymbol,
      Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hcar := bogoliubov_preserves_conj_and_CAR hN hϑ_odd hϑ_per
  have hbog_per : ∀ m, bogoliubovMajoranaBOp N ϑ (m + N) = bogoliubovMajoranaBOp N ϑ m := fun m ↦ by
    rw [bogoliubovMajoranaBOp_def, bogoliubovMajoranaBOp_def, hϑ_per, fourierMajoranaBOp_add_nat hN]
  have hAA := fourier_even_quad_diag hN E hE_even hE_per (fourierMajoranaAOp N)
    (fourierMajoranaAOp_add_nat hN) (anticommutatorOp_fourierMajoranaAOp hN)
  have hBB := fourier_even_quad_diag hN E hE_even hE_per (bogoliubovMajoranaBOp N ϑ)
    hbog_per hcar.2.1
  have hBA := (fourier_even_sum_swap hN E hE_even hE_per (bogoliubovMajoranaBOp N ϑ)
    (fourierMajoranaAOp N) hbog_per (fourierMajoranaAOp_add_nat hN)).symm
  have hterm : ∀ m : Fin N,
      bogoliubovDiracCreateOp N ϑ m ∘ₗ bogoliubovDiracAnnihilateOp N ϑ (-m) =
        (1 / 4 : ℂ) • (fourierMajoranaAOp N m ∘ₗ fourierMajoranaAOp N (-m)) +
        (1 / 4 : ℂ) • (bogoliubovMajoranaBOp N ϑ m ∘ₗ bogoliubovMajoranaBOp N ϑ (-m)) +
        (Complex.I / 4) • (bogoliubovMajoranaBOp N ϑ m ∘ₗ fourierMajoranaAOp N (-m)) +
        (Complex.I / 4) • (bogoliubovMajoranaBOp N ϑ (-m) ∘ₗ fourierMajoranaAOp N m) := fun m ↦ by
    rw [bogoliubovDiracCreateOp_def, bogoliubovDiracAnnihilateOp_def]
    exact dirac_from_majorana_pair (fourierMajoranaAOp N m) (bogoliubovMajoranaBOp N ϑ m)
      (fourierMajoranaAOp N (-m)) (bogoliubovMajoranaBOp N ϑ (-m)) (hcar.2.2 m (-m))
  have hbog_id :
      (Complex.I / 2) •
        ∑ m : Fin N, (E m : ℂ) • (bogoliubovMajoranaBOp N ϑ m ∘ₗ fourierMajoranaAOp N (-m)) =
      ∑ m : Fin N, (E m : ℂ) •
        (bogoliubovDiracCreateOp N ϑ m ∘ₗ bogoliubovDiracAnnihilateOp N ϑ (-m) -
          (1 / 2 : ℂ) • LinearMap.id) := by
    simp_rw [hterm]
    exact dirac_quad_sum_identity Finset.univ (fun m : Fin N ↦ (E m : ℂ))
      (fun m : Fin N ↦ fourierMajoranaAOp N m ∘ₗ fourierMajoranaAOp N (-m))
      (fun m : Fin N ↦ bogoliubovMajoranaBOp N ϑ m ∘ₗ bogoliubovMajoranaBOp N ϑ (-m))
      (fun m : Fin N ↦ bogoliubovMajoranaBOp N ϑ m ∘ₗ fourierMajoranaAOp N (-m))
      (fun m : Fin N ↦ bogoliubovMajoranaBOp N ϑ (-m) ∘ₗ fourierMajoranaAOp N m)
      (fun _ ↦ LinearMap.id) hAA hBB hBA
  rw [xyMajoranaHamiltonianPeriodic_eq_fourier hN]
  have hrewrite :
      (∑ m : Fin N, xyDispersionSymbol γ h (waveNumber N m) •
        (fourierMajoranaBOp N m ∘ₗ fourierMajoranaAOp N (-m))) =
      ∑ m : Fin N, (E m : ℂ) • (bogoliubovMajoranaBOp N ϑ m ∘ₗ fourierMajoranaAOp N (-m)) :=
    Finset.sum_congr rfl fun m _ ↦ by
      rw [hD m, mul_smul, bogoliubovMajoranaBOp_def, LinearMap.smul_comp]
  rw [hrewrite, neg_smul, hbog_id]

end BogoliubovDiagonalization

section GeneratingSymbol

/-- Rational Lee–Yang symbol ratio
$$G(z)^2 = \frac{(1 + z\lambda_+)(1 + z\lambda_-)}{(z + \lambda_+)(z + \lambda_-)}.$$ -/
noncomputable def leeYangSymbolRatio (lamPlus lamMinus z : ℂ) : ℂ :=
  ((1 + z * lamPlus) * (1 + z * lamMinus)) / ((z + lamPlus) * (z + lamMinus))

/-- Definitional expansion of `leeYangSymbolRatio`. -/
lemma leeYangSymbolRatio_def (lamPlus lamMinus z : ℂ) :
    leeYangSymbolRatio lamPlus lamMinus z =
      ((1 + z * lamPlus) * (1 + z * lamMinus)) / ((z + lamPlus) * (z + lamMinus)) := by
  dsimp only [leeYangSymbolRatio]

/-- **Unit-Circle Symbol Identity**: on $z = e^{ik}$ with Lee–Yang roots
$\lambda_\pm = (h \pm \Delta)/(1 + \gamma)$ ($\Delta^2 = h^2 + \gamma^2 - 1$, $\gamma \ne -1$),
$$G(e^{ik})^2 = \frac{h + \cos k - i \gamma \sin k}{h + \cos k + i \gamma \sin k} =
  \frac{D_{\gamma, h}(-k)}{D_{\gamma, h}(k)}.$$ -/
theorem leeYangSymbolRatio_unitCircle (γ h k : ℝ) (hγ : (1 : ℂ) + (γ : ℂ) ≠ 0)
    (Δ : ℂ) (hΔ : Δ ^ 2 = (h : ℂ) ^ 2 + (γ : ℂ) ^ 2 - 1) :
    leeYangSymbolRatio (((h : ℂ) + Δ) / (1 + (γ : ℂ)))
      (((h : ℂ) - Δ) / (1 + (γ : ℂ))) (Complex.exp (Complex.I * (k : ℂ))) =
      xyDispersionSymbol γ h (-k) / xyDispersionSymbol γ h k := by
  rw [leeYangSymbolRatio_def, xyDispersionSymbol_eq_exp, xyDispersionSymbol_eq_exp]
  set z : ℂ := Complex.exp (Complex.I * (k : ℂ))
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hz_inv : Complex.exp (-Complex.I * (k : ℂ)) = z⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hneg_k : Complex.exp (Complex.I * ((-k : ℝ) : ℂ)) = z⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  have hneg_neg_k : Complex.exp (-Complex.I * ((-k : ℝ) : ℂ)) = z := by
    congr 1; push_cast; ring
  rw [hz_inv, hneg_k, hneg_neg_k]
  have hnum :
      (1 + z * (((h : ℂ) + Δ) / (1 + (γ : ℂ)))) *
        (1 + z * (((h : ℂ) - Δ) / (1 + (γ : ℂ)))) =
      (2 * z / (1 + (γ : ℂ))) *
        ((h : ℂ) + ((1 + (γ : ℂ)) / 2) * z⁻¹ + ((1 - (γ : ℂ)) / 2) * z) := by
    field_simp [hγ, hz_ne]; linear_combination -z ^ 2 * hΔ
  have hden :
      (z + ((h : ℂ) + Δ) / (1 + (γ : ℂ))) *
        (z + ((h : ℂ) - Δ) / (1 + (γ : ℂ))) =
      (2 * z / (1 + (γ : ℂ))) *
        ((h : ℂ) + ((1 + (γ : ℂ)) / 2) * z + ((1 - (γ : ℂ)) / 2) * z⁻¹) := by
    field_simp [hγ, hz_ne]; linear_combination -hΔ
  rw [hnum, hden]
  exact mul_div_mul_left _ _ (div_ne_zero (mul_ne_zero two_ne_zero hz_ne) hγ)

/-- Inversion symmetry $G(z)^2 G(z^{-1})^2 = 1$. -/
theorem leeYangSymbolRatio_inv (lamPlus lamMinus z : ℂ) (hz : z ≠ 0)
    (h1 : (1 + z * lamPlus) * (1 + z * lamMinus) ≠ 0)
    (h2 : (z + lamPlus) * (z + lamMinus) ≠ 0) :
    leeYangSymbolRatio lamPlus lamMinus z * leeYangSymbolRatio lamPlus lamMinus z⁻¹ = 1 := by
  rw [leeYangSymbolRatio_def, leeYangSymbolRatio_def]
  have hnum_inv : (1 + z⁻¹ * lamPlus) * (1 + z⁻¹ * lamMinus) =
      z⁻¹ ^ 2 * ((z + lamPlus) * (z + lamMinus)) := by field_simp [hz]
  have hden_inv : (z⁻¹ + lamPlus) * (z⁻¹ + lamMinus) =
      z⁻¹ ^ 2 * ((1 + z * lamPlus) * (1 + z * lamMinus)) := by field_simp [hz]
  rw [hnum_inv, hden_inv, mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero hz)),
    div_mul_div_cancel₀ h2, div_self h1]

/-- Field-reversal transformation $h \mapsto -h$ ($\lambda_\pm \mapsto -\lambda_\mp$) and
$z \mapsto z^{-1}$ yielding $\tilde G(z)^2$. -/
theorem leeYangSymbolRatio_neg_field (lamPlus lamMinus z : ℂ) (hz : z ≠ 0) :
    leeYangSymbolRatio (-lamMinus) (-lamPlus) z⁻¹ =
      ((z - lamPlus) * (z - lamMinus)) / ((1 - z * lamPlus) * (1 - z * lamMinus)) := by
  rw [leeYangSymbolRatio_def]
  have hnum : (1 + z⁻¹ * -lamMinus) * (1 + z⁻¹ * -lamPlus) =
      z⁻¹ ^ 2 * ((z - lamPlus) * (z - lamMinus)) := by field_simp [hz]; ring
  have hden : (z⁻¹ + -lamMinus) * (z⁻¹ + -lamPlus) =
      z⁻¹ ^ 2 * ((1 - z * lamPlus) * (1 - z * lamMinus)) := by field_simp [hz]; ring
  rw [hnum, hden]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero hz))

/-- Meromorphic generating symbol on the disorder line $\gamma^2 + h^2 = 1$:
$$G(z) = \frac{1 + c z}{z + c}, \qquad c = \cos 2\theta.$$ -/
noncomputable def disorderLineGeneratingSymbol (c z : ℂ) : ℂ :=
  (1 + z * c) / (z + c)

/-- Definitional expansion of `disorderLineGeneratingSymbol`. -/
lemma disorderLineGeneratingSymbol_def (c z : ℂ) :
    disorderLineGeneratingSymbol c z = (1 + z * c) / (z + c) := by
  dsimp only [disorderLineGeneratingSymbol]

/-- Merging of Lee–Yang roots $\lambda_+ = \lambda_- = c$ on the disorder line:
$G_{\mathrm{XY}}(z)^2 = G_{\mathrm{DL}}(z)^2$. -/
theorem leeYangSymbolRatio_disorderLine (c z : ℂ) :
    leeYangSymbolRatio c c z = (disorderLineGeneratingSymbol c z) ^ 2 := by
  rw [leeYangSymbolRatio_def, disorderLineGeneratingSymbol_def, div_pow, sq, sq]

/-- **Exact Disorder-Line Generating Symbol Fourier Coefficients**: for $c \in \mathbb{R}$ with
$|c| < 1$ and $r \in \mathbb{Z}$,
$$\frac{1}{2\pi}\int_{-\pi}^{\pi} e^{ikr} \frac{1 + c e^{ik}}{e^{ik} + c}\,dk =
  \begin{cases}
    c, & r = 0,\\
    (-1)^{r-1}(1 - c^2) c^{r-1}, & r > 0,\\
    0, & r < 0.
  \end{cases}$$ -/
theorem fourierIntegral_disorderLineGeneratingSymbol {c : ℝ} (hc : |c| < 1) (r : ℤ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ k in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) *
            disorderLineGeneratingSymbol (c : ℂ) (Complex.exp (Complex.I * (k : ℂ))) =
      if r = 0 then (c : ℂ)
      else if 0 < r then
        ((-1 : ℂ) ^ (r.toNat - 1)) * (1 - (c : ℂ) ^ 2) * ((c : ℂ) ^ (r.toNat - 1))
      else 0 := by
  let F : ℕ → ℝ → ℂ := fun m k ↦
    ((-(c : ℂ)) ^ m) *
      Complex.exp (Complex.I * (k : ℂ) * (((r - (m : ℤ) - 1 : ℤ) : ℂ)))
  have hnorm_F : ∀ m k, ‖F m k‖ = |c| ^ m := fun m k ↦ by
    dsimp only [F]
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have harg : Complex.I * (k : ℂ) * (((r - (m : ℤ) - 1 : ℤ) : ℂ)) =
        Complex.I * (((k * ((r - (m : ℤ) - 1 : ℤ) : ℝ)) : ℝ) : ℂ) := by push_cast; ring
    rw [harg, Complex.norm_exp_I_mul_ofReal, mul_one]
  have hF_int : ∀ m : ℕ, MeasureTheory.Integrable (F m)
      (MeasureTheory.volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := fun m ↦
    Continuous.integrableOn_Ioc (by fun_prop)
  have hF_sum : Summable fun m : ℕ ↦ ∫ k in Set.Ioc (-Real.pi) Real.pi, ‖F m k‖ := by
    simp_rw [hnorm_F]
    simp only [MeasureTheory.setIntegral_const, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ Real.pi - -Real.pi),
      smul_eq_mul, MeasureTheory.measureReal_def]
    exact (summable_geometric_of_lt_one (abs_nonneg c) hc).mul_left _
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have htsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hintegrand : ∀ k : ℝ,
      Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) *
        disorderLineGeneratingSymbol (c : ℂ) (Complex.exp (Complex.I * (k : ℂ))) =
      (c : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) +
        (1 - (c : ℂ) ^ 2) * ∑' m : ℕ, F m k := by
    intro k
    rw [disorderLineGeneratingSymbol_def]
    set z : ℂ := Complex.exp (Complex.I * (k : ℂ))
    have hz_norm : ‖z‖ = 1 := Complex.norm_exp_I_mul_ofReal k
    have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
    have hzc_ne : z + (c : ℂ) ≠ 0 := fun heq ↦ by
      have hnorm : ‖z‖ = ‖-(c : ℂ)‖ := by rw [eq_neg_of_add_eq_zero_left heq]
      rw [hz_norm, norm_neg, Complex.norm_real, Real.norm_eq_abs] at hnorm; linarith
    have hratio_norm : ‖-(c : ℂ) * z⁻¹‖ < 1 := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_inv, hz_norm,
        inv_one, mul_one]; exact hc
    have hdecomp : (1 + z * (c : ℂ)) / (z + (c : ℂ)) =
        (c : ℂ) + (1 - (c : ℂ) ^ 2) * z⁻¹ * (1 - (-(c : ℂ) * z⁻¹))⁻¹ := by
      have h1 : 1 - (-(c : ℂ) * z⁻¹) = z⁻¹ * (z + (c : ℂ)) := by field_simp [hz_ne]; ring
      rw [h1]; field_simp [hz_ne, hzc_ne]; ring
    rw [hdecomp, ← tsum_geometric_of_norm_lt_one hratio_norm, mul_add,
      mul_comm (Complex.exp _) (c : ℂ), ← mul_assoc,
      mul_comm (Complex.exp _) ((1 - (c : ℂ) ^ 2) * z⁻¹),
      mul_assoc (1 - (c : ℂ) ^ 2), mul_assoc (1 - (c : ℂ) ^ 2), ← tsum_mul_left]
    congr 2; refine tsum_congr fun m ↦ ?_; dsimp only [F]
    have hz_inv : z⁻¹ = Complex.exp (-Complex.I * (k : ℂ)) := by
      rw [← Complex.exp_neg]; congr 1; ring
    rw [hz_inv, mul_pow, ← Complex.exp_nat_mul]
    have hexp_prod : Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) *
        (Complex.exp (-Complex.I * (k : ℂ)) * Complex.exp ((m : ℂ) * (-Complex.I * (k : ℂ)))) =
        Complex.exp (Complex.I * (k : ℂ) * (((r - (m : ℤ) - 1 : ℤ) : ℂ))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hexp_prod]; ring
  simp_rw [hintegrand]
  have hcont_tsum : Continuous fun k : ℝ ↦ ∑' m : ℕ, F m k :=
    continuous_tsum (fun m ↦ by fun_prop)
      (summable_geometric_of_lt_one (abs_nonneg c) hc) fun m k ↦ le_of_eq (hnorm_F m k)
  rw [intervalIntegral.integral_of_le hpi_le,
    MeasureTheory.integral_add
      ((by fun_prop : Continuous fun k : ℝ ↦
        (c : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ))).integrableOn_Ioc)
      (hcont_tsum.integrableOn_Ioc.const_mul (1 - (c : ℂ) ^ 2)),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, ← htsum_int,
    ← intervalIntegral.integral_of_le hpi_le, integral_cexp_int_mul r]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hF_eval : ∀ m : ℕ, ∫ k in Set.Ioc (-Real.pi) Real.pi, F m k =
      if r - (m : ℤ) - 1 = 0 then ((-(c : ℂ)) ^ m) * (2 * Real.pi : ℂ) else 0 := fun m ↦ by
    rw [← intervalIntegral.integral_of_le hpi_le]; dsimp only [F]
    rw [intervalIntegral.integral_const_mul, integral_cexp_int_mul]; split_ifs <;> ring
  simp_rw [hF_eval]
  split_ifs with hr0 hrpos
  · have hterm0 : ∀ m : ℕ,
        (if r - (m : ℤ) - 1 = 0 then ((-(c : ℂ)) ^ m) * (2 * Real.pi : ℂ) else 0) = 0 :=
      fun m ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    simp_rw [hterm0, tsum_zero, mul_zero, add_zero]; push_cast; field_simp [hpi_ne]
  · simp only [mul_zero, zero_add]
    rw [tsum_eq_single (r.toNat - 1) (fun m hm ↦ ite_eq_right_iff.mpr fun h ↦ by omega),
      ite_eq_left_iff.mpr (fun h ↦ by omega), neg_eq_neg_one_mul, mul_pow]
    push_cast; field_simp [hpi_ne]
  · simp only [mul_zero, zero_add]
    have hterm0 : ∀ m : ℕ,
        (if r - (m : ℤ) - 1 = 0 then ((-(c : ℂ)) ^ m) * (2 * Real.pi : ℂ) else 0) = 0 :=
      fun m ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    simp_rw [hterm0, tsum_zero, mul_zero]

/-- **Cauchy Contour-to-Fourier Integral Identity (`\eqref{Gn}`)**: for any $g : \mathbb{C} \to
\mathbb{C}$ and $r \in \mathbb{Z}$,
$$\oint_{|z| = 1} \frac{dz}{2\pi i}\, z^{r - 1} g(z) =
\frac{1}{2\pi}\int_{-\pi}^{\pi} e^{ikr}\, g(e^{ik})\,dk.$$ -/
theorem circleIntegral_div_two_pi_I_eq_fourierIntegral (g : ℂ → ℂ) (r : ℤ) :
    ((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∮ z in C((0 : ℂ), (1 : ℝ)), z ^ (r - 1) * g z) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ k in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) * g (Complex.exp (Complex.I * (k : ℂ))) := by
  let h : ℝ → ℂ := fun k ↦
    Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) * g (Complex.exp (Complex.I * (k : ℂ)))
  have hper : Function.Periodic h (2 * Real.pi) := fun k ↦ by
    dsimp [h]
    have h1 : Complex.exp (Complex.I * ((k + 2 * Real.pi : ℝ) : ℂ) * (r : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) := by
      have hex : Complex.I * ((k + 2 * Real.pi : ℝ) : ℂ) * (r : ℂ) =
          Complex.I * (k : ℂ) * (r : ℂ) + (r : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hex, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have h2 : Complex.exp (Complex.I * ((k + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ)) := by
      have hex : Complex.I * ((k + 2 * Real.pi : ℝ) : ℂ) =
          Complex.I * (k : ℂ) + 2 * Real.pi * Complex.I := by push_cast; ring
      rw [hex, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [h1, h2]
  have hint_eq :
      (∮ z in C((0 : ℂ), (1 : ℝ)), z ^ (r - 1) * g z) =
        Complex.I * ∫ k in (0 : ℝ)..2 * Real.pi, h k := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun k _ ↦ ?_
    rw [deriv_circleMap]
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, smul_eq_mul, h]
    have hz : Complex.exp ((k : ℂ) * Complex.I) = Complex.exp (Complex.I * (k : ℂ)) := by
      rw [mul_comm]
    rw [hz]
    have hpow : Complex.exp (Complex.I * (k : ℂ)) *
        (Complex.exp (Complex.I * (k : ℂ))) ^ (r - 1) =
        Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) := by
      have hne : Complex.exp (Complex.I * (k : ℂ)) ≠ 0 := Complex.exp_ne_zero _
      calc Complex.exp (Complex.I * (k : ℂ)) * (Complex.exp (Complex.I * (k : ℂ))) ^ (r - 1)
          = (Complex.exp (Complex.I * (k : ℂ))) ^ (1 : ℤ) *
              (Complex.exp (Complex.I * (k : ℂ))) ^ (r - 1) := by rw [zpow_one]
        _ = (Complex.exp (Complex.I * (k : ℂ))) ^ (1 + (r - 1)) := (zpow_add₀ hne 1 (r - 1)).symm
        _ = (Complex.exp (Complex.I * (k : ℂ))) ^ r := by ring_nf
        _ = Complex.exp ((r : ℂ) * (Complex.I * (k : ℂ))) := (Complex.exp_int_mul _ _).symm
        _ = Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) := by congr 1; ring
    calc (Complex.exp (Complex.I * (k : ℂ)) * Complex.I) *
          ((Complex.exp (Complex.I * (k : ℂ))) ^ (r - 1) * g (Complex.exp (Complex.I * (k : ℂ))))
        = Complex.I * ((Complex.exp (Complex.I * (k : ℂ)) *
            (Complex.exp (Complex.I * (k : ℂ))) ^ (r - 1)) *
              g (Complex.exp (Complex.I * (k : ℂ)))) := by ring
      _ = _ := by rw [hpow]
  have hshift : ∫ k in (0 : ℝ)..2 * Real.pi, h k = ∫ k in (-Real.pi)..Real.pi, h k := by
    have hs := hper.intervalIntegral_add_eq 0 (-Real.pi)
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using hs
  rw [hint_eq, hshift]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
  rw [← mul_assoc]
  congr 1
  push_cast
  field_simp [hpi_ne, hI_ne]

/-- **Exact Cauchy Contour Evaluation on the Disorder Line (`\eqref{Gn}`, `\eqref{DzDL}`)**: for
$c \in \mathbb{R}$ with $|c| < 1$ and $r \in \mathbb{Z}$,
$$\oint_{|z|=1} \frac{dz}{2\pi i}\, z^{r-1} \frac{1 + c z}{z + c} =
  \begin{cases}
    c, & r = 0,\\
    (-1)^{r-1}(1 - c^2) c^{r-1}, & r > 0,\\
    0, & r < 0.
  \end{cases}$$ -/
theorem circleIntegral_disorderLineGeneratingSymbol {c : ℝ} (hc : |c| < 1) (r : ℤ) :
    ((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∮ z in C((0 : ℂ), (1 : ℝ)), z ^ (r - 1) * disorderLineGeneratingSymbol (c : ℂ) z) =
      if r = 0 then (c : ℂ)
      else if 0 < r then
        ((-1 : ℂ) ^ (r.toNat - 1)) * (1 - (c : ℂ) ^ 2) * ((c : ℂ) ^ (r.toNat - 1))
      else 0 := by
  rw [circleIntegral_div_two_pi_I_eq_fourierIntegral,
    fourierIntegral_disorderLineGeneratingSymbol hc r]

end GeneratingSymbol

end Papers.arxiv_2607_29615
