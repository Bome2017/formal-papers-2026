module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alvaro H. Salas, "Painlevé Integrability, Hamiltonian Structure and Exact Elliptic Reductions of a
Generalized Nonlinear Wave Equation", arXiv:2609.12006 (v1), https://arxiv.org/abs/2609.12006v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2609_12006/README.md. -/

public import Papers.arxiv_2609_12006.Defs

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Polynomial

/-!
# Canonical Hamiltonian Structure for Polynomial Generalized KdV Equations

Hamiltonian energy functional `H[u] = ∫ ((κ / 2) u_x^2 - Q(u)) dx`, Gateaux variational
derivative `δH / δu = -κ u_{xx} - A(u)`, Gardner bracket representation `u_t = D_x (δH / δu)`,
and conservation of energy on periodic intervals and on the real line.

## Main declarations

* `Papers.arxiv_2609_12006.hamiltonianDensity`, `hamiltonianDensity_def`: energy density
  `(κ / 2) (f'(x))^2 - Q(f(x))`.
* `Papers.arxiv_2609_12006.hamiltonianPeriodic`, `hamiltonianPeriodic_def`: periodic energy
  functional `∫_a^{a+L} ((κ / 2) (f'(x))^2 - Q(f(x))) dx`.
* `Papers.arxiv_2609_12006.hamiltonianLine`, `hamiltonianLine_def`: whole-line energy functional
  `∫_{-∞}^∞ ((κ / 2) (f'(x))^2 - Q(f(x))) dx`.
* `Papers.arxiv_2609_12006.variationalDerivH`, `variationalDerivH_def`: Gateaux variational
  derivative `δH / δf = -κ f'' - A(f)`.
* `Papers.arxiv_2609_12006.hasDerivAt_hamiltonianPeriodic`, `hasDerivAt_hamiltonianLine`:
  rigorous first-variation formulas for `H` on periodic and whole-line domains.
* `Papers.arxiv_2609_12006.deriv_variationalDerivH`, `isPgKdVSolution_iff_hamiltonian`: Gardner
  Poisson bracket equivalence `u_t = D_x (δH / δu)`.
* `Papers.arxiv_2609_12006.hasDerivAt_hamiltonianPeriodic_eq_zero`,
  `hasDerivAt_hamiltonianLine_eq_zero`: conservation of `H[u]` along classical `C^4` solutions.

## Source correspondence

* `main.tex` (`arXiv:2609.12006v1`):
  * Section 2.1 (`\label{eq:ham}`, Proposition 2.1): `hamiltonianDensity`, `hamiltonianPeriodic`,
    `hamiltonianLine`, `variationalDerivH`, `hasDerivAt_hamiltonianPeriodic`,
    `hasDerivAt_hamiltonianLine`, `deriv_variationalDerivH`, `isPgKdVSolution_iff_hamiltonian`,
    `hasDerivAt_hamiltonianPeriodic_eq_zero`, `hasDerivAt_hamiltonianLine_eq_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial
open scoped ContDiff Topology

namespace Papers.arxiv_2609_12006

section HamiltonianStructure

private lemma contDiff_one_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (deriv f) := by
  simpa [iteratedDeriv_one] using (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp hf).2

private lemma continuous_deriv_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (deriv f) := by simpa [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 le_rfl

private lemma differentiable_deriv_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (deriv f) := by
  simpa [iteratedDeriv_one] using hf.differentiable_iteratedDeriv 1 (by norm_num)

private lemma continuous_partialX_slice {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (t : ℝ) :
    Continuous (fun x ↦ partialX u x t) := by
  simpa [partialX_def, iteratedDeriv_one] using
    (contDiff_sliceX hu t).continuous_iteratedDeriv 1 (by norm_num)

private lemma continuous_partialXX_slice {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 3 u) (t : ℝ) :
    Continuous (fun x ↦ partialXX u x t) :=
  (contDiff_sliceX hu t).continuous_iteratedDeriv 2 (by norm_num)

private lemma continuous_partialT_slice {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (t : ℝ) :
    Continuous (fun x ↦ partialT u x t) :=
  (contDiff_partialT 1 hu (by norm_num)).continuous.comp (continuous_id.prodMk continuous_const)

private lemma contDiff_two_partialT_slice {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 3 u) (t : ℝ) :
    ContDiff ℝ 2 (fun y ↦ partialT u y t) :=
  (contDiff_partialT 2 hu (by norm_num)).comp (contDiff_id.prodMk contDiff_const)

/-- Hamiltonian energy density `(κ / 2) (f'(x))^2 - Q(f(x))`. -/
def hamiltonianDensity (P : Polynomial ℝ) (κ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (κ / 2) * (deriv f x) ^ 2 - (superPotentialPoly P).eval (f x)

/-- Definitional expansion of `hamiltonianDensity`. -/
theorem hamiltonianDensity_def (P : Polynomial ℝ) (κ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    hamiltonianDensity P κ f x = (κ / 2) * (deriv f x) ^ 2 - (superPotentialPoly P).eval (f x) :=
  by rfl

/-- Periodic Hamiltonian functional `H[f] = ∫_a^{a+L} ((κ / 2) (f'(x))^2 - Q(f(x))) dx`. -/
def hamiltonianPeriodic (P : Polynomial ℝ) (κ a L : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in a..(a + L), hamiltonianDensity P κ f x

/-- Definitional expansion of `hamiltonianPeriodic`. -/
theorem hamiltonianPeriodic_def (P : Polynomial ℝ) (κ a L : ℝ) (f : ℝ → ℝ) :
    hamiltonianPeriodic P κ a L f = ∫ x in a..(a + L), hamiltonianDensity P κ f x := by rfl

/-- Whole-line Hamiltonian functional `H[f] = ∫_{-∞}^∞ ((κ / 2) (f'(x))^2 - Q(f(x))) dx`. -/
def hamiltonianLine (P : Polynomial ℝ) (κ : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, hamiltonianDensity P κ f x

/-- Definitional expansion of `hamiltonianLine`. -/
theorem hamiltonianLine_def (P : Polynomial ℝ) (κ : ℝ) (f : ℝ → ℝ) :
    hamiltonianLine P κ f = ∫ x : ℝ, hamiltonianDensity P κ f x := by rfl

/-- Variational derivative `δH / δf = -κ f'' - A(f)` of the Hamiltonian functional. -/
def variationalDerivH (P : Polynomial ℝ) (κ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -κ * iteratedDeriv 2 f x - (potentialPoly P).eval (f x)

/-- Definitional expansion of `variationalDerivH`. -/
theorem variationalDerivH_def (P : Polynomial ℝ) (κ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    variationalDerivH P κ f x = -κ * iteratedDeriv 2 f x - (potentialPoly P).eval (f x) := by rfl

private lemma deriv_add_const_mul {f η : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hη : Differentiable ℝ η) (ε x : ℝ) :
    deriv (fun y ↦ f y + ε * η y) x = deriv f x + ε * deriv η x :=
  ((hf x).hasDerivAt.add ((hη x).hasDerivAt.const_mul ε)).deriv

private def hamPert (P : Polynomial ℝ) (κ : ℝ) (f η : ℝ → ℝ) (ε x : ℝ) : ℝ :=
  (κ / 2) * (deriv f x + ε * deriv η x) ^ 2 - (superPotentialPoly P).eval (f x + ε * η x)

private lemma hasDerivAt_hamPert (P : Polynomial ℝ) (κ : ℝ) (f η : ℝ → ℝ) (ε x : ℝ) :
    HasDerivAt (hamPert P κ f η · x)
      (κ * (deriv f x + ε * deriv η x) * deriv η x -
        (potentialPoly P).eval (f x + ε * η x) * η x) ε := by
  have hlin1 : HasDerivAt (fun τ ↦ deriv f x + τ * deriv η x) (deriv η x) ε := by
    simpa using (hasDerivAt_id ε).mul_const (deriv η x) |>.const_add (deriv f x)
  have hkin : HasDerivAt (fun τ ↦ (κ / 2) * (deriv f x + τ * deriv η x) ^ 2)
      (κ * (deriv f x + ε * deriv η x) * deriv η x) ε := by
    convert (hlin1.pow 2).const_mul (κ / 2) using 1; ring
  have hlin2 : HasDerivAt (fun τ ↦ f x + τ * η x) (η x) ε := by
    simpa using (hasDerivAt_id ε).mul_const (η x) |>.const_add (f x)
  have hpot : HasDerivAt (fun τ ↦ (superPotentialPoly P).eval (f x + τ * η x))
      ((potentialPoly P).eval (f x + ε * η x) * η x) ε := by
    have h1 := ((superPotentialPoly P).hasDerivAt (f x + ε * η x)).comp ε hlin2
    rw [derivative_superPotentialPoly] at h1; exact h1
  exact hkin.sub hpot

/-- Gateaux variational derivative of `hamiltonianPeriodic` along `L`-periodic `C^2` perturbations:
`(d / dε)|_{ε=0} H[f + ε η] = ∫_a^{a+L} (δH / δf)(x) η(x) dx`. -/
theorem hasDerivAt_hamiltonianPeriodic (P : Polynomial ℝ) (κ a L : ℝ) {f η : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hη : ContDiff ℝ 2 η)
    (hf_per : Function.Periodic f L) (hη_per : Function.Periodic η L) :
    HasDerivAt (fun ε ↦ hamiltonianPeriodic P κ a L (fun x ↦ f x + ε * η x))
      (∫ x in a..(a + L), variationalDerivH P κ f x * η x) 0 := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hη1 : Differentiable ℝ η := hη.differentiable (by norm_num)
  have hdf_cont : Continuous (deriv f) := continuous_deriv_of_contDiff (hf.of_le one_le_two)
  have hdη_cont : Continuous (deriv η) := continuous_deriv_of_contDiff (hη.of_le one_le_two)
  have hH_eq : ∀ ε, hamiltonianPeriodic P κ a L (fun x ↦ f x + ε * η x) =
      ∫ x in a..(a + L), hamPert P κ f η ε x := fun ε ↦ intervalIntegral.integral_congr
    fun x _ ↦ by simp [hamPert, hamiltonianDensity_def, deriv_add_const_mul hf1 hη1 ε x]
  have hF_smooth : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ hamPert P κ f η p.1 p.2) :=
    (contDiff_const.mul ((((contDiff_one_deriv hf).comp contDiff_snd).add
      (contDiff_fst.mul ((contDiff_one_deriv hη).comp contDiff_snd))).pow 2)).sub
      ((by simpa using (superPotentialPoly P).contDiff_aeval (𝕜 := ℝ) 1 :
        ContDiff ℝ 1 (fun z : ℝ ↦ (superPotentialPoly P).eval z)).comp
        (((hf.of_le one_le_two).comp contDiff_snd).add
          (contDiff_fst.mul ((hη.of_le one_le_two).comp contDiff_snd))))
  have hderiv :=
    hasDerivAt_intervalIntegral_of_contDiff (F := hamPert P κ f η) hF_smooth a (a + L) 0
  have hint1 : IntervalIntegrable (fun x ↦ κ * deriv f x * deriv η x) volume a (a + L) :=
    ((continuous_const.mul hdf_cont).mul hdη_cont).intervalIntegrable a (a + L)
  have hint2 : IntervalIntegrable (fun x ↦ (potentialPoly P).eval (f x) * η x) volume a (a + L) :=
    (((potentialPoly P).continuous_aeval.comp hf.continuous).mul hη.continuous).intervalIntegrable
      a (a + L)
  have hibp : ∫ x in a..(a + L), (κ * deriv f x) * deriv η x =
      (κ * deriv f (a + L)) * η (a + L) - (κ * deriv f a) * η a -
        ∫ x in a..(a + L), (κ * iteratedDeriv 2 f x) * η x :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ ↦ by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using
        (differentiable_deriv_of_contDiff hf x).hasDerivAt.const_mul κ)
      (fun x _ ↦ (hη1 x).hasDerivAt)
      ((continuous_const.mul (hf.continuous_iteratedDeriv 2 le_rfl)).intervalIntegrable a (a + L))
      (hdη_cont.intervalIntegrable a (a + L))
  have hint_eq : ∫ x in a..(a + L), deriv (fun ε ↦ hamPert P κ f η ε x) 0 =
      ∫ x in a..(a + L), variationalDerivH P κ f x * η x := by
    simp_rw [fun x ↦ show deriv (fun ε ↦ hamPert P κ f η ε x) 0 =
      κ * deriv f x * deriv η x - (potentialPoly P).eval (f x) * η x by
      simpa using (hasDerivAt_hamPert P κ f η 0 x).deriv]
    have hint3 : IntervalIntegrable (fun x ↦ -(κ * iteratedDeriv 2 f x * η x)) volume a (a + L) :=
      (((continuous_const.mul (hf.continuous_iteratedDeriv 2 le_rfl)).mul
        hη.continuous).neg).intervalIntegrable a (a + L)
    have hneg_eq : -(∫ x in a..(a + L), κ * iteratedDeriv 2 f x * η x) =
        ∫ x in a..(a + L), -(κ * iteratedDeriv 2 f x * η x) :=
      (intervalIntegral.integral_neg (f := fun x ↦ κ * iteratedDeriv 2 f x * η x)).symm
    rw [intervalIntegral.integral_sub hint1 hint2, hibp, periodic_deriv hf_per a, hη_per a,
      sub_self, zero_sub, hneg_eq, ← intervalIntegral.integral_sub hint3 hint2]
    exact intervalIntegral.integral_congr fun x _ ↦ by simp [variationalDerivH_def]; ring
  simp_rw [← hH_eq, hint_eq] at hderiv; exact hderiv

/-- Gateaux variational derivative of `hamiltonianLine` on `ℝ` under integrability and decay at
`±∞`. -/
theorem hasDerivAt_hamiltonianLine (P : Polynomial ℝ) (κ : ℝ) {f η : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hη : ContDiff ℝ 2 η)
    (hH_int : Integrable (hamiltonianDensity P κ f))
    {s : Set ℝ} (hs : s ∈ 𝓝 (0 : ℝ)) {bound : ℝ → ℝ}
    (hbound : ∀ᵐ x, ∀ ε ∈ s,
      ‖κ * (deriv f x + ε * deriv η x) * deriv η x -
        (potentialPoly P).eval (f x + ε * η x) * η x‖ ≤ bound x)
    (hbound_int : Integrable bound)
    (h_prod_deriv : Integrable (fun x ↦ κ * deriv f x * deriv η x))
    (h_second_prod : Integrable (fun x ↦ κ * iteratedDeriv 2 f x * η x))
    (htop : Tendsto (fun x ↦ κ * deriv f x * η x) atTop (𝓝 0))
    (hbot : Tendsto (fun x ↦ κ * deriv f x * η x) atBot (𝓝 0)) :
    HasDerivAt (fun ε ↦ hamiltonianLine P κ (fun x ↦ f x + ε * η x))
      (∫ x : ℝ, variationalDerivH P κ f x * η x) 0 := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hη1 : Differentiable ℝ η := hη.differentiable (by norm_num)
  have hdf_cont : Continuous (deriv f) := continuous_deriv_of_contDiff (hf.of_le one_le_two)
  have hdη_cont : Continuous (deriv η) := continuous_deriv_of_contDiff (hη.of_le one_le_two)
  let F' : ℝ → ℝ → ℝ := fun ε x ↦
    κ * (deriv f x + ε * deriv η x) * deriv η x - (potentialPoly P).eval (f x + ε * η x) * η x
  have hH_eq : ∀ ε, hamiltonianLine P κ (fun x ↦ f x + ε * η x) =
      ∫ x : ℝ, hamPert P κ f η ε x := fun ε ↦ MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall fun x ↦ by
      simp [hamPert, hamiltonianDensity_def, deriv_add_const_mul hf1 hη1 ε x])
  have hF_meas : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable (hamPert P κ f η ε) volume :=
    Filter.Eventually.of_forall fun ε ↦ ((continuous_const.mul ((hdf_cont.add
      (continuous_const.mul hdη_cont)).pow 2)).sub ((superPotentialPoly P).continuous_aeval.comp
        (hf.continuous.add (continuous_const.mul hη.continuous)))).aestronglyMeasurable
  have hF₀_int : Integrable (hamPert P κ f η 0) volume := by
    have h0 : hamPert P κ f η 0 = hamiltonianDensity P κ f :=
      funext fun x ↦ by simp [hamPert, hamiltonianDensity_def]
    rw [h0]; exact hH_int
  have hF'_meas : AEStronglyMeasurable (F' 0) volume :=
    ((by fun_prop : Continuous (fun x ↦ κ * (deriv f x + 0 * deriv η x) * deriv η x)).sub
      (((potentialPoly P).continuous_aeval.comp (by fun_prop)).mul
        hη.continuous)).aestronglyMeasurable
  obtain ⟨hF'0_int, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF₀_int
    hF'_meas hbound hbound_int
    (Filter.Eventually.of_forall fun x ε _ ↦ hasDerivAt_hamPert P κ f η ε x)
  have hpot_int : Integrable (fun x ↦ (potentialPoly P).eval (f x) * η x) volume := by
    have heq : (fun x ↦ (potentialPoly P).eval (f x) * η x) =
        fun x ↦ κ * deriv f x * deriv η x - F' 0 x := funext fun x ↦ by simp [F']
    rw [heq]; exact h_prod_deriv.sub hF'0_int
  have hibp : ∫ x : ℝ, (κ * deriv f x) * deriv η x =
      0 - 0 - ∫ x : ℝ, (κ * iteratedDeriv 2 f x) * η x :=
    MeasureTheory.integral_mul_deriv_eq_deriv_mul (fun x _ ↦ by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using
        (differentiable_deriv_of_contDiff hf x).hasDerivAt.const_mul κ)
      (fun x _ ↦ (hη1 x).hasDerivAt) h_prod_deriv h_second_prod hbot htop
  have hint_eq : ∫ x : ℝ, F' 0 x = ∫ x : ℝ, variationalDerivH P κ f x * η x := by
    have hF'0_eq : F' 0 = fun x ↦ κ * deriv f x * deriv η x - (potentialPoly P).eval (f x) * η x :=
      funext fun x ↦ by simp [F']
    have hneg_eq : -(∫ x : ℝ, κ * iteratedDeriv 2 f x * η x) =
        ∫ x : ℝ, -(κ * iteratedDeriv 2 f x * η x) :=
      (MeasureTheory.integral_neg (fun x ↦ κ * iteratedDeriv 2 f x * η x)).symm
    have h_neg_int : Integrable (fun x ↦ -(κ * iteratedDeriv 2 f x * η x)) volume :=
      h_second_prod.neg
    rw [hF'0_eq, MeasureTheory.integral_sub h_prod_deriv hpot_int, hibp, sub_self, zero_sub,
      hneg_eq, ← MeasureTheory.integral_sub h_neg_int hpot_int]
    exact MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun x ↦ by simp [variationalDerivH_def]; ring)
  simp_rw [← hH_eq, hint_eq] at hderiv; exact hderiv

/-- Spatial derivative of the variational derivative `D_x (δH / δf) = -(P(f) f' + κ f''')`. -/
theorem deriv_variationalDerivH {P : Polynomial ℝ} {κ : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (x : ℝ) :
    deriv (variationalDerivH P κ f) x = -(P.eval (f x) * deriv f x + κ * iteratedDeriv 3 f x) := by
  have hf2 : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f x) x := by
    simpa [iteratedDeriv_succ] using (hf.differentiable_iteratedDeriv 2 (by norm_num) x).hasDerivAt
  have hpot : HasDerivAt (fun y ↦ (potentialPoly P).eval (f y)) (P.eval (f x) * deriv f x) x := by
    have h1 := ((potentialPoly P).hasDerivAt (f x)).comp x
      (hf.differentiable (by norm_num) x).hasDerivAt
    rw [derivative_potentialPoly] at h1; exact h1
  have htot : HasDerivAt (variationalDerivH P κ f)
      (-κ * iteratedDeriv 3 f x - P.eval (f x) * deriv f x) x := (hf2.const_mul (-κ)).sub hpot
  rw [htot.deriv]; ring

/-- Canonical Hamiltonian representation (`u_t = D_x (δH / δu)`) of `IsPgKdVSolution P κ u` with
respect to the Gardner Poisson operator `D_x`. -/
theorem isPgKdVSolution_iff_hamiltonian {P : Polynomial ℝ} {κ : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 3 u) :
    IsPgKdVSolution P κ u ↔
      ∀ x t : ℝ, partialT u x t = deriv (variationalDerivH P κ (fun y ↦ u (y, t))) x := by
  rw [isPgKdVSolution_iff]
  refine ⟨fun ⟨_, hpde⟩ x t ↦ ?_, fun hham ↦ ⟨hu, fun x t ↦ ?_⟩⟩
  · rw [deriv_variationalDerivH (contDiff_sliceX hu t) x]
    have h := hpde x t; simp only [partialX_def, partialXXX_def] at h; linarith
  · have h := hham x t; rw [deriv_variationalDerivH (contDiff_sliceX hu t) x] at h
    simp only [partialX_def, partialXXX_def]; linarith

private def hamTime (P : Polynomial ℝ) (κ : ℝ) (u : ℝ × ℝ → ℝ) (τ x : ℝ) : ℝ :=
  (κ / 2) * (partialX u x τ) ^ 2 - (superPotentialPoly P).eval (u (x, τ))

private lemma hasDerivAt_hamTime {P : Polynomial ℝ} {κ : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (x t : ℝ) :
    HasDerivAt (hamTime P κ u · x)
      (κ * partialX u x t * deriv (fun y ↦ partialT u y t) x -
        (potentialPoly P).eval (u (x, t)) * partialT u x t) t := by
  have hkin : HasDerivAt (fun τ ↦ (κ / 2) * (partialX u x τ) ^ 2)
      (κ * partialX u x t * deriv (fun y ↦ partialT u y t) x) t := by
    convert ((hasDerivAt_partialX_time le_rfl (hu.of_le (by norm_num)) x t).pow 2).const_mul
      (κ / 2) using 1; ring
  have hpot : HasDerivAt (fun τ ↦ (superPotentialPoly P).eval (u (x, τ)))
      ((potentialPoly P).eval (u (x, t)) * partialT u x t) t := by
    have h1 := ((superPotentialPoly P).hasDerivAt (u (x, t))).comp t
      (hasDerivAt_partialT le_rfl (hu.of_le (by norm_num)) x t)
    rw [derivative_superPotentialPoly] at h1; exact h1
  exact hkin.sub hpot

private lemma hasDerivAt_half_sq_variationalDerivH (P : Polynomial ℝ) (κ : ℝ) {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (hsol : IsPgKdVSolution P κ u) (t : ℝ) :
    (∀ x, HasDerivAt
      (fun y ↦ (1 / 2 : ℝ) * variationalDerivH P κ (fun z ↦ u (z, t)) y ^ 2)
      (-(κ * partialXX u x t * partialT u x t) -
        (potentialPoly P).eval (u (x, t)) * partialT u x t) x) ∧
      Continuous (fun x ↦ -(κ * partialXX u x t * partialT u x t) -
        (potentialPoly P).eval (u (x, t)) * partialT u x t) := by
  let g : ℝ → ℝ := variationalDerivH P κ (fun y ↦ u (y, t))
  have hx2 : ContDiff ℝ 2 (fun y ↦ partialXX u y t) := by
    have h4 : ContDiff ℝ 4 (fun y ↦ u (y, t)) := contDiff_sliceX hu t
    simp_rw [partialXX_def, iteratedDeriv_eq_equiv_comp]
    exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 2) ℝ).symm.contDiff.comp
      (h4.iteratedFDeriv_right (by norm_num))
  have hpoly : ContDiff ℝ 2 (fun z : ℝ ↦ (potentialPoly P).eval z) := by
    simpa using (potentialPoly P).contDiff_aeval (𝕜 := ℝ) 2
  have hg_smooth : ContDiff ℝ 2 g :=
    (contDiff_const.mul hx2).sub (hpoly.comp ((contDiff_sliceX hu t).of_le (by norm_num)))
  have hg_ham : ∀ x, g x * deriv g x =
      -(κ * partialXX u x t * partialT u x t) -
        (potentialPoly P).eval (u (x, t)) * partialT u x t := fun x ↦ by
    have hham := (isPgKdVSolution_iff_hamiltonian hsol.1).mp hsol x t
    rw [← hham]; simp only [g, variationalDerivH_def, partialXX_def]; ring
  refine ⟨fun x ↦ ?_, ?_⟩
  · have h1 : HasDerivAt g (deriv g x) x := (hg_smooth.differentiable (by norm_num) x).hasDerivAt
    rw [← hg_ham x]; convert (h1.pow 2).const_mul (1 / 2 : ℝ) using 1; ring
  · simp_rw [← hg_ham]
    exact hg_smooth.continuous.mul (continuous_deriv_of_contDiff (hg_smooth.of_le one_le_two))

private lemma contDiff_hamTime (P : Polynomial ℝ) (κ : ℝ) {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 4 u) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ hamTime P κ u p.1 p.2) := by
  have hpx : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ partialX u p.2 p.1) :=
    (contDiff_partialX 1 hu (by norm_num)).comp (contDiff_snd.prodMk contDiff_fst)
  have hpoly : ContDiff ℝ 1 (fun z : ℝ ↦ (superPotentialPoly P).eval z) := by
    simpa using (superPotentialPoly P).contDiff_aeval (𝕜 := ℝ) 1
  exact (contDiff_const.mul (hpx.pow 2)).sub
    (hpoly.comp ((hu.of_le (by norm_num)).comp (contDiff_snd.prodMk contDiff_fst)))

/-- Conservation of the periodic Hamiltonian `H[u]` along any `C^4` spatially `L`-periodic
solution of `IsPgKdVSolution P κ u`. -/
theorem hasDerivAt_hamiltonianPeriodic_eq_zero {P : Polynomial ℝ} {κ L : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (hper : ∀ τ, Function.Periodic (fun x ↦ u (x, τ)) L)
    (hsol : IsPgKdVSolution P κ u) (a t : ℝ) :
    HasDerivAt (fun τ ↦ hamiltonianPeriodic P κ a L (fun x ↦ u (x, τ))) 0 t := by
  have hu3 : ContDiff ℝ 3 u := hu.of_le (by norm_num)
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hpt_cont := continuous_partialT_slice hu2 t
  have hptx_cont :=
    continuous_deriv_of_contDiff ((contDiff_two_partialT_slice hu3 t).of_le one_le_two)
  have hderiv := hasDerivAt_intervalIntegral_of_contDiff
    (F := hamTime P κ u) (contDiff_hamTime P κ hu) a (a + L) t
  have hint1 : IntervalIntegrable
      (fun x ↦ κ * partialX u x t * deriv (fun y ↦ partialT u y t) x) volume a (a + L) :=
    ((continuous_const.mul (continuous_partialX_slice hu2 t)).mul hptx_cont).intervalIntegrable
      a (a + L)
  have hint2 : IntervalIntegrable
      (fun x ↦ (potentialPoly P).eval (u (x, t)) * partialT u x t) volume a (a + L) :=
    (((potentialPoly P).continuous_aeval.comp (contDiff_sliceX hu t).continuous).mul
      hpt_cont).intervalIntegrable a (a + L)
  have hibp : ∫ x in a..(a + L), (κ * partialX u x t) * deriv (fun y ↦ partialT u y t) x =
      (κ * partialX u (a + L) t) * partialT u (a + L) t -
        (κ * partialX u a t) * partialT u a t -
        ∫ x in a..(a + L), (κ * partialXX u x t) * partialT u x t :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ ↦ (hasDerivAt_partialX_eq_partialXX le_rfl hu2 x t).const_mul κ)
      (fun x _ ↦ ((contDiff_two_partialT_slice hu3 t).differentiable (by norm_num) x).hasDerivAt)
      ((continuous_const.mul (continuous_partialXX_slice hu3 t)).intervalIntegrable a (a + L))
      (hptx_cont.intervalIntegrable a (a + L))
  have hper_bdy : (κ * partialX u (a + L) t) * partialT u (a + L) t -
      (κ * partialX u a t) * partialT u a t = 0 := by
    have hx : partialX u (a + L) t = partialX u a t := by
      simp only [partialX_def]; exact periodic_deriv (hper t) a
    have ht : partialT u (a + L) t = partialT u a t := by
      simp only [partialT_def]; congr 1; ext τ; exact hper τ a
    rw [hx, ht, sub_self]
  have hint_zero : ∫ x in a..(a + L), deriv (fun τ ↦ hamTime P κ u τ x) t = 0 := by
    simp_rw [fun x ↦ (hasDerivAt_hamTime (P := P) (κ := κ) hu x t).deriv]
    have hint3 : IntervalIntegrable (fun x ↦ -(κ * partialXX u x t * partialT u x t))
        volume a (a + L) := (((continuous_const.mul (continuous_partialXX_slice hu3 t)).mul
          hpt_cont).neg).intervalIntegrable a (a + L)
    have hneg_eq : -(∫ x in a..(a + L), κ * partialXX u x t * partialT u x t) =
        ∫ x in a..(a + L), -(κ * partialXX u x t * partialT u x t) :=
      (intervalIntegral.integral_neg (f := fun x ↦ κ * partialXX u x t * partialT u x t)).symm
    rw [intervalIntegral.integral_sub hint1 hint2, hibp, hper_bdy, zero_sub,
      hneg_eq, ← intervalIntegral.integral_sub hint3 hint2]
    obtain ⟨hg_deriv, hg_cont⟩ := hasDerivAt_half_sq_variationalDerivH P κ hu hsol t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hg_deriv x)
      (hg_cont.intervalIntegrable a (a + L))]
    have hu_per : u (a + L, t) = u (a, t) := hper t a
    simp only [variationalDerivH_def, hu_per, periodic_iteratedDeriv (hper t) 2 a, sub_self]
  convert hderiv using 1; · rfl
  · rw [hint_zero]

/-- Conservation of the whole-line Hamiltonian `H[u]` along any `C^4` solution of
`IsPgKdVSolution P κ u` under Leibniz integral bounds and asymptotic decay at `±∞`. -/
theorem hasDerivAt_hamiltonianLine_eq_zero {P : Polynomial ℝ} {κ : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (hsol : IsPgKdVSolution P κ u) {t : ℝ}
    (hH_int : Integrable (hamiltonianDensity P κ (fun x ↦ u (x, t))))
    {s : Set ℝ} (hs : s ∈ 𝓝 t) {bound : ℝ → ℝ}
    (hbound : ∀ᵐ x, ∀ τ ∈ s,
      ‖κ * partialX u x τ * deriv (fun y ↦ partialT u y τ) x -
        (potentialPoly P).eval (u (x, τ)) * partialT u x τ‖ ≤ bound x)
    (hbound_int : Integrable bound)
    (h_prod_deriv : Integrable (fun x ↦ κ * partialX u x t * deriv (fun y ↦ partialT u y t) x))
    (h_second_prod : Integrable (fun x ↦ κ * partialXX u x t * partialT u x t))
    (h_ibp_top : Tendsto (fun x ↦ κ * partialX u x t * partialT u x t) atTop (𝓝 0))
    (h_ibp_bot : Tendsto (fun x ↦ κ * partialX u x t * partialT u x t) atBot (𝓝 0))
    (h_var_top : Tendsto (fun x ↦ variationalDerivH P κ (fun y ↦ u (y, t)) x) atTop (𝓝 0))
    (h_var_bot : Tendsto (fun x ↦ variationalDerivH P κ (fun y ↦ u (y, t)) x) atBot (𝓝 0)) :
    HasDerivAt (fun τ ↦ hamiltonianLine P κ (fun x ↦ u (x, τ))) 0 t := by
  have hu3 : ContDiff ℝ 3 u := hu.of_le (by norm_num)
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  let F' : ℝ → ℝ → ℝ := fun τ x ↦
    κ * partialX u x τ * deriv (fun y ↦ partialT u y τ) x -
      (potentialPoly P).eval (u (x, τ)) * partialT u x τ
  have hF_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (hamTime P κ u τ) volume :=
    Filter.Eventually.of_forall fun τ ↦ ((continuous_const.mul
      ((continuous_partialX_slice hu2 τ).pow 2)).sub ((superPotentialPoly P).continuous_aeval.comp
        (contDiff_sliceX hu τ).continuous)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' t) volume :=
    (((continuous_const.mul (continuous_partialX_slice hu2 t)).mul
      (continuous_deriv_of_contDiff ((contDiff_two_partialT_slice hu3 t).of_le one_le_two))).sub
      (((potentialPoly P).continuous_aeval.comp (contDiff_sliceX hu t).continuous).mul
        (continuous_partialT_slice hu2 t))).aestronglyMeasurable
  obtain ⟨hF't_int, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hH_int
    hF'_meas hbound hbound_int (Filter.Eventually.of_forall fun x τ _ ↦
      hasDerivAt_hamTime (P := P) (κ := κ) hu x τ)
  have hpot_int : Integrable (fun x ↦ (potentialPoly P).eval (u (x, t)) * partialT u x t)
      volume := by
    have heq : (fun x ↦ (potentialPoly P).eval (u (x, t)) * partialT u x t) =
        fun x ↦ κ * partialX u x t * deriv (fun y ↦ partialT u y t) x - F' t x :=
      funext fun x ↦ by simp [F']
    rw [heq]; exact h_prod_deriv.sub hF't_int
  have hibp : ∫ x : ℝ, (κ * partialX u x t) * deriv (fun y ↦ partialT u y t) x =
      0 - 0 - ∫ x : ℝ, (κ * partialXX u x t) * partialT u x t :=
    MeasureTheory.integral_mul_deriv_eq_deriv_mul
      (fun x _ ↦ (hasDerivAt_partialX_eq_partialXX le_rfl hu2 x t).const_mul κ)
      (fun x _ ↦ ((contDiff_two_partialT_slice hu3 t).differentiable (by norm_num) x).hasDerivAt)
      h_prod_deriv h_second_prod h_ibp_bot h_ibp_top
  have hint_zero : ∫ x : ℝ, F' t x = 0 := by
    have hF't_eq : F' t = fun x ↦ κ * partialX u x t * deriv (fun y ↦ partialT u y t) x -
        (potentialPoly P).eval (u (x, t)) * partialT u x t := rfl
    have hneg_eq : -(∫ x : ℝ, κ * partialXX u x t * partialT u x t) =
        ∫ x : ℝ, -(κ * partialXX u x t * partialT u x t) :=
      (MeasureTheory.integral_neg (fun x ↦ κ * partialXX u x t * partialT u x t)).symm
    have h_neg_int : Integrable (fun x ↦ -(κ * partialXX u x t * partialT u x t)) volume :=
      h_second_prod.neg
    rw [hF't_eq, MeasureTheory.integral_sub h_prod_deriv hpot_int, hibp, sub_self, zero_sub,
      hneg_eq, ← MeasureTheory.integral_sub h_neg_int hpot_int]
    obtain ⟨hg_deriv, _⟩ := hasDerivAt_half_sq_variationalDerivH P κ hu hsol t
    rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto hg_deriv (h_neg_int.sub hpot_int)
      (by simpa using tendsto_const_nhds.mul (h_var_bot.pow 2))
      (by simpa using tendsto_const_nhds.mul (h_var_top.pow 2)), sub_self]
  convert hderiv using 1; · rfl
  · rw [hint_zero]

end HamiltonianStructure

end Papers.arxiv_2609_12006
