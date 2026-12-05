module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Carlos del Valle, Paul Bergold,
   Karolina Kropielnicka, "Time-Dependent Logarithmic Perturbation Theory for Quantum Dynamics:
   Formulation and Applications", arXiv:2604.14812 (v2), https://arxiv.org/abs/2604.14812, DOI:
   https://doi.org/10.1088/1751-8121/ae8c92. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_14812.HydrogenFirstOrder

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Hydrogen Higher-Order Hierarchy, General Radial Potentials, and Selection Rules

This module formalizes the second-order hydrogen equations, higher-order parity/degree
factorization, generalization to arbitrary radial potentials, and dipolar selection-rule closure
of del Valle, Bergold, and Kropielnicka (`arXiv:2604.14812v2`, `TDLPT-revised_v2.tex`,
Section 4.2.2, lines 1042--1110, and Figure 3 `fig:selection_rules`):

* General radial angular-momentum operator `radialAngularOp` and parity-and-degree ansatz
  `radialPhaseAnsatz` (`eq:structure`, line 1070), encoding the spectroscopic levels
  `s, p, d, f, g, ...` (`ℓ = 2k + σ`, with `Φ_{0,0} := Φ₀`).
* `gaugeOp_radialPhaseAnsatz`: exact action of the axisymmetric gauge operator on
  `radialPhaseAnsatz` for any radial potential `V_rad` and positive ground state
  `ψ₀_rad r = exp (-φ₀_rad r)`, together with hydrogen specializations
  `hydrogen_gaugeOp_radialPhaseAnsatz` and `hydrogen_gaugeOp_radialPhaseAnsatz_psi0`.
* Second-order hydrogen ansatz `Phi2OfSAndD`, pseudopotential decomposition
  `gradDot_Phi1OfPhi11_hybrid`, and equivalence `hydrogen_secondOrder_reduction_iff`
  reducing `i ∂_t Φ₂ = ℒ̂ Φ₂ - (1 / 2) ∇Φ₁ · ∇Φ₁` to `eq:s` and `eq:d`.
* Selection-rule closure `gradDot_radialPhaseAnsatz_closed`,
  `gradDot_monomial_selection_rule` (`Δℓ = ±1`), and `pseudopotential_radialPhaseAnsatz_closed`.
-/

public section

namespace Papers.arxiv_2604_14812

open MeasureTheory Filter Set
open scoped BigOperators Topology

section GeneralRadialPotentialHierarchy

/-- Radial angular-momentum operator
`-(1 / 2) ∂_r^2 v(r) + (V_rad r - E₀ + ℓ * (ℓ + 1) / (2 * r^2)) * v(r)`
governing the `ℓ`-th angular-momentum component (`TDLPT-revised_v2.tex`, lines 1091 and 1107). -/
noncomputable def radialAngularOp (V_rad : ℝ → ℝ) (E₀ : ℝ) (ℓ : ℕ)
    (v : ℝ → ℂ) (r : ℝ) : ℂ :=
  -(1 / 2 : ℂ) * deriv (deriv v) r +
    ((V_rad r - E₀ + (ℓ : ℝ) * ((ℓ : ℝ) + 1) / (2 * r ^ 2) : ℝ) : ℂ) * v r

theorem radialAngularOp_def (V_rad : ℝ → ℝ) (E₀ : ℝ) (ℓ : ℕ) :
    radialAngularOp V_rad E₀ ℓ = fun (v : ℝ → ℂ) (r : ℝ) ↦
      -(1 / 2 : ℂ) * deriv (deriv v) r +
        ((V_rad r - E₀ + (ℓ : ℝ) * ((ℓ : ℝ) + 1) / (2 * r ^ 2) : ℝ) : ℂ) * v r :=
  (rfl)

@[simp]
theorem radialAngularOp_apply (V_rad : ℝ → ℝ) (E₀ : ℝ) (ℓ : ℕ)
    (v : ℝ → ℂ) (r : ℝ) :
    radialAngularOp V_rad E₀ ℓ v r =
      -(1 / 2 : ℂ) * deriv (deriv v) r +
        ((V_rad r - E₀ + (ℓ : ℝ) * ((ℓ : ℝ) + 1) / (2 * r ^ 2) : ℝ) : ℂ) * v r :=
  (rfl)

/-- Hydrogen radial operator at angular momentum `ℓ` (`TDLPT-revised_v2.tex`, line 1091). -/
noncomputable def hydrogenRadialOp (ℓ : ℕ) (v : ℝ → ℂ) (r : ℝ) : ℂ :=
  radialAngularOp (fun r' ↦ -1 / r') (-1 / 2) ℓ v r

theorem hydrogenRadialOp_def (ℓ : ℕ) :
    hydrogenRadialOp ℓ = radialAngularOp (fun r' ↦ -1 / r') (-1 / 2) ℓ :=
  (rfl)

@[simp]
theorem hydrogenRadialOp_apply (ℓ : ℕ) (v : ℝ → ℂ) (r : ℝ) :
    hydrogenRadialOp ℓ v r =
      -(1 / 2 : ℂ) * deriv (deriv v) r +
        ((-1 / r + (ℓ : ℝ) * ((ℓ : ℝ) + 1) / (2 * r ^ 2) + 1 / 2 : ℝ) : ℂ) * v r := by
  simp only [hydrogenRadialOp_def, radialAngularOp_apply]
  congr 2
  push_cast
  ring

theorem hydrogenRadialOp_one_eq : hydrogenRadialOp 1 = hydrogenRadialOp1 := by
  ext v r
  simp only [hydrogenRadialOp_apply, hydrogenRadialOp1_apply]
  congr 2
  push_cast
  ring

/-- Parity-and-degree ansatz for higher-order corrections (`eq:structure`, line 1070),
generalized to any radial ground state `ψ₀_rad`. -/
noncomputable def radialPhaseAnsatz (ψ₀_rad : ℝ → ℝ) (n σ : ℕ)
    (u : ℕ → ℝ → ℝ → ℂ) (r z t : ℝ) : ℂ :=
  ((z : ℂ) ^ σ / ((r : ℂ) ^ (σ + 1) * (ψ₀_rad r : ℂ))) *
    ∑ k ∈ Finset.range (n + 1), ((z / r : ℝ) : ℂ) ^ (2 * k) * u (2 * k + σ) r t

theorem radialPhaseAnsatz_def (ψ₀_rad : ℝ → ℝ) (n σ : ℕ) :
    radialPhaseAnsatz ψ₀_rad n σ = fun (u : ℕ → ℝ → ℝ → ℂ) (r z t : ℝ) ↦
      ((z : ℂ) ^ σ / ((r : ℂ) ^ (σ + 1) * (ψ₀_rad r : ℂ))) *
        ∑ k ∈ Finset.range (n + 1), ((z / r : ℝ) : ℂ) ^ (2 * k) * u (2 * k + σ) r t :=
  (rfl)

@[simp]
theorem radialPhaseAnsatz_apply (ψ₀_rad : ℝ → ℝ) (n σ : ℕ)
    (u : ℕ → ℝ → ℝ → ℂ) (r z t : ℝ) :
    radialPhaseAnsatz ψ₀_rad n σ u r z t =
      ((z : ℂ) ^ σ / ((r : ℂ) ^ (σ + 1) * (ψ₀_rad r : ℂ))) *
        ∑ k ∈ Finset.range (n + 1), ((z / r : ℝ) : ℂ) ^ (2 * k) * u (2 * k + σ) r t :=
  (rfl)

/-- Monomial expansion of `radialPhaseAnsatz` away from `r = 0`. -/
theorem radialPhaseAnsatz_eq_sum (ψ₀_rad : ℝ → ℝ) (n σ : ℕ)
    (u : ℕ → ℝ → ℝ → ℂ) {r : ℝ} (hr : r ≠ 0) (z t : ℝ) :
    radialPhaseAnsatz ψ₀_rad n σ u r z t =
      ∑ k ∈ Finset.range (n + 1),
        ((z : ℂ) ^ (2 * k + σ) / ((r : ℂ) ^ (2 * k + σ + 1) * (ψ₀_rad r : ℂ))) *
          u (2 * k + σ) r t := by
  rw [radialPhaseAnsatz_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  push_cast
  rw [div_pow, pow_add, show 2 * k + σ + 1 = (σ + 1) + 2 * k by omega, pow_add]
  field_simp [hrc]
  ring

private lemma differentiableAt_of_contDiffAt_two {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {r : ℝ} (hf : ContDiffAt ℝ 2 f r) :
    ∀ᶠ r' in nhds r, DifferentiableAt ℝ f r' :=
  (hf.eventually (by decide)).mono fun _ hr' ↦ hr'.differentiableAt (by decide)

private lemma differentiableAt_deriv_of_contDiffAt_two {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {r : ℝ} (hf : ContDiffAt ℝ 2 f r) :
    DifferentiableAt ℝ (deriv f) r := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) r :=
    (hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hfun : deriv f = fun s ↦ fderiv ℝ f s 1 := by
    funext s; exact fderiv_apply_one_eq_deriv.symm
  rw [hfun]
  exact hfd.clm_apply (differentiableAt_const 1)

private lemma riccati_of_radial_schrodinger {V_rad φ₀_rad ψ₀_rad : ℝ → ℝ} {E₀ r : ℝ}
    (hr : 0 < r) (hφ₀ : ContDiffAt ℝ 2 φ₀_rad r)
    (hψ₀_eq : ∀ r', 0 < r' → ψ₀_rad r' = Real.exp (-φ₀_rad r'))
    (hschr : -(1 / 2 : ℝ) * (deriv (deriv ψ₀_rad) r + (2 / r) * deriv ψ₀_rad r) +
      V_rad r * ψ₀_rad r = E₀ * ψ₀_rad r) :
    -(1 / 2 : ℝ) * deriv (deriv φ₀_rad) r + (1 / 2 : ℝ) * deriv φ₀_rad r ^ 2 -
      deriv φ₀_rad r / r = V_rad r - E₀ := by
  have hpos : ∀ᶠ r' in nhds r, 0 < r' := eventually_gt_nhds hr
  have hφ₀_ev := differentiableAt_of_contDiffAt_two hφ₀
  have hψ₀_ev : ψ₀_rad =ᶠ[nhds r] fun r' ↦ Real.exp (-φ₀_rad r') :=
    hpos.mono fun r' hr' ↦ hψ₀_eq r' hr'
  have hd_ev : deriv ψ₀_rad =ᶠ[nhds r]
      fun r' ↦ -deriv φ₀_rad r' * Real.exp (-φ₀_rad r') := by
    filter_upwards [eventually_eventually_nhds.mpr hψ₀_ev, hφ₀_ev] with r' hψr' hφr'
    have hψr'' : ψ₀_rad =ᶠ[nhds r'] fun s ↦ Real.exp (-φ₀_rad s) := hψr'
    rw [hψr''.deriv_eq]
    exact (hφr'.hasDerivAt.fun_neg.exp.congr_deriv (by ring)).deriv
  have hd1 : deriv ψ₀_rad r = -deriv φ₀_rad r * Real.exp (-φ₀_rad r) := hd_ev.self_of_nhds
  have hd2_ev : HasDerivAt (fun r' ↦ -deriv φ₀_rad r' * Real.exp (-φ₀_rad r'))
      ((-deriv (deriv φ₀_rad) r + deriv φ₀_rad r ^ 2) * Real.exp (-φ₀_rad r)) r := by
    have h1 := (differentiableAt_deriv_of_contDiffAt_two hφ₀).hasDerivAt.fun_neg
    exact (h1.mul hφ₀_ev.self_of_nhds.hasDerivAt.fun_neg.exp).congr_deriv (by ring)
  have hd2 : deriv (deriv ψ₀_rad) r =
      (-deriv (deriv φ₀_rad) r + deriv φ₀_rad r ^ 2) * Real.exp (-φ₀_rad r) := by
    rw [hd_ev.deriv_eq, hd2_ev.deriv]
  rw [hd1, hd2, hψ₀_eq r hr] at hschr
  field_simp [hr.ne'] at hschr ⊢
  linarith

/-- Link between the 3D radial Schrödinger equation `H₀ ψ₀ = E₀ ψ₀` and the 1D radial
eigenvalue equation `-(1 / 2) (ψ₀'' + (2 / r) ψ₀') + V_rad ψ₀ = E₀ ψ₀`. -/
theorem schrodingerOp_radial_eq {V_rad ψ₀_rad : ℝ → ℝ} {E₀ r φ z : ℝ}
    (hr : 0 < r) (hz : |z| < r) (hψ₀ : ContDiffAt ℝ 2 ψ₀_rad r)
    (h3d : schrodingerOp (fun y ↦ V_rad ‖y‖) (fun y ↦ (ψ₀_rad ‖y‖ : ℂ))
      (hybridToCart r φ z) = (E₀ : ℂ) * (ψ₀_rad r : ℂ)) :
    -(1 / 2 : ℝ) * (deriv (deriv ψ₀_rad) r + (2 / r) * deriv ψ₀_rad r) +
      V_rad r * ψ₀_rad r = E₀ * ψ₀_rad r := by
  let x := hybridToCart r φ z
  have hnx : ‖x‖ = r := norm_hybridToCart hz.le
  have hx0 : x ≠ 0 := by rw [ne_eq, ← norm_eq_zero, hnx]; exact hr.ne'
  have hnorm : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x :=
    contDiffAt_norm ℝ hx0
  have hf_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ (ψ₀_rad ‖y‖ : ℂ)) x := by
    have hψ' : ContDiffAt ℝ 2 ψ₀_rad ‖x‖ := by rwa [hnx]
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp x (hψ'.comp x hnorm)
  have hU : ∀ r' φ' z', 0 < r' → |z'| < r' →
      ((ψ₀_rad ‖hybridToCart r' φ' z'‖ : ℝ) : ℂ) = (ψ₀_rad r' : ℂ) := fun _ _ _ _ hz' ↦ by
    rw [norm_hybridToCart hz'.le]
  have hlap := laplacian_hybrid_axisymmetric hr hz hf_cd hU
  have hd1 : (fun r' ↦ deriv (fun s ↦ (ψ₀_rad s : ℂ)) r') =ᶠ[nhds r]
      fun r' ↦ ((deriv ψ₀_rad r' : ℝ) : ℂ) :=
    (differentiableAt_of_contDiffAt_two hψ₀).mono fun _ hr' ↦ hr'.hasDerivAt.ofReal_comp.deriv
  have hd2 : deriv (fun r' ↦ deriv (fun s ↦ (ψ₀_rad s : ℂ)) r') r =
      ((deriv (deriv ψ₀_rad) r : ℝ) : ℂ) := by
    rw [hd1.deriv_eq]
    exact (differentiableAt_deriv_of_contDiffAt_two hψ₀).hasDerivAt.ofReal_comp.deriv
  have hd1_r : deriv (fun r' ↦ (ψ₀_rad r' : ℂ)) r = ((deriv ψ₀_rad r : ℝ) : ℂ) :=
    hd1.self_of_nhds
  have hdz : deriv (fun r' ↦ deriv (fun _ : ℝ ↦ (ψ₀_rad r' : ℂ)) z) r = 0 := by simp [deriv_const]
  have hdzz : deriv (fun z' ↦ deriv (fun _ : ℝ ↦ (ψ₀_rad r : ℂ)) z') z = 0 := by
    simp [deriv_const]
  rw [schrodingerOp_def, hlap, hd2, hd1_r, hdz, hdzz, hnx] at h3d
  have h3d' : ((-(1 / 2 : ℝ) * (deriv (deriv ψ₀_rad) r + (2 / r) * deriv ψ₀_rad r) +
      V_rad r * ψ₀_rad r : ℝ) : ℂ) = ((E₀ * ψ₀_rad r : ℝ) : ℂ) := by
    push_cast
    simpa using h3d
  exact Complex.ofReal_inj.mp h3d'

private lemma radialGaugeOp_hybrid_axisymmetric {φ₀_rad : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} {U : ℝ → ℝ → ℂ} {r φ z : ℝ}
    (hr : 0 < r) (hz : |z| < r) (hφ₀ : DifferentiableAt ℝ φ₀_rad r)
    (hf : ContDiffAt ℝ 2 f (hybridToCart r φ z))
    (hU : ∀ r' φ' z', 0 < r' → |z'| < r' → f (hybridToCart r' φ' z') = U r' z') :
    gaugeOp (fun y ↦ φ₀_rad ‖y‖) f (hybridToCart r φ z) =
      -(1 / 2 : ℂ) *
          (deriv (fun r' ↦ deriv (fun s ↦ U s z) r') r +
            (2 / r : ℂ) * deriv (fun r' ↦ U r' z) r +
            (2 * z / r : ℂ) * deriv (fun r' ↦ deriv (fun z' ↦ U r' z') z) r +
            deriv (fun z' ↦ deriv (fun s ↦ U r s) z') z) +
        ((deriv φ₀_rad r : ℝ) : ℂ) *
          (deriv (fun r' ↦ U r' z) r + (z / r : ℂ) * deriv (fun z' ↦ U r z') z) := by
  let x := hybridToCart r φ z
  have hnx : ‖x‖ = r := norm_hybridToCart hz.le
  have hx0 : x ≠ 0 := by rw [ne_eq, ← norm_eq_zero, hnx]; exact hr.ne'
  have hnorm : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x :=
    (contDiffAt_norm (n := 2) ℝ hx0).differentiableAt (by decide)
  have hφ₀_c : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (φ₀_rad ‖y‖ : ℂ)) x := by
    have h1 : DifferentiableAt ℝ φ₀_rad ‖x‖ := by rwa [hnx]
    exact Complex.ofRealCLM.differentiableAt.comp x (h1.comp x hnorm)
  have hφ_eq : ∀ r' φ' z', 0 < r' → |z'| < r' →
      ((φ₀_rad ‖hybridToCart r' φ' z'‖ : ℝ) : ℂ) = (φ₀_rad r' : ℂ) := fun _ _ _ _ hz' ↦ by
    rw [norm_hybridToCart hz'.le]
  have hgd : gradDot (fun y ↦ (φ₀_rad ‖y‖ : ℂ)) f (hybridToCart r φ z) =
      ((deriv φ₀_rad r : ℝ) : ℂ) * deriv (fun r' ↦ U r' z) r +
        (z / r : ℂ) * (((deriv φ₀_rad r : ℝ) : ℂ) * deriv (fun z' ↦ U r z') z) := by
    rw [gradDot_hybrid_axisymmetric hr hz hφ₀_c (hf.differentiableAt (by decide)) hφ_eq hU,
      hφ₀.hasDerivAt.ofReal_comp.deriv, deriv_const z _]
    ring
  rw [gaugeOp_def, laplacian_hybrid_axisymmetric hr hz hf hU, hgd]
  ring

private lemma contDiffAt_partialDir_of_contDiffAt_two {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : ContDiffAt ℝ 2 f x) (i : Fin 3) :
    DifferentiableAt ℝ (partialDir i f) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hfun : partialDir i f = fun y ↦ fderiv ℝ f y (stdBasis i) := by
    funext y; exact partialDir_def i f y
  rw [hfun]
  exact hfd.clm_apply (differentiableAt_const (stdBasis i))

private lemma gaugeOp_sum {ι : Type*} (s : Finset ι) (φ₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (F : ι → EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3))
    (hF : ∀ k ∈ s, ContDiffAt ℝ 2 (F k) x) :
    gaugeOp φ₀ (fun y ↦ ∑ k ∈ s, F k y) x = ∑ k ∈ s, gaugeOp φ₀ (F k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have ha2 : ContDiffAt ℝ 2 (F a) x := hF a (Finset.mem_insert_self a s)
      have hs2 : ∀ k ∈ s, ContDiffAt ℝ 2 (F k) x :=
        fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)
      have hsum2 : ContDiffAt ℝ 2 (fun y ↦ ∑ k ∈ s, F k y) x := ContDiffAt.sum hs2
      have ha_ev : ∀ᶠ y in nhds x, DifferentiableAt ℝ (F a) y :=
        (ha2.eventually (by decide)).mono fun _ hy ↦ hy.differentiableAt (by decide)
      have hs_ev : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ ∑ k ∈ s, F k z) y :=
        (hsum2.eventually (by decide)).mono fun _ hy ↦ hy.differentiableAt (by decide)
      have hsum_eq : (fun y ↦ ∑ k ∈ insert a s, F k y) = fun y ↦ F a y + ∑ k ∈ s, F k y := by
        funext y; exact Finset.sum_insert ha
      rw [hsum_eq, gaugeOp_add φ₀ ha_ev hs_ev (contDiffAt_partialDir_of_contDiffAt_two ha2)
        (contDiffAt_partialDir_of_contDiffAt_two hsum2), ih hs2, Finset.sum_insert ha]

private lemma contDiffAt_radialTerm_cart {φ₀_rad ψ₀_rad : ℝ → ℝ} {ℓ : ℕ} {v : ℝ → ℂ}
    {r φ z : ℝ} (hr : 0 < r) (hz : |z| < r) (hφ₀ : ContDiffAt ℝ 2 φ₀_rad r)
    (hψ₀_eq : ∀ r', 0 < r' → ψ₀_rad r' = Real.exp (-φ₀_rad r'))
    (hv : ContDiffAt ℝ 2 v r) :
    ContDiffAt ℝ 2
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        ((y 2 : ℂ) ^ ℓ / ((‖y‖ : ℂ) ^ (ℓ + 1) * (ψ₀_rad ‖y‖ : ℂ))) * v ‖y‖)
      (hybridToCart r φ z) := by
  let x := hybridToCart r φ z
  have hnx : ‖x‖ = r := norm_hybridToCart hz.le
  have hx0 : x ≠ 0 := by rw [ne_eq, ← norm_eq_zero, hnx]; exact hr.ne'
  have hnorm : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x :=
    contDiffAt_norm ℝ hx0
  have hz_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 2 : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt
  have hnorm_c : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ (‖y‖ : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hnorm
  have hψ_rad : ContDiffAt ℝ 2 ψ₀_rad r :=
    hφ₀.neg.exp.congr_of_eventuallyEq
      ((eventually_gt_nhds hr).mono fun r' hr' ↦ hψ₀_eq r' hr')
  have hψ_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ (ψ₀_rad ‖y‖ : ℂ)) x := by
    have hψ' : ContDiffAt ℝ 2 ψ₀_rad ‖x‖ := by rwa [hnx]
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp x (hψ'.comp x hnorm)
  have hv_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ v ‖y‖) x := by
    have hv' : ContDiffAt ℝ 2 v ‖x‖ := by rwa [hnx]
    exact hv'.comp x hnorm
  have hden_ne : (‖x‖ : ℂ) ^ (ℓ + 1) * (ψ₀_rad ‖x‖ : ℂ) ≠ 0 := by
    rw [hnx, hψ₀_eq r hr]
    exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne'))
      (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
  simp_rw [div_eq_mul_inv]
  exact ((hz_cd.pow ℓ).mul (((hnorm_c.pow (ℓ + 1)).mul hψ_cd).inv hden_ne)).mul hv_cd

private lemma radialKernel_derivs {φ₀_rad ψ₀_rad : ℝ → ℝ} {ℓ : ℕ} {r : ℝ} (hr : 0 < r)
    (hφ₀ : ContDiffAt ℝ 2 φ₀_rad r)
    (hψ₀_eq : ∀ r', 0 < r' → ψ₀_rad r' = Real.exp (-φ₀_rad r')) :
    let g : ℝ → ℂ := fun r' ↦ ((r' : ℂ) ^ (ℓ + 1) * (ψ₀_rad r' : ℂ))⁻¹
    let A : ℝ → ℂ := fun r' ↦ ((deriv φ₀_rad r' : ℝ) : ℂ) - ((ℓ + 1 : ℕ) : ℂ) / (r' : ℂ)
    ContDiffAt ℝ 2 g r ∧
      (deriv g =ᶠ[nhds r] fun r' ↦ g r' * A r') ∧
      deriv (deriv g) r =
        g r * (A r ^ 2 + ((deriv (deriv φ₀_rad) r : ℝ) : ℂ) +
          ((ℓ + 1 : ℕ) : ℂ) / (r : ℂ) ^ 2) := by
  intro g A
  have hpos : ∀ᶠ r' in nhds r, 0 < r' := eventually_gt_nhds hr
  have hφ₀_ev := differentiableAt_of_contDiffAt_two hφ₀
  have hψ_rad : ContDiffAt ℝ 2 ψ₀_rad r :=
    hφ₀.neg.exp.congr_of_eventuallyEq (hpos.mono fun r' hr' ↦ hψ₀_eq r' hr')
  have hg_cd : ContDiffAt ℝ 2 g r := by
    have hpow : ContDiffAt ℝ 2 (fun r' : ℝ ↦ (r' : ℂ) ^ (ℓ + 1)) r :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp r contDiffAt_id).pow (ℓ + 1)
    have hψc : ContDiffAt ℝ 2 (fun r' : ℝ ↦ (ψ₀_rad r' : ℂ)) r :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp r hψ_rad
    have hne : (r : ℂ) ^ (ℓ + 1) * (ψ₀_rad r : ℂ) ≠ 0 := by
      rw [hψ₀_eq r hr]
      exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne'))
        (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
    exact (hpow.mul hψc).inv hne
  have hg_has : ∀ r' : ℝ, 0 < r' → DifferentiableAt ℝ φ₀_rad r' →
      HasDerivAt g (g r' * A r') r' := by
    intro r' hr' hφ'
    have hrc : (r' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr'.ne'
    have hgeq : g =ᶠ[nhds r'] fun s ↦ ((s : ℂ) ^ (ℓ + 1))⁻¹ * Complex.exp (φ₀_rad s : ℂ) := by
      filter_upwards [eventually_gt_nhds hr'] with s hs
      dsimp only [g]
      rw [hψ₀_eq s hs, mul_inv, Complex.ofReal_exp, Complex.ofReal_neg, Complex.exp_neg, inv_inv]
    have hs_pow0 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (ℓ + 1))
        (((ℓ + 1 : ℕ) : ℂ) * (r' : ℂ) ^ ℓ) r' := by
      simpa using (hasDerivAt_pow (ℓ + 1) (r' : ℂ)).comp_ofReal
    have hs_exp : HasDerivAt (fun s : ℝ ↦ Complex.exp (φ₀_rad s : ℂ))
        (Complex.exp (φ₀_rad r' : ℂ) * ((deriv φ₀_rad r' : ℝ) : ℂ)) r' :=
      (Complex.hasDerivAt_exp (φ₀_rad r' : ℂ)).comp r' hφ'.hasDerivAt.ofReal_comp
    refine (((hs_pow0.fun_inv (pow_ne_zero _ hrc)).fun_mul hs_exp).congr_of_eventuallyEq
      hgeq).congr_deriv ?_
    dsimp only [g, A]
    rw [hψ₀_eq r' hr', Complex.ofReal_exp, Complex.ofReal_neg, Complex.exp_neg]
    field_simp [hrc, Complex.exp_ne_zero _]
    ring
  have hdev : deriv g =ᶠ[nhds r] fun r' ↦ g r' * A r' := by
    filter_upwards [hpos, hφ₀_ev] with r' hr' hφ'
    exact (hg_has r' hr' hφ').deriv
  have hg1 : HasDerivAt g (g r * A r) r := hg_has r hr hφ₀_ev.self_of_nhds
  have hA1 : HasDerivAt A
      (((deriv (deriv φ₀_rad) r : ℝ) : ℂ) + ((ℓ + 1 : ℕ) : ℂ) / (r : ℂ) ^ 2) r := by
    have hd1 : HasDerivAt (fun r' ↦ ((deriv φ₀_rad r' : ℝ) : ℂ))
        ((deriv (deriv φ₀_rad) r : ℝ) : ℂ) r :=
      (differentiableAt_deriv_of_contDiffAt_two hφ₀).hasDerivAt.ofReal_comp
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hinv : HasDerivAt (fun r' : ℝ ↦ ((ℓ + 1 : ℕ) : ℂ) / (r' : ℂ))
        (-((ℓ + 1 : ℕ) : ℂ) / (r : ℂ) ^ 2) r := by
      have hid : HasDerivAt (fun r' : ℝ ↦ (r' : ℂ)) 1 r := by
        simpa using (hasDerivAt_id r).ofReal_comp
      simp_rw [div_eq_mul_inv]
      exact ((hid.inv hrc).const_mul _).congr_deriv (by ring)
    exact (hd1.sub hinv).congr_deriv (by ring)
  have hdd : deriv (deriv g) r =
      g r * (A r ^ 2 + ((deriv (deriv φ₀_rad) r : ℝ) : ℂ) +
        ((ℓ + 1 : ℕ) : ℂ) / (r : ℂ) ^ 2) := by
    rw [hdev.deriv_eq, (hg1.fun_mul hA1).deriv]
    ring
  exact ⟨hg_cd, hdev, hdd⟩

private lemma gaugeOp_radialMonomial {V_rad φ₀_rad ψ₀_rad : ℝ → ℝ} {E₀ : ℝ}
    {ℓ : ℕ} {v : ℝ → ℂ} {r φ z : ℝ} (hr : 0 < r) (hz : |z| < r)
    (hφ₀ : ContDiffAt ℝ 2 φ₀_rad r)
    (hψ₀_eq : ∀ r', 0 < r' → ψ₀_rad r' = Real.exp (-φ₀_rad r'))
    (hschr : -(1 / 2 : ℝ) * (deriv (deriv ψ₀_rad) r + (2 / r) * deriv ψ₀_rad r) +
      V_rad r * ψ₀_rad r = E₀ * ψ₀_rad r)
    (hv : ContDiffAt ℝ 2 v r) :
    gaugeOp (fun y ↦ φ₀_rad ‖y‖)
        (fun y : EuclideanSpace ℝ (Fin 3) ↦
          ((y 2 : ℂ) ^ ℓ / ((‖y‖ : ℂ) ^ (ℓ + 1) * (ψ₀_rad ‖y‖ : ℂ))) * v ‖y‖)
        (hybridToCart r φ z) =
      ((z : ℂ) ^ ℓ / ((r : ℂ) ^ (ℓ + 1) * (ψ₀_rad r : ℂ))) *
          radialAngularOp V_rad E₀ ℓ v r -
        (if 2 ≤ ℓ then
          ((z : ℂ) ^ (ℓ - 2) / ((r : ℂ) ^ (ℓ + 1) * (ψ₀_rad r : ℂ))) *
            ((((ℓ : ℝ) * ((ℓ : ℝ) - 1) / 2 : ℝ) : ℂ) * v r)
        else 0) := by
  let g : ℝ → ℂ := fun r' ↦ ((r' : ℂ) ^ (ℓ + 1) * (ψ₀_rad r' : ℂ))⁻¹
  let A : ℝ → ℂ := fun r' ↦ ((deriv φ₀_rad r' : ℝ) : ℂ) - ((ℓ + 1 : ℕ) : ℂ) / (r' : ℂ)
  let w : ℝ → ℂ := fun r' ↦ g r' * v r'
  let U : ℝ → ℝ → ℂ := fun r' z' ↦ (z' : ℂ) ^ ℓ * w r'
  have hcd := contDiffAt_radialTerm_cart (φ := φ) (ℓ := ℓ) hr hz hφ₀ hψ₀_eq hv
  have hU : ∀ r' φ' z', 0 < r' → |z'| < r' →
      ((hybridToCart r' φ' z' 2 : ℂ) ^ ℓ /
          ((‖hybridToCart r' φ' z'‖ : ℂ) ^ (ℓ + 1) * (ψ₀_rad ‖hybridToCart r' φ' z'‖ : ℂ))) *
        v ‖hybridToCart r' φ' z'‖ = U r' z' := by
    intro r' φ' z' _ hz'
    rw [norm_hybridToCart hz'.le, hybridToCart_apply_two]
    dsimp only [U, w, g]; ring
  rw [radialGaugeOp_hybrid_axisymmetric hr hz (hφ₀.differentiableAt (by decide)) hcd hU]
  obtain ⟨hg_cd, hg_ev, hg_dd⟩ := radialKernel_derivs (ℓ := ℓ) hr hφ₀ hψ₀_eq
  have hv_ev := differentiableAt_of_contDiffAt_two hv
  have hg_diff_ev := differentiableAt_of_contDiffAt_two hg_cd
  have hw_ev : deriv w =ᶠ[nhds r] fun r' ↦ (g r' * A r') * v r' + g r' * deriv v r' := by
    filter_upwards [hg_ev, hg_diff_ev, hv_ev] with r' hgr' hgd hvd
    dsimp only [w]
    rw [(hgd.hasDerivAt.fun_mul hvd.hasDerivAt).deriv, hgr']
  have hw1 : deriv w r = (g r * A r) * v r + g r * deriv v r := hw_ev.self_of_nhds
  have hw2 : deriv (deriv w) r =
      g r * (A r ^ 2 + ((deriv (deriv φ₀_rad) r : ℝ) : ℂ) +
        ((ℓ + 1 : ℕ) : ℂ) / (r : ℂ) ^ 2) * v r +
        2 * (g r * A r) * deriv v r + g r * deriv (deriv v) r := by
    rw [hw_ev.deriv_eq]
    have hd_ga : HasDerivAt (fun r' ↦ g r' * A r')
        (g r * (A r ^ 2 + ((deriv (deriv φ₀_rad) r : ℝ) : ℂ) +
          ((ℓ + 1 : ℕ) : ℂ) / (r : ℂ) ^ 2)) r := by
      have hd2 := (differentiableAt_deriv_of_contDiffAt_two hg_cd).hasDerivAt.congr_of_eventuallyEq
        hg_ev.symm
      rwa [hg_dd] at hd2
    have hg_der : HasDerivAt g (g r * A r) r :=
      hg_diff_ev.self_of_nhds.hasDerivAt.congr_deriv hg_ev.self_of_nhds
    have hprod1 := hd_ga.fun_mul hv_ev.self_of_nhds.hasDerivAt
    have hprod2 := hg_der.fun_mul (differentiableAt_deriv_of_contDiffAt_two hv).hasDerivAt
    rw [(hprod1.fun_add hprod2).deriv]
    ring
  have hUr : deriv (fun r' ↦ U r' z) r = (z : ℂ) ^ ℓ * deriv w r :=
    deriv_const_mul_field ((z : ℂ) ^ ℓ)
  have hUrr : deriv (fun r' ↦ deriv (fun s ↦ U s z) r') r =
      (z : ℂ) ^ ℓ * deriv (deriv w) r := by
    have hev : (fun r' ↦ deriv (fun s ↦ U s z) r') = fun r' ↦ (z : ℂ) ^ ℓ * deriv w r' := by
      funext r'; exact deriv_const_mul_field ((z : ℂ) ^ ℓ)
    rw [hev]; exact deriv_const_mul_field ((z : ℂ) ^ ℓ)
  have hzp_deriv : ∀ z' : ℝ,
      HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ ℓ) ((ℓ : ℂ) * (z' : ℂ) ^ (ℓ - 1)) z' := fun z' ↦ by
    simpa using (hasDerivAt_pow ℓ (z' : ℂ)).comp_ofReal
  have hUz_fun : ∀ r', deriv (fun z' ↦ U r' z') z = (ℓ : ℂ) * (z : ℂ) ^ (ℓ - 1) * w r' :=
    fun r' ↦ ((hzp_deriv z).mul_const (w r')).deriv
  have hUrz : deriv (fun r' ↦ deriv (fun z' ↦ U r' z') z) r =
      (ℓ : ℂ) * (z : ℂ) ^ (ℓ - 1) * deriv w r := by
    simp_rw [hUz_fun]; exact deriv_const_mul_field ((ℓ : ℂ) * (z : ℂ) ^ (ℓ - 1))
  have hUzz : deriv (fun z' ↦ deriv (fun s ↦ U r s) z') z =
      if 2 ≤ ℓ then (ℓ : ℂ) * ((ℓ : ℂ) - 1) * (z : ℂ) ^ (ℓ - 2) * w r else 0 := by
    have hev : (fun z' : ℝ ↦ deriv (fun s ↦ U r s) z') =
        fun z' : ℝ ↦ (ℓ : ℂ) * (z' : ℂ) ^ (ℓ - 1) * w r := by
      funext z'; exact ((hzp_deriv z').mul_const (w r)).deriv
    rw [hev]
    by_cases h2 : 2 ≤ ℓ
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
      have h1 : HasDerivAt (fun z' : ℝ ↦ (z' : ℂ) ^ (ℓ - 1))
          (((ℓ - 1 : ℕ) : ℂ) * (z : ℂ) ^ (ℓ - 1 - 1)) z := by
        simpa using (hasDerivAt_pow (ℓ - 1) (z : ℂ)).comp_ofReal
      rw [((h1.const_mul (ℓ : ℂ)).mul_const (w r)).deriv]
      have h1' : 1 ≤ ℓ := by omega
      have hcast : ((ℓ - 1 : ℕ) : ℂ) = (ℓ : ℂ) - 1 := by push_cast [h1']; ring
      rw [hcast, show ℓ - 1 - 1 = ℓ - 2 by omega]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      rcases (by omega : ℓ = 0 ∨ ℓ = 1) with rfl | rfl <;> simp
  have hricc : -(1 / 2 : ℂ) * ((deriv (deriv φ₀_rad) r : ℝ) : ℂ) +
      (1 / 2 : ℂ) * ((deriv φ₀_rad r : ℝ) : ℂ) ^ 2 -
      ((deriv φ₀_rad r : ℝ) : ℂ) / (r : ℂ) = (V_rad r : ℂ) - (E₀ : ℂ) := by
    have hc := congrArg (fun t : ℝ ↦ (t : ℂ)) (riccati_of_radial_schrodinger hr hφ₀ hψ₀_eq hschr)
    simpa only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_pow] using hc
  have hzz_pow : (z : ℂ) * ((ℓ : ℂ) * (z : ℂ) ^ (ℓ - 1)) = (ℓ : ℂ) * (z : ℂ) ^ ℓ := by
    by_cases h0 : ℓ = 0
    · subst h0; simp
    · have h1 : 1 ≤ ℓ := Nat.pos_of_ne_zero h0
      rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel h1]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [hUr, hUrr, hUrz, hUz_fun r, hUzz, radialAngularOp_apply]
  have hL :
      -(1 / 2 : ℂ) *
          ((z : ℂ) ^ ℓ * deriv (deriv w) r +
            (2 / r : ℂ) * ((z : ℂ) ^ ℓ * deriv w r) +
            (2 * z / r : ℂ) * ((ℓ : ℂ) * (z : ℂ) ^ (ℓ - 1) * deriv w r) +
            (if 2 ≤ ℓ then (ℓ : ℂ) * ((ℓ : ℂ) - 1) * (z : ℂ) ^ (ℓ - 2) * w r else 0)) +
        ((deriv φ₀_rad r : ℝ) : ℂ) *
          ((z : ℂ) ^ ℓ * deriv w r + (z / r : ℂ) * ((ℓ : ℂ) * (z : ℂ) ^ (ℓ - 1) * w r)) =
      (z : ℂ) ^ ℓ *
          (-(1 / 2 : ℂ) * deriv (deriv w) r + A r * deriv w r +
            (((deriv φ₀_rad r : ℝ) : ℂ) * (ℓ : ℂ) / (r : ℂ)) * w r) -
        (if 2 ≤ ℓ then
          ((z : ℂ) ^ (ℓ - 2) / ((r : ℂ) ^ (ℓ + 1) * (ψ₀_rad r : ℂ))) *
            ((((ℓ : ℝ) * ((ℓ : ℝ) - 1) / 2 : ℝ) : ℂ) * v r)
        else 0) := by
    have h1 : (2 * z / r : ℂ) * ((ℓ : ℂ) * (z : ℂ) ^ (ℓ - 1) * deriv w r) =
        (2 / (r : ℂ)) * ((ℓ : ℂ) * (z : ℂ) ^ ℓ) * deriv w r := by
      rw [show (2 * z / r : ℂ) * ((ℓ : ℂ) * (z : ℂ) ^ (ℓ - 1) * deriv w r) =
        (2 / (r : ℂ)) * ((z : ℂ) * ((ℓ : ℂ) * (z : ℂ) ^ (ℓ - 1))) * deriv w r by ring, hzz_pow]
    have h2 : (z / r : ℂ) * ((ℓ : ℂ) * (z : ℂ) ^ (ℓ - 1) * w r) =
        ((ℓ : ℂ) / (r : ℂ)) * (z : ℂ) ^ ℓ * w r := by
      rw [show (z / r : ℂ) * ((ℓ : ℂ) * (z : ℂ) ^ (ℓ - 1) * w r) =
        ((z : ℂ) * ((ℓ : ℂ) * (z : ℂ) ^ (ℓ - 1))) / (r : ℂ) * w r by ring, hzz_pow]; ring
    rw [h1, h2]
    dsimp only [A]
    split_ifs
    · dsimp only [w, g]; push_cast; field_simp [hrc]; ring
    · dsimp only [w, g]; push_cast; field_simp [hrc]; ring
  rw [hL]
  congr 1
  rw [hw1, hw2]
  have hinner :
      -(1 / 2 : ℂ) *
          (g r * (A r ^ 2 + ((deriv (deriv φ₀_rad) r : ℝ) : ℂ) +
              ((ℓ + 1 : ℕ) : ℂ) / (r : ℂ) ^ 2) * v r +
            2 * (g r * A r) * deriv v r + g r * deriv (deriv v) r) +
        A r * (g r * A r * v r + g r * deriv v r) +
        ((deriv φ₀_rad r : ℝ) : ℂ) * (ℓ : ℂ) / (r : ℂ) * (g r * v r) =
      g r * (-(1 / 2 : ℂ) * deriv (deriv v) r +
        ((V_rad r - E₀ + (ℓ : ℝ) * ((ℓ : ℝ) + 1) / (2 * r ^ 2) : ℝ) : ℂ) * v r) := by
    push_cast; rw [← hricc]; dsimp only [A]; push_cast; field_simp [hrc]; ring
  rw [hinner]
  dsimp only [g]; ring

private lemma gaugeOp_congr_eventuallyEq {φ₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {u v : EuclideanSpace ℝ (Fin 3) → ℂ} {x : EuclideanSpace ℝ (Fin 3)} (h : u =ᶠ[nhds x] v) :
    gaugeOp φ₀ u x = gaugeOp φ₀ v x := by
  rw [gaugeOp_def, laplacian_congr_eventuallyEq h,
    gradDot_congr_eventuallyEq EventuallyEq.rfl h, ← gaugeOp_def]

private lemma gaugeOp_add_const (φ₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    gaugeOp (fun y ↦ φ₀ y + c) u x = gaugeOp φ₀ u x := by
  simp only [gaugeOp_def, gradDot_def, partialDir_def, Complex.ofReal_add, fderiv_add_const]

/-- Exact action of the gauge operator `ℒ̂` on `radialPhaseAnsatz` for any radial potential
`V_rad` and positive radial ground state `ψ₀_rad r = exp (-φ₀_rad r)` (`TDLPT-revised_v2.tex`,
lines 1091 and 1107). -/
theorem gaugeOp_radialPhaseAnsatz {V_rad φ₀_rad ψ₀_rad : ℝ → ℝ} {E₀ : ℝ}
    (n σ : ℕ) (hσ : σ = 0 ∨ σ = 1) (u : ℕ → ℝ → ℝ → ℂ) {r φ z t : ℝ}
    (hr : 0 < r) (hz : |z| < r) (hφ₀ : ContDiffAt ℝ 2 φ₀_rad r)
    (hψ₀_eq : ∀ r', 0 < r' → ψ₀_rad r' = Real.exp (-φ₀_rad r'))
    (hschr : -(1 / 2 : ℝ) * (deriv (deriv ψ₀_rad) r + (2 / r) * deriv ψ₀_rad r) +
      V_rad r * ψ₀_rad r = E₀ * ψ₀_rad r)
    (hu : ∀ k ≤ n, ContDiffAt ℝ 2 (fun r' ↦ u (2 * k + σ) r' t) r) :
    gaugeOp (fun y ↦ φ₀_rad ‖y‖)
        (fun y : EuclideanSpace ℝ (Fin 3) ↦
          radialPhaseAnsatz ψ₀_rad n σ u ‖y‖ (y 2) t)
        (hybridToCart r φ z) =
      ((z : ℂ) ^ σ / ((r : ℂ) ^ (σ + 1) * (ψ₀_rad r : ℂ))) *
        ∑ k ∈ Finset.range (n + 1),
          ((z / r : ℝ) : ℂ) ^ (2 * k) *
            (radialAngularOp V_rad E₀ (2 * k + σ) (fun r' ↦ u (2 * k + σ) r' t) r -
              if k < n then
                ((((2 * k + σ + 2 : ℕ) : ℝ) * ((2 * k + σ + 1 : ℕ) : ℝ) /
                    (2 * r ^ 2) : ℝ) : ℂ) *
                  u (2 * k + σ + 2) r t
              else 0) := by
  let x := hybridToCart r φ z
  have hnx : ‖x‖ = r := norm_hybridToCart hz.le
  have hx0 : x ≠ 0 := by rw [ne_eq, ← norm_eq_zero, hnx]; exact hr.ne'
  let F : ℕ → EuclideanSpace ℝ (Fin 3) → ℂ := fun k y ↦
    ((y 2 : ℂ) ^ (2 * k + σ) / ((‖y‖ : ℂ) ^ (2 * k + σ + 1) * (ψ₀_rad ‖y‖ : ℂ))) *
      u (2 * k + σ) ‖y‖ t
  have hev : (fun y ↦ radialPhaseAnsatz ψ₀_rad n σ u ‖y‖ (y 2) t) =ᶠ[nhds x]
      fun y ↦ ∑ k ∈ Finset.range (n + 1), F k y := by
    filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
    exact radialPhaseAnsatz_eq_sum ψ₀_rad n σ u (norm_ne_zero_iff.mpr hy) (y 2) t
  have hF : ∀ k ∈ Finset.range (n + 1), ContDiffAt ℝ 2 (F k) x := by
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact contDiffAt_radialTerm_cart (φ := φ) (ℓ := 2 * k + σ) hr hz hφ₀ hψ₀_eq (hu k hk_le)
  rw [gaugeOp_congr_eventuallyEq hev, gaugeOp_sum (Finset.range (n + 1)) (fun y ↦ φ₀_rad ‖y‖)
    F x hF]
  have hmon : ∀ k ∈ Finset.range (n + 1),
      gaugeOp (fun y ↦ φ₀_rad ‖y‖) (F k) x =
        ((z : ℂ) ^ (2 * k + σ) / ((r : ℂ) ^ (2 * k + σ + 1) * (ψ₀_rad r : ℂ))) *
            radialAngularOp V_rad E₀ (2 * k + σ) (fun r' ↦ u (2 * k + σ) r' t) r -
          (if 2 ≤ 2 * k + σ then
            ((z : ℂ) ^ (2 * k + σ - 2) / ((r : ℂ) ^ (2 * k + σ + 1) * (ψ₀_rad r : ℂ))) *
              ((((2 * k + σ : ℕ) : ℝ) * (((2 * k + σ : ℕ) : ℝ) - 1) / 2 : ℝ) : ℂ) *
                u (2 * k + σ) r t
          else 0) := by
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simpa [F, mul_assoc] using gaugeOp_radialMonomial (φ := φ) (ℓ := 2 * k + σ)
      hr hz hφ₀ hψ₀_eq hschr (hu k hk_le)
  rw [Finset.sum_congr rfl hmon, Finset.sum_sub_distrib]
  have hshift :
      (∑ k ∈ Finset.range (n + 1),
        if 2 ≤ 2 * k + σ then
          ((z : ℂ) ^ (2 * k + σ - 2) / ((r : ℂ) ^ (2 * k + σ + 1) * (ψ₀_rad r : ℂ))) *
            ((((2 * k + σ : ℕ) : ℝ) * (((2 * k + σ : ℕ) : ℝ) - 1) / 2 : ℝ) : ℂ) *
              u (2 * k + σ) r t
        else 0) =
      ∑ m ∈ Finset.range n,
        ((z : ℂ) ^ (2 * m + σ) / ((r : ℂ) ^ (2 * m + σ + 3) * (ψ₀_rad r : ℂ))) *
          ((((2 * m + σ + 2 : ℕ) : ℝ) * ((2 * m + σ + 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) *
            u (2 * m + σ + 2) r t := by
    rw [Finset.sum_range_succ']
    have h0 : ¬ (2 ≤ 2 * 0 + σ) := by rcases hσ with rfl | rfl <;> omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), add_zero]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h2 : 2 ≤ 2 * (m + 1) + σ := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
    have he1 : 2 * (m + 1) + σ - 2 = 2 * m + σ := by omega
    have he2 : 2 * (m + 1) + σ + 1 = 2 * m + σ + 3 := by omega
    have he3 : 2 * (m + 1) + σ = 2 * m + σ + 2 := by omega
    rw [he1, he2, he3]
    push_cast
    ring_nf
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [hshift, Finset.mul_sum]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    rw [div_pow, show 2 * k + σ + 1 = (σ + 1) + 2 * k by omega, pow_add, pow_add]
    field_simp [hrc]
  · rw [Finset.sum_range_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl n)), mul_zero,
      mul_zero, add_zero]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < n := Finset.mem_range.mp hm
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm_lt h)]
    push_cast
    rw [div_pow, show 2 * m + σ + 3 = (σ + 1) + 2 * m + 2 by omega, pow_add, pow_add, pow_add]
    field_simp [hrc]

private lemma hydrogen_exp_neg_radial_schrodinger {r : ℝ} (hr : 0 < r) :
    -(1 / 2 : ℝ) * (deriv (deriv (fun r' ↦ Real.exp (-r'))) r +
        (2 / r) * deriv (fun r' ↦ Real.exp (-r')) r) +
      (-1 / r) * Real.exp (-r) = (-1 / 2 : ℝ) * Real.exp (-r) := by
  have hd_fun : deriv (fun r' : ℝ ↦ Real.exp (-r')) = fun r' ↦ -Real.exp (-r') := by
    funext r'
    exact (((Real.hasDerivAt_exp (-r')).comp r' (hasDerivAt_neg r')).congr_deriv (by ring)).deriv
  have hd1 : deriv (fun r' : ℝ ↦ Real.exp (-r')) r = -Real.exp (-r) := by rw [hd_fun]
  have hd2 : deriv (deriv (fun r' : ℝ ↦ Real.exp (-r'))) r = Real.exp (-r) := by
    rw [hd_fun]
    have h := (((Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_neg r)).neg).congr_deriv (by ring)
    exact h.deriv
  rw [hd1, hd2]
  have hr0 : r ≠ 0 := hr.ne'
  field_simp [hr0]
  ring

/-- Hydrogen specialization of `gaugeOp_radialPhaseAnsatz` for the unnormalized ansatz
`radialPhaseAnsatz (fun r' ↦ Real.exp (-r')) n σ u` (`eq:structure` and line 1091). -/
theorem hydrogen_gaugeOp_radialPhaseAnsatz (n σ : ℕ) (hσ : σ = 0 ∨ σ = 1)
    (u : ℕ → ℝ → ℝ → ℂ) {r φ z t : ℝ} (hr : 0 < r) (hz : |z| < r)
    (hu : ∀ k ≤ n, ContDiffAt ℝ 2 (fun r' ↦ u (2 * k + σ) r' t) r) :
    gaugeOp hydrogenPhi0Fun
        (fun y : EuclideanSpace ℝ (Fin 3) ↦
          radialPhaseAnsatz (fun r' ↦ Real.exp (-r')) n σ u ‖y‖ (y 2) t)
        (hybridToCart r φ z) =
      ((z : ℂ) ^ σ * Complex.exp (r : ℂ) / (r : ℂ) ^ (σ + 1)) *
        ∑ k ∈ Finset.range (n + 1),
          ((z / r : ℝ) : ℂ) ^ (2 * k) *
            (hydrogenRadialOp (2 * k + σ) (fun r' ↦ u (2 * k + σ) r' t) r -
              if k < n then
                ((((2 * k + σ + 2 : ℕ) : ℝ) * ((2 * k + σ + 1 : ℕ) : ℝ) /
                    (2 * r ^ 2) : ℝ) : ℂ) *
                  u (2 * k + σ + 2) r t
              else 0) := by
  have hφ_eq : hydrogenPhi0Fun = fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ + Real.log Real.pi / 2 :=
    hydrogenPhi0Fun_def
  rw [hφ_eq, gaugeOp_add_const (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) (Real.log Real.pi / 2)]
  have hmain := gaugeOp_radialPhaseAnsatz (V_rad := fun r' ↦ -1 / r') (φ₀_rad := fun r' ↦ r')
    (ψ₀_rad := fun r' ↦ Real.exp (-r')) (E₀ := -1 / 2) (φ := φ) n σ hσ u hr hz
    contDiffAt_id (fun _ _ ↦ rfl) (hydrogen_exp_neg_radial_schrodinger hr) hu
  change gaugeOp (fun y ↦ ‖y‖) _ _ = _ at hmain
  rw [hmain]
  simp_rw [hydrogenRadialOp_def]
  congr 1
  rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.exp_neg, div_eq_mul_inv, mul_inv, inv_inv,
    div_eq_mul_inv]
  ring

/-- Hydrogen specialization of `gaugeOp_radialPhaseAnsatz` using the `L²`-normalized radial
ground state `ψ₀_rad r = exp (-r) / √π` and `φ₀_rad r = r + log(π) / 2`. -/
theorem hydrogen_gaugeOp_radialPhaseAnsatz_psi0 (n σ : ℕ) (hσ : σ = 0 ∨ σ = 1)
    (u : ℕ → ℝ → ℝ → ℂ) {r φ z t : ℝ} (hr : 0 < r) (hz : |z| < r)
    (hu : ∀ k ≤ n, ContDiffAt ℝ 2 (fun r' ↦ u (2 * k + σ) r' t) r) :
    gaugeOp hydrogenPhi0Fun
        (fun y : EuclideanSpace ℝ (Fin 3) ↦
          radialPhaseAnsatz (fun r' ↦ Real.exp (-r') / Real.sqrt Real.pi) n σ u ‖y‖ (y 2) t)
        (hybridToCart r φ z) =
      ((z : ℂ) ^ σ /
          ((r : ℂ) ^ (σ + 1) * ((Real.exp (-r) / Real.sqrt Real.pi : ℝ) : ℂ))) *
        ∑ k ∈ Finset.range (n + 1),
          ((z / r : ℝ) : ℂ) ^ (2 * k) *
            (hydrogenRadialOp (2 * k + σ) (fun r' ↦ u (2 * k + σ) r' t) r -
              if k < n then
                ((((2 * k + σ + 2 : ℕ) : ℝ) * ((2 * k + σ + 1 : ℕ) : ℝ) /
                    (2 * r ^ 2) : ℝ) : ℂ) *
                  u (2 * k + σ + 2) r t
              else 0) := by
  let φ₀_rad : ℝ → ℝ := fun r' ↦ r' + Real.log Real.pi / 2
  let ψ₀_rad : ℝ → ℝ := fun r' ↦ Real.exp (-r') / Real.sqrt Real.pi
  have hψ₀_eq : ∀ r', 0 < r' → ψ₀_rad r' = Real.exp (-φ₀_rad r') := by
    intro r' _
    dsimp only [ψ₀_rad, φ₀_rad]
    rw [neg_add, Real.exp_add, div_eq_mul_inv]
    congr 1
    have hsq : Real.sqrt Real.pi = Real.exp (Real.log Real.pi / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos Real.pi_pos]
      congr 1
      ring
    rw [hsq, Real.exp_neg]
  have hschr : -(1 / 2 : ℝ) * (deriv (deriv ψ₀_rad) r + (2 / r) * deriv ψ₀_rad r) +
      (-1 / r) * ψ₀_rad r = (-1 / 2 : ℝ) * ψ₀_rad r := by
    have hd_fun : deriv ψ₀_rad = fun r' ↦ -Real.exp (-r') / Real.sqrt Real.pi := by
      funext r'
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-r')) r' :=
        ((Real.hasDerivAt_exp (-r')).comp r' (hasDerivAt_neg r')).congr_deriv (by ring)
      exact (h1.div_const (Real.sqrt Real.pi)).deriv
    have hd1 : deriv ψ₀_rad r = -Real.exp (-r) / Real.sqrt Real.pi := by rw [hd_fun]
    have hd2 : deriv (deriv ψ₀_rad) r = Real.exp (-r) / Real.sqrt Real.pi := by
      rw [hd_fun]
      have h1 : HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-r)) r :=
        (((Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_neg r)).neg).congr_deriv (by ring)
      exact (h1.div_const (Real.sqrt Real.pi)).deriv
    rw [hd1, hd2]
    dsimp only [ψ₀_rad]
    have hr0 : r ≠ 0 := hr.ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    field_simp [hr0, hpi]
    ring
  have hcd : ContDiffAt ℝ 2 φ₀_rad r := contDiffAt_id.add contDiffAt_const
  have hmain := gaugeOp_radialPhaseAnsatz (V_rad := fun r' ↦ -1 / r') (φ₀_rad := φ₀_rad)
    (ψ₀_rad := ψ₀_rad) (E₀ := -1 / 2) (φ := φ) n σ hσ u hr hz hcd hψ₀_eq hschr hu
  have hφ_eq : hydrogenPhi0Fun = fun y : EuclideanSpace ℝ (Fin 3) ↦ φ₀_rad ‖y‖ := by
    funext y
    simp [hydrogenPhi0Fun_apply, φ₀_rad]
  rw [hφ_eq]
  simp_rw [← hydrogenRadialOp_def] at hmain
  exact hmain

end GeneralRadialPotentialHierarchy

section SecondOrderHydrogenCorrection

/-- Second-order hydrogen phase factorization
`Φ₂(r, z, t) = (e^r / r) * (u20(r, t) + (z / r)^2 * u22(r, t))`
(`TDLPT-revised_v2.tex`, line 1046). -/
noncomputable def Phi2OfSAndD (u20 u22 : ℝ → ℝ → ℂ) (r z t : ℝ) : ℂ :=
  (Complex.exp (r : ℂ) / (r : ℂ)) * (u20 r t + ((z / r : ℝ) : ℂ) ^ 2 * u22 r t)

theorem Phi2OfSAndD_def (u20 u22 : ℝ → ℝ → ℂ) :
    Phi2OfSAndD u20 u22 = fun (r z t : ℝ) ↦
      (Complex.exp (r : ℂ) / (r : ℂ)) * (u20 r t + ((z / r : ℝ) : ℂ) ^ 2 * u22 r t) :=
  (rfl)

@[simp]
theorem Phi2OfSAndD_apply (u20 u22 : ℝ → ℝ → ℂ) (r z t : ℝ) :
    Phi2OfSAndD u20 u22 r z t =
      (Complex.exp (r : ℂ) / (r : ℂ)) * (u20 r t + ((z / r : ℝ) : ℂ) ^ 2 * u22 r t) :=
  (rfl)

/-- The `n = 0, σ = 1` case of `radialPhaseAnsatz` reproduces `Phi1OfPhi11`. -/
theorem radialPhaseAnsatz_zero_one_eq_Phi1OfPhi11 (u : ℕ → ℝ → ℝ → ℂ) (r z t : ℝ) :
    radialPhaseAnsatz (fun r' ↦ Real.exp (-r')) 0 1 u r z t = Phi1OfPhi11 (u 1) r z t := by
  simp only [radialPhaseAnsatz_apply, Phi1OfPhi11_apply, Finset.range_one, Finset.sum_singleton,
    mul_zero, zero_add, pow_zero, one_mul, pow_one]
  rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.exp_neg, div_eq_mul_inv, mul_inv, inv_inv,
    div_eq_mul_inv]
  push_cast
  ring

/-- The `n = 1, σ = 0` case of `radialPhaseAnsatz` reproduces `Phi2OfSAndD`. -/
theorem radialPhaseAnsatz_one_zero_eq_Phi2OfSAndD (u : ℕ → ℝ → ℝ → ℂ) (r z t : ℝ) :
    radialPhaseAnsatz (fun r' ↦ Real.exp (-r')) 1 0 u r z t =
      Phi2OfSAndD (u 0) (u 2) r z t := by
  simp only [radialPhaseAnsatz_apply, Phi2OfSAndD_apply, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton, pow_zero, zero_add, mul_zero, one_mul, mul_one, pow_one]
  rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.exp_neg, div_eq_mul_inv, mul_inv, inv_inv,
    div_eq_mul_inv]
  ring

/-- Hybrid-coordinate evaluation of `Q₂ = -(1 / 2) ∇Φ₁ · ∇Φ₁` under `Phi1OfPhi11`, showing
exact decomposition into `s`-wave (`z^0`) and `d`-wave (`(z / r)^2`) source terms (`eq:s` and
`eq:d`, lines 1052 and 1059). -/
theorem gradDot_Phi1OfPhi11_hybrid {u11 : ℝ → ℝ → ℂ} {r φ z t : ℝ}
    (hr : 0 < r) (hz : |z| < r) (hu : DifferentiableAt ℝ (fun r' ↦ u11 r' t) r) :
    -(1 / 2 : ℂ) *
        gradDot (fun y ↦ Phi1OfPhi11 u11 ‖y‖ (y 2) t)
          (fun y ↦ Phi1OfPhi11 u11 ‖y‖ (y 2) t) (hybridToCart r φ z) =
      (Complex.exp (r : ℂ) / (r : ℂ)) *
        (-(Complex.exp (r : ℂ) * u11 r t ^ 2 / (2 * (r : ℂ) ^ 3)) +
          ((z / r : ℝ) : ℂ) ^ 2 *
            (Complex.exp (r : ℂ) *
              (u11 r t * (u11 r t + deriv (fun r' ↦ u11 r' t) r) / (r : ℂ) ^ 2 -
                (u11 r t + deriv (fun r' ↦ u11 r' t) r) ^ 2 / (2 * (r : ℂ))))) := by
  let x := hybridToCart r φ z
  have hnx : ‖x‖ = r := norm_hybridToCart hz.le
  have hx0 : x ≠ 0 := by rw [ne_eq, ← norm_eq_zero, hnx]; exact hr.ne'
  have hd_cart : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦
      Phi1OfPhi11 u11 ‖y‖ (y 2) t) x := by
    have hnorm : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x :=
      (contDiffAt_norm (n := 1) ℝ hx0).differentiableAt one_ne_zero
    have hz_d : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 2 : ℂ)) x :=
      Complex.ofRealCLM.differentiableAt.comp x
        (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt
    have hnorm_c : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (‖y‖ : ℂ)) x :=
      Complex.ofRealCLM.differentiableAt.comp x hnorm
    have hexp : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ Complex.exp (‖y‖ : ℂ)) x :=
      hnorm_c.cexp
    have hinv : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ ((‖y‖ ^ 2 : ℝ) : ℂ)⁻¹) x := by
      have hsq : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ((‖y‖ ^ 2 : ℝ) : ℂ)) x :=
        Complex.ofRealCLM.differentiableAt.comp x (hnorm.pow 2)
      refine hsq.inv ?_
      rw [hnx]
      exact_mod_cast pow_ne_zero 2 hr.ne'
    have hu_d : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ u11 ‖y‖ t) x := by
      have hu' : DifferentiableAt ℝ (fun r' ↦ u11 r' t) ‖x‖ := by rwa [hnx]
      exact hu'.comp x hnorm
    have hfun : (fun y : EuclideanSpace ℝ (Fin 3) ↦ Phi1OfPhi11 u11 ‖y‖ (y 2) t) =
        fun y ↦ (y 2 : ℂ) * Complex.exp (‖y‖ : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)⁻¹ * u11 ‖y‖ t := by
      funext y
      simp [Phi1OfPhi11_apply, div_eq_mul_inv]
    rw [hfun]
    exact ((hz_d.fun_mul hexp).fun_mul hinv).fun_mul hu_d
  have hU : ∀ r' φ' z', 0 < r' → |z'| < r' →
      Phi1OfPhi11 u11 ‖hybridToCart r' φ' z'‖ (hybridToCart r' φ' z' 2) t =
        Phi1OfPhi11 u11 r' z' t := by
    intro r' φ' z' _ hz'
    rw [norm_hybridToCart hz'.le, hybridToCart_apply_two]
  rw [gradDot_hybrid_axisymmetric hr hz hd_cart hd_cart hU hU]
  let k : ℝ → ℂ := fun r' ↦ Complex.exp (r' : ℂ) / ((r' ^ 2 : ℝ) : ℂ)
  have hk_der : HasDerivAt k (k r * (1 - 2 / (r : ℂ))) r := by
    have hexp : HasDerivAt (fun r' : ℝ ↦ Complex.exp (r' : ℂ)) (Complex.exp (r : ℂ)) r := by
      simpa using (Complex.hasDerivAt_exp (r : ℂ)).comp_ofReal
    have hpow : HasDerivAt (fun r' : ℝ ↦ ((r' ^ 2 : ℝ) : ℂ)) (2 * (r : ℂ)) r := by
      have h1 : HasDerivAt (fun r' : ℝ ↦ r' ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
      simpa using h1.ofReal_comp
    have hr2 : ((r ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hr.ne'
    refine (hexp.div hpow hr2).congr_deriv ?_
    dsimp only [k]
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    push_cast
    field_simp [hrc]
  have hUr : deriv (fun r' ↦ Phi1OfPhi11 u11 r' z t) r =
      (z : ℂ) * (k r * (1 - 2 / (r : ℂ)) * u11 r t +
        k r * deriv (fun r' ↦ u11 r' t) r) := by
    have hfun : (fun r' ↦ Phi1OfPhi11 u11 r' z t) = fun r' ↦ (z : ℂ) * (k r' * u11 r' t) := by
      funext r'
      simp [Phi1OfPhi11_apply, k]
      ring
    rw [hfun]
    exact ((hk_der.fun_mul hu.hasDerivAt).const_mul (z : ℂ)).deriv
  have hUz : deriv (fun z' ↦ Phi1OfPhi11 u11 r z' t) z = k r * u11 r t := by
    have hfun : (fun z' ↦ Phi1OfPhi11 u11 r z' t) =
        fun z' : ℝ ↦ (z' : ℂ) * (k r * u11 r t) := by
      funext z'
      simp [Phi1OfPhi11_apply, k]
      ring
    rw [hfun]
    have hd : HasDerivAt (fun z' : ℝ ↦ (z' : ℂ) * (k r * u11 r t)) (k r * u11 r t) z := by
      simpa using ((hasDerivAt_id z).ofReal_comp).mul_const (k r * u11 r t)
    exact hd.deriv
  rw [hUr, hUz]
  dsimp only [k]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  push_cast
  field_simp [hrc]
  ring

/-- Action of the hydrogen gauge operator `ℒ̂` on `Phi2OfSAndD u20 u22`, decomposing into `s`-wave
(`ℓ = 0`) and `d`-wave (`ℓ = 2`) radial components with downward coupling `-u22 / r^2`. -/
theorem hydrogen_gaugeOp_Phi2OfSAndD {u20 u22 : ℝ → ℝ → ℂ} {r φ z t : ℝ}
    (hr : 0 < r) (hz : |z| < r)
    (hu20 : ContDiffAt ℝ 2 (fun r' ↦ u20 r' t) r)
    (hu22 : ContDiffAt ℝ 2 (fun r' ↦ u22 r' t) r) :
    gaugeOp hydrogenPhi0Fun
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ Phi2OfSAndD u20 u22 ‖y‖ (y 2) t)
        (hybridToCart r φ z) =
      (Complex.exp (r : ℂ) / (r : ℂ)) *
        ((hydrogenRadialOp 0 (fun r' ↦ u20 r' t) r - u22 r t / ((r : ℂ) ^ 2)) +
          ((z / r : ℝ) : ℂ) ^ 2 * hydrogenRadialOp 2 (fun r' ↦ u22 r' t) r) := by
  let u : ℕ → ℝ → ℝ → ℂ := fun ℓ r' t' ↦ if ℓ = 0 then u20 r' t' else u22 r' t'
  have hu : ∀ k ≤ 1, ContDiffAt ℝ 2 (fun r' ↦ u (2 * k + 0) r' t) r := by
    intro k hk
    have h01 : k = 0 ∨ k = 1 := by omega
    rcases h01 with rfl | rfl
    · simpa [u] using hu20
    · simpa [u] using hu22
  have hmain := hydrogen_gaugeOp_radialPhaseAnsatz (φ := φ) 1 0 (Or.inl rfl) u hr hz hu
  have hfun : (fun y : EuclideanSpace ℝ (Fin 3) ↦
      radialPhaseAnsatz (fun r' ↦ Real.exp (-r')) 1 0 u ‖y‖ (y 2) t) =
      fun y : EuclideanSpace ℝ (Fin 3) ↦ Phi2OfSAndD u20 u22 ‖y‖ (y 2) t := by
    funext y
    rw [radialPhaseAnsatz_one_zero_eq_Phi2OfSAndD]
    simp [u]
  rw [hfun] at hmain
  rw [hmain]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, mul_zero, zero_add,
    pow_zero, one_mul, mul_one, zero_lt_one, ↓reduceIte, lt_self_iff_false, sub_zero, pow_one]
  rw [show (fun r' ↦ u 0 r' t) = fun r' ↦ u20 r' t by funext r'; simp [u],
    show (fun r' ↦ u 2 r' t) = fun r' ↦ u22 r' t by funext r'; simp [u],
    show u 2 r t = u22 r t by simp [u]]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  push_cast
  field_simp [hrc]

/-- Exact equivalence reducing the second-order hydrogen gauge PDE
`i ∂_t Φ₂ = ℒ̂ Φ₂ - (1 / 2) ∇Φ₁ · ∇Φ₁` (on `|z| < r`) to the coupled `s`-wave equation `eq:s`
(line 1052) and `d`-wave equation `eq:d` (line 1059). -/
theorem hydrogen_secondOrder_reduction_iff {u11 u20 u22 : ℝ → ℝ → ℂ} {r φ t : ℝ}
    (hr : 0 < r)
    (hu11 : DifferentiableAt ℝ (fun r' ↦ u11 r' t) r)
    (hu20 : ContDiffAt ℝ 2 (fun r' ↦ u20 r' t) r)
    (hu22 : ContDiffAt ℝ 2 (fun r' ↦ u22 r' t) r)
    (ht20 : DifferentiableAt ℝ (fun s ↦ u20 r s) t)
    (ht22 : DifferentiableAt ℝ (fun s ↦ u22 r s) t) :
    (∀ z : ℝ, |z| < r →
      Complex.I * deriv (fun s ↦ Phi2OfSAndD u20 u22 r z s) t =
        gaugeOp hydrogenPhi0Fun
          (fun y ↦ Phi2OfSAndD u20 u22 ‖y‖ (y 2) t) (hybridToCart r φ z) -
          (1 / 2 : ℂ) *
            gradDot (fun y ↦ Phi1OfPhi11 u11 ‖y‖ (y 2) t)
              (fun y ↦ Phi1OfPhi11 u11 ‖y‖ (y 2) t) (hybridToCart r φ z)) ↔
      (Complex.I * deriv (fun s ↦ u20 r s) t =
          -(1 / 2 : ℂ) * deriv (deriv (fun r' ↦ u20 r' t)) r +
            ((-1 / r + 1 / 2 : ℝ) : ℂ) * u20 r t -
            u22 r t / ((r : ℂ) ^ 2) -
            Complex.exp (r : ℂ) * u11 r t ^ 2 / (2 * (r : ℂ) ^ 3)) ∧
        (Complex.I * deriv (fun s ↦ u22 r s) t =
          -(1 / 2 : ℂ) * deriv (deriv (fun r' ↦ u22 r' t)) r +
            ((-1 / r + 3 / r ^ 2 + 1 / 2 : ℝ) : ℂ) * u22 r t +
            Complex.exp (r : ℂ) *
              (u11 r t * (u11 r t + deriv (fun r' ↦ u11 r' t) r) / (r : ℂ) ^ 2 -
                (u11 r t + deriv (fun r' ↦ u11 r' t) r) ^ 2 / (2 * (r : ℂ)))) := by
  let c : ℂ := Complex.exp (r : ℂ) / (r : ℂ)
  have hc : c ≠ 0 :=
    div_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hr.ne')
  let L0 : ℂ := Complex.I * deriv (fun s ↦ u20 r s) t
  let L2 : ℂ := Complex.I * deriv (fun s ↦ u22 r s) t
  let R0 : ℂ := -(1 / 2 : ℂ) * deriv (deriv (fun r' ↦ u20 r' t)) r +
    ((-1 / r + 1 / 2 : ℝ) : ℂ) * u20 r t - u22 r t / ((r : ℂ) ^ 2) -
    Complex.exp (r : ℂ) * u11 r t ^ 2 / (2 * (r : ℂ) ^ 3)
  let R2 : ℂ := -(1 / 2 : ℂ) * deriv (deriv (fun r' ↦ u22 r' t)) r +
    ((-1 / r + 3 / r ^ 2 + 1 / 2 : ℝ) : ℂ) * u22 r t +
    Complex.exp (r : ℂ) *
      (u11 r t * (u11 r t + deriv (fun r' ↦ u11 r' t) r) / (r : ℂ) ^ 2 -
        (u11 r t + deriv (fun r' ↦ u11 r' t) r) ^ 2 / (2 * (r : ℂ)))
  have hpoint : ∀ z : ℝ, |z| < r →
      ((Complex.I * deriv (fun s ↦ Phi2OfSAndD u20 u22 r z s) t =
        gaugeOp hydrogenPhi0Fun
          (fun y ↦ Phi2OfSAndD u20 u22 ‖y‖ (y 2) t) (hybridToCart r φ z) -
          (1 / 2 : ℂ) *
            gradDot (fun y ↦ Phi1OfPhi11 u11 ‖y‖ (y 2) t)
              (fun y ↦ Phi1OfPhi11 u11 ‖y‖ (y 2) t) (hybridToCart r φ z)) ↔
      L0 + ((z / r : ℝ) : ℂ) ^ 2 * L2 = R0 + ((z / r : ℝ) : ℂ) ^ 2 * R2) := by
    intro z hz
    have hdt : deriv (fun s ↦ Phi2OfSAndD u20 u22 r z s) t =
        c * (deriv (fun s ↦ u20 r s) t + ((z / r : ℝ) : ℂ) ^ 2 * deriv (fun s ↦ u22 r s) t) := by
      have hfun : (fun s ↦ Phi2OfSAndD u20 u22 r z s) =
          fun s ↦ c * (u20 r s + ((z / r : ℝ) : ℂ) ^ 2 * u22 r s) := by
        funext s; rfl
      rw [hfun]
      exact ((ht20.hasDerivAt.fun_add
        (ht22.hasDerivAt.const_mul (((z / r : ℝ) : ℂ) ^ 2))).const_mul c).deriv
    have hsub :
        gaugeOp hydrogenPhi0Fun
            (fun y ↦ Phi2OfSAndD u20 u22 ‖y‖ (y 2) t) (hybridToCart r φ z) -
            (1 / 2 : ℂ) *
              gradDot (fun y ↦ Phi1OfPhi11 u11 ‖y‖ (y 2) t)
                (fun y ↦ Phi1OfPhi11 u11 ‖y‖ (y 2) t) (hybridToCart r φ z) =
          c * (R0 + ((z / r : ℝ) : ℂ) ^ 2 * R2) := by
      have hgd := gradDot_Phi1OfPhi11_hybrid (φ := φ) hr hz hu11
      rw [hydrogen_gaugeOp_Phi2OfSAndD hr hz hu20 hu22, sub_eq_add_neg, neg_mul_eq_neg_mul,
        hgd]
      have hr0 :
          hydrogenRadialOp 0 (fun r' ↦ u20 r' t) r =
            -(1 / 2 : ℂ) * deriv (deriv (fun r' ↦ u20 r' t)) r +
              ((-1 / r + 1 / 2 : ℝ) : ℂ) * u20 r t := by
        simp [hydrogenRadialOp_apply]
      have hr2 :
          hydrogenRadialOp 2 (fun r' ↦ u22 r' t) r =
            -(1 / 2 : ℂ) * deriv (deriv (fun r' ↦ u22 r' t)) r +
              ((-1 / r + 3 / r ^ 2 + 1 / 2 : ℝ) : ℂ) * u22 r t := by
        simp only [hydrogenRadialOp_apply]
        congr 2; push_cast; ring
      rw [hr0, hr2]
      dsimp only [c, R0, R2]
      ring
    rw [hdt, hsub, show Complex.I * (c * (deriv (fun s ↦ u20 r s) t +
        ((z / r : ℝ) : ℂ) ^ 2 * deriv (fun s ↦ u22 r s) t)) =
      c * (L0 + ((z / r : ℝ) : ℂ) ^ 2 * L2) by dsimp only [L0, L2]; ring]
    exact mul_right_inj' hc
  constructor
  · intro hpde
    have h0 := (hpoint 0 (by simpa using hr)).mp (hpde 0 (by simpa using hr))
    simp only [zero_div, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, add_zero] at h0
    have hhalf_abs : |r / 2| < r := by rw [abs_of_pos (half_pos hr)]; linarith
    have hhalf := (hpoint (r / 2) hhalf_abs).mp (hpde (r / 2) hhalf_abs)
    rw [h0, add_left_cancel_iff] at hhalf
    have hratio : ((r / 2 / r : ℝ) : ℂ) ^ 2 ≠ 0 := by
      rw [show r / 2 / r = 1 / 2 by field_simp [hr.ne']]; norm_num
    exact ⟨h0, mul_left_cancel₀ hratio hhalf⟩
  · rintro ⟨h0, h2⟩ z hz
    refine (hpoint z hz).mpr ?_
    dsimp only [L0, L2, R0, R2]
    rw [h0, h2]

end SecondOrderHydrogenCorrection

section SelectionRuleClosure

private lemma gradDot_sum_left {ι : Type*} {d : ℕ} (s : Finset ι)
    (F : ι → EuclideanSpace ℝ (Fin d) → ℂ) (v : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (hF : ∀ k ∈ s, DifferentiableAt ℝ (F k) x) :
    gradDot (fun y ↦ ∑ k ∈ s, F k y) v x = ∑ k ∈ s, gradDot (F k) v x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have ha_d : DifferentiableAt ℝ (F a) x := hF a (Finset.mem_insert_self a s)
      have hs_d : ∀ k ∈ s, DifferentiableAt ℝ (F k) x :=
        fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)
      have hsum_d : DifferentiableAt ℝ (fun y ↦ ∑ k ∈ s, F k y) x :=
        DifferentiableAt.fun_sum hs_d
      have hfun : (fun y ↦ ∑ k ∈ insert a s, F k y) =
          fun y ↦ F a y + ∑ k ∈ s, F k y := by
        funext y; exact Finset.sum_insert ha
      rw [hfun, gradDot_add_left ha_d hsum_d, ih hs_d, Finset.sum_insert ha]

private lemma gradDot_sum_right {ι : Type*} {d : ℕ} (s : Finset ι)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (F : ι → EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (hF : ∀ k ∈ s, DifferentiableAt ℝ (F k) x) :
    gradDot u (fun y ↦ ∑ k ∈ s, F k y) x = ∑ k ∈ s, gradDot u (F k) x := by
  rw [gradDot_comm, gradDot_sum_left s F u x hF]
  simp_rw [gradDot_comm]

private lemma differentiableAt_radialMonomial_cart {C : ℝ → ℂ} {ℓ : ℕ} {r φ z : ℝ}
    (hr : 0 < r) (hz : |z| < r) (hC : DifferentiableAt ℝ C r) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 2 : ℂ) ^ ℓ * C ‖y‖)
      (hybridToCart r φ z) := by
  let x := hybridToCart r φ z
  have hnx : ‖x‖ = r := norm_hybridToCart hz.le
  have hx0 : x ≠ 0 := by rw [ne_eq, ← norm_eq_zero, hnx]; exact hr.ne'
  have hnorm : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x :=
    (contDiffAt_norm (n := 1) ℝ hx0).differentiableAt one_ne_zero
  have hz_d : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 2 : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x
      (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt
  have hC_d : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ C ‖y‖) x := by
    have hC' : DifferentiableAt ℝ C ‖x‖ := by rwa [hnx]
    exact hC'.comp x hnorm
  exact (hz_d.pow ℓ).fun_mul hC_d

/-- Exact hybrid-coordinate gradient dot product between two axisymmetric radial--`z` monomials
`(y 2)^ℓ₁ * A ‖y‖` and `(y 2)^ℓ₂ * B ‖y‖`. Only the powers `z^(ℓ₁ + ℓ₂)` and (when
`1 ≤ ℓ₁ ∧ 1 ≤ ℓ₂`) `z^(ℓ₁ + ℓ₂ - 2)` appear (`TDLPT-revised_v2.tex`, Figure 3
`fig:selection_rules`, lines 1080--1084). -/
theorem gradDot_radialMonomial {A B : ℝ → ℂ} {ℓ₁ ℓ₂ : ℕ} {r φ z : ℝ}
    (hr : 0 < r) (hz : |z| < r)
    (hA : DifferentiableAt ℝ A r) (hB : DifferentiableAt ℝ B r) :
    gradDot
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 2 : ℂ) ^ ℓ₁ * A ‖y‖)
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 2 : ℂ) ^ ℓ₂ * B ‖y‖)
        (hybridToCart r φ z) =
      (z : ℂ) ^ (ℓ₁ + ℓ₂) *
          (deriv A r * deriv B r +
            ((ℓ₂ : ℂ) * (deriv A r * B r) + (ℓ₁ : ℂ) * (A r * deriv B r)) / (r : ℂ)) +
        (if 1 ≤ ℓ₁ ∧ 1 ≤ ℓ₂ then
          (z : ℂ) ^ (ℓ₁ + ℓ₂ - 2) * (((ℓ₁ : ℂ) * (ℓ₂ : ℂ)) * (A r * B r))
        else 0) := by
  have hdA := differentiableAt_radialMonomial_cart (φ := φ) (ℓ := ℓ₁) hr hz hA
  have hdB := differentiableAt_radialMonomial_cart (φ := φ) (ℓ := ℓ₂) hr hz hB
  let U : ℝ → ℝ → ℂ := fun r' z' ↦ (z' : ℂ) ^ ℓ₁ * A r'
  let V : ℝ → ℝ → ℂ := fun r' z' ↦ (z' : ℂ) ^ ℓ₂ * B r'
  have hU : ∀ r' φ' z', 0 < r' → |z'| < r' →
      (hybridToCart r' φ' z' 2 : ℂ) ^ ℓ₁ * A ‖hybridToCart r' φ' z'‖ = U r' z' := by
    intro r' φ' z' _ hz'; rw [norm_hybridToCart hz'.le, hybridToCart_apply_two]
  have hV : ∀ r' φ' z', 0 < r' → |z'| < r' →
      (hybridToCart r' φ' z' 2 : ℂ) ^ ℓ₂ * B ‖hybridToCart r' φ' z'‖ = V r' z' := by
    intro r' φ' z' _ hz'; rw [norm_hybridToCart hz'.le, hybridToCart_apply_two]
  rw [gradDot_hybrid_axisymmetric hr hz hdA hdB hU hV]
  have hUr : deriv (fun r' ↦ U r' z) r = (z : ℂ) ^ ℓ₁ * deriv A r :=
    deriv_const_mul_field ((z : ℂ) ^ ℓ₁)
  have hVr : deriv (fun r' ↦ V r' z) r = (z : ℂ) ^ ℓ₂ * deriv B r :=
    deriv_const_mul_field ((z : ℂ) ^ ℓ₂)
  have hUz : deriv (fun z' ↦ U r z') z = (ℓ₁ : ℂ) * (z : ℂ) ^ (ℓ₁ - 1) * A r := by
    have hd : HasDerivAt (fun z' : ℝ ↦ (z' : ℂ) ^ ℓ₁ * A r)
        ((ℓ₁ : ℂ) * (z : ℂ) ^ (ℓ₁ - 1) * A r) z := by
      simpa using ((hasDerivAt_pow ℓ₁ (z : ℂ)).comp_ofReal).mul_const (A r)
    exact hd.deriv
  have hVz : deriv (fun z' ↦ V r z') z = (ℓ₂ : ℂ) * (z : ℂ) ^ (ℓ₂ - 1) * B r := by
    have hd : HasDerivAt (fun z' : ℝ ↦ (z' : ℂ) ^ ℓ₂ * B r)
        ((ℓ₂ : ℂ) * (z : ℂ) ^ (ℓ₂ - 1) * B r) z := by
      simpa using ((hasDerivAt_pow ℓ₂ (z : ℂ)).comp_ofReal).mul_const (B r)
    exact hd.deriv
  have hzp : ∀ ℓ : ℕ, (z : ℂ) * ((ℓ : ℂ) * (z : ℂ) ^ (ℓ - 1)) = (ℓ : ℂ) * (z : ℂ) ^ ℓ := by
    intro ℓ
    by_cases h0 : ℓ = 0
    · subst h0; simp
    · rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [hUr, hVr, hUz, hVz]
  have hmid1 : (z / r : ℂ) * ((z : ℂ) ^ ℓ₁ * deriv A r *
      ((ℓ₂ : ℂ) * (z : ℂ) ^ (ℓ₂ - 1) * B r)) =
      (z : ℂ) ^ (ℓ₁ + ℓ₂) * ((ℓ₂ : ℂ) * (deriv A r * B r) / (r : ℂ)) := by
    rw [show (z / r : ℂ) * ((z : ℂ) ^ ℓ₁ * deriv A r * ((ℓ₂ : ℂ) * (z : ℂ) ^ (ℓ₂ - 1) * B r)) =
      (z : ℂ) ^ ℓ₁ * ((z : ℂ) * ((ℓ₂ : ℂ) * (z : ℂ) ^ (ℓ₂ - 1))) *
        (deriv A r * B r / (r : ℂ)) by ring, hzp ℓ₂, pow_add]; ring
  have hmid2 : (z / r : ℂ) * (((ℓ₁ : ℂ) * (z : ℂ) ^ (ℓ₁ - 1) * A r) *
      ((z : ℂ) ^ ℓ₂ * deriv B r)) =
      (z : ℂ) ^ (ℓ₁ + ℓ₂) * ((ℓ₁ : ℂ) * (A r * deriv B r) / (r : ℂ)) := by
    rw [show (z / r : ℂ) * (((ℓ₁ : ℂ) * (z : ℂ) ^ (ℓ₁ - 1) * A r) * ((z : ℂ) ^ ℓ₂ * deriv B r)) =
      ((z : ℂ) * ((ℓ₁ : ℂ) * (z : ℂ) ^ (ℓ₁ - 1))) * (z : ℂ) ^ ℓ₂ *
        (A r * deriv B r / (r : ℂ)) by ring, hzp ℓ₁, pow_add]; ring
  rw [mul_add, hmid1, hmid2,
    show (z : ℂ) ^ ℓ₁ * deriv A r * ((z : ℂ) ^ ℓ₂ * deriv B r) =
      (z : ℂ) ^ (ℓ₁ + ℓ₂) * (deriv A r * deriv B r) by rw [pow_add]; ring]
  by_cases h12 : 1 ≤ ℓ₁ ∧ 1 ≤ ℓ₂
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h12 h]
    have hbot : ((ℓ₁ : ℂ) * (z : ℂ) ^ (ℓ₁ - 1) * A r) * ((ℓ₂ : ℂ) * (z : ℂ) ^ (ℓ₂ - 1) * B r) =
        (z : ℂ) ^ (ℓ₁ + ℓ₂ - 2) * (((ℓ₁ : ℂ) * (ℓ₂ : ℂ)) * (A r * B r)) := by
      rw [show ((ℓ₁ : ℂ) * (z : ℂ) ^ (ℓ₁ - 1) * A r) * ((ℓ₂ : ℂ) * (z : ℂ) ^ (ℓ₂ - 1) * B r) =
        ((z : ℂ) ^ (ℓ₁ - 1) * (z : ℂ) ^ (ℓ₂ - 1)) * (((ℓ₁ : ℂ) * (ℓ₂ : ℂ)) * (A r * B r)) by ring,
        ← pow_add, show (ℓ₁ - 1) + (ℓ₂ - 1) = ℓ₁ + ℓ₂ - 2 by omega]
    rw [hbot]
    field_simp [hrc]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h12]
    rcases (by omega : ℓ₁ = 0 ∨ ℓ₂ = 0) with rfl | rfl
    · simp; field_simp [hrc]
    · simp; field_simp [hrc]

/-- Dipolar selection rule (`Δℓ = ±1`, `TDLPT-revised_v2.tex`, Figure 3 `fig:selection_rules`):
pairing an angular-momentum `ℓ` monomial `(y 2)^ℓ * A ‖y‖` with a `p`-wave `(y 2) * B ‖y‖` yields
only `z^(ℓ + 1)` (and `z^(ℓ - 1)` when `1 ≤ ℓ`). -/
theorem gradDot_monomial_selection_rule {A B : ℝ → ℂ} (ℓ : ℕ) {r φ z : ℝ}
    (hr : 0 < r) (hz : |z| < r)
    (hA : DifferentiableAt ℝ A r) (hB : DifferentiableAt ℝ B r) :
    gradDot
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 2 : ℂ) ^ ℓ * A ‖y‖)
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 2 : ℂ) * B ‖y‖)
        (hybridToCart r φ z) =
      (z : ℂ) ^ (ℓ + 1) *
          (deriv A r * deriv B r +
            (deriv A r * B r + (ℓ : ℂ) * (A r * deriv B r)) / (r : ℂ)) +
        (if 1 ≤ ℓ then (z : ℂ) ^ (ℓ - 1) * ((ℓ : ℂ) * (A r * B r)) else 0) := by
  simpa using gradDot_radialMonomial (A := A) (B := B) (ℓ₁ := ℓ) (ℓ₂ := 1) (φ := φ) hr hz hA hB

/-- Radial-time coefficient of the `ℓ`-th angular-momentum component in the gradient dot product
of two `radialPhaseAnsatz` functions (`TDLPT-revised_v2.tex`, Figure 3 `fig:selection_rules`).
Independent of `z` and `φ`. -/
noncomputable def gradDotRadialCoeff (ψ₀_rad : ℝ → ℝ) (n₁ σ₁ : ℕ)
    (u₁ : ℕ → ℝ → ℝ → ℂ) (n₂ σ₂ : ℕ) (u₂ : ℕ → ℝ → ℝ → ℂ) (ℓ : ℕ) (r t : ℝ) : ℂ :=
  ((r : ℂ) ^ (ℓ + 1) * (ψ₀_rad r : ℂ)) *
    ∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1),
      (let ℓ₁ := 2 * k₁ + σ₁
      let ℓ₂ := 2 * k₂ + σ₂
      let A₁ : ℝ → ℂ := fun s ↦ u₁ ℓ₁ s t / ((s : ℂ) ^ (ℓ₁ + 1) * (ψ₀_rad s : ℂ))
      let A₂ : ℝ → ℂ := fun s ↦ u₂ ℓ₂ s t / ((s : ℂ) ^ (ℓ₂ + 1) * (ψ₀_rad s : ℂ))
      (if ℓ₁ + ℓ₂ = ℓ then
        deriv A₁ r * deriv A₂ r +
          (((ℓ₂ : ℂ) * (deriv A₁ r * A₂ r) + (ℓ₁ : ℂ) * (A₁ r * deriv A₂ r)) / (r : ℂ))
      else 0) +
      (if 1 ≤ ℓ₁ ∧ 1 ≤ ℓ₂ ∧ ℓ₁ + ℓ₂ - 2 = ℓ then
        ((ℓ₁ : ℂ) * (ℓ₂ : ℂ)) * (A₁ r * A₂ r)
      else 0))

theorem gradDotRadialCoeff_def (ψ₀_rad : ℝ → ℝ) (n₁ σ₁ : ℕ)
    (u₁ : ℕ → ℝ → ℝ → ℂ) (n₂ σ₂ : ℕ) (u₂ : ℕ → ℝ → ℝ → ℂ) :
    gradDotRadialCoeff ψ₀_rad n₁ σ₁ u₁ n₂ σ₂ u₂ = fun (ℓ : ℕ) (r t : ℝ) ↦
      ((r : ℂ) ^ (ℓ + 1) * (ψ₀_rad r : ℂ)) *
        ∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1),
          (let ℓ₁ := 2 * k₁ + σ₁
          let ℓ₂ := 2 * k₂ + σ₂
          let A₁ : ℝ → ℂ := fun s ↦ u₁ ℓ₁ s t / ((s : ℂ) ^ (ℓ₁ + 1) * (ψ₀_rad s : ℂ))
          let A₂ : ℝ → ℂ := fun s ↦ u₂ ℓ₂ s t / ((s : ℂ) ^ (ℓ₂ + 1) * (ψ₀_rad s : ℂ))
          (if ℓ₁ + ℓ₂ = ℓ then
            deriv A₁ r * deriv A₂ r +
              (((ℓ₂ : ℂ) * (deriv A₁ r * A₂ r) + (ℓ₁ : ℂ) * (A₁ r * deriv A₂ r)) / (r : ℂ))
          else 0) +
          (if 1 ≤ ℓ₁ ∧ 1 ≤ ℓ₂ ∧ ℓ₁ + ℓ₂ - 2 = ℓ then
            ((ℓ₁ : ℂ) * (ℓ₂ : ℂ)) * (A₁ r * A₂ r)
          else 0)) :=
  (rfl)

@[simp]
theorem gradDotRadialCoeff_apply (ψ₀_rad : ℝ → ℝ) (n₁ σ₁ : ℕ)
    (u₁ : ℕ → ℝ → ℝ → ℂ) (n₂ σ₂ : ℕ) (u₂ : ℕ → ℝ → ℝ → ℂ) (ℓ : ℕ) (r t : ℝ) :
    gradDotRadialCoeff ψ₀_rad n₁ σ₁ u₁ n₂ σ₂ u₂ ℓ r t =
      ((r : ℂ) ^ (ℓ + 1) * (ψ₀_rad r : ℂ)) *
        ∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1),
          (let ℓ₁ := 2 * k₁ + σ₁
          let ℓ₂ := 2 * k₂ + σ₂
          let A₁ : ℝ → ℂ := fun s ↦ u₁ ℓ₁ s t / ((s : ℂ) ^ (ℓ₁ + 1) * (ψ₀_rad s : ℂ))
          let A₂ : ℝ → ℂ := fun s ↦ u₂ ℓ₂ s t / ((s : ℂ) ^ (ℓ₂ + 1) * (ψ₀_rad s : ℂ))
          (if ℓ₁ + ℓ₂ = ℓ then
            deriv A₁ r * deriv A₂ r +
              (((ℓ₂ : ℂ) * (deriv A₁ r * A₂ r) + (ℓ₁ : ℂ) * (A₁ r * deriv A₂ r)) / (r : ℂ))
          else 0) +
          (if 1 ≤ ℓ₁ ∧ 1 ≤ ℓ₂ ∧ ℓ₁ + ℓ₂ - 2 = ℓ then
            ((ℓ₁ : ℂ) * (ℓ₂ : ℂ)) * (A₁ r * A₂ r)
          else 0)) :=
  (rfl)

private lemma differentiableAt_radialCoeff {ψ₀_rad : ℝ → ℝ} {u : ℕ → ℝ → ℝ → ℂ}
    {ℓ : ℕ} {r t : ℝ} (hr : 0 < r) (hψ₀_ne : ψ₀_rad r ≠ 0)
    (hψ₀_diff : DifferentiableAt ℝ ψ₀_rad r)
    (hu : DifferentiableAt ℝ (fun r' ↦ u ℓ r' t) r) :
    DifferentiableAt ℝ (fun s ↦ u ℓ s t / ((s : ℂ) ^ (ℓ + 1) * (ψ₀_rad s : ℂ))) r := by
  have hs_c : DifferentiableAt ℝ (fun s : ℝ ↦ (s : ℂ)) r :=
    Complex.ofRealCLM.differentiableAt.comp r differentiableAt_id
  have hψ_c : DifferentiableAt ℝ (fun s : ℝ ↦ (ψ₀_rad s : ℂ)) r :=
    Complex.ofRealCLM.differentiableAt.comp r hψ₀_diff
  have hden_ne : (r : ℂ) ^ (ℓ + 1) * (ψ₀_rad r : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne'))
      (Complex.ofReal_ne_zero.mpr hψ₀_ne)
  have hpow : DifferentiableAt ℝ (fun s : ℝ ↦ (s : ℂ) ^ (ℓ + 1)) r := hs_c.pow (ℓ + 1)
  have hinv : DifferentiableAt ℝ (fun s : ℝ ↦ ((s : ℂ) ^ (ℓ + 1) * (ψ₀_rad s : ℂ))⁻¹) r :=
    (hpow.fun_mul hψ_c).inv hden_ne
  simpa only [← div_eq_mul_inv] using hu.fun_mul hinv

private lemma sum_ite_parity_eq {N σ p : ℕ} (hp_mod : p % 2 = σ) (hp_le : p / 2 ≤ N)
    (c : ℂ) (z : ℝ) :
    (∑ k ∈ Finset.range (N + 1),
        (z : ℂ) ^ (2 * k + σ) * (if p = 2 * k + σ then c else 0)) =
      (z : ℂ) ^ p * c := by
  have hk_mem : p / 2 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hp_le)
  rw [Finset.sum_eq_single (p / 2)]
  · have heq : 2 * (p / 2) + σ = p := by omega
    rw [heq]; simp
  · intro k _ hk_ne
    have hne : p ≠ 2 * k + σ := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
  · intro h; exact absurd hk_mem h

/-- Selection-rule closure (`TDLPT-revised_v2.tex`, Figure 3 `fig:selection_rules`): the hybrid
gradient dot product of two `radialPhaseAnsatz` functions of parities `σ₁, σ₂ ∈ {0, 1}` and
orders `m₁ = 2 n₁ + σ₁`, `m₂ = 2 n₂ + σ₂` lies in the parity-`((m₁ + m₂) % 2)`,
degree-`≤ m₁ + m₂` `radialPhaseAnsatz` subspace with explicit `z`- and `φ`-independent
coefficient function `gradDotRadialCoeff`. -/
theorem gradDot_radialPhaseAnsatz_closed {ψ₀_rad : ℝ → ℝ}
    (n₁ σ₁ : ℕ) (hσ₁ : σ₁ = 0 ∨ σ₁ = 1) (u₁ : ℕ → ℝ → ℝ → ℂ)
    (n₂ σ₂ : ℕ) (hσ₂ : σ₂ = 0 ∨ σ₂ = 1) (u₂ : ℕ → ℝ → ℝ → ℂ)
    {r φ z t : ℝ} (hr : 0 < r) (hz : |z| < r)
    (hψ₀_ne : ψ₀_rad r ≠ 0) (hψ₀_diff : DifferentiableAt ℝ ψ₀_rad r)
    (hu₁ : ∀ k ≤ n₁, DifferentiableAt ℝ (fun r' ↦ u₁ (2 * k + σ₁) r' t) r)
    (hu₂ : ∀ k ≤ n₂, DifferentiableAt ℝ (fun r' ↦ u₂ (2 * k + σ₂) r' t) r) :
    gradDot
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ radialPhaseAnsatz ψ₀_rad n₁ σ₁ u₁ ‖y‖ (y 2) t)
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ radialPhaseAnsatz ψ₀_rad n₂ σ₂ u₂ ‖y‖ (y 2) t)
        (hybridToCart r φ z) =
      radialPhaseAnsatz ψ₀_rad ((2 * n₁ + σ₁ + (2 * n₂ + σ₂)) / 2)
        ((2 * n₁ + σ₁ + (2 * n₂ + σ₂)) % 2)
        (gradDotRadialCoeff ψ₀_rad n₁ σ₁ u₁ n₂ σ₂ u₂) r z t := by
  let x := hybridToCart r φ z
  have hnx : ‖x‖ = r := norm_hybridToCart hz.le
  have hx0 : x ≠ 0 := by rw [ne_eq, ← norm_eq_zero, hnx]; exact hr.ne'
  let A₁ : ℕ → ℝ → ℂ := fun k s ↦
    u₁ (2 * k + σ₁) s t / ((s : ℂ) ^ (2 * k + σ₁ + 1) * (ψ₀_rad s : ℂ))
  let A₂ : ℕ → ℝ → ℂ := fun k s ↦
    u₂ (2 * k + σ₂) s t / ((s : ℂ) ^ (2 * k + σ₂ + 1) * (ψ₀_rad s : ℂ))
  let F₁ : ℕ → EuclideanSpace ℝ (Fin 3) → ℂ := fun k y ↦
    (y 2 : ℂ) ^ (2 * k + σ₁) * A₁ k ‖y‖
  let F₂ : ℕ → EuclideanSpace ℝ (Fin 3) → ℂ := fun k y ↦
    (y 2 : ℂ) ^ (2 * k + σ₂) * A₂ k ‖y‖
  have hev₁ : (fun y ↦ radialPhaseAnsatz ψ₀_rad n₁ σ₁ u₁ ‖y‖ (y 2) t) =ᶠ[nhds x]
      fun y ↦ ∑ k ∈ Finset.range (n₁ + 1), F₁ k y := by
    filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
    rw [radialPhaseAnsatz_eq_sum ψ₀_rad n₁ σ₁ u₁ (norm_ne_zero_iff.mpr hy) (y 2) t]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [F₁, A₁]; ring
  have hev₂ : (fun y ↦ radialPhaseAnsatz ψ₀_rad n₂ σ₂ u₂ ‖y‖ (y 2) t) =ᶠ[nhds x]
      fun y ↦ ∑ k ∈ Finset.range (n₂ + 1), F₂ k y := by
    filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
    rw [radialPhaseAnsatz_eq_sum ψ₀_rad n₂ σ₂ u₂ (norm_ne_zero_iff.mpr hy) (y 2) t]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [F₂, A₂]; ring
  have hA₁ : ∀ k ∈ Finset.range (n₁ + 1), DifferentiableAt ℝ (A₁ k) r := fun k hk ↦
    differentiableAt_radialCoeff hr hψ₀_ne hψ₀_diff
      (hu₁ k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  have hA₂ : ∀ k ∈ Finset.range (n₂ + 1), DifferentiableAt ℝ (A₂ k) r := fun k hk ↦
    differentiableAt_radialCoeff hr hψ₀_ne hψ₀_diff
      (hu₂ k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  have hF₁ : ∀ k ∈ Finset.range (n₁ + 1), DifferentiableAt ℝ (F₁ k) x := fun k hk ↦
    differentiableAt_radialMonomial_cart (φ := φ) hr hz (hA₁ k hk)
  have hF₂ : ∀ k ∈ Finset.range (n₂ + 1), DifferentiableAt ℝ (F₂ k) x := fun k hk ↦
    differentiableAt_radialMonomial_cart (φ := φ) hr hz (hA₂ k hk)
  rw [gradDot_congr_eventuallyEq hev₁ hev₂,
    gradDot_sum_left (Finset.range (n₁ + 1)) F₁ _ x hF₁]
  have hsum_r : (∑ k₁ ∈ Finset.range (n₁ + 1), gradDot (F₁ k₁)
      (fun y ↦ ∑ k₂ ∈ Finset.range (n₂ + 1), F₂ k₂ y) x) =
      ∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1),
        gradDot (F₁ k₁) (F₂ k₂) x :=
    Finset.sum_congr rfl fun k₁ _ ↦
      gradDot_sum_right (Finset.range (n₂ + 1)) (F₁ k₁) F₂ x hF₂
  rw [hsum_r]
  let N := (2 * n₁ + σ₁ + (2 * n₂ + σ₂)) / 2
  let σ := (2 * n₁ + σ₁ + (2 * n₂ + σ₂)) % 2
  rw [radialPhaseAnsatz_eq_sum ψ₀_rad N σ _ hr.ne' z t]
  have hden_ne : ∀ ℓ : ℕ, (r : ℂ) ^ (ℓ + 1) * (ψ₀_rad r : ℂ) ≠ 0 := fun ℓ ↦
    mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne'))
      (Complex.ofReal_ne_zero.mpr hψ₀_ne)
  have hrhs :
      (∑ k ∈ Finset.range (N + 1),
          ((z : ℂ) ^ (2 * k + σ) / ((r : ℂ) ^ (2 * k + σ + 1) * (ψ₀_rad r : ℂ))) *
            gradDotRadialCoeff ψ₀_rad n₁ σ₁ u₁ n₂ σ₂ u₂ (2 * k + σ) r t) =
        ∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1),
          ((z : ℂ) ^ (2 * k₁ + σ₁ + (2 * k₂ + σ₂)) *
              (deriv (A₁ k₁) r * deriv (A₂ k₂) r +
                (((2 * k₂ + σ₂ : ℕ) : ℂ) * (deriv (A₁ k₁) r * A₂ k₂ r) +
                  ((2 * k₁ + σ₁ : ℕ) : ℂ) * (A₁ k₁ r * deriv (A₂ k₂) r)) / (r : ℂ)) +
            if 1 ≤ 2 * k₁ + σ₁ ∧ 1 ≤ 2 * k₂ + σ₂ then
              (z : ℂ) ^ (2 * k₁ + σ₁ + (2 * k₂ + σ₂) - 2) *
                ((((2 * k₁ + σ₁ : ℕ) : ℂ) * ((2 * k₂ + σ₂ : ℕ) : ℂ)) *
                  (A₁ k₁ r * A₂ k₂ r))
            else 0) := by
    have hcancel : ∀ k ∈ Finset.range (N + 1),
        ((z : ℂ) ^ (2 * k + σ) / ((r : ℂ) ^ (2 * k + σ + 1) * (ψ₀_rad r : ℂ))) *
            gradDotRadialCoeff ψ₀_rad n₁ σ₁ u₁ n₂ σ₂ u₂ (2 * k + σ) r t =
          ∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1),
            ((z : ℂ) ^ (2 * k + σ) *
                (if 2 * k₁ + σ₁ + (2 * k₂ + σ₂) = 2 * k + σ then
                  deriv (A₁ k₁) r * deriv (A₂ k₂) r +
                    (((2 * k₂ + σ₂ : ℕ) : ℂ) * (deriv (A₁ k₁) r * A₂ k₂ r) +
                      ((2 * k₁ + σ₁ : ℕ) : ℂ) * (A₁ k₁ r * deriv (A₂ k₂) r)) / (r : ℂ)
                else 0) +
              (z : ℂ) ^ (2 * k + σ) *
                (if 1 ≤ 2 * k₁ + σ₁ ∧ 1 ≤ 2 * k₂ + σ₂ ∧
                    2 * k₁ + σ₁ + (2 * k₂ + σ₂) - 2 = 2 * k + σ then
                  (((2 * k₁ + σ₁ : ℕ) : ℂ) * ((2 * k₂ + σ₂ : ℕ) : ℂ)) *
                    (A₁ k₁ r * A₂ k₂ r)
                else 0)) := by
      intro k _
      rw [gradDotRadialCoeff_apply, ← mul_assoc, div_mul_cancel₀ _ (hden_ne _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      dsimp only [A₁, A₂]; ring
    rw [Finset.sum_congr rfl hcancel, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
    have hk₁_le : k₁ ≤ n₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ hk₂ ↦ ?_
    have hk₂_le : k₂ ≤ n₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)
    rw [Finset.sum_add_distrib]
    have hmod_top : (2 * k₁ + σ₁ + (2 * k₂ + σ₂)) % 2 = σ := by
      rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl <;> omega
    have hle_top : (2 * k₁ + σ₁ + (2 * k₂ + σ₂)) / 2 ≤ N := by
      rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl <;> omega
    have htop := sum_ite_parity_eq hmod_top hle_top
      (deriv (A₁ k₁) r * deriv (A₂ k₂) r +
        (((2 * k₂ + σ₂ : ℕ) : ℂ) * (deriv (A₁ k₁) r * A₂ k₂ r) +
          ((2 * k₁ + σ₁ : ℕ) : ℂ) * (A₁ k₁ r * deriv (A₂ k₂) r)) / (r : ℂ)) z
    congr 1
    by_cases h12 : 1 ≤ 2 * k₁ + σ₁ ∧ 1 ≤ 2 * k₂ + σ₂
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h12 h]
      have hmod_bot : (2 * k₁ + σ₁ + (2 * k₂ + σ₂) - 2) % 2 = σ := by
        rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl <;> omega
      have hle_bot : (2 * k₁ + σ₁ + (2 * k₂ + σ₂) - 2) / 2 ≤ N := by
        rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl <;> omega
      have hbot := sum_ite_parity_eq hmod_bot hle_bot
        ((((2 * k₁ + σ₁ : ℕ) : ℂ) * ((2 * k₂ + σ₂ : ℕ) : ℂ)) * (A₁ k₁ r * A₂ k₂ r)) z
      convert hbot using 2 with k _
      simp only [h12, true_and]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h12]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hnot : ¬ (1 ≤ 2 * k₁ + σ₁ ∧ 1 ≤ 2 * k₂ + σ₂ ∧
          2 * k₁ + σ₁ + (2 * k₂ + σ₂) - 2 = 2 * k + σ) := fun h ↦ h12 ⟨h.1, h.2.1⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero]
  rw [hrhs]
  refine Finset.sum_congr rfl fun k₁ hk₁ ↦ Finset.sum_congr rfl fun k₂ hk₂ ↦ ?_
  exact gradDot_radialMonomial (φ := φ) hr hz (hA₁ k₁ hk₁) (hA₂ k₂ hk₂)

private lemma radialPhaseAnsatz_smul (ψ₀_rad : ℝ → ℝ) (n σ : ℕ) (c : ℂ)
    (u : ℕ → ℝ → ℝ → ℂ) (r z t : ℝ) :
    c * radialPhaseAnsatz ψ₀_rad n σ u r z t =
      radialPhaseAnsatz ψ₀_rad n σ (fun ℓ r' t' ↦ c * u ℓ r' t') r z t := by
  simp only [radialPhaseAnsatz_apply, Finset.mul_sum]
  ring_nf

private lemma radialPhaseAnsatz_sum {ι : Type*} (s : Finset ι) (ψ₀_rad : ℝ → ℝ) (n σ : ℕ)
    (U : ι → ℕ → ℝ → ℝ → ℂ) (r z t : ℝ) :
    (∑ i ∈ s, radialPhaseAnsatz ψ₀_rad n σ (U i) r z t) =
      radialPhaseAnsatz ψ₀_rad n σ (fun ℓ r' t' ↦ ∑ i ∈ s, U i ℓ r' t') r z t := by
  simp only [radialPhaseAnsatz_apply, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]

/-- Explicit `z`- and `φ`-independent radial coefficient function for the `(n + 2)`-th order
pseudopotential `Q_{n+2}` (`TDLPT-revised_v2.tex`, Figure 3 `fig:selection_rules`,
lines 1070--1094). -/
noncomputable def pseudopotentialRadialCoeff (ψ₀_rad : ℝ → ℝ) (n : ℕ)
    (u : ℕ → ℕ → ℝ → ℝ → ℂ) : ℕ → ℝ → ℝ → ℂ :=
  fun ℓ r' t' ↦ -(1 / 2 : ℂ) * ∑ k ∈ Finset.Icc 1 (n + 1),
    gradDotRadialCoeff ψ₀_rad ((n + 2 - k) / 2) ((n + 2 - k) % 2) (u (n + 2 - k))
      (k / 2) (k % 2) (u k) ℓ r' t'

/-- Definitional unfolding of `pseudopotentialRadialCoeff`. -/
theorem pseudopotentialRadialCoeff_def (ψ₀_rad : ℝ → ℝ) (n : ℕ)
    (u : ℕ → ℕ → ℝ → ℝ → ℂ) :
    pseudopotentialRadialCoeff ψ₀_rad n u = fun ℓ r' t' ↦
      -(1 / 2 : ℂ) * ∑ k ∈ Finset.Icc 1 (n + 1),
        gradDotRadialCoeff ψ₀_rad ((n + 2 - k) / 2) ((n + 2 - k) % 2) (u (n + 2 - k))
          (k / 2) (k % 2) (u k) ℓ r' t' :=
  (rfl)

/-- Pointwise evaluation of `pseudopotentialRadialCoeff`. -/
theorem pseudopotentialRadialCoeff_apply (ψ₀_rad : ℝ → ℝ) (n : ℕ)
    (u : ℕ → ℕ → ℝ → ℝ → ℂ) (ℓ : ℕ) (r' t' : ℝ) :
    pseudopotentialRadialCoeff ψ₀_rad n u ℓ r' t' =
      -(1 / 2 : ℂ) * ∑ k ∈ Finset.Icc 1 (n + 1),
        gradDotRadialCoeff ψ₀_rad ((n + 2 - k) / 2) ((n + 2 - k) % 2) (u (n + 2 - k))
          (k / 2) (k % 2) (u k) ℓ r' t' :=
  (rfl)

/-- Closure of the higher-order pseudopotentials `Q_m` (`m ≥ 2`, `TDLPT-revised_v2.tex`, Figure 3
`fig:selection_rules`, lines 1070--1094): if each lower-order correction `Φ_j` (`1 ≤ j ≤ m - 1`)
has the parity-and-degree structure `radialPhaseAnsatz ψ₀_rad (j / 2) (j % 2) (u j)`, then `Q_m`
at `m = n + 2` also lies in the parity-`((n + 2) % 2)`, degree-`≤ n + 2` `radialPhaseAnsatz`
subspace with the explicit `z`- and `φ`-independent coefficient function
`pseudopotentialRadialCoeff ψ₀_rad n u`. -/
theorem pseudopotential_radialPhaseAnsatz_closed (V_int : EuclideanSpace ℝ (Fin 3) → ℝ → ℂ)
    (ψ₀_rad : ℝ → ℝ) (n : ℕ) (u : ℕ → ℕ → ℝ → ℝ → ℂ)
    {r φ z t : ℝ} (hr : 0 < r) (hz : |z| < r)
    (hψ₀_ne : ψ₀_rad r ≠ 0) (hψ₀_diff : DifferentiableAt ℝ ψ₀_rad r)
    (hu : ∀ j ∈ Finset.Icc 1 (n + 1), ∀ k ≤ j / 2,
      DifferentiableAt ℝ (fun r' ↦ u j (2 * k + j % 2) r' t) r) :
    pseudopotential V_int
        (fun m y s ↦ radialPhaseAnsatz ψ₀_rad (m / 2) (m % 2) (u m) ‖y‖ (y 2) s)
        (n + 2) (hybridToCart r φ z) t =
      radialPhaseAnsatz ψ₀_rad ((n + 2) / 2) ((n + 2) % 2)
        (pseudopotentialRadialCoeff ψ₀_rad n u) r z t := by
  rw [pseudopotential_add_two]
  have hterm : ∀ k ∈ Finset.Icc 1 (n + 1),
      gradDot
          (fun y ↦ radialPhaseAnsatz ψ₀_rad ((n + 2 - k) / 2) ((n + 2 - k) % 2)
            (u (n + 2 - k)) ‖y‖ (y 2) t)
          (fun y ↦ radialPhaseAnsatz ψ₀_rad (k / 2) (k % 2) (u k) ‖y‖ (y 2) t)
          (hybridToCart r φ z) =
        radialPhaseAnsatz ψ₀_rad ((n + 2) / 2) ((n + 2) % 2)
          (gradDotRadialCoeff ψ₀_rad ((n + 2 - k) / 2) ((n + 2 - k) % 2) (u (n + 2 - k))
            (k / 2) (k % 2) (u k)) r z t := by
    intro k hk
    have hk_mem := Finset.mem_Icc.mp hk
    have hk1 : n + 2 - k ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hm_eq : 2 * ((n + 2 - k) / 2) + (n + 2 - k) % 2 + (2 * (k / 2) + k % 2) = n + 2 := by
      omega
    have hcl := gradDot_radialPhaseAnsatz_closed (φ := φ)
      ((n + 2 - k) / 2) ((n + 2 - k) % 2) (Nat.mod_two_eq_zero_or_one _) (u (n + 2 - k))
      (k / 2) (k % 2) (Nat.mod_two_eq_zero_or_one _) (u k)
      hr hz hψ₀_ne hψ₀_diff (hu (n + 2 - k) hk1) (hu k hk)
    simpa only [hm_eq] using hcl
  rw [Finset.sum_congr rfl hterm, radialPhaseAnsatz_sum, radialPhaseAnsatz_smul]
  rfl

end SelectionRuleClosure

end Papers.arxiv_2604_14812
