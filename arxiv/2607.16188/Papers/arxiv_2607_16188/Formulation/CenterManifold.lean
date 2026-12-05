module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pearson W. Miller, "Optimal control of
   symmetry-breaking dynamics near criticality", arXiv:2607.16188,
   https://arxiv.org/abs/2607.16188. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16188.Formulation.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Optimal Control Near Pitchfork Criticality: Assumptions and Center-Manifold Flow

Formalization of Section 2.1 (bifurcation, pitchfork degeneracy, controllability, locality,
center-manifold coefficients, $\mathbb{Z}_2$-equivariance, and unforced gradient-flow dissipation)
of Pearson W. Miller, *"Optimal control of symmetry-breaking dynamics near criticality"*
(`arXiv:2607.16188`):

- Critical bifurcation and pitchfork degeneracy predicates (`IsCriticalJacobian`,
  `IsPitchforkDegeneracy`, `IsCriticalControllable`, `IsLocalCriticalData`).
- Reduced normal-form coefficients (`centerManifoldMu`, `centerManifoldNu`), spectral expansions
  over stable complex eigenmodes, and equivalence between $\mu$ and eigenvalue crossing speed
  (`centerManifoldMu_eq_crossingSpeed`).
- $\mathbb{Z}_2$-equivariant symmetry enforcement of pitchfork degeneracy
  (`pitchfork_degeneracy_of_z2_equivariant`) and unforced pitchfork energy dissipation
  (`V_pitchfork`, `V_pitchfork_antitone_along_solution`).

## Source correspondence

- `sec2_preliminaries.tex`: `\label{assump:bifurcation}`, `\label{assump:diag}`
  (`IsCriticalJacobian`), `\label{assump:pitchfork}` (`IsPitchforkDegeneracy`, `centerManifoldMu`,
  `centerManifoldNu`), `\label{assump:control}` (`IsCriticalControllable`,
  `criticalControlCoupling`), `\label{assump:locality}` (`IsLocalCriticalData`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2607_16188

/-! ### Section 2.1 (cont.): Bifurcation, Pitchfork, Controllability, and Gradient Flow -/

section AssumptionsAndFlow

variable {n m : ℕ}

/-- Critical bifurcation and complex diagonalizability conditions on `(r, c_ss)`. -/
def IsCriticalJacobian [NeZero n]
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (c_ss : ℝ → EuclideanSpace ℝ (Fin n)) (v_c w_c : EuclideanSpace ℝ (Fin n)) : Prop :=
  c_ss 0 = 0 ∧ (∀ᶠ eps in 𝓝 (0 : ℝ), r (c_ss eps) 0 eps = 0) ∧
    DifferentiableAt ℝ c_ss 0 ∧ DifferentiableAt ℝ (fun c ↦ r c 0 0) 0 ∧
    DifferentiableAt ℝ (fun eps ↦ fderiv ℝ (fun c ↦ r c 0 eps) (c_ss eps)) 0 ∧
    ‖v_c‖ = 1 ∧ inner ℝ w_c v_c = 1 ∧
    jacobianAtOrigin r *ᵥ WithLp.ofLp v_c = 0 ∧
    WithLp.ofLp w_c ᵥ* jacobianAtOrigin r = 0 ∧
    WithLp.ofLp w_c ⬝ᵥ (crossingJacobianDeriv r c_ss *ᵥ WithLp.ofLp v_c) ≠ 0 ∧
    ∃ (lam : Fin n → ℂ) (v w : Fin n → Fin n → ℂ),
      lam 0 = 0 ∧ v 0 = (fun i ↦ (v_c i : ℂ)) ∧ w 0 = (fun i ↦ (w_c i : ℂ)) ∧
      IsBiorthogonalEigenpairs (jacobianAtOrigin r) lam v w ∧
      ∀ k : Fin n, k ≠ 0 → (lam k).re < 0

lemma isCriticalJacobian_def [NeZero n]
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (c_ss : ℝ → EuclideanSpace ℝ (Fin n)) (v_c w_c : EuclideanSpace ℝ (Fin n)) :
    IsCriticalJacobian r c_ss v_c w_c =
      (c_ss 0 = 0 ∧ (∀ᶠ eps in 𝓝 (0 : ℝ), r (c_ss eps) 0 eps = 0) ∧
        DifferentiableAt ℝ c_ss 0 ∧ DifferentiableAt ℝ (fun c ↦ r c 0 0) 0 ∧
        DifferentiableAt ℝ (fun eps ↦ fderiv ℝ (fun c ↦ r c 0 eps) (c_ss eps)) 0 ∧
        ‖v_c‖ = 1 ∧ inner ℝ w_c v_c = 1 ∧
        jacobianAtOrigin r *ᵥ WithLp.ofLp v_c = 0 ∧
        WithLp.ofLp w_c ᵥ* jacobianAtOrigin r = 0 ∧
        WithLp.ofLp w_c ⬝ᵥ (crossingJacobianDeriv r c_ss *ᵥ WithLp.ofLp v_c) ≠ 0 ∧
        ∃ (lam : Fin n → ℂ) (v w : Fin n → Fin n → ℂ),
          lam 0 = 0 ∧ v 0 = (fun i ↦ (v_c i : ℂ)) ∧ w 0 = (fun i ↦ (w_c i : ℂ)) ∧
          IsBiorthogonalEigenpairs (jacobianAtOrigin r) lam v w ∧
          ∀ k : Fin n, k ≠ 0 → (lam k).re < 0) := rfl

private lemma inner_real_eq_complex_dot {a b : EuclideanSpace ℝ (Fin n)} :
    ((inner ℝ a b : ℝ) : ℂ) = (fun i ↦ (a i : ℂ)) ⬝ᵥ (fun i ↦ (b i : ℂ)) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm,
    Complex.ofReal_sum, Complex.ofReal_mul]

private lemma real_eq_smul_of_complex_coord {x u z : EuclideanSpace ℝ (Fin n)}
    {uC : Fin n → ℂ} (huC : uC = fun i ↦ (u i : ℂ))
    (hxC : (fun i ↦ (x i : ℂ)) = ((inner ℝ z x : ℝ) : ℂ) • uC) :
    x = inner ℝ z x • u := by
  ext i
  have hi := congrFun hxC i
  rw [huC] at hi
  simpa only [Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_inj,
    WithLp.ofLp_smul] using hi

theorem IsCriticalJacobian.mem_ker_iff [NeZero n]
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c_ss : ℝ → EuclideanSpace ℝ (Fin n)} {v_c w_c : EuclideanSpace ℝ (Fin n)}
    (hcrit : IsCriticalJacobian r c_ss v_c w_c) (x : EuclideanSpace ℝ (Fin n)) :
    jacobianAtOrigin r *ᵥ WithLp.ofLp x = 0 ↔ x ∈ ℝ ∙ v_c := by
  constructor
  · intro hx
    obtain ⟨lam, v, w, _, hv0, hw0, ⟨_, hbio, _, hwe⟩, hneg⟩ := hcrit.2.2.2.2.2.2.2.2.2.2
    let xC : Fin n → ℂ := fun i ↦ (x i : ℂ)
    have hAx : (jacobianAtOrigin r).map (algebraMap ℝ ℂ) *ᵥ xC = 0 := by
      ext i; have hi := congrFun hx i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, xC,
        Pi.zero_apply] at hi ⊢
      simpa only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_eq_zero] using hi
    have hkill : ∀ k : Fin n, k ≠ 0 → w k ⬝ᵥ xC = 0 := fun k hk ↦ by
      have hne : lam k ≠ 0 := fun h0 ↦ by have := hneg k hk; rw [h0] at this; simp at this
      have hmul : lam k * (w k ⬝ᵥ xC) = 0 := by
        calc lam k * (w k ⬝ᵥ xC) = (lam k • w k) ⬝ᵥ xC := by rw [smul_dotProduct, smul_eq_mul]
          _ = (w k ᵥ* (jacobianAtOrigin r).map (algebraMap ℝ ℂ)) ⬝ᵥ xC := by rw [hwe k]
          _ = w k ⬝ᵥ ((jacobianAtOrigin r).map (algebraMap ℝ ℂ) *ᵥ xC) :=
              (Matrix.dotProduct_mulVec _ _ _).symm
          _ = 0 := by rw [hAx, dotProduct_zero]
      exact (mul_eq_zero.mp hmul).resolve_left hne
    have hxC : xC = ((inner ℝ w_c x : ℝ) : ℂ) • v 0 := by
      rw [(spectral_expansion_of_biorthogonal hbio xC).1, Finset.sum_eq_single 0]
      · rw [hw0, inner_real_eq_complex_dot]
      · intro k _ hk; rw [hkill k hk, zero_smul]
      · simp
    exact Submodule.mem_span_singleton.mpr ⟨inner ℝ w_c x,
      (real_eq_smul_of_complex_coord hv0 hxC).symm⟩
  · intro hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, hcrit.2.2.2.2.2.2.2.1, smul_zero]

theorem IsCriticalJacobian.mem_ker_transpose_iff [NeZero n]
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c_ss : ℝ → EuclideanSpace ℝ (Fin n)} {v_c w_c : EuclideanSpace ℝ (Fin n)}
    (hcrit : IsCriticalJacobian r c_ss v_c w_c) (y : EuclideanSpace ℝ (Fin n)) :
    WithLp.ofLp y ᵥ* jacobianAtOrigin r = 0 ↔ y ∈ ℝ ∙ w_c := by
  constructor
  · intro hy
    obtain ⟨lam, v, w, _, hv0, hw0, ⟨_, hbio, hve, _⟩, hneg⟩ := hcrit.2.2.2.2.2.2.2.2.2.2
    let yC : Fin n → ℂ := fun i ↦ (y i : ℂ)
    have hyA : yC ᵥ* (jacobianAtOrigin r).map (algebraMap ℝ ℂ) = 0 := by
      ext j; have hj := congrFun hy j
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, yC,
        Pi.zero_apply] at hj ⊢
      simpa only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_eq_zero] using hj
    have hkill : ∀ k : Fin n, k ≠ 0 → yC ⬝ᵥ v k = 0 := fun k hk ↦ by
      have hne : lam k ≠ 0 := fun h0 ↦ by have := hneg k hk; rw [h0] at this; simp at this
      have hmul : lam k * (yC ⬝ᵥ v k) = 0 := by
        calc lam k * (yC ⬝ᵥ v k) = yC ⬝ᵥ (lam k • v k) := by rw [dotProduct_smul, smul_eq_mul]
          _ = yC ⬝ᵥ ((jacobianAtOrigin r).map (algebraMap ℝ ℂ) *ᵥ v k) := by rw [hve k]
          _ = (yC ᵥ* (jacobianAtOrigin r).map (algebraMap ℝ ℂ)) ⬝ᵥ v k :=
              Matrix.dotProduct_mulVec _ _ _
          _ = 0 := by rw [hyA, zero_dotProduct]
      exact (mul_eq_zero.mp hmul).resolve_left hne
    have hyC : yC = ((inner ℝ v_c y : ℝ) : ℂ) • w 0 := by
      rw [(spectral_expansion_of_biorthogonal hbio yC).2, Finset.sum_eq_single 0]
      · rw [hv0, ← inner_real_eq_complex_dot, real_inner_comm]
      · intro k _ hk; rw [hkill k hk, zero_smul]
      · simp
    exact Submodule.mem_span_singleton.mpr ⟨inner ℝ v_c y,
      (real_eq_smul_of_complex_coord hw0 hyC).symm⟩
  · intro hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [WithLp.ofLp_smul, Matrix.smul_vecMul, hcrit.2.2.2.2.2.2.2.2.1, smul_zero]

/-- On `{z | inner ℝ w_c z = 0}`, the critical Jacobian `A₀` is bijective. -/
theorem IsCriticalJacobian.existsUnique_reducedInv [NeZero n]
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c_ss : ℝ → EuclideanSpace ℝ (Fin n)} {v_c w_c : EuclideanSpace ℝ (Fin n)}
    (hcrit : IsCriticalJacobian r c_ss v_c w_c)
    {x : EuclideanSpace ℝ (Fin n)} (hx : inner ℝ w_c x = 0) :
    ∃! y : EuclideanSpace ℝ (Fin n), inner ℝ w_c y = 0 ∧
      WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp y) = x := by
  have hinner_A : ∀ y : EuclideanSpace ℝ (Fin n),
      inner ℝ w_c (WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp y)) = 0 := fun y ↦ by
    have hdot : ∀ a b : EuclideanSpace ℝ (Fin n), inner ℝ a b = WithLp.ofLp a ⬝ᵥ WithLp.ofLp b :=
      fun a b ↦ by simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [hdot, Matrix.dotProduct_mulVec, hcrit.2.2.2.2.2.2.2.2.1, zero_dotProduct]
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun y ↦ WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp y) + (inner ℝ w_c y) • v_c
      map_add' := fun y z ↦ by
        ext i; simp [Matrix.mulVec_add, inner_add_right, add_smul]; ring
      map_smul' := fun c y ↦ by
        ext i; simp [Matrix.mulVec_smul, inner_smul_right, mul_smul] }
  have hT_app : ∀ z : EuclideanSpace ℝ (Fin n),
      T z = WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp z) + (inner ℝ w_c z) • v_c :=
    fun _ ↦ rfl
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hw_pair := congrArg (inner ℝ w_c) hy
    rw [hT_app, inner_add_right, hinner_A y, zero_add, inner_smul_right, hcrit.2.2.2.2.2.2.1,
      mul_one, inner_zero_right] at hw_pair
    have hAy : jacobianAtOrigin r *ᵥ WithLp.ofLp y = 0 := by
      have hy0 : WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp y) = 0 := by
        simpa [hT_app, hw_pair] using hy
      exact congrArg WithLp.ofLp hy0
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp ((hcrit.mem_ker_iff y).mp hAy)
    rw [← ha, inner_smul_right, hcrit.2.2.2.2.2.2.1, mul_one] at hw_pair
    rw [← ha, hw_pair, zero_smul]
  have hsurj : Function.Surjective T := LinearMap.surjective_of_injective hinj
  obtain ⟨y, hy⟩ := hsurj x
  have hy_orth : inner ℝ w_c y = 0 := by
    have hp := congrArg (inner ℝ w_c) hy
    rw [hT_app, inner_add_right, hinner_A y, zero_add, inner_smul_right, hcrit.2.2.2.2.2.2.1,
      mul_one, hx] at hp
    exact hp
  have hy_sol : WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp y) = x := by
    simpa [hT_app, hy_orth] using hy
  refine ⟨y, ⟨hy_orth, hy_sol⟩, ?_⟩
  rintro y' ⟨hy'1, hy'2⟩
  exact hinj (by rw [hT_app, hy'1, hy'2, zero_smul, add_zero, hy])

/-- Fredholm alternative for `jacobianAtOrigin r`. -/
theorem IsCriticalJacobian.fredholm_iff [NeZero n]
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c_ss : ℝ → EuclideanSpace ℝ (Fin n)} {v_c w_c : EuclideanSpace ℝ (Fin n)}
    (hcrit : IsCriticalJacobian r c_ss v_c w_c) (x : EuclideanSpace ℝ (Fin n)) :
    (∃ y : EuclideanSpace ℝ (Fin n),
      WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp y) = x) ↔ inner ℝ w_c x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    have hdot : ∀ a b : EuclideanSpace ℝ (Fin n), inner ℝ a b = WithLp.ofLp a ⬝ᵥ WithLp.ofLp b :=
      fun a b ↦ by simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [hdot, Matrix.dotProduct_mulVec, hcrit.2.2.2.2.2.2.2.2.1, zero_dotProduct]
  · intro hx; obtain ⟨y, ⟨_, hy⟩, _⟩ := hcrit.existsUnique_reducedInv hx; exact ⟨y, hy⟩

/-- Canonical reduced-space inverse `A₀⁻¹ x` on `{y | inner ℝ w_c y = 0}`. -/
noncomputable def reducedJacobianSolve (A : Matrix (Fin n) (Fin n) ℝ)
    (w_c x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact if h : ∃! y : EuclideanSpace ℝ (Fin n),
      inner ℝ w_c y = 0 ∧ WithLp.toLp 2 (A *ᵥ WithLp.ofLp y) = x
    then Classical.choose h.exists else 0

lemma reducedJacobianSolve_spec [NeZero n]
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c_ss : ℝ → EuclideanSpace ℝ (Fin n)} {v_c w_c : EuclideanSpace ℝ (Fin n)}
    (hcrit : IsCriticalJacobian r c_ss v_c w_c)
    {x : EuclideanSpace ℝ (Fin n)} (hx : inner ℝ w_c x = 0) :
    let y := reducedJacobianSolve (jacobianAtOrigin r) w_c x
    inner ℝ w_c y = 0 ∧ WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp y) = x := by
  classical
  have hex := hcrit.existsUnique_reducedInv hx
  dsimp only [reducedJacobianSolve]
  split_ifs with h
  · exact Classical.choose_spec h.exists
  · exact absurd hex h

lemma reducedJacobianSolve_unique [NeZero n]
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c_ss : ℝ → EuclideanSpace ℝ (Fin n)} {v_c w_c : EuclideanSpace ℝ (Fin n)}
    (hcrit : IsCriticalJacobian r c_ss v_c w_c)
    {x y : EuclideanSpace ℝ (Fin n)} (hy0 : inner ℝ w_c y = 0)
    (hy : WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp y) = x) :
    y = reducedJacobianSolve (jacobianAtOrigin r) w_c x := by
  have hx := (hcrit.fredholm_iff x).mp ⟨y, hy⟩
  obtain ⟨_, _, huniq⟩ := hcrit.existsUnique_reducedInv hx
  exact (huniq y ⟨hy0, hy⟩).trans (huniq _ (reducedJacobianSolve_spec hcrit hx)).symm

/-- Spectral expansion of `reducedJacobianSolve` in any complex biorthogonal eigenbasis. -/
theorem reducedJacobianSolve_eq_complex_sum [NeZero n]
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c_ss : ℝ → EuclideanSpace ℝ (Fin n)} {v_c w_c : EuclideanSpace ℝ (Fin n)}
    (hcrit : IsCriticalJacobian r c_ss v_c w_c)
    {lam : Fin n → ℂ} {v w : Fin n → Fin n → ℂ}
    (hw0 : w 0 = fun i ↦ (w_c i : ℂ)) (hbio : IsBiorthogonalEigenpairs (jacobianAtOrigin r) lam v w)
    (hneg : ∀ k : Fin n, k ≠ 0 → (lam k).re < 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : inner ℝ w_c x = 0) :
    (fun i ↦ (reducedJacobianSolve (jacobianAtOrigin r) w_c x i : ℂ)) =
      ∑ k ∈ Finset.univ.erase (0 : Fin n), ((w k ⬝ᵥ fun i ↦ (x i : ℂ)) / lam k) • v k := by
  let y := reducedJacobianSolve (jacobianAtOrigin r) w_c x
  obtain ⟨hy0, hyA⟩ := reducedJacobianSolve_spec hcrit hx
  let yC : Fin n → ℂ := fun i ↦ (y i : ℂ)
  let xC : Fin n → ℂ := fun i ↦ (x i : ℂ)
  have hAy : (jacobianAtOrigin r).map (algebraMap ℝ ℂ) *ᵥ yC = xC := by
    ext i; have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hyA
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, yC, xC] at hi ⊢
    simpa only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_inj] using hi
  have hw0_y : w 0 ⬝ᵥ yC = 0 := by
    rw [hw0, ← inner_real_eq_complex_dot, hy0, Complex.ofReal_zero]
  have hwk_y : ∀ k : Fin n, k ≠ 0 → w k ⬝ᵥ yC = (w k ⬝ᵥ xC) / lam k := fun k hk ↦ by
    have hne : lam k ≠ 0 := fun h0 ↦ by have := hneg k hk; rw [h0] at this; simp at this
    have hmul : lam k * (w k ⬝ᵥ yC) = w k ⬝ᵥ xC := by
      calc lam k * (w k ⬝ᵥ yC) = (lam k • w k) ⬝ᵥ yC := by rw [smul_dotProduct, smul_eq_mul]
        _ = (w k ᵥ* (jacobianAtOrigin r).map (algebraMap ℝ ℂ)) ⬝ᵥ yC := by rw [hbio.2.2.2 k]
        _ = w k ⬝ᵥ ((jacobianAtOrigin r).map (algebraMap ℝ ℂ) *ᵥ yC) :=
            (Matrix.dotProduct_mulVec _ _ _).symm
        _ = w k ⬝ᵥ xC := by rw [hAy]
    exact eq_div_of_mul_eq hne (by rw [mul_comm]; exact hmul)
  change yC = _
  rw [(spectral_expansion_of_biorthogonal hbio.2.1 yC).1,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n)), hw0_y, zero_smul, zero_add]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [hwk_y k (Finset.ne_of_mem_erase hk)]

/-- Complex-linear extension of a real continuous linear map on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def complexApplyCLM
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ (L (WithLp.toLp 2 fun j ↦ (z j).re) i : ℂ) +
    Complex.I * (L (WithLp.toLp 2 fun j ↦ (z j).im) i : ℂ)

private lemma complexApplyCLM_ofReal
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n)) :
    complexApplyCLM L (fun i ↦ (y i : ℂ)) = fun i ↦ (L y i : ℂ) := by
  ext i
  have hzero : WithLp.toLp 2 (fun _ : Fin n ↦ (0 : ℝ)) = 0 := rfl
  simp [complexApplyCLM, hzero]

private lemma complexApplyCLM_add
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (z₁ z₂ : Fin n → ℂ) :
    complexApplyCLM L (z₁ + z₂) = complexApplyCLM L z₁ + complexApplyCLM L z₂ := by
  ext i
  have hre : (WithLp.toLp 2 fun j ↦ (z₁ j + z₂ j).re) =
      WithLp.toLp 2 (fun j ↦ (z₁ j).re) + WithLp.toLp 2 (fun j ↦ (z₂ j).re) := by ext j; simp
  have him : (WithLp.toLp 2 fun j ↦ (z₁ j + z₂ j).im) =
      WithLp.toLp 2 (fun j ↦ (z₁ j).im) + WithLp.toLp 2 (fun j ↦ (z₂ j).im) := by ext j; simp
  dsimp only [complexApplyCLM, Pi.add_apply]
  rw [hre, him, map_add, map_add]
  simp only [PiLp.add_apply, Complex.ofReal_add]
  ring

private lemma complexApplyCLM_smul
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (c : ℂ) (z : Fin n → ℂ) :
    complexApplyCLM L (c • z) = c • complexApplyCLM L z := by
  ext i
  have hre : (WithLp.toLp 2 fun j ↦ (c * z j).re) =
      c.re • WithLp.toLp 2 (fun j ↦ (z j).re) - c.im • WithLp.toLp 2 (fun j ↦ (z j).im) := by
    ext j; simp [Complex.mul_re, sub_eq_add_neg]
  have him : (WithLp.toLp 2 fun j ↦ (c * z j).im) =
      c.re • WithLp.toLp 2 (fun j ↦ (z j).im) + c.im • WithLp.toLp 2 (fun j ↦ (z j).re) := by
    ext j; simp [Complex.mul_im]
  dsimp only [complexApplyCLM, Pi.smul_apply, smul_eq_mul]
  rw [hre, him, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_mul]
  apply Complex.ext
  · simp
  · simp

private lemma complexApplyCLM_sum {ι : Type*}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (s : Finset ι) (f : ι → Fin n → ℂ) :
    complexApplyCLM L (∑ k ∈ s, f k) = ∑ k ∈ s, complexApplyCLM L (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext i
    have hzero : WithLp.toLp 2 (fun _ : Fin n ↦ (0 : ℝ)) = 0 := rfl
    simp [complexApplyCLM, hzero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, complexApplyCLM_add, ih]

/-- Reduced center-manifold linear-growth coefficient `μ` at criticality. -/
noncomputable def centerManifoldMu
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (v_c w_c : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ w_c (paramStateDerivAtOrigin r v_c +
    secondStateDerivAtOrigin r v_c
      (reducedJacobianSolve (jacobianAtOrigin r) w_c (-paramDerivAtOrigin r)))

lemma centerManifoldMu_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (v_c w_c : EuclideanSpace ℝ (Fin n)) :
    centerManifoldMu r v_c w_c =
      inner ℝ w_c (paramStateDerivAtOrigin r v_c +
        secondStateDerivAtOrigin r v_c
          (reducedJacobianSolve (jacobianAtOrigin r) w_c (-paramDerivAtOrigin r))) := rfl

/-- Reduced center-manifold cubic coefficient `ν` at criticality. -/
noncomputable def centerManifoldNu
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (v_c w_c : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 6 : ℝ) * inner ℝ w_c (thirdStateDerivAtOrigin r v_c v_c v_c) +
    inner ℝ w_c (secondStateDerivAtOrigin r v_c
      (reducedJacobianSolve (jacobianAtOrigin r) w_c
        (-(1 / 2 : ℝ) • secondStateDerivAtOrigin r v_c v_c)))

lemma centerManifoldNu_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (v_c w_c : EuclideanSpace ℝ (Fin n)) :
    centerManifoldNu r v_c w_c =
      (1 / 6 : ℝ) * inner ℝ w_c (thirdStateDerivAtOrigin r v_c v_c v_c) +
        inner ℝ w_c (secondStateDerivAtOrigin r v_c
          (reducedJacobianSolve (jacobianAtOrigin r) w_c
            (-(1 / 2 : ℝ) • secondStateDerivAtOrigin r v_c v_c))) := rfl

/-- Spectral expansion of `centerManifoldMu` over stable complex eigenmodes. -/
theorem centerManifoldMu_eq_sum [NeZero n]
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c_ss : ℝ → EuclideanSpace ℝ (Fin n)} {v_c w_c : EuclideanSpace ℝ (Fin n)}
    (hcrit : IsCriticalJacobian r c_ss v_c w_c) (hpe : inner ℝ w_c (paramDerivAtOrigin r) = 0)
    {lam : Fin n → ℂ} {v w : Fin n → Fin n → ℂ}
    (hw0 : w 0 = fun i ↦ (w_c i : ℂ)) (hbio : IsBiorthogonalEigenpairs (jacobianAtOrigin r) lam v w)
    (hneg : ∀ k : Fin n, k ≠ 0 → (lam k).re < 0) :
    (centerManifoldMu r v_c w_c : ℂ) =
      (inner ℝ w_c (paramStateDerivAtOrigin r v_c) : ℂ) -
        ∑ k ∈ Finset.univ.erase (0 : Fin n),
          ((w k ⬝ᵥ fun i ↦ (paramDerivAtOrigin r i : ℂ)) *
            (w 0 ⬝ᵥ complexApplyCLM (secondStateDerivAtOrigin r v_c) (v k))) / lam k := by
  have hy := reducedJacobianSolve_eq_complex_sum hcrit hw0 hbio hneg
    (x := -paramDerivAtOrigin r) (by rw [inner_neg_right, hpe, neg_zero])
  have hL := congrArg (complexApplyCLM (secondStateDerivAtOrigin r v_c)) hy
  rw [complexApplyCLM_ofReal, complexApplyCLM_sum] at hL
  have hdot := congrArg (fun z ↦ w 0 ⬝ᵥ z) hL
  simp_rw [dotProduct_sum, complexApplyCLM_smul, dotProduct_smul, smul_eq_mul, hw0,
    ← inner_real_eq_complex_dot] at hdot
  rw [centerManifoldMu, inner_add_right, Complex.ofReal_add, hdot, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hneg_x : (fun i ↦ ((-paramDerivAtOrigin r) i : ℂ)) =
      -(fun i ↦ (paramDerivAtOrigin r i : ℂ)) := funext fun i ↦ Complex.ofReal_neg _
  rw [hneg_x, dotProduct_neg, neg_div, neg_mul, ← hw0]; ring

/-- Spectral expansion of `centerManifoldNu` over stable complex eigenmodes. -/
theorem centerManifoldNu_eq_sum [NeZero n]
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c_ss : ℝ → EuclideanSpace ℝ (Fin n)} {v_c w_c : EuclideanSpace ℝ (Fin n)}
    (hcrit : IsCriticalJacobian r c_ss v_c w_c)
    (hquad : inner ℝ w_c (secondStateDerivAtOrigin r v_c v_c) = 0)
    {lam : Fin n → ℂ} {v w : Fin n → Fin n → ℂ}
    (hw0 : w 0 = fun i ↦ (w_c i : ℂ)) (hbio : IsBiorthogonalEigenpairs (jacobianAtOrigin r) lam v w)
    (hneg : ∀ k : Fin n, k ≠ 0 → (lam k).re < 0) :
    (centerManifoldNu r v_c w_c : ℂ) =
      ((1 / 6 : ℝ) * inner ℝ w_c (thirdStateDerivAtOrigin r v_c v_c v_c) : ℂ) -
        ∑ k ∈ Finset.univ.erase (0 : Fin n),
          ((w k ⬝ᵥ fun i ↦ (secondStateDerivAtOrigin r v_c v_c i : ℂ)) *
            (w 0 ⬝ᵥ complexApplyCLM (secondStateDerivAtOrigin r v_c) (v k))) / (2 * lam k) := by
  have hy := reducedJacobianSolve_eq_complex_sum hcrit hw0 hbio hneg
    (x := -(1 / 2 : ℝ) • secondStateDerivAtOrigin r v_c v_c)
    (by rw [inner_smul_right, hquad, mul_zero])
  have hL := congrArg (complexApplyCLM (secondStateDerivAtOrigin r v_c)) hy
  rw [complexApplyCLM_ofReal, complexApplyCLM_sum] at hL
  have hdot := congrArg (fun z ↦ w 0 ⬝ᵥ z) hL
  simp_rw [dotProduct_sum, complexApplyCLM_smul, dotProduct_smul, smul_eq_mul, hw0,
    ← inner_real_eq_complex_dot] at hdot
  rw [centerManifoldNu, Complex.ofReal_add, Complex.ofReal_mul, hdot, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  refine congrArg
    (((1 / 6 : ℝ) * inner ℝ w_c (thirdStateDerivAtOrigin r v_c v_c v_c) : ℂ) + ·)
    (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hhalf_x : (fun i ↦ ((-(1 / 2 : ℝ) • secondStateDerivAtOrigin r v_c v_c) i : ℂ)) =
      (-(1 / 2 : ℂ)) • (fun i ↦ (secondStateDerivAtOrigin r v_c v_c i : ℂ)) := funext fun i ↦ by
    dsimp only [Pi.smul_apply]
    rw [PiLp.smul_apply, smul_eq_mul, smul_eq_mul, Complex.ofReal_mul]
    push_cast
    ring
  rw [hhalf_x, dotProduct_smul, smul_eq_mul, ← hw0]; ring

/-- Equivalence between `centerManifoldMu` and eigenvalue crossing speed along `c_ss`. -/
theorem centerManifoldMu_eq_crossingSpeed [NeZero n]
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c_ss : ℝ → EuclideanSpace ℝ (Fin n)} {v_c w_c : EuclideanSpace ℝ (Fin n)}
    (hcrit : IsCriticalJacobian r c_ss v_c w_c)
    (hr2 : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ r p.1 0 p.2) (0, 0))
    (hquad : inner ℝ w_c (secondStateDerivAtOrigin r v_c v_c) = 0) :
    centerManifoldMu r v_c w_c =
      WithLp.ofLp w_c ⬝ᵥ (crossingJacobianDeriv r c_ss *ᵥ WithLp.ofLp v_c) := by
  let g : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) := fun p ↦ r p.1 0 p.2
  have hc_cont := hcrit.2.2.1.continuousAt
  have hpath0 : ContinuousAt (fun eps ↦ (c_ss eps, eps)) 0 := hc_cont.prodMk continuousAt_id
  have hpath_deriv : HasDerivAt (fun eps ↦ (c_ss eps, eps)) (deriv c_ss 0, 1) 0 :=
    hcrit.2.2.1.hasDerivAt.prodMk (hasDerivAt_id 0)
  have hg_ev_diff :
      ∀ᶠ p in 𝓝 ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)), DifferentiableAt ℝ g p := by
    have h := (ContDiffWithinAt.eventually hr2 (by norm_num)).mono fun _ hp ↦
      ContDiffAt.differentiableAt hp (by norm_num)
    simpa only [Set.insert_eq_of_mem (Set.mem_univ _), nhdsWithin_univ] using h
  have hg1 : HasFDerivAt g (fderiv ℝ g ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)))
      ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) :=
    (hr2.differentiableAt (by norm_num)).hasFDerivAt
  have hchain0 : fderiv ℝ g ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) (deriv c_ss 0, 1) = 0 := by
    have hg1' : HasFDerivAt g (fderiv ℝ g ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ))) (c_ss 0, 0) :=
      by rwa [hcrit.1]
    have h0 : HasDerivAt (fun eps ↦ g (c_ss eps, eps))
        (fderiv ℝ g ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) (deriv c_ss 0, 1)) 0 := by
      convert hg1'.comp_hasDerivAt (f := fun eps ↦ (c_ss eps, eps)) 0 hpath_deriv using 1
      rfl
    have hc : HasDerivAt (fun eps ↦ g (c_ss eps, eps)) 0 0 :=
      (hasDerivAt_const 0 (0 : EuclideanSpace ℝ (Fin n))).congr_of_eventuallyEq
        (hcrit.2.1.mono fun eps heps ↦ heps)
    exact h0.unique hc
  have hdx : HasFDerivAt (fun c ↦ r c 0 0)
      ((fderiv ℝ g ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ))).comp
        (.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) (0 : EuclideanSpace ℝ (Fin n)) := by
    have hmk : HasFDerivAt (fun e : EuclideanSpace ℝ (Fin n) ↦ (e, (0 : ℝ)))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
        (0 : EuclideanSpace ℝ (Fin n)) :=
      hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin n)) (0 : ℝ)
    convert hg1.comp (0 : EuclideanSpace ℝ (Fin n)) hmk using 1
    rfl
  have hdeps : HasDerivAt (fun eps ↦ r 0 0 eps)
      (fderiv ℝ g ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ))
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ 1)) 0 := by
    have hp : HasDerivAt (fun eps : ℝ ↦ ((0 : EuclideanSpace ℝ (Fin n)), eps))
        ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin n))).prodMk (hasDerivAt_id 0)
    have h0 := hg1.comp_hasDerivAt (f := fun eps : ℝ ↦ ((0 : EuclideanSpace ℝ (Fin n)), eps)) 0 hp
    exact h0
  have hsplit_pair : (deriv c_ss 0, (1 : ℝ)) =
      ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ (deriv c_ss 0) +
        ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ 1 := by
    ext <;> simp
  rw [hsplit_pair, map_add] at hchain0
  have hA_css : fderiv ℝ (fun c ↦ r c 0 0) 0 (deriv c_ss 0) = -paramDerivAtOrigin r := by
    rw [hdx.fderiv, paramDerivAtOrigin_def, hdeps.deriv]; exact eq_neg_of_add_eq_zero_left hchain0
  let α : ℝ := inner ℝ w_c (deriv c_ss 0)
  let y_eps : EuclideanSpace ℝ (Fin n) := deriv c_ss 0 - α • v_c
  have hy_orth : inner ℝ w_c y_eps = 0 := by
    simp only [y_eps, α, inner_sub_right, inner_smul_right,
      hcrit.2.2.2.2.2.2.1, mul_one, sub_self]
  have hy_sol :
      WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp y_eps) = -paramDerivAtOrigin r := by
    ext i; rw [WithLp.ofLp_toLp]
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hA_css
    rw [← jacobianAt_mulVec] at h1
    change (jacobianAtOrigin r *ᵥ WithLp.ofLp (deriv c_ss 0 - α • v_c)) i =
      (-paramDerivAtOrigin r) i
    rw [WithLp.ofLp_sub, WithLp.ofLp_smul, Matrix.mulVec_sub, Matrix.mulVec_smul,
      hcrit.2.2.2.2.2.2.2.1, smul_zero, sub_zero]
    exact h1
  have hy_eq := reducedJacobianSolve_unique hcrit hy_orth hy_sol
  have hDf_deriv : HasFDerivAt (fderiv ℝ g)
      (fderiv ℝ (fderiv ℝ g) ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)))
      ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) :=
    ((hr2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  let compInl : (EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × ℝ) (EuclideanSpace ℝ (Fin n))).flip
      (.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
  have hcomp_deriv : ∀ {q : ℝ → EuclideanSpace ℝ (Fin n) × ℝ}
      {v_q : EuclideanSpace ℝ (Fin n) × ℝ},
      q 0 = ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) →
      HasDerivAt q v_q 0 → (∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g (q t)) →
      deriv (fun t ↦ fderiv ℝ (fun c ↦ r c 0 (q t).2) (q t).1) 0 =
        compInl (fderiv ℝ (fderiv ℝ g) ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) v_q) := by
    intro q v_q hq₀ hq hqdiff
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
        fderiv ℝ (fun c ↦ r c 0 (q t).2) (q t).1 = compInl (fderiv ℝ g (q t)) := by
      filter_upwards [hqdiff] with t ht
      have hmk : HasFDerivAt (fun e : EuclideanSpace ℝ (Fin n) ↦ (e, (q t).2))
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) (q t).1 :=
        hasFDerivAt_prodMk_left (𝕜 := ℝ) (q t).1 (q t).2
      have hc : HasFDerivAt (fun c ↦ r c 0 (q t).2) (compInl (fderiv ℝ g (q t))) (q t).1 := by
        change HasFDerivAt (g ∘ fun e ↦ (e, (q t).2))
          ((fderiv ℝ g (q t)).comp (.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) (q t).1
        convert ht.hasFDerivAt.comp (q t).1 hmk using 1
      exact hc.fderiv
    have hD_q : HasDerivAt (fun t ↦ fderiv ℝ g (q t))
        (fderiv ℝ (fderiv ℝ g) ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) v_q) 0 := by
      have hDf' : HasFDerivAt (fderiv ℝ g)
          (fderiv ℝ (fderiv ℝ g) ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ))) (q 0) := by
        rwa [hq₀]
      exact hDf'.comp_hasDerivAt (f := q) 0 hq
    exact (compInl.hasFDerivAt.comp_hasDerivAt 0 hD_q |>.congr_of_eventuallyEq hev).deriv
  have hcross_val : deriv (fun eps ↦ fderiv ℝ (fun c ↦ r c 0 eps) (c_ss eps)) 0 v_c =
      fderiv ℝ (fderiv ℝ g) ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ))
        (deriv c_ss 0, 1) (v_c, 0) := by
    have hpath_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g (c_ss t, t) :=
      hpath0.eventually (by simpa only [hcrit.1] using hg_ev_diff)
    rw [hcomp_deriv (q := fun eps ↦ (c_ss eps, eps)) (by ext <;> simp [hcrit.1]) hpath_deriv
      hpath_ev]
    rfl
  have hD_eps_c : paramStateDerivAtOrigin r v_c =
      fderiv ℝ (fderiv ℝ g) ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) (0, 1) (v_c, 0) := by
    have hp : HasDerivAt (fun eps : ℝ ↦ ((0 : EuclideanSpace ℝ (Fin n)), eps))
        ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin n))).prodMk (hasDerivAt_id 0)
    have h0 := hcomp_deriv (q := fun eps ↦ ((0 : EuclideanSpace ℝ (Fin n)), eps)) rfl hp
      ((continuousAt_const.prodMk continuousAt_id).eventually hg_ev_diff)
    rw [paramStateDerivAtOrigin_def, h0]; rfl
  have hD2_cc : ∀ a b : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fderiv ℝ g) ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) (a, 0) (b, 0) =
        secondStateDerivAtOrigin r a b := fun a b ↦ by
    have hev : ∀ᶠ c in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
        fderiv ℝ (fun c' ↦ r c' 0 0) c = compInl (fderiv ℝ g (c, 0)) := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hg_ev_diff] with c hc
      have hmk : HasFDerivAt (fun e : EuclideanSpace ℝ (Fin n) ↦ (e, (0 : ℝ)))
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) c :=
        hasFDerivAt_prodMk_left (𝕜 := ℝ) c (0 : ℝ)
      have hcf : HasFDerivAt (fun c' ↦ r c' 0 0) (compInl (fderiv ℝ g (c, 0))) c := by
        change HasFDerivAt (g ∘ fun e ↦ (e, (0 : ℝ)))
          ((fderiv ℝ g (c, 0)).comp (.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) c
        convert hc.hasFDerivAt.comp c hmk using 1; rfl
      exact hcf.fderiv
    have hD_c : HasFDerivAt (fun c ↦ compInl (fderiv ℝ g (c, 0)))
        (compInl.comp (fderiv ℝ (fderiv ℝ g) ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) ∘L
          .inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) (0 : EuclideanSpace ℝ (Fin n)) := by
      have hmk0 : HasFDerivAt (fun e : EuclideanSpace ℝ (Fin n) ↦ (e, (0 : ℝ)))
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
          (0 : EuclideanSpace ℝ (Fin n)) :=
        hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin n)) (0 : ℝ)
      have h2 := hDf_deriv.comp (0 : EuclideanSpace ℝ (Fin n)) hmk0
      convert compInl.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin n)) h2 using 1
      rfl
    rw [secondStateDerivAtOrigin_def, (hD_c.congr_of_eventuallyEq hev).fderiv]; rfl
  have hdot_eq : WithLp.ofLp w_c ⬝ᵥ (crossingJacobianDeriv r c_ss *ᵥ WithLp.ofLp v_c) =
      inner ℝ w_c (deriv (fun eps ↦ fderiv ℝ (fun c ↦ r c 0 eps) (c_ss eps)) 0 v_c) := by
    rw [crossingJacobianDeriv_mulVec]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
  rw [hdot_eq, hcross_val]
  have hsplit2 : (deriv c_ss 0, (1 : ℝ)) = (deriv c_ss 0, 0) + (0, 1) := by ext <;> simp
  rw [hsplit2, map_add, add_apply, ← hD_eps_c,
    (hr2.isSymmSndFDerivAt (by norm_num)).eq (deriv c_ss 0, 0) (v_c, 0), hD2_cc v_c (deriv c_ss 0)]
  have hcss_decomp : deriv c_ss 0 = α • v_c + y_eps := by simp [y_eps]
  rw [hcss_decomp, map_add, map_smul, inner_add_right, inner_add_right, inner_smul_right,
    hquad, mul_zero, zero_add, hy_eq, centerManifoldMu, inner_add_right]
  ring

/-- Pitchfork degeneracy and non-degeneracy conditions at criticality. -/
def IsPitchforkDegeneracy
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (v_c w_c : EuclideanSpace ℝ (Fin n)) : Prop :=
  inner ℝ w_c (secondStateDerivAtOrigin r v_c v_c) = 0 ∧
    inner ℝ w_c (paramDerivAtOrigin r) = 0 ∧
    centerManifoldMu r v_c w_c ≠ 0 ∧ centerManifoldNu r v_c w_c ≠ 0 ∧
    centerManifoldMu r v_c w_c * centerManifoldNu r v_c w_c < 0

lemma isPitchforkDegeneracy_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (v_c w_c : EuclideanSpace ℝ (Fin n)) :
    IsPitchforkDegeneracy r v_c w_c =
      (inner ℝ w_c (secondStateDerivAtOrigin r v_c v_c) = 0 ∧
        inner ℝ w_c (paramDerivAtOrigin r) = 0 ∧
        centerManifoldMu r v_c w_c ≠ 0 ∧ centerManifoldNu r v_c w_c ≠ 0 ∧
        centerManifoldMu r v_c w_c * centerManifoldNu r v_c w_c < 0) := rfl

@[simp, grind =]
lemma isPitchforkDegeneracy_iff
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {v_c w_c : EuclideanSpace ℝ (Fin n)} :
    IsPitchforkDegeneracy r v_c w_c ↔
      inner ℝ w_c (secondStateDerivAtOrigin r v_c v_c) = 0 ∧
        inner ℝ w_c (paramDerivAtOrigin r) = 0 ∧
        centerManifoldMu r v_c w_c ≠ 0 ∧ centerManifoldNu r v_c w_c ≠ 0 ∧
        centerManifoldMu r v_c w_c * centerManifoldNu r v_c w_c < 0 := Iff.rfl

/-- Critical-mode controllability condition `B₀† w_c ≠ 0`. -/
def IsCriticalControllable
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (w_c : EuclideanSpace ℝ (Fin n)) : Prop :=
  (controlJacobianAtOrigin r).adjoint w_c ≠ 0

lemma isCriticalControllable_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (w_c : EuclideanSpace ℝ (Fin n)) :
    IsCriticalControllable r w_c = ((controlJacobianAtOrigin r).adjoint w_c ≠ 0) := rfl

/-- Effective critical-mode control coupling `β_c = ‖B₀† w_c‖²`. -/
noncomputable def criticalControlCoupling
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (w_c : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖(controlJacobianAtOrigin r).adjoint w_c‖ ^ 2

lemma criticalControlCoupling_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (w_c : EuclideanSpace ℝ (Fin n)) :
    criticalControlCoupling r w_c = ‖(controlJacobianAtOrigin r).adjoint w_c‖ ^ 2 := rfl

theorem criticalControlCoupling_eq_sum
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (w_c : EuclideanSpace ℝ (Fin n)) :
    criticalControlCoupling r w_c =
      ∑ α : Fin m,
        (inner ℝ w_c (controlJacobianAtOrigin r (EuclideanSpace.basisFun (Fin m) ℝ α))) ^ 2 := by
  rw [criticalControlCoupling, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hcoord : ((controlJacobianAtOrigin r).adjoint w_c) α =
      inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ α) ((controlJacobianAtOrigin r).adjoint w_c) := by
    simp [EuclideanSpace.basisFun_apply, PiLp.inner_apply]
  rw [hcoord, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

theorem criticalControlCoupling_pos_of_isCriticalControllable
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {w_c : EuclideanSpace ℝ (Fin n)} (hctrl : IsCriticalControllable r w_c) :
    0 < criticalControlCoupling r w_c := by
  rw [criticalControlCoupling]; exact sq_pos_of_pos (norm_pos_iff.mpr hctrl)

theorem isCriticalControllable_iff_criticalControlCoupling_pos
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {w_c : EuclideanSpace ℝ (Fin n)} :
    IsCriticalControllable r w_c ↔ 0 < criticalControlCoupling r w_c := by
  rw [isCriticalControllable_def, criticalControlCoupling, sq_pos_iff, norm_ne_zero_iff]

/-- If `S` commutes with `A₀` and satisfies `S v_c = -v_c`, then `S† w_c = -w_c`. -/
theorem adjoint_apply_eq_neg_of_equivariant [NeZero n]
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c_ss : ℝ → EuclideanSpace ℝ (Fin n)} {v_c w_c : EuclideanSpace ℝ (Fin n)}
    (hcrit : IsCriticalJacobian r c_ss v_c w_c)
    (S : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hSv : S v_c = -v_c)
    (hcomm : (fderiv ℝ (fun c ↦ r c 0 0) 0).comp S = S.comp (fderiv ℝ (fun c ↦ r c 0 0) 0)) :
    S.adjoint w_c = -w_c := by
  have hker : WithLp.ofLp (S.adjoint w_c) ᵥ* jacobianAtOrigin r = 0 := by
    have hvec : ∀ y : EuclideanSpace ℝ (Fin n),
        WithLp.toLp 2 (WithLp.ofLp y ᵥ* jacobianAtOrigin r) =
          (fderiv ℝ (fun c ↦ r c 0 0) 0).adjoint y := fun y ↦
      (adjoint_fderiv_state_eq_vecMul r 0 0 0 y).symm
    have hadj0 : (fderiv ℝ (fun c ↦ r c 0 0) 0).adjoint w_c = 0 := by
      rw [← hvec w_c, hcrit.2.2.2.2.2.2.2.2.1]; rfl
    have hadj_comm : (fderiv ℝ (fun c ↦ r c 0 0) 0).adjoint (S.adjoint w_c) = 0 := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp, ← hcomm,
        ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, hadj0, map_zero]
    have h1 := hvec (S.adjoint w_c)
    rw [hadj_comm] at h1
    exact congrArg WithLp.ofLp h1
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp ((hcrit.mem_ker_transpose_iff _).mp hker)
  have hα_val : α = -1 := by
    have hdot := congrArg (fun y ↦ inner ℝ y v_c) hα
    rw [inner_smul_left, RCLike.conj_to_real, hcrit.2.2.2.2.2.2.1, mul_one,
      ContinuousLinearMap.adjoint_inner_left, hSv, inner_neg_right, hcrit.2.2.2.2.2.2.1] at hdot
    exact hdot
  rw [← hα, hα_val, neg_one_smul]

/-- Automatic pitchfork degeneracy from `ℤ₂`-equivariance up to `O(ε²)`. -/
theorem pitchfork_degeneracy_of_z2_equivariant [NeZero n]
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c_ss : ℝ → EuclideanSpace ℝ (Fin n)} {v_c w_c : EuclideanSpace ℝ (Fin n)}
    (hcrit : IsCriticalJacobian r c_ss v_c w_c)
    (hr2 : ContDiffAt ℝ 2 (fun c ↦ r c 0 0) 0)
    (hr_eps : DifferentiableAt ℝ (fun eps ↦ r 0 0 eps) 0)
    (S : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (hSv : S v_c = -v_c)
    (hSc : ∀ᶠ c in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), r (S c) 0 0 = S (r c 0 0))
    (hSe : (fun eps ↦ r 0 0 eps - S (r 0 0 eps)) =O[𝓝 (0 : ℝ)] (fun eps ↦ eps ^ 2)) :
    inner ℝ w_c (secondStateDerivAtOrigin r v_c v_c) = 0 ∧
      inner ℝ w_c (paramDerivAtOrigin r) = 0 := by
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun c ↦ r c 0 0
  have hf_diff : ∀ᶠ c in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), DifferentiableAt ℝ f c := by
    have h := (ContDiffWithinAt.eventually hr2 (by norm_num)).mono fun _ hc ↦
      ContDiffAt.differentiableAt hc (by norm_num)
    simpa only [Set.insert_eq_of_mem (Set.mem_univ _), nhdsWithin_univ] using h
  have hfev : ∀ᶠ c in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      (fderiv ℝ f (S c)).comp S = S.comp (fderiv ℝ f c) := by
    filter_upwards [eventually_eventually_nhds.mpr hSc, hf_diff,
      S.continuous.continuousAt.eventually (by simpa only [map_zero] using hf_diff)]
      with c hce hc hSc_diff
    have h1 : fderiv ℝ (fun x ↦ f (S x)) c = (fderiv ℝ f (S c)).comp S :=
      (hSc_diff.hasFDerivAt.comp c S.hasFDerivAt).fderiv
    have h2 : fderiv ℝ (fun x ↦ S (f x)) c = S.comp (fderiv ℝ f c) :=
      (S.hasFDerivAt.comp c hc.hasFDerivAt).fderiv
    rw [← h1, ← h2]
    exact Filter.EventuallyEq.fderiv_eq hce
  have hSadj := adjoint_apply_eq_neg_of_equivariant hcrit S hSv
    (by simpa only [map_zero] using hfev.self_of_nhds)
  have hquad : inner ℝ w_c (secondStateDerivAtOrigin r v_c v_c) = 0 := by
    have hD2_diff : DifferentiableAt ℝ (fderiv ℝ f) (S 0) := by
      rw [map_zero]; exact (hr2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hD2_diff0 : DifferentiableAt ℝ (fderiv ℝ f) 0 := by rwa [map_zero] at hD2_diff
    have hDfS : HasFDerivAt (fun c ↦ fderiv ℝ f (S c)) (fderiv ℝ (fderiv ℝ f) 0 ∘L S) 0 := by
      have h1 := hD2_diff.hasFDerivAt.comp 0 S.hasFDerivAt
      rwa [map_zero] at h1
    have hL1 :=
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) _ _).flip S).hasFDerivAt.comp
        0 hDfS
    have hL2 := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) _ _ S).hasFDerivAt.comp
      0 hD2_diff0.hasFDerivAt
    have hD2_symm := congrArg (fun M ↦ M v_c v_c) (hL1.unique (hL2.congr_of_eventuallyEq hfev))
    change secondStateDerivAtOrigin r (S v_c) (S v_c) =
      S (secondStateDerivAtOrigin r v_c v_c) at hD2_symm
    simp only [hSv, map_neg, neg_apply, neg_neg] at hD2_symm
    have hpair := congrArg (fun z ↦ inner ℝ w_c z) hD2_symm
    conv_rhs at hpair => rw [← ContinuousLinearMap.adjoint_inner_left, hSadj, inner_neg_left]
    linarith
  refine ⟨hquad, ?_⟩
  have hr00 : r 0 0 0 = 0 := by simpa only [hcrit.1] using hcrit.2.1.self_of_nhds
  have hdiff_sub := hr_eps.hasDerivAt.sub (S.hasFDerivAt.comp_hasDerivAt 0 hr_eps.hasDerivAt)
  have hzero_deriv : HasDerivAt (fun eps ↦ r 0 0 eps - S (r 0 0 eps)) 0 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hshift : (fun h : ℝ ↦ r 0 0 (0 + h) - S (r 0 0 (0 + h)) -
        (r 0 0 0 - S (r 0 0 0)) - h • (0 : EuclideanSpace ℝ (Fin n))) =
        fun h : ℝ ↦ r 0 0 h - S (r 0 0 h) := by ext h; simp [hr00]
    rw [hshift]
    exact hSe.trans_isLittleO (by simpa only [pow_one] using
      (Asymptotics.isLittleO_pow_id (n := 2) (by norm_num)))
  have hS_eps : S (paramDerivAtOrigin r) = paramDerivAtOrigin r :=
    (sub_eq_zero.mp (hdiff_sub.unique hzero_deriv)).symm
  have hpair := congrArg (fun z ↦ inner ℝ w_c z) hS_eps
  rw [← ContinuousLinearMap.adjoint_inner_left, hSadj, inner_neg_left] at hpair
  linarith

theorem pitchfork_degeneracy_of_exact_z2_equivariant [NeZero n]
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c_ss : ℝ → EuclideanSpace ℝ (Fin n)} {v_c w_c : EuclideanSpace ℝ (Fin n)}
    (hcrit : IsCriticalJacobian r c_ss v_c w_c)
    (hr2 : ContDiffAt ℝ 2 (fun c ↦ r c 0 0) 0)
    (hr_eps : DifferentiableAt ℝ (fun eps ↦ r 0 0 eps) 0)
    (S : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (S_u : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hSv : S v_c = -v_c) (hequiv : ∀ c u eps, r (S c) (S_u u) eps = S (r c u eps)) :
    inner ℝ w_c (secondStateDerivAtOrigin r v_c v_c) = 0 ∧
      inner ℝ w_c (paramDerivAtOrigin r) = 0 :=
  pitchfork_degeneracy_of_z2_equivariant hcrit hr2 hr_eps S hSv
    (Eventually.of_forall fun c ↦ by simpa only [map_zero] using hequiv c 0 0)
    (by
      have h0 : (fun eps ↦ r 0 0 eps - S (r 0 0 eps)) = 0 := by
        ext eps i
        simpa only [map_zero, Pi.zero_apply, PiLp.sub_apply, PiLp.zero_apply, sub_eq_zero] using
          congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) (hequiv 0 0 eps)
      rw [h0]; exact Asymptotics.isBigO_zero _ _)

/-- Unforced reduced pitchfork potential `V(A) = -(ς ε̃ / 2) A² + (ς / 4) A⁴`. -/
noncomputable def V_pitchfork (sgn eps_tilde A : ℝ) : ℝ :=
  -(sgn * eps_tilde / 2) * A ^ 2 + (sgn / 4) * A ^ 4

theorem hasDerivAt_V_pitchfork (sgn eps_tilde A : ℝ) :
    HasDerivAt (V_pitchfork sgn eps_tilde) (-(sgn * (eps_tilde * A - A ^ 3))) A := by
  have h1 : HasDerivAt (fun x ↦ -(sgn * eps_tilde / 2) * x ^ 2) (-(sgn * eps_tilde * A)) A :=
    ((hasDerivAt_pow 2 A).const_mul (-(sgn * eps_tilde / 2))).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
  have h2 : HasDerivAt (fun x ↦ (sgn / 4) * x ^ 4) (sgn * A ^ 3) A :=
    ((hasDerivAt_pow 4 A).const_mul (sgn / 4)).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.reduceSub]; ring)
  exact (h1.add h2).congr_deriv (by ring)

@[simp]
theorem neg_deriv_V_pitchfork (sgn eps_tilde A : ℝ) :
    -deriv (V_pitchfork sgn eps_tilde) A = sgn * (eps_tilde * A - A ^ 3) := by
  rw [(hasDerivAt_V_pitchfork sgn eps_tilde A).deriv]; ring

theorem V_pitchfork_dissipation_hasDerivAt {sgn eps_tilde t : ℝ} {A : ℝ → ℝ}
    (hA : HasDerivAt A (sgn * (eps_tilde * A t - (A t) ^ 3)) t) :
    HasDerivAt (fun s ↦ V_pitchfork sgn eps_tilde (A s))
      (-((sgn * (eps_tilde * A t - (A t) ^ 3)) ^ 2)) t :=
  ((hasDerivAt_V_pitchfork sgn eps_tilde (A t)).comp t hA).congr_deriv (by ring)

theorem V_pitchfork_antitone_along_solution {sgn eps_tilde a b : ℝ} (hab : a ≤ b) {A : ℝ → ℝ}
    (hcont : ContinuousOn A (Icc a b))
    (hA : ∀ t ∈ Ioo a b, HasDerivAt A (sgn * (eps_tilde * A t - (A t) ^ 3)) t) :
    V_pitchfork sgn eps_tilde (A b) ≤ V_pitchfork sgn eps_tilde (A a) := by
  have hV_cont : ContinuousOn (fun s ↦ V_pitchfork sgn eps_tilde (A s)) (Icc a b) := by
    unfold V_pitchfork
    exact (continuousOn_const.mul (hcont.pow 2)).add (continuousOn_const.mul (hcont.pow 4))
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hV_cont
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      exact (V_pitchfork_dissipation_hasDerivAt (hA t ht)).hasDerivWithinAt)
    (fun t ht ↦ neg_nonpos.mpr (sq_nonneg _))
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

/-- Locality assumption: `c₀(ε) - c_ss(ε)` and `c*(ε) - c_ss(ε)` are `O(ε^{1/2})` as `ε → 0⁺`. -/
def IsLocalCriticalData (c₀ c_star c_ss : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  (fun eps ↦ c₀ eps - c_ss eps) =O[𝓝[≥] (0 : ℝ)] (fun eps ↦ Real.sqrt eps) ∧
    (fun eps ↦ c_star eps - c_ss eps) =O[𝓝[≥] (0 : ℝ)] (fun eps ↦ Real.sqrt eps)

theorem IsLocalCriticalData.eq_at_zero {c₀ c_star c_ss : ℝ → EuclideanSpace ℝ (Fin n)}
    (hloc : IsLocalCriticalData c₀ c_star c_ss) (hss : c_ss 0 = 0) :
    c₀ 0 = 0 ∧ c_star 0 = 0 := by
  have hat : ∀ {f : ℝ → EuclideanSpace ℝ (Fin n)},
      f =O[𝓝[≥] (0 : ℝ)] (fun eps ↦ Real.sqrt eps) → f 0 = 0 := fun hf ↦ by
    obtain ⟨C, hC⟩ := hf.bound
    have h0 := hC.self_of_nhdsWithin self_mem_Ici
    simp only [Real.sqrt_zero, norm_zero, mul_zero] at h0
    exact norm_le_zero_iff.mp h0
  exact ⟨by simpa [hss] using sub_eq_zero.mp (hat hloc.1),
    by simpa [hss] using sub_eq_zero.mp (hat hloc.2)⟩

end AssumptionsAndFlow

end Papers.arxiv_2607_16188
