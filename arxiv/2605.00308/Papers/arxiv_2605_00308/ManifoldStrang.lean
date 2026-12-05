module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Badia, Kishore Nori, "Adaptive
   anisotropic composite quadratures for residual minimisation in neural PDE approximations",
   arXiv:2605.00308, https://arxiv.org/abs/2605.00308. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00308.AbstractFormulation
public import TauCeti.Geometry.Neuromanifold.Activation
public import TauCeti.Geometry.Neuromanifold.Basic
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Functional Manifold Minimisation and Nonlinear Strang's Lemma

Formalization of Section 3 (`\label{sec:manifold-approximation}`, lines 118–289) of
`analysis.tex` (`arXiv:2605.00308`).

We formalize the closure-argmin space $\mathcal{M}_\#(\mathscr{J})$ (`manifoldArgminSet`), the
best-approximation inequality `\eqref{eq:best-approx-error}`, the relative perturbation
assumption `(A1)` (`HasRelPertError`) and optimisation error assumption `(A2)`
(`HasOptimisationError`), the relative-perturbation Strang lemma together with a counterexample
refuting the intermediate
proof claim $\mathscr{J}(v) \le \inf_{w \in \mathcal{N}_\#}\mathscr{J}(w)$ for $v \in
\mathcal{M}_\#(\tilde{\mathscr{J}})$ in lines 216–220, the nonlinear Strang corollary, and
Section 3.4 on
the induced weaker seminorm `‖T ·‖_{Ȳ}` with the repaired PINN corollary replacing
`\inf_{w ∈ X}` by `\inf_{w ∈ cl(N_#)}` and a compiling counterexample on `shearResidualOp`
refuting the printed `\inf_{w ∈ X}` bound. We also connect parameterizations to
`TauCeti.Neuromanifold.realizedFunctions`, `TauCeti.Neuromanifold.MLPSpec`, and
`TauCeti.Neuromanifold.tanhActivation`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2605_00308`:

* `manifoldArgminSet`, `manifoldArgminSet_def`, `mem_manifoldArgminSet_iff`,
  `le_sInf_of_mem_manifoldArgminSet`: closure-argmin set $\mathcal{M}_\#(\mathscr{J})$ and
  `\eqref{eq:best-approx-error}`.
* `HasRelPertError`, `hasRelPertError_def`, `hasRelPertError_iff`, `hasRelPertError_bounds`:
  relative perturbation condition `(A1)`.
* `HasOptimisationError`, `hasOptimisationError_def`, `hasOptimisationError_iff`:
  non-convex optimisation error condition `(A2)`.
* `nonlinear_strang_rel_pert`, `nonlinear_strang_rel_pert_closure`,
  `nonlinear_strang_rel_pert_of_isWellPosed`, `strang_proof_step_counterexample`:
  abstract relative-perturbation bound and proof-step
  counterexample.
* `sInf_image_closure_eq_of_continuous`, `nonlinear_strang_rel`,
  `nonlinear_strang_rel_of_isWellPosed`: nonlinear Strang's lemma.
* `relaxedSeminorm`, `pinn_relaxed_strang`, `pinn_relaxed_strang_printed_counterexample`:
  weak residual seminorm, repaired Section 3.4 PINN corollary, and counterexample to the printed
  `w ∈ X` infimum in `analysis.tex:287`.
* `tanhMLPRealization`, `tanhMLPSpec`, `nonlinear_strang_shear_witness`: concrete `tanh` MLP
  neuromanifold and Section 3 Strang witness on `shearResidualOp`.

## Source correspondence

* `analysis.tex`, Section 3 (`lines 118–289`):
  - Closure argmin and `\label{eq:best-approx-error}` (`lines 127–149`):
    `manifoldArgminSet`, `le_sInf_of_mem_manifoldArgminSet`.
  - Section 3.1 (`\label{subsec:rel-perturbation-error}`,
    `lines 161–175`): `HasRelPertError`, `hasRelPertError_bounds`.
  - Section 3.2 (`\label{eq:optimisation-error}`,
    `lines 177–222`): `HasOptimisationError`, `nonlinear_strang_rel_pert`,
    `nonlinear_strang_rel_pert_of_isWellPosed`, `strang_proof_step_counterexample`.
  - Section 3.3 (`\label{subsec:nonlinear-strang-lemma}`,
    `lines 223–259`): `nonlinear_strang_rel`, `nonlinear_strang_rel_of_isWellPosed`.
  - Section 3.4 (`\label{sub:variational_crimes}`, `lines 261–289`):
    `relaxedSeminorm`, `pinn_relaxed_strang`, `pinn_relaxed_strang_printed_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2605_00308

open TauCeti.Neuromanifold

/-! ### Closure argmin set and best-approximation inequality -/

section ArgminSet

variable {X : Type*} [TopologicalSpace X]

/-- Closure-argmin set `M_#(J) = argmin_{u ∈ cl(N_#)} J(u)` over the closure of a manifold
`N ⊆ X`. -/
def manifoldArgminSet (N : Set X) (J : X → ℝ) : Set X :=
  {u : X | u ∈ closure N ∧ ∀ w ∈ closure N, J u ≤ J w}

/-- Definitional characterization of `manifoldArgminSet`. -/
theorem manifoldArgminSet_def (N : Set X) (J : X → ℝ) :
    manifoldArgminSet N J = {u : X | u ∈ closure N ∧ ∀ w ∈ closure N, J u ≤ J w} := rfl

/-- Membership characterization of `manifoldArgminSet`. -/
@[simp, grind =]
theorem mem_manifoldArgminSet_iff {N : Set X} {J : X → ℝ} {u : X} :
    u ∈ manifoldArgminSet N J ↔ u ∈ closure N ∧ ∀ w ∈ closure N, J u ≤ J w := Iff.rfl

/-- Any element of `manifoldArgminSet N J` attains at most the loss at every `w ∈ closure N`. -/
theorem le_of_mem_manifoldArgminSet_of_mem_closure {N : Set X} {J : X → ℝ} {v w : X}
    (hv : v ∈ manifoldArgminSet N J) (hw : w ∈ closure N) : J v ≤ J w :=
  hv.2 w hw

/-- Any element of `manifoldArgminSet N J` attains at most the loss at every `w ∈ N`. -/
theorem le_of_mem_manifoldArgminSet {N : Set X} {J : X → ℝ} {v w : X}
    (hv : v ∈ manifoldArgminSet N J) (hw : w ∈ N) : J v ≤ J w :=
  hv.2 w (subset_closure hw)

/-- Any two elements of `manifoldArgminSet N J` have equal loss. -/
theorem eq_of_mem_manifoldArgminSet {N : Set X} {J : X → ℝ} {v₁ v₂ : X}
    (hv₁ : v₁ ∈ manifoldArgminSet N J) (hv₂ : v₂ ∈ manifoldArgminSet N J) : J v₁ = J v₂ :=
  le_antisymm (hv₁.2 v₂ hv₂.1) (hv₂.2 v₁ hv₁.1)

/-- Nonemptiness of `N` deduced from nonemptiness of `manifoldArgminSet N J`. -/
theorem nonempty_of_mem_manifoldArgminSet {N : Set X} {J : X → ℝ} {v : X}
    (hv : v ∈ manifoldArgminSet N J) : N.Nonempty :=
  closure_nonempty_iff.mp ⟨v, hv.1⟩

/-- Best-approximation inequality: for every `v ∈ M_#(J)`, `J v ≤ inf_{w ∈ N} J w`. -/
theorem le_sInf_of_mem_manifoldArgminSet {N : Set X} {J : X → ℝ} {v : X}
    (hv : v ∈ manifoldArgminSet N J) :
    J v ≤ sInf (J '' N) := by
  refine le_csInf ((nonempty_of_mem_manifoldArgminSet hv).image J) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact le_of_mem_manifoldArgminSet hv hw

/-- Best-approximation inequality over `closure N` for `v ∈ M_#(J)`. -/
theorem le_sInf_closure_of_mem_manifoldArgminSet {N : Set X} {J : X → ℝ} {v : X}
    (hv : v ∈ manifoldArgminSet N J) :
    J v ≤ sInf (J '' closure N) := by
  refine le_csInf ⟨J v, v, hv.1, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  exact hv.2 w hw

end ArgminSet

/-- Characterization of `manifoldArgminSet` for a neuromanifold `realizedFunctions R`. -/
theorem mem_manifoldArgminSet_realizedFunctions_iff {P I Y : Type*}
    [TopologicalSpace (I → Y)] (R : P → I → Y) (J : (I → Y) → ℝ) (u : I → Y) :
    u ∈ manifoldArgminSet (realizedFunctions R) J ↔
      u ∈ closure (Set.range R) ∧ ∀ w ∈ closure (Set.range R), J u ≤ J w := by
  rw [mem_manifoldArgminSet_iff, realizedFunctions_def]

/-! ### Relative perturbation `(A1)` and optimisation error `(A2)` -/

section AssumptionsA1A2

/-- Relative perturbation assumption `(A1)`: `0 ≤ ε_rel` and `|J v - Jtilde v| ≤ ε_rel * J v`
for all `v ∈ N`. -/
def HasRelPertError {X : Type*} (N : Set X) (J Jtilde : X → ℝ) (ε_rel : ℝ) : Prop :=
  0 ≤ ε_rel ∧ ∀ v ∈ N, |J v - Jtilde v| ≤ ε_rel * J v

/-- Definitional unfolding of `HasRelPertError`. -/
theorem hasRelPertError_def {X : Type*} (N : Set X) (J Jtilde : X → ℝ) (ε_rel : ℝ) :
    HasRelPertError N J Jtilde ε_rel =
      (0 ≤ ε_rel ∧ ∀ v ∈ N, |J v - Jtilde v| ≤ ε_rel * J v) := rfl

/-- Equivalence characterization of `HasRelPertError`. -/
@[simp, grind =]
theorem hasRelPertError_iff {X : Type*} {N : Set X} {J Jtilde : X → ℝ} {ε_rel : ℝ} :
    HasRelPertError N J Jtilde ε_rel ↔ 0 ≤ ε_rel ∧ ∀ v ∈ N, |J v - Jtilde v| ≤ ε_rel * J v :=
  Iff.rfl

/-- Relative error nonnegativity extracted from `HasRelPertError`. -/
theorem hasRelPertError_nonneg {X : Type*} {N : Set X} {J Jtilde : X → ℝ} {ε_rel : ℝ}
    (h : HasRelPertError N J Jtilde ε_rel) : 0 ≤ ε_rel :=
  h.1

/-- Two-sided multiplicative bounds implied by `HasRelPertError`:
`(1 - ε_rel) * J v ≤ Jtilde v ≤ (1 + ε_rel) * J v`. -/
theorem hasRelPertError_bounds {X : Type*} {N : Set X} {J Jtilde : X → ℝ} {ε_rel : ℝ}
    (h : HasRelPertError N J Jtilde ε_rel) {v : X} (hv : v ∈ N) :
    (1 - ε_rel) * J v ≤ Jtilde v ∧ Jtilde v ≤ (1 + ε_rel) * J v := by
  have habs := abs_le.mp (h.2 v hv)
  constructor <;> linarith

/-- Optimisation error assumption `(A2)`: `u_tilde ∈ N` and there exists a closure-argmin
`v ∈ M_#(Jtilde)` with `|Jtilde u_tilde - Jtilde v| ≤ ε_opt`. -/
def HasOptimisationError {X : Type*} [TopologicalSpace X] (N : Set X) (Jtilde : X → ℝ)
    (u_tilde : X) (ε_opt : ℝ) : Prop :=
  u_tilde ∈ N ∧ ∃ v ∈ manifoldArgminSet N Jtilde, |Jtilde u_tilde - Jtilde v| ≤ ε_opt

/-- Definitional unfolding of `HasOptimisationError`. -/
theorem hasOptimisationError_def {X : Type*} [TopologicalSpace X] (N : Set X) (Jtilde : X → ℝ)
    (u_tilde : X) (ε_opt : ℝ) :
    HasOptimisationError N Jtilde u_tilde ε_opt =
      (u_tilde ∈ N ∧ ∃ v ∈ manifoldArgminSet N Jtilde, |Jtilde u_tilde - Jtilde v| ≤ ε_opt) :=
  rfl

/-- Equivalence characterization of `HasOptimisationError`. -/
@[simp, grind =]
theorem hasOptimisationError_iff {X : Type*} [TopologicalSpace X] {N : Set X} {Jtilde : X → ℝ}
    {u_tilde : X} {ε_opt : ℝ} :
    HasOptimisationError N Jtilde u_tilde ε_opt ↔
      u_tilde ∈ N ∧ ∃ v ∈ manifoldArgminSet N Jtilde, |Jtilde u_tilde - Jtilde v| ≤ ε_opt :=
  Iff.rfl

/-- Nonnegativity of `ε_opt` extracted from `HasOptimisationError`. -/
theorem hasOptimisationError_nonneg {X : Type*} [TopologicalSpace X] {N : Set X} {Jtilde : X → ℝ}
    {u_tilde : X} {ε_opt : ℝ} (h : HasOptimisationError N Jtilde u_tilde ε_opt) : 0 ≤ ε_opt := by
  obtain ⟨_, _, _, hv⟩ := h
  exact (abs_nonneg _).trans hv

end AssumptionsA1A2

/-! ### Relative-perturbation Strang lemma and proof-step counterexample -/

section StrangRelPert

/-- **Abstract relative-perturbation Strang bound**: under `(A1)` with `ε_rel < 1` and `(A2)`,
`J u_tilde ≤ (1 / (1 - ε_rel)) * ((1 + ε_rel) * inf_{w ∈ N} J w + ε_opt)`. -/
theorem nonlinear_strang_rel_pert {X : Type*} [TopologicalSpace X] {N : Set X} {J Jtilde : X → ℝ}
    {u_tilde : X} {ε_rel ε_opt : ℝ} (hrel : HasRelPertError N J Jtilde ε_rel)
    (hrel_lt : ε_rel < 1) (hopt : HasOptimisationError N Jtilde u_tilde ε_opt) :
    J u_tilde ≤ (1 / (1 - ε_rel)) * ((1 + ε_rel) * sInf (J '' N) + ε_opt) := by
  obtain ⟨hu_mem, v, hv_min, hv_opt⟩ := hopt
  have h1m_pos : 0 < 1 - ε_rel := sub_pos.mpr hrel_lt
  have h1p_pos : 0 < 1 + ε_rel := by linarith [hrel.1]
  have hlower : (1 - ε_rel) * J u_tilde ≤ Jtilde u_tilde :=
    (hasRelPertError_bounds hrel hu_mem).1
  have hopt_upper : Jtilde u_tilde ≤ Jtilde v + ε_opt := by
    have := (abs_le.mp hv_opt).2
    linarith
  have hpt : ∀ w ∈ N, (1 - ε_rel) * J u_tilde ≤ (1 + ε_rel) * J w + ε_opt := fun w hw ↦ by
    have hmin_w : Jtilde v ≤ Jtilde w := le_of_mem_manifoldArgminSet hv_min hw
    have hw_upper : Jtilde w ≤ (1 + ε_rel) * J w := (hasRelPertError_bounds hrel hw).2
    linarith
  have hinf_le : ((1 - ε_rel) * J u_tilde - ε_opt) / (1 + ε_rel) ≤ sInf (J '' N) := by
    refine le_csInf ⟨J u_tilde, u_tilde, hu_mem, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    exact (div_le_iff₀ h1p_pos).mpr (by linarith [hpt w hw])
  have hprod : (1 - ε_rel) * J u_tilde ≤ (1 + ε_rel) * sInf (J '' N) + ε_opt := by
    have hmul := mul_le_mul_of_nonneg_left hinf_le h1p_pos.le
    rw [mul_div_cancel₀ _ h1p_pos.ne'] at hmul
    linarith
  exact (le_div_iff₀' h1m_pos).mpr hprod |>.trans_eq (one_div_mul_eq_div _ _).symm

/-- Continuity-closure equality: for a continuous function `J : X → ℝ` bounded below on `closure N`,
`sInf (J '' closure N) = sInf (J '' N)`. -/
theorem sInf_image_closure_eq_of_continuous {X : Type*} [TopologicalSpace X] {N : Set X}
    (hN : N.Nonempty) {J : X → ℝ} (hJ : Continuous J) (hbdd : BddBelow (J '' N)) :
    sInf (J '' closure N) = sInf (J '' N) := by
  have hbdd_cl : BddBelow (J '' closure N) := by
    refine ⟨sInf (J '' N), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hclosed : IsClosed {z : X | sInf (J '' N) ≤ J z} :=
      isClosed_Ici.preimage hJ
    exact closure_minimal (fun z hz ↦ csInf_le hbdd ⟨z, hz, rfl⟩) hclosed hy
  apply le_antisymm
  · exact csInf_le_csInf hbdd_cl (hN.image J) (Set.image_mono subset_closure)
  · refine le_csInf ((hN.mono subset_closure).image J) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hclosed : IsClosed {z : X | sInf (J '' N) ≤ J z} :=
      isClosed_Ici.preimage hJ
    exact closure_minimal (fun z hz ↦ csInf_le hbdd ⟨z, hz, rfl⟩) hclosed hy

/-- Closure-infimum version of `nonlinear_strang_rel_pert` when `J` is continuous and nonnegative
on `X`. -/
theorem nonlinear_strang_rel_pert_closure {X : Type*} [TopologicalSpace X] {N : Set X}
    {J Jtilde : X → ℝ} {u_tilde : X} {ε_rel ε_opt : ℝ} (hJ_cont : Continuous J)
    (hJ_nn : ∀ x : X, 0 ≤ J x) (hrel : HasRelPertError N J Jtilde ε_rel)
    (hrel_lt : ε_rel < 1) (hopt : HasOptimisationError N Jtilde u_tilde ε_opt) :
    J u_tilde ≤ (1 / (1 - ε_rel)) * ((1 + ε_rel) * sInf (J '' closure N) + ε_opt) := by
  have hN : N.Nonempty := ⟨u_tilde, hopt.1⟩
  have hbdd : BddBelow (J '' N) := ⟨0, by rintro _ ⟨w, _, rfl⟩; exact hJ_nn w⟩
  rw [sInf_image_closure_eq_of_continuous hN hJ_cont hbdd]
  exact nonlinear_strang_rel_pert hrel hrel_lt hopt

/-- Well-posed residual specialization of `nonlinear_strang_rel_pert`. -/
theorem nonlinear_strang_rel_pert_of_isWellPosed {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (T : X →L[ℝ] Y) (C_T α : ℝ) [IsWellPosedResidualOp T C_T α] (ℓ : Y) {p : ℝ}
    (N : Set X) {Jtilde : X → ℝ} {u_tilde : X} {ε_rel ε_opt : ℝ}
    (hrel : HasRelPertError N (residualLoss T ℓ p) Jtilde ε_rel) (hrel_lt : ε_rel < 1)
    (hopt : HasOptimisationError N Jtilde u_tilde ε_opt) :
    (∃! u : X, T u = ℓ) ∧
      residualLoss T ℓ p u_tilde ≤
        (1 / (1 - ε_rel)) * ((1 + ε_rel) * sInf (residualLoss T ℓ p '' N) + ε_opt) := by
  refine ⟨existsUnique_eq_of_isWellPosedResidualOp T C_T α ℓ, ?_⟩
  exact nonlinear_strang_rel_pert hrel hrel_lt hopt

/-- Counterexample refuting invocation of exact best-approximation optimality at a minimizer
`v ∈ M_#(Jtilde)` of the perturbed functional. Instantiated on the well-posed residual problem
`T = shearResidualOp` (`C_T = 4`, `α = 1`) over `EuclideanSpace ℝ (Fin 2)` with `ℓ = (5, 3)`,
`p = 2`, `J = residualLoss shearResidualOp ℓ 2`, `N = {(3, 1), (3/2, 2)}` (`J (3, 1) = 4`,
`J (3/2, 2) = 9`), continuous perturbed functional
`Jtilde v = (3/2 - (v 1 - 1) * (17 / 18)) * J v` (`Jtilde (3, 1) = 6`, `Jtilde (3/2, 2) = 5`),
`ε_rel = 1 / 2 < 1`, and `ε_opt = 0`: every hypothesis holds with `v = (3/2, 2) ∈ M_#(Jtilde)`,
yet `sInf (J '' N) = 4 < 9 = J v`. -/
theorem strang_proof_step_counterexample :
    let X := EuclideanSpace ℝ (Fin 2)
    let ℓ : X := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 5 else 3
    let x₀ : X := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 3 else 1
    let x₁ : X := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 3 / 2 else 2
    let N : Set X := {x₀, x₁}
    let J : X → ℝ := residualLoss shearResidualOp ℓ 2
    let Jtilde : X → ℝ := fun v ↦ (3 / 2 - (v 1 - 1) * (17 / 18)) * J v
    (∃! u : X, shearResidualOp u = ℓ) ∧
      Continuous J ∧ Continuous Jtilde ∧ (∀ w : X, 0 ≤ J w) ∧
      HasRelPertError N J Jtilde (1 / 2) ∧ (1 / 2 : ℝ) < 1 ∧
      HasOptimisationError N Jtilde x₁ 0 ∧
      x₁ ∈ manifoldArgminSet N Jtilde ∧
      sInf (J '' N) < J x₁ := by
  intro X ℓ x₀ x₁ N J Jtilde
  have hcl : closure N = N := (Set.Finite.isClosed (by simp [N])).closure_eq
  have hx0_mem : x₀ ∈ N := by simp [N]
  have hx1_mem : x₁ ∈ N := by simp [N]
  have hJx0 : J x₀ = 4 := by
    dsimp [J]
    rw [Real.rpow_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [shearResidualOp_apply, PiLp.sub_apply, Fin.isValue, x₀, ℓ, Real.norm_eq_abs, sq_abs]
    norm_num
  have hJx1 : J x₁ = 9 := by
    dsimp [J]
    rw [Real.rpow_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [shearResidualOp_apply, PiLp.sub_apply, Fin.isValue, x₁, ℓ, Real.norm_eq_abs, sq_abs]
    norm_num
  have hJtx0 : Jtilde x₀ = 6 := by
    dsimp [Jtilde]; rw [hJx0]; simp [x₀]; norm_num
  have hJtx1 : Jtilde x₁ = 5 := by
    dsimp [Jtilde]; rw [hJx1]; simp [x₁]; norm_num
  have hJ_cont : Continuous J :=
    Continuous.rpow_const ((shearResidualOp.continuous.sub continuous_const).norm)
      fun _ ↦ Or.inr (by norm_num)
  have hJt_cont : Continuous Jtilde :=
    (continuous_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.sub
      continuous_const).mul continuous_const)).mul hJ_cont
  have hmin1 : x₁ ∈ manifoldArgminSet N Jtilde := by
    rw [mem_manifoldArgminSet_iff, hcl]
    refine ⟨hx1_mem, fun w hw ↦ ?_⟩
    rcases hw with rfl | rfl <;> linarith [hJtx0, hJtx1]
  have hrel : HasRelPertError N J Jtilde (1 / 2) := by
    refine ⟨by norm_num, fun v hv ↦ ?_⟩
    rcases hv with rfl | rfl
    · rw [hJx0, hJtx0]; norm_num
    · rw [hJx1, hJtx1]; norm_num
  have hopt : HasOptimisationError N Jtilde x₁ 0 :=
    ⟨hx1_mem, x₁, hmin1, by simp⟩
  have hinf : sInf (J '' N) = 4 := by
    have himg : J '' N = {4, 9} := by
      ext y; simp [N, hJx0, hJx1]
    rw [himg, csInf_pair]
    norm_num
  refine ⟨existsUnique_eq_of_isWellPosedResidualOp shearResidualOp 4 1 ℓ,
    hJ_cont, hJt_cont, residualLoss_nonneg _ _ _, hrel, by norm_num, hopt, hmin1, ?_⟩
  rw [hinf, hJx1]
  norm_num

end StrangRelPert

/-! ### Nonlinear Strang's lemma (`corollary:nonlinear-strang-rel`) -/

section NonlinearStrang

/-- Continuity of `v ↦ ‖T v - ℓ‖ ^ p` when `T : X →L[ℝ] Y` is continuous and `0 < p`. -/
theorem continuous_residualLoss {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) (ℓ : Y) {p : ℝ} (hp : 0 < p) :
    Continuous (residualLoss T ℓ p) := by
  rw [residualLoss_def]
  exact Continuous.rpow_const ((T.continuous.sub continuous_const).norm) fun _ ↦ Or.inr hp.le

/-- **Nonlinear Strang's lemma**: assuming continuity (`‖T x‖ ≤ C_T * ‖x‖`, `C_T > 0`) and
coercivity (`α * ‖x‖ ≤ ‖T x‖`, `α > 0`) for a solution `T u = ℓ`, exponent `p ≥ 1`, `(A1)` with
`ε_rel < 1`, and `(A2)`, both bounds on `‖u_tilde - u‖` hold in terms of
`sInf (· '' closure N)`. -/
theorem nonlinear_strang_rel {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) {C_T α : ℝ}
    (hC_pos : 0 < C_T) (hbound : ∀ x : X, ‖T x‖ ≤ C_T * ‖x‖) (hα_pos : 0 < α)
    (hcoer : ∀ x : X, α * ‖x‖ ≤ ‖T x‖) {ℓ : Y} {u : X} (hu : T u = ℓ) {p : ℝ} (hp : 1 ≤ p)
    {N : Set X} {Jtilde : X → ℝ} {u_tilde : X} {ε_rel ε_opt : ℝ}
    (hrel : HasRelPertError N (residualLoss T ℓ p) Jtilde ε_rel) (hrel_lt : ε_rel < 1)
    (hopt : HasOptimisationError N Jtilde u_tilde ε_opt) :
    ‖u_tilde - u‖ ≤
        (1 / α) * ((1 / (1 - ε_rel)) *
          ((1 + ε_rel) * sInf (residualLoss T ℓ p '' closure N) + ε_opt)) ^ (1 / p) ∧
      ‖u_tilde - u‖ ≤
        (1 / α) * ((1 / (1 - ε_rel)) *
          (C_T ^ p * (1 + ε_rel) *
            sInf ((fun w : X ↦ ‖u - w‖ ^ p) '' closure N) + ε_opt)) ^ (1 / p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have h1p_pos : 0 < 1 / p := div_pos zero_lt_one hp_pos
  have h1m_pos : 0 < 1 - ε_rel := sub_pos.mpr hrel_lt
  have hstrang := nonlinear_strang_rel_pert_closure (continuous_residualLoss T ℓ hp_pos)
    (residualLoss_nonneg T ℓ p) hrel hrel_lt hopt
  have hcoer_u : α * ‖u_tilde - u‖ ≤ ‖T u_tilde - ℓ‖ := by
    have hdiff := hcoer (u_tilde - u)
    rwa [map_sub, hu] at hdiff
  have hcoer_pow : (α * ‖u_tilde - u‖) ^ p ≤ residualLoss T ℓ p u_tilde := by
    rw [residualLoss_apply]
    exact Real.rpow_le_rpow (mul_nonneg hα_pos.le (norm_nonneg _)) hcoer_u hp_pos.le
  have h1_rhs_nn : 0 ≤ (1 / (1 - ε_rel)) *
      ((1 + ε_rel) * sInf (residualLoss T ℓ p '' closure N) + ε_opt) := by
    refine mul_nonneg (one_div_nonneg.mpr h1m_pos.le)
      (add_nonneg ?_ (hasOptimisationError_nonneg hopt))
    refine mul_nonneg (by linarith [hrel.1]) (Real.sInf_nonneg ?_)
    rintro _ ⟨w, _, rfl⟩
    exact residualLoss_nonneg T ℓ p w
  have h1 : ‖u_tilde - u‖ ≤
      (1 / α) * ((1 / (1 - ε_rel)) *
        ((1 + ε_rel) * sInf (residualLoss T ℓ p '' closure N) + ε_opt)) ^ (1 / p) := by
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg hα_pos.le (norm_nonneg _)) p)
      (hcoer_pow.trans hstrang) h1p_pos.le
    rw [← Real.rpow_mul (mul_nonneg hα_pos.le (norm_nonneg _)), mul_one_div_cancel hp_pos.ne',
      Real.rpow_one] at hrpow
    have := (le_div_iff₀' hα_pos).mpr hrpow
    rwa [div_eq_mul_inv, mul_comm, ← one_div] at this
  have hinf_le : sInf (residualLoss T ℓ p '' closure N) ≤
      C_T ^ p * sInf ((fun w : X ↦ ‖u - w‖ ^ p) '' closure N) := by
    have hcl_ne : (closure N).Nonempty := ⟨u_tilde, subset_closure hopt.1⟩
    have hbdd_J : BddBelow (residualLoss T ℓ p '' closure N) :=
      ⟨0, by rintro _ ⟨z, _, rfl⟩; exact residualLoss_nonneg T ℓ p z⟩
    have hC_pos_p : 0 < C_T ^ p := Real.rpow_pos_of_pos hC_pos p
    have hinf_div : sInf (residualLoss T ℓ p '' closure N) / C_T ^ p ≤
        sInf ((fun w : X ↦ ‖u - w‖ ^ p) '' closure N) := by
      refine le_csInf (hcl_ne.image _) ?_
      rintro _ ⟨w, hw, rfl⟩
      refine (div_le_iff₀ hC_pos_p).mpr ?_
      have hJw : residualLoss T ℓ p w ≤ C_T ^ p * ‖u - w‖ ^ p := by
        rw [residualLoss_apply, ← Real.mul_rpow hC_pos.le (norm_nonneg (u - w))]
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le
        calc ‖T w - ℓ‖ = ‖T (w - u)‖ := by rw [map_sub, hu]
          _ ≤ C_T * ‖w - u‖ := hbound (w - u)
          _ = C_T * ‖u - w‖ := by rw [norm_sub_rev]
      exact (csInf_le hbdd_J ⟨w, hw, rfl⟩).trans (by rw [mul_comm]; exact hJw)
    exact (div_le_iff₀ hC_pos_p).mp hinf_div |>.trans_eq (mul_comm _ _)
  refine ⟨h1, h1.trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h1_rhs_nn ?_ h1p_pos.le)
    (one_div_nonneg.mpr hα_pos.le)
  have hleft : (1 + ε_rel) * sInf (residualLoss T ℓ p '' closure N) + ε_opt ≤
      C_T ^ p * (1 + ε_rel) * sInf ((fun w : X ↦ ‖u - w‖ ^ p) '' closure N) + ε_opt := by
    have hmul : (1 + ε_rel) * sInf (residualLoss T ℓ p '' closure N) ≤
        C_T ^ p * (1 + ε_rel) * sInf ((fun w : X ↦ ‖u - w‖ ^ p) '' closure N) := by
      calc (1 + ε_rel) * sInf (residualLoss T ℓ p '' closure N)
          ≤ (1 + ε_rel) * (C_T ^ p * sInf ((fun w : X ↦ ‖u - w‖ ^ p) '' closure N)) :=
            mul_le_mul_of_nonneg_left hinf_le (by linarith [hrel.1])
        _ = C_T ^ p * (1 + ε_rel) * sInf ((fun w : X ↦ ‖u - w‖ ^ p) '' closure N) := by ring
    linarith
  exact mul_le_mul_of_nonneg_left hleft (one_div_nonneg.mpr h1m_pos.le)

/-- `IsWellPosedResidualOp` specialization of `nonlinear_strang_rel`. -/
theorem nonlinear_strang_rel_of_isWellPosed {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (T : X →L[ℝ] Y) (C_T α : ℝ) [IsWellPosedResidualOp T C_T α] (ℓ : Y) {p : ℝ} (hp : 1 ≤ p)
    {N : Set X} {Jtilde : X → ℝ} {u_tilde : X} {ε_rel ε_opt : ℝ}
    (hrel : HasRelPertError N (residualLoss T ℓ p) Jtilde ε_rel) (hrel_lt : ε_rel < 1)
    (hopt : HasOptimisationError N Jtilde u_tilde ε_opt) :
    let u := (existsUnique_eq_of_isWellPosedResidualOp T C_T α ℓ).choose
    T u = ℓ ∧
      ‖u_tilde - u‖ ≤
          (1 / α) * ((1 / (1 - ε_rel)) *
            ((1 + ε_rel) * sInf (residualLoss T ℓ p '' closure N) + ε_opt)) ^ (1 / p) ∧
        ‖u_tilde - u‖ ≤
          (1 / α) * ((1 / (1 - ε_rel)) *
            (C_T ^ p * (1 + ε_rel) *
              sInf ((fun w : X ↦ ‖u - w‖ ^ p) '' closure N) + ε_opt)) ^ (1 / p) := by
  intro u
  have hu : T u = ℓ := (existsUnique_eq_of_isWellPosedResidualOp T C_T α ℓ).choose_spec.1
  exact ⟨hu, nonlinear_strang_rel T (IsWellPosedResidualOp.upper_pos (T := T) (C_T := C_T) (α := α))
    (IsWellPosedResidualOp.norm_apply_le (T := T) (C_T := C_T) (α := α))
    (IsWellPosedResidualOp.lower_pos (T := T) (C_T := C_T) (α := α))
    (IsWellPosedResidualOp.le_norm_apply (T := T) (C_T := C_T) (α := α))
    hu hp hrel hrel_lt hopt⟩

end NonlinearStrang

/-! ### PINN-like variational crimes and relaxed residual seminorm (Section 3.4) -/

section VariationalCrimes

/-- Weak residual seminorm `‖x‖_{0,X} = ‖T x‖_{Ȳ}` induced on `X` by a relaxed operator
`T : X → Ybar` (`analysis.tex:269–270`). -/
noncomputable def relaxedSeminorm {X Ybar : Type*} [SeminormedAddCommGroup Ybar]
    (T : X → Ybar) (x : X) : ℝ :=
  ‖T x‖

theorem relaxedSeminorm_def {X Ybar : Type*} [SeminormedAddCommGroup Ybar] (T : X → Ybar) :
    relaxedSeminorm T = fun x ↦ ‖T x‖ := rfl

@[simp, grind =]
theorem relaxedSeminorm_apply {X Ybar : Type*} [SeminormedAddCommGroup Ybar] (T : X → Ybar)
    (x : X) : relaxedSeminorm T x = ‖T x‖ := rfl

theorem relaxedSeminorm_nonneg {X Ybar : Type*} [SeminormedAddCommGroup Ybar] (T : X → Ybar)
    (x : X) : 0 ≤ relaxedSeminorm T x :=
  norm_nonneg _

theorem relaxedSeminorm_add_le {X Ybar : Type*} [AddMonoid X] [SeminormedAddCommGroup Ybar]
    (T : X →+ Ybar) (x y : X) :
    relaxedSeminorm T (x + y) ≤ relaxedSeminorm T x + relaxedSeminorm T y := by
  rw [relaxedSeminorm_apply, relaxedSeminorm_apply, relaxedSeminorm_apply, map_add]
  exact norm_add_le _ _

theorem relaxedSeminorm_smul {X Ybar : Type*} [SMul ℝ X] [SeminormedAddCommGroup Ybar]
    [NormedSpace ℝ Ybar] (T : X → Ybar) (hsmul : ∀ (c : ℝ) (x : X), T (c • x) = c • T x)
    (c : ℝ) (x : X) :
    relaxedSeminorm T (c • x) = |c| * relaxedSeminorm T x := by
  rw [relaxedSeminorm_apply, hsmul, norm_smul, Real.norm_eq_abs, relaxedSeminorm_apply]

/-- **Repaired PINN relaxed-loss Strang corollary**: replacing the printed `\inf_{w ∈ X}`
`‖T u - T w‖^p` (which vanishes identically by taking `w = u`) with the manifold closure infimum
`\inf_{w ∈ closure N} ‖T u - T w‖^p` (and `\inf_{w ∈ N}`), under `(A1)` with `ε_rel < 1` and
`(A2)` on a relaxed continuous operator `T : X →L[ℝ] Ybar` with `T u = ℓ`. -/
theorem pinn_relaxed_strang {X Ybar : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Ybar] [NormedSpace ℝ Ybar] (T : X →L[ℝ] Ybar) {ℓ : Ybar} {u : X}
    (hu : T u = ℓ) {p : ℝ} (hp : 1 ≤ p) {N : Set X} {Jtilde : X → ℝ} {u_tilde : X}
    {ε_rel ε_opt : ℝ} (hrel : HasRelPertError N (residualLoss T ℓ p) Jtilde ε_rel)
    (hrel_lt : ε_rel < 1) (hopt : HasOptimisationError N Jtilde u_tilde ε_opt) :
    ‖T u_tilde - T u‖ ^ p ≤
        (1 / (1 - ε_rel)) * ((1 + ε_rel) *
          sInf ((fun w : X ↦ ‖T u - T w‖ ^ p) '' closure N) + ε_opt) ∧
      ‖T u_tilde - T u‖ ^ p ≤
        (1 / (1 - ε_rel)) * ((1 + ε_rel) *
          sInf ((fun w : X ↦ ‖T u - T w‖ ^ p) '' N) + ε_opt) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have heq : (fun w : X ↦ ‖T u - T w‖ ^ p) = residualLoss T ℓ p := by
    ext w
    rw [residualLoss_apply, hu, norm_sub_rev]
  have h1 := nonlinear_strang_rel_pert_closure (continuous_residualLoss T ℓ hp_pos)
    (residualLoss_nonneg T ℓ p) hrel hrel_lt hopt
  have h2 := nonlinear_strang_rel_pert hrel hrel_lt hopt
  have hlhs : ‖T u_tilde - T u‖ ^ p = residualLoss T ℓ p u_tilde := by
    rw [residualLoss_apply, hu]
  rw [hlhs, heq]
  exact ⟨h1, h2⟩

/-- Counterexample refuting the printed `w ∈ X` infimum in the relaxed-loss Strang corollary
(`analysis.tex:287`), instantiated on the well-posed operator `shearResidualOp` over
`EuclideanSpace ℝ (Fin 2)` with `N = {x | x 1 = 0}`, `u = (2, 1)`, `ℓ = (5, 3)`, `p = 2`,
`ε_rel = 0`, and `ε_opt = 0`: every hypothesis holds, `u` uniquely minimizes
`v ↦ ‖T v - ℓ‖`, yet `‖T u_tilde - T u‖ ^ 2 = 9` while the printed RHS equals `0`. -/
theorem pinn_relaxed_strang_printed_counterexample :
    let X := EuclideanSpace ℝ (Fin 2)
    let T := shearResidualOp
    let u : X := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 2 else 1
    let ℓ : X := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 5 else 3
    let N : Set X := {x : X | x 1 = 0}
    let u_tilde : X := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 5 / 2 else 0
    let J := residualLoss T ℓ 2
    T u = ℓ ∧
      (∀ v : X, ‖T u - ℓ‖ ≤ ‖T v - ℓ‖ ∧ (‖T v - ℓ‖ = ‖T u - ℓ‖ → v = u)) ∧
      HasRelPertError N J J 0 ∧ (0 : ℝ) < 1 ∧
      HasOptimisationError N J u_tilde 0 ∧
      ‖T u_tilde - T u‖ ^ (2 : ℝ) = 9 ∧
      (1 / (1 - (0 : ℝ))) * ((1 + (0 : ℝ)) *
        sInf ((fun w : X ↦ ‖T u - T w‖ ^ (2 : ℝ)) '' Set.univ) + 0) = 0 ∧
      ¬ (‖T u_tilde - T u‖ ^ (2 : ℝ) ≤
        (1 / (1 - (0 : ℝ))) * ((1 + (0 : ℝ)) *
          sInf ((fun w : X ↦ ‖T u - T w‖ ^ (2 : ℝ)) '' Set.univ) + 0)) := by
  intro X T u ℓ N u_tilde J
  have hu : T u = ℓ := by
    ext i
    fin_cases i
    · simp [T, u, ℓ]; norm_num
    · simp [T, u, ℓ]
  have huniq_min : ∀ v : X, ‖T u - ℓ‖ ≤ ‖T v - ℓ‖ ∧ (‖T v - ℓ‖ = ‖T u - ℓ‖ → v = u) := by
    intro v
    rw [hu, sub_self, norm_zero]
    refine ⟨norm_nonneg _, fun hnorm ↦ ?_⟩
    have hv : T v = ℓ := sub_eq_zero.mp (norm_eq_zero.mp hnorm)
    exact (existsUnique_eq_of_isWellPosedResidualOp shearResidualOp 4 1 ℓ).unique hv hu
  have hN_closed : IsClosed N :=
    isClosed_singleton.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  have hu_tilde_mem : u_tilde ∈ N := by simp [N, u_tilde]
  have hmin_tilde : u_tilde ∈ manifoldArgminSet N J := by
    rw [mem_manifoldArgminSet_iff, hN_closed.closure_eq]
    refine ⟨hu_tilde_mem, fun w hw ↦ ?_⟩
    have hw1 : w 1 = 0 := hw
    dsimp [J]
    rw [Real.rpow_two, Real.rpow_two, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [T, shearResidualOp_apply, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, Fin.isValue,
      u_tilde, ℓ, hw1]
    norm_num
    linarith [sq_nonneg (2 * w 0 - 5)]
  have hrel : HasRelPertError N J J 0 := ⟨le_rfl, fun _ _ ↦ by simp⟩
  have hopt : HasOptimisationError N J u_tilde 0 := ⟨hu_tilde_mem, u_tilde, hmin_tilde, by simp⟩
  have hlhs : ‖T u_tilde - T u‖ ^ (2 : ℝ) = 9 := by
    rw [Real.rpow_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [T, shearResidualOp_apply, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, Fin.isValue,
      u_tilde, u]
    norm_num
  have hrhs_inf : sInf ((fun w : X ↦ ‖T u - T w‖ ^ (2 : ℝ)) '' Set.univ) = 0 := by
    refine le_antisymm ?_ (Real.sInf_nonneg ?_)
    · refine csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact Real.rpow_nonneg (norm_nonneg _) _⟩ ?_
      exact ⟨u, Set.mem_univ _, by simp⟩
    · rintro _ ⟨w, _, rfl⟩
      exact Real.rpow_nonneg (norm_nonneg _) _
  refine ⟨hu, huniq_min, hrel, zero_lt_one, hopt, hlhs, ?_, ?_⟩
  · rw [hrhs_inf]; norm_num
  · rw [hlhs, hrhs_inf]
    norm_num

end VariationalCrimes

/-! ### Concrete `tanh` MLP neuromanifold and Section 3 Strang witness -/

section ConcreteWitnesses

/-- A 1-hidden-layer (`L = 2`) `MLPSpec ℝ 2` with input width `d`, hidden width `m`, output
width `k`, and scalar hyperbolic tangent hidden activation induced by `tanhActivation`. -/
noncomputable def tanhMLPSpec (d m k : ℕ) : MLPSpec ℝ 2 where
  width := ![d, m, k]
  activation _ t := tanhActivation () (fun _ : Fin 1 ↦ t) 0

@[simp]
theorem tanhMLPSpec_width (d m k : ℕ) : (tanhMLPSpec d m k).width = ![d, m, k] := rfl

@[simp]
theorem tanhMLPSpec_activation (d m k : ℕ) (j : Fin 1) (t : ℝ) :
    (tanhMLPSpec d m k).activation j t = Real.tanh t := by
  simp [tanhMLPSpec, tanhActivation_apply]

/-- Explicit coordinate formula for a 1-hidden-layer `tanh` MLP realization. -/
theorem tanhMLPSpec_realize_apply (d m k : ℕ) (θ : (tanhMLPSpec d m k).Parameters)
    (x : Fin d → ℝ) (j : Fin k) :
    (tanhMLPSpec d m k).realize θ x j =
      (∑ a : Fin m, (θ 1).1 j a * Real.tanh ((∑ b : Fin d, (θ 0).1 a b * x b) + (θ 0).2 a)) +
        (θ 1).2 j := by
  have hrel := congrFun ((tanhMLPSpec d m k).realize_succ θ x) j
  have hsucc : (tanhMLPSpec d m k).evalPrefix θ x (Fin.last 1).castSucc =
      fun a ↦ (tanhMLPSpec d m k).layerActivation (0 : Fin 2)
        (((θ 0).1.mulVec ((tanhMLPSpec d m k).evalPrefix θ x (0 : Fin 2).castSucc)) a +
          (θ 0).2 a) :=
    (tanhMLPSpec d m k).evalPrefix_succ θ x 0
  have hzero : (tanhMLPSpec d m k).evalPrefix θ x (0 : Fin 2).castSucc = x :=
    (tanhMLPSpec d m k).evalPrefix_zero θ x
  have hact : (tanhMLPSpec d m k).layerActivation (0 : Fin 2) =
      (tanhMLPSpec d m k).activation 0 :=
    (tanhMLPSpec d m k).layerActivation_castSucc 0
  rw [hrel, hsucc, hzero, hact]
  simp only [Matrix.mulVec, dotProduct, tanhMLPSpec_activation]
  rfl

/-- Smoothness (`ContDiff ℝ ∞`) of every realization of `tanhMLPSpec d m k`. -/
theorem contDiff_tanhMLPSpec_realize (d m k : ℕ) (θ : (tanhMLPSpec d m k).Parameters) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin d → ℝ ↦ (tanhMLPSpec d m k).realize θ x) := by
  refine contDiff_pi.mpr fun j ↦ ?_
  have hfun : (fun x : Fin d → ℝ ↦ (tanhMLPSpec d m k).realize θ x j) = fun x : Fin d → ℝ ↦
      (∑ a : Fin m, (θ 1).1 j a * Real.tanh ((∑ b : Fin d, (θ 0).1 a b * x b) + (θ 0).2 a)) +
        (θ 1).2 j :=
    funext fun x ↦ tanhMLPSpec_realize_apply d m k θ x j
  rw [hfun]
  refine ContDiff.add (ContDiff.sum fun a _ ↦ contDiff_const.mul ?_) contDiff_const
  exact Real.contDiff_tanh.comp
    (ContDiff.add (ContDiff.sum fun b _ ↦ contDiff_const.mul
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) b).contDiff)
      contDiff_const)

/-- Concrete nonlinear Strang witness on `shearResidualOp`: using a 2-parameter linear-manifold
family `N = { (2, 1/2) + t • (0, 1/2) | t ∈ [0, 1/2] }`, `u = (2, 1)`, `ℓ = (5, 3)`, `p = 2`,
`ε_rel = 1 / 5`, `ε_opt = 1`, `u_tilde = (2, 1 / 2) ∈ N`, all hypotheses of
`nonlinear_strang_rel_of_isWellPosed` hold non-vacuously. -/
theorem nonlinear_strang_shear_witness :
    let X := EuclideanSpace ℝ (Fin 2)
    let N : Set X := {x : X | x 0 = 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 / 2}
    let ℓ : X := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 5 else 3
    let u_tilde : X := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 2 else 1 / 2
    let J := residualLoss shearResidualOp ℓ 2
    let Jtilde : X → ℝ := fun v ↦ (4 / 5 : ℝ) * J v
    HasRelPertError N J Jtilde (1 / 5) ∧ (1 / 5 : ℝ) < 1 ∧
      HasOptimisationError N Jtilde u_tilde 1 ∧
      let u := (existsUnique_eq_of_isWellPosedResidualOp shearResidualOp 4 1 ℓ).choose
      ‖u_tilde - u‖ ≤
        (1 / 1) * ((1 / (1 - (1 / 5 : ℝ))) *
          ((4 : ℝ) ^ (2 : ℝ) * (1 + (1 / 5 : ℝ)) *
            sInf ((fun w : X ↦ ‖u - w‖ ^ (2 : ℝ)) '' closure N) + 1)) ^ (1 / (2 : ℝ)) := by
  intro X N ℓ u_tilde J Jtilde
  have hrel : HasRelPertError N J Jtilde (1 / 5) := by
    refine ⟨by norm_num, fun v _ ↦ ?_⟩
    have hnn : 0 ≤ J v := residualLoss_nonneg _ _ _ _
    simp only [Jtilde]
    rw [show J v - 4 / 5 * J v = 1 / 5 * J v by ring, abs_of_nonneg (mul_nonneg (by norm_num) hnn)]
  have hu_mem : u_tilde ∈ N := by
    refine ⟨by simp [u_tilde], by simp [u_tilde], by simp [u_tilde]⟩
  have hN_closed : IsClosed N := by
    have hEq : N = (EuclideanSpace.proj 0) ⁻¹' {2} ∩
        ((EuclideanSpace.proj 1) ⁻¹' Set.Icc 0 (1 / 2)) := by
      ext x; simp [N, Set.mem_Icc]
    rw [hEq]
    exact (isClosed_singleton.preimage (EuclideanSpace.proj 0).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj 1).continuous)
  have hmin : u_tilde ∈ manifoldArgminSet N Jtilde := by
    rw [mem_manifoldArgminSet_iff, hN_closed.closure_eq]
    refine ⟨hu_mem, fun w ⟨hw0, _, hw1b⟩ ↦ ?_⟩
    simp only [Jtilde, J, residualLoss_apply, Real.rpow_two, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, shearResidualOp_apply, PiLp.sub_apply, Fin.isValue]
    simp only [u_tilde, ℓ, hw0]
    norm_num
    nlinarith [sq_nonneg (w 1 - 1 / 2)]
  have hopt : HasOptimisationError N Jtilde u_tilde 1 :=
    ⟨hu_mem, u_tilde, hmin, by simp⟩
  have hstrang := nonlinear_strang_rel_of_isWellPosed shearResidualOp 4 1 ℓ
    (by norm_num : (1 : ℝ) ≤ 2) hrel (by norm_num) hopt
  exact ⟨hrel, by norm_num, hopt, hstrang.2.2⟩

end ConcreteWitnesses

end Papers.arxiv_2605_00308
