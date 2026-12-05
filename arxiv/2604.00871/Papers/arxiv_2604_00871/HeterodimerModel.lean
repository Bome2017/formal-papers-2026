module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes G. Borgqvist, "Analytical
   characterisation of the Mi- and To-phases in HeMiTo dynamics: exponential growth and logistic
   saturation of toxic prion-like proteins", arXiv:2604.00871 (v1),
   https://arxiv.org/abs/2604.00871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dimensionless Heterodimer Model, Steady States, and Outer He-Phase Solutions

Core mathematical definitions and preliminary dynamical properties for the dimensionless class of
prion-like heterodimer models studied in Borgqvist (`arXiv:2604.00871v1`, Sections 1 and 2):

1. **Heterodimer ODE system (`healthyField`, `toxicField`, `heterodimerField`)**:
   the coupled system `u' = c₁ - c₂ * u - ε * u * v * f(v)`, `v' = ε * v * (u * f(v) - 1)`,
   solution predicates `IsHeterodimerSolOn` and `IsHeterodimerSol`, and local existence
   `exists_local_heterodimerSol` for continuously differentiable conversion functions `f`.
2. **Steady states and feasibility curve (`healthySteadyState`, `toxicSteadyState`,
   `stabilityBoundCurve`, `IsStableToxicSteadyState`)**:
   equilibrium verification for `HSS = (c₁ / c₂, 0)` and `TSS = (1 / f(v₂*), v₂*)`, equivalence
   between the toxic steady-state root equation and `f(v₂*) = g(v₂*)` for
   `g(v) = c₂ / (c₁ - ε * v)`, positivity of `c₁ - ε * v` on `[0, v₂*]`, and Jacobian
   linearization showing `HSS` has negative determinant (saddle) while `TSS` has negative trace
   and positive determinant (Hurwitz stability).
3. **Outer He-phase solutions (`outerHealthy`, `outerToxic`)**:
   closed-form `ε = 0` outer solutions `u_He(τ) = c₁ / c₂ - (c₁ / c₂ - u₀) * exp(-c₂ * τ)` and
   `v_He(τ) = v₀`, uniqueness on `[0, T]`, and asymptotic matching limits `(c₁ / c₂, v₀)` as
   `τ → ∞`.

## Main declarations

- `Papers.«arxiv-2604.00871».healthyField`, `Papers.«arxiv-2604.00871».toxicField`,
  `Papers.«arxiv-2604.00871».heterodimerField`,
  `Papers.«arxiv-2604.00871».IsHeterodimerSolOn`, `Papers.«arxiv-2604.00871».IsHeterodimerSol`,
  `Papers.«arxiv-2604.00871».exists_local_heterodimerSol`.
- `Papers.«arxiv-2604.00871».healthySteadyState`,
  `Papers.«arxiv-2604.00871».heterodimerField_healthySteadyState`,
  `Papers.«arxiv-2604.00871».toxicSteadyStateU`, `Papers.«arxiv-2604.00871».toxicSteadyStateV`,
  `Papers.«arxiv-2604.00871».toxicSteadyState`,
  `Papers.«arxiv-2604.00871».IsToxicSteadyStateRoot`,
  `Papers.«arxiv-2604.00871».heterodimerField_toxicSteadyState`.
- `Papers.«arxiv-2604.00871».stabilityBoundCurve`,
  `Papers.«arxiv-2604.00871».IsStableToxicSteadyState`,
  `Papers.«arxiv-2604.00871».heterodimerJacobian`,
  `Papers.«arxiv-2604.00871».heterodimerJacobian_healthySteadyState_det_neg`,
  `Papers.«arxiv-2604.00871».heterodimerJacobian_toxicSteadyState_hurwitz`.
- `Papers.«arxiv-2604.00871».outerHealthy`, `Papers.«arxiv-2604.00871».outerToxic`,
  `Papers.«arxiv-2604.00871».isHeterodimerSol_outer`,
  `Papers.«arxiv-2604.00871».outer_unique_of_eps_zero`,
  `Papers.«arxiv-2604.00871».tendsto_outerHealthy_atTop`,
  `Papers.«arxiv-2604.00871».tendsto_outerToxic_atTop`.

## Source correspondence

- `2026_Borgqvist_HeMiTo_exponential_logistic_arxiv.tex`
  (`arXiv:2604.00871v1`):
  - Eqs. `\eqref{eq:ODE_u}`–`\eqref{eq:IC_u_and_v}`: `healthyField`, `toxicField`,
    `heterodimerField`, `IsHeterodimerSolOn`, `IsHeterodimerSol`.
  - Eq. `\eqref{eq:HSS}`: `healthySteadyState`, `heterodimerField_healthySteadyState`.
  - Eqs. `\eqref{eq:v_2_star}`–`\eqref{eq:TSS}`: `toxicSteadyStateU`, `toxicSteadyStateV`,
    `toxicSteadyState`, `IsToxicSteadyStateRoot`, `heterodimerField_toxicSteadyState`.
  - Eqs. `\eqref{eq:g}`–`\eqref{eq:f_bound_by_g}`: `stabilityBoundCurve`,
    `IsStableToxicSteadyState`, `heterodimerJacobian_healthySteadyState_det_neg`,
    `heterodimerJacobian_toxicSteadyState_hurwitz`.
  - Eqs. `\eqref{eq:u_He}`–`\eqref{eq:v_He}`: `outerHealthy`, `outerToxic`,
    `isHeterodimerSol_outer`, `outer_unique_of_eps_zero`, `tendsto_outerHealthy_atTop`.
-/

@[expose] public section

open Filter Matrix Set Topology

namespace Papers.arxiv_2604_00871

/-! ### 1. Heterodimer Vector Field and ODE Solutions -/

section VectorField

/-- Right-hand side of the dimensionless healthy-species ODE
`du/dτ = c₁ - c₂ * u - ε * u * v * f(v)`. -/
def healthyField (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (u v : ℝ) : ℝ :=
  c₁ - c₂ * u - ε * u * v * f v

theorem healthyField_def (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) :
    healthyField c₁ c₂ ε f = fun u v ↦ c₁ - c₂ * u - ε * u * v * f v := rfl

@[simp, grind =] theorem healthyField_apply (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (u v : ℝ) :
    healthyField c₁ c₂ ε f u v = c₁ - c₂ * u - ε * u * v * f v := rfl

/-- Right-hand side of the dimensionless toxic-species ODE
`dv/dτ = ε * v * (u * f(v) - 1)`. -/
def toxicField (ε : ℝ) (f : ℝ → ℝ) (u v : ℝ) : ℝ :=
  ε * v * (u * f v - 1)

theorem toxicField_def (ε : ℝ) (f : ℝ → ℝ) :
    toxicField ε f = fun u v ↦ ε * v * (u * f v - 1) := rfl

@[simp, grind =] theorem toxicField_apply (ε : ℝ) (f : ℝ → ℝ) (u v : ℝ) :
    toxicField ε f u v = ε * v * (u * f v - 1) := rfl

/-- Coupled planar vector field `(healthyField, toxicField)` of the dimensionless heterodimer
model on `ℝ × ℝ`. -/
def heterodimerField (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (healthyField c₁ c₂ ε f p.1 p.2, toxicField ε f p.1 p.2)

theorem heterodimerField_def (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) :
    heterodimerField c₁ c₂ ε f =
      fun p ↦ (healthyField c₁ c₂ ε f p.1 p.2, toxicField ε f p.1 p.2) := rfl

@[simp, grind =] theorem heterodimerField_apply (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) :
    heterodimerField c₁ c₂ ε f p =
      (healthyField c₁ c₂ ε f p.1 p.2, toxicField ε f p.1 p.2) := rfl

/-- A pair of trajectories `(u, v)` solves the dimensionless heterodimer ODE system within `s ⊆ ℝ`
if `u` and `v` have within-set derivatives given by `healthyField` and `toxicField` at every
`τ ∈ s`. -/
def IsHeterodimerSolOn (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (u v : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ τ ∈ s,
    HasDerivWithinAt u (healthyField c₁ c₂ ε f (u τ) (v τ)) s τ ∧
      HasDerivWithinAt v (toxicField ε f (u τ) (v τ)) s τ

theorem isHeterodimerSolOn_def (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (u v : ℝ → ℝ) (s : Set ℝ) :
    IsHeterodimerSolOn c₁ c₂ ε f u v s =
      (∀ τ ∈ s,
        HasDerivWithinAt u (healthyField c₁ c₂ ε f (u τ) (v τ)) s τ ∧
          HasDerivWithinAt v (toxicField ε f (u τ) (v τ)) s τ) := rfl

@[simp, grind =] theorem isHeterodimerSolOn_iff (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (u v : ℝ → ℝ)
    (s : Set ℝ) :
    IsHeterodimerSolOn c₁ c₂ ε f u v s ↔
      ∀ τ ∈ s,
        HasDerivWithinAt u (healthyField c₁ c₂ ε f (u τ) (v τ)) s τ ∧
          HasDerivWithinAt v (toxicField ε f (u τ) (v τ)) s τ := Iff.rfl

/-- Subset restriction of `IsHeterodimerSolOn`. -/
theorem IsHeterodimerSolOn.mono {c₁ c₂ ε : ℝ} {f : ℝ → ℝ} {u v : ℝ → ℝ} {s₁ s₂ : Set ℝ}
    (h : IsHeterodimerSolOn c₁ c₂ ε f u v s₂) (hs : s₁ ⊆ s₂) :
    IsHeterodimerSolOn c₁ c₂ ε f u v s₁ :=
  fun τ hτ ↦ ⟨(h τ (hs hτ)).1.mono hs, (h τ (hs hτ)).2.mono hs⟩

/-- Continuity of a heterodimer solution on its domain `s`. -/
theorem IsHeterodimerSolOn.continuousOn {c₁ c₂ ε : ℝ} {f : ℝ → ℝ} {u v : ℝ → ℝ} {s : Set ℝ}
    (h : IsHeterodimerSolOn c₁ c₂ ε f u v s) :
    ContinuousOn u s ∧ ContinuousOn v s :=
  ⟨fun τ hτ ↦ (h τ hτ).1.continuousWithinAt, fun τ hτ ↦ (h τ hτ).2.continuousWithinAt⟩

/-- Interior points of a domain `s` admit full two-sided derivatives `HasDerivAt`. -/
theorem IsHeterodimerSolOn.hasDerivAt {c₁ c₂ ε : ℝ} {f : ℝ → ℝ} {u v : ℝ → ℝ} {s : Set ℝ}
    {τ : ℝ} (h : IsHeterodimerSolOn c₁ c₂ ε f u v s) (hs : s ∈ 𝓝 τ) :
    HasDerivAt u (healthyField c₁ c₂ ε f (u τ) (v τ)) τ ∧
      HasDerivAt v (toxicField ε f (u τ) (v τ)) τ :=
  let ⟨hu, hv⟩ := h τ (mem_of_mem_nhds hs)
  ⟨hu.hasDerivAt hs, hv.hasDerivAt hs⟩

/-- A pair of trajectories `(u, v)` solves the dimensionless heterodimer ODE system globally on
`ℝ`. -/
def IsHeterodimerSol (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (u v : ℝ → ℝ) : Prop :=
  ∀ τ,
    HasDerivAt u (healthyField c₁ c₂ ε f (u τ) (v τ)) τ ∧
      HasDerivAt v (toxicField ε f (u τ) (v τ)) τ

theorem isHeterodimerSol_def (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (u v : ℝ → ℝ) :
    IsHeterodimerSol c₁ c₂ ε f u v =
      (∀ τ,
        HasDerivAt u (healthyField c₁ c₂ ε f (u τ) (v τ)) τ ∧
          HasDerivAt v (toxicField ε f (u τ) (v τ)) τ) := rfl

@[simp, grind =] theorem isHeterodimerSol_iff (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (u v : ℝ → ℝ) :
    IsHeterodimerSol c₁ c₂ ε f u v ↔
      ∀ τ,
        HasDerivAt u (healthyField c₁ c₂ ε f (u τ) (v τ)) τ ∧
          HasDerivAt v (toxicField ε f (u τ) (v τ)) τ := Iff.rfl

/-- Every global heterodimer solution restricts to a solution on any subset `s ⊆ ℝ`. -/
theorem IsHeterodimerSol.on {c₁ c₂ ε : ℝ} {f : ℝ → ℝ} {u v : ℝ → ℝ}
    (h : IsHeterodimerSol c₁ c₂ ε f u v) (s : Set ℝ) :
    IsHeterodimerSolOn c₁ c₂ ε f u v s :=
  fun τ _ ↦ ⟨(h τ).1.hasDerivWithinAt, (h τ).2.hasDerivWithinAt⟩

/-- Every global heterodimer solution is continuous on `ℝ`. -/
theorem IsHeterodimerSol.continuous {c₁ c₂ ε : ℝ} {f : ℝ → ℝ} {u v : ℝ → ℝ}
    (h : IsHeterodimerSol c₁ c₂ ε f u v) :
    Continuous u ∧ Continuous v :=
  ⟨continuous_iff_continuousAt.mpr fun τ ↦ (h τ).1.continuousAt,
    continuous_iff_continuousAt.mpr fun τ ↦ (h τ).2.continuousAt⟩

/-- Local existence of solutions to the heterodimer ODE system on an open interval around `τ₀`
for any continuously differentiable conversion function `f : ℝ → ℝ`. -/
theorem exists_local_heterodimerSol (c₁ c₂ ε u₀ v₀ τ₀ : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ∃ u v : ℝ → ℝ, ∃ δ > (0 : ℝ),
      u τ₀ = u₀ ∧ v τ₀ = v₀ ∧
        IsHeterodimerSolOn c₁ c₂ ε f u v (Ioo (τ₀ - δ) (τ₀ + δ)) := by
  have hf_snd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ f p.2) := hf.comp contDiff_snd
  have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ healthyField c₁ c₂ ε f p.1 p.2) := by
    simp only [healthyField_def]
    exact ((contDiff_const.sub (contDiff_const.mul contDiff_fst)).sub
      (((contDiff_const.mul contDiff_fst).mul contDiff_snd).mul hf_snd))
  have h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ toxicField ε f p.1 p.2) := by
    simp only [toxicField_def]
    exact (contDiff_const.mul contDiff_snd).mul
      ((contDiff_fst.mul hf_snd).sub contDiff_const)
  have hfield : ContDiff ℝ 1 (heterodimerField c₁ c₂ ε f) := h1.prodMk h2
  have hfieldAt := hfield.contDiffAt (x := (u₀, v₀))
  obtain ⟨α, hα0, δ, hδ, hα⟩ :=
    hfieldAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ τ₀
  refine ⟨fun τ ↦ (α τ).1, fun τ ↦ (α τ).2, δ, hδ,
    congrArg Prod.fst hα0, congrArg Prod.snd hα0, fun τ hτ ↦ ?_⟩
  have hd := (hα τ hτ).hasDerivWithinAt (s := Ioo (τ₀ - δ) (τ₀ + δ))
  exact ⟨(hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := α τ)).comp_hasDerivWithinAt τ hd,
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := α τ)).comp_hasDerivWithinAt τ hd⟩

end VectorField

/-! ### 2. Healthy and Toxic Steady States -/

section SteadyStates

/-- The healthy steady state `HSS = (u₁*, v₁*) = (c₁ / c₂, 0)`. -/
noncomputable def healthySteadyState (c₁ c₂ : ℝ) : ℝ × ℝ :=
  (c₁ / c₂, 0)

theorem healthySteadyState_def (c₁ c₂ : ℝ) :
    healthySteadyState c₁ c₂ = (c₁ / c₂, 0) := rfl

@[simp, grind =] theorem healthySteadyState_apply (c₁ c₂ : ℝ) :
    healthySteadyState c₁ c₂ = (c₁ / c₂, 0) := rfl

/-- For `c₂ ≠ 0`, `healthySteadyState c₁ c₂` is an equilibrium of `heterodimerField`. -/
theorem heterodimerField_healthySteadyState {c₁ c₂ ε : ℝ} (hc₂ : c₂ ≠ 0) (f : ℝ → ℝ) :
    heterodimerField c₁ c₂ ε f (healthySteadyState c₁ c₂) = (0, 0) := by
  simp only [heterodimerField_apply, healthySteadyState_apply, healthyField_apply,
    toxicField_apply]
  ext <;> simp [mul_div_cancel₀ c₁ hc₂]

/-- The constant trajectory at `healthySteadyState c₁ c₂` solves `IsHeterodimerSol`. -/
theorem isHeterodimerSol_const_healthySteadyState {c₁ c₂ ε : ℝ} (hc₂ : c₂ ≠ 0) (f : ℝ → ℝ) :
    IsHeterodimerSol c₁ c₂ ε f (fun _ ↦ c₁ / c₂) (fun _ ↦ 0) := by
  intro τ
  have heq := heterodimerField_healthySteadyState (c₁ := c₁) (ε := ε) hc₂ f
  simp only [heterodimerField_apply, healthySteadyState_apply, Prod.mk.injEq] at heq
  exact ⟨(hasDerivAt_const τ (c₁ / c₂)).congr_deriv heq.1.symm,
    (hasDerivAt_const τ (0 : ℝ)).congr_deriv heq.2.symm⟩

/-- Healthy component `u₂* = 1 / f(v₂*)` of the toxic steady state. -/
noncomputable def toxicSteadyStateU (f : ℝ → ℝ) (v₂Star : ℝ) : ℝ :=
  1 / f v₂Star

theorem toxicSteadyStateU_def (f : ℝ → ℝ) (v₂Star : ℝ) :
    toxicSteadyStateU f v₂Star = 1 / f v₂Star := rfl

@[simp, grind =] theorem toxicSteadyStateU_apply (f : ℝ → ℝ) (v₂Star : ℝ) :
    toxicSteadyStateU f v₂Star = 1 / f v₂Star := rfl

/-- Toxic component `v₂* = (1 / ε) * (c₁ - c₂ / f(v₂*))` of the toxic steady state. -/
noncomputable def toxicSteadyStateV (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (v₂Star : ℝ) : ℝ :=
  (1 / ε) * (c₁ - c₂ / f v₂Star)

theorem toxicSteadyStateV_def (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (v₂Star : ℝ) :
    toxicSteadyStateV c₁ c₂ ε f v₂Star = (1 / ε) * (c₁ - c₂ / f v₂Star) := rfl

@[simp, grind =] theorem toxicSteadyStateV_apply (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (v₂Star : ℝ) :
    toxicSteadyStateV c₁ c₂ ε f v₂Star = (1 / ε) * (c₁ - c₂ / f v₂Star) := rfl

/-- The toxic steady state `TSS = (u₂*, v₂*) = (1 / f(v₂*), (1 / ε) * (c₁ - c₂ / f(v₂*)))`. -/
noncomputable def toxicSteadyState (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (v₂Star : ℝ) : ℝ × ℝ :=
  (toxicSteadyStateU f v₂Star, toxicSteadyStateV c₁ c₂ ε f v₂Star)

theorem toxicSteadyState_def (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (v₂Star : ℝ) :
    toxicSteadyState c₁ c₂ ε f v₂Star =
      (toxicSteadyStateU f v₂Star, toxicSteadyStateV c₁ c₂ ε f v₂Star) := rfl

@[simp, grind =] theorem toxicSteadyState_apply (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (v₂Star : ℝ) :
    toxicSteadyState c₁ c₂ ε f v₂Star =
      (toxicSteadyStateU f v₂Star, toxicSteadyStateV c₁ c₂ ε f v₂Star) := rfl

/-- Existence condition for a positive toxic steady state `v₂* > 0` with `f(v₂*) > 0` solving
`v₂* = (1 / ε) * (c₁ - c₂ / f(v₂*))`. -/
def IsToxicSteadyStateRoot (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (v₂Star : ℝ) : Prop :=
  0 < v₂Star ∧ 0 < f v₂Star ∧ v₂Star = (1 / ε) * (c₁ - c₂ / f v₂Star)

theorem isToxicSteadyStateRoot_def (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (v₂Star : ℝ) :
    IsToxicSteadyStateRoot c₁ c₂ ε f v₂Star =
      (0 < v₂Star ∧ 0 < f v₂Star ∧ v₂Star = (1 / ε) * (c₁ - c₂ / f v₂Star)) := rfl

@[simp, grind =] theorem isToxicSteadyStateRoot_iff (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (v₂Star : ℝ) :
    IsToxicSteadyStateRoot c₁ c₂ ε f v₂Star ↔
      0 < v₂Star ∧ 0 < f v₂Star ∧ v₂Star = (1 / ε) * (c₁ - c₂ / f v₂Star) := Iff.rfl

/-- At a toxic steady-state root `v₂*`, `toxicSteadyStateV c₁ c₂ ε f v₂Star = v₂*`. -/
theorem toxicSteadyStateV_eq_of_root {c₁ c₂ ε v₂Star : ℝ} {f : ℝ → ℝ}
    (hroot : IsToxicSteadyStateRoot c₁ c₂ ε f v₂Star) :
    toxicSteadyStateV c₁ c₂ ε f v₂Star = v₂Star :=
  hroot.2.2.symm

/-- Algebraic identity `c₁ - c₂ / f(v₂*) = ε * v₂*` at a toxic steady-state root (`ε ≠ 0`). -/
theorem c₁_sub_div_eq_mul_of_root {c₁ c₂ ε v₂Star : ℝ} {f : ℝ → ℝ}
    (hε : ε ≠ 0) (hroot : IsToxicSteadyStateRoot c₁ c₂ ε f v₂Star) :
    c₁ - c₂ / f v₂Star = ε * v₂Star := by
  have h := hroot.2.2
  field_simp [hε] at h
  linarith

/-- Algebraic identity `c₁ * f(v₂*) = c₂ + ε * v₂* * f(v₂*)` at a toxic steady-state root
(`ε ≠ 0`). -/
theorem c₁_mul_f_eq_of_root {c₁ c₂ ε v₂Star : ℝ} {f : ℝ → ℝ}
    (hε : ε ≠ 0) (hroot : IsToxicSteadyStateRoot c₁ c₂ ε f v₂Star) :
    c₁ * f v₂Star = c₂ + ε * v₂Star * f v₂Star := by
  have hf_ne : f v₂Star ≠ 0 := hroot.2.1.ne'
  have h := c₁_sub_div_eq_mul_of_root hε hroot
  field_simp [hf_ne] at h
  linarith

/-- At a toxic steady-state root (`ε ≠ 0`), `toxicSteadyState c₁ c₂ ε f v₂Star` is an
equilibrium of `heterodimerField`. -/
theorem heterodimerField_toxicSteadyState {c₁ c₂ ε v₂Star : ℝ} {f : ℝ → ℝ}
    (hε : ε ≠ 0) (hroot : IsToxicSteadyStateRoot c₁ c₂ ε f v₂Star) :
    heterodimerField c₁ c₂ ε f (toxicSteadyState c₁ c₂ ε f v₂Star) = (0, 0) := by
  have hf_ne : f v₂Star ≠ 0 := hroot.2.1.ne'
  have hc := c₁_sub_div_eq_mul_of_root hε hroot
  simp only [heterodimerField_apply, toxicSteadyState_apply, toxicSteadyStateU_apply,
    toxicSteadyStateV_eq_of_root hroot, healthyField_apply, toxicField_apply]
  ext
  · simp only
    have hmul : ε * (1 / f v₂Star) * v₂Star * f v₂Star = ε * v₂Star := by
      field_simp [hf_ne]
    have hdiv : c₂ * (1 / f v₂Star) = c₂ / f v₂Star := by ring
    linarith
  · simp [inv_mul_cancel₀ hf_ne]

/-- The constant trajectory at `(toxicSteadyStateU f v₂Star, v₂Star)` solves
`IsHeterodimerSol`. -/
theorem isHeterodimerSol_const_toxicSteadyState {c₁ c₂ ε v₂Star : ℝ} {f : ℝ → ℝ}
    (hε : ε ≠ 0) (hroot : IsToxicSteadyStateRoot c₁ c₂ ε f v₂Star) :
    IsHeterodimerSol c₁ c₂ ε f (fun _ ↦ toxicSteadyStateU f v₂Star) (fun _ ↦ v₂Star) := by
  intro τ
  have heq := heterodimerField_toxicSteadyState hε hroot
  simp only [heterodimerField_apply, toxicSteadyState_apply,
    toxicSteadyStateV_eq_of_root hroot, Prod.mk.injEq] at heq
  exact ⟨(hasDerivAt_const τ (toxicSteadyStateU f v₂Star)).congr_deriv heq.1.symm,
    (hasDerivAt_const τ v₂Star).congr_deriv heq.2.symm⟩

end SteadyStates

/-! ### 3. Feasibility Curve and Linear Stability of Steady States -/

section StabilityAndJacobian

/-- Auxiliary feasibility/stability function `g(v) = c₂ / (c₁ - ε * v)`. -/
noncomputable def stabilityBoundCurve (c₁ c₂ ε v : ℝ) : ℝ :=
  c₂ / (c₁ - ε * v)

theorem stabilityBoundCurve_def (c₁ c₂ ε : ℝ) :
    stabilityBoundCurve c₁ c₂ ε = fun v ↦ c₂ / (c₁ - ε * v) := rfl

@[simp, grind =] theorem stabilityBoundCurve_apply (c₁ c₂ ε v : ℝ) :
    stabilityBoundCurve c₁ c₂ ε v = c₂ / (c₁ - ε * v) := rfl

/-- Biologically feasible stability conditions on `f` and `g`: `v₂*` is a positive toxic
steady-state root, `f(v) > g(v)` for all `v ∈ [0, v₂*)`, `f(v₂*) = g(v₂*)`, and
`f'(v₂*) ≤ 0`. -/
def IsStableToxicSteadyState (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (v₂Star : ℝ) : Prop :=
  IsToxicSteadyStateRoot c₁ c₂ ε f v₂Star ∧
    (∀ v ∈ Ico 0 v₂Star, stabilityBoundCurve c₁ c₂ ε v < f v) ∧
    f v₂Star = stabilityBoundCurve c₁ c₂ ε v₂Star ∧
    deriv f v₂Star ≤ 0

theorem isStableToxicSteadyState_def (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (v₂Star : ℝ) :
    IsStableToxicSteadyState c₁ c₂ ε f v₂Star =
      (IsToxicSteadyStateRoot c₁ c₂ ε f v₂Star ∧
        (∀ v ∈ Ico 0 v₂Star, stabilityBoundCurve c₁ c₂ ε v < f v) ∧
        f v₂Star = stabilityBoundCurve c₁ c₂ ε v₂Star ∧
        deriv f v₂Star ≤ 0) := rfl

@[simp, grind =] theorem isStableToxicSteadyState_iff (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (v₂Star : ℝ) :
    IsStableToxicSteadyState c₁ c₂ ε f v₂Star ↔
      IsToxicSteadyStateRoot c₁ c₂ ε f v₂Star ∧
        (∀ v ∈ Ico 0 v₂Star, stabilityBoundCurve c₁ c₂ ε v < f v) ∧
        f v₂Star = stabilityBoundCurve c₁ c₂ ε v₂Star ∧
        deriv f v₂Star ≤ 0 := Iff.rfl

/-- Positivity of `c₁ - ε * v₂*` at any toxic steady-state root (`c₂ > 0`, `ε ≠ 0`). -/
theorem c₁_sub_mul_v₂Star_pos {c₁ c₂ ε v₂Star : ℝ} {f : ℝ → ℝ}
    (hc₂ : 0 < c₂) (hε : ε ≠ 0) (hroot : IsToxicSteadyStateRoot c₁ c₂ ε f v₂Star) :
    0 < c₁ - ε * v₂Star := by
  have hc := c₁_sub_div_eq_mul_of_root hε hroot
  have hdiv : 0 < c₂ / f v₂Star := div_pos hc₂ hroot.2.1
  linarith

/-- Uniform positivity of `c₁ - ε * v` for all `v ∈ [0, v₂*]` (`c₂ > 0`, `ε > 0`). -/
theorem c₁_sub_mul_pos_of_mem_Icc {c₁ c₂ ε v₂Star v : ℝ} {f : ℝ → ℝ}
    (hc₂ : 0 < c₂) (hε : 0 < ε) (hroot : IsToxicSteadyStateRoot c₁ c₂ ε f v₂Star)
    (hv : v ∈ Icc 0 v₂Star) :
    0 < c₁ - ε * v := by
  have h1 := c₁_sub_mul_v₂Star_pos hc₂ hε.ne' hroot
  nlinarith [hv.2]

/-- Equivalence between `f(v₂*) = g(v₂*)` and the toxic steady-state equation
`v₂* = (1 / ε) * (c₁ - c₂ / f(v₂*))` when `ε ≠ 0`, `f(v₂*) ≠ 0`, and `c₁ - ε * v₂* ≠ 0`. -/
theorem f_eq_stabilityBoundCurve_iff {c₁ c₂ ε v₂Star : ℝ} {f : ℝ → ℝ}
    (hε : ε ≠ 0) (hf : f v₂Star ≠ 0) (hden : c₁ - ε * v₂Star ≠ 0) :
    f v₂Star = stabilityBoundCurve c₁ c₂ ε v₂Star ↔
      v₂Star = (1 / ε) * (c₁ - c₂ / f v₂Star) := by
  rw [stabilityBoundCurve_apply]
  constructor
  · intro h
    field_simp [hden] at h
    field_simp [hε, hf]
    linarith
  · intro h
    field_simp [hε, hf] at h
    field_simp [hden]
    linarith

/-- At `v = 0`, TSS stability implies `c₂ / c₁ < f(0)` and `0 < f(0) * (c₁ / c₂) - 1`
(the saddle instability condition at HSS). -/
theorem f_zero_gt_div_of_stable {c₁ c₂ ε v₂Star : ℝ} {f : ℝ → ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hstab : IsStableToxicSteadyState c₁ c₂ ε f v₂Star) :
    c₂ / c₁ < f 0 ∧ 0 < f 0 * (c₁ / c₂) - 1 := by
  have h0_mem : (0 : ℝ) ∈ Ico 0 v₂Star := ⟨le_rfl, hstab.1.1⟩
  have hlt := hstab.2.1 0 h0_mem
  rw [stabilityBoundCurve_apply, mul_zero, sub_zero] at hlt
  refine ⟨hlt, ?_⟩
  have hmul : c₂ < f 0 * c₁ := (div_lt_iff₀ hc₁).mp hlt
  have hdiv : 1 < f 0 * (c₁ / c₂) := by
    rw [← mul_div_assoc, lt_div_iff₀ hc₂]
    linarith
  linarith

/-- Jacobian matrix of `heterodimerField c₁ c₂ ε f` at `(u, v)`. -/
noncomputable def heterodimerJacobian (c₂ ε : ℝ) (f : ℝ → ℝ) (u v : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -c₂ - ε * v * f v
    | 0, 1 => -ε * u * (f v + v * deriv f v)
    | 1, 0 => ε * v * f v
    | 1, 1 => ε * (u * f v - 1 + u * v * deriv f v)

/-- Fréchet differentiability of `heterodimerField c₁ c₂ ε f` at `(u, v)` with derivative
given by `heterodimerJacobian c₂ ε f u v` (via `ODE.prodMatrixCLM`). -/
theorem hasFDerivAt_heterodimerField (c₁ c₂ ε : ℝ) {f : ℝ → ℝ} {u v : ℝ}
    (hf : DifferentiableAt ℝ f v) :
    HasFDerivAt (heterodimerField c₁ c₂ ε f)
      (ODE.prodMatrixCLM (heterodimerJacobian c₂ ε f u v)) (u, v) := by
  have hfv : HasDerivAt f (deriv f v) v := hf.hasDerivAt
  have hu : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (u, v) :=
    hasFDerivAt_fst
  have hv : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) :=
    hasFDerivAt_snd
  have hf_comp : HasFDerivAt (fun p : ℝ × ℝ ↦ f p.2)
      ((deriv f v) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) :=
    hfv.comp_hasFDerivAt (u, v) hv
  have hvf : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 * f p.2)
      (v • ((deriv f v) • ContinuousLinearMap.snd ℝ ℝ ℝ) + (f v) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (u, v) := hv.mul hf_comp
  have huvf : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 * (p.2 * f p.2))
      (u • (v • ((deriv f v) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
          (f v) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        (v * f v) • ContinuousLinearMap.fst ℝ ℝ ℝ) (u, v) := hu.mul hvf
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ healthyField c₁ c₂ ε f p.1 p.2)
      ((0 - c₂ • ContinuousLinearMap.fst ℝ ℝ ℝ) -
        ε • (u • (v • ((deriv f v) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
            (f v) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
          (v * f v) • ContinuousLinearMap.fst ℝ ℝ ℝ)) (u, v) := by
    have heq : (fun p : ℝ × ℝ ↦ healthyField c₁ c₂ ε f p.1 p.2) =
        (fun p : ℝ × ℝ ↦ (c₁ - c₂ * p.1) - ε * (p.1 * (p.2 * f p.2))) := by
      ext p; simp [healthyField_apply]; ring
    rw [heq]
    exact ((hasFDerivAt_const c₁ (u, v)).sub (hu.const_mul c₂)).sub (huvf.const_mul ε)
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ toxicField ε f p.1 p.2)
      (ε • (u • (v • ((deriv f v) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
            (f v) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
          (v * f v) • ContinuousLinearMap.fst ℝ ℝ ℝ) -
        ε • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) := by
    have heq : (fun p : ℝ × ℝ ↦ toxicField ε f p.1 p.2) =
        (fun p : ℝ × ℝ ↦ ε * (p.1 * (p.2 * f p.2)) - ε * p.2) := by
      ext p; simp [toxicField_apply]; ring
    rw [heq]
    exact (huvf.const_mul ε).sub (hv.const_mul ε)
  refine (h1.prodMk h2).congr_fderiv ?_
  ext <;> simp [ODE.prodMatrixCLM_apply, heterodimerJacobian] <;> ring

/-- At the healthy steady state `HSS = (c₁ / c₂, 0)`, the Jacobian has strictly negative
determinant `-c₂ * ε * ((c₁ / c₂) * f(0) - 1) < 0` (saddle point). -/
theorem heterodimerJacobian_healthySteadyState_det_neg {c₁ c₂ ε v₂Star : ℝ} {f : ℝ → ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hε : 0 < ε)
    (hstab : IsStableToxicSteadyState c₁ c₂ ε f v₂Star) :
    (heterodimerJacobian c₂ ε f (c₁ / c₂) 0).det < 0 := by
  have hf0 := (f_zero_gt_div_of_stable hc₁ hc₂ hstab).2
  rw [Matrix.det_fin_two]
  simp only [heterodimerJacobian, Matrix.of_apply, mul_zero, sub_zero, zero_mul, add_zero]
  have hpos : 0 < c₂ * (ε * (c₁ / c₂ * f 0 - 1)) := by
    have hcomm : c₁ / c₂ * f 0 - 1 = f 0 * (c₁ / c₂) - 1 := by ring
    rw [hcomm]
    positivity
  linarith

/-- Consequently, for `C¹` conversion functions `f`, `healthySteadyState c₁ c₂` is not Lyapunov
stable (saddle instability). -/
theorem not_isLyapunovStable_healthySteadyState {c₁ c₂ ε v₂Star : ℝ} {f : ℝ → ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hε : 0 < ε) (hf : ContDiff ℝ 1 f)
    (hstab : IsStableToxicSteadyState c₁ c₂ ε f v₂Star) :
    ¬ ODE.IsLyapunovStable (heterodimerField c₁ c₂ ε f) (healthySteadyState c₁ c₂) := by
  have hf_snd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ f p.2) := hf.comp contDiff_snd
  have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ healthyField c₁ c₂ ε f p.1 p.2) := by
    simp only [healthyField_def]
    exact ((contDiff_const.sub (contDiff_const.mul contDiff_fst)).sub
      (((contDiff_const.mul contDiff_fst).mul contDiff_snd).mul hf_snd))
  have h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ toxicField ε f p.1 p.2) := by
    simp only [toxicField_def]
    exact (contDiff_const.mul contDiff_snd).mul
      ((contDiff_fst.mul hf_snd).sub contDiff_const)
  exact ODE.not_isLyapunovStable_of_contDiffAt_det_neg
    (heterodimerField_healthySteadyState hc₂.ne' f)
    (h1.prodMk h2).contDiffAt
    (hasFDerivAt_heterodimerField c₁ c₂ ε (hf.differentiable one_ne_zero).differentiableAt)
    (heterodimerJacobian_healthySteadyState_det_neg hc₁ hc₂ hε hstab)

/-- At the toxic steady state `TSS = (1 / f(v₂*), v₂*)`, the Jacobian is Hurwitz: its trace is
strictly negative and its determinant is strictly positive. -/
theorem heterodimerJacobian_toxicSteadyState_hurwitz {c₁ c₂ ε v₂Star : ℝ} {f : ℝ → ℝ}
    (hc₂ : 0 < c₂) (hε : 0 < ε) (hstab : IsStableToxicSteadyState c₁ c₂ ε f v₂Star) :
    (heterodimerJacobian c₂ ε f (toxicSteadyStateU f v₂Star) v₂Star).trace < 0 ∧
      0 < (heterodimerJacobian c₂ ε f (toxicSteadyStateU f v₂Star) v₂Star).det := by
  have hv₂ : 0 < v₂Star := hstab.1.1
  have hfv₂ : 0 < f v₂Star := hstab.1.2.1
  have hderiv : deriv f v₂Star ≤ 0 := hstab.2.2.2
  have hu₂_pos : 0 < toxicSteadyStateU f v₂Star := div_pos zero_lt_one hfv₂
  have hu₂_mul : toxicSteadyStateU f v₂Star * f v₂Star = 1 :=
    one_div_mul_cancel hfv₂.ne'
  have hu₂_mul_sq : toxicSteadyStateU f v₂Star * f v₂Star ^ 2 = f v₂Star := by
    rw [sq, ← mul_assoc, hu₂_mul, one_mul]
  constructor
  · rw [Matrix.trace_fin_two]
    simp only [heterodimerJacobian, Matrix.of_apply]
    have h1 : 0 < c₂ + ε * v₂Star * f v₂Star := by positivity
    have h2 : toxicSteadyStateU f v₂Star * v₂Star * deriv f v₂Star ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hu₂_pos.le hv₂.le) hderiv
    have h3 : ε * (toxicSteadyStateU f v₂Star * f v₂Star - 1 +
        toxicSteadyStateU f v₂Star * v₂Star * deriv f v₂Star) ≤ 0 := by
      rw [hu₂_mul, sub_self, zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos hε.le h2
    linarith
  · rw [Matrix.det_fin_two]
    simp only [heterodimerJacobian, Matrix.of_apply]
    have hdet_eq :
        (-c₂ - ε * v₂Star * f v₂Star) *
            (ε * (toxicSteadyStateU f v₂Star * f v₂Star - 1 +
              toxicSteadyStateU f v₂Star * v₂Star * deriv f v₂Star)) -
          -ε * toxicSteadyStateU f v₂Star * (f v₂Star + v₂Star * deriv f v₂Star) *
            (ε * v₂Star * f v₂Star) =
        ε ^ 2 * v₂Star * f v₂Star +
          c₂ * ε * toxicSteadyStateU f v₂Star * v₂Star * (-deriv f v₂Star) := by
      have hsq_term :
          ε ^ 2 * v₂Star * (toxicSteadyStateU f v₂Star * f v₂Star ^ 2) =
            ε ^ 2 * v₂Star * f v₂Star := by
        rw [hu₂_mul_sq]
      linear_combination (ε ^ 2 * v₂Star) * hu₂_mul_sq +
        (ε * (-c₂ - ε * v₂Star * f v₂Star)) * hu₂_mul
    rw [hdet_eq]
    have hpos1 : 0 < ε ^ 2 * v₂Star * f v₂Star := by positivity
    have hnonneg2 : 0 ≤ c₂ * ε * toxicSteadyStateU f v₂Star * v₂Star * (-deriv f v₂Star) := by
      have hneg : 0 ≤ -deriv f v₂Star := neg_nonneg.mpr hderiv
      positivity
    linarith

/-- Consequently, when `f` is differentiable at `v₂*`, `toxicSteadyState c₁ c₂ ε f v₂Star` is
locally asymptotically stable. -/
theorem isLocallyAsymptoticallyStable_toxicSteadyState {c₁ c₂ ε v₂Star : ℝ} {f : ℝ → ℝ}
    (hc₂ : 0 < c₂) (hε : 0 < ε) (hf : DifferentiableAt ℝ f v₂Star)
    (hstab : IsStableToxicSteadyState c₁ c₂ ε f v₂Star) :
    ODE.IsLocallyAsymptoticallyStable (heterodimerField c₁ c₂ ε f)
      (toxicSteadyState c₁ c₂ ε f v₂Star) := by
  have hhurw := heterodimerJacobian_toxicSteadyState_hurwitz hc₂ hε hstab
  have hfderiv := hasFDerivAt_heterodimerField c₁ c₂ ε
    (u := toxicSteadyStateU f v₂Star) (v := v₂Star) hf
  have hpts : (toxicSteadyStateU f v₂Star, v₂Star) = toxicSteadyState c₁ c₂ ε f v₂Star := by
    rw [toxicSteadyState_apply, toxicSteadyStateV_eq_of_root (c₁ := c₁) (c₂ := c₂) (ε := ε) hstab.1]
  rw [hpts] at hfderiv
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (heterodimerField_toxicSteadyState hε.ne' hstab.1) hfderiv hhurw.1 hhurw.2

end StabilityAndJacobian

/-! ### 4. Outer He-Phase Solutions -/

section OuterSolutions

/-- Leading-order outer solution `u_He(τ) = c₁ / c₂ - (c₁ / c₂ - u₀) * exp(-c₂ * τ)` describing
the healthy species during the initial He-phase. -/
noncomputable def outerHealthy (c₁ c₂ u₀ τ : ℝ) : ℝ :=
  c₁ / c₂ - (c₁ / c₂ - u₀) * Real.exp (-c₂ * τ)

theorem outerHealthy_def (c₁ c₂ u₀ : ℝ) :
    outerHealthy c₁ c₂ u₀ = fun τ ↦ c₁ / c₂ - (c₁ / c₂ - u₀) * Real.exp (-c₂ * τ) := rfl

@[simp, grind =] theorem outerHealthy_apply (c₁ c₂ u₀ τ : ℝ) :
    outerHealthy c₁ c₂ u₀ τ = c₁ / c₂ - (c₁ / c₂ - u₀) * Real.exp (-c₂ * τ) := rfl

/-- Leading-order outer solution `v_He(τ) = v₀` describing the toxic species during the initial
He-phase. -/
def outerToxic (v₀ _τ : ℝ) : ℝ :=
  v₀

theorem outerToxic_def (v₀ : ℝ) :
    outerToxic v₀ = fun _ ↦ v₀ := rfl

@[simp, grind =] theorem outerToxic_apply (v₀ τ : ℝ) :
    outerToxic v₀ τ = v₀ := rfl

/-- Initial value `u_He(0) = u₀`. -/
theorem outerHealthy_zero (c₁ c₂ u₀ : ℝ) :
    outerHealthy c₁ c₂ u₀ 0 = u₀ := by
  simp [outerHealthy_apply]

/-- Initial value `v_He(0) = v₀`. -/
@[simp, grind =] theorem outerToxic_zero (v₀ : ℝ) :
    outerToxic v₀ 0 = v₀ := rfl

/-- Pointwise derivative `u_He'(τ) = c₁ - c₂ * u_He(τ)` for `c₂ ≠ 0`. -/
theorem hasDerivAt_outerHealthy {c₁ c₂ : ℝ} (hc₂ : c₂ ≠ 0) (u₀ τ : ℝ) :
    HasDerivAt (outerHealthy c₁ c₂ u₀) (c₁ - c₂ * outerHealthy c₁ c₂ u₀ τ) τ := by
  have hexp : HasDerivAt (fun t ↦ Real.exp (-c₂ * t)) (Real.exp (-c₂ * τ) * (-c₂)) τ := by
    simpa using ((hasDerivAt_id τ).const_mul (-c₂)).exp
  have hfull : HasDerivAt (fun t ↦ c₁ / c₂ - (c₁ / c₂ - u₀) * Real.exp (-c₂ * t))
      (0 - (c₁ / c₂ - u₀) * (Real.exp (-c₂ * τ) * (-c₂))) τ :=
    (hasDerivAt_const τ (c₁ / c₂)).sub (hexp.const_mul (c₁ / c₂ - u₀))
  refine hfull.congr_deriv ?_
  rw [outerHealthy_apply]
  field_simp [hc₂]
  ring

/-- Pointwise derivative `v_He'(τ) = 0`. -/
theorem hasDerivAt_outerToxic (v₀ τ : ℝ) :
    HasDerivAt (outerToxic v₀) 0 τ :=
  hasDerivAt_const τ v₀

/-- `(outerHealthy, outerToxic)` solves the `ε = 0` outer heterodimer ODE system on `ℝ`. -/
theorem isHeterodimerSol_outer {c₁ c₂ : ℝ} (hc₂ : c₂ ≠ 0) (u₀ v₀ : ℝ) (f : ℝ → ℝ) :
    IsHeterodimerSol c₁ c₂ 0 f (outerHealthy c₁ c₂ u₀) (outerToxic v₀) := by
  intro τ
  refine ⟨?_, ?_⟩
  · simpa [healthyField_apply] using hasDerivAt_outerHealthy hc₂ u₀ τ
  · simpa [toxicField_apply] using hasDerivAt_outerToxic v₀ τ

/-- Uniqueness of the `ε = 0` outer solution on `[0, T]` with initial values `(u₀, v₀)`. -/
theorem outer_unique_of_eps_zero {c₁ c₂ T u₀ v₀ : ℝ} {f u v : ℝ → ℝ}
    (hc₂ : c₂ ≠ 0)
    (hsol : IsHeterodimerSolOn c₁ c₂ 0 f u v (Icc 0 T))
    (hu0 : u 0 = u₀) (hv0 : v 0 = v₀) :
    EqOn u (outerHealthy c₁ c₂ u₀) (Icc 0 T) ∧ EqOn v (outerToxic v₀) (Icc 0 T) := by
  have hu_cont : ContinuousOn u (Icc 0 T) := hsol.continuousOn.1
  have hv_cont : ContinuousOn v (Icc 0 T) := hsol.continuousOn.2
  have hu_eq : EqOn u (outerHealthy c₁ c₂ u₀) (Icc 0 T) := by
    refine ODE_solution_unique_of_mem_Icc_right (K := ‖c₂‖₊)
      (v := fun _ x ↦ c₁ - c₂ * x) (s := fun _ ↦ univ)
      (fun _ _ ↦ ?_) hu_cont (fun τ hτ ↦ ?_) (fun _ _ ↦ mem_univ _)
      (continuous_iff_continuousAt.mpr fun τ ↦
        (hasDerivAt_outerHealthy hc₂ u₀ τ).continuousAt).continuousOn
      (fun τ _ ↦ (hasDerivAt_outerHealthy hc₂ u₀ τ).hasDerivWithinAt)
      (fun _ _ ↦ mem_univ _) (by simp [hu0])
    · refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
      rw [Real.dist_eq, Real.dist_eq]
      have hsub : (c₁ - c₂ * x) - (c₁ - c₂ * y) = -c₂ * (x - y) := by ring
      rw [hsub, abs_mul, abs_neg, coe_nnNorm, Real.norm_eq_abs]
    · have hd := (hsol τ (Ico_subset_Icc_self hτ)).1
      simp only [healthyField_apply, zero_mul, sub_zero] at hd
      exact hd.mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE hτ.2) (Icc_subset_Icc hτ.1 le_rfl))
  have hv_eq : EqOn v (outerToxic v₀) (Icc 0 T) := by
    refine ODE_solution_unique_of_mem_Icc_right (K := 0)
      (v := fun _ _ ↦ (0 : ℝ)) (s := fun _ ↦ univ)
      (fun _ _ ↦ (LipschitzWith.const 0).lipschitzOnWith) hv_cont
      (fun τ hτ ↦ ?_) (fun _ _ ↦ mem_univ _)
      continuousOn_const (fun τ _ ↦ (hasDerivAt_outerToxic v₀ τ).hasDerivWithinAt)
      (fun _ _ ↦ mem_univ _) (by simp [hv0])
    have hd := (hsol τ (Ico_subset_Icc_self hτ)).2
    simp only [toxicField_apply, zero_mul] at hd
    exact hd.mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hτ.2) (Icc_subset_Icc hτ.1 le_rfl))
  exact ⟨hu_eq, hv_eq⟩

/-- Asymptotic matching limit `lim_{τ → ∞} u_He(τ) = c₁ / c₂` for `0 < c₂`. -/
theorem tendsto_outerHealthy_atTop {c₁ c₂ : ℝ} (hc₂ : 0 < c₂) (u₀ : ℝ) :
    Tendsto (outerHealthy c₁ c₂ u₀) atTop (𝓝 (c₁ / c₂)) := by
  have hexp : Tendsto (fun τ ↦ Real.exp (-c₂ * τ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hc₂) tendsto_id)
  have hmul : Tendsto (fun τ ↦ (c₁ / c₂ - u₀) * Real.exp (-c₂ * τ)) atTop (𝓝 0) := by
    simpa using hexp.const_mul (c₁ / c₂ - u₀)
  simpa [outerHealthy_def] using tendsto_const_nhds.sub hmul

/-- Asymptotic matching limit `lim_{τ → ∞} v_He(τ) = v₀`. -/
theorem tendsto_outerToxic_atTop (v₀ : ℝ) :
    Tendsto (outerToxic v₀) atTop (𝓝 v₀) :=
  tendsto_const_nhds

end OuterSolutions

end Papers.arxiv_2604_00871
