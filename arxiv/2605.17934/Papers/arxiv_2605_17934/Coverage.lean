module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Shen, Mengxin Yu, "Conditional
   Predictive Inference for General Structured Data with Group Symmetries", arXiv:2605.17934
   (v1), https://arxiv.org/abs/2605.17934. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17934.PinballOptimality
public import Papers.arxiv_2605_17934.Preliminaries

/-!
# C-SymmPI Near-Conditional Coverage and Projected Variant

This module formalizes the core C-SymmPI prediction set construction, general-group Haar objective,
near-conditional coverage guarantee under distributional invariance, and projected variant from
Sections 3.1, 3.2.1, 3.4, and Appendix G.2 of Shen and Yu, *Conditional Predictive Inference for
General Structured Data with Group Symmetries* (`arXiv:2605.17934v1`), under standard Lean axioms.

## Main declarations

* `cSymmpiObj`, `cSymmpiObj_orbit_invariant`, `cSymmpiObj_orbit_eq`,
  `chooseMin_cSymmpiObj_orbit_invariant`, `IsCSymmpiThreshold`, `isCSymmpiThreshold_of_chooseMin`,
  `exists_cSymmpiThreshold_of_exists_min`, `cSymmpiSet`, `penaltyError`, `interpError`: the
  regularized finite-group orbit-averaged pinball objective, its exact $\mathcal{G}$-orbit
  invariance, adaptive threshold optimality and existence, the C-SymmPI prediction set, and the
  penalty and interpolation coverage error functionals.
* `haarCSymmpiObj`, `haarCSymmpiObj_eq_cSymmpiObj_of_count`, `haarCSymmpiObj_orbit_invariant`:
  the general-group Haar-averaged pinball objective, its reduction to `cSymmpiObj` under normalized
  counting measure on finite groups, and its right-Haar $\mathcal{G}$-orbit invariance.
* `cSymmpi_orbit_subgrad_eq`, `cSymmpi_orbit_error_le`, `cSymmpi_integral_orbit_eq`,
  `cSymmpi_integral_interp_orbit_eq`, `cSymmpi_near_conditional_coverage`: pointwise orbit
  subgradient equation, deterministic orbit coverage error bound, distributional invariance
  identities, and the near-conditional coverage guarantee under distributional invariance.
* `projMap`, `projCSymmpiObj`, `projCSymmpiSet`, `covSet_projCSymmpiSet_eq`,
  `covIndicator_projCSymmpiSet_eq`, `projCSymmpi_near_conditional_coverage`: Projected C-SymmPI and
  its near-conditional coverage guarantee with respect to arbitrary feature embeddings
  $\mathrm{proj}(z) = \eta(\mathrm{obs}(z))$.
* `exists_cSymmpi_s3_joint_witness`: concrete non-degenerate joint non-vacuity witness on
  $S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,3)$ acting on $\{0, 1\}^3$ with quadratic
  regularization and a non-constant weighting function.

## Source correspondence

* Section 3.1 (`\label{sec:prediction_region}`, `method.tex:48-66`): `cSymmpiObj`,
  `cSymmpiObj_orbit_invariant`, `IsCSymmpiThreshold`,
  `isCSymmpiThreshold_of_chooseMin`, `exists_cSymmpiThreshold_of_exists_min`, `cSymmpiSet`,
  `penaltyError`, `interpError`, `haarCSymmpiObj`, `haarCSymmpiObj_eq_cSymmpiObj_of_count`,
  `haarCSymmpiObj_orbit_invariant`.
* Section 3.2.1, Theorem 3.1 and Appendix G.2
  (`\label{sec:proof_coverage}`, `appendix.tex:535-585`): `cSymmpi_orbit_subgrad_eq`,
  `cSymmpi_orbit_error_le`,
  `cSymmpi_integral_orbit_eq`, `cSymmpi_integral_interp_orbit_eq`,
  `cSymmpi_near_conditional_coverage`.
* Section 3.4, Corollary 3.1: `projMap`, `projCSymmpiObj`,
  `projCSymmpiSet`, `covSet_projCSymmpiSet_eq`, `covIndicator_projCSymmpiSet_eq`,
  `projCSymmpi_near_conditional_coverage`.
-/

public section

namespace Papers.arxiv_2605_17934

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

/-! ### Section 3.1: C-SymmPI Objective, Orbit Invariance, and Prediction Set -/

/-- The finite-group regularized orbit-averaged pinball objective for C-SymmPI:
$\frac{1}{|\mathcal{G}|} \sum_{g \in \mathcal{G}} \ell_\alpha(t(\mathrm{obs}(\rho(g)z)),
\psi(\tilde{\rho}(g)V(z))) + \mathcal{R}(t)$. -/
noncomputable def cSymmpiObj {G Z O Ztilde : Type*} [Fintype G]
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) (R : (O → ℝ) → ℝ) (z : Z) (t : O → ℝ) : ℝ :=
  (1 / (Fintype.card G : ℝ)) *
    (∑ g : G, pinballLoss α (t (obs (ρ g z))) (ψ (ρtilde g (V z)))) + R t

theorem cSymmpiObj_def {G Z O Ztilde : Type*} [Fintype G]
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) (R : (O → ℝ) → ℝ) (z : Z) (t : O → ℝ) :
    cSymmpiObj ρ ρtilde obs V ψ α R z t =
      (1 / (Fintype.card G : ℝ)) *
        (∑ g : G, pinballLoss α (t (obs (ρ g z))) (ψ (ρtilde g (V z)))) + R t := by
  rw [cSymmpiObj]

/-- Exact $\mathcal{G}$-orbit invariance of the C-SymmPI objective functional: if $\rho$ and
$\tilde{\rho}$ are group actions and $V$ is $\mathcal{G}$-deterministically equivariant, then the
objective value at $\rho(g)z$ coincides with the objective value at $z$ for every
$g \in \mathcal{G}$ and every candidate threshold function $t : \mathcal{O} \to \mathbb{R}$. -/
theorem cSymmpiObj_orbit_invariant {G Z O Ztilde : Type*} [Group G] [Fintype G]
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) (R : (O → ℝ) → ℝ)
    (hρ_mul : ∀ g₁ g₂ z, ρ (g₁ * g₂) z = ρ g₁ (ρ g₂ z))
    (hρtilde_mul : ∀ g₁ g₂ w, ρtilde (g₁ * g₂) w = ρtilde g₁ (ρtilde g₂ w))
    (hequiv : IsDetEquivariant ρ ρtilde V) (g : G) (z : Z) (t : O → ℝ) :
    cSymmpiObj ρ ρtilde obs V ψ α R (ρ g z) t = cSymmpiObj ρ ρtilde obs V ψ α R z t := by
  rw [cSymmpiObj_def, cSymmpiObj_def]
  congr 2
  have hsum :
      (∑ g' : G, pinballLoss α (t (obs (ρ g' (ρ g z)))) (ψ (ρtilde g' (V (ρ g z))))) =
        ∑ g' : G, pinballLoss α (t (obs (ρ (g' * g) z))) (ψ (ρtilde (g' * g) (V z))) := by
    refine Finset.sum_congr rfl fun g' _ ↦ ?_
    rw [← hρ_mul g' g z, (isDetEquivariant_def ρ ρtilde V).mp hequiv g z, ← hρtilde_mul g' g (V z)]
  rw [hsum]
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun _ ↦ rfl

/-- Functional $\mathcal{G}$-orbit invariance of `cSymmpiObj`: the entire objective functional
$(t \mapsto \mathrm{cSymmpiObj}\dots z\, t)$ is constant along each group orbit
$\{\rho(g)z : g \in \mathcal{G}\}$. -/
theorem cSymmpiObj_orbit_eq {G Z O Ztilde : Type*} [Group G] [Fintype G]
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) (R : (O → ℝ) → ℝ)
    (hρ_mul : ∀ g₁ g₂ z, ρ (g₁ * g₂) z = ρ g₁ (ρ g₂ z))
    (hρtilde_mul : ∀ g₁ g₂ w, ρtilde (g₁ * g₂) w = ρtilde g₁ (ρtilde g₂ w))
    (hequiv : IsDetEquivariant ρ ρtilde V) (g : G) (z : Z) :
    cSymmpiObj ρ ρtilde obs V ψ α R (ρ g z) = cSymmpiObj ρ ρtilde obs V ψ α R z := by
  funext t
  exact cSymmpiObj_orbit_invariant ρ ρtilde obs V ψ α R hρ_mul hρtilde_mul hequiv g z t

/-- Any minimizer-selection rule `chooseMin : ((O → ℝ) → ℝ) → (O → ℝ)` applied to `cSymmpiObj`
automatically produces an orbit-invariant adaptive threshold $\hat{t}_{\rho(g)z} = \hat{t}_z$. -/
theorem chooseMin_cSymmpiObj_orbit_invariant {G Z O Ztilde : Type*} [Group G] [Fintype G]
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) (R : (O → ℝ) → ℝ)
    (hρ_mul : ∀ g₁ g₂ z, ρ (g₁ * g₂) z = ρ g₁ (ρ g₂ z))
    (hρtilde_mul : ∀ g₁ g₂ w, ρtilde (g₁ * g₂) w = ρtilde g₁ (ρtilde g₂ w))
    (hequiv : IsDetEquivariant ρ ρtilde V)
    (chooseMin : ((O → ℝ) → ℝ) → (O → ℝ)) (g : G) (z : Z) :
    chooseMin (cSymmpiObj ρ ρtilde obs V ψ α R (ρ g z)) =
      chooseMin (cSymmpiObj ρ ρtilde obs V ψ α R z) := by
  rw [cSymmpiObj_orbit_eq ρ ρtilde obs V ψ α R hρ_mul hρtilde_mul hequiv g z]

/-- Adaptive threshold optimality predicate for C-SymmPI: a family of threshold functions
$\hat{t} : \mathcal{Z} \to \mathcal{O} \to \mathbb{R}$ is an optimal C-SymmPI threshold family if
(1) $\hat{t}_{\rho(g)z} = \hat{t}_z$ for all $g \in \mathcal{G}$ and $z \in \mathcal{Z}$, and
(2) for each $z \in \mathcal{Z}$, $\hat{t}_z$ minimizes `cSymmpiObj` along all line perturbations
$\hat{t}_z + \varepsilon f$. -/
def IsCSymmpiThreshold {G Z O Ztilde : Type*} [Fintype G]
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) (R : (O → ℝ) → ℝ) (t_hat : Z → O → ℝ) : Prop :=
  (∀ g : G, ∀ z : Z, t_hat (ρ g z) = t_hat z) ∧
    ∀ z : Z, ∀ f : O → ℝ, ∀ ε : ℝ,
      cSymmpiObj ρ ρtilde obs V ψ α R z (t_hat z) ≤
        cSymmpiObj ρ ρtilde obs V ψ α R z (t_hat z + ε • f)

theorem isCSymmpiThreshold_def {G Z O Ztilde : Type*} [Fintype G]
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) (R : (O → ℝ) → ℝ) (t_hat : Z → O → ℝ) :
    IsCSymmpiThreshold ρ ρtilde obs V ψ α R t_hat ↔
      (∀ g : G, ∀ z : Z, t_hat (ρ g z) = t_hat z) ∧
        ∀ z : Z, ∀ f : O → ℝ, ∀ ε : ℝ,
          cSymmpiObj ρ ρtilde obs V ψ α R z (t_hat z) ≤
            cSymmpiObj ρ ρtilde obs V ψ α R z (t_hat z + ε • f) := Iff.rfl

/-- Any minimizer-selection operator `chooseMin` that picks a global minimizer of the objective
`cSymmpiObj` for each $z \in \mathcal{Z}$ satisfies `IsCSymmpiThreshold`. -/
theorem isCSymmpiThreshold_of_chooseMin {G Z O Ztilde : Type*} [Group G] [Fintype G]
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) (R : (O → ℝ) → ℝ)
    (hρ_mul : ∀ g₁ g₂ z, ρ (g₁ * g₂) z = ρ g₁ (ρ g₂ z))
    (hρtilde_mul : ∀ g₁ g₂ w, ρtilde (g₁ * g₂) w = ρtilde g₁ (ρtilde g₂ w))
    (hequiv : IsDetEquivariant ρ ρtilde V)
    (chooseMin : ((O → ℝ) → ℝ) → (O → ℝ))
    (hmin : ∀ z : Z, ∀ t : O → ℝ,
      cSymmpiObj ρ ρtilde obs V ψ α R z (chooseMin (cSymmpiObj ρ ρtilde obs V ψ α R z)) ≤
        cSymmpiObj ρ ρtilde obs V ψ α R z t) :
    IsCSymmpiThreshold ρ ρtilde obs V ψ α R
      (fun z ↦ chooseMin (cSymmpiObj ρ ρtilde obs V ψ α R z)) :=
  (isCSymmpiThreshold_def _ _ _ _ _ _ _ _).mpr
    ⟨chooseMin_cSymmpiObj_orbit_invariant ρ ρtilde obs V ψ α R hρ_mul hρtilde_mul hequiv chooseMin,
      fun z _ _ ↦ hmin z _⟩

/-- Existence of an orbit-invariant optimal `IsCSymmpiThreshold` family whenever `cSymmpiObj`
attains a global minimum at every $z \in \mathcal{Z}$, constructed via `Classical.choose` on the
orbit-invariant objective functional. -/
theorem exists_cSymmpiThreshold_of_exists_min {G Z O Ztilde : Type*} [Group G] [Fintype G]
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) (R : (O → ℝ) → ℝ)
    (hρ_mul : ∀ g₁ g₂ z, ρ (g₁ * g₂) z = ρ g₁ (ρ g₂ z))
    (hρtilde_mul : ∀ g₁ g₂ w, ρtilde (g₁ * g₂) w = ρtilde g₁ (ρtilde g₂ w))
    (hequiv : IsDetEquivariant ρ ρtilde V)
    (hex : ∀ z : Z, ∃ t_min : O → ℝ, ∀ t : O → ℝ,
      cSymmpiObj ρ ρtilde obs V ψ α R z t_min ≤ cSymmpiObj ρ ρtilde obs V ψ α R z t) :
    ∃ t_hat : Z → O → ℝ, IsCSymmpiThreshold ρ ρtilde obs V ψ α R t_hat := by
  classical
  let chooseMin : ((O → ℝ) → ℝ) → (O → ℝ) := fun F ↦
    if h : ∃ t_min : O → ℝ, ∀ t : O → ℝ, F t_min ≤ F t then Classical.choose h else fun _ ↦ 0
  refine ⟨fun z ↦ chooseMin (cSymmpiObj ρ ρtilde obs V ψ α R z),
    isCSymmpiThreshold_of_chooseMin ρ ρtilde obs V ψ α R hρ_mul hρtilde_mul hequiv chooseMin
      fun z t ↦ ?_⟩
  dsimp [chooseMin]
  split_ifs with h
  · exact Classical.choose_spec h t
  · exact absurd (hex z) h

/-- The C-SymmPI prediction set
$T^{\mathrm{C\text{-}SymmPI}}(z_{\mathrm{obs}}) = \{z \in \mathcal{Z} :
\psi(V(z)) \le \hat{t}_z(z_{\mathrm{obs}}) \wedge \mathrm{obs}(z) = z_{\mathrm{obs}}\}$. -/
def cSymmpiSet {Z O Ztilde : Type*} (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ)
    (t_hat : Z → O → ℝ) (z_obs : O) : Set Z :=
  {z : Z | ψ (V z) ≤ t_hat z z_obs ∧ obs z = z_obs}

theorem cSymmpiSet_def {Z O Ztilde : Type*} (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ)
    (t_hat : Z → O → ℝ) (z_obs : O) :
    cSymmpiSet obs V ψ t_hat z_obs = {z : Z | ψ (V z) ≤ t_hat z z_obs ∧ obs z = z_obs} := by
  rw [cSymmpiSet]

@[simp, grind =]
theorem mem_cSymmpiSet_iff {Z O Ztilde : Type*} (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ)
    (t_hat : Z → O → ℝ) (z_obs : O) (z : Z) :
    z ∈ cSymmpiSet obs V ψ t_hat z_obs ↔ ψ (V z) ≤ t_hat z z_obs ∧ obs z = z_obs := Iff.rfl

theorem mem_cSymmpiSet_self_iff {Z O Ztilde : Type*} (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (t_hat : Z → O → ℝ) (z : Z) :
    z ∈ cSymmpiSet obs V ψ t_hat (obs z) ↔ ψ (V z) ≤ t_hat z (obs z) := by
  simp only [mem_cSymmpiSet_iff, and_true]

/-- Algebraic identity rewriting the centered coverage indicator
$\mathbf{1}\{z \in T^{\mathrm{C\text{-}SymmPI}}(\mathrm{obs}(z))\} - (1 - \alpha)$ as
$\alpha - \mathbf{1}\{\hat{t}_z(\mathrm{obs}(z)) < \psi(V(z))\}$. -/
theorem covIndicator_cSymmpiSet_sub_eq {Z O Ztilde : Type*} (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (t_hat : Z → O → ℝ) (α : ℝ) (z : Z) :
    covIndicator obs (cSymmpiSet obs V ψ t_hat) z - (1 - α) =
      α - if t_hat z (obs z) < ψ (V z) then (1 : ℝ) else 0 := by
  by_cases hle : ψ (V z) ≤ t_hat z (obs z)
  · have hmem : z ∈ cSymmpiSet obs V ψ t_hat (obs z) :=
      (mem_cSymmpiSet_iff obs V ψ t_hat (obs z) z).mpr ⟨hle, rfl⟩
    rw [covIndicator_of_mem hmem]
    split_ifs with hlt
    · exact absurd hlt (not_lt_of_ge hle)
    · ring
  · have hnotmem : z ∉ cSymmpiSet obs V ψ t_hat (obs z) := fun h ↦
      hle ((mem_cSymmpiSet_iff obs V ψ t_hat (obs z) z).mp h).1
    rw [covIndicator_of_notMem hnotmem]
    split_ifs with hlt
    · ring
    · exact absurd (lt_of_not_ge hle) hlt

/-- Pointwise bound $|\mathbf{1}\{z \in C(\mathrm{obs}(z))\} - (1 - \alpha)| \le 1 + \alpha$ when
$0 \le \alpha \le 1$. -/
theorem abs_covIndicator_sub_one_sub_le {Z O : Type*} (obs : Z → O) (C : O → Set Z)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (z : Z) :
    |covIndicator obs C z - (1 - α)| ≤ 1 + α := by
  by_cases hz : z ∈ C (obs z)
  · rw [covIndicator_of_mem hz]
    have h1 : (1 : ℝ) - (1 - α) = α := by ring
    rw [h1, abs_of_nonneg hα₀]; linarith
  · rw [covIndicator_of_notMem hz, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
    linarith

/-- The C-SymmPI regularization penalty error
$\varepsilon_{\mathrm{penalty}} = |\mathbb{E}_Z[D_f \mathcal{R}(\hat{t}_Z)]|$. -/
noncomputable def penaltyError {Z O : Type*} [MeasurableSpace Z] (P : Measure Z)
    (R : (O → ℝ) → ℝ) (t_hat : Z → O → ℝ) (f : O → ℝ) : ℝ :=
  |∫ z, dirDeriv R (t_hat z) f ∂P|

theorem penaltyError_def {Z O : Type*} [MeasurableSpace Z] (P : Measure Z)
    (R : (O → ℝ) → ℝ) (t_hat : Z → O → ℝ) (f : O → ℝ) :
    penaltyError P R t_hat f = |∫ z, dirDeriv R (t_hat z) f ∂P| := by
  rw [penaltyError]

@[simp, grind =]
theorem penaltyError_zero {Z O : Type*} [MeasurableSpace Z] (P : Measure Z)
    (t_hat : Z → O → ℝ) (f : O → ℝ) :
    penaltyError P (fun _ : O → ℝ ↦ (0 : ℝ)) t_hat f = 0 := by
  rw [penaltyError_def]
  have h0 : ∀ z : Z, dirDeriv (fun _ : O → ℝ ↦ (0 : ℝ)) (t_hat z) f = 0 := fun z ↦
    (hasDirectionalDeriv_zero (t_hat z) f).dirDeriv_eq
  simp [h0]

/-- The C-SymmPI interpolation error
$\varepsilon_{\mathrm{int}} = \mathbb{E}_Z[|f(\mathrm{obs}(Z))|
\mathbf{1}\{\psi(V(Z)) = \hat{t}_Z(\mathrm{obs}(Z))\}]$. -/
noncomputable def interpError {Z O Ztilde : Type*} [MeasurableSpace Z] (P : Measure Z)
    (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ) (t_hat : Z → O → ℝ) (f : O → ℝ) : ℝ :=
  ∫ z, (if ψ (V z) = t_hat z (obs z) then |f (obs z)| else 0) ∂P

theorem interpError_def {Z O Ztilde : Type*} [MeasurableSpace Z] (P : Measure Z)
    (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ) (t_hat : Z → O → ℝ) (f : O → ℝ) :
    interpError P obs V ψ t_hat f =
      ∫ z, (if ψ (V z) = t_hat z (obs z) then |f (obs z)| else 0) ∂P := by
  rw [interpError]

/-! ### General-Group Haar Objective (Equation (3)) -/

/-- The general-group regularized Haar-averaged pinball objective for C-SymmPI:
$\mathbb{E}_{G \sim U}[\ell_\alpha(t(\mathrm{obs}(\rho(G)z)), \psi(\tilde{\rho}(G)V(z)))] +
\mathcal{R}(t)$. -/
noncomputable def haarCSymmpiObj {G Z O Ztilde : Type*} [MeasurableSpace G] (U : Measure G)
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) (R : (O → ℝ) → ℝ) (z : Z) (t : O → ℝ) : ℝ :=
  (∫ g, pinballLoss α (t (obs (ρ g z))) (ψ (ρtilde g (V z))) ∂U) + R t

theorem haarCSymmpiObj_def {G Z O Ztilde : Type*} [MeasurableSpace G] (U : Measure G)
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) (R : (O → ℝ) → ℝ) (z : Z) (t : O → ℝ) :
    haarCSymmpiObj U ρ ρtilde obs V ψ α R z t =
      (∫ g, pinballLoss α (t (obs (ρ g z))) (ψ (ρtilde g (V z))) ∂U) + R t := by
  rw [haarCSymmpiObj]

/-- For a finite group $\mathcal{G}$, the general-group objective `haarCSymmpiObj` under the
normalized counting probability measure $U = |\mathcal{G}|^{-1} \cdot \mathrm{count}$ coincides
identically with `cSymmpiObj`. -/
theorem haarCSymmpiObj_eq_cSymmpiObj_of_count {G Z O Ztilde : Type*} [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) (R : (O → ℝ) → ℝ) (z : Z) (t : O → ℝ) :
    haarCSymmpiObj ((Fintype.card G : ℝ≥0∞)⁻¹ • Measure.count) ρ ρtilde obs V ψ α R z t =
      cSymmpiObj ρ ρtilde obs V ψ α R z t := by
  rw [haarCSymmpiObj_def, cSymmpiObj_def]
  congr 1
  rw [integral_smul_measure, integral_count, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    one_div, smul_eq_mul]

/-- Right-Haar $\mathcal{G}$-orbit invariance of `haarCSymmpiObj`: if $\rho$ and $\tilde{\rho}$
are group actions, $V$ is $\mathcal{G}$-deterministically equivariant, and $U$ is a
right-invariant measure on $\mathcal{G}$, then
`haarCSymmpiObj U ... (ρ g z) t = haarCSymmpiObj U ... z t`. -/
theorem haarCSymmpiObj_orbit_invariant {G Z O Ztilde : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] (U : Measure G) [Measure.IsMulRightInvariant U]
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) (R : (O → ℝ) → ℝ)
    (hρ_mul : ∀ g₁ g₂ z, ρ (g₁ * g₂) z = ρ g₁ (ρ g₂ z))
    (hρtilde_mul : ∀ g₁ g₂ w, ρtilde (g₁ * g₂) w = ρtilde g₁ (ρtilde g₂ w))
    (hequiv : IsDetEquivariant ρ ρtilde V) (g : G) (z : Z) (t : O → ℝ) :
    haarCSymmpiObj U ρ ρtilde obs V ψ α R (ρ g z) t =
      haarCSymmpiObj U ρ ρtilde obs V ψ α R z t := by
  rw [haarCSymmpiObj_def, haarCSymmpiObj_def]
  congr 1
  have hfun :
      (fun g' : G ↦ pinballLoss α (t (obs (ρ g' (ρ g z)))) (ψ (ρtilde g' (V (ρ g z))))) =
        fun g' : G ↦ pinballLoss α (t (obs (ρ (g' * g) z))) (ψ (ρtilde (g' * g) (V z))) := by
    ext g'
    rw [← hρ_mul g' g z, (isDetEquivariant_def ρ ρtilde V).mp hequiv g z,
      ← hρtilde_mul g' g (V z)]
  rw [hfun]
  exact integral_mul_right_eq_self
    (fun g' : G ↦ pinballLoss α (t (obs (ρ g' z))) (ψ (ρtilde g' (V z)))) g

/-! ### Section 3.2.1: Near-Conditional Coverage under Distributional Invariance -/

/-- Pointwise orbit subgradient optimality equation for C-SymmPI: at each $z \in \mathcal{Z}$ and
direction $f : \mathcal{O} \to \mathbb{R}$, there exist subgradient coefficients
$s^*(g) \in [\alpha - 1, \alpha]$ such that
$\frac{1}{|\mathcal{G}|} \sum_{g \in \mathcal{G}} f(\mathrm{obs}(\rho(g)z))
(\alpha - \mathbf{1}\{\hat{t}_z(\mathrm{obs}(\rho(g)z)) < \psi(\tilde{\rho}(g)V(z))\}) =
-D_f \mathcal{R}(\hat{t}_z) + \frac{1}{|\mathcal{G}|} \sum_{g : \psi(\tilde{\rho}(g)V(z)) =
\hat{t}_z(\mathrm{obs}(\rho(g)z))} (\alpha - s^*(g)) f(\mathrm{obs}(\rho(g)z))$. -/
theorem cSymmpi_orbit_subgrad_eq {G Z O Ztilde : Type*} [Fintype G]
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) {R : (O → ℝ) → ℝ} (hR : IsConvexDirDiff R)
    {t_hat : Z → O → ℝ} (ht : IsCSymmpiThreshold ρ ρtilde obs V ψ α R t_hat)
    (z : Z) (f : O → ℝ) :
    ∃ s_star : G → ℝ, (∀ g, s_star g ∈ Set.Icc (α - 1) α) ∧
      (1 / (Fintype.card G : ℝ)) *
        (∑ g : G, f (obs (ρ g z)) *
          (α - if t_hat z (obs (ρ g z)) < ψ (ρtilde g (V z)) then 1 else 0)) =
      -dirDeriv R (t_hat z) f +
        (1 / (Fintype.card G : ℝ)) *
          (∑ g : G, if ψ (ρtilde g (V z)) = t_hat z (obs (ρ g z)) then
            (α - s_star g) * f (obs (ρ g z)) else 0) := by
  have hd : HasDirectionalDeriv R (t_hat z) f (dirDeriv R (t_hat z) f) :=
    hR.hasDirectionalDeriv (t_hat z) f
  let w : G → ℝ := fun _ ↦ 1 / (Fintype.card G : ℝ)
  have hw : ∀ g : G, 0 ≤ w g := fun _ ↦ by dsimp [w]; positivity
  have hopt : ∀ ε : ℝ,
      (∑ g : G, w g * pinballLoss α (t_hat z (obs (ρ g z))) (ψ (ρtilde g (V z)))) + R (t_hat z) ≤
        (∑ g : G, w g * pinballLoss α (t_hat z (obs (ρ g z)) + ε * f (obs (ρ g z)))
          (ψ (ρtilde g (V z)))) + R (t_hat z + ε • f) := by
    intro ε
    have h := (isCSymmpiThreshold_def _ _ _ _ _ _ _ _).mp ht |>.2 z f ε
    rw [cSymmpiObj_def, cSymmpiObj_def] at h
    simpa [w, Finset.mul_sum] using h
  obtain ⟨s_star, hs_star, heq⟩ :=
    exists_subgrad_pinball_optimality hw (fun g ↦ obs (ρ g z)) (fun g ↦ ψ (ρtilde g (V z))) hd hopt
  refine ⟨s_star, hs_star, ?_⟩
  rw [Finset.mul_sum, Finset.mul_sum]
  convert heq using 2
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  split_ifs <;> ring

/-- Pointwise deterministic orbit coverage error bound for C-SymmPI: for every $z \in \mathcal{Z}$
and $f : \mathcal{O} \to \mathbb{R}$,
$\left|\frac{1}{|\mathcal{G}|} \sum_{g \in \mathcal{G}} f(\mathrm{obs}(\rho(g)z))
(\mathbf{1}\{\rho(g)z \in T^{\mathrm{C\text{-}SymmPI}}(\mathrm{obs}(\rho(g)z))\} - (1 - \alpha)) +
D_f \mathcal{R}(\hat{t}_z)\right| \le \frac{1}{|\mathcal{G}|} \sum_{g \in \mathcal{G}}
|f(\mathrm{obs}(\rho(g)z))| \mathbf{1}\{\psi(V(\rho(g)z)) =
\hat{t}_{\rho(g)z}(\mathrm{obs}(\rho(g)z))\}$. -/
theorem cSymmpi_orbit_error_le {G Z O Ztilde : Type*} [Fintype G]
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) {R : (O → ℝ) → ℝ} (hR : IsConvexDirDiff R)
    (hequiv : IsDetEquivariant ρ ρtilde V)
    {t_hat : Z → O → ℝ} (ht : IsCSymmpiThreshold ρ ρtilde obs V ψ α R t_hat)
    (z : Z) (f : O → ℝ) :
    |(1 / (Fintype.card G : ℝ)) *
        (∑ g : G, f (obs (ρ g z)) *
          (covIndicator obs (cSymmpiSet obs V ψ t_hat) (ρ g z) - (1 - α))) +
      dirDeriv R (t_hat z) f| ≤
      (1 / (Fintype.card G : ℝ)) *
        (∑ g : G, if ψ (V (ρ g z)) = t_hat (ρ g z) (obs (ρ g z)) then
          |f (obs (ρ g z))| else 0) := by
  have hd : HasDirectionalDeriv R (t_hat z) f (dirDeriv R (t_hat z) f) :=
    hR.hasDirectionalDeriv (t_hat z) f
  have ht_inv : ∀ g : G, ∀ z' : Z, t_hat (ρ g z') = t_hat z' :=
    ((isCSymmpiThreshold_def _ _ _ _ _ _ _ _).mp ht).1
  let w : G → ℝ := fun _ ↦ 1 / (Fintype.card G : ℝ)
  have hw : ∀ g : G, 0 ≤ w g := fun _ ↦ by dsimp [w]; positivity
  have hopt : ∀ ε : ℝ,
      (∑ g : G, w g * pinballLoss α (t_hat z (obs (ρ g z))) (ψ (ρtilde g (V z)))) + R (t_hat z) ≤
        (∑ g : G, w g * pinballLoss α (t_hat z (obs (ρ g z)) + ε * f (obs (ρ g z)))
          (ψ (ρtilde g (V z)))) + R (t_hat z + ε • f) := by
    intro ε
    have h := ((isCSymmpiThreshold_def _ _ _ _ _ _ _ _).mp ht).2 z f ε
    rw [cSymmpiObj_def, cSymmpiObj_def] at h
    simpa [w, Finset.mul_sum] using h
  have hbound :=
    abs_sum_pinball_first_order_add_dirDeriv_le hw (fun g ↦ obs (ρ g z))
      (fun g ↦ ψ (ρtilde g (V z))) hd hopt
  have hL :
      (1 / (Fintype.card G : ℝ)) *
          (∑ g : G, f (obs (ρ g z)) *
            (covIndicator obs (cSymmpiSet obs V ψ t_hat) (ρ g z) - (1 - α))) =
        ∑ g : G, w g * (f (obs (ρ g z)) *
          (α - if t_hat z (obs (ρ g z)) < ψ (ρtilde g (V z)) then 1 else 0)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [covIndicator_cSymmpiSet_sub_eq, ht_inv g z,
      (isDetEquivariant_def ρ ρtilde V).mp hequiv g z]
  have hR_sum :
      (1 / (Fintype.card G : ℝ)) *
          (∑ g : G, if ψ (V (ρ g z)) = t_hat (ρ g z) (obs (ρ g z)) then
            |f (obs (ρ g z))| else 0) =
        ∑ g : G, w g * (if ψ (ρtilde g (V z)) = t_hat z (obs (ρ g z)) then
          |f (obs (ρ g z))| else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [ht_inv g z, (isDetEquivariant_def ρ ρtilde V).mp hequiv g z]
  rw [hL, hR_sum]
  exact hbound

/-- Distributional invariance of the weighted coverage residual along the group orbit: under
`IsDistInvariant ρ P`, for every $g \in \mathcal{G}$, the expected coverage residual at $\rho(g)Z$
equals the expected coverage residual at $Z$. -/
theorem cSymmpi_integral_orbit_eq {G Z O Ztilde : Type*} [MeasurableSpace Z]
    {P : Measure Z} {ρ : G → Z → Z} (hdist : IsDistInvariant ρ P)
    (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ) (t_hat : Z → O → ℝ) (α : ℝ) (f : O → ℝ)
    (g : G) (hg : AEMeasurable (ρ g) P)
    (hf_meas : AEStronglyMeasurable
      (fun z ↦ f (obs z) * (covIndicator obs (cSymmpiSet obs V ψ t_hat) z - (1 - α))) P) :
    (∫ z, f (obs (ρ g z)) *
        (covIndicator obs (cSymmpiSet obs V ψ t_hat) (ρ g z) - (1 - α)) ∂P) =
      ∫ z, f (obs z) * (covIndicator obs (cSymmpiSet obs V ψ t_hat) z - (1 - α)) ∂P :=
  hdist.integral_comp g hg hf_meas

/-- Distributional invariance of the interpolation indicator along the group orbit: under
`IsDistInvariant ρ P`, for every $g \in \mathcal{G}$, the expected interpolation term at $\rho(g)Z$
equals `interpError P obs V ψ t_hat f`. -/
theorem cSymmpi_integral_interp_orbit_eq {G Z O Ztilde : Type*} [MeasurableSpace Z]
    {P : Measure Z} {ρ : G → Z → Z} (hdist : IsDistInvariant ρ P)
    (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ) (t_hat : Z → O → ℝ) (f : O → ℝ)
    (g : G) (hg : AEMeasurable (ρ g) P)
    (hitp_meas : AEStronglyMeasurable
      (fun z ↦ if ψ (V z) = t_hat z (obs z) then |f (obs z)| else 0) P) :
    (∫ z, (if ψ (V (ρ g z)) = t_hat (ρ g z) (obs (ρ g z)) then |f (obs (ρ g z))| else 0) ∂P) =
      interpError P obs V ψ t_hat f :=
  hdist.integral_comp g hg hitp_meas

/-- Near-conditional coverage guarantee of C-SymmPI under $\mathcal{G}$-distributional invariance
(Theorem 3.1): for a finite group $\mathcal{G}$, a $\mathcal{G}$-distributionally invariant
measure $P$ on $\mathcal{Z}$, a $\mathcal{G}$-deterministically equivariant transformation $V$,
a regularizer $\mathcal{R}$ satisfying `IsConvexDirDiff`, and an optimal C-SymmPI threshold family
$\hat{t}$, every test function $f : \mathcal{O} \to \mathbb{R}$ satisfies
$\left|\mathbb{E}_Z[f(\mathrm{obs}(Z))(\mathbf{1}\{Z \in
T^{\mathrm{C\text{-}SymmPI}}(\mathrm{obs}(Z))\} - (1 - \alpha))]\right| \le
\varepsilon_{\mathrm{penalty}} + \varepsilon_{\mathrm{int}}$. -/
theorem cSymmpi_near_conditional_coverage {G Z O Ztilde : Type*} [Fintype G] [Nonempty G]
    [MeasurableSpace Z] (P : Measure Z)
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) {R : (O → ℝ) → ℝ} (hR : IsConvexDirDiff R)
    (hdist : IsDistInvariant ρ P) (hequiv : IsDetEquivariant ρ ρtilde V)
    {t_hat : Z → O → ℝ} (ht : IsCSymmpiThreshold ρ ρtilde obs V ψ α R t_hat)
    (hρ : ∀ g : G, AEMeasurable (ρ g) P)
    (f : O → ℝ)
    (hres_int : Integrable
      (fun z ↦ f (obs z) * (covIndicator obs (cSymmpiSet obs V ψ t_hat) z - (1 - α))) P)
    (hdir_int : Integrable (fun z ↦ dirDeriv R (t_hat z) f) P)
    (hitp_int : Integrable
      (fun z ↦ if ψ (V z) = t_hat z (obs z) then |f (obs z)| else 0) P) :
    |∫ z, f (obs z) * (covIndicator obs (cSymmpiSet obs V ψ t_hat) z - (1 - α)) ∂P| ≤
      penaltyError P R t_hat f + interpError P obs V ψ t_hat f := by
  classical
  let res : Z → ℝ := fun z ↦
    f (obs z) * (covIndicator obs (cSymmpiSet obs V ψ t_hat) z - (1 - α))
  let itp : Z → ℝ := fun z ↦
    if ψ (V z) = t_hat z (obs z) then |f (obs z)| else 0
  have hcard_ne : (Fintype.card G : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := G)).ne'
  have hres_g_int : ∀ g : G, Integrable (fun z ↦ res (ρ g z)) P := fun g ↦ by
    have hmap : Integrable res (Measure.map (ρ g) P) := by
      rwa [(isDistInvariant_def ρ P).mp hdist g]
    exact hmap.comp_aemeasurable (hρ g)
  have hitp_g_int : ∀ g : G, Integrable (fun z ↦ itp (ρ g z)) P := fun g ↦ by
    have hmap : Integrable itp (Measure.map (ρ g) P) := by
      rwa [(isDistInvariant_def ρ P).mp hdist g]
    exact hmap.comp_aemeasurable (hρ g)
  have hres_avg :
      (∫ z, res z ∂P) =
        ∫ z, (1 / (Fintype.card G : ℝ)) * (∑ g : G, res (ρ g z)) ∂P := by
    rw [integral_const_mul, integral_finsetSum Finset.univ (fun g _ ↦ hres_g_int g)]
    have heach : ∀ g : G, (∫ z, res (ρ g z) ∂P) = ∫ z, res z ∂P := fun g ↦
      cSymmpi_integral_orbit_eq hdist obs V ψ t_hat α f g (hρ g) hres_int.aestronglyMeasurable
    simp [heach, hcard_ne]
  have hitp_avg :
      (∫ z, (1 / (Fintype.card G : ℝ)) * (∑ g : G, itp (ρ g z)) ∂P) =
        interpError P obs V ψ t_hat f := by
    rw [integral_const_mul, integral_finsetSum Finset.univ (fun g _ ↦ hitp_g_int g)]
    have heach : ∀ g : G, (∫ z, itp (ρ g z) ∂P) = interpError P obs V ψ t_hat f := fun g ↦
      cSymmpi_integral_interp_orbit_eq hdist obs V ψ t_hat f g (hρ g) hitp_int.aestronglyMeasurable
    simp [heach, hcard_ne]
  have havg_res_int :
      Integrable (fun z ↦ (1 / (Fintype.card G : ℝ)) * (∑ g : G, res (ρ g z))) P :=
    (integrable_finsetSum Finset.univ fun g _ ↦ hres_g_int g).const_mul _
  have havg_itp_int :
      Integrable (fun z ↦ (1 / (Fintype.card G : ℝ)) * (∑ g : G, itp (ρ g z))) P :=
    (integrable_finsetSum Finset.univ fun g _ ↦ hitp_g_int g).const_mul _
  have hsum_bound :
      |(∫ z, res z ∂P) + (∫ z, dirDeriv R (t_hat z) f ∂P)| ≤
        interpError P obs V ψ t_hat f := by
    rw [hres_avg, ← integral_add havg_res_int hdir_int, ← hitp_avg]
    refine (abs_integral_le_integral_abs).trans ?_
    refine integral_mono (havg_res_int.add hdir_int).norm havg_itp_int fun z ↦ ?_
    exact cSymmpi_orbit_error_le ρ ρtilde obs V ψ α hR hequiv ht z f
  have h1 := abs_add_le
    ((∫ z, res z ∂P) + (∫ z, dirDeriv R (t_hat z) f ∂P))
    (-(∫ z, dirDeriv R (t_hat z) f ∂P))
  rw [add_neg_cancel_right, abs_neg] at h1
  rw [penaltyError_def]
  linarith

/-! ### Section 3.4: Projected C-SymmPI and Corollary 3.1 -/

/-- The projected observation map $\mathrm{proj}(z) = \eta(\mathrm{obs}(z))$ composing the
observation map $\mathrm{obs} : \mathcal{Z} \to \mathcal{O}$ with a feature embedding
$\eta : \mathcal{O} \to \mathcal{W}$. -/
def projMap {Z O W : Type*} (obs : Z → O) (η : O → W) (z : Z) : W :=
  η (obs z)

theorem projMap_def {Z O W : Type*} (obs : Z → O) (η : O → W) (z : Z) :
    projMap obs η z = η (obs z) := by unfold projMap; rfl

@[simp, grind =]
theorem projMap_apply {Z O W : Type*} (obs : Z → O) (η : O → W) (z : Z) :
    projMap obs η z = η (obs z) := by unfold projMap; rfl

/-- The Projected C-SymmPI objective over functions $t : \mathcal{W} \to \mathbb{R}$ on the
low-dimensional projected space $\mathcal{W}$:
$\frac{1}{|\mathcal{G}|} \sum_{g \in \mathcal{G}} \ell_\alpha(t(\mathrm{proj}(\rho(g)z)),
\psi(\tilde{\rho}(g)V(z))) + \mathcal{R}(t)$. -/
noncomputable def projCSymmpiObj {G Z O W Ztilde : Type*} [Fintype G]
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (η : O → W)
    (V : Z → Ztilde) (ψ : Ztilde → ℝ) (α : ℝ) (R : (W → ℝ) → ℝ) (z : Z) (t : W → ℝ) : ℝ :=
  cSymmpiObj ρ ρtilde (projMap obs η) V ψ α R z t

theorem projCSymmpiObj_def {G Z O W Ztilde : Type*} [Fintype G]
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (η : O → W)
    (V : Z → Ztilde) (ψ : Ztilde → ℝ) (α : ℝ) (R : (W → ℝ) → ℝ) (z : Z) (t : W → ℝ) :
    projCSymmpiObj ρ ρtilde obs η V ψ α R z t =
      cSymmpiObj ρ ρtilde (projMap obs η) V ψ α R z t := by
  unfold projCSymmpiObj; rfl

/-- The Projected C-SymmPI prediction set
$T^{\mathrm{C\text{-}SymmPI}}_p(z_{\mathrm{obs}}) = \{z \in \mathcal{Z} :
\psi(V(z)) \le \hat{t}^{\mathrm{proj}}_z(\eta(z_{\mathrm{obs}})) \wedge
\mathrm{obs}(z) = z_{\mathrm{obs}}\}$. -/
def projCSymmpiSet {Z O W Ztilde : Type*} (obs : Z → O) (η : O → W) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (t_hat_proj : Z → W → ℝ) (z_obs : O) : Set Z :=
  {z : Z | ψ (V z) ≤ t_hat_proj z (η z_obs) ∧ obs z = z_obs}

theorem projCSymmpiSet_def {Z O W Ztilde : Type*} (obs : Z → O) (η : O → W) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (t_hat_proj : Z → W → ℝ) (z_obs : O) :
    projCSymmpiSet obs η V ψ t_hat_proj z_obs =
      {z : Z | ψ (V z) ≤ t_hat_proj z (η z_obs) ∧ obs z = z_obs} := by
  unfold projCSymmpiSet; rfl

@[simp, grind =]
theorem mem_projCSymmpiSet_iff {Z O W Ztilde : Type*} (obs : Z → O) (η : O → W) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (t_hat_proj : Z → W → ℝ) (z_obs : O) (z : Z) :
    z ∈ projCSymmpiSet obs η V ψ t_hat_proj z_obs ↔
      ψ (V z) ≤ t_hat_proj z (η z_obs) ∧ obs z = z_obs := by
  unfold projCSymmpiSet; rfl

theorem mem_projCSymmpiSet_self_iff {Z O W Ztilde : Type*} (obs : Z → O) (η : O → W)
    (V : Z → Ztilde) (ψ : Ztilde → ℝ) (t_hat_proj : Z → W → ℝ) (z : Z) :
    z ∈ projCSymmpiSet obs η V ψ t_hat_proj (obs z) ↔
      ψ (V z) ≤ t_hat_proj z (projMap obs η z) := by
  simp only [mem_projCSymmpiSet_iff, projMap_apply, and_true]

/-- The coverage event of `projCSymmpiSet` with respect to `obs` coincides with the coverage event
of `cSymmpiSet` with respect to `projMap obs η`. -/
theorem covSet_projCSymmpiSet_eq {Z O W Ztilde : Type*} (obs : Z → O) (η : O → W)
    (V : Z → Ztilde) (ψ : Ztilde → ℝ) (t_hat_proj : Z → W → ℝ) :
    covSet obs (projCSymmpiSet obs η V ψ t_hat_proj) =
      covSet (projMap obs η) (cSymmpiSet (projMap obs η) V ψ t_hat_proj) := by
  ext z
  simp only [mem_covSet_iff, mem_projCSymmpiSet_iff, mem_cSymmpiSet_iff, projMap_apply]

/-- The coverage indicator of `projCSymmpiSet` with respect to `obs` coincides with the coverage
indicator of `cSymmpiSet` with respect to `projMap obs η`. -/
@[simp, grind =]
theorem covIndicator_projCSymmpiSet_eq {Z O W Ztilde : Type*} (obs : Z → O) (η : O → W)
    (V : Z → Ztilde) (ψ : Ztilde → ℝ) (t_hat_proj : Z → W → ℝ) :
    covIndicator obs (projCSymmpiSet obs η V ψ t_hat_proj) =
      covIndicator (projMap obs η) (cSymmpiSet (projMap obs η) V ψ t_hat_proj) := by
  ext z
  simp only [covIndicator_apply, covSet_projCSymmpiSet_eq]

/-- Near-conditional coverage guarantee for Projected C-SymmPI (Corollary 3.1): for any embedding
$\eta : \mathcal{O} \to \mathcal{W}$ and any test function $f : \mathcal{W} \to \mathbb{R}$,
$\left|\mathbb{E}_Z[f(\mathrm{proj}(Z))(\mathbf{1}\{Z \in
T^{\mathrm{C\text{-}SymmPI}}_p(\mathrm{obs}(Z))\} - (1 - \alpha))]\right| \le
\varepsilon_{\mathrm{penalty}} + \varepsilon_{\mathrm{int}}$. -/
theorem projCSymmpi_near_conditional_coverage {G Z O W Ztilde : Type*} [Fintype G] [Nonempty G]
    [MeasurableSpace Z] (P : Measure Z)
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (η : O → W)
    (V : Z → Ztilde) (ψ : Ztilde → ℝ) (α : ℝ)
    {R : (W → ℝ) → ℝ} (hR : IsConvexDirDiff R)
    (hdist : IsDistInvariant ρ P) (hequiv : IsDetEquivariant ρ ρtilde V)
    {t_hat_proj : Z → W → ℝ} (ht : IsCSymmpiThreshold ρ ρtilde (projMap obs η) V ψ α R t_hat_proj)
    (hρ : ∀ g : G, AEMeasurable (ρ g) P)
    (f : W → ℝ)
    (hres_int : Integrable
      (fun z ↦ f (projMap obs η z) *
        (covIndicator obs (projCSymmpiSet obs η V ψ t_hat_proj) z - (1 - α))) P)
    (hdir_int : Integrable (fun z ↦ dirDeriv R (t_hat_proj z) f) P)
    (hitp_int : Integrable
      (fun z ↦ if ψ (V z) = t_hat_proj z (projMap obs η z) then |f (projMap obs η z)| else 0) P) :
    |∫ z, f (projMap obs η z) *
        (covIndicator obs (projCSymmpiSet obs η V ψ t_hat_proj) z - (1 - α)) ∂P| ≤
      penaltyError P R t_hat_proj f + interpError P (projMap obs η) V ψ t_hat_proj f := by
  simp only [covIndicator_projCSymmpiSet_eq] at hres_int ⊢
  exact cSymmpi_near_conditional_coverage P ρ ρtilde (projMap obs η) V ψ α hR hdist hequiv ht
    hρ f hres_int hdir_int hitp_int

/-! ### Concrete Non-Degenerate $S_3$ Joint Non-Vacuity Witness -/

/-- Expansion of an orbit sum over $S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,3)$ into the six
ordered pairs $(g^{-1}(0), g^{-1}(2))$ of distinct indices in $\mathrm{Fin}\,3$. -/
private theorem sum_perm_fin3 (F : Fin 3 × Fin 3 → ℝ) :
    (∑ g : Equiv.Perm (Fin 3), F (g⁻¹ 0, g⁻¹ 2)) =
      F (0, 2) + F (1, 2) + F (2, 0) + F (0, 1) + F (1, 0) + F (2, 1) := by
  classical
  let g₀ : Equiv.Perm (Fin 3) := 1
  let g₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let g₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let g₃ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let g₄ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
  let g₅ : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1
  let s : Finset (Equiv.Perm (Fin 3)) := {g₀, g₁, g₂, g₃, g₄, g₅}
  have hg₀₁ : g₀ ∉ ({g₁, g₂, g₃, g₄, g₅} : Finset (Equiv.Perm (Fin 3))) := by decide
  have hg₁₂ : g₁ ∉ ({g₂, g₃, g₄, g₅} : Finset (Equiv.Perm (Fin 3))) := by decide
  have hg₂₃ : g₂ ∉ ({g₃, g₄, g₅} : Finset (Equiv.Perm (Fin 3))) := by decide
  have hg₃₄ : g₃ ∉ ({g₄, g₅} : Finset (Equiv.Perm (Fin 3))) := by decide
  have hg₄₅ : g₄ ∉ ({g₅} : Finset (Equiv.Perm (Fin 3))) := by decide
  have hs_card : s.card = Fintype.card (Equiv.Perm (Fin 3)) := by
    simp only [s, Finset.card_insert_of_notMem hg₀₁, Finset.card_insert_of_notMem hg₁₂,
      Finset.card_insert_of_notMem hg₂₃, Finset.card_insert_of_notMem hg₃₄,
      Finset.card_insert_of_notMem hg₄₅, Finset.card_singleton, Fintype.card_perm,
      Fintype.card_fin]
    decide
  have hs_univ : s = Finset.univ := Finset.eq_univ_of_card s hs_card
  have hp₀ : (g₀⁻¹ 0, g₀⁻¹ 2) = (0, 2) := by decide
  have hp₁ : (g₁⁻¹ 0, g₁⁻¹ 2) = (1, 2) := by decide
  have hp₂ : (g₂⁻¹ 0, g₂⁻¹ 2) = (2, 0) := by decide
  have hp₃ : (g₃⁻¹ 0, g₃⁻¹ 2) = (0, 1) := by decide
  have hp₄ : (g₄⁻¹ 0, g₄⁻¹ 2) = (1, 0) := by decide
  have hp₅ : (g₅⁻¹ 0, g₅⁻¹ 2) = (2, 1) := by decide
  rw [← hs_univ]
  simp only [s, Finset.sum_insert hg₀₁, Finset.sum_insert hg₁₂, Finset.sum_insert hg₂₃,
    Finset.sum_insert hg₃₄, Finset.sum_insert hg₄₅, Finset.sum_singleton,
    hp₀, hp₁, hp₂, hp₃, hp₄, hp₅]
  ring

private theorem pinball_half_zero_sq_nonneg (u : ℝ) :
    0 ≤ pinballLoss (1 / 2) u 0 + u ^ 2 := by
  have h := pinballLoss_nonneg (α := 1 / 2) (by norm_num) (by norm_num) u 0
  positivity

private theorem third_pinball_half_zero_sq_nonneg (u : ℝ) :
    0 ≤ (1 / 3) * pinballLoss (1 / 2) u 0 + u ^ 2 := by
  have h := pinballLoss_nonneg (α := 1 / 2) (by norm_num) (by norm_num) u 0
  positivity

private theorem sixth_le_third_pinball_pair_sq (u : ℝ) :
    1 / 6 ≤ (1 / 3) * pinballLoss (1 / 2) u 1 + (1 / 3) * pinballLoss (1 / 2) u 0 + u ^ 2 := by
  rcases le_or_gt u 0 with hu0 | hu0
  · rw [pinballLoss_eq_of_le (1 / 2) u 1 (by linarith), pinballLoss_eq_of_le (1 / 2) u 0 hu0]
    nlinarith [sq_nonneg u]
  · rcases le_or_gt u 1 with hu1 | hu1
    · rw [pinballLoss_eq_of_le (1 / 2) u 1 hu1, pinballLoss_eq_of_ge (1 / 2) u 0 hu0.le]
      nlinarith [sq_nonneg u]
    · rw [pinballLoss_eq_of_ge (1 / 2) u 1 hu1.le,
        pinballLoss_eq_of_ge (1 / 2) u 0 (by linarith)]
      nlinarith [sq_nonneg (u - 1)]

private theorem seven_sixteenths_le_pinball_one_sq (u : ℝ) :
    7 / 16 ≤ pinballLoss (1 / 2) u 1 + u ^ 2 := by
  rcases le_total u 1 with hu | hu
  · rw [pinballLoss_eq_of_le (1 / 2) u 1 hu]
    nlinarith [sq_nonneg (u - 1 / 4)]
  · rw [pinballLoss_eq_of_ge (1 / 2) u 1 hu]
    nlinarith [sq_nonneg (u - 1 / 4)]

private theorem twentythree_144ths_le_third_pinball_one_sq (v : ℝ) :
    23 / 144 ≤ (1 / 3) * pinballLoss (1 / 2) v 1 + v ^ 2 := by
  rcases le_total v 1 with hv | hv
  · rw [pinballLoss_eq_of_le (1 / 2) v 1 hv]
    nlinarith [sq_nonneg (v - 1 / 12)]
  · rw [pinballLoss_eq_of_ge (1 / 2) v 1 hv]
    nlinarith [sq_nonneg (v - 1 / 12)]

/-- Non-degenerate intended-domain joint non-vacuity witness for Theorem 3.1
(`cSymmpi_near_conditional_coverage`): for $G = S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,3)$ acting
by coordinate permutation on $Z = \mathrm{Fin}\,3 \to \mathrm{Bool}$ with uniform probability
measure $P = \frac{1}{8} \sum_z \delta_z$, observation map $\mathrm{obs}(z) = z_0$,
equivariant map $V = \mathrm{id}$, score $\psi(z) = \mathbf{1}\{z_2 = \mathrm{true}\}$,
miscoverage level $\alpha = 1/2$, quadratic regularizer $\mathcal{R}(t) = t(\mathrm{true})^2 +
t(\mathrm{false})^2$, and non-constant weighting function $f(b) = 2 \cdot \mathbf{1}\{b\} -
\mathbf{1}\{\neg b\}$, the group action is non-trivial on $Z$ and $\mathrm{obs}$, there exists a
non-constant global minimizer family $\hat{t}_z$ of `cSymmpiObj`, every hypothesis of
`cSymmpi_near_conditional_coverage` holds simultaneously, and the near-conditional coverage
inequality holds. -/
theorem exists_cSymmpi_s3_joint_witness :
    let P : Measure (Fin 3 → Bool) := (8 : ℝ≥0∞)⁻¹ • ∑ z : Fin 3 → Bool, Measure.dirac z
    let ρ : Equiv.Perm (Fin 3) → (Fin 3 → Bool) → (Fin 3 → Bool) := permAction
    let obs : (Fin 3 → Bool) → Bool := fun z ↦ z 0
    let V : (Fin 3 → Bool) → (Fin 3 → Bool) := id
    let ψ : (Fin 3 → Bool) → ℝ := fun z ↦ if z 2 then 1 else 0
    let R : (Bool → ℝ) → ℝ := fun t ↦ (t true) ^ 2 + (t false) ^ 2
    let f : Bool → ℝ := fun b ↦ if b then 2 else -1
    ∃ t_hat : (Fin 3 → Bool) → Bool → ℝ,
      IsProbabilityMeasure P ∧
      (∃ (g : Equiv.Perm (Fin 3)) (z : Fin 3 → Bool), ρ g z ≠ z) ∧
      (∃ (g : Equiv.Perm (Fin 3)) (z : Fin 3 → Bool), obs (ρ g z) ≠ obs z) ∧
      (∃ z₁ z₂ : Fin 3 → Bool, t_hat z₁ ≠ t_hat z₂) ∧
      f true ≠ f false ∧
      IsConvexDirDiff R ∧
      IsDistInvariant ρ P ∧
      IsDetEquivariant ρ ρ V ∧
      (∀ z : Fin 3 → Bool, ∀ t : Bool → ℝ,
        cSymmpiObj ρ ρ obs V ψ (1 / 2) R z (t_hat z) ≤
          cSymmpiObj ρ ρ obs V ψ (1 / 2) R z t) ∧
      IsCSymmpiThreshold ρ ρ obs V ψ (1 / 2) R t_hat ∧
      (∀ g : Equiv.Perm (Fin 3), AEMeasurable (ρ g) P) ∧
      Integrable (fun z ↦ f (obs z) *
        (covIndicator obs (cSymmpiSet obs V ψ t_hat) z - (1 - (1 / 2 : ℝ)))) P ∧
      Integrable (fun z ↦ dirDeriv R (t_hat z) f) P ∧
      Integrable (fun z ↦ if ψ (V z) = t_hat z (obs z) then |f (obs z)| else 0) P ∧
      |∫ z, f (obs z) *
        (covIndicator obs (cSymmpiSet obs V ψ t_hat) z - (1 - (1 / 2 : ℝ))) ∂P| ≤
        penaltyError P R t_hat f + interpError P obs V ψ t_hat f := by
  classical
  intro P ρ obs V ψ R f
  let wt : (Fin 3 → Bool) → ℕ := fun z ↦ ∑ i : Fin 3, if z i then 1 else 0
  let t_hat : (Fin 3 → Bool) → Bool → ℝ := fun z b ↦
    match b with
    | true => if wt z = 3 then 1 / 4 else 0
    | false => if wt z = 2 then 1 / 12 else 0
  have hwt_perm : ∀ (g : Equiv.Perm (Fin 3)) (z : Fin 3 → Bool), wt (ρ g z) = wt z := by
    intro g z
    dsimp [wt, ρ]
    exact Fintype.sum_equiv g⁻¹ _ _ fun i ↦ by simp [permAction_apply]
  have ht_inv : ∀ (g : Equiv.Perm (Fin 3)) (z : Fin 3 → Bool), t_hat (ρ g z) = t_hat z := by
    intro g z
    ext b
    cases b <;> simp [t_hat, hwt_perm]
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    have hsum_eval : ∀ (s : Finset (Fin 3 → Bool)) (μ : (Fin 3 → Bool) → Measure (Fin 3 → Bool)),
        (∑ z ∈ s, μ z) Set.univ = ∑ z ∈ s, μ z Set.univ := fun s μ ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
    dsimp [P]
    rw [smul_apply, smul_eq_mul, hsum_eval]
    have hcard : Fintype.card (Fin 3 → Bool) = 8 := by decide
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
      Pi.one_apply, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hact_nontriv : ∃ (g : Equiv.Perm (Fin 3)) (z : Fin 3 → Bool), ρ g z ≠ z := by
    refine ⟨Equiv.swap 0 1, ![true, false, false], fun h ↦ ?_⟩
    have h0 := congr_fun h 0
    simp [ρ, permAction_apply] at h0
  have hobs_nontriv : ∃ (g : Equiv.Perm (Fin 3)) (z : Fin 3 → Bool), obs (ρ g z) ≠ obs z := by
    refine ⟨Equiv.swap 0 1, ![true, false, false], fun h ↦ ?_⟩
    simp [obs, ρ, permAction_apply] at h
  have ht_nontriv : ∃ z₁ z₂ : Fin 3 → Bool, t_hat z₁ ≠ t_hat z₂ := by
    refine ⟨![false, false, false], ![true, true, true], fun h ↦ ?_⟩
    have htrue := congr_fun h true
    have hw0 : wt ![false, false, false] = 0 := by
      dsimp [wt]; rw [Fin.sum_univ_three]; simp
    have hw3 : wt ![true, true, true] = 3 := by
      dsimp [wt]; rw [Fin.sum_univ_three]; simp
    simp [t_hat, hw0, hw3] at htrue
  have hf_nontriv : f true ≠ f false := by simp [f]; norm_num
  have hR : IsConvexDirDiff R := by
    have heq : R = fun g : Bool → ℝ ↦ ∑ b : Bool, (1 : ℝ) * (g (id b)) ^ 2 := by
      ext g
      simp [R]
    rw [heq]
    exact isConvexDirDiff_weightedSqNorm (fun _ ↦ zero_le_one) id
  have hdist : IsDistInvariant ρ P := by
    rw [isDistInvariant_def]
    intro g
    ext s hs
    have hsum_eval : ∀ (u : Finset (Fin 3 → Bool)) (μ : (Fin 3 → Bool) → Measure (Fin 3 → Bool)),
        (∑ z ∈ u, μ z) (ρ g ⁻¹' s) = ∑ z ∈ u, μ z (ρ g ⁻¹' s) := fun u μ ↦ by
      induction u using Finset.induction_on with
      | empty => simp
      | @insert a u ha ih => simp [Finset.sum_insert ha, ih]
    have hsum_eval' : ∀ (u : Finset (Fin 3 → Bool)) (μ : (Fin 3 → Bool) → Measure (Fin 3 → Bool)),
        (∑ z ∈ u, μ z) s = ∑ z ∈ u, μ z s := fun u μ ↦ by
      induction u using Finset.induction_on with
      | empty => simp
      | @insert a u ha ih => simp [Finset.sum_insert ha, ih]
    rw [Measure.map_apply (measurable_permAction g) hs]
    dsimp [P]
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hsum_eval, hsum_eval']
    congr 1
    let e : (Fin 3 → Bool) ≃ (Fin 3 → Bool) :=
      ⟨ρ g, ρ g⁻¹, permAction_inv_self g, permAction_self_inv g⟩
    refine Fintype.sum_equiv e _ _ fun z ↦ ?_
    rw [Measure.dirac_apply' _ (hs.preimage (measurable_permAction g)),
      Measure.dirac_apply' _ hs]
    have hez : e z = permAction g z := rfl
    rw [hez]
    by_cases hz : permAction g z ∈ s
    · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hz), Set.indicator_of_mem hz]
      rfl
    · rw [Set.indicator_of_notMem (fun h ↦ hz (Set.mem_preimage.mp h)),
        Set.indicator_of_notMem hz]
  have hequiv : IsDetEquivariant ρ ρ V := (isDetEquivariant_def ρ ρ V).mpr fun _ _ ↦ rfl
  have hmin : ∀ z : Fin 3 → Bool, ∀ t : Bool → ℝ,
      cSymmpiObj ρ ρ obs V ψ (1 / 2) R z (t_hat z) ≤
        cSymmpiObj ρ ρ obs V ψ (1 / 2) R z t := by
    intro z t
    have hcard_g : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
    have hobj_eq : ∀ t' : Bool → ℝ,
        cSymmpiObj ρ ρ obs V ψ (1 / 2) R z t' =
          (1 / 6 : ℝ) *
            (pinballLoss (1 / 2) (t' (z 0)) (if z 2 then 1 else 0) +
              pinballLoss (1 / 2) (t' (z 1)) (if z 2 then 1 else 0) +
              pinballLoss (1 / 2) (t' (z 2)) (if z 0 then 1 else 0) +
              pinballLoss (1 / 2) (t' (z 0)) (if z 1 then 1 else 0) +
              pinballLoss (1 / 2) (t' (z 1)) (if z 0 then 1 else 0) +
              pinballLoss (1 / 2) (t' (z 2)) (if z 1 then 1 else 0)) +
            ((t' true) ^ 2 + (t' false) ^ 2) := by
      intro t'
      rw [cSymmpiObj_def, hcard_g]
      have hsum := sum_perm_fin3 (fun p : Fin 3 × Fin 3 ↦
        pinballLoss (1 / 2) (t' (z p.1)) (if z p.2 then 1 else 0))
      have hterm :
          (∑ g : Equiv.Perm (Fin 3),
            pinballLoss (1 / 2) (t' (obs (ρ g z))) (ψ (ρ g (V z)))) =
          ∑ g : Equiv.Perm (Fin 3),
            pinballLoss (1 / 2) (t' (z (g⁻¹ 0))) (if z (g⁻¹ 2) then 1 else 0) := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        simp [obs, ρ, V, ψ, permAction_apply]
      rw [hterm, hsum]
      norm_num [R]
    rw [hobj_eq (t_hat z), hobj_eq t]
    have hpin_half_zero : pinballLoss (1 / 2) 0 0 = 0 := pinballLoss_self (1 / 2) 0
    have hpin_zero_one : pinballLoss (1 / 2) 0 1 = 1 / 2 := by
      rw [pinballLoss_eq_of_le (1 / 2) 0 1 zero_le_one]; norm_num
    have hpin_quarter_one : pinballLoss (1 / 2) (1 / 4) 1 = 3 / 8 := by
      rw [pinballLoss_eq_of_le (1 / 2) (1 / 4) 1 (by norm_num)]; norm_num
    have hpin_twelfth_one : pinballLoss (1 / 2) (1 / 12) 1 = 11 / 24 := by
      rw [pinballLoss_eq_of_le (1 / 2) (1 / 12) 1 (by norm_num)]; norm_num
    cases hz0 : z 0 <;> cases hz1 : z 1 <;> cases hz2 : z 2
    · have hwt : wt z = 0 := by dsimp [wt]; rw [Fin.sum_univ_three]; simp [hz0, hz1, hz2]
      have htt : t_hat z true = 0 := by simp [t_hat, hwt]
      have htf : t_hat z false = 0 := by simp [t_hat, hwt]
      simp only [Bool.false_eq_true, ↓reduceIte, htt, htf, hpin_half_zero]
      have hb := pinball_half_zero_sq_nonneg (t false)
      have ha : 0 ≤ (t true) ^ 2 := sq_nonneg (t true)
      linarith
    · have hwt : wt z = 1 := by dsimp [wt]; rw [Fin.sum_univ_three]; simp [hz0, hz1, hz2]
      have htt : t_hat z true = 0 := by simp [t_hat, hwt]
      have htf : t_hat z false = 0 := by simp [t_hat, hwt]
      simp only [Bool.false_eq_true, ↓reduceIte, htt, htf, hpin_half_zero, hpin_zero_one]
      have ha := third_pinball_half_zero_sq_nonneg (t true)
      have hb := sixth_le_third_pinball_pair_sq (t false)
      linarith
    · have hwt : wt z = 1 := by dsimp [wt]; rw [Fin.sum_univ_three]; simp [hz0, hz1, hz2]
      have htt : t_hat z true = 0 := by simp [t_hat, hwt]
      have htf : t_hat z false = 0 := by simp [t_hat, hwt]
      simp only [Bool.false_eq_true, ↓reduceIte, htt, htf, hpin_half_zero, hpin_zero_one]
      have ha := third_pinball_half_zero_sq_nonneg (t true)
      have hb := sixth_le_third_pinball_pair_sq (t false)
      linarith
    · have hwt : wt z = 2 := by dsimp [wt]; rw [Fin.sum_univ_three]; simp [hz0, hz1, hz2]
      have htt : t_hat z true = 0 := by simp [t_hat, hwt]
      have htf : t_hat z false = 1 / 12 := by simp [t_hat, hwt]
      simp only [Bool.false_eq_true, ↓reduceIte, htt, htf, hpin_half_zero, hpin_zero_one,
        hpin_twelfth_one]
      have ha := sixth_le_third_pinball_pair_sq (t true)
      have hb := twentythree_144ths_le_third_pinball_one_sq (t false)
      linarith
    · have hwt : wt z = 1 := by dsimp [wt]; rw [Fin.sum_univ_three]; simp [hz0, hz1, hz2]
      have htt : t_hat z true = 0 := by simp [t_hat, hwt]
      have htf : t_hat z false = 0 := by simp [t_hat, hwt]
      simp only [Bool.false_eq_true, ↓reduceIte, htt, htf, hpin_half_zero, hpin_zero_one]
      have ha := third_pinball_half_zero_sq_nonneg (t true)
      have hb := sixth_le_third_pinball_pair_sq (t false)
      linarith
    · have hwt : wt z = 2 := by dsimp [wt]; rw [Fin.sum_univ_three]; simp [hz0, hz1, hz2]
      have htt : t_hat z true = 0 := by simp [t_hat, hwt]
      have htf : t_hat z false = 1 / 12 := by simp [t_hat, hwt]
      simp only [Bool.false_eq_true, ↓reduceIte, htt, htf, hpin_half_zero, hpin_zero_one,
        hpin_twelfth_one]
      have ha := sixth_le_third_pinball_pair_sq (t true)
      have hb := twentythree_144ths_le_third_pinball_one_sq (t false)
      linarith
    · have hwt : wt z = 2 := by dsimp [wt]; rw [Fin.sum_univ_three]; simp [hz0, hz1, hz2]
      have htt : t_hat z true = 0 := by simp [t_hat, hwt]
      have htf : t_hat z false = 1 / 12 := by simp [t_hat, hwt]
      simp only [Bool.false_eq_true, ↓reduceIte, htt, htf, hpin_half_zero, hpin_zero_one,
        hpin_twelfth_one]
      have ha := sixth_le_third_pinball_pair_sq (t true)
      have hb := twentythree_144ths_le_third_pinball_one_sq (t false)
      linarith
    · have hwt : wt z = 3 := by dsimp [wt]; rw [Fin.sum_univ_three]; simp [hz0, hz1, hz2]
      have htt : t_hat z true = 1 / 4 := by simp [t_hat, hwt]
      have htf : t_hat z false = 0 := by simp [t_hat, hwt]
      simp only [↓reduceIte, htt, htf, hpin_quarter_one]
      have ha := seven_sixteenths_le_pinball_one_sq (t true)
      have hb : 0 ≤ (t false) ^ 2 := sq_nonneg (t false)
      linarith
  have ht : IsCSymmpiThreshold ρ ρ obs V ψ (1 / 2) R t_hat :=
    (isCSymmpiThreshold_def _ _ _ _ _ _ _ _).mpr ⟨ht_inv, fun z f' ε ↦ hmin z (t_hat z + ε • f')⟩
  have hρ_meas : ∀ g : Equiv.Perm (Fin 3), AEMeasurable (ρ g) P := fun g ↦
    (measurable_permAction g).aemeasurable
  have hres_int : Integrable (fun z ↦ f (obs z) *
      (covIndicator obs (cSymmpiSet obs V ψ t_hat) z - (1 - (1 / 2 : ℝ)))) P :=
    Integrable.of_finite
  have hdir_int : Integrable (fun z ↦ dirDeriv R (t_hat z) f) P :=
    Integrable.of_finite
  have hitp_int : Integrable
      (fun z ↦ if ψ (V z) = t_hat z (obs z) then |f (obs z)| else 0) P :=
    Integrable.of_finite
  exact ⟨t_hat, hP_prob, hact_nontriv, hobs_nontriv, ht_nontriv, hf_nontriv, hR, hdist,
    hequiv, hmin, ht, hρ_meas, hres_int, hdir_int, hitp_int,
    cSymmpi_near_conditional_coverage P ρ ρ obs V ψ (1 / 2) hR hdist hequiv ht hρ_meas f
      hres_int hdir_int hitp_int⟩

end Papers.arxiv_2605_17934
