module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pansheng Li, Dongling Wang, "Pointwise
   Monotonicity of the Allen--Cahn Flow and Dynamical Limitations of Energy-Stable Schemes",
   arXiv:2609.19023 (v1), https://arxiv.org/abs/2609.19023. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.DriftMaximumPrinciple

/-!
# Core Definitions for Pointwise Monotonicity of the Allen--Cahn Flow

Foundational definitions for Pansheng Li and Dongling Wang, *Pointwise Monotonicity of the
Allen--Cahn Flow and Dynamical Limitations of Energy-Stable Schemes* (`arXiv:2609.19023v1`,
Section 1 and Section 2).

## Main declarations

* `doubleWellPotential`, `allenCahnReaction`, `allenCahnReaction_sub_le`: the double-well
  potential $F(u) = \frac{1}{4}(u^2-1)^2$, reaction nonlinearity $f(u) = F'(u) = u^3 - u$, and
  its local Lipschitz bound.
* `EuclidSpace`, `laplacianE`, `allenCahnResidual`: the spatial Euclidean carrier
  $\mathbb{R}^d$, the Euclidean Laplacian $\Delta$, and the Allen--Cahn residual operator
  $\mathcal{R}_\varepsilon(u) = \Delta u + \varepsilon^{-2}(u - u^3)$.
* `PeriodicCell`, `NeumannDomain`, `DomainSetting`, `IsBoundaryCompatible`: periodic cell and
  smooth bounded homogeneous-Neumann domain configurations on $\mathbb{R}^d$, together with
  concrete instantiations (`periodicCell2Pi`, `neumannBall`).
* `AdmissiblePos`, `AdmissibleNeg`, `AdmissibleSigned`: the sign-dependent admissible initial-data
  classes $\mathcal{A}_\varepsilon^+$, $\mathcal{A}_\varepsilon^-$, and
  $\mathcal{A}_\varepsilon^\sigma$ ($\sigma \in \{+1, -1\}$) from Equations (1.7) and (2.6).
* `IsExactAllenCahnSol`, `IsExactAllenCahnSol.neg`: classical $C^{1,2}$ solution predicate for the
  Allen--Cahn flow on $[0, T] \times \overline{\Omega}$ and its odd-symmetry invariance.
-/

namespace Papers.arxiv_2609_19023

open scoped InnerProductSpace
open InnerProductSpace Laplacian TauCeti

public section

/-- Euclidean spatial carrier $\mathbb{R}^d$ equipped with the standard inner product. -/
abbrev EuclidSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Spatial Laplacian $\Delta u$ on $\mathbb{R}^d$. -/
@[expose] noncomputable def laplacianE {d : ℕ} (u : EuclidSpace d → ℝ)
    (x : EuclidSpace d) : ℝ :=
  Δ u x

@[simp]
theorem laplacianE_apply {d : ℕ} (u : EuclidSpace d → ℝ) (x : EuclidSpace d) :
    laplacianE u x = Δ u x :=
  rfl

theorem laplacianE_def {d : ℕ} (u : EuclidSpace d → ℝ) :
    laplacianE u = Δ u :=
  rfl

/-- Pointwise negation formula for `laplacianE`. -/
theorem laplacianE_neg {d : ℕ} (f : EuclidSpace d → ℝ) (x : EuclidSpace d) :
    laplacianE (-f) x = -laplacianE f x := by
  rw [laplacianE_apply, laplacianE_apply, InnerProductSpace.laplacian_neg, Pi.neg_apply]

/-- Double-well potential $F(u) = \frac{1}{4}(u^2 - 1)^2$ (Section 1). -/
@[expose] noncomputable def doubleWellPotential (u : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (u ^ 2 - 1) ^ 2

@[simp]
theorem doubleWellPotential_apply (u : ℝ) :
    doubleWellPotential u = (1 / 4 : ℝ) * (u ^ 2 - 1) ^ 2 :=
  rfl

theorem doubleWellPotential_nonneg (u : ℝ) : 0 ≤ doubleWellPotential u := by
  rw [doubleWellPotential_apply]
  positivity

theorem doubleWellPotential_neg (u : ℝ) :
    doubleWellPotential (-u) = doubleWellPotential u := by
  simp only [doubleWellPotential_apply, neg_sq]

/-- Allen--Cahn reaction nonlinearity $f(u) = F'(u) = u^3 - u$ (Equation (1.1)). -/
@[expose] def allenCahnReaction (u : ℝ) : ℝ :=
  u ^ 3 - u

@[simp]
theorem allenCahnReaction_apply (u : ℝ) :
    allenCahnReaction u = u ^ 3 - u :=
  rfl

theorem allenCahnReaction_neg (u : ℝ) :
    allenCahnReaction (-u) = -allenCahnReaction u := by
  simp only [allenCahnReaction_apply]
  ring

theorem allenCahnReaction_zero : allenCahnReaction 0 = 0 := by
  simp [allenCahnReaction_apply]

theorem allenCahnReaction_one : allenCahnReaction 1 = 0 := by
  simp [allenCahnReaction_apply]

theorem allenCahnReaction_neg_one : allenCahnReaction (-1) = 0 := by
  norm_num [allenCahnReaction_apply]

theorem hasDerivAt_doubleWellPotential (u : ℝ) :
    HasDerivAt doubleWellPotential (allenCahnReaction u) u := by
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 - 1) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).sub_const (1 : ℝ)
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * (s ^ 2 - 1) ^ 2)
      ((1 / 4 : ℝ) * (2 * (u ^ 2 - 1) * (2 * u))) u := by
    simpa [mul_assoc] using ((hasDerivAt_pow 2 (u ^ 2 - 1)).comp u hsq).const_mul (1 / 4 : ℝ)
  convert h1 using 1
  · rfl
  · rw [allenCahnReaction_apply]
    ring

theorem hasDerivAt_allenCahnReaction (u : ℝ) :
    HasDerivAt allenCahnReaction (3 * u ^ 2 - 1) u := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 3 - s) ((3 : ℕ) * u ^ 2 - 1) u := by
    simpa using (hasDerivAt_pow 3 u).fun_sub (hasDerivAt_id u)
  convert h1 using 1
  · rfl

/-- Local Lipschitz bound $|f(a) - f(b)| \le (3 M^2 + 1)|a - b|$ on $[-M, M]$ for the cubic
Allen--Cahn reaction $f(u) = u^3 - u$. -/
theorem allenCahnReaction_sub_le {a b M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |allenCahnReaction a - allenCahnReaction b| ≤ (3 * M ^ 2 + 1) * |a - b| := by
  have hid : allenCahnReaction a - allenCahnReaction b =
      (a - b) * (a ^ 2 + a * b + b ^ 2 - 1) := by simp [allenCahnReaction_apply]; ring
  rw [hid, abs_mul, mul_comm]
  have hM : 0 ≤ M := (abs_nonneg a).trans ha
  have h1 : |a ^ 2| ≤ M ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have h2 : |a * b| ≤ M ^ 2 := by rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]
  have h3 : |b ^ 2| ≤ M ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  linarith [abs_sub (a ^ 2 + a * b + b ^ 2) 1, abs_add_le (a ^ 2 + a * b) (b ^ 2),
    abs_add_le (a ^ 2) (a * b), (abs_one : |(1 : ℝ)| = 1)]

/-- Allen--Cahn residual operator
$\mathcal{R}_\varepsilon(u) := \Delta u + \varepsilon^{-2}(u - u^3)$ (Equation (1.6)). -/
@[expose] noncomputable def allenCahnResidual {d : ℕ} (ε : ℝ) (u : EuclidSpace d → ℝ)
    (x : EuclidSpace d) : ℝ :=
  laplacianE u x + (1 / ε ^ 2) * (u x - (u x) ^ 3)

@[simp]
theorem allenCahnResidual_apply {d : ℕ} (ε : ℝ) (u : EuclidSpace d → ℝ) (x : EuclidSpace d) :
    allenCahnResidual ε u x = laplacianE u x + (1 / ε ^ 2) * (u x - (u x) ^ 3) :=
  rfl

theorem allenCahnResidual_def {d : ℕ} (ε : ℝ) (u : EuclidSpace d → ℝ) :
    allenCahnResidual ε u = fun x ↦ laplacianE u x + (1 / ε ^ 2) * (u x - (u x) ^ 3) :=
  rfl

theorem allenCahnResidual_eq_sub_reaction {d : ℕ} (ε : ℝ) (u : EuclidSpace d → ℝ)
    (x : EuclidSpace d) :
    allenCahnResidual ε u x = laplacianE u x - (1 / ε ^ 2) * allenCahnReaction (u x) := by
  simp only [allenCahnResidual_apply, allenCahnReaction_apply]
  ring

theorem allenCahnResidual_neg {d : ℕ} (ε : ℝ) (u : EuclidSpace d → ℝ) (x : EuclidSpace d) :
    allenCahnResidual ε (-u) x = -allenCahnResidual ε u x := by
  simp only [allenCahnResidual_apply, laplacianE_apply, Pi.neg_apply, congrFun laplacian_neg x]
  ring

/-- Periodicity on a cell $\prod_{i=1}^d (0, L_i)$ with positive side lengths $L_i > 0$. -/
structure PeriodicCell (d : ℕ) where
  /-- Period vector $L \in (0, \infty)^d$. -/
  period : Fin d → ℝ
  /-- Positivity of each period length. -/
  period_pos : ∀ i, 0 < period i

/-- Closed fundamental period box $\prod_{i=1}^d [0, L_i]$ in $\mathbb{R}^d$. -/
@[expose] def PeriodicCell.closedBox {d : ℕ} (P : PeriodicCell d) : Set (EuclidSpace d) :=
  {x | ∀ i, 0 ≤ x.ofLp i ∧ x.ofLp i ≤ P.period i}

@[simp]
theorem PeriodicCell.mem_closedBox {d : ℕ} (P : PeriodicCell d) (x : EuclidSpace d) :
    x ∈ P.closedBox ↔ ∀ i, 0 ≤ x.ofLp i ∧ x.ofLp i ≤ P.period i :=
  Iff.rfl

/-- Open fundamental period box $\prod_{i=1}^d (0, L_i)$ in $\mathbb{R}^d$. -/
@[expose] def PeriodicCell.openBox {d : ℕ} (P : PeriodicCell d) : Set (EuclidSpace d) :=
  {x | ∀ i, 0 < x.ofLp i ∧ x.ofLp i < P.period i}

@[simp]
theorem PeriodicCell.mem_openBox {d : ℕ} (P : PeriodicCell d) (x : EuclidSpace d) :
    x ∈ P.openBox ↔ ∀ i, 0 < x.ofLp i ∧ x.ofLp i < P.period i :=
  Iff.rfl

/-- Predicate that $u : \mathbb{R}^d \to \mathbb{R}$ is $L$-periodic along every coordinate axis. -/
@[expose] def PeriodicCell.IsPeriodic {d : ℕ} (P : PeriodicCell d)
    (u : EuclidSpace d → ℝ) : Prop :=
  ∀ (i : Fin d) (x : EuclidSpace d),
    u (x + P.period i • EuclideanSpace.single i 1) = u x

/-- Smooth bounded domain $\Omega \subset \mathbb{R}^d$ supporting homogeneous Neumann boundary
conditions with an outward unit normal $\nu$ and smooth boundary-normal barrier $\rho$. -/
structure NeumannDomain (d : ℕ) where
  /-- Open spatial domain $\Omega \subset \mathbb{R}^d$. -/
  carrier : Set (EuclidSpace d)
  /-- Openness of $\Omega$. -/
  isOpen : IsOpen carrier
  /-- Nonemptiness of $\Omega$. -/
  nonempty : carrier.Nonempty
  /-- Compactness of the closure $\overline{\Omega}$. -/
  isCompact_closure : IsCompact (closure carrier)
  /-- Outward unit normal vector field on $\partial\Omega$. -/
  outerNormal : frontier carrier → EuclidSpace d
  /-- Unit norm property $\|\nu(x)\| = 1$ on $\partial\Omega$. -/
  outerNormal_norm : ∀ x : frontier carrier, ‖outerNormal x‖ = 1
  /-- Smooth boundary-normal barrier function $\rho \in C^2(\mathbb{R}^d)$. -/
  barrier : EuclidSpace d → ℝ
  /-- $C^2$ regularity of the barrier $\rho$. -/
  barrier_contDiff : ContDiff ℝ 2 barrier
  /-- Strict outward normal derivative $\partial_\nu \rho(x) > 0$ on $\partial\Omega$. -/
  barrier_normal_pos : ∀ x : frontier carrier,
    0 < fderiv ℝ barrier x.1 (outerNormal x)
  /-- Inward normal segment remains inside $\Omega$ near $\partial\Omega$. -/
  inward_segment : ∀ x : frontier carrier,
    ∃ r : ℝ, 0 < r ∧ ∀ h ∈ Set.Ioo (-r) 0, x.1 + h • outerNormal x ∈ carrier

/-- Homogeneous Neumann boundary condition $\partial_\nu u = 0$ on $\partial\Omega$. -/
@[expose] def NeumannDomain.HasHomogeneousNeumann {d : ℕ} (D : NeumannDomain d)
    (u : EuclidSpace d → ℝ) : Prop :=
  ∀ x : frontier D.carrier,
    HasDerivWithinAt (fun h : ℝ ↦ u (x.1 + h • D.outerNormal x)) 0 (Set.Iic 0) 0

/-- Boundary-condition setting on $\mathbb{R}^d$: periodic cell or homogeneous Neumann domain. -/
inductive DomainSetting (d : ℕ) where
  | periodic : PeriodicCell d → DomainSetting d
  | neumann : NeumannDomain d → DomainSetting d

/-- Open spatial domain $\Omega$ associated with a `DomainSetting`. -/
@[expose] def DomainSetting.openDomain {d : ℕ} : DomainSetting d → Set (EuclidSpace d)
  | .periodic P => P.openBox
  | .neumann D => D.carrier

@[simp]
theorem DomainSetting.openDomain_periodic {d : ℕ} (P : PeriodicCell d) :
    (DomainSetting.periodic P).openDomain = P.openBox :=
  rfl

@[simp]
theorem DomainSetting.openDomain_neumann {d : ℕ} (D : NeumannDomain d) :
    (DomainSetting.neumann D).openDomain = D.carrier :=
  rfl

/-- Closed spatial domain $\overline{\Omega}$ associated with a `DomainSetting`. -/
@[expose] def DomainSetting.closedDomain {d : ℕ} : DomainSetting d → Set (EuclidSpace d)
  | .periodic P => P.closedBox
  | .neumann D => closure D.carrier

@[simp]
theorem DomainSetting.closedDomain_periodic {d : ℕ} (P : PeriodicCell d) :
    (DomainSetting.periodic P).closedDomain = P.closedBox :=
  rfl

@[simp]
theorem DomainSetting.closedDomain_neumann {d : ℕ} (D : NeumannDomain d) :
    (DomainSetting.neumann D).closedDomain = closure D.carrier :=
  rfl

/-- $C^2$ regularity and boundary-condition compatibility of a spatial function $u$ with respect
to `B : DomainSetting d`. -/
@[expose] def IsBoundaryCompatible {d : ℕ} (B : DomainSetting d)
    (u : EuclidSpace d → ℝ) : Prop :=
  match B with
  | .periodic P => ContDiff ℝ 2 u ∧ P.IsPeriodic u
  | .neumann D => ContDiff ℝ 2 u ∧ D.HasHomogeneousNeumann u

@[simp]
theorem isBoundaryCompatible_periodic {d : ℕ} (P : PeriodicCell d) (u : EuclidSpace d → ℝ) :
    IsBoundaryCompatible (.periodic P) u ↔ ContDiff ℝ 2 u ∧ P.IsPeriodic u :=
  Iff.rfl

@[simp]
theorem isBoundaryCompatible_neumann {d : ℕ} (D : NeumannDomain d) (u : EuclidSpace d → ℝ) :
    IsBoundaryCompatible (.neumann D) u ↔ ContDiff ℝ 2 u ∧ D.HasHomogeneousNeumann u :=
  Iff.rfl

/-- Positive-direction admissible initial-data class
$\mathcal{A}_\varepsilon^+ = \{ u_0 \in C^2(\overline{\Omega}) : 0 < u_0 \le 1,\,
\mathcal{R}_\varepsilon(u_0) \ge 0 \}$ (Equation (2.6)). -/
@[expose] def AdmissiblePos {d : ℕ} (ε : ℝ) (B : DomainSetting d)
    (u₀ : EuclidSpace d → ℝ) : Prop :=
  IsBoundaryCompatible B u₀ ∧
    (∀ x ∈ B.closedDomain, 0 < u₀ x ∧ u₀ x ≤ 1) ∧
    (∀ x ∈ B.closedDomain, 0 ≤ allenCahnResidual ε u₀ x)

/-- Negative-direction admissible initial-data class
$\mathcal{A}_\varepsilon^- = \{ u_0 \in C^2(\overline{\Omega}) : -1 \le u_0 < 0,\,
\mathcal{R}_\varepsilon(u_0) \le 0 \}$ (Equation (2.6)). -/
@[expose] def AdmissibleNeg {d : ℕ} (ε : ℝ) (B : DomainSetting d)
    (u₀ : EuclidSpace d → ℝ) : Prop :=
  IsBoundaryCompatible B u₀ ∧
    (∀ x ∈ B.closedDomain, -1 ≤ u₀ x ∧ u₀ x < 0) ∧
    (∀ x ∈ B.closedDomain, allenCahnResidual ε u₀ x ≤ 0)

/-- Sign-dependent admissible class $\mathcal{A}_\varepsilon^\sigma$ for $\sigma \in \{+1, -1\}$
(Equation (1.7)). -/
@[expose] def AdmissibleSigned {d : ℕ} (ε : ℝ) (B : DomainSetting d) (σ : ℝ)
    (u₀ : EuclidSpace d → ℝ) : Prop :=
  IsBoundaryCompatible B u₀ ∧
    (∀ x ∈ B.closedDomain, 0 < σ * u₀ x ∧ σ * u₀ x ≤ 1) ∧
    (∀ x ∈ B.closedDomain, 0 ≤ σ * allenCahnResidual ε u₀ x)

@[simp]
theorem admissibleSigned_one_iff {d : ℕ} (ε : ℝ) (B : DomainSetting d) (u₀ : EuclidSpace d → ℝ) :
    AdmissibleSigned ε B 1 u₀ ↔ AdmissiblePos ε B u₀ := by
  simp [AdmissibleSigned, AdmissiblePos]

@[simp]
theorem admissibleSigned_neg_one_iff {d : ℕ} (ε : ℝ) (B : DomainSetting d)
    (u₀ : EuclidSpace d → ℝ) :
    AdmissibleSigned ε B (-1) u₀ ↔ AdmissibleNeg ε B u₀ := by
  simp only [AdmissibleSigned, AdmissibleNeg, neg_one_mul]
  constructor
  · rintro ⟨hcompat, hrange, hres⟩
    refine ⟨hcompat, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := hrange x hx
      exact ⟨by linarith, by linarith⟩
    · linarith [hres x hx]
  · rintro ⟨hcompat, hrange, hres⟩
    refine ⟨hcompat, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := hrange x hx
      exact ⟨by linarith, by linarith⟩
    · linarith [hres x hx]

theorem isBoundaryCompatible_const {d : ℕ} (B : DomainSetting d) (c : ℝ) :
    IsBoundaryCompatible B (fun _ : EuclidSpace d ↦ c) := by
  cases B with
  | periodic P =>
    exact ⟨contDiff_const, fun _ _ ↦ rfl⟩
  | neumann D =>
    exact ⟨contDiff_const, fun x ↦ hasDerivWithinAt_const 0 (Set.Iic 0) c⟩

theorem isBoundaryCompatible_neg {d : ℕ} {B : DomainSetting d} {u : EuclidSpace d → ℝ}
    (hu : IsBoundaryCompatible B u) :
    IsBoundaryCompatible B (-u) := by
  cases B with
  | periodic P =>
    obtain ⟨hcd, hper⟩ := hu
    exact ⟨hcd.neg, fun i x ↦ by simp [hper i x]⟩
  | neumann D =>
    obtain ⟨hcd, hneu⟩ := hu
    refine ⟨hcd.neg, fun x ↦ ?_⟩
    simpa using (hneu x).fun_neg

theorem isBoundaryCompatible_add {d : ℕ} {B : DomainSetting d} {u v : EuclidSpace d → ℝ}
    (hu : IsBoundaryCompatible B u) (hv : IsBoundaryCompatible B v) :
    IsBoundaryCompatible B (u + v) := by
  cases B with
  | periodic P =>
    obtain ⟨hucd, huper⟩ := hu
    obtain ⟨hvcd, hvper⟩ := hv
    exact ⟨hucd.add hvcd, fun i x ↦ by simp [huper i x, hvper i x]⟩
  | neumann D =>
    obtain ⟨hucd, huneu⟩ := hu
    obtain ⟨hvcd, hvneu⟩ := hv
    refine ⟨hucd.add hvcd, fun x ↦ ?_⟩
    simpa using (huneu x).fun_add (hvneu x)

theorem isBoundaryCompatible_sub {d : ℕ} {B : DomainSetting d} {u v : EuclidSpace d → ℝ}
    (hu : IsBoundaryCompatible B u) (hv : IsBoundaryCompatible B v) :
    IsBoundaryCompatible B (u - v) := by
  cases B with
  | periodic P =>
    obtain ⟨hucd, huper⟩ := hu
    obtain ⟨hvcd, hvper⟩ := hv
    exact ⟨hucd.sub hvcd, fun i x ↦ by simp [huper i x, hvper i x]⟩
  | neumann D =>
    obtain ⟨hucd, huneu⟩ := hu
    obtain ⟨hvcd, hvneu⟩ := hv
    refine ⟨hucd.sub hvcd, fun x ↦ ?_⟩
    simpa using (huneu x).fun_sub (hvneu x)

theorem isBoundaryCompatible_smul {d : ℕ} {B : DomainSetting d} (c : ℝ)
    {u : EuclidSpace d → ℝ} (hu : IsBoundaryCompatible B u) :
    IsBoundaryCompatible B (c • u) := by
  cases B with
  | periodic P =>
    obtain ⟨hcd, hper⟩ := hu
    exact ⟨hcd.const_smul c, fun i x ↦ by simp [hper i x]⟩
  | neumann D =>
    obtain ⟨hcd, hneu⟩ := hu
    refine ⟨hcd.const_smul c, fun x ↦ ?_⟩
    simpa using (hneu x).const_mul c

/-- Odd-symmetry equivalence between $\mathcal{A}_\varepsilon^-$ and $\mathcal{A}_\varepsilon^+$
(Section 2, Corollary 2.2). -/
theorem admissibleNeg_iff_neg_admissiblePos {d : ℕ} (ε : ℝ) (B : DomainSetting d)
    (u₀ : EuclidSpace d → ℝ) :
    AdmissibleNeg ε B u₀ ↔ AdmissiblePos ε B (-u₀) := by
  constructor
  · rintro ⟨hcompat, hrange, hres⟩
    refine ⟨isBoundaryCompatible_neg hcompat, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := hrange x hx
      exact ⟨by simp; linarith, by simp; linarith⟩
    · rw [allenCahnResidual_neg]
      linarith [hres x hx]
  · rintro ⟨hcompat, hrange, hres⟩
    have hcompat' : IsBoundaryCompatible B u₀ := by
      simpa using isBoundaryCompatible_neg hcompat
    refine ⟨hcompat', fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := hrange x hx
      simp only [Pi.neg_apply] at h1 h2
      exact ⟨by linarith, by linarith⟩
    · have hr := hres x hx
      rw [allenCahnResidual_neg] at hr
      linarith

/-- Standard 1D periodic cell $(0, 2\pi)$ used in Examples 2.6, 4.2, and Section 5.1. -/
noncomputable def periodicCell2Pi : PeriodicCell 1 where
  period _ := 2 * Real.pi
  period_pos _ := Real.two_pi_pos

private lemma mem_sphere_of_mem_frontier_ball {d : ℕ} {y z : EuclidSpace d} {R : ℝ}
    (hz : z ∈ frontier (Metric.ball y R)) :
    z ∈ Metric.sphere y R := by
  have hcl : z ∈ Metric.closedBall y R :=
    Metric.closure_ball_subset_closedBall hz.1
  have hnot : z ∉ interior (Metric.ball y R) := hz.2
  rw [Metric.isOpen_ball.interior_eq] at hnot
  rw [Metric.mem_closedBall] at hcl
  rw [Metric.mem_ball, not_lt] at hnot
  rw [mem_sphere_iff_norm, ← dist_eq_norm]
  exact le_antisymm hcl hnot

/-- Euclidean ball $B(y, R) \subset \mathbb{R}^d$ ($R > 0$) as a concrete `NeumannDomain d` with
barrier $\rho(x) = \|x - y\|^2$. -/
@[expose] noncomputable def neumannBall (d : ℕ) (y : EuclidSpace d)
    {R : ℝ} (hR : 0 < R) : NeumannDomain d where
  carrier := Metric.ball y R
  isOpen := Metric.isOpen_ball
  nonempty := ⟨y, Metric.mem_ball_self hR⟩
  isCompact_closure := isCompact_closedBall y R |>.of_isClosed_subset isClosed_closure
    Metric.closure_ball_subset_closedBall
  outerNormal x := R⁻¹ • (x.1 - y)
  outerNormal_norm x := by
    have hmem : x.1 ∈ Metric.sphere y R := mem_sphere_of_mem_frontier_ball x.2
    rw [mem_sphere_iff_norm] at hmem
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hmem, inv_mul_cancel₀ hR.ne']
  barrier x := ⟪x - y, x - y⟫_ℝ
  barrier_contDiff := by
    have hsub : ContDiff ℝ 2 (fun x : EuclidSpace d ↦ x - y) := contDiff_id.sub contDiff_const
    exact hsub.inner ℝ hsub
  barrier_normal_pos x := by
    have hmem : x.1 ∈ Metric.sphere y R := mem_sphere_of_mem_frontier_ball x.2
    rw [mem_sphere_iff_norm] at hmem
    have hsub : HasFDerivAt (fun z : EuclidSpace d ↦ z - y)
        (ContinuousLinearMap.id ℝ (EuclidSpace d)) x.1 :=
      (hasFDerivAt_id x.1).sub_const y
    have hf : HasFDerivAt (fun z : EuclidSpace d ↦ ⟪z - y, z - y⟫_ℝ)
        (2 • (innerSL ℝ (x.1 - y))) x.1 := by
      have hi := hsub.inner ℝ hsub
      convert hi using 1
      ext v
      simp only [smul_apply, innerSL_apply_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply]
      rw [real_inner_comm (x.1 - y) v, two_nsmul]
    rw [hf.fderiv]
    simp only [smul_apply, innerSL_apply_apply,
      inner_smul_right, real_inner_self_eq_norm_sq, hmem]
    positivity
  inward_segment x := by
    have hmem : x.1 ∈ Metric.sphere y R := mem_sphere_of_mem_frontier_ball x.2
    rw [mem_sphere_iff_norm] at hmem
    refine ⟨R, hR, fun h hh ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hvec : x.1 + h • (R⁻¹ • (x.1 - y)) - y = (1 + h * R⁻¹) • (x.1 - y) := by
      rw [add_sub_right_comm, smul_smul, add_smul, one_smul]
    have hpos : 0 < 1 + h * R⁻¹ := by
      have : -1 < h * R⁻¹ := by
        rw [lt_mul_inv_iff₀ hR]
        linarith [hh.1]
      linarith
    rw [hvec, norm_smul, Real.norm_of_nonneg hpos.le, hmem, add_mul, one_mul,
      inv_mul_cancel_right₀ hR.ne']
    linarith [hh.2]

/-- Classical $C^{1,2}$ solution predicate for the Allen--Cahn flow
$\partial_t u = \mathcal{R}_\varepsilon(u)$ on $[0, T] \times \overline{\Omega}$ under periodic
or homogeneous Neumann boundary conditions. -/
structure IsExactAllenCahnSol {d : ℕ} (ε : ℝ) (B : DomainSetting d)
    (u₀ : EuclidSpace d → ℝ) (u : ℝ → EuclidSpace d → ℝ) (T : ℝ) : Prop where
  /-- Space-time continuity of $u$ on $[0, T] \times \overline{\Omega}$. -/
  cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ B.closedDomain)
  /-- Initial condition $u(\cdot, 0) = u_0$ on $\overline{\Omega}$. -/
  init : ∀ x ∈ B.closedDomain, u 0 x = u₀ x
  /-- Spatial $C^2$ regularity and boundary-condition compatibility for every $t \in [0, T]$. -/
  compat : ∀ t ∈ Set.Icc 0 T, IsBoundaryCompatible B (u t)
  /-- Pointwise Allen--Cahn PDE $\partial_t u = \mathcal{R}_\varepsilon(u)$ on
  $(0, T] \times \Omega$. -/
  pde : ∀ t ∈ Set.Ioc 0 T, ∀ x ∈ B.openDomain,
    HasDerivAt (fun s ↦ u s x) (allenCahnResidual ε (u t) x) t
  /-- Space-time continuity of the time velocity $v = \partial_t u$ on
  $[0, T] \times \overline{\Omega}$. -/
  vel_cont : ContinuousOn (fun p : ℝ × EuclidSpace d ↦ deriv (fun s ↦ u s p.2) p.1)
    (Set.Icc 0 T ×ˢ B.closedDomain)
  /-- Initial velocity identity $\partial_t u(x, 0) = \mathcal{R}_\varepsilon(u_0)(x)$ on
  $\overline{\Omega}$. -/
  init_vel : ∀ x ∈ B.closedDomain, deriv (fun s ↦ u s x) 0 = allenCahnResidual ε u₀ x
  /-- Spatial $C^2$ regularity and boundary-condition compatibility of $v(\cdot, t)$ for
  $t \in (0, T)$. -/
  vel_compat : ∀ t ∈ Set.Ioo 0 T, IsBoundaryCompatible B (fun x ↦ deriv (fun s ↦ u s x) t)
  /-- Space-time continuity of $\partial_t v = \partial_{tt} u$ on
  $(0, T) \times \overline{\Omega}$. -/
  vel_dt_cont : ContinuousOn
    (fun p : ℝ × EuclidSpace d ↦ deriv (fun r ↦ deriv (fun s ↦ u s p.2) r) p.1)
    (Set.Ioo 0 T ×ˢ B.closedDomain)
  /-- Time differentiability of $v = \partial_t u$ on $(0, T) \times \Omega$. -/
  vel_diff : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ B.openDomain,
    DifferentiableAt ℝ (fun r ↦ deriv (fun s ↦ u s x) r) t
  /-- Differentiated velocity PDE
  $\partial_t v = \Delta v + \varepsilon^{-2}(1 - 3 u^2) v$ on $(0, T) \times \Omega$. -/
  vel_pde : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ B.openDomain,
    deriv (fun r ↦ deriv (fun s ↦ u s x) r) t =
      laplacianE (fun y ↦ deriv (fun s ↦ u s y) t) x +
        (1 / ε ^ 2) * (1 - 3 * (u t x) ^ 2) * deriv (fun s ↦ u s x) t

private theorem deriv_fun_neg (f : ℝ → ℝ) (t : ℝ) :
    deriv (fun s ↦ -f s) t = -deriv f t :=
  deriv.neg

/-- Odd-symmetry invariance of classical Allen--Cahn solutions under $u \mapsto -u$
(Section 2, Corollary 2.2). -/
theorem IsExactAllenCahnSol.neg {d : ℕ} {ε T : ℝ} {B : DomainSetting d}
    {u₀ : EuclidSpace d → ℝ} {u : ℝ → EuclidSpace d → ℝ}
    (hu : IsExactAllenCahnSol ε B u₀ u T) :
    IsExactAllenCahnSol ε B (-u₀) (-u) T where
  cont := hu.cont.neg
  init x hx := by simp [hu.init x hx]
  compat t ht := isBoundaryCompatible_neg (hu.compat t ht)
  pde t ht x hx := by
    have h1 := (hu.pde t ht x hx).neg
    rw [← allenCahnResidual_neg ε (u t) x] at h1
    exact h1
  vel_cont := by
    have heq : (fun p : ℝ × EuclidSpace d ↦ deriv (fun s ↦ (-u) s p.2) p.1) =
        fun p : ℝ × EuclidSpace d ↦ -deriv (fun s ↦ u s p.2) p.1 := by
      ext p
      exact deriv_fun_neg (fun s ↦ u s p.2) p.1
    rw [heq]
    exact hu.vel_cont.neg
  init_vel x hx := by
    change deriv (fun s ↦ -u s x) 0 = allenCahnResidual ε (-u₀) x
    rw [deriv_fun_neg, hu.init_vel x hx, allenCahnResidual_neg]
  vel_compat t ht := by
    have heq : (fun x ↦ deriv (fun s ↦ (-u) s x) t) = -(fun x ↦ deriv (fun s ↦ u s x) t) := by
      ext x
      exact deriv_fun_neg (fun s ↦ u s x) t
    rw [heq]
    exact isBoundaryCompatible_neg (hu.vel_compat t ht)
  vel_dt_cont := by
    have heq : (fun p : ℝ × EuclidSpace d ↦
        deriv (fun r ↦ deriv (fun s ↦ (-u) s p.2) r) p.1) =
        fun p : ℝ × EuclidSpace d ↦ -deriv (fun r ↦ deriv (fun s ↦ u s p.2) r) p.1 := by
      ext p
      have h1 : (fun r ↦ deriv (fun s ↦ (-u) s p.2) r) =
          fun r ↦ -deriv (fun s ↦ u s p.2) r := by
        ext r
        exact deriv_fun_neg (fun s ↦ u s p.2) r
      rw [h1]
      exact deriv_fun_neg _ p.1
    rw [heq]
    exact hu.vel_dt_cont.neg
  vel_diff t ht x hx := by
    have heq : (fun r ↦ deriv (fun s ↦ (-u) s x) r) = fun r ↦ -deriv (fun s ↦ u s x) r := by
      ext r
      exact deriv_fun_neg (fun s ↦ u s x) r
    rw [heq]
    exact (hu.vel_diff t ht x hx).neg
  vel_pde t ht x hx := by
    have heq1 : (fun r ↦ deriv (fun s ↦ (-u) s x) r) = fun r ↦ -deriv (fun s ↦ u s x) r := by
      ext r
      exact deriv_fun_neg (fun s ↦ u s x) r
    have heq2 : (fun y ↦ deriv (fun s ↦ (-u) s y) t) = -(fun y ↦ deriv (fun s ↦ u s y) t) := by
      ext y
      exact deriv_fun_neg (fun s ↦ u s y) t
    rw [heq1, deriv_fun_neg, heq2, laplacianE_neg]
    simp only [deriv_fun_neg, Pi.neg_apply, neg_sq]
    rw [hu.vel_pde t ht x hx]
    ring

end

end Papers.arxiv_2609_19023
