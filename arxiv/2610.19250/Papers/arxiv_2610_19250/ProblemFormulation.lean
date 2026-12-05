module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Pabon, Johannes Köhler, Revant
   Kasichainula, Marco Pavone, "Full-Order Safety for Nonlinear Reduced-Order MPC",
   arXiv:2610.19250 (v1), https://arxiv.org/abs/2610.19250v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Contraction

/-!
# Problem Formulation, Left-Inverse Liftings, and Weighted-Norm Transformations

Formalizes Section II and Footnote 1 of Luis Pabon,
Johannes Köhler, Revant Kasichainula, and Marco Pavone, *Full-Order Safety for Nonlinear
Reduced-Order MPC* (`arXiv:2610.19250v1`):

1. **Full-Order Model, Constraints, and Reduced-Order Model**:
   disturbed full-order model vector field `fomRHS` and trajectory predicate `IsFOMTrajectory`
   (`\eqref{eq:fom}`), input/state/combined constraint predicates `SatisfiesInputConstraint`,
   `SatisfiesStateConstraints`, `SatisfiesFOMConstraints` (`\eqref{eq:constraints}`), and
   reduced-order model trajectory `IsROMTrajectory`, full-state reconstruction `reconstructedState`,
   and approximation manifold `approxManifold` (`\eqref{eq:rom}`).
2. **Left-Inverse Projection and Weighted-Norm Coordinate Transformations**
   (`\eqref{eq:left_inverse}`): `IsLeftInverseLifting`, nonlinear manifold
   projection `manifoldProj`, linear Petrov--Galerkin / POD--Galerkin constructors
   `isLeftInverseLifting_of_comp_eq_id` and `isLeftInverseLifting_of_clm_comp_eq_id`, general
   continuous-linear coordinate transformations `transformedLifting`, `transformedProj`,
   `transformedFOM`, `transformedROM`, `IsLeftInverseLifting.transformed`,
   `IsFOMTrajectory.transformed_of_bound`, `IsFOMTrajectory.transformed`,
   `IsROMTrajectory.transformed`, and positive-definite weighted Euclidean specializations
   `weightedTransformedLifting`, `weightedTransformedProj`,
   `IsLeftInverseLifting.weightedEuclidean`.

## Main declarations

* `Papers.arxiv_2610_19250.fomRHS`, `Papers.arxiv_2610_19250.IsFOMTrajectory`,
  `Papers.arxiv_2610_19250.SatisfiesInputConstraint`,
  `Papers.arxiv_2610_19250.SatisfiesStateConstraints`,
  `Papers.arxiv_2610_19250.SatisfiesFOMConstraints`,
  `Papers.arxiv_2610_19250.IsROMTrajectory`,
  `Papers.arxiv_2610_19250.reconstructedState`,
  `Papers.arxiv_2610_19250.approxManifold`.
* `Papers.arxiv_2610_19250.IsLeftInverseLifting`, `Papers.arxiv_2610_19250.manifoldProj`,
  `Papers.arxiv_2610_19250.isLeftInverseLifting_of_comp_eq_id`,
  `Papers.arxiv_2610_19250.isLeftInverseLifting_of_clm_comp_eq_id`,
  `Papers.arxiv_2610_19250.transformedLifting`, `Papers.arxiv_2610_19250.transformedProj`,
  `Papers.arxiv_2610_19250.transformedFOM`, `Papers.arxiv_2610_19250.transformedROM`,
  `Papers.arxiv_2610_19250.IsLeftInverseLifting.transformed`,
  `Papers.arxiv_2610_19250.IsFOMTrajectory.transformed_of_bound`,
  `Papers.arxiv_2610_19250.IsFOMTrajectory.transformed`,
  `Papers.arxiv_2610_19250.IsROMTrajectory.transformed`,
  `Papers.arxiv_2610_19250.weightedTransformedLifting`,
  `Papers.arxiv_2610_19250.weightedTransformedProj`,
  `Papers.arxiv_2610_19250.IsLeftInverseLifting.weightedEuclidean`.

## Source correspondence

* `arxiv_source.tex` (`arXiv:2610.19250v1`), Section II
  `\label{sec:problem}` (`\eqref{eq:fom}`, `\eqref{eq:constraints}`, `\eqref{eq:rom}`,
  `\eqref{eq:left_inverse}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_19250

open Set


section ProblemFormulation

/-- Disturbed full-order model (FOM) vector field $F(x, u) + d$. -/
def fomRHS {X U : Type*} [Add X] (F : X → U → X) (x : X) (u : U) (d : X) : X :=
  F x u + d

/-- Definitional unfolding of `fomRHS`. -/
theorem fomRHS_def {X U : Type*} [Add X] (F : X → U → X) (x : X) (u : U) (d : X) :
    fomRHS F x u d = F x u + d := rfl

@[simp, grind =]
theorem fomRHS_apply {X U : Type*} [Add X] (F : X → U → X) (x : X) (u : U) (d : X) :
    fomRHS F x u d = F x u + d := rfl

/-- A trajectory $x : \mathbb{R} \to X$ satisfies the full-order model $\dot{x} = F(x, u) + d$
with disturbance bound $\|d(t)\| \le \bar{d}$ on $[t_0, t_1]$ if $x$ is continuous on
$[t_0, t_1]$, has right-hand derivative $F(x(t), u(t)) + d(t)$ at every $t \in [t_0, t_1)$, and
satisfies $\|d(t)\| \le \bar{d}$ for all $t \in [t_0, t_1]$. -/
def IsFOMTrajectory {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X → U → X) (u : ℝ → U) (d : ℝ → X) (dBar t₀ t₁ : ℝ) (x : ℝ → X) : Prop :=
  ContinuousOn x (Icc t₀ t₁) ∧
    (∀ t ∈ Ico t₀ t₁, HasDerivWithinAt x (F (x t) (u t) + d t) (Ici t) t) ∧
    (∀ t ∈ Icc t₀ t₁, ‖d t‖ ≤ dBar)

/-- Definitional unfolding of `IsFOMTrajectory`. -/
theorem isFOMTrajectory_def {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X → U → X) (u : ℝ → U) (d : ℝ → X) (dBar t₀ t₁ : ℝ) (x : ℝ → X) :
    IsFOMTrajectory F u d dBar t₀ t₁ x =
      (ContinuousOn x (Icc t₀ t₁) ∧
        (∀ t ∈ Ico t₀ t₁, HasDerivWithinAt x (F (x t) (u t) + d t) (Ici t) t) ∧
        (∀ t ∈ Icc t₀ t₁, ‖d t‖ ≤ dBar)) := rfl

@[simp, grind =]
theorem isFOMTrajectory_iff {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → U → X} {u : ℝ → U} {d : ℝ → X} {dBar t₀ t₁ : ℝ} {x : ℝ → X} :
    IsFOMTrajectory F u d dBar t₀ t₁ x ↔
      ContinuousOn x (Icc t₀ t₁) ∧
        (∀ t ∈ Ico t₀ t₁, HasDerivWithinAt x (F (x t) (u t) + d t) (Ici t) t) ∧
        (∀ t ∈ Icc t₀ t₁, ‖d t‖ ≤ dBar) := Iff.rfl

/-- Continuity of an FOM trajectory on $[t_0, t_1]$. -/
theorem IsFOMTrajectory.continuousOn {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → U → X} {u : ℝ → U} {d : ℝ → X} {dBar t₀ t₁ : ℝ} {x : ℝ → X}
    (hx : IsFOMTrajectory F u d dBar t₀ t₁ x) : ContinuousOn x (Icc t₀ t₁) :=
  hx.1

/-- Right-hand derivative of an FOM trajectory at $t \in [t_0, t_1)$. -/
theorem IsFOMTrajectory.hasDerivWithinAt {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → U → X} {u : ℝ → U} {d : ℝ → X} {dBar t₀ t₁ : ℝ} {x : ℝ → X}
    (hx : IsFOMTrajectory F u d dBar t₀ t₁ x) {t : ℝ} (ht : t ∈ Ico t₀ t₁) :
    HasDerivWithinAt x (F (x t) (u t) + d t) (Ici t) t :=
  hx.2.1 t ht

/-- Pointwise disturbance norm bound $\|d(t)\| \le \bar{d}$ along an FOM trajectory. -/
theorem IsFOMTrajectory.norm_disturbance_le {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → U → X} {u : ℝ → U} {d : ℝ → X} {dBar t₀ t₁ : ℝ} {x : ℝ → X}
    (hx : IsFOMTrajectory F u d dBar t₀ t₁ x) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    ‖d t‖ ≤ dBar :=
  hx.2.2 t ht

/-- Construction of an `IsFOMTrajectory` from two-sided derivatives `HasDerivAt` on $[t_0, t_1)$. -/
theorem IsFOMTrajectory.of_hasDerivAt {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → U → X} {u : ℝ → U} {d : ℝ → X} {dBar t₀ t₁ : ℝ} {x : ℝ → X}
    (hcont : ContinuousOn x (Icc t₀ t₁))
    (hderiv : ∀ t ∈ Ico t₀ t₁, HasDerivAt x (F (x t) (u t) + d t) t)
    (hd : ∀ t ∈ Icc t₀ t₁, ‖d t‖ ≤ dBar) :
    IsFOMTrajectory F u d dBar t₀ t₁ x :=
  ⟨hcont, fun t ht ↦ (hderiv t ht).hasDerivWithinAt, hd⟩

/-- Restriction of an `IsFOMTrajectory` from $[t_0, t_1]$ to a subinterval $[s_0, s_1]$. -/
theorem IsFOMTrajectory.mono {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → U → X} {u : ℝ → U} {d : ℝ → X} {dBar t₀ t₁ s₀ s₁ : ℝ} {x : ℝ → X}
    (hx : IsFOMTrajectory F u d dBar t₀ t₁ x) (hs₀ : t₀ ≤ s₀) (hs₁ : s₁ ≤ t₁) :
    IsFOMTrajectory F u d dBar s₀ s₁ x :=
  ⟨hx.continuousOn.mono (Icc_subset_Icc hs₀ hs₁),
    fun _ ht ↦ hx.hasDerivWithinAt (Ico_subset_Ico hs₀ hs₁ ht),
    fun _ ht ↦ hx.norm_disturbance_le (Icc_subset_Icc hs₀ hs₁ ht)⟩

/-- Pointwise input constraint $u \in \mathcal{U}$. -/
def SatisfiesInputConstraint {U : Type*} (USet : Set U) (u : U) : Prop :=
  u ∈ USet

/-- Definitional unfolding of `SatisfiesInputConstraint`. -/
theorem satisfiesInputConstraint_def {U : Type*} (USet : Set U) (u : U) :
    SatisfiesInputConstraint USet u = (u ∈ USet) := rfl

@[simp, grind =]
theorem satisfiesInputConstraint_iff {U : Type*} {USet : Set U} {u : U} :
    SatisfiesInputConstraint USet u ↔ u ∈ USet := Iff.rfl

/-- Pointwise componentwise state constraints $h_j(x) \le 0$ for all $j \in J$. -/
def SatisfiesStateConstraints {X J : Type*} (h : J → X → ℝ) (x : X) : Prop :=
  ∀ j, h j x ≤ 0

/-- Definitional unfolding of `SatisfiesStateConstraints`. -/
theorem satisfiesStateConstraints_def {X J : Type*} (h : J → X → ℝ) (x : X) :
    SatisfiesStateConstraints h x = (∀ j, h j x ≤ 0) := rfl

@[simp, grind =]
theorem satisfiesStateConstraints_iff {X J : Type*} {h : J → X → ℝ} {x : X} :
    SatisfiesStateConstraints h x ↔ ∀ j, h j x ≤ 0 := Iff.rfl

/-- Combined pointwise full-order input and state constraints $u \in \mathcal{U}$ and
$h_j(x) \le 0$ for all $j \in J$. -/
def SatisfiesFOMConstraints {X U J : Type*} (USet : Set U) (h : J → X → ℝ) (x : X) (u : U) : Prop :=
  u ∈ USet ∧ ∀ j, h j x ≤ 0

/-- Definitional unfolding of `SatisfiesFOMConstraints`. -/
theorem satisfiesFOMConstraints_def {X U J : Type*} (USet : Set U) (h : J → X → ℝ) (x : X) (u : U) :
    SatisfiesFOMConstraints USet h x u = (u ∈ USet ∧ ∀ j, h j x ≤ 0) := rfl

@[simp, grind =]
theorem satisfiesFOMConstraints_iff {X U J : Type*} {USet : Set U} {h : J → X → ℝ}
    {x : X} {u : U} :
    SatisfiesFOMConstraints USet h x u ↔ u ∈ USet ∧ ∀ j, h j x ≤ 0 := Iff.rfl

/-- Equivalence of `SatisfiesFOMConstraints` with the conjunction of `SatisfiesInputConstraint`
and `SatisfiesStateConstraints`. -/
theorem satisfiesFOMConstraints_iff_input_and_state {X U J : Type*}
    (USet : Set U) (h : J → X → ℝ) (x : X) (u : U) :
    SatisfiesFOMConstraints USet h x u ↔
      SatisfiesInputConstraint USet u ∧ SatisfiesStateConstraints h x := Iff.rfl

/-- A trajectory $z : \mathbb{R} \to Z$ satisfies the reduced-order model (ROM) $\dot{z} = R(z, u)$
on $[t_0, t_1]$ if $z$ is continuous on $[t_0, t_1]$ and has right-hand derivative
$R(z(t), u(t))$ at every $t \in [t_0, t_1)$. -/
def IsROMTrajectory {Z U : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (R : Z → U → Z) (u : ℝ → U) (t₀ t₁ : ℝ) (z : ℝ → Z) : Prop :=
  ContinuousOn z (Icc t₀ t₁) ∧
    ∀ t ∈ Ico t₀ t₁, HasDerivWithinAt z (R (z t) (u t)) (Ici t) t

/-- Definitional unfolding of `IsROMTrajectory`. -/
theorem isROMTrajectory_def {Z U : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (R : Z → U → Z) (u : ℝ → U) (t₀ t₁ : ℝ) (z : ℝ → Z) :
    IsROMTrajectory R u t₀ t₁ z =
      (ContinuousOn z (Icc t₀ t₁) ∧
        ∀ t ∈ Ico t₀ t₁, HasDerivWithinAt z (R (z t) (u t)) (Ici t) t) := rfl

@[simp, grind =]
theorem isROMTrajectory_iff {Z U : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {R : Z → U → Z} {u : ℝ → U} {t₀ t₁ : ℝ} {z : ℝ → Z} :
    IsROMTrajectory R u t₀ t₁ z ↔
      ContinuousOn z (Icc t₀ t₁) ∧
        ∀ t ∈ Ico t₀ t₁, HasDerivWithinAt z (R (z t) (u t)) (Ici t) t := Iff.rfl

/-- Continuity of a ROM trajectory on $[t_0, t_1]$. -/
theorem IsROMTrajectory.continuousOn {Z U : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {R : Z → U → Z} {u : ℝ → U} {t₀ t₁ : ℝ} {z : ℝ → Z}
    (hz : IsROMTrajectory R u t₀ t₁ z) : ContinuousOn z (Icc t₀ t₁) :=
  hz.1

/-- Right-hand derivative of a ROM trajectory at $t \in [t_0, t_1)$. -/
theorem IsROMTrajectory.hasDerivWithinAt {Z U : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {R : Z → U → Z} {u : ℝ → U} {t₀ t₁ : ℝ} {z : ℝ → Z}
    (hz : IsROMTrajectory R u t₀ t₁ z) {t : ℝ} (ht : t ∈ Ico t₀ t₁) :
    HasDerivWithinAt z (R (z t) (u t)) (Ici t) t :=
  hz.2 t ht

/-- Construction of an `IsROMTrajectory` from two-sided derivatives `HasDerivAt` on $[t_0, t_1)$. -/
theorem IsROMTrajectory.of_hasDerivAt {Z U : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {R : Z → U → Z} {u : ℝ → U} {t₀ t₁ : ℝ} {z : ℝ → Z}
    (hcont : ContinuousOn z (Icc t₀ t₁))
    (hderiv : ∀ t ∈ Ico t₀ t₁, HasDerivAt z (R (z t) (u t)) t) :
    IsROMTrajectory R u t₀ t₁ z :=
  ⟨hcont, fun t ht ↦ (hderiv t ht).hasDerivWithinAt⟩

/-- Restriction of an `IsROMTrajectory` from $[t_0, t_1]$ to a subinterval $[s_0, s_1]$. -/
theorem IsROMTrajectory.mono {Z U : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {R : Z → U → Z} {u : ℝ → U} {t₀ t₁ s₀ s₁ : ℝ} {z : ℝ → Z}
    (hz : IsROMTrajectory R u t₀ t₁ z) (hs₀ : t₀ ≤ s₀) (hs₁ : s₁ ≤ t₁) :
    IsROMTrajectory R u s₀ s₁ z :=
  ⟨hz.continuousOn.mono (Icc_subset_Icc hs₀ hs₁),
    fun _ ht ↦ hz.hasDerivWithinAt (Ico_subset_Ico hs₀ hs₁ ht)⟩

/-- Reconstructed full state $\widehat{x} = \Phi(z)$ from a reduced state $z \in Z$ under the
lifting $\Phi : Z \to X$. -/
def reconstructedState {Z X : Type*} (Φ : Z → X) (z : Z) : X :=
  Φ z

/-- Definitional unfolding of `reconstructedState`. -/
theorem reconstructedState_def {Z X : Type*} (Φ : Z → X) (z : Z) :
    reconstructedState Φ z = Φ z := rfl

@[simp, grind =]
theorem reconstructedState_apply {Z X : Type*} (Φ : Z → X) (z : Z) :
    reconstructedState Φ z = Φ z := rfl

/-- The **approximation manifold** $\Phi(Z) \subseteq X$ consisting of all full states representable
by the lifting $\Phi : Z \to X$. -/
def approxManifold {Z X : Type*} (Φ : Z → X) : Set X :=
  range Φ

/-- Definitional unfolding of `approxManifold`. -/
theorem approxManifold_def {Z X : Type*} (Φ : Z → X) :
    approxManifold Φ = range Φ := rfl

@[simp, grind =]
theorem mem_approxManifold_iff {Z X : Type*} {Φ : Z → X} {x : X} :
    x ∈ approxManifold Φ ↔ ∃ z, Φ z = x := Iff.rfl

/-- Every reconstructed state $\widehat{x} = \Phi(z)$ lies in the approximation manifold
$\Phi(Z)$. -/
theorem reconstructedState_mem_approxManifold {Z X : Type*} (Φ : Z → X) (z : Z) :
    reconstructedState Φ z ∈ approxManifold Φ :=
  ⟨z, rfl⟩

/-! ### 2. Left-Inverse Projection, Linear Liftings, and Weighted-Norm Transformations -/

/-- The projection operator $P : X \to Z$ is a left inverse of the lifting $\Phi : Z \to X$
($P(\Phi(z)) = z$ for all $z \in Z$). -/
def IsLeftInverseLifting {X Z : Type*} (P : X → Z) (Φ : Z → X) : Prop :=
  ∀ z, P (Φ z) = z

/-- Definitional unfolding of `IsLeftInverseLifting`. -/
theorem isLeftInverseLifting_def {X Z : Type*} (P : X → Z) (Φ : Z → X) :
    IsLeftInverseLifting P Φ = (∀ z, P (Φ z) = z) := rfl

@[simp, grind =]
theorem isLeftInverseLifting_iff {X Z : Type*} {P : X → Z} {Φ : Z → X} :
    IsLeftInverseLifting P Φ ↔ ∀ z, P (Φ z) = z := Iff.rfl

/-- Pointwise evaluation $P(\Phi(z)) = z$ of a left-inverse lifting pair. -/
theorem IsLeftInverseLifting.apply {X Z : Type*} {P : X → Z} {Φ : Z → X}
    (hPΦ : IsLeftInverseLifting P Φ) (z : Z) : P (Φ z) = z :=
  hPΦ z

/-- Viewing `IsLeftInverseLifting P Φ` as `Function.LeftInverse P Φ`. -/
theorem IsLeftInverseLifting.leftInverse {X Z : Type*} {P : X → Z} {Φ : Z → X}
    (hPΦ : IsLeftInverseLifting P Φ) : Function.LeftInverse P Φ :=
  hPΦ

/-- Any lifting $\Phi : Z \to X$ admitting a left-inverse projection $P : X \to Z$ is injective. -/
theorem IsLeftInverseLifting.injective_lifting {X Z : Type*} {P : X → Z} {Φ : Z → X}
    (hPΦ : IsLeftInverseLifting P Φ) : Function.Injective Φ :=
  Function.LeftInverse.injective hPΦ

/-- Any projection $P : X \to Z$ that is a left inverse to a lifting $\Phi : Z \to X$ is
surjective. -/
theorem IsLeftInverseLifting.surjective_proj {X Z : Type*} {P : X → Z} {Φ : Z → X}
    (hPΦ : IsLeftInverseLifting P Φ) : Function.Surjective P :=
  Function.LeftInverse.surjective hPΦ

/-- Nonlinear projection $\Phi \circ P : X \to X$ onto the approximation manifold $\Phi(Z)$. -/
def manifoldProj {X Z : Type*} (P : X → Z) (Φ : Z → X) (x : X) : X :=
  Φ (P x)

/-- Definitional unfolding of `manifoldProj`. -/
theorem manifoldProj_def {X Z : Type*} (P : X → Z) (Φ : Z → X) (x : X) :
    manifoldProj P Φ x = Φ (P x) := rfl

@[simp, grind =]
theorem manifoldProj_apply {X Z : Type*} (P : X → Z) (Φ : Z → X) (x : X) :
    manifoldProj P Φ x = Φ (P x) := rfl

/-- Under $P \circ \Phi = \mathrm{id}_Z$, projecting `manifoldProj P Φ x` by $P$ recovers $P x$. -/
theorem IsLeftInverseLifting.proj_manifoldProj {X Z : Type*} {P : X → Z} {Φ : Z → X}
    (hPΦ : IsLeftInverseLifting P Φ) (x : X) :
    P (manifoldProj P Φ x) = P x :=
  hPΦ (P x)

/-- Under $P \circ \Phi = \mathrm{id}_Z$, the nonlinear manifold projection $\Phi \circ P$ is
idempotent. -/
theorem IsLeftInverseLifting.manifoldProj_idem {X Z : Type*} {P : X → Z} {Φ : Z → X}
    (hPΦ : IsLeftInverseLifting P Φ) (x : X) :
    manifoldProj P Φ (manifoldProj P Φ x) = manifoldProj P Φ x :=
  congrArg Φ (hPΦ (P x))

/-- Under $P \circ \Phi = \mathrm{id}_Z$, $\Phi(P x) = x$ holds for every point $x$ on the
approximation manifold $\Phi(Z)$. -/
theorem IsLeftInverseLifting.manifoldProj_eq_self_of_mem_approxManifold
    {X Z : Type*} {P : X → Z} {Φ : Z → X} (hPΦ : IsLeftInverseLifting P Φ)
    {x : X} (hx : x ∈ approxManifold Φ) :
    manifoldProj P Φ x = x := by
  rcases hx with ⟨z, rfl⟩
  exact congrArg Φ (hPΦ z)

/-- Under $P \circ \Phi = \mathrm{id}_Z$, a state $x \in X$ belongs to the approximation manifold
$\Phi(Z)$ if and only if $\Phi(P x) = x$. -/
theorem IsLeftInverseLifting.mem_approxManifold_iff_manifoldProj_eq_self
    {X Z : Type*} {P : X → Z} {Φ : Z → X} (hPΦ : IsLeftInverseLifting P Φ) (x : X) :
    x ∈ approxManifold Φ ↔ manifoldProj P Φ x = x :=
  ⟨hPΦ.manifoldProj_eq_self_of_mem_approxManifold, fun h ↦ ⟨P x, h⟩⟩

/-- Linear Petrov--Galerkin / POD--Galerkin left-inverse constructor: if linear maps
$P : X \to_R Z$ and $V : Z \to_R X$ satisfy $P \circ V = \mathrm{id}_Z$, then
`IsLeftInverseLifting P V` holds. -/
theorem isLeftInverseLifting_of_comp_eq_id {R X Z : Type*} [Semiring R]
    [AddCommMonoid X] [Module R X] [AddCommMonoid Z] [Module R Z]
    {P : X →ₗ[R] Z} {V : Z →ₗ[R] X} (hPV : P.comp V = LinearMap.id) :
    IsLeftInverseLifting P V :=
  fun z ↦ by simpa using LinearMap.congr_fun hPV z

/-- Continuous linear Petrov--Galerkin / POD--Galerkin left-inverse constructor: if continuous
linear maps $P : X \toL[R] Z$ and $V : Z \toL[R] X$ satisfy $P \circ V = \mathrm{id}_Z$, then
`IsLeftInverseLifting P V` holds. -/
theorem isLeftInverseLifting_of_clm_comp_eq_id {R X Z : Type*} [Semiring R]
    [TopologicalSpace X] [AddCommMonoid X] [Module R X]
    [TopologicalSpace Z] [AddCommMonoid Z] [Module R Z]
    {P : X →L[R] Z} {V : Z →L[R] X} (hPV : P.comp V = ContinuousLinearMap.id R Z) :
    IsLeftInverseLifting P V :=
  fun z ↦ by simpa using DFunLike.congr_fun hPV z

/-- Coordinate-transformed lifting $\widetilde{\Phi}(z') := T_X(\Phi(T_Z^{-1}(z')))$ under linear
changes of coordinates $T_X : X \simeq_L X'$ and $T_Z : Z \simeq_L Z'$. -/
def transformedLifting {X X' Z Z' : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Z'] [NormedSpace ℝ Z']
    (TX : X ≃L[ℝ] X') (TZ : Z ≃L[ℝ] Z') (Φ : Z → X) : Z' → X' :=
  fun z' ↦ TX (Φ (TZ.symm z'))

/-- Definitional unfolding of `transformedLifting`. -/
theorem transformedLifting_def {X X' Z Z' : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Z'] [NormedSpace ℝ Z']
    (TX : X ≃L[ℝ] X') (TZ : Z ≃L[ℝ] Z') (Φ : Z → X) (z' : Z') :
    transformedLifting TX TZ Φ z' = TX (Φ (TZ.symm z')) := rfl

@[simp, grind =]
theorem transformedLifting_apply {X X' Z Z' : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Z'] [NormedSpace ℝ Z']
    (TX : X ≃L[ℝ] X') (TZ : Z ≃L[ℝ] Z') (Φ : Z → X) (z' : Z') :
    transformedLifting TX TZ Φ z' = TX (Φ (TZ.symm z')) := rfl

/-- Coordinate-transformed continuous linear projection
$\widetilde{P} := T_Z \circ P \circ T_X^{-1}$ under linear changes of coordinates
$T_X : X \simeq_L X'$ and $T_Z : Z \simeq_L Z'$. -/
def transformedProj {X X' Z Z' : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Z'] [NormedSpace ℝ Z']
    (TX : X ≃L[ℝ] X') (TZ : Z ≃L[ℝ] Z') (P : X →L[ℝ] Z) : X' →L[ℝ] Z' :=
  (TZ.toContinuousLinearMap.comp P).comp TX.symm.toContinuousLinearMap

/-- Definitional unfolding of `transformedProj`. -/
theorem transformedProj_def {X X' Z Z' : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Z'] [NormedSpace ℝ Z']
    (TX : X ≃L[ℝ] X') (TZ : Z ≃L[ℝ] Z') (P : X →L[ℝ] Z) :
    transformedProj TX TZ P =
      (TZ.toContinuousLinearMap.comp P).comp TX.symm.toContinuousLinearMap := rfl

@[simp, grind =]
theorem transformedProj_apply {X X' Z Z' : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Z'] [NormedSpace ℝ Z']
    (TX : X ≃L[ℝ] X') (TZ : Z ≃L[ℝ] Z') (P : X →L[ℝ] Z) (x' : X') :
    transformedProj TX TZ P x' = TZ (P (TX.symm x')) := rfl

/-- Invariance of the left-inverse lifting condition $P(\Phi(z)) = z$ under arbitrary continuous
linear coordinate equivalences $T_X : X \simeq_L X'$ and $T_Z : Z \simeq_L Z'$. -/
theorem IsLeftInverseLifting.transformed {X X' Z Z' : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Z'] [NormedSpace ℝ Z']
    (TX : X ≃L[ℝ] X') (TZ : Z ≃L[ℝ] Z') {P : X →L[ℝ] Z} {Φ : Z → X}
    (hPΦ : IsLeftInverseLifting P Φ) :
    IsLeftInverseLifting (transformedProj TX TZ P) (transformedLifting TX TZ Φ) :=
  fun z' ↦ by simp [hPΦ (TZ.symm z')]

/-- Lifting $\Phi : \mathbb{R}^{n_Z} \to \mathbb{R}^{n_X}$ transported to the positive-definite
weighted Euclidean spaces `Matrix.WeightedEuclidean ΘZ → Matrix.WeightedEuclidean ΘX` via
`Matrix.weightedEuclideanEquivLp`. -/
noncomputable def weightedTransformedLifting {nX nZ : Type*} [Fintype nX] [Fintype nZ]
    (ΘX : Matrix nX nX ℝ) [Fact ΘX.PosDef] (ΘZ : Matrix nZ nZ ℝ) [Fact ΘZ.PosDef]
    (Φ : EuclideanSpace ℝ nZ → EuclideanSpace ℝ nX) :
    Matrix.WeightedEuclidean ΘZ → Matrix.WeightedEuclidean ΘX :=
  transformedLifting (Matrix.weightedEuclideanEquivLp ΘX) (Matrix.weightedEuclideanEquivLp ΘZ) Φ

/-- Definitional unfolding of `weightedTransformedLifting`. -/
theorem weightedTransformedLifting_def {nX nZ : Type*} [Fintype nX] [Fintype nZ]
    (ΘX : Matrix nX nX ℝ) [Fact ΘX.PosDef] (ΘZ : Matrix nZ nZ ℝ) [Fact ΘZ.PosDef]
    (Φ : EuclideanSpace ℝ nZ → EuclideanSpace ℝ nX) :
    weightedTransformedLifting ΘX ΘZ Φ =
      transformedLifting (Matrix.weightedEuclideanEquivLp ΘX)
        (Matrix.weightedEuclideanEquivLp ΘZ) Φ := rfl

@[simp, grind =]
theorem weightedTransformedLifting_apply {nX nZ : Type*} [Fintype nX] [Fintype nZ]
    (ΘX : Matrix nX nX ℝ) [Fact ΘX.PosDef] (ΘZ : Matrix nZ nZ ℝ) [Fact ΘZ.PosDef]
    (Φ : EuclideanSpace ℝ nZ → EuclideanSpace ℝ nX) (z' : Matrix.WeightedEuclidean ΘZ) :
    weightedTransformedLifting ΘX ΘZ Φ z' =
      Matrix.weightedEuclideanEquivLp ΘX (Φ ((Matrix.weightedEuclideanEquivLp ΘZ).symm z')) := rfl

/-- Projection $P : \mathbb{R}^{n_X} \toL[\mathbb{R}] \mathbb{R}^{n_Z}$ transported to the
positive-definite weighted Euclidean spaces
`Matrix.WeightedEuclidean ΘX →L[ℝ] Matrix.WeightedEuclidean ΘZ` via
`Matrix.weightedEuclideanEquivLp`. -/
noncomputable def weightedTransformedProj {nX nZ : Type*} [Fintype nX] [Fintype nZ]
    (ΘX : Matrix nX nX ℝ) [Fact ΘX.PosDef] (ΘZ : Matrix nZ nZ ℝ) [Fact ΘZ.PosDef]
    (P : EuclideanSpace ℝ nX →L[ℝ] EuclideanSpace ℝ nZ) :
    Matrix.WeightedEuclidean ΘX →L[ℝ] Matrix.WeightedEuclidean ΘZ :=
  transformedProj (Matrix.weightedEuclideanEquivLp ΘX) (Matrix.weightedEuclideanEquivLp ΘZ) P

/-- Definitional unfolding of `weightedTransformedProj`. -/
theorem weightedTransformedProj_def {nX nZ : Type*} [Fintype nX] [Fintype nZ]
    (ΘX : Matrix nX nX ℝ) [Fact ΘX.PosDef] (ΘZ : Matrix nZ nZ ℝ) [Fact ΘZ.PosDef]
    (P : EuclideanSpace ℝ nX →L[ℝ] EuclideanSpace ℝ nZ) :
    weightedTransformedProj ΘX ΘZ P =
      transformedProj (Matrix.weightedEuclideanEquivLp ΘX)
        (Matrix.weightedEuclideanEquivLp ΘZ) P := rfl

@[simp, grind =]
theorem weightedTransformedProj_apply {nX nZ : Type*} [Fintype nX] [Fintype nZ]
    (ΘX : Matrix nX nX ℝ) [Fact ΘX.PosDef] (ΘZ : Matrix nZ nZ ℝ) [Fact ΘZ.PosDef]
    (P : EuclideanSpace ℝ nX →L[ℝ] EuclideanSpace ℝ nZ) (x' : Matrix.WeightedEuclidean ΘX) :
    weightedTransformedProj ΘX ΘZ P x' =
      Matrix.weightedEuclideanEquivLp ΘZ (P ((Matrix.weightedEuclideanEquivLp ΘX).symm x')) := rfl

/-- A left-inverse lifting pair $(P, \Phi)$ on standard Euclidean spaces remains a left-inverse
lifting pair when transported to positive-definite weighted Euclidean spaces
`Matrix.WeightedEuclidean ΘX` and `Matrix.WeightedEuclidean ΘZ`. -/
theorem IsLeftInverseLifting.weightedEuclidean {nX nZ : Type*} [Fintype nX] [Fintype nZ]
    (ΘX : Matrix nX nX ℝ) [Fact ΘX.PosDef] (ΘZ : Matrix nZ nZ ℝ) [Fact ΘZ.PosDef]
    {P : EuclideanSpace ℝ nX →L[ℝ] EuclideanSpace ℝ nZ}
    {Φ : EuclideanSpace ℝ nZ → EuclideanSpace ℝ nX}
    (hPΦ : IsLeftInverseLifting P Φ) :
    IsLeftInverseLifting
      (weightedTransformedProj ΘX ΘZ P) (weightedTransformedLifting ΘX ΘZ Φ) :=
  hPΦ.transformed (Matrix.weightedEuclideanEquivLp ΘX) (Matrix.weightedEuclideanEquivLp ΘZ)

/-- Full-order vector field transported along a continuous linear coordinate equivalence
$T_X : X \simeq_L X'$: $\widetilde{F}(x', u) := T_X(F(T_X^{-1}(x'), u))$. -/
def transformedFOM {X X' U : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup X'] [Module ℝ X'] [TopologicalSpace X']
    (TX : X ≃L[ℝ] X') (F : X → U → X) (x' : X') (u : U) : X' :=
  TX (F (TX.symm x') u)

/-- Definitional unfolding of `transformedFOM`. -/
theorem transformedFOM_def {X X' U : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup X'] [Module ℝ X'] [TopologicalSpace X']
    (TX : X ≃L[ℝ] X') (F : X → U → X) (x' : X') (u : U) :
    transformedFOM TX F x' u = TX (F (TX.symm x') u) := rfl

@[simp, grind =]
theorem transformedFOM_apply {X X' U : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup X'] [Module ℝ X'] [TopologicalSpace X']
    (TX : X ≃L[ℝ] X') (F : X → U → X) (x' : X') (u : U) :
    transformedFOM TX F x' u = TX (F (TX.symm x') u) := rfl

/-- Reduced-order vector field transported along a continuous linear coordinate equivalence
$T_Z : Z \simeq_L Z'$: $\widetilde{R}(z', u) := T_Z(R(T_Z^{-1}(z'), u))$. -/
def transformedROM {Z Z' U : Type*} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    [AddCommGroup Z'] [Module ℝ Z'] [TopologicalSpace Z']
    (TZ : Z ≃L[ℝ] Z') (R : Z → U → Z) (z' : Z') (u : U) : Z' :=
  TZ (R (TZ.symm z') u)

/-- Definitional unfolding of `transformedROM`. -/
theorem transformedROM_def {Z Z' U : Type*} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    [AddCommGroup Z'] [Module ℝ Z'] [TopologicalSpace Z']
    (TZ : Z ≃L[ℝ] Z') (R : Z → U → Z) (z' : Z') (u : U) :
    transformedROM TZ R z' u = TZ (R (TZ.symm z') u) := rfl

@[simp, grind =]
theorem transformedROM_apply {Z Z' U : Type*} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    [AddCommGroup Z'] [Module ℝ Z'] [TopologicalSpace Z']
    (TZ : Z ≃L[ℝ] Z') (R : Z → U → Z) (z' : Z') (u : U) :
    transformedROM TZ R z' u = TZ (R (TZ.symm z') u) := rfl

/-- Transport of an FOM trajectory under a continuous linear coordinate equivalence
$T_X : X \simeq_L X'$ with respect to any transformed disturbance bound `dBar'` satisfying
$\|T_X(d(t))\| \le \bar{d}'$ on $[t_0, t_1]$. -/
theorem IsFOMTrajectory.transformed_of_bound {X X' U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
    (TX : X ≃L[ℝ] X') {F : X → U → X} {u : ℝ → U} {d : ℝ → X} {dBar dBar' t₀ t₁ : ℝ}
    {x : ℝ → X} (hx : IsFOMTrajectory F u d dBar t₀ t₁ x)
    (hd' : ∀ t ∈ Icc t₀ t₁, ‖TX (d t)‖ ≤ dBar') :
    IsFOMTrajectory (transformedFOM TX F) u (fun t ↦ TX (d t)) dBar' t₀ t₁
      (fun t ↦ TX (x t)) := by
  refine ⟨TX.continuous.comp_continuousOn hx.continuousOn, fun t ht ↦ ?_, hd'⟩
  have hderiv := (TX : X →L[ℝ] X').hasFDerivAt.comp_hasDerivWithinAt t (hx.hasDerivWithinAt ht)
  simpa [Function.comp_def, transformedFOM_apply, map_add] using hderiv

/-- Transport of an FOM trajectory under a continuous linear coordinate equivalence
$T_X : X \simeq_L X'$, scaling the disturbance bound by `‖(TX : X →L[ℝ] X')‖`. -/
theorem IsFOMTrajectory.transformed {X X' U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
    (TX : X ≃L[ℝ] X') {F : X → U → X} {u : ℝ → U} {d : ℝ → X} {dBar t₀ t₁ : ℝ} {x : ℝ → X}
    (hx : IsFOMTrajectory F u d dBar t₀ t₁ x) :
    IsFOMTrajectory (transformedFOM TX F) u (fun t ↦ TX (d t))
      (‖(TX : X →L[ℝ] X')‖ * dBar) t₀ t₁ (fun t ↦ TX (x t)) :=
  hx.transformed_of_bound TX fun t ht ↦
    ((TX : X →L[ℝ] X').le_opNorm (d t)).trans
      (mul_le_mul_of_nonneg_left (hx.norm_disturbance_le ht) (norm_nonneg _))

/-- Transport of a ROM trajectory under a continuous linear coordinate equivalence
$T_Z : Z \simeq_L Z'$. -/
theorem IsROMTrajectory.transformed {Z Z' U : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Z'] [NormedSpace ℝ Z']
    (TZ : Z ≃L[ℝ] Z') {R : Z → U → Z} {u : ℝ → U} {t₀ t₁ : ℝ} {z : ℝ → Z}
    (hz : IsROMTrajectory R u t₀ t₁ z) :
    IsROMTrajectory (transformedROM TZ R) u t₀ t₁ (fun t ↦ TZ (z t)) := by
  refine ⟨TZ.continuous.comp_continuousOn hz.continuousOn, fun t ht ↦ ?_⟩
  have hderiv := (TZ : Z →L[ℝ] Z').hasFDerivAt.comp_hasDerivWithinAt t (hz.hasDerivWithinAt ht)
  simpa [Function.comp_def, transformedROM_apply] using hderiv

end ProblemFormulation

end Papers.arxiv_2610_19250
