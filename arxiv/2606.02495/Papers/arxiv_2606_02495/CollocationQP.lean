module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Ward, Nicos Georgiou, Peter Giesl,
   "Construction of Lyapunov Functions for Switched Systems using Meshfree Collocation",
   arXiv:2606.02495, https://arxiv.org/abs/2606.02495, DOI:
   https://doi.org/10.1016/j.ifacol.2025.11.009. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2606_02495.SwitchedStability

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Meshfree RKHS Collocation and Quadratic Programming for Switched Lyapunov Functions

Formalizes Sections 3.2, 3.3, 3.4, and 3.5, together with Steps 1–6 of Algorithm 1, of
Jay Ward, Nicos Georgiou, and Peter Giesl, *"Construction of Lyapunov Functions for Switched
Systems using Meshfree Collocation"* (`arXiv:2606.02495`):

1. **Reproducing Kernel Hilbert Spaces (`IsPaperRKHS`, `isPaperRKHS_of_rkhs`)**: bridges
   Mathlib's `RKHS ℝ H Ω ℝ` with continuous kernel to the paper's Definition 3.2 and links
   strict positive definiteness of the reproducing kernel to `Matrix.IsStrictlyPosDefKernel`.
2. **Orbital derivatives and collocation functionals (`orbitalDeriv`, `rieszRep`)**: models
   $D_{p_i^\theta} V(x) = \nabla V(x) \cdot f_{p_i^\theta}(x)$ and represents point-collocation
   functionals $\lambda_i^{\ell,\theta} \in H^*$ via Riesz representers in $H$.
3. **Minimum-norm RKHS problem (`IsRKHSFeasible`, `IsRKHSMinNormSol`, `rkhsMinNormSol_unique`)**:
   proves unconditional uniqueness of the norm-minimal RKHS solution via the parallelogram law.
4. **Local vector-field basis selection (`basisCoeff`, `Qtilde`, `Q`)**: constructs the local
   linear-dependence matrix $Q = \binom{I}{\widetilde{Q}}$ from active vector-field bases at
   each collocation point.
5. **Gram matrix $A$, QP uniqueness (`lemUnibTAb`), main theorem (`lemMain`), and Algorithm 1
   (`algMainLyap`, `algMain_sound`)**: proves unique solvability of the finite-dimensional
   quadratic program $\min \beta^T A \beta$ subject to $Q A \beta \le b$ and proves that the
   reconstructed function $v^*$ is the unique minimum-norm solution in $H$.

## Main declarations

- `IsPaperRKHS`, `isPaperRKHS_of_rkhs`, `isStrictlyPosDefKernel_on_iff`: Definition 3.2 and
  positive-definite kernel equivalence.
- `orbitalDeriv`, `rieszRep`, `rieszRep_apply`, `inner_rieszRep`: orbital derivative and Riesz
  representation of collocation functionals.
- `IsRKHSFeasible`, `IsRKHSMinNormSol`, `rkhsMinNormSol_unique`: minimum-norm RKHS problem and
  its uniqueness.
- `BasisIdx`, `DepIdx`, `basisCoeff`, `lamLoc_eq_sum_basisLam`, `Qtilde`, `Q`: local basis
  reduction and block-diagonal dependency matrix.
- `basisRepresenter`, `gramMatrixA`, `gramMatrixA_posDef`, `reconstructLyap`,
  `norm_reconstructLyap_sq`, `isRKHSFeasible_reconstructLyap_iff`: Gram matrix and equivalence of
  RKHS feasibility on spanned candidates with $Q A \beta \le b$.
- `IsQPFeasible`, `IsQPSolution`, `lemUnibTAb`, `lemMain`, `algMainLyap`, `algMain_sound`:
  Lemma 3.3, Theorem 3.4, and Algorithm 1 Steps 1–6.

## Source correspondence

- `main.tex` (`arXiv:2606.02495`, lines 225–241 and 438–647):
  - Algorithm 1 (`\label{algMain}`, Steps 1–6): `nonzeroCollocPts`, `algMainBeta`,
    `algMainLyap`, `algMain_sound`.
  - Section 3.2, Definition 3.2: `IsPaperRKHS`,
    `isPaperRKHS_of_rkhs`, `isStrictlyPosDefKernel_on_iff`.
  - Section 3.3, Equations `\eqref{eqnDpitt}`–`\eqref{eqnMinProbv}`:
    `orbitalDeriv`, `rieszRep`, `IsRKHSFeasible`, `IsRKHSMinNormSol`, `rkhsMinNormSol_unique`.
  - Section 3.4, Equations `\eqref{eqnPltt}`–`\eqref{eqnQdiag}`:
    `BasisIdx`, `DepIdx`, `basisCoeff`, `lamLoc_eq_sum_basisLam`, `Qtilde`, `Q`.
  - Section 3.5, Equations `\eqref{eqnLyapv}`–`\eqref{eqnAelem}`,
    Lemma 3.3, Theorem 3.4: `gramMatrixA`,
    `reconstructLyap`, `lemUnibTAb`, `lemMain`.

## Formalization Notes

None in these sections (see `README.md#formalization-notes` for Section 4 quadrant notation).
-/

public section

open ContinuousLinearMap Filter InnerProductSpace Matrix Set Topology

namespace Papers.arxiv_2606_02495

/-! ### 1. Reproducing Kernel Hilbert Spaces (Definition 3.2) -/

section RKHSDefinition

/-- **Definition 3.2**: A Hilbert space `H` of real-valued functions on
`Ω ⊆ E` is a reproducing kernel Hilbert space with reproducing kernel `Φ : E → E → ℝ` if every
`f : H` is continuous on `Ω`, `Φ(·, x) ∈ H` for every `x ∈ Ω`, and `g(x) = ⟪g, Φ(·, x)⟫_ℝ` for
all `g : H` and `x ∈ Ω`. -/
def IsPaperRKHS {E : Type*} [TopologicalSpace E] (Ω : Set E) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FunLike H Ω ℝ] (Φ : E → E → ℝ) : Prop :=
  (∀ f : H, Continuous (f : Ω → ℝ)) ∧
    ∀ (x : E) (hx : x ∈ Ω), ∃ k_x : H,
      (∀ (y : E) (hy : y ∈ Ω), k_x ⟨y, hy⟩ = Φ y x) ∧ ∀ g : H, g ⟨x, hx⟩ = ⟪g, k_x⟫_ℝ

theorem isPaperRKHS_def {E : Type*} [TopologicalSpace E] (Ω : Set E) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FunLike H Ω ℝ] (Φ : E → E → ℝ) :
    IsPaperRKHS Ω H Φ =
      ((∀ f : H, Continuous (f : Ω → ℝ)) ∧
        ∀ (x : E) (hx : x ∈ Ω), ∃ k_x : H,
          (∀ (y : E) (hy : y ∈ Ω), k_x ⟨y, hy⟩ = Φ y x) ∧ ∀ g : H, g ⟨x, hx⟩ = ⟪g, k_x⟫_ℝ) := by
  rfl

@[simp]
theorem isPaperRKHS_iff {E : Type*} [TopologicalSpace E] {Ω : Set E} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FunLike H Ω ℝ] {Φ : E → E → ℝ} :
    IsPaperRKHS Ω H Φ ↔
      (∀ f : H, Continuous (f : Ω → ℝ)) ∧
        ∀ (x : E) (hx : x ∈ Ω), ∃ k_x : H,
          (∀ (y : E) (hy : y ∈ Ω), k_x ⟨y, hy⟩ = Φ y x) ∧ ∀ g : H, g ⟨x, hx⟩ = ⟪g, k_x⟫_ℝ := by
  rfl

/-- Any complete `RKHS ℝ H Ω ℝ` whose operator kernel is jointly continuous satisfies
Definition 3.2 (`IsPaperRKHS`) with `Φ x y = RKHS.kernel H ⟨x, hx⟩ ⟨y, hy⟩ 1`. -/
theorem isPaperRKHS_of_rkhs {E : Type*} [TopologicalSpace E] {Ω : Set E} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]
    {Φ : E → E → ℝ} (hcont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (hΦ : ∀ x y : Ω, Φ x.1 y.1 = RKHS.kernel H x y 1) :
    IsPaperRKHS Ω H Φ := by
  refine ⟨RKHS.continuous_of_continuous_kernel hcont, fun x hx ↦ ?_⟩
  refine ⟨RKHS.kerFun H ⟨x, hx⟩ 1, fun y hy ↦ ?_, fun g ↦ ?_⟩
  · rw [RKHS.kerFun_apply, hΦ ⟨y, hy⟩ ⟨x, hx⟩]
  · simp

/-- Positive definiteness of a reproducing kernel `Φ` on `Ω` (Definition 3.2, line 451): for every
`N` and every injective family `x : Fin N → Ω`, the collocation matrix `(Φ(x_i, x_j))` is
`Matrix.PosDef`. -/
theorem isStrictlyPosDefKernel_on_iff {E : Type*} (Ω : Set E) (Φ : E → E → ℝ) :
    Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ Φ a.1 b.1) ↔
      ∀ (N : ℕ) (x : Fin N → Ω), Function.Injective x →
        (Matrix.of fun i j ↦ Φ (x i).1 (x j).1).PosDef :=
  Matrix.isStrictlyPosDefKernel_iff_forall_posDef

/-- Specialization of `isStrictlyPosDefKernel_on_iff` to `RKHS.collocationMatrix H x`. -/
theorem isStrictlyPosDefKernel_rkhs_iff {Ω : Type*} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ] :
    Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ RKHS.kernel H a b 1) ↔
      ∀ (N : ℕ) (x : Fin N → Ω), Function.Injective x → (RKHS.collocationMatrix H x).PosDef := by
  simp only [RKHS.collocationMatrix_def]
  exact Matrix.isStrictlyPosDefKernel_iff_forall_posDef

end RKHSDefinition

/-! ### 2. Orbital Derivative, Collocation Functionals, and Minimum-Norm Problem -/

section OrbitalAndMinNorm

variable {d : ℕ}

/-- Orbital derivative `D_f V(x) := ∇V(x) · f(x) = fderiv ℝ V x (f x)` (`\eqref{eqnDpitt}`). -/
noncomputable def orbitalDeriv (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ V x (f x)

theorem orbitalDeriv_def (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    orbitalDeriv V f x = fderiv ℝ V x (f x) := by
  rfl

@[simp]
theorem orbitalDeriv_apply (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    orbitalDeriv V f x = fderiv ℝ V x (f x) := by
  rfl

theorem orbitalDeriv_add {V W : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x) :
    orbitalDeriv (V + W) f x = orbitalDeriv V f x + orbitalDeriv W f x := by
  simp [orbitalDeriv, fderiv_add hV hW]

theorem orbitalDeriv_smul (c : ℝ) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hV : DifferentiableAt ℝ V x) :
    orbitalDeriv (c • V) f x = c * orbitalDeriv V f x := by
  simp [orbitalDeriv, fderiv_const_smul hV]

/-- Riesz representer in a real Hilbert space `H` of a continuous linear functional `φ : H →L[ℝ] ℝ`,
corresponding to `(λ)^y Φ(·, y)` (`\eqref{eqnLyapv}`). -/
noncomputable def rieszRep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (φ : H →L[ℝ] ℝ) : H :=
  (InnerProductSpace.toDual ℝ H).symm φ

theorem rieszRep_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (φ : H →L[ℝ] ℝ) :
    rieszRep φ = (InnerProductSpace.toDual ℝ H).symm φ := by
  rfl

@[simp]
theorem rieszRep_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (v : H) (φ : H →L[ℝ] ℝ) :
    ⟪rieszRep φ, v⟫_ℝ = φ v :=
  InnerProductSpace.toDual_symm_apply

@[simp]
theorem inner_rieszRep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (v : H) (φ : H →L[ℝ] ℝ) :
    ⟪v, rieszRep φ⟫_ℝ = φ v := by
  rw [real_inner_comm, rieszRep_inner]

/-- Point evaluation of `rieszRep φ` in an `RKHS ℝ H Ω ℝ`: `(rieszRep φ) z = φ (K(·, z))`. -/
theorem rieszRep_apply {Ω : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H Ω ℝ] (φ : H →L[ℝ] ℝ) (z : Ω) :
    (rieszRep φ) z = φ (RKHS.kerFun H z 1) := by
  have h1 : ⟪RKHS.kerFun H z 1, rieszRep φ⟫_ℝ = (rieszRep φ) z := by simp
  rw [← h1, inner_rieszRep]

/-- For a collocation orbital-derivative functional `lam θ ℓ i`, its Riesz representer evaluated
at `z : Ω` equals `orbitalDeriv (extend (RKHS.kerFun H z 1)) (f (p θ i)) (xColloc θ ℓ).1`
(`\eqref{eqnLyapv}`). -/
theorem rieszRep_colloc_apply {ι : Type*} {Ω : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]
    {Θ : ℕ} {N P : Fin Θ → ℕ}
    {f : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : (θ : Fin Θ) → Fin (P θ) → ι}
    {xColloc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Ω}
    {lam : (θ : Fin Θ) → (ℓ : Fin (N θ)) → (i : Fin (P θ)) → (H →L[ℝ] ℝ)}
    (hlam : ∀ θ ℓ i (v : H),
      lam θ ℓ i v =
        orbitalDeriv (Function.extend Subtype.val (⇑v) 0) (f (p θ i)) (xColloc θ ℓ).1)
    (θ : Fin Θ) (ℓ : Fin (N θ)) (i : Fin (P θ)) (z : Ω) :
    (rieszRep (lam θ ℓ i)) z =
      orbitalDeriv (Function.extend Subtype.val (⇑(RKHS.kerFun H z 1)) 0)
        (f (p θ i)) (xColloc θ ℓ).1 := by
  rw [rieszRep_apply, hlam]

/-- Feasibility condition `λ_i^{ℓ,θ}(v) ≤ b_i^{ℓ,θ}` for all `θ, ℓ, i` in `\eqref{eqnMinProbv}`. -/
def IsRKHSFeasible {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Θ : ℕ} {N P : Fin Θ → ℕ}
    (lam : (θ : Fin Θ) → (ℓ : Fin (N θ)) → (i : Fin (P θ)) → (H →L[ℝ] ℝ))
    (b : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → ℝ) (v : H) : Prop :=
  ∀ (θ : Fin Θ) (ℓ : Fin (N θ)) (i : Fin (P θ)), lam θ ℓ i v ≤ b θ ℓ i

theorem isRKHSFeasible_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Θ : ℕ} {N P : Fin Θ → ℕ}
    (lam : (θ : Fin Θ) → (ℓ : Fin (N θ)) → (i : Fin (P θ)) → (H →L[ℝ] ℝ))
    (b : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → ℝ) (v : H) :
    IsRKHSFeasible lam b v =
      (∀ (θ : Fin Θ) (ℓ : Fin (N θ)) (i : Fin (P θ)), lam θ ℓ i v ≤ b θ ℓ i) := by
  rfl

@[simp]
theorem isRKHSFeasible_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Θ : ℕ} {N P : Fin Θ → ℕ}
    {lam : (θ : Fin Θ) → (ℓ : Fin (N θ)) → (i : Fin (P θ)) → (H →L[ℝ] ℝ)}
    {b : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → ℝ} {v : H} :
    IsRKHSFeasible lam b v ↔
      ∀ (θ : Fin Θ) (ℓ : Fin (N θ)) (i : Fin (P θ)), lam θ ℓ i v ≤ b θ ℓ i := by
  rfl

/-- Minimum-norm solution predicate for `\eqref{eqnMinProbv}`: `v` is feasible and has minimal
Hilbert-space norm among all feasible elements of `H`. -/
def IsRKHSMinNormSol {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Θ : ℕ} {N P : Fin Θ → ℕ}
    (lam : (θ : Fin Θ) → (ℓ : Fin (N θ)) → (i : Fin (P θ)) → (H →L[ℝ] ℝ))
    (b : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → ℝ) (v : H) : Prop :=
  IsRKHSFeasible lam b v ∧ ∀ s : H, IsRKHSFeasible lam b s → ‖v‖ ≤ ‖s‖

theorem isRKHSMinNormSol_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Θ : ℕ} {N P : Fin Θ → ℕ}
    (lam : (θ : Fin Θ) → (ℓ : Fin (N θ)) → (i : Fin (P θ)) → (H →L[ℝ] ℝ))
    (b : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → ℝ) (v : H) :
    IsRKHSMinNormSol lam b v =
      (IsRKHSFeasible lam b v ∧ ∀ s : H, IsRKHSFeasible lam b s → ‖v‖ ≤ ‖s‖) := by
  rfl

@[simp]
theorem isRKHSMinNormSol_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Θ : ℕ} {N P : Fin Θ → ℕ}
    {lam : (θ : Fin Θ) → (ℓ : Fin (N θ)) → (i : Fin (P θ)) → (H →L[ℝ] ℝ)}
    {b : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → ℝ} {v : H} :
    IsRKHSMinNormSol lam b v ↔
      IsRKHSFeasible lam b v ∧ ∀ s : H, IsRKHSFeasible lam b s → ‖v‖ ≤ ‖s‖ := by
  rfl

/-- **Uniqueness of the minimum-norm RKHS solution (`\eqref{eqnMinProbv}`, line 497)**: any two
norm-minimizing feasible elements of `H` are equal, by convexity of the feasible set and the
parallelogram law in `H`. -/
theorem rkhsMinNormSol_unique {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Θ : ℕ} {N P : Fin Θ → ℕ}
    {lam : (θ : Fin Θ) → (ℓ : Fin (N θ)) → (i : Fin (P θ)) → (H →L[ℝ] ℝ)}
    {b : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → ℝ}
    {v₁ v₂ : H} (hv₁ : IsRKHSMinNormSol lam b v₁) (hv₂ : IsRKHSMinNormSol lam b v₂) :
    v₁ = v₂ := by
  have hnorm_eq : ‖v₁‖ = ‖v₂‖ := le_antisymm (hv₁.2 v₂ hv₂.1) (hv₂.2 v₁ hv₁.1)
  have hmid_feas : IsRKHSFeasible lam b ((1 / 2 : ℝ) • (v₁ + v₂)) := by
    intro θ ℓ i
    rw [map_smul, map_add, smul_eq_mul]
    have h1 := hv₁.1 θ ℓ i
    have h2 := hv₂.1 θ ℓ i
    linarith
  have hmid_norm : ‖v₁‖ ≤ ‖(1 / 2 : ℝ) • (v₁ + v₂)‖ := hv₁.2 _ hmid_feas
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hmid_norm
  have hsum_ge : 2 * ‖v₁‖ ≤ ‖v₁ + v₂‖ := by linarith
  have hsq_ge : 4 * ‖v₁‖ ^ 2 ≤ ‖v₁ + v₂‖ ^ 2 := by
    nlinarith [norm_nonneg v₁, norm_nonneg (v₁ + v₂)]
  have hpar := parallelogram_law_with_norm ℝ v₁ v₂
  rw [← hnorm_eq] at hpar
  have hdiff_sq : ‖v₁ - v₂‖ ^ 2 ≤ 0 := by linarith
  have hdiff_zero : ‖v₁ - v₂‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (v₁ - v₂)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hdiff_zero)

end OrbitalAndMinNorm

/-! ### 3. Local Basis Selection and Matrix $Q$ (Section 3.4) -/

section BasisSelection

/-- Dependent index type for independent basis functionals `(θ, ℓ, i)` with `i < ρ^{ℓ,θ}`. -/
abbrev BasisIdx {Θ : ℕ} {N : Fin Θ → ℕ} (ρLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → ℕ) :=
  (θ : Fin Θ) × (ℓ : Fin (N θ)) × Fin (ρLoc θ ℓ)

/-- Dependent index type for linearly dependent functionals `(θ, ℓ, s)` with
`s < |P^θ| - ρ^{ℓ,θ}`. -/
abbrev DepIdx {Θ : ℕ} {N : Fin Θ → ℕ} (P : Fin Θ → ℕ)
    (ρLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → ℕ) :=
  (θ : Fin Θ) × (ℓ : Fin (N θ)) × Fin (P θ - ρLoc θ ℓ)

/-- Embedding of a basis index `i : Fin m` into `Fin n` when `m ≤ n`. -/
def basisSubIdx {m n : ℕ} (h : m ≤ n) (i : Fin m) : Fin n :=
  ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩

/-- Embedding of a dependent index `s : Fin (n - m)` as `s + m : Fin n` when `m ≤ n`
(`\eqref{eqnQdiag}`, line 540). -/
def depSubIdx {m n : ℕ} (h : m ≤ n) (s : Fin (n - m)) : Fin n :=
  ⟨s.1 + m, by omega⟩

/-- Equivalence decomposing `Fin n` into `Fin m ⊕ Fin (n - m)` via `basisSubIdx` and `depSubIdx`. -/
def reorderedIdxEquiv {m n : ℕ} (h : m ≤ n) : Fin m ⊕ Fin (n - m) ≃ Fin n where
  toFun := Sum.elim (basisSubIdx h) (depSubIdx h)
  invFun σ :=
    if hlt : σ.1 < m then Sum.inl ⟨σ.1, hlt⟩
    else Sum.inr ⟨σ.1 - m, by omega⟩
  left_inv x := by
    cases x with
    | inl i =>
      simp only [Sum.elim_inl, basisSubIdx, i.2, ↓reduceDIte]
    | inr s =>
      have hnot : ¬ (s.1 + m < m) := by omega
      simp only [Sum.elim_inr, depSubIdx, hnot, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv σ := by
    by_cases hlt : σ.1 < m
    · simp [hlt, basisSubIdx]
    · simp only [hlt, ↓reduceDIte, Sum.elim_inr, depSubIdx]
      ext; dsimp; omega

/-- Basis collocation functionals `λ_i^{ℓ,θ}` (`i = 1, …, ρ^{ℓ,θ}`) along the reordered index
tuple `P^{ℓ,θ}` (`\eqref{eqnPltt}`). -/
def basisLam {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Θ : ℕ} {N P : Fin Θ → ℕ} {ρLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → ℕ}
    (hρ : ∀ θ ℓ, ρLoc θ ℓ ≤ P θ)
    (lamLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → (H →L[ℝ] ℝ))
    (k : BasisIdx ρLoc) : H →L[ℝ] ℝ :=
  lamLoc k.1 k.2.1 (basisSubIdx (hρ k.1 k.2.1) k.2.2)

/-- Dependent collocation functionals `λ_{s + ρ^{ℓ,θ}}^{ℓ,θ}` (`s = 1, …, |P^θ| - ρ^{ℓ,θ}`). -/
def depLam {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Θ : ℕ} {N P : Fin Θ → ℕ} {ρLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → ℕ}
    (hρ : ∀ θ ℓ, ρLoc θ ℓ ≤ P θ)
    (lamLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → (H →L[ℝ] ℝ))
    (m : DepIdx P ρLoc) : H →L[ℝ] ℝ :=
  lamLoc m.1 m.2.1 (depSubIdx (hρ m.1 m.2.1) m.2.2)

/-- Expansion coefficients `α_{σ, i}^{ℓ,θ}` expressing each active vector field
`f_{p_σ^{ℓ,θ}}(x^{ℓ,θ})` as a linear combination of the local basis vectors
`f_{p_i^{ℓ,θ}}(x^{ℓ,θ})` (`\eqref{eqnllssltt}`). -/
noncomputable def basisCoeff {ι : Type*} {d : ℕ} {Θ : ℕ} {N P : Fin Θ → ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (f : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xColloc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Ω)
    (pLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → ι)
    {ρLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → ℕ}
    (hρ : ∀ θ ℓ, ρLoc θ ℓ ≤ P θ)
    (hspan : ∀ θ ℓ (σ : Fin (P θ)),
      f (pLoc θ ℓ σ) (xColloc θ ℓ).1 ∈
        Submodule.span ℝ (Set.range fun i : Fin (ρLoc θ ℓ) ↦
          f (pLoc θ ℓ (basisSubIdx (hρ θ ℓ) i)) (xColloc θ ℓ).1))
    (θ : Fin Θ) (ℓ : Fin (N θ)) (σ : Fin (P θ)) (i : Fin (ρLoc θ ℓ)) : ℝ :=
  Classical.choose ((Submodule.mem_span_range_iff_exists_fun ℝ).mp (hspan θ ℓ σ)) i

theorem basisCoeff_vector_eq {ι : Type*} {d : ℕ} {Θ : ℕ} {N P : Fin Θ → ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (f : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xColloc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Ω)
    (pLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → ι)
    {ρLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → ℕ}
    (hρ : ∀ θ ℓ, ρLoc θ ℓ ≤ P θ)
    (hspan : ∀ θ ℓ (σ : Fin (P θ)),
      f (pLoc θ ℓ σ) (xColloc θ ℓ).1 ∈
        Submodule.span ℝ (Set.range fun i : Fin (ρLoc θ ℓ) ↦
          f (pLoc θ ℓ (basisSubIdx (hρ θ ℓ) i)) (xColloc θ ℓ).1))
    (θ : Fin Θ) (ℓ : Fin (N θ)) (σ : Fin (P θ)) :
    ∑ i : Fin (ρLoc θ ℓ),
      basisCoeff f xColloc pLoc hρ hspan θ ℓ σ i •
        f (pLoc θ ℓ (basisSubIdx (hρ θ ℓ) i)) (xColloc θ ℓ).1 =
      f (pLoc θ ℓ σ) (xColloc θ ℓ).1 :=
  Classical.choose_spec ((Submodule.mem_span_range_iff_exists_fun ℝ).mp (hspan θ ℓ σ))

/-- **Equation `\eqref{eqnllssltt}`**: every collocation functional `λ_σ^{ℓ,θ}` at `x^{ℓ,θ}`
equals `∑ i, α_{σ,i}^{ℓ,θ} • λ_i^{ℓ,θ}`. -/
theorem lamLoc_eq_sum_basisLam {ι : Type*} {d : ℕ} {Θ : ℕ} {N P : Fin Θ → ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FunLike H Ω ℝ]
    {f : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xColloc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Ω}
    {pLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → ι}
    {ρLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → ℕ}
    (hρ : ∀ θ ℓ, ρLoc θ ℓ ≤ P θ)
    (hspan : ∀ θ ℓ (σ : Fin (P θ)),
      f (pLoc θ ℓ σ) (xColloc θ ℓ).1 ∈
        Submodule.span ℝ (Set.range fun i : Fin (ρLoc θ ℓ) ↦
          f (pLoc θ ℓ (basisSubIdx (hρ θ ℓ) i)) (xColloc θ ℓ).1))
    {lamLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → (H →L[ℝ] ℝ)}
    (hlamLoc : ∀ θ ℓ σ (v : H),
      lamLoc θ ℓ σ v =
        orbitalDeriv (Function.extend Subtype.val (⇑v) 0) (f (pLoc θ ℓ σ)) (xColloc θ ℓ).1)
    (θ : Fin Θ) (ℓ : Fin (N θ)) (σ : Fin (P θ)) :
    lamLoc θ ℓ σ =
      ∑ i : Fin (ρLoc θ ℓ),
        basisCoeff f xColloc pLoc hρ hspan θ ℓ σ i • basisLam hρ lamLoc ⟨θ, ℓ, i⟩ := by
  ext v
  simp only [sum_apply, smul_apply, smul_eq_mul, hlamLoc, orbitalDeriv, basisLam]
  rw [← basisCoeff_vector_eq f xColloc pLoc hρ hspan θ ℓ σ, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]

/-- Block-diagonal matrix `\widetilde{Q} = \diag(\widetilde{Q}^{\ell,\theta})` with entries
`q_{s,i}^{\ell,\theta} = \alpha_{s+\rho^{\ell,\theta}, i}^{\ell,\theta}` (`\eqref{eqnQdiag}`). -/
def Qtilde {Θ : ℕ} {N P : Fin Θ → ℕ} {ρLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → ℕ}
    (α : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → Fin (ρLoc θ ℓ) → ℝ)
    (hρ : ∀ θ ℓ, ρLoc θ ℓ ≤ P θ) :
    Matrix (DepIdx P ρLoc) (BasisIdx ρLoc) ℝ :=
  Matrix.of fun m k ↦
    if h : (⟨m.1, m.2.1⟩ : (θ : Fin Θ) × Fin (N θ)) = ⟨k.1, k.2.1⟩ then
      α m.1 m.2.1 (depSubIdx (hρ m.1 m.2.1) m.2.2)
        (k.2.2.cast (congrArg (fun p : (θ : Fin Θ) × Fin (N θ) ↦ ρLoc p.1 p.2) h).symm)
    else 0

@[simp]
theorem Qtilde_apply_same {Θ : ℕ} {N P : Fin Θ → ℕ} {ρLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → ℕ}
    (α : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → Fin (ρLoc θ ℓ) → ℝ)
    (hρ : ∀ θ ℓ, ρLoc θ ℓ ≤ P θ) (θ : Fin Θ) (ℓ : Fin (N θ))
    (s : Fin (P θ - ρLoc θ ℓ)) (i : Fin (ρLoc θ ℓ)) :
    Qtilde α hρ ⟨θ, ℓ, s⟩ ⟨θ, ℓ, i⟩ = α θ ℓ (depSubIdx (hρ θ ℓ) s) i := by
  simp [Qtilde]

theorem Qtilde_apply_ne {Θ : ℕ} {N P : Fin Θ → ℕ} {ρLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → ℕ}
    (α : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → Fin (ρLoc θ ℓ) → ℝ)
    (hρ : ∀ θ ℓ, ρLoc θ ℓ ≤ P θ) (m : DepIdx P ρLoc) (k : BasisIdx ρLoc)
    (hne : (⟨m.1, m.2.1⟩ : (θ : Fin Θ) × Fin (N θ)) ≠ ⟨k.1, k.2.1⟩) :
    Qtilde α hρ m k = 0 := by
  simp [Qtilde, hne]

@[simp]
theorem Qtilde_mulVec_apply {Θ : ℕ} {N P : Fin Θ → ℕ} {ρLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → ℕ}
    (α : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → Fin (ρLoc θ ℓ) → ℝ)
    (hρ : ∀ θ ℓ, ρLoc θ ℓ ≤ P θ) (r : BasisIdx ρLoc → ℝ)
    (θ : Fin Θ) (ℓ : Fin (N θ)) (s : Fin (P θ - ρLoc θ ℓ)) :
    (Qtilde α hρ *ᵥ r) ⟨θ, ℓ, s⟩ =
      ∑ i : Fin (ρLoc θ ℓ), α θ ℓ (depSubIdx (hρ θ ℓ) s) i * r ⟨θ, ℓ, i⟩ := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single θ]
  · rw [Finset.sum_eq_single ℓ]
    · exact Finset.sum_congr rfl fun i _ ↦ by simp
    · intro ℓ' _ hℓ'
      exact Finset.sum_eq_zero fun i _ ↦ by simp [Qtilde, Ne.symm hℓ']
    · intro hℓ; exact absurd (Finset.mem_univ ℓ) hℓ
  · intro θ' _ hθ'
    exact Finset.sum_eq_zero fun ℓ' _ ↦
      Finset.sum_eq_zero fun i _ ↦ by simp [Qtilde, Ne.symm hθ']
  · intro hθ; exact absurd (Finset.mem_univ θ) hθ

/-- Stacked dependency matrix `Q = \binom{I}{\widetilde{Q}}` (`\eqref{eqnQ}`). -/
def Q {Θ : ℕ} {N P : Fin Θ → ℕ} {ρLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → ℕ}
    (α : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → Fin (ρLoc θ ℓ) → ℝ)
    (hρ : ∀ θ ℓ, ρLoc θ ℓ ≤ P θ) :
    Matrix (BasisIdx ρLoc ⊕ DepIdx P ρLoc) (BasisIdx ρLoc) ℝ :=
  Matrix.of (Sum.elim (1 : Matrix (BasisIdx ρLoc) (BasisIdx ρLoc) ℝ) (Qtilde α hρ))

@[simp]
theorem Q_mulVec_inl {Θ : ℕ} {N P : Fin Θ → ℕ} {ρLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → ℕ}
    (α : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → Fin (ρLoc θ ℓ) → ℝ)
    (hρ : ∀ θ ℓ, ρLoc θ ℓ ≤ P θ) (r : BasisIdx ρLoc → ℝ) (k : BasisIdx ρLoc) :
    (Q α hρ *ᵥ r) (Sum.inl k) = r k := by
  change ((1 : Matrix (BasisIdx ρLoc) (BasisIdx ρLoc) ℝ) *ᵥ r) k = r k
  simp

@[simp]
theorem Q_mulVec_inr {Θ : ℕ} {N P : Fin Θ → ℕ} {ρLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → ℕ}
    (α : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → Fin (ρLoc θ ℓ) → ℝ)
    (hρ : ∀ θ ℓ, ρLoc θ ℓ ≤ P θ) (r : BasisIdx ρLoc → ℝ) (m : DepIdx P ρLoc) :
    (Q α hρ *ᵥ r) (Sum.inr m) = (Qtilde α hρ *ᵥ r) m := by
  rfl

/-- Right-hand side vector `b = (c, \widetilde{c})^T` ordered into basis and dependent blocks
(`\eqref{eqnbTAb}`, `\eqref{lemUnibTAbproofeqn1}`). -/
def bVec {Θ : ℕ} {N P : Fin Θ → ℕ} {ρLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → ℕ}
    (hρ : ∀ θ ℓ, ρLoc θ ℓ ≤ P θ)
    (bLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → ℝ) :
    BasisIdx ρLoc ⊕ DepIdx P ρLoc → ℝ :=
  Sum.elim
    (fun k ↦ bLoc k.1 k.2.1 (basisSubIdx (hρ k.1 k.2.1) k.2.2))
    (fun m ↦ bLoc m.1 m.2.1 (depSubIdx (hρ m.1 m.2.1) m.2.2))

end BasisSelection

/-! ### 4. Gram Matrix $A$, Quadratic Program, Lemma 3.3, Theorem 3.4, and Algorithm 1 -/

section QuadProgAndMain

/-- Riesz representer in `H` of the `k`-th basis collocation functional (`\eqref{eqnLyapv}`). -/
noncomputable def basisRepresenter {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Θ : ℕ} {N P : Fin Θ → ℕ} {ρLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → ℕ}
    (hρ : ∀ θ ℓ, ρLoc θ ℓ ≤ P θ)
    (lamLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → (H →L[ℝ] ℝ))
    (k : BasisIdx ρLoc) : H :=
  rieszRep (basisLam hρ lamLoc k)

/-- Gram matrix `A` of the basis representers (`\eqref{eqnAelem}`). -/
noncomputable def gramMatrixA {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Θ : ℕ} {N P : Fin Θ → ℕ} {ρLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → ℕ}
    (hρ : ∀ θ ℓ, ρLoc θ ℓ ≤ P θ)
    (lamLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → (H →L[ℝ] ℝ)) :
    Matrix (BasisIdx ρLoc) (BasisIdx ρLoc) ℝ :=
  Matrix.gram ℝ (basisRepresenter hρ lamLoc)

theorem gramMatrixA_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Θ : ℕ} {N P : Fin Θ → ℕ} {ρLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → ℕ}
    (hρ : ∀ θ ℓ, ρLoc θ ℓ ≤ P θ)
    (lamLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → (H →L[ℝ] ℝ))
    (k₁ k₂ : BasisIdx ρLoc) :
    gramMatrixA hρ lamLoc k₁ k₂ =
      ⟪basisRepresenter hρ lamLoc k₁, basisRepresenter hρ lamLoc k₂⟫_ℝ :=
  Matrix.gram_apply _ k₁ k₂

theorem gramMatrixA_isSymm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Θ : ℕ} {N P : Fin Θ → ℕ} {ρLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → ℕ}
    (hρ : ∀ θ ℓ, ρLoc θ ℓ ≤ P θ)
    (lamLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → (H →L[ℝ] ℝ)) :
    (gramMatrixA hρ lamLoc).IsSymm :=
  (Matrix.isHermitian_gram ℝ (basisRepresenter hρ lamLoc)).isSymm

/-- The Gram matrix `A` is positive definite whenever the basis functionals are linearly
independent. -/
theorem gramMatrixA_posDef {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Θ : ℕ} {N P : Fin Θ → ℕ} {ρLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → ℕ}
    (hρ : ∀ θ ℓ, ρLoc θ ℓ ≤ P θ)
    {lamLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → (H →L[ℝ] ℝ)}
    (hli : LinearIndependent ℝ (basisLam hρ lamLoc)) :
    (gramMatrixA hρ lamLoc).PosDef := by
  refine Matrix.posDef_gram_of_linearIndependent ?_
  exact ((InnerProductSpace.toDual ℝ H).symm.toLinearEquiv.toLinearMap.linearIndependent_iff
    (LinearEquiv.ker _)).mpr hli

/-- Candidate Lyapunov function `v = ∑_{θ,ℓ,i} β_i^{ℓ,θ} (λ_i^{ℓ,θ})^y Φ(·, y)` reconstructed
from weights `β : BasisIdx → ℝ` (`\eqref{eqnLyapv}`). -/
noncomputable def reconstructLyap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Θ : ℕ} {N P : Fin Θ → ℕ} {ρLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → ℕ}
    (hρ : ∀ θ ℓ, ρLoc θ ℓ ≤ P θ)
    (lamLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → (H →L[ℝ] ℝ))
    (β : BasisIdx ρLoc → ℝ) : H :=
  ∑ k : BasisIdx ρLoc, β k • basisRepresenter hρ lamLoc k

/-- Hilbert-space squared norm identity `‖v‖^2 = β^T A β` (`\eqref{lemMainproofeqn6}`, line 636). -/
theorem norm_reconstructLyap_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Θ : ℕ} {N P : Fin Θ → ℕ} {ρLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → ℕ}
    (hρ : ∀ θ ℓ, ρLoc θ ℓ ≤ P θ)
    (lamLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → (H →L[ℝ] ℝ))
    (β : BasisIdx ρLoc → ℝ) :
    ‖reconstructLyap hρ lamLoc β‖ ^ 2 = dotProduct β (gramMatrixA hρ lamLoc *ᵥ β) := by
  rw [← real_inner_self_eq_norm_sq]
  simpa [reconstructLyap, gramMatrixA] using
    (Matrix.star_dotProduct_gram_mulVec (basisRepresenter hρ lamLoc) β β).symm

@[simp]
theorem basisLam_reconstructLyap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Θ : ℕ} {N P : Fin Θ → ℕ} {ρLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → ℕ}
    (hρ : ∀ θ ℓ, ρLoc θ ℓ ≤ P θ)
    (lamLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → (H →L[ℝ] ℝ))
    (β : BasisIdx ρLoc → ℝ) (k : BasisIdx ρLoc) :
    basisLam hρ lamLoc k (reconstructLyap hρ lamLoc β) = (gramMatrixA hρ lamLoc *ᵥ β) k := by
  rw [← rieszRep_inner]
  change ⟪basisRepresenter hρ lamLoc k, ∑ k', β k' • basisRepresenter hρ lamLoc k'⟫_ℝ = _
  simp only [inner_sum, real_inner_smul_right, Matrix.mulVec, dotProduct, gramMatrixA_apply]
  refine Finset.sum_congr rfl fun k' _ ↦ by ring

/-- Equivalence between RKHS feasibility of `reconstructLyap β` (`\eqref{eqnMinProbv}`) and the
linear inequality `Q *ᵥ (A *ᵥ β) ≤ bVec` (`\eqref{eqnbTAb}`). -/
theorem isRKHSFeasible_reconstructLyap_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Θ : ℕ} {N P : Fin Θ → ℕ}
    {ρLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → ℕ} (hρ : ∀ θ ℓ, ρLoc θ ℓ ≤ P θ)
    {α : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → Fin (ρLoc θ ℓ) → ℝ}
    {lamLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → (H →L[ℝ] ℝ)}
    (hlam_span : ∀ θ ℓ σ,
      lamLoc θ ℓ σ = ∑ i : Fin (ρLoc θ ℓ), α θ ℓ σ i • basisLam hρ lamLoc ⟨θ, ℓ, i⟩)
    (bLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → ℝ)
    (β : BasisIdx ρLoc → ℝ) :
    IsRKHSFeasible lamLoc bLoc (reconstructLyap hρ lamLoc β) ↔
      Q α hρ *ᵥ (gramMatrixA hρ lamLoc *ᵥ β) ≤ bVec hρ bLoc := by
  constructor
  · intro hfeas idx
    cases idx with
    | inl k =>
      rw [Q_mulVec_inl, ← basisLam_reconstructLyap]
      exact hfeas k.1 k.2.1 (basisSubIdx (hρ k.1 k.2.1) k.2.2)
    | inr m =>
      rcases m with ⟨θ, ℓ, s⟩
      rw [Q_mulVec_inr, Qtilde_mulVec_apply]
      have hlam_s := hfeas θ ℓ (depSubIdx (hρ θ ℓ) s)
      rw [hlam_span] at hlam_s
      simp only [sum_apply, smul_apply, smul_eq_mul, basisLam_reconstructLyap] at hlam_s
      exact hlam_s
  · intro hqp θ ℓ σ
    rcases (reorderedIdxEquiv (hρ θ ℓ)).surjective σ with ⟨x, rfl⟩
    cases x with
    | inl i =>
      have h1 := hqp (Sum.inl ⟨θ, ℓ, i⟩)
      rw [Q_mulVec_inl, ← basisLam_reconstructLyap] at h1
      exact h1
    | inr s =>
      have h1 := hqp (Sum.inr ⟨θ, ℓ, s⟩)
      rw [Q_mulVec_inr, Qtilde_mulVec_apply] at h1
      rw [reorderedIdxEquiv, Equiv.coe_fn_mk, Sum.elim_inr, hlam_span]
      simp only [sum_apply, smul_apply, smul_eq_mul, basisLam_reconstructLyap]
      exact h1

/-- Feasibility predicate `Q *ᵥ (A *ᵥ β) ≤ bVec` for the quadratic program `\eqref{eqnbTAb}`. -/
def IsQPFeasible {q n : Type*} [Fintype n] (Q : Matrix q n ℝ) (A : Matrix n n ℝ)
    (bVec : q → ℝ) (β : n → ℝ) : Prop :=
  Q *ᵥ (A *ᵥ β) ≤ bVec

theorem isQPFeasible_def {q n : Type*} [Fintype n] (Q : Matrix q n ℝ) (A : Matrix n n ℝ)
    (bVec : q → ℝ) (β : n → ℝ) :
    IsQPFeasible Q A bVec β = (Q *ᵥ (A *ᵥ β) ≤ bVec) := by
  rfl

@[simp]
theorem isQPFeasible_iff {q n : Type*} [Fintype n] {Q : Matrix q n ℝ} {A : Matrix n n ℝ}
    {bVec : q → ℝ} {β : n → ℝ} :
    IsQPFeasible Q A bVec β ↔ Q *ᵥ (A *ᵥ β) ≤ bVec := by
  rfl

/-- Optimal solution predicate for the quadratic program `\eqref{eqnbTAb}`: `β` is QP-feasible
and minimizes `β^T A β` over all QP-feasible vectors. -/
def IsQPSolution {q n : Type*} [Fintype n] (Q : Matrix q n ℝ) (A : Matrix n n ℝ)
    (bVec : q → ℝ) (β : n → ℝ) : Prop :=
  IsQPFeasible Q A bVec β ∧
    ∀ β' : n → ℝ, IsQPFeasible Q A bVec β' → dotProduct β (A *ᵥ β) ≤ dotProduct β' (A *ᵥ β')

theorem isQPSolution_def {q n : Type*} [Fintype n] (Q : Matrix q n ℝ) (A : Matrix n n ℝ)
    (bVec : q → ℝ) (β : n → ℝ) :
    IsQPSolution Q A bVec β =
      (IsQPFeasible Q A bVec β ∧
        ∀ β' : n → ℝ, IsQPFeasible Q A bVec β' →
          dotProduct β (A *ᵥ β) ≤ dotProduct β' (A *ᵥ β')) := by
  rfl

@[simp]
theorem isQPSolution_iff {q n : Type*} [Fintype n] {Q : Matrix q n ℝ} {A : Matrix n n ℝ}
    {bVec : q → ℝ} {β : n → ℝ} :
    IsQPSolution Q A bVec β ↔
      IsQPFeasible Q A bVec β ∧
        ∀ β' : n → ℝ, IsQPFeasible Q A bVec β' →
          dotProduct β (A *ᵥ β) ≤ dotProduct β' (A *ᵥ β') := by
  rfl

private lemma inv_posDef_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) : A⁻¹.PosDef := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hinv_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hsymm : A⁻¹ᵀ = A⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hA.isHermitian.isSymm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.IsHermitian.ext fun i j ↦ by
      simpa using (congrFun (congrFun hsymm j) i).symm)
    fun r hr ↦ ?_
  let β : n → ℝ := A⁻¹ *ᵥ r
  have hAβ : A *ᵥ β = r := by
    dsimp [β]; rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hβ_ne : β ≠ 0 := fun h0 ↦ hr (by rw [← hAβ, h0, Matrix.mulVec_zero])
  have hpos := hA.dotProduct_mulVec_pos hβ_ne
  simpa [β, hAβ, dotProduct_comm] using hpos

private lemma inv_quadForm_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (β : n → ℝ) :
    dotProduct β (A *ᵥ β) = dotProduct (A *ᵥ β) (A⁻¹ *ᵥ (A *ᵥ β)) := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hinv_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hβ : A⁻¹ *ᵥ (A *ᵥ β) = β := by
    rw [Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec]
  rw [dotProduct_comm]
  exact congrArg (dotProduct (A *ᵥ β)) hβ.symm

private lemma inv_quadForm_parallelogram {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) (u v : n → ℝ) :
    dotProduct (u + v) (M *ᵥ (u + v)) + dotProduct (u - v) (M *ᵥ (u - v)) =
      2 * dotProduct u (M *ᵥ u) + 2 * dotProduct v (M *ᵥ v) := by
  have huv : dotProduct u (M *ᵥ v) = dotProduct v (M *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec]
    conv_lhs => rw [← hM.eq]
    rw [Matrix.vecMul_transpose, dotProduct_comm]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub,
    add_dotProduct, sub_dotProduct, huv]
  ring

private lemma quadForm_coercive {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.PosDef) :
    ∃ μ > (0 : ℝ), ∀ r : n → ℝ, μ * ‖r‖ ^ 2 ≤ dotProduct r (M *ᵥ r) := by
  classical
  rcases isEmpty_or_nonempty n with hemp | hne
  · refine ⟨1, zero_lt_one, fun r ↦ ?_⟩
    have hr0 : r = 0 := Subsingleton.elim r 0
    simp [hr0]
  · let S : Set (n → ℝ) := Metric.sphere (0 : n → ℝ) 1
    have hS_ne : S.Nonempty := by
      obtain ⟨i₀⟩ := hne
      refine ⟨Pi.single i₀ (1 : ℝ), ?_⟩
      simp [S, Pi.norm_single]
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    let q : (n → ℝ) → ℝ := fun r ↦ dotProduct r (M *ᵥ r)
    have hq_cont : Continuous q := by
      simp only [q, dotProduct, Matrix.mulVec]
      fun_prop
    obtain ⟨u₀, hu₀, hu₀_min⟩ := hS_comp.exists_isMinOn hS_ne hq_cont.continuousOn
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      rw [h0, Metric.mem_sphere, dist_self] at hu₀
      norm_num at hu₀
    have hμ_pos : 0 < q u₀ := by
      simpa [q] using hM.dotProduct_mulVec_pos hu₀_ne
    refine ⟨q u₀, hμ_pos, fun r ↦ ?_⟩
    rcases eq_or_ne r 0 with rfl | hr
    · simp [q]
    · have hnr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
      let u : n → ℝ := ‖r‖⁻¹ • r
      have hu_mem : u ∈ S := by
        simp [S, u, norm_smul, inv_mul_cancel₀ hnr_pos.ne']
      have hqu_ge : q u₀ ≤ q u := hu₀_min hu_mem
      have hqu_eq : q u = (‖r‖⁻¹) ^ 2 * q r := by
        simp only [q, u, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        ring
      rw [hqu_eq] at hqu_ge
      have hmul := mul_le_mul_of_nonneg_left hqu_ge (sq_nonneg ‖r‖)
      have hcancel : ‖r‖ ^ 2 * ((‖r‖⁻¹) ^ 2 * q r) = q r := by
        calc
          ‖r‖ ^ 2 * ((‖r‖⁻¹) ^ 2 * q r) = (‖r‖ * ‖r‖⁻¹) ^ 2 * q r := by ring
          _ = q r := by rw [mul_inv_cancel₀ hnr_pos.ne', one_pow, one_mul]
      linarith

/-- **Lemma 3.3 (`lemUnibTAb`)**: If the quadratic program `\eqref{eqnbTAb}`
(`minimize β^T A β` subject to `Q A β ≤ b`) with positive-definite symmetric matrix `A` has a
feasible point, then it has a unique optimal solution `β^*`. -/
theorem lemUnibTAb {q n : Type*} [Fintype n]
    {Q : Matrix q n ℝ} {A : Matrix n n ℝ} (hA : A.PosDef) {bVec : q → ℝ}
    (hfeas : ∃ β₀ : n → ℝ, IsQPFeasible Q A bVec β₀) :
    ∃! βstar : n → ℝ, IsQPSolution Q A bVec βstar := by
  classical
  obtain ⟨β₀, hβ₀⟩ := hfeas
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hinv_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hAinv : A⁻¹.PosDef := inv_posDef_of_posDef hA
  let f : (n → ℝ) → ℝ := fun r ↦ dotProduct r (A⁻¹ *ᵥ r)
  have hf_cont : Continuous f := by
    simp only [f, dotProduct, Matrix.mulVec]
    fun_prop
  let S : Set (n → ℝ) := {r : n → ℝ | Q *ᵥ r ≤ bVec}
  have hS_closed : IsClosed S := by
    have hS_eq : S = ⋂ j : q, {r : n → ℝ | (Q *ᵥ r) j ≤ bVec j} := by
      ext r; simp [S, Pi.le_def]
    rw [hS_eq]
    refine isClosed_iInter fun j ↦ isClosed_le ?_ continuous_const
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  let r₀ : n → ℝ := A *ᵥ β₀
  have hr₀_S : r₀ ∈ S := hβ₀
  let K : Set (n → ℝ) := S ∩ {r : n → ℝ | f r ≤ f r₀}
  have hr₀_K : r₀ ∈ K := ⟨hr₀_S, show f r₀ ≤ f r₀ from le_rfl⟩
  have hK_closed : IsClosed K := hS_closed.inter (isClosed_le hf_cont continuous_const)
  obtain ⟨μ, hμ_pos, hcoerc⟩ := quadForm_coercive hAinv
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : n → ℝ)]
    refine ⟨Real.sqrt (max 0 (f r₀) / μ), fun r hr ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : μ * ‖r‖ ^ 2 ≤ f r := hcoerc r
    have h2 : f r ≤ max 0 (f r₀) := hr.2.trans (le_max_right _ _)
    have h3 : ‖r‖ ^ 2 ≤ max 0 (f r₀) / μ := (le_div_iff₀' hμ_pos).mpr (h1.trans h2)
    have h4 := Real.sqrt_le_sqrt h3
    rwa [Real.sqrt_sq (norm_nonneg r)] at h4
  have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  obtain ⟨rstar, hrstar_K, hrstar_min⟩ := hK_comp.exists_isMinOn ⟨r₀, hr₀_K⟩ hf_cont.continuousOn
  let βstar : n → ℝ := A⁻¹ *ᵥ rstar
  have hArstar : A *ᵥ βstar = rstar := by
    dsimp [βstar]; rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hopt : IsQPSolution Q A bVec βstar := by
    refine ⟨?_, fun β' hβ' ↦ ?_⟩
    · rw [isQPFeasible_iff, hArstar]
      exact hrstar_K.1
    · rw [inv_quadForm_eq hA βstar, inv_quadForm_eq hA β', hArstar]
      let r' : n → ℝ := A *ᵥ β'
      by_cases hle0 : f r' ≤ f r₀
      · exact hrstar_min (show r' ∈ K from ⟨hβ', hle0⟩)
      · exact hrstar_K.2.trans (le_of_not_ge hle0)
  refine ⟨βstar, hopt, fun β' hβ' ↦ ?_⟩
  let r₁ : n → ℝ := A *ᵥ β'
  let r₂ : n → ℝ := A *ᵥ βstar
  have hfeq : f r₁ = f r₂ := by
    have h1 : dotProduct β' (A *ᵥ β') ≤ dotProduct βstar (A *ᵥ βstar) := hβ'.2 βstar hopt.1
    have h2 : dotProduct βstar (A *ᵥ βstar) ≤ dotProduct β' (A *ᵥ β') := hopt.2 β' hβ'.1
    rw [inv_quadForm_eq hA β', inv_quadForm_eq hA βstar] at h1 h2
    exact le_antisymm h1 h2
  let rmid : n → ℝ := (1 / 2 : ℝ) • (r₁ + r₂)
  let βmid : n → ℝ := A⁻¹ *ᵥ rmid
  have hβmid_feas : IsQPFeasible Q A bVec βmid := by
    rw [isQPFeasible_iff]
    have hAmid : A *ᵥ βmid = rmid := by
      dsimp [βmid]; rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    rw [hAmid]
    intro j
    have h1 : (Q *ᵥ r₁) j ≤ bVec j := hβ'.1 j
    have h2 : (Q *ᵥ r₂) j ≤ bVec j := hopt.1 j
    simp only [rmid, Matrix.mulVec_smul, Matrix.mulVec_add, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul]
    linarith
  have hf_le_mid : f r₂ ≤ f rmid := by
    have h1 := hopt.2 βmid hβmid_feas
    have hAmid : A *ᵥ βmid = rmid := by
      dsimp [βmid]; rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    rw [inv_quadForm_eq hA βstar, inv_quadForm_eq hA βmid, hAmid] at h1
    exact h1
  have hmid_eq : f rmid = (1 / 4 : ℝ) * f (r₁ + r₂) := by
    simp only [f, rmid, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hpar := inv_quadForm_parallelogram hAinv.isHermitian.isSymm r₁ r₂
  have hdiff_le : f (r₁ - r₂) ≤ 0 := by
    change dotProduct (r₁ - r₂) (A⁻¹ *ᵥ (r₁ - r₂)) ≤ 0
    change dotProduct (r₁ + r₂) (A⁻¹ *ᵥ (r₁ + r₂)) +
      dotProduct (r₁ - r₂) (A⁻¹ *ᵥ (r₁ - r₂)) = 2 * f r₁ + 2 * f r₂ at hpar
    linarith
  have hdiff_zero : r₁ - r₂ = 0 := by
    by_contra hne
    have hpos : 0 < f (r₁ - r₂) := hAinv.dotProduct_mulVec_pos hne
    linarith
  have hr_eq : r₁ = r₂ := sub_eq_zero.mp hdiff_zero
  calc
    β' = (A⁻¹ * A) *ᵥ β' := by rw [hinv_mul, Matrix.one_mulVec]
    _ = A⁻¹ *ᵥ r₁ := by rw [Matrix.mulVec_mulVec]
    _ = A⁻¹ *ᵥ r₂ := by rw [hr_eq]
    _ = (A⁻¹ * A) *ᵥ βstar := by rw [Matrix.mulVec_mulVec]
    _ = βstar := by rw [hinv_mul, Matrix.one_mulVec]

/-- **Theorem 3.4 (`lemMain`)**: If the quadratic program `\eqref{eqnbTAb}` is
feasible and the basis functionals are linearly independent, then there is a unique optimal
solution `β^*` of `\eqref{eqnbTAb}`, and `v^* = reconstructLyap β^*` (`\eqref{eqnLyapv}`) is the
unique minimum-norm solution of `\eqref{eqnMinProbv}`. -/
theorem lemMain {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Θ : ℕ} {N P : Fin Θ → ℕ} {ρLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → ℕ}
    (hρ : ∀ θ ℓ, ρLoc θ ℓ ≤ P θ)
    {α : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → Fin (ρLoc θ ℓ) → ℝ}
    {lamLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → (H →L[ℝ] ℝ)}
    (hli : LinearIndependent ℝ (basisLam hρ lamLoc))
    (hlam_span : ∀ θ ℓ σ,
      lamLoc θ ℓ σ = ∑ i : Fin (ρLoc θ ℓ), α θ ℓ σ i • basisLam hρ lamLoc ⟨θ, ℓ, i⟩)
    (bLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → ℝ)
    (hfeas : ∃ β₀ : BasisIdx ρLoc → ℝ,
      IsQPFeasible (Q α hρ) (gramMatrixA hρ lamLoc) (bVec hρ bLoc) β₀) :
    ∃! βstar : BasisIdx ρLoc → ℝ,
      IsQPSolution (Q α hρ) (gramMatrixA hρ lamLoc) (bVec hρ bLoc) βstar ∧
        IsRKHSMinNormSol lamLoc bLoc (reconstructLyap hρ lamLoc βstar) ∧
        ∀ v : H, IsRKHSMinNormSol lamLoc bLoc v → v = reconstructLyap hρ lamLoc βstar := by
  have hA : (gramMatrixA hρ lamLoc).PosDef := gramMatrixA_posDef hρ hli
  obtain ⟨βstar, hβstar, hβstar_uniq⟩ := lemUnibTAb hA hfeas
  have hdet : IsUnit (gramMatrixA hρ lamLoc).det :=
    (Matrix.isUnit_iff_isUnit_det (gramMatrixA hρ lamLoc)).mp hA.isUnit
  have hmul : gramMatrixA hρ lamLoc * (gramMatrixA hρ lamLoc)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hdet
  let vstar : H := reconstructLyap hρ lamLoc βstar
  have hvstar_feas : IsRKHSFeasible lamLoc bLoc vstar :=
    (isRKHSFeasible_reconstructLyap_iff hρ hlam_span bLoc βstar).mpr hβstar.1
  have hvstar_min : IsRKHSMinNormSol lamLoc bLoc vstar := by
    refine ⟨hvstar_feas, fun s hs ↦ ?_⟩
    let r : BasisIdx ρLoc → ℝ := fun k ↦ basisLam hρ lamLoc k s
    let βtilde : BasisIdx ρLoc → ℝ := (gramMatrixA hρ lamLoc)⁻¹ *ᵥ r
    have hAβtilde : gramMatrixA hρ lamLoc *ᵥ βtilde = r := by
      dsimp [βtilde]; rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    let stilde : H := reconstructLyap hρ lamLoc βtilde
    have horth : ⟪s - stilde, stilde⟫_ℝ = 0 := by
      change ⟪s - stilde, ∑ k, βtilde k • basisRepresenter hρ lamLoc k⟫_ℝ = 0
      simp only [inner_sum, real_inner_smul_right]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk : ⟪s - stilde, basisRepresenter hρ lamLoc k⟫_ℝ = 0 := by
        change ⟪s - stilde, rieszRep (basisLam hρ lamLoc k)⟫_ℝ = 0
        rw [inner_rieszRep, map_sub]
        dsimp [stilde]
        rw [basisLam_reconstructLyap, hAβtilde]
        simp [r]
      rw [hk, mul_zero]
    have hpyth : ‖s‖ ^ 2 = ‖s - stilde‖ ^ 2 + ‖stilde‖ ^ 2 := by
      have hdecomp : s = (s - stilde) + stilde := (sub_add_cancel s stilde).symm
      conv_lhs => rw [hdecomp]
      rw [norm_add_sq_real, horth]
      ring
    have hstilde_le_s : ‖stilde‖ ^ 2 ≤ ‖s‖ ^ 2 := by
      nlinarith [norm_nonneg (s - stilde)]
    have hstilde_feas : IsRKHSFeasible lamLoc bLoc stilde := by
      intro θ ℓ σ
      have heq : lamLoc θ ℓ σ stilde = lamLoc θ ℓ σ s := by
        rw [hlam_span]
        simp only [sum_apply, smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [stilde]
        rw [basisLam_reconstructLyap, hAβtilde]
      rw [heq]
      exact hs θ ℓ σ
    have hβtilde_qp : IsQPFeasible (Q α hρ) (gramMatrixA hρ lamLoc) (bVec hρ bLoc) βtilde :=
      (isRKHSFeasible_reconstructLyap_iff hρ hlam_span bLoc βtilde).mp hstilde_feas
    have hvstar_le_stilde : ‖vstar‖ ^ 2 ≤ ‖stilde‖ ^ 2 := by
      rw [norm_reconstructLyap_sq, norm_reconstructLyap_sq]
      exact hβstar.2 βtilde hβtilde_qp
    nlinarith [norm_nonneg vstar, norm_nonneg s]
  refine ⟨βstar, ⟨hβstar, hvstar_min, fun v hv ↦ rkhsMinNormSol_unique hv hvstar_min⟩, ?_⟩
  rintro β' ⟨hβ', _, _⟩
  exact hβstar_uniq β' hβ'

/-- **Algorithm 1 (`\label{algMain}`, Step 2)**: remove the equilibrium point `0` if selected as a
collocation point. -/
noncomputable def nonzeroCollocPts {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d))) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  X.erase 0

@[simp]
theorem mem_nonzeroCollocPts_iff {d : ℕ} {X : Finset (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ nonzeroCollocPts X ↔ x ≠ 0 ∧ x ∈ X :=
  Finset.mem_erase

section Algorithm1

variable {ι : Type*} {d : ℕ} {Θ : ℕ} {N P : Fin Θ → ℕ}
  {Ω : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (f : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (xColloc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Ω)
  (pLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → ι)
  {ρLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → ℕ}
  (hρ : ∀ θ ℓ, ρLoc θ ℓ ≤ P θ)
  (hspan : ∀ θ ℓ (σ : Fin (P θ)),
    f (pLoc θ ℓ σ) (xColloc θ ℓ).1 ∈
      Submodule.span ℝ (Set.range fun i : Fin (ρLoc θ ℓ) ↦
        f (pLoc θ ℓ (basisSubIdx (hρ θ ℓ) i)) (xColloc θ ℓ).1))
  (lamLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → (H →L[ℝ] ℝ))
  (hli : LinearIndependent ℝ (basisLam hρ lamLoc))
  (bLoc : (θ : Fin Θ) → (ℓ : Fin (N θ)) → Fin (P θ) → ℝ)
  (hfeas : ∃ β₀ : BasisIdx ρLoc → ℝ,
    IsQPFeasible
      (Q (basisCoeff f xColloc pLoc hρ hspan) hρ)
      (gramMatrixA hρ lamLoc)
      (bVec hρ bLoc) β₀)

/-- **Algorithm 1 (`\label{algMain}`, Step 6)**: unique optimal QP weight vector `β^*` produced by
solving `\eqref{eqnbTAb}` when feasible. -/
noncomputable def algMainBeta : BasisIdx ρLoc → ℝ :=
  Classical.choose (lemUnibTAb (gramMatrixA_posDef hρ hli) hfeas).exists

theorem algMainBeta_isQPSolution :
    IsQPSolution
      (Q (basisCoeff f xColloc pLoc hρ hspan) hρ)
      (gramMatrixA hρ lamLoc)
      (bVec hρ bLoc)
      (algMainBeta f xColloc pLoc hρ hspan lamLoc hli bLoc hfeas) :=
  Classical.choose_spec (lemUnibTAb (gramMatrixA_posDef hρ hli) hfeas).exists

/-- **Algorithm 1 (`\label{algMain}`, Steps 1–6)**: reconstructed RKHS candidate Lyapunov
function `v^* = ∑_{θ,ℓ,i} (β^*)_i^{ℓ,θ} (λ_i^{ℓ,θ})^y Φ(·, y)`. -/
noncomputable def algMainLyap : H :=
  reconstructLyap hρ lamLoc (algMainBeta f xColloc pLoc hρ hspan lamLoc hli bLoc hfeas)

theorem algMainLyap_def :
    algMainLyap f xColloc pLoc hρ hspan lamLoc hli bLoc hfeas =
      reconstructLyap hρ lamLoc (algMainBeta f xColloc pLoc hρ hspan lamLoc hli bLoc hfeas) := by
  rfl

/-- **Soundness of Algorithm 1 (`\label{algMain}`, Steps 1–6)**: given nonzero collocation
points `x^{ℓ,θ} ∈ Ω^{P^θ} \ {0}`, local vector-field bases (`basisCoeff`), `Q` (`\eqref{eqnQ}`),
and `A` (`\eqref{eqnAelem}`), whenever the QP `\eqref{eqnbTAb}` is feasible, `algMainBeta` is its
unique solution and `algMainLyap` is the unique minimum-norm RKHS solution of `\eqref{eqnMinProbv}`
satisfying the discrete orbital derivative inequalities `D_{p_σ^{ℓ,θ}} v^*(x^{ℓ,θ}) ≤ b_σ^{ℓ,θ}`
at all collocation points. -/
theorem algMain_sound [FunLike H Ω ℝ]
    (hlamLoc : ∀ θ ℓ σ (v : H),
      lamLoc θ ℓ σ v =
        orbitalDeriv (Function.extend Subtype.val (⇑v) 0) (f (pLoc θ ℓ σ)) (xColloc θ ℓ).1) :
    let βstar := algMainBeta f xColloc pLoc hρ hspan lamLoc hli bLoc hfeas
    let vstar := algMainLyap f xColloc pLoc hρ hspan lamLoc hli bLoc hfeas
    IsQPSolution
        (Q (basisCoeff f xColloc pLoc hρ hspan) hρ)
        (gramMatrixA hρ lamLoc)
        (bVec hρ bLoc) βstar ∧
      IsRKHSMinNormSol lamLoc bLoc vstar ∧
      (∀ θ ℓ σ,
        orbitalDeriv (Function.extend Subtype.val (⇑vstar) 0) (f (pLoc θ ℓ σ)) (xColloc θ ℓ).1 ≤
          bLoc θ ℓ σ) ∧
      ∀ v : H, IsRKHSMinNormSol lamLoc bLoc v → v = vstar := by
  dsimp only
  have hlam_span := lamLoc_eq_sum_basisLam hρ hspan hlamLoc
  obtain ⟨β₀, ⟨hqp₀, hmin₀, huniq₀⟩, _⟩ := lemMain hρ hli hlam_span bLoc hfeas
  have hβstar_sol := algMainBeta_isQPSolution f xColloc pLoc hρ hspan lamLoc hli bLoc hfeas
  have hβ_eq : algMainBeta f xColloc pLoc hρ hspan lamLoc hli bLoc hfeas = β₀ :=
    (lemUnibTAb (gramMatrixA_posDef hρ hli) hfeas).unique hβstar_sol hqp₀
  have hv_eq :
      algMainLyap f xColloc pLoc hρ hspan lamLoc hli bLoc hfeas =
        reconstructLyap hρ lamLoc β₀ := by
    rw [algMainLyap_def, hβ_eq]
  refine ⟨hβstar_sol, ?_, ?_, ?_⟩
  · rwa [hv_eq]
  · intro θ ℓ σ
    rw [← hlamLoc]
    have hfeas_v : IsRKHSFeasible lamLoc bLoc
        (algMainLyap f xColloc pLoc hρ hspan lamLoc hli bLoc hfeas) := by
      rw [hv_eq]
      exact hmin₀.1
    exact hfeas_v θ ℓ σ
  · intro v hv
    rw [hv_eq]
    exact huniq₀ v hv

end Algorithm1

end QuadProgAndMain

end Papers.arxiv_2606_02495
