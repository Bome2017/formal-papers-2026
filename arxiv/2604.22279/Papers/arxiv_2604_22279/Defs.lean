module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazim I. Mahmudov, "Finite-Approximate
   Solvability of Linear Operator Equations", arXiv:2604.22279,
   https://arxiv.org/abs/2604.22279. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Core Definitions for Finite-Approximate Solvability

This module defines the Hilbert-space operators, regularized resolvent elements, and
finite-approximate solvability predicate from Section 2 of Nazim I. Mahmudov,
*Finite-Approximate Solvability of Linear Operator Equations* (`arXiv:2604.22279`).

## Main declarations

- `Papers.arxiv_2604_22279.gramOperator`: the self-adjoint positive operator $\Gamma = L L^*$.
- `Papers.arxiv_2604_22279.regOperator`: the regularized operator
  $T_\alpha = \alpha(I - \pi) + \Gamma$.
- `Papers.arxiv_2604_22279.qOperator`: the auxiliary operator
  $Q_\alpha = I - \alpha(\alpha I + \Gamma)^{-1}\pi$.
- `Papers.arxiv_2604_22279.regResolventVec`, `regControlVec`, `regResidualVec`: the elements
  $z_\alpha = T_\alpha^{-1} h$, $u_\alpha = L^* z_\alpha$, and $y_\alpha = \alpha z_\alpha$.
- `Papers.arxiv_2604_22279.IsFiniteApproxSolvable`: finite-approximate solvability of $L u = h$
  with respect to a subspace $H_0 \subseteq H$.

## Source correspondence

- Definition 1 (`COAT_2026.tex:95-100`): `IsFiniteApproxSolvable`.
- Characterization remarks (`COAT_2026.tex:70-73, 104-107`):
  `isFiniteApproxSolvable_iff_mem_closure` and `isFiniteApproxSolvable_iff_exists_exact_proj`
  (see `README.md#formalization-notes` for details on the sharpened range characterization).
- Operators $T_\alpha$, $Q_\alpha$ and vectors $z_\alpha, u_\alpha, y_\alpha$
  (`COAT_2026.tex:113, 146, 171-176`): `regOperator`, `qOperator`, `regResolventVec`,
  `regControlVec`, `regResidualVec`.
-/

namespace Papers.arxiv_2604_22279

public section

section Operators

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace 𝕜 U] [CompleteSpace U]

/-- The positive self-adjoint operator $\Gamma = L L^*$ on $H$ associated with a bounded
linear operator $L \colon U \to H$. -/
@[expose] noncomputable def gramOperator (L : U →L[𝕜] H) : H →L[𝕜] H :=
  L ∘L L.adjoint

/-- Definition lemma for `gramOperator`. -/
theorem gramOperator_def (L : U →L[𝕜] H) :
    gramOperator L = L ∘L L.adjoint := rfl

/-- Evaluation of `gramOperator`. -/
@[simp]
theorem gramOperator_apply (L : U →L[𝕜] H) (x : H) :
    gramOperator L x = L (L.adjoint x) := rfl

/-- `gramOperator L` is self-adjoint. -/
theorem isSelfAdjoint_gramOperator (L : U →L[𝕜] H) :
    IsSelfAdjoint (gramOperator L) := by
  rw [IsSelfAdjoint, gramOperator_def, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

/-- Inner product identity $\langle \Gamma x, x \rangle = \|L^* x\|^2$. -/
theorem inner_gramOperator_self (L : U →L[𝕜] H) (x : H) :
    inner 𝕜 (gramOperator L x) x = (‖L.adjoint x‖ : 𝕜) ^ 2 := by
  rw [gramOperator_apply, ← ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]

/-- Nonnegativity of $\mathrm{Re}\,\langle \Gamma x, x \rangle$. -/
theorem re_inner_gramOperator_self_nonneg (L : U →L[𝕜] H) (x : H) :
    0 ≤ RCLike.re (inner 𝕜 (gramOperator L x) x) := by
  rw [inner_gramOperator_self]
  norm_cast
  positivity

/-- Kernel characterization: $\Gamma x = 0$ if and only if $L^* x = 0$. -/
theorem mem_ker_gramOperator_iff (L : U →L[𝕜] H) (x : H) :
    x ∈ LinearMap.ker (gramOperator L : H →ₗ[𝕜] H) ↔ L.adjoint x = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro hx
    have h0 : inner 𝕜 (gramOperator L x) x = 0 := by simp [hx]
    rw [inner_gramOperator_self] at h0
    have hn : (‖L.adjoint x‖ : 𝕜) = 0 := sq_eq_zero_iff.mp h0
    exact norm_eq_zero.mp (RCLike.ofReal_eq_zero.mp hn)
  · intro hx
    simp [hx]

/-- The regularized operator $T_\alpha = \alpha(I - \pi) + L L^*$ on $H$, where $\pi$ is the
orthogonal projection onto $H_0$. -/
@[expose] noncomputable def regOperator (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] (α : ℝ) : H →L[𝕜] H :=
  (α : 𝕜) • (ContinuousLinearMap.id 𝕜 H - H₀.starProjection) + gramOperator L

/-- Definition lemma for `regOperator`. -/
theorem regOperator_def (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] (α : ℝ) :
    regOperator L H₀ α =
      (α : 𝕜) • (ContinuousLinearMap.id 𝕜 H - H₀.starProjection) + gramOperator L := rfl

/-- Evaluation of `regOperator`. -/
@[simp]
theorem regOperator_apply (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] (α : ℝ) (x : H) :
    regOperator L H₀ α x =
      (α : 𝕜) • (x - H₀.starProjection x) + L (L.adjoint x) := rfl

/-- `regOperator L H₀ α` is self-adjoint for every real $\alpha$. -/
theorem isSelfAdjoint_regOperator (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] (α : ℝ) :
    IsSelfAdjoint (regOperator L H₀ α) := by
  have hproj : IsSelfAdjoint (H₀.starProjection : H →L[𝕜] H) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    exact Submodule.inner_starProjection_left_eq_right H₀ u v
  rw [IsSelfAdjoint, regOperator_def, star_add, star_smul, star_sub,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_id,
    hproj.star_eq, RCLike.star_def, RCLike.conj_ofReal]
  exact congrArg _ (isSelfAdjoint_gramOperator L).star_eq

/-- Inner product identity $\langle T_\alpha x, x \rangle =
\alpha \|(I - \pi) x\|^2 + \|L^* x\|^2$. -/
theorem inner_regOperator_self (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] (α : ℝ) (x : H) :
    inner 𝕜 (regOperator L H₀ α x) x =
      (α : 𝕜) * (‖x - H₀.starProjection x‖ : 𝕜) ^ 2 + (‖L.adjoint x‖ : 𝕜) ^ 2 := by
  have hproj : inner 𝕜 (x - H₀.starProjection x) x =
      (‖x - H₀.starProjection x‖ : 𝕜) ^ 2 := by
    have horth : inner 𝕜 (x - H₀.starProjection x) (H₀.starProjection x) = 0 :=
      Submodule.inner_left_of_mem_orthogonal (H₀.starProjection_apply_mem x)
        (H₀.sub_starProjection_mem_orthogonal x)
    calc
      inner 𝕜 (x - H₀.starProjection x) x
          = inner 𝕜 (x - H₀.starProjection x)
              ((x - H₀.starProjection x) + H₀.starProjection x) := by
            rw [sub_add_cancel]
      _ = inner 𝕜 (x - H₀.starProjection x) (x - H₀.starProjection x) +
            inner 𝕜 (x - H₀.starProjection x) (H₀.starProjection x) :=
          inner_add_right _ _ _
      _ = (‖x - H₀.starProjection x‖ : 𝕜) ^ 2 := by
          rw [horth, add_zero, inner_self_eq_norm_sq_to_K]
  rw [regOperator_apply, inner_add_left, inner_smul_left, RCLike.conj_ofReal,
    hproj, ← gramOperator_apply, inner_gramOperator_self]

/-- The auxiliary operator $Q_\alpha = I - \alpha(\alpha I + \Gamma)^{-1} \pi$ on $H$. -/
@[expose] noncomputable def qOperator (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] (α : ℝ) : H →L[𝕜] H :=
  ContinuousLinearMap.id 𝕜 H -
    (α : 𝕜) • (((α : 𝕜) • ContinuousLinearMap.id 𝕜 H + gramOperator L).inverse ∘L
      H₀.starProjection)

/-- Definition lemma for `qOperator`. -/
theorem qOperator_def (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] (α : ℝ) :
    qOperator L H₀ α =
      ContinuousLinearMap.id 𝕜 H -
        (α : 𝕜) • (((α : 𝕜) • ContinuousLinearMap.id 𝕜 H + gramOperator L).inverse ∘L
          H₀.starProjection) := rfl

/-- Evaluation of `qOperator`. -/
@[simp]
theorem qOperator_apply (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] (α : ℝ) (x : H) :
    qOperator L H₀ α x =
      x - (α : 𝕜) •
        (((α : 𝕜) • ContinuousLinearMap.id 𝕜 H + gramOperator L).inverse
          (H₀.starProjection x)) := rfl

/-- The regularized resolvent vector $z_\alpha = T_\alpha^{-1} h \in H$. -/
@[expose] noncomputable def regResolventVec (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] (α : ℝ) (h : H) : H :=
  (regOperator L H₀ α).inverse h

/-- Definition lemma for `regResolventVec`. -/
theorem regResolventVec_def (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] (α : ℝ) (h : H) :
    regResolventVec L H₀ α h = (regOperator L H₀ α).inverse h := rfl

/-- The regularized control vector $u_\alpha = L^* z_\alpha \in U$. -/
@[expose] noncomputable def regControlVec (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] (α : ℝ) (h : H) : U :=
  L.adjoint (regResolventVec L H₀ α h)

/-- Definition lemma for `regControlVec`. -/
theorem regControlVec_def (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] (α : ℝ) (h : H) :
    regControlVec L H₀ α h = L.adjoint (regResolventVec L H₀ α h) := rfl

/-- The scaled residual vector $y_\alpha = \alpha z_\alpha \in H$. -/
@[expose] noncomputable def regResidualVec (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] (α : ℝ) (h : H) : H :=
  (α : 𝕜) • regResolventVec L H₀ α h

/-- Definition lemma for `regResidualVec`. -/
theorem regResidualVec_def (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] (α : ℝ) (h : H) :
    regResidualVec L H₀ α h = (α : 𝕜) • regResolventVec L H₀ α h := rfl

end Operators

section SolvabilityDef

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]

/-- Definition 1 (`COAT_2026.tex:95-100`): the equation $L u = h$ is *finite-approximately
solvable with respect to $H_0$* if for every $\varepsilon > 0$ there exists $u_\varepsilon \in U$
such that $\|L u_\varepsilon - h\| < \varepsilon$ and $\pi(L u_\varepsilon - h) = 0$. -/
@[expose] def IsFiniteApproxSolvable (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] (h : H) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ u : U, ‖L u - h‖ < ε ∧ H₀.starProjection (L u - h) = 0

/-- Equivalent formulation of `IsFiniteApproxSolvable` via equality of orthogonal projections
onto $H_0$. -/
theorem isFiniteApproxSolvable_iff_orthogonalProjectionOnto (L : U →L[𝕜] H)
    (H₀ : Submodule 𝕜 H) [H₀.HasOrthogonalProjection] (h : H) :
    IsFiniteApproxSolvable L H₀ h ↔
      ∀ ε : ℝ, 0 < ε → ∃ u : U, ‖L u - h‖ < ε ∧
        H₀.orthogonalProjectionOnto (L u) = H₀.orthogonalProjectionOnto h := by
  refine forall₂_congr fun ε _ ↦ exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  rw [map_sub, sub_eq_zero]
  constructor
  · intro h0
    apply Subtype.ext
    rw [← Submodule.starProjection_apply, ← Submodule.starProjection_apply]
    exact h0
  · intro h0
    rw [Submodule.starProjection_apply, Submodule.starProjection_apply]
    exact congrArg Subtype.val h0

/-- Equivalent topological characterization: $L u = h$ is finite-approximately solvable if and
only if $h$ lies in the closure of the constrained image
$\mathcal{S} = \{L u : u \in U,\ \pi(L u) = \pi h\}$. -/
theorem isFiniteApproxSolvable_iff_mem_closure (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] (h : H) :
    IsFiniteApproxSolvable L H₀ h ↔
      h ∈ closure {y : H | ∃ u : U, L u = y ∧ H₀.starProjection y = H₀.starProjection h} := by
  rw [Metric.mem_closure_iff]
  refine forall₂_congr fun ε _ ↦ ?_
  constructor
  · rintro ⟨u, hnorm, hproj⟩
    refine ⟨L u, ⟨u, rfl, ?_⟩, ?_⟩
    · rwa [map_sub, sub_eq_zero] at hproj
    · simpa [dist_eq_norm, norm_sub_rev] using hnorm
  · rintro ⟨y, ⟨u, rfl, hproj⟩, hdist⟩
    refine ⟨u, ?_, ?_⟩
    · simpa [dist_eq_norm, norm_sub_rev] using hdist
    · rw [map_sub, sub_eq_zero]
      exact hproj

/-- Sharp decomposition characterization of finite-approximate solvability: writing
$h_0 = \pi h$ and $h_\perp = (I - \pi) h$, $L u = h$ is finite-approximately solvable with
respect to $H_0$ if and only if there exists $u_0 \in U$ with $\pi(L u_0) = h_0$ such that
$h_\perp - (I - \pi)(L u_0)$ lies in the closure of $\{L w : w \in U,\ \pi(L w) = 0\}$. -/
theorem isFiniteApproxSolvable_iff_exists_exact_proj (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] (h : H) :
    IsFiniteApproxSolvable L H₀ h ↔
      ∃ u₀ : U, H₀.starProjection (L u₀) = H₀.starProjection h ∧
        (h - H₀.starProjection h) - (L u₀ - H₀.starProjection (L u₀)) ∈
          closure {y : H | ∃ w : U, L w = y ∧ H₀.starProjection y = 0} := by
  constructor
  · intro hsol
    rcases hsol 1 zero_lt_one with ⟨u₀, _, hproj₀⟩
    have hp₀ : H₀.starProjection (L u₀) = H₀.starProjection h := by
      rwa [map_sub, sub_eq_zero] at hproj₀
    refine ⟨u₀, hp₀, ?_⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    rcases hsol ε hε with ⟨u, hnorm, hproj⟩
    have hp : H₀.starProjection (L u) = H₀.starProjection h := by
      rwa [map_sub, sub_eq_zero] at hproj
    refine ⟨L (u - u₀), ⟨u - u₀, rfl, ?_⟩, ?_⟩
    · rw [map_sub, map_sub, hp, hp₀, sub_self]
    · rw [dist_eq_norm, map_sub, hp₀]
      have heq : (h - H₀.starProjection h) - (L u₀ - H₀.starProjection h) - (L u - L u₀) =
          h - L u := by abel
      rw [heq, norm_sub_rev]
      exact hnorm
  · rintro ⟨u₀, hp₀, hmem⟩ ε hε
    rw [Metric.mem_closure_iff] at hmem
    rcases hmem ε hε with ⟨y, ⟨w, rfl, hpw⟩, hdist⟩
    refine ⟨u₀ + w, ?_, ?_⟩
    · rw [map_add]
      have heq : L u₀ + L w - h =
          -((h - H₀.starProjection h) - (L u₀ - H₀.starProjection (L u₀)) - L w) := by
        rw [hp₀]
        abel
      rw [heq, norm_neg, ← dist_eq_norm]
      exact hdist
    · rw [map_sub, map_add, map_add, hp₀, hpw, add_zero, sub_self]

/-- Finite-approximate solvability is antimonotone in the constraint subspace: if $H_1 \le H_0$,
then finite-approximate solvability with respect to $H_0$ implies finite-approximate solvability
with respect to $H_1$. -/
theorem IsFiniteApproxSolvable.mono {L : U →L[𝕜] H} {H₁ H₀ : Submodule 𝕜 H}
    [H₁.HasOrthogonalProjection] [H₀.HasOrthogonalProjection] (hle : H₁ ≤ H₀) {h : H}
    (hsol : IsFiniteApproxSolvable L H₀ h) : IsFiniteApproxSolvable L H₁ h := by
  intro ε hε
  rcases hsol ε hε with ⟨u, hnorm, hproj⟩
  refine ⟨u, hnorm, ?_⟩
  rw [← H₁.starProjection_comp_starProjection_of_le hle, ContinuousLinearMap.comp_apply,
    hproj, map_zero]

end SolvabilityDef

end

end Papers.arxiv_2604_22279
