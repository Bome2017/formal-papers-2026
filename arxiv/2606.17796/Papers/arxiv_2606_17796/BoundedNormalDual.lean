module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Anju, P. G. Romeo, "Cross-connections of
   the normed algebra of finite rank bounded operators on a Hilbert space", arXiv:2606.17796,
   https://arxiv.org/abs/2606.17796. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17796.FinDimSubspaces
public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Bounded Normal Cones and Bounded Normal Dual $B^*\mathscr{F}(H)$
Section 2.1 (`sn-article.tex:167–210`) of Anju–Romeo (`arXiv:2606.17796`): bounded normal cones
$B\mathscr{F}(H) \cong \mathcal{S}^{\mathrm{op}}$, bounded normal dual
$B^*\mathscr{F}(H) = \{H(\gamma^{P_N}, -)\}$, and $\mathscr{F}(H') \cong B^*\mathscr{F}(H)$. -/

public section
namespace Papers.arxiv_2606_17796
open CategoryTheory Semigroup

attribute [local instance] FinDimSubspaceCat.finiteDimensional
/-! ### 1. Bounded Normal Cones $B\mathscr{F}(H)$ and Normed Algebra Isomorphism -/
section BoundedCones
open FinDimSubspaceCat (hom spanSingleton mem_spanSingleton_self)
open ContinuousLinearMap (opNorm_le_bound)
variable {𝕜 : Type*} {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
/-- A normal cone $\gamma$ in $\mathscr{F}(H)$ is *bounded* if $\lVert\gamma(M)\rVert$ admits a
uniform real bound (`sn-article.tex:168–170`). -/
def IsBoundedCone (γ : Cone (FinDimSubspaceCat 𝕜 H)) : Prop := ∃ α : ℝ,
  ∀ M : FinDimSubspaceCat 𝕜 H, ‖(hom (γ.app M)).toContinuousLinearMap‖ ≤ α
theorem isBoundedCone_def (γ : Cone (FinDimSubspaceCat 𝕜 H)) : IsBoundedCone γ = (∃ α : ℝ,
    ∀ M : FinDimSubspaceCat 𝕜 H, ‖(hom (γ.app M)).toContinuousLinearMap‖ ≤ α) := by rfl
@[simp, grind =] theorem isBoundedCone_iff (γ : Cone (FinDimSubspaceCat 𝕜 H)) : IsBoundedCone γ ↔
    ∃ α : ℝ, ∀ M : FinDimSubspaceCat 𝕜 H, ‖(hom (γ.app M)).toContinuousLinearMap‖ ≤ α := by rfl
/-- A normal cone $\gamma^T$ is bounded if and only if $T$ is bounded on $H$. -/
theorem isBoundedCone_coneOfFiniteRankOp_iff (T : FiniteRankLinearOp 𝕜 H) :
    IsBoundedCone (coneOfFiniteRankOp T) ↔ ∃ C : ℝ, ∀ x : H, ‖T x‖ ≤ C * ‖x‖ :=
  ⟨fun ⟨α, hα⟩ ↦ ⟨α, fun x ↦ ((hom ((coneOfFiniteRankOp T).app (spanSingleton 𝕜
      x))).toContinuousLinearMap.le_opNorm ⟨x, mem_spanSingleton_self x⟩).trans
      (mul_le_mul_of_nonneg_right (hα _) (norm_nonneg x))⟩,
    fun ⟨C, hC⟩ ↦ ⟨max C 0, fun _ ↦ opNorm_le_bound _ (le_max_right C 0) fun m ↦
      (hC m.1).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))⟩⟩
/-- A normal cone $\gamma^T$ is bounded iff $T$ lifts to `finiteRankSubalgebra 𝕜 H`. -/
theorem isBoundedCone_coneOfFiniteRankOp_iff_exists_subalgebra (T : FiniteRankLinearOp 𝕜 H) :
    IsBoundedCone (coneOfFiniteRankOp T) ↔
      ∃ T' : finiteRankSubalgebra 𝕜 H, toFiniteRankLinearOp T' = T := by
  rw [isBoundedCone_coneOfFiniteRankOp_iff]
  exact ⟨fun h ↦ ⟨⟨T.toLinearMap.mkContinuousOfExistsBound h,
      mem_finiteRankSubalgebra_iff.mpr T.hasFiniteRange⟩, by ext x; rfl⟩,
    fun ⟨T', hT'⟩ ↦ hT' ▸ ⟨‖(T' : H →L[𝕜] H)‖, fun x ↦ (T' : H →L[𝕜] H).le_opNorm x⟩⟩
end BoundedCones
/-- Bounded normal cones $B\mathscr{F}(H)$ in $\mathscr{F}(H)$ (`sn-article.tex:168–172`). -/
@[ext] structure BoundedCone (𝕜 : Type*) (H : Type*)
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] where
  /-- Underlying normal cone in `FinDimSubspaceCat 𝕜 H`. -/
  toCone : Cone (FinDimSubspaceCat 𝕜 H)
  /-- Uniform bound on component operator norms. -/
  isBounded : IsBoundedCone toCone
section BoundedConesAPI
open FinDimSubspaceCat (hom spanSingleton mem_spanSingleton_self)
open ContinuousLinearMap (opNorm_le_bound)
variable {𝕜 : Type*} {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
theorem BoundedCone.toCone_injective :
    Function.Injective (BoundedCone.toCone (𝕜 := 𝕜) (H := H)) := fun _ _ h ↦ BoundedCone.ext h
/-- Construct the bounded normal cone $\gamma^T$ associated to `T : finiteRankSubalgebra 𝕜 H`. -/
noncomputable def boundedConeOfOp (T : finiteRankSubalgebra 𝕜 H) : BoundedCone 𝕜 H :=
  ⟨coneOfFiniteRankOp (toFiniteRankLinearOp T), (isBoundedCone_coneOfFiniteRankOp_iff _).mpr
    ⟨‖(T : H →L[𝕜] H)‖, (T : H →L[𝕜] H).le_opNorm⟩⟩
theorem boundedConeOfOp_def (T : finiteRankSubalgebra 𝕜 H) : boundedConeOfOp T =
    ⟨coneOfFiniteRankOp (toFiniteRankLinearOp T), (isBoundedCone_coneOfFiniteRankOp_iff _).mpr
      ⟨‖(T : H →L[𝕜] H)‖, fun x ↦ (T : H →L[𝕜] H).le_opNorm x⟩⟩ := by rfl
@[simp, grind =] theorem boundedConeOfOp_toCone (T : finiteRankSubalgebra 𝕜 H) :
    (boundedConeOfOp T).toCone = coneOfFiniteRankOp (toFiniteRankLinearOp T) := by rfl
/-- Extract the bounded finite-rank operator `T : finiteRankSubalgebra 𝕜 H` representing `γ`. -/
noncomputable def boundedConeOp (γ : BoundedCone 𝕜 H) : finiteRankSubalgebra 𝕜 H :=
  let T := finiteRankLinearOpOfCone γ.toCone; ⟨T.toLinearMap.mkContinuousOfExistsBound (by
    rw [← isBoundedCone_coneOfFiniteRankOp_iff, coneOfFiniteRankOp_finiteRankLinearOpOfCone]
    exact γ.isBounded), mem_finiteRankSubalgebra_iff.mpr T.hasFiniteRange⟩
theorem boundedConeOp_def (γ : BoundedCone 𝕜 H) : (boundedConeOp γ : H →L[𝕜] H) =
    (finiteRankLinearOpOfCone γ.toCone).toLinearMap.mkContinuousOfExistsBound (by
      rw [← isBoundedCone_coneOfFiniteRankOp_iff, coneOfFiniteRankOp_finiteRankLinearOpOfCone]
      exact γ.isBounded) := by rfl
@[simp, grind =] theorem toFiniteRankLinearOp_boundedConeOp (γ : BoundedCone 𝕜 H) :
    toFiniteRankLinearOp (boundedConeOp γ) = finiteRankLinearOpOfCone γ.toCone := by ext x; rfl
@[simp, grind =] theorem boundedConeOp_apply (γ : BoundedCone 𝕜 H) (x : H) :
    (boundedConeOp γ : H →L[𝕜] H) x = finiteRankLinearOpOfCone γ.toCone x := by rfl
@[simp] theorem boundedConeOfOp_boundedConeOp (γ : BoundedCone 𝕜 H) :
    boundedConeOfOp (boundedConeOp γ) = γ :=
  BoundedCone.ext <| by simp [coneOfFiniteRankOp_finiteRankLinearOpOfCone]
@[simp] theorem boundedConeOp_boundedConeOfOp (T : finiteRankSubalgebra 𝕜 H) :
    boundedConeOp (boundedConeOfOp T) = T := toFiniteRankLinearOp_injective <| by simp
theorem boundedConeOfOp_injective : Function.Injective (boundedConeOfOp (𝕜 := 𝕜) (H := H)) :=
  Function.LeftInverse.injective boundedConeOp_boundedConeOfOp
theorem boundedConeOp_injective : Function.Injective (boundedConeOp (𝕜 := 𝕜) (H := H)) :=
  Function.LeftInverse.injective boundedConeOfOp_boundedConeOp
theorem mul_toCone_eq (γ₁ γ₂ : BoundedCone 𝕜 H) : γ₁.toCone * γ₂.toCone =
    (boundedConeOfOp (boundedConeOp γ₂ * boundedConeOp γ₁)).toCone := by
  simp only [boundedConeOfOp_toCone, toFiniteRankLinearOp_mul, ← coneOfFiniteRankOp_mul,
    toFiniteRankLinearOp_boundedConeOp, coneOfFiniteRankOp_finiteRankLinearOpOfCone]
theorem isBoundedCone_mul (γ₁ γ₂ : BoundedCone 𝕜 H) : IsBoundedCone (γ₁.toCone * γ₂.toCone) :=
  mul_toCone_eq γ₁ γ₂ ▸ (boundedConeOfOp (boundedConeOp γ₂ * boundedConeOp γ₁)).isBounded
namespace BoundedCone
noncomputable instance instMul : Mul (BoundedCone 𝕜 H) :=
  ⟨fun γ₁ γ₂ ↦ ⟨γ₁.toCone * γ₂.toCone, isBoundedCone_mul γ₁ γ₂⟩⟩
@[simp, grind =] theorem toCone_mul (γ₁ γ₂ : BoundedCone 𝕜 H) :
    (γ₁ * γ₂).toCone = γ₁.toCone * γ₂.toCone := by rfl
noncomputable instance instZero : Zero (BoundedCone 𝕜 H) := ⟨boundedConeOfOp 0⟩
noncomputable instance instAdd : Add (BoundedCone 𝕜 H) :=
  ⟨fun γ₁ γ₂ ↦ boundedConeOfOp (boundedConeOp γ₁ + boundedConeOp γ₂)⟩
noncomputable instance instNeg : Neg (BoundedCone 𝕜 H) := ⟨(boundedConeOfOp <| -boundedConeOp ·)⟩
noncomputable instance instSub : Sub (BoundedCone 𝕜 H) :=
  ⟨fun γ₁ γ₂ ↦ boundedConeOfOp (boundedConeOp γ₁ - boundedConeOp γ₂)⟩
noncomputable instance instSMulNat : SMul ℕ (BoundedCone 𝕜 H) :=
  ⟨fun n γ ↦ boundedConeOfOp (n • boundedConeOp γ)⟩
noncomputable instance instSMulInt : SMul ℤ (BoundedCone 𝕜 H) :=
  ⟨fun z γ ↦ boundedConeOfOp (z • boundedConeOp γ)⟩
/-- Scalar multiplication on `BoundedCone 𝕜 H` (`sn-article.tex:175`). -/
noncomputable instance instSMul : SMul 𝕜 (BoundedCone 𝕜 H) :=
  ⟨fun c γ ↦ boundedConeOfOp (c • boundedConeOp γ)⟩
@[simp, grind =] theorem boundedConeOp_zero : boundedConeOp (0 : BoundedCone 𝕜 H) = 0 :=
  boundedConeOp_boundedConeOfOp 0
@[simp, grind =] theorem boundedConeOp_add (γ₁ γ₂ : BoundedCone 𝕜 H) :
    boundedConeOp (γ₁ + γ₂) = boundedConeOp γ₁ + boundedConeOp γ₂ := boundedConeOp_boundedConeOfOp _
@[simp, grind =] theorem boundedConeOp_neg (γ : BoundedCone 𝕜 H) :
    boundedConeOp (-γ) = -boundedConeOp γ := boundedConeOp_boundedConeOfOp _
@[simp, grind =] theorem boundedConeOp_sub (γ₁ γ₂ : BoundedCone 𝕜 H) :
    boundedConeOp (γ₁ - γ₂) = boundedConeOp γ₁ - boundedConeOp γ₂ := boundedConeOp_boundedConeOfOp _
@[simp] theorem boundedConeOp_nsmul (n : ℕ) (γ : BoundedCone 𝕜 H) :
    boundedConeOp (n • γ) = n • boundedConeOp γ := boundedConeOp_boundedConeOfOp _
@[simp] theorem boundedConeOp_zsmul (z : ℤ) (γ : BoundedCone 𝕜 H) :
    boundedConeOp (z • γ) = z • boundedConeOp γ := boundedConeOp_boundedConeOfOp _
@[simp, grind =] theorem boundedConeOp_smul (c : 𝕜) (γ : BoundedCone 𝕜 H) :
    boundedConeOp (c • γ) = c • boundedConeOp γ := boundedConeOp_boundedConeOfOp _
@[simp, grind =] theorem boundedConeOp_mul (γ₁ γ₂ : BoundedCone 𝕜 H) : boundedConeOp (γ₁ * γ₂) =
    boundedConeOp γ₂ * boundedConeOp γ₁ := boundedConeOfOp_injective <| BoundedCone.ext <|
  (congrArg BoundedCone.toCone (boundedConeOfOp_boundedConeOp _)).trans (mul_toCone_eq γ₁ γ₂)
/-- Non-unital ring structure on `BoundedCone 𝕜 H` (`sn-article.tex:173–178`). -/
noncomputable instance instNonUnitalRing : NonUnitalRing (BoundedCone 𝕜 H) :=
  Function.Injective.nonUnitalRing (fun γ ↦ MulOpposite.op (boundedConeOp γ))
    (MulOpposite.op_injective.comp boundedConeOp_injective) (by simp) (fun _ _ ↦ by simp)
    (fun _ _ ↦ by rw [boundedConeOp_mul, MulOpposite.op_mul]) (fun _ ↦ by simp)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
/-- `𝕜`-module structure on `BoundedCone 𝕜 H`. -/
noncomputable instance instModule : Module 𝕜 (BoundedCone 𝕜 H) :=
  Function.Injective.module 𝕜 ⟨⟨boundedConeOp, boundedConeOp_zero⟩, boundedConeOp_add⟩
    boundedConeOp_injective boundedConeOp_smul
/-- Operator norm $\lVert \gamma^T \rVert = \lVert T \rVert$ (`sn-article.tex:176`). -/
noncomputable instance instNorm : Norm (BoundedCone 𝕜 H) :=
  ⟨fun γ ↦ ‖(boundedConeOp γ : H →L[𝕜] H)‖⟩
theorem norm_def (γ : BoundedCone 𝕜 H) : ‖γ‖ = ‖(boundedConeOp γ : H →L[𝕜] H)‖ := by rfl
@[simp, grind =] theorem norm_boundedCone_eq (γ : BoundedCone 𝕜 H) :
    ‖γ‖ = ‖boundedConeOp γ‖ := by rfl
/-- Non-unital normed ring structure on `BoundedCone 𝕜 H` (`sn-article.tex:172–178`). -/
noncomputable instance instNonUnitalNormedRing : NonUnitalNormedRing (BoundedCone 𝕜 H) where
  dist γ₁ γ₂ := ‖boundedConeOp γ₁ - boundedConeOp γ₂‖
  dist_self _ := by simp
  dist_comm _ _ := by rw [← neg_sub, norm_neg]
  dist_triangle γ₁ γ₂ γ₃ := (sub_add_sub_cancel (boundedConeOp γ₁) (boundedConeOp γ₂) _).symm ▸
    norm_add_le (boundedConeOp γ₁ - boundedConeOp γ₂) (boundedConeOp γ₂ - boundedConeOp γ₃)
  eq_of_dist_eq_zero h := boundedConeOp_injective (sub_eq_zero.mp (norm_eq_zero.mp h))
  dist_eq _ _ := by
    rw [norm_boundedCone_eq, boundedConeOp_add, boundedConeOp_neg, neg_add_eq_sub, norm_sub_rev]
  norm_mul_le _ _ := by
    simp only [norm_boundedCone_eq, boundedConeOp_mul]
    exact (norm_mul_le _ _).trans_eq (mul_comm _ _)
/-- Normed `𝕜`-vector space structure on `BoundedCone 𝕜 H`. -/
noncomputable instance instNormedSpace : NormedSpace 𝕜 (BoundedCone 𝕜 H) where
  norm_smul_le _ _ := by simp only [norm_boundedCone_eq, boundedConeOp_smul]; exact norm_smul_le _ _
end BoundedCone
@[simp, grind =] theorem boundedConeOfOp_zero :
    boundedConeOfOp (0 : finiteRankSubalgebra 𝕜 H) = 0 := by rfl
@[simp, grind =] theorem boundedConeOfOp_add (T₁ T₂ : finiteRankSubalgebra 𝕜 H) : boundedConeOfOp
    T₁ + boundedConeOfOp T₂ = boundedConeOfOp (T₁ + T₂) := boundedConeOp_injective (by simp)
@[simp, grind =] theorem boundedConeOfOp_neg (T : finiteRankSubalgebra 𝕜 H) :
    -boundedConeOfOp T = boundedConeOfOp (-T) := boundedConeOp_injective (by simp)
@[simp, grind =] theorem boundedConeOfOp_sub (T₁ T₂ : finiteRankSubalgebra 𝕜 H) : boundedConeOfOp
    T₁ - boundedConeOfOp T₂ = boundedConeOfOp (T₁ - T₂) := boundedConeOp_injective (by simp)
@[simp, grind =] theorem boundedConeOfOp_smul (c : 𝕜) (T : finiteRankSubalgebra 𝕜 H) :
    c • boundedConeOfOp T = boundedConeOfOp (c • T) := boundedConeOp_injective (by simp)
@[simp, grind =] theorem boundedConeOfOp_mul (T₁ T₂ : finiteRankSubalgebra 𝕜 H) : boundedConeOfOp
    T₁ * boundedConeOfOp T₂ = boundedConeOfOp (T₂ * T₁) := boundedConeOp_injective (by simp)
theorem norm_boundedConeOfOp (T : finiteRankSubalgebra 𝕜 H) :
    ‖boundedConeOfOp T‖ = ‖(T : H →L[𝕜] H)‖ := by simp
/-- The norm of $\gamma \in B\mathscr{F}(H)$ equals $\sup_M \lVert\gamma(M)\rVert$. -/
theorem norm_boundedCone_eq_iSup (γ : BoundedCone 𝕜 H) : ‖γ‖ = ⨆ M : FinDimSubspaceCat 𝕜 H,
    ‖(hom (γ.toCone.app M)).toContinuousLinearMap‖ := by
  let T : H →L[𝕜] H := boundedConeOp γ
  have hc : γ.toCone = coneOfFiniteRankOp (toFiniteRankLinearOp (boundedConeOp γ)) := by simp
  have hval (M : FinDimSubspaceCat 𝕜 H) (m : M.toSubmodule) :
      (hom (γ.toCone.app M) m : H) = T m.1 := congrArg (fun c : Cone _ ↦ (hom (c.app M) m : H)) hc
  have hle (M : FinDimSubspaceCat 𝕜 H) : ‖(hom (γ.toCone.app M)).toContinuousLinearMap‖ ≤ ‖T‖ :=
    opNorm_le_bound _ (norm_nonneg T) fun m ↦ (congrArg norm (hval M m)).trans_le (T.le_opNorm _)
  have hbdd : BddAbove (Set.range fun M : FinDimSubspaceCat 𝕜 H ↦
      ‖(hom (γ.toCone.app M)).toContinuousLinearMap‖) := ⟨‖T‖, Set.forall_mem_range.mpr hle⟩
  have _ : Nonempty (FinDimSubspaceCat 𝕜 H) := ⟨⟨⊥, inferInstance⟩⟩
  refine le_antisymm (opNorm_le_bound T (le_trans (norm_nonneg _)
    (le_ciSup hbdd ⟨⊥, inferInstance⟩)) fun x ↦ ((congrArg norm (hval _
      ⟨x, mem_spanSingleton_self x⟩)).symm.trans_le ((hom (γ.toCone.app
        (spanSingleton 𝕜 x))).toContinuousLinearMap.le_opNorm _)).trans
    (mul_le_mul_of_nonneg_right (le_ciSup hbdd _) (norm_nonneg x))) (ciSup_le hle)
/-- Von Neumann regularity of the algebra `finiteRankSubalgebra 𝕜 H`. -/
noncomputable instance instIsRegularSemigroupFiniteRankSubalgebra :
    IsRegularSemigroup (finiteRankSubalgebra 𝕜 H) where
  isRegular T := by
    let T₀ : H →L[𝕜] H := T; let R := projSubspace (toFiniteRankLinearOp T)
    obtain ⟨M, hIso⟩ := exists_iso_subspace_of_finiteRank (toFiniteRankLinearOp T)
    let f : M ⟶ R := (toFiniteRankLinearOp T).toLinearMap.rangeRestrict.comp M.toSubmodule.subtype
    let _ : IsIso f := hIso; let g : R.toSubmodule →ₗ[𝕜] M.toSubmodule := CategoryTheory.inv f
    let U₀ : H →L[𝕜] H := M.toSubmodule.subtypeL.comp
      (g.toContinuousLinearMap.comp R.toSubmodule.orthogonalProjectionOnto)
    refine ⟨⟨U₀, mem_finiteRankSubalgebra_iff.mpr <| LinearMap.hasFiniteRange_iff_range.mpr <|
      Module.Finite.iff_fg.mp <| Submodule.finiteDimensional_of_le (by
        rintro _ ⟨x, rfl⟩; exact (g (R.toSubmodule.orthogonalProjectionOnto x)).2)⟩,
      Subtype.ext <| ContinuousLinearMap.ext fun x ↦ ?_⟩
    let y : R.toSubmodule := ⟨T₀ x, ⟨x, rfl⟩⟩; change T₀ (U₀ (T₀ x)) = T₀ x
    rw [show U₀ (T₀ x) = (g y : H) from congrArg (fun z ↦ (g z : H))
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y)]
    exact congrArg (fun φ : R ⟶ R ↦ (hom φ y : H)) (IsIso.inv_hom_id f)
/-- Von Neumann regularity of `BoundedCone 𝕜 H` ($B\mathscr{F}(H)$). -/
noncomputable instance BoundedCone.instIsRegularSemigroup : IsRegularSemigroup (BoundedCone 𝕜 H) :=
  ⟨fun γ ↦ let ⟨U, hU⟩ := IsRegularSemigroup.isRegular (boundedConeOp γ)
    ⟨boundedConeOfOp U, boundedConeOp_injective (by simpa [← mul_assoc] using hU)⟩⟩
/-- Semigroup isomorphism $B\mathscr{F}(H) \simeq^* \mathcal{S}^{\mathrm{op}}$
(`sn-article.tex:172–177`). -/
noncomputable def boundedConeMulEquiv : BoundedCone 𝕜 H ≃* (finiteRankSubalgebra 𝕜 H)ᵐᵒᵖ where
  toFun γ := MulOpposite.op (boundedConeOp γ); invFun T := boundedConeOfOp T.unop
  left_inv := boundedConeOfOp_boundedConeOp
  right_inv T := MulOpposite.unop_injective (boundedConeOp_boundedConeOfOp T.unop)
  map_mul' _ _ := by rw [BoundedCone.boundedConeOp_mul, MulOpposite.op_mul]
theorem boundedConeMulEquiv_def : (boundedConeMulEquiv (𝕜 := 𝕜) (H := H) : BoundedCone 𝕜 H →
    (finiteRankSubalgebra 𝕜 H)ᵐᵒᵖ) = fun γ ↦ MulOpposite.op (boundedConeOp γ) := by rfl
@[simp, grind =] theorem boundedConeMulEquiv_apply (γ : BoundedCone 𝕜 H) :
    boundedConeMulEquiv γ = MulOpposite.op (boundedConeOp γ) := by rfl
@[simp, grind =] theorem boundedConeMulEquiv_symm_apply (T : (finiteRankSubalgebra 𝕜 H)ᵐᵒᵖ) :
    boundedConeMulEquiv.symm T = boundedConeOfOp T.unop := by rfl
/-- Linear isometric isomorphism $B\mathscr{F}(H) \simeq_{\mathrm{li}} \mathcal{S}$
(`sn-article.tex:172–176`). -/
noncomputable def boundedConeLinearIsometryEquiv :
    BoundedCone 𝕜 H ≃ₗᵢ[𝕜] finiteRankSubalgebra 𝕜 H where
  toFun := boundedConeOp; invFun := boundedConeOfOp
  left_inv := boundedConeOfOp_boundedConeOp; right_inv := boundedConeOp_boundedConeOfOp
  map_add' := BoundedCone.boundedConeOp_add; map_smul' := BoundedCone.boundedConeOp_smul
  norm_map' γ := (BoundedCone.norm_boundedCone_eq γ).symm
theorem boundedConeLinearIsometryEquiv_def : (boundedConeLinearIsometryEquiv (𝕜 := 𝕜) (H := H) :
    BoundedCone 𝕜 H → finiteRankSubalgebra 𝕜 H) = boundedConeOp := by rfl
@[simp, grind =] theorem boundedConeLinearIsometryEquiv_apply (γ : BoundedCone 𝕜 H) :
    boundedConeLinearIsometryEquiv γ = boundedConeOp γ := by rfl
@[simp, grind =] theorem boundedConeLinearIsometryEquiv_symm_apply (T : finiteRankSubalgebra 𝕜 H) :
    boundedConeLinearIsometryEquiv.symm T = boundedConeOfOp T := by rfl
/-- Non-unital $\mathbf{K}$-algebra isomorphism $B\mathscr{F}(H) \simeq_{\mathrm{na}}
\mathcal{S}^{\mathrm{op}}$ (`sn-article.tex:172–178`). -/
noncomputable def boundedConeNonUnitalAlgEquiv :
    BoundedCone 𝕜 H ≃ₙₐ[𝕜] (finiteRankSubalgebra 𝕜 H)ᵐᵒᵖ where
  toFun γ := MulOpposite.op (boundedConeOp γ); invFun T := boundedConeOfOp T.unop
  left_inv := boundedConeOfOp_boundedConeOp
  right_inv T := MulOpposite.unop_injective (boundedConeOp_boundedConeOfOp T.unop)
  map_mul' _ _ := by rw [BoundedCone.boundedConeOp_mul, MulOpposite.op_mul]
  map_add' _ _ := by rw [BoundedCone.boundedConeOp_add, MulOpposite.op_add]
  map_smul' _ _ := by rw [BoundedCone.boundedConeOp_smul, MulOpposite.op_smul]
theorem boundedConeNonUnitalAlgEquiv_def : (boundedConeNonUnitalAlgEquiv : BoundedCone 𝕜 H →
    (finiteRankSubalgebra 𝕜 H)ᵐᵒᵖ) = fun γ ↦ MulOpposite.op (boundedConeOp γ) := by rfl
@[simp, grind =] theorem boundedConeNonUnitalAlgEquiv_apply (γ : BoundedCone 𝕜 H) :
    boundedConeNonUnitalAlgEquiv γ = MulOpposite.op (boundedConeOp γ) := by rfl
@[simp, grind =] theorem boundedConeNonUnitalAlgEquiv_symm_apply (T : (finiteRankSubalgebra 𝕜
    H)ᵐᵒᵖ) : boundedConeNonUnitalAlgEquiv.symm T = boundedConeOfOp T.unop := by rfl
theorem boundedConeIso_add (T₁ T₂ : finiteRankSubalgebra 𝕜 H) :
    boundedConeOfOp T₁ + boundedConeOfOp T₂ = boundedConeOfOp (T₁ + T₂) := boundedConeOfOp_add T₁ T₂
theorem boundedConeIso_smul (k : 𝕜) (T : finiteRankSubalgebra 𝕜 H) :
    k • boundedConeOfOp T = boundedConeOfOp (k • T) := boundedConeOfOp_smul k T
theorem boundedConeIso_norm (T : finiteRankSubalgebra 𝕜 H) :
    ‖boundedConeOfOp T‖ = ‖(T : H →L[𝕜] H)‖ := norm_boundedConeOfOp T
theorem boundedConeIso_mul (T₁ T₂ : finiteRankSubalgebra 𝕜 H) :
    boundedConeOfOp T₁ * boundedConeOfOp T₂ = boundedConeOfOp (T₂ * T₁) := boundedConeOfOp_mul T₁ T₂
theorem isIdempotentElem_boundedConeOfOp_iff (T : finiteRankSubalgebra 𝕜 H) :
    IsIdempotentElem (boundedConeOfOp T) ↔ IsIdempotentElem T := by
  simp only [IsIdempotentElem, boundedConeOfOp_mul, boundedConeOfOp_injective.eq_iff]
theorem isIdempotentElem_toCone_iff (γ : BoundedCone 𝕜 H) : IsIdempotentElem γ.toCone ↔
    IsIdempotentElem γ := ⟨fun h ↦ BoundedCone.ext ((BoundedCone.toCone_mul γ γ).trans h.eq),
  fun h ↦ (BoundedCone.toCone_mul γ γ).symm.trans (congrArg BoundedCone.toCone h.eq)⟩
end BoundedConesAPI

/-! ### 2. Bounded Normal Dual $B^*\mathscr{F}(H)$ and Orthogonal Projection Reduction -/
theorem isIdempotentElem_toFiniteRankLinearOp {𝕜 H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] {P : finiteRankSubalgebra 𝕜 H}
    (hP : IsIdempotentElem P) : IsIdempotentElem (toFiniteRankLinearOp P) := by
  change _ * _ = _; rw [← toFiniteRankLinearOp_mul, hP.eq]
/-- The bounded normal dual $B^*\mathscr{F}(H)$ of $\mathscr{F}(H)$ (`sn-article.tex:180–183`). -/
@[ext] structure BoundedNormalDual (𝕜 : Type*) (H : Type*)
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] where
  /-- Underlying normal dual object in $N^*\mathscr{F}(H)$. -/
  toNormalDual : NormalDual (FinDimSubspaceCat 𝕜 H)
  /-- Witness that `toNormalDual` belongs to $B^*\mathscr{F}(H)$. -/
  exists_bounded_idempotent : ∃ (P : finiteRankSubalgebra 𝕜 H) (hP : IsIdempotentElem P),
    toNormalDual = NormalDual.mkObj ((isIdempotentElem_coneOfFiniteRankOp_iff _).mpr
      (isIdempotentElem_toFiniteRankLinearOp hP))

section BoundedNormalDualDef
open FinDimSubspaceCat (hom eqToHom_apply_coe spanSingleton mem_spanSingleton_self)
variable {𝕜 : Type*} {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
/-- Predicate characterizing objects of $B^*\mathscr{F}(H)$ (`sn-article.tex:180–183`). -/
def IsBoundedNormalDualObj (F : NormalDual (FinDimSubspaceCat 𝕜 H)) : Prop :=
  ∃ (P : finiteRankSubalgebra 𝕜 H) (hP : IsIdempotentElem P), F = NormalDual.mkObj
    ((isIdempotentElem_coneOfFiniteRankOp_iff _).mpr (isIdempotentElem_toFiniteRankLinearOp hP))
theorem isBoundedNormalDualObj_def (F : NormalDual (FinDimSubspaceCat 𝕜 H)) :
    IsBoundedNormalDualObj F = (∃ (P : finiteRankSubalgebra 𝕜 H) (hP : IsIdempotentElem P),
      F = NormalDual.mkObj ((isIdempotentElem_coneOfFiniteRankOp_iff _).mpr
        (isIdempotentElem_toFiniteRankLinearOp hP))) := by rfl
@[simp, grind =] theorem isBoundedNormalDualObj_iff (F : NormalDual (FinDimSubspaceCat 𝕜 H)) :
    IsBoundedNormalDualObj F ↔ ∃ (P : finiteRankSubalgebra 𝕜 H) (hP : IsIdempotentElem P),
      F = NormalDual.mkObj ((isIdempotentElem_coneOfFiniteRankOp_iff _).mpr
        (isIdempotentElem_toFiniteRankLinearOp hP)) := by rfl
theorem BoundedNormalDual.isBoundedObj (F : BoundedNormalDual 𝕜 H) :
    IsBoundedNormalDualObj F.toNormalDual := F.exists_bounded_idempotent
theorem isBoundedNormalDualObj_iff_exists_boundedCone (F : NormalDual (FinDimSubspaceCat 𝕜 H)) :
    IsBoundedNormalDualObj F ↔ ∃ (γ : BoundedCone 𝕜 H) (hγ : IsIdempotentElem γ),
      F = NormalDual.mkObj ((isIdempotentElem_toCone_iff γ).mpr hγ) := by
  refine ⟨fun ⟨P, hP, hF⟩ ↦ hF ▸ ⟨boundedConeOfOp P,
      (isIdempotentElem_boundedConeOfOp_iff P).mpr hP, rfl⟩, fun ⟨γ, hγ, hF⟩ ↦ ?_⟩
  subst hF; refine ⟨boundedConeOp γ, (BoundedCone.boundedConeOp_mul γ γ).symm.trans
    (congrArg boundedConeOp hγ.eq), (NormalDual.mkObj_eq_mkObj_iff _ _).mpr <| by
      rw [toFiniteRankLinearOp_boundedConeOp, coneOfFiniteRankOp_finiteRankLinearOpOfCone]⟩
theorem isBoundedNormalDualObj_mkObj_starProj (N : FinDimSubspaceCat 𝕜 H) : IsBoundedNormalDualObj
    (NormalDual.mkObj ((isIdempotentElem_coneOfFiniteRankOp_iff (starProjLinearOp N)).mpr
      (isIdempotentElem_starProjLinearOp N))) :=
  ⟨starProjSubalgebra N, isIdempotentElem_starProjSubalgebra N, by rfl⟩
namespace BoundedNormalDual
/-- Object $H(\gamma^{P_N}, -)$ in `BoundedNormalDual 𝕜 H` associated to `N`. -/
noncomputable def mkObj (N : FinDimSubspaceCat 𝕜 H) : BoundedNormalDual 𝕜 H :=
  ⟨NormalDual.mkObj ((isIdempotentElem_coneOfFiniteRankOp_iff (starProjLinearOp N)).mpr
    (isIdempotentElem_starProjLinearOp N)), isBoundedNormalDualObj_mkObj_starProj N⟩
theorem mkObj_def (N : FinDimSubspaceCat 𝕜 H) : (mkObj N).toNormalDual = NormalDual.mkObj
    ((isIdempotentElem_coneOfFiniteRankOp_iff (starProjLinearOp N)).mpr
      (isIdempotentElem_starProjLinearOp N)) := by rfl
@[simp, grind =] theorem mkObj_toNormalDual (N : FinDimSubspaceCat 𝕜 H) :
    (mkObj N).toNormalDual = NormalDual.mkObj ((isIdempotentElem_coneOfFiniteRankOp_iff
      (starProjLinearOp N)).mpr (isIdempotentElem_starProjLinearOp N)) := by rfl
/-- Object $H(\gamma^P, -)$ in `BoundedNormalDual 𝕜 H` from an idempotent `P`. -/
noncomputable def ofIdempotent {P : finiteRankSubalgebra 𝕜 H} (hP : IsIdempotentElem P) :
    BoundedNormalDual 𝕜 H := ⟨NormalDual.mkObj ((isIdempotentElem_coneOfFiniteRankOp_iff _).mpr
  (isIdempotentElem_toFiniteRankLinearOp hP)), ⟨P, hP, rfl⟩⟩
theorem ofIdempotent_def {P : finiteRankSubalgebra 𝕜 H} (hP : IsIdempotentElem P) :
    (ofIdempotent hP).toNormalDual = NormalDual.mkObj ((isIdempotentElem_coneOfFiniteRankOp_iff
      _).mpr (isIdempotentElem_toFiniteRankLinearOp hP)) := by rfl
@[simp, grind =] theorem ofIdempotent_toNormalDual {P : finiteRankSubalgebra 𝕜 H}
    (hP : IsIdempotentElem P) : (ofIdempotent hP).toNormalDual = NormalDual.mkObj
      ((isIdempotentElem_coneOfFiniteRankOp_iff _).mpr
        (isIdempotentElem_toFiniteRankLinearOp hP)) := by rfl
/-- Full-subcategory structure on `BoundedNormalDual 𝕜 H`. -/
noncomputable instance instSmallCategory : SmallCategory (BoundedNormalDual 𝕜 H) where
  Hom F G := F.toNormalDual ⟶ G.toNormalDual; id F := 𝟙 F.toNormalDual; comp η θ := η ≫ θ
/-- View a morphism in `BoundedNormalDual 𝕜 H` as a morphism in `NormalDual`. -/
abbrev hom {F G : BoundedNormalDual 𝕜 H} (η : F ⟶ G) : F.toNormalDual ⟶ G.toNormalDual := η
@[simp, grind =] theorem id_hom (F : BoundedNormalDual 𝕜 H) :
    hom (𝟙 F : F ⟶ F) = 𝟙 F.toNormalDual := by rfl
@[simp, grind =] theorem comp_hom {F G K : BoundedNormalDual 𝕜 H} (η : F ⟶ G) (θ : G ⟶ K) :
    hom (η ≫ θ) = hom η ≫ hom θ := by rfl
theorem hom_ext {F G : BoundedNormalDual 𝕜 H} {η₁ η₂ : F ⟶ G} (h : hom η₁ = hom η₂) : η₁ = η₂ := h
theorem hom_ext_val {F G : BoundedNormalDual 𝕜 H} {η₁ η₂ : F ⟶ G} (h : ∀ (M : FinDimSubspaceCat
    𝕜 H) (x : F.toNormalDual.carrier M), ((hom η₁).app M x).1 = ((hom η₂).app M x).1) :
    η₁ = η₂ := NormalDual.hom_ext_val h
theorem eqToHom_hom {F G : BoundedNormalDual 𝕜 H} (h : F = G) :
    hom (eqToHom h : F ⟶ G) = eqToHom (congrArg toNormalDual h) := by subst h; rfl
/-- Subobject category structure on `BoundedNormalDual 𝕜 H`. -/
noncomputable instance instSubobjectCategory : SubobjectCategory (BoundedNormalDual 𝕜 H) where
  subLE F G := subLE F.toNormalDual G.toNormalDual; subLE_refl F := subLE_refl F.toNormalDual
  subLE_trans h₁ h₂ := subLE_trans h₁ h₂
  subLE_antisymm h₁ h₂ := BoundedNormalDual.ext (subLE_antisymm h₁ h₂)
  incl h := incl (C := NormalDual _) h; incl_refl F := incl_refl (C := NormalDual _) F.toNormalDual
  incl_comp h₁ h₂ := incl_comp (C := NormalDual _) h₁ h₂
  mono_incl h := ⟨fun {_} g₁ g₂ e ↦ (mono_incl (C := NormalDual _) h).1 g₁ g₂ e⟩
  incl_of_comp hab hcb k hk := incl_of_comp (C := NormalDual _) hab hcb k hk
@[simp, grind =] theorem subLE_iff {F G : BoundedNormalDual 𝕜 H} :
    subLE F G ↔ subLE F.toNormalDual G.toNormalDual := by rfl
@[simp, grind =] theorem incl_hom {F G : BoundedNormalDual 𝕜 H} (h : subLE F G) :
    hom (incl h : F ⟶ G) = incl (show subLE F.toNormalDual G.toNormalDual from h) := by rfl
/-- Canonical full inclusion functor $B^*\mathscr{F}(H) \hookrightarrow N^*\mathscr{F}(H)$. -/
@[expose] noncomputable def forget : BoundedNormalDual 𝕜 H ⥤ NormalDual (FinDimSubspaceCat
    𝕜 H) where obj F := F.toNormalDual; map η := η
theorem forget_def : (forget (𝕜 := 𝕜) (H := H)).obj = toNormalDual := by rfl
@[simp, grind =] theorem forget_obj (F : BoundedNormalDual 𝕜 H) :
    forget.obj F = F.toNormalDual := by rfl
@[simp, grind =] theorem forget_map {F G : BoundedNormalDual 𝕜 H} (η : F ⟶ G) :
    forget.map η = hom η := by rfl
noncomputable instance instIsInclusionPreservingForget :
    IsInclusionPreserving (forget (𝕜 := 𝕜) (H := H)) where map_incl h := ⟨h, rfl⟩
noncomputable instance instFullForget : (forget (𝕜 := 𝕜) (H := H)).Full := ⟨fun η ↦ ⟨η, rfl⟩⟩
noncomputable instance instFaithfulForget : (forget (𝕜 := 𝕜) (H := H)).Faithful := ⟨fun h ↦ h⟩
end BoundedNormalDual
@[simp] theorem projSubspace_starProjLinearOp (N : FinDimSubspaceCat 𝕜 H) : projSubspace
    (starProjLinearOp N) = N := FinDimSubspaceCat.ext (Submodule.range_starProjection N.toSubmodule)
private lemma kerOrth_rangeRestrict_injective (P₀ : H →L[𝕜] H) : Function.Injective
    (P₀.toLinearMap.rangeRestrict.comp P₀.kerᗮ.subtype) := (injective_iff_map_eq_zero _).mpr
  fun x hx ↦ Subtype.ext <| (Submodule.mem_bot 𝕜).mp <|
    (Submodule.orthogonal_disjoint P₀.ker).eq_bot ▸ ⟨congrArg Subtype.val hx, x.2⟩
/-- Orthogonal complement $Z(P)^\perp \in \mathscr{F}(H)$ of the kernel of $P \in \mathcal{S}$
(`sn-article.tex:184`). -/
noncomputable def kerOrthSubspace (P : finiteRankSubalgebra 𝕜 H) : FinDimSubspaceCat 𝕜 H :=
  ⟨(P : H →L[𝕜] H).kerᗮ,
    have _ : FiniteDimensional 𝕜 (P : H →L[𝕜] H).toLinearMap.range := Module.Finite.iff_fg.mpr
      (LinearMap.hasFiniteRange_iff_range.mp (mem_finiteRankSubalgebra_iff.mp P.2))
    Module.Finite.of_injective _ (kerOrth_rangeRestrict_injective (P : H →L[𝕜] H))⟩
theorem kerOrthSubspace_def (P : finiteRankSubalgebra 𝕜 H) :
    (kerOrthSubspace P).toSubmodule = (P : H →L[𝕜] H).kerᗮ := by rfl
@[simp, grind =] theorem kerOrthSubspace_toSubmodule (P : finiteRankSubalgebra 𝕜 H) :
    (kerOrthSubspace P).toSubmodule = (P : H →L[𝕜] H).kerᗮ := by rfl
section StarProjReduction
variable [CompleteSpace H]
/-- Over a Hilbert space $H$, $P \circ P_{Z(P)^\perp} = P$ (`sn-article.tex:184`). -/
theorem mul_starProjSubalgebra_kerOrth (P : finiteRankSubalgebra 𝕜 H) :
    P * starProjSubalgebra (kerOrthSubspace P) = P := by
  apply Subtype.ext; ext x; let P₀ : H →L[𝕜] H := P
  have hmem : x - (kerOrthSubspace P).toSubmodule.starProjection x ∈ P₀.kerᗮᗮ :=
    Submodule.sub_starProjection_mem_orthogonal x
  rw [Submodule.orthogonal_orthogonal_eq_closure, (isClosed_singleton.preimage
    P₀.continuous).submodule_topologicalClosure_eq] at hmem
  exact (sub_eq_zero.mp (map_sub P₀ x _ ▸ hmem)).symm
/-- Green's $\mathcal{R}$-equivalence $\gamma^P \mathrel{\mathcal{R}} \gamma^{P_{Z(P)^\perp}}$
(`sn-article.tex:184`). -/
theorem greenR_coneOfFiniteRankOp_starProj_kerOrth (P : finiteRankSubalgebra 𝕜 H) :
    GreenR (coneOfFiniteRankOp (toFiniteRankLinearOp P))
      (coneOfFiniteRankOp (starProjLinearOp (kerOrthSubspace P))) := by
  let N := kerOrthSubspace P; let P₀ : H →L[𝕜] H := P
  have hmul (x : H) : P₀ (N.toSubmodule.starProjection x) = P₀ x := congrArg
    (fun φ : finiteRankSubalgebra 𝕜 H ↦ (φ : H →L[𝕜] H) x) (mul_starProjSubalgebra_kerOrth P)
  have hv : (coneOfFiniteRankOp (starProjLinearOp N)).vertex = N :=
    projSubspace_starProjLinearOp N
  let f : N ⟶ projSubspace (toFiniteRankLinearOp P) :=
    P₀.toLinearMap.rangeRestrict.comp N.toSubmodule.subtype
  let e := LinearEquiv.ofBijective (hom f) ⟨kerOrth_rangeRestrict_injective P₀, fun ⟨_, ⟨x, rfl⟩⟩ ↦
    ⟨⟨N.toSubmodule.starProjection x, Submodule.starProjection_apply_mem _ x⟩,
      Subtype.ext (hmul x)⟩⟩
  refine cone_greenR_iff.mpr ⟨eqToHom hv ≫ f, @IsIso.comp_isIso _ _ _ _ _ (eqToHom hv) f
    inferInstance ⟨⟨e.symm.toLinearMap, LinearMap.ext e.left_inv, LinearMap.ext e.right_inv⟩⟩,
    Cone.ext_of_vertex_eq rfl fun M ↦ LinearMap.ext fun x ↦ Subtype.ext ?_⟩
  rw [Cone.compEpi_app]; change P₀ x.1 = P₀ ((hom (eqToHom hv)
    ((hom ((coneOfFiniteRankOp (starProjLinearOp N)).app M)) x) : H))
  rw [eqToHom_apply_coe]; exact (hmul x.1).symm
/-- For every idempotent $P \in E(\mathcal{S})$ with $N = Z(P)^\perp$,
$H(\gamma^P, -) = H(\gamma^{P_N}, -)$ (`sn-article.tex:184`). -/
theorem boundedNormalDual_mkObj_eq_starProj {P : finiteRankSubalgebra 𝕜 H}
    (hP : IsIdempotentElem P) : BoundedNormalDual.ofIdempotent hP =
      BoundedNormalDual.mkObj (kerOrthSubspace P) := BoundedNormalDual.ext <| by
  simpa [NormalDual.mkObj_eq_mkObj_iff] using greenR_coneOfFiniteRankOp_starProj_kerOrth P
/-- **Lemma (`sn-article.tex:185–188`)**: an object of $N^*\mathscr{F}(H)$ belongs to
$B^*\mathscr{F}(H)$ iff it equals $H(\gamma^{P_N}, -)$ for some $N \in \mathscr{F}(H)$. -/
theorem isBoundedNormalDualObj_iff_exists_starProj (F : NormalDual (FinDimSubspaceCat 𝕜 H)) :
    IsBoundedNormalDualObj F ↔ ∃ N : FinDimSubspaceCat 𝕜 H, F =
      (BoundedNormalDual.mkObj N).toNormalDual := ⟨fun ⟨P, hP, hF⟩ ↦ hF ▸ ⟨kerOrthSubspace P,
    congrArg BoundedNormalDual.toNormalDual (boundedNormalDual_mkObj_eq_starProj hP)⟩,
  fun ⟨_, hN⟩ ↦ hN ▸ isBoundedNormalDualObj_mkObj_starProj _⟩
end StarProjReduction
private lemma orthogonal_le_of_greenRLE_starProj {A B : FinDimSubspaceCat 𝕜 H}
    (h : GreenRLE (coneOfFiniteRankOp (starProjLinearOp A))
      (coneOfFiniteRankOp (starProjLinearOp B))) : B.toSubmoduleᗮ ≤ A.toSubmoduleᗮ := by
  obtain ⟨f, _, hcone⟩ := cone_greenRLE_iff.mp h; intro x hxB
  let M := spanSingleton 𝕜 x; let mx : M.toSubmodule := ⟨x, mem_spanSingleton_self x⟩
  have happ := congrArg (fun φ : M ⟶ _ ↦ (hom φ mx : H)) ((Cone.ext_iff.mp hcone).2 M)
  rw [Cone.compEpi_app] at happ
  erw [FinDimSubspaceCat.comp_apply, eqToHom_apply_coe, FinDimSubspaceCat.comp_apply,
    coneOfFiniteRankOp_app_apply_coe, starProjLinearOp_apply] at happ
  have harg : hom ((coneOfFiniteRankOp (starProjLinearOp B)).app M) mx = 0 := Subtype.ext <| by
    change B.toSubmodule.starProjection x = 0; rw [Submodule.starProjection_apply]
    exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hxB)
  rw [harg, map_zero, ZeroMemClass.coe_zero, Submodule.starProjection_apply,
    ZeroMemClass.coe_eq_zero] at happ
  exact Submodule.orthogonalProjectionOnto_eq_zero_iff.mp happ
/-- Uniqueness of $N \in \mathscr{F}(H)$ for $H(\gamma^{P_N}, -)$ (`sn-article.tex:206`). -/
theorem boundedNormalDual_mkObj_injective :
    Function.Injective (BoundedNormalDual.mkObj (𝕜 := 𝕜) (H := H)) := fun N₁ N₂ hEq ↦ by
  have hR : GreenR (coneOfFiniteRankOp (starProjLinearOp N₁))
      (coneOfFiniteRankOp (starProjLinearOp N₂)) := by
    simpa [NormalDual.mkObj_eq_mkObj_iff] using congrArg BoundedNormalDual.toNormalDual hEq
  exact FinDimSubspaceCat.ext (Submodule.orthogonalComplement_eq_orthogonalComplement.mp
    (le_antisymm (orthogonal_le_of_greenRLE_starProj hR.2)
      (orthogonal_le_of_greenRLE_starProj hR.1)))
@[simp] theorem boundedNormalDual_mkObj_eq_iff (N₁ N₂ : FinDimSubspaceCat 𝕜 H) :
    BoundedNormalDual.mkObj N₁ = BoundedNormalDual.mkObj N₂ ↔ N₁ = N₂ :=
  boundedNormalDual_mkObj_injective.eq_iff
private theorem starProj_subLE_iff (N₁ N₂ : FinDimSubspaceCat 𝕜 H) :
    subLE (BoundedNormalDual.mkObj N₁) (BoundedNormalDual.mkObj N₂) ↔ subLE N₁ N₂ := by
  rw [BoundedNormalDual.subLE_iff, BoundedNormalDual.mkObj_toNormalDual,
    BoundedNormalDual.mkObj_toNormalDual, NormalDual.subLE_mkObj_iff]
  refine ⟨fun hR ↦ Submodule.orthogonal_le_orthogonal_iff.mp
      (orthogonal_le_of_greenRLE_starProj hR), fun hle ↦ ?_⟩
  have hcone : coneOfFiniteRankOp (starProjLinearOp N₂) *
      coneOfFiniteRankOp (starProjLinearOp N₁) = coneOfFiniteRankOp (starProjLinearOp N₁) := by
    rw [coneOfFiniteRankOp_mul]; congr 1; ext x
    change N₁.toSubmodule.starProjection (N₂.toSubmodule.starProjection x) =
      N₁.toSubmodule.starProjection x
    rw [Submodule.starProjection_apply, Submodule.orthogonalProjectionOnto_starProjection_of_le
      hle, Submodule.starProjection_apply]
  exact hcone ▸ greenRLE_mul_right _ _
/-- Every $F \in B^*\mathscr{F}(H)$ equals $H(\gamma^{P_N}, -)$ for a unique $N \in \mathscr{F}(H)$
(`sn-article.tex:185–188, 206`). -/
theorem mem_boundedNormalDual_iff [CompleteSpace H] (F : BoundedNormalDual 𝕜 H) :
    ∃! N : FinDimSubspaceCat 𝕜 H, F = BoundedNormalDual.mkObj N :=
  let ⟨N, hN⟩ := (isBoundedNormalDualObj_iff_exists_starProj F.toNormalDual).mp F.isBoundedObj
  ⟨N, BoundedNormalDual.ext hN, fun _ hN' ↦
    boundedNormalDual_mkObj_injective (hN'.symm.trans (BoundedNormalDual.ext hN))⟩
end BoundedNormalDualDef

/-! ### 3. Hilbert Dual $\mathscr{F}(H')$ and $\mathscr{F}(H') \cong B^*\mathscr{F}(H)$ -/
section DualTransposeHelpers
open FinDimSubspaceCat (hom eqToHom_apply_coe)
variable {𝕜 : Type*} {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
/-- Transpose $B' : H' \to H'$ of $B : H \to H$, acting by $B'(f) = f \circ B$. -/
noncomputable def strongDualTranspose (B : H →L[𝕜] H) : StrongDual 𝕜 H →L[𝕜] StrongDual 𝕜 H :=
  (ContinuousLinearMap.compL 𝕜 H H 𝕜).flip B
theorem strongDualTranspose_def (B : H →L[𝕜] H) :
    strongDualTranspose B = (ContinuousLinearMap.compL 𝕜 H H 𝕜).flip B := by rfl
@[simp, grind =] theorem strongDualTranspose_apply (B : H →L[𝕜] H) (f : StrongDual 𝕜 H)
    (x : H) : strongDualTranspose B f x = f (B x) := by rfl
/-- Bounded operator $P_M A^* P_N : H \to H$ for $A : M \to N$ (`sn-article.tex:192`). -/
noncomputable def adjointFinDimOp {M N : FinDimSubspaceCat 𝕜 H} (A : M ⟶ N) : H →L[𝕜] H :=
  M.toSubmodule.subtypeL.comp
    ((hom A).adjoint.toContinuousLinearMap.comp N.toSubmodule.orthogonalProjectionOnto)
theorem adjointFinDimOp_def {M N : FinDimSubspaceCat 𝕜 H} (A : M ⟶ N) : adjointFinDimOp A =
    M.toSubmodule.subtypeL.comp ((hom A).adjoint.toContinuousLinearMap.comp
      N.toSubmodule.orthogonalProjectionOnto) := by rfl
@[simp, grind =] theorem adjointFinDimOp_apply {M N : FinDimSubspaceCat 𝕜 H} (A : M ⟶ N) (x : H) :
    adjointFinDimOp A x = ((hom A).adjoint (N.toSubmodule.orthogonalProjectionOnto x) : H) := by
  rfl
end DualTransposeHelpers

section DualCategoryAndIso
open FinDimSubspaceCat (hom hom_ext eqToHom_apply_coe incl_apply_coe)
open InnerProductSpace (toDual)
variable {𝕜 : Type*} {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]
private noncomputable def conjSubspace {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (e : E ≃ₗᵢ⋆[𝕜] F) (M : FinDimSubspaceCat 𝕜 E) :
    FinDimSubspaceCat 𝕜 F := ⟨Submodule.map (e.toLinearEquiv.toLinearMap : E →ₛₗ[starRingEnd 𝕜] F)
  M.toSubmodule, Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp M.finiteDimensional).map _)⟩
private lemma mem_conjSubspace_iff {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (e : E ≃ₗᵢ⋆[𝕜] F) (M : FinDimSubspaceCat 𝕜 E) (y : F) :
    y ∈ (conjSubspace e M).toSubmodule ↔ e.symm y ∈ M.toSubmodule := Submodule.mem_map.trans
  ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun hy ↦ ⟨_, hy, by simp⟩⟩
private noncomputable def conjHom {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (e : E ≃ₗᵢ⋆[𝕜] F) {M N : FinDimSubspaceCat 𝕜 E}
    (A : M ⟶ N) : conjSubspace e M ⟶ conjSubspace e N where
  toFun y := ⟨e (hom A ⟨e.symm y.1, (mem_conjSubspace_iff e M y.1).mp y.2⟩ : E),
    (mem_conjSubspace_iff e N _).mpr (by simp)⟩
  map_add' y₁ y₂ := Subtype.ext <| by
    change e (hom A ⟨e.symm (y₁.1 + y₂.1), _⟩ : E) = _
    rw [show (⟨e.symm (y₁.1 + y₂.1), _⟩ : M.toSubmodule) = ⟨e.symm y₁.1, (mem_conjSubspace_iff e M
      y₁.1).mp y₁.2⟩ + ⟨e.symm y₂.1, (mem_conjSubspace_iff e M y₂.1).mp y₂.2⟩ from
      Subtype.ext (map_add _ _ _), map_add, Submodule.coe_add, map_add]; rfl
  map_smul' c y := Subtype.ext <| by
    change e (hom A ⟨e.symm (c • y.1), _⟩ : E) = _
    rw [show (⟨e.symm (c • y.1), _⟩ : M.toSubmodule) = starRingEnd 𝕜 c • ⟨e.symm y.1,
      (mem_conjSubspace_iff e M y.1).mp y.2⟩ from Subtype.ext (map_smulₛₗ e.symm c y.1),
      map_smul]; exact (map_smulₛₗ e _ _).trans (by simp)
/-- Finite-dimensional subspace $M' = \{f_m \mid m \in M\}$ of $H'$ (`sn-article.tex:190–191`). -/
noncomputable def dualSubspace (M : FinDimSubspaceCat 𝕜 H) :
    FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H) := conjSubspace (toDual 𝕜 H) M
theorem dualSubspace_def (M : FinDimSubspaceCat 𝕜 H) : (dualSubspace M).toSubmodule =
    Submodule.map ((toDual 𝕜 H).toLinearEquiv.toLinearMap : H →ₛₗ[starRingEnd 𝕜] StrongDual 𝕜 H)
      M.toSubmodule := by rfl
@[simp, grind =] theorem mem_dualSubspace_iff (M : FinDimSubspaceCat 𝕜 H) (f : StrongDual 𝕜 H) :
    f ∈ (dualSubspace M).toSubmodule ↔ (toDual 𝕜 H).symm f ∈ M.toSubmodule :=
  mem_conjSubspace_iff _ M f
theorem toDual_mem_dualSubspace {M : FinDimSubspaceCat 𝕜 H} {m : H} (hm : m ∈ M.toSubmodule) :
    toDual 𝕜 H m ∈ (dualSubspace M).toSubmodule := by simp [hm]
/-- Preimage subspace in $\mathscr{F}(H)$ of $K \in \mathscr{F}(H')$ (`sn-article.tex:190–191`). -/
noncomputable def preDualSubspace (K : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)) :
    FinDimSubspaceCat 𝕜 H := conjSubspace (toDual 𝕜 H).symm K
theorem preDualSubspace_def (K : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)) :
    (preDualSubspace K).toSubmodule = Submodule.map ((toDual 𝕜 H).symm.toLinearEquiv.toLinearMap :
      StrongDual 𝕜 H →ₛₗ[starRingEnd 𝕜] H) K.toSubmodule := by rfl
@[simp, grind =] theorem mem_preDualSubspace_iff (K : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H))
    (x : H) : x ∈ (preDualSubspace K).toSubmodule ↔ toDual 𝕜 H x ∈ K.toSubmodule :=
  mem_conjSubspace_iff _ K x
theorem toDual_symm_mem_preDualSubspace {K : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)}
    {f : StrongDual 𝕜 H} (hf : f ∈ K.toSubmodule) :
    (toDual 𝕜 H).symm f ∈ (preDualSubspace K).toSubmodule := by simp [hf]
@[simp] theorem preDualSubspace_dualSubspace (M : FinDimSubspaceCat 𝕜 H) :
    preDualSubspace (dualSubspace M) = M := FinDimSubspaceCat.ext <| by ext x; simp
@[simp] theorem dualSubspace_preDualSubspace (K : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)) :
    dualSubspace (preDualSubspace K) = K := FinDimSubspaceCat.ext <| by ext f; simp
theorem dualSubspace_le_iff (M N : FinDimSubspaceCat 𝕜 H) :
    subLE (dualSubspace M) (dualSubspace N) ↔ subLE M N :=
  ⟨fun h _ hm ↦ by simpa [mem_dualSubspace_iff] using h (toDual_mem_dualSubspace hm),
    fun h _ hf ↦ (mem_dualSubspace_iff N _).mpr (h ((mem_dualSubspace_iff M _).mp hf))⟩
theorem preDualSubspace_le_iff (K₁ K₂ : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)) :
    subLE (preDualSubspace K₁) (preDualSubspace K₂) ↔ subLE K₁ K₂ := by
  rw [← dualSubspace_le_iff, dualSubspace_preDualSubspace, dualSubspace_preDualSubspace]
/-- Dual morphism $M' \to N'$ induced by $A : M \to N$, mapping $f_m \mapsto f_{A(m)}$
(`sn-article.tex:192–194`). -/
noncomputable def dualHomOfMap {M N : FinDimSubspaceCat 𝕜 H} (A : M ⟶ N) :
    dualSubspace M ⟶ dualSubspace N := conjHom (toDual 𝕜 H) A
theorem dualHomOfMap_def {M N : FinDimSubspaceCat 𝕜 H} (A : M ⟶ N)
    (f : (dualSubspace M).toSubmodule) : (hom (dualHomOfMap A) f : StrongDual 𝕜 H) = toDual 𝕜 H
      (hom A ⟨(toDual 𝕜 H).symm f.1, (mem_dualSubspace_iff M f.1).mp f.2⟩ : H) := by rfl
@[simp, grind =] theorem dualHomOfMap_apply_coe {M N : FinDimSubspaceCat 𝕜 H} (A : M ⟶ N)
    (f : (dualSubspace M).toSubmodule) : (hom (dualHomOfMap A) f : StrongDual 𝕜 H) = toDual 𝕜 H
      (hom A ⟨(toDual 𝕜 H).symm f.1, (mem_dualSubspace_iff M f.1).mp f.2⟩ : H) := by rfl
theorem dualHomOfMap_apply_toDual {M N : FinDimSubspaceCat 𝕜 H} (A : M ⟶ N)
    (m : M.toSubmodule) : (hom (dualHomOfMap A) ⟨toDual 𝕜 H m.1,
      toDual_mem_dualSubspace m.2⟩ : StrongDual 𝕜 H) = toDual 𝕜 H (hom A m : H) := by simp
/-- `dualHomOfMap A` agrees with the transpose of $P_M \circ A^* \circ P_N$ restricted to $M'$
(`sn-article.tex:192–194`). -/
theorem dualHomOfMap_eq_transpose {M N : FinDimSubspaceCat 𝕜 H} (A : M ⟶ N)
    (f : (dualSubspace M).toSubmodule) :
    (hom (dualHomOfMap A) f : StrongDual 𝕜 H) = strongDualTranspose (adjointFinDimOp A) f.1 := by
  let m : M.toSubmodule := ⟨(toDual 𝕜 H).symm f.1, (mem_dualSubspace_iff M f.1).mp f.2⟩
  rw [show f = ⟨toDual 𝕜 H m.1, toDual_mem_dualSubspace m.2⟩ from Subtype.ext
    (LinearIsometryEquiv.apply_symm_apply _ _).symm]; ext x
  rw [dualHomOfMap_apply_toDual, strongDualTranspose_apply, adjointFinDimOp_apply]
  change inner 𝕜 (hom A m : H) x =
    inner 𝕜 (m : M.toSubmodule) ((hom A).adjoint (N.toSubmodule.orthogonalProjectionOnto x))
  rw [LinearMap.adjoint_inner_right, Submodule.coe_inner,
    Submodule.coe_orthogonalProjectionOnto_apply, ← ContinuousLinearMap.adjoint_inner_left
    N.toSubmodule.starProjection, (isSelfAdjoint_starProjection N.toSubmodule).adjoint_eq,
    Submodule.starProjection_eq_self_iff.mpr (hom A m).2]
@[simp] theorem dualHomOfMap_id (M : FinDimSubspaceCat 𝕜 H) :
    dualHomOfMap (𝟙 M) = 𝟙 (dualSubspace M) := hom_ext fun _ ↦ Subtype.ext (by simp)
@[simp] theorem dualHomOfMap_comp {L M N : FinDimSubspaceCat 𝕜 H} (A : L ⟶ M) (B : M ⟶ N) :
    dualHomOfMap (A ≫ B) = dualHomOfMap A ≫ dualHomOfMap B := hom_ext fun _ ↦ Subtype.ext (by simp)
@[simp] theorem dualHomOfMap_incl {M N : FinDimSubspaceCat 𝕜 H} (h : subLE M N) :
    dualHomOfMap (incl h : M ⟶ N) = incl ((dualSubspace_le_iff M N).mpr h) :=
  hom_ext fun _ ↦ Subtype.ext (by simp)
/-- Dual morphism $(P_{N_2} T P_{N_1})'|_{N_1'} : N_1' \to N_2'$ sending $f_m \mapsto f_{T^*(m)}$
(`sn-article.tex:196–197`). -/
noncomputable def dualMapOfHom {M N : FinDimSubspaceCat 𝕜 H} (T : N ⟶ M) :
    dualSubspace M ⟶ dualSubspace N := dualHomOfMap (LinearMap.adjoint (hom T))
theorem dualMapOfHom_def {M N : FinDimSubspaceCat 𝕜 H} (T : N ⟶ M) :
    dualMapOfHom T = dualHomOfMap (LinearMap.adjoint (hom T)) := by rfl
@[simp, grind =] theorem dualMapOfHom_apply_toDual {M N : FinDimSubspaceCat 𝕜 H} (T : N ⟶ M)
    (m : M.toSubmodule) : (hom (dualMapOfHom T) ⟨toDual 𝕜 H m.1, toDual_mem_dualSubspace m.2⟩ :
      StrongDual 𝕜 H) = toDual 𝕜 H ((LinearMap.adjoint (hom T) m : N.toSubmodule) : H) :=
  dualHomOfMap_apply_toDual _ m
theorem dualMapOfHom_eq_transpose {M N : FinDimSubspaceCat 𝕜 H} (T : N ⟶ M)
    (f : (dualSubspace M).toSubmodule) : (hom (dualMapOfHom T) f : StrongDual 𝕜 H) =
      strongDualTranspose (M.toSubmodule.subtypeL.comp ((hom T).toContinuousLinearMap.comp
        N.toSubmodule.orthogonalProjectionOnto)) f.1 := by
  rw [dualMapOfHom_def, dualHomOfMap_eq_transpose, adjointFinDimOp_def, LinearMap.adjoint_adjoint]
/-- Preimage morphism $K_1^\# \to K_2^\#$ induced by $\varphi : K_1 \to K_2$. -/
noncomputable def preDualHomOfMap {K₁ K₂ : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)} (φ : K₁ ⟶ K₂) :
    preDualSubspace K₁ ⟶ preDualSubspace K₂ := conjHom (toDual 𝕜 H).symm φ
theorem preDualHomOfMap_def {K₁ K₂ : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)} (φ : K₁ ⟶ K₂)
    (m : (preDualSubspace K₁).toSubmodule) : (hom (preDualHomOfMap φ) m : H) = (toDual 𝕜 H).symm
      (hom φ ⟨toDual 𝕜 H m.1, (mem_preDualSubspace_iff K₁ m.1).mp m.2⟩ : StrongDual 𝕜 H) := by rfl
@[simp, grind =] theorem preDualHomOfMap_apply_coe {K₁ K₂ : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)}
    (φ : K₁ ⟶ K₂) (m : (preDualSubspace K₁).toSubmodule) : (hom (preDualHomOfMap φ) m : H) =
      (toDual 𝕜 H).symm (hom φ ⟨toDual 𝕜 H m.1, (mem_preDualSubspace_iff K₁ m.1).mp m.2⟩ :
        StrongDual 𝕜 H) := by rfl
theorem preDualHomOfMap_apply_toDual_symm {K₁ K₂ : FinDimSubspaceCat 𝕜
    (StrongDual 𝕜 H)} (φ : K₁ ⟶ K₂) (f : K₁.toSubmodule) : (hom (preDualHomOfMap φ)
      ⟨(toDual 𝕜 H).symm f.1, toDual_symm_mem_preDualSubspace f.2⟩ : H) =
      (toDual 𝕜 H).symm (hom φ f : StrongDual 𝕜 H) := by simp
@[simp] theorem preDualHomOfMap_id (K : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)) :
    preDualHomOfMap (𝟙 K) = 𝟙 (preDualSubspace K) := hom_ext fun _ ↦ Subtype.ext (by simp)
@[simp] theorem preDualHomOfMap_comp {K₁ K₂ K₃ : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)}
    (φ : K₁ ⟶ K₂) (ψ : K₂ ⟶ K₃) : preDualHomOfMap (φ ≫ ψ) = preDualHomOfMap φ ≫
      preDualHomOfMap ψ := hom_ext fun _ ↦ Subtype.ext (by simp)
@[simp] theorem preDualHomOfMap_incl {K₁ K₂ : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)}
    (h : subLE K₁ K₂) : preDualHomOfMap (incl h : K₁ ⟶ K₂) =
      incl ((preDualSubspace_le_iff K₁ K₂).mpr h) := hom_ext fun _ ↦ Subtype.ext (by simp)
/-- Normal category isomorphism $\mathscr{F}(H') \cong \mathscr{F}(H)$ via Fréchet–Riesz
duality (`sn-article.tex:240`). -/
noncomputable def finDimSubspaceDualNormalCatIso :
    NormalCatIso (FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)) (FinDimSubspaceCat 𝕜 H) where
  functor := ⟨preDualSubspace, preDualHomOfMap, preDualHomOfMap_id, preDualHomOfMap_comp⟩
  inverse := ⟨dualSubspace, dualHomOfMap, dualHomOfMap_id, dualHomOfMap_comp⟩
  inv_obj_functor := dualSubspace_preDualSubspace; functor_obj_inv := preDualSubspace_dualSubspace
  inv_map_functor _ := hom_ext fun _ ↦ Subtype.ext (by simp [eqToHom_apply_coe])
  functor_map_inv _ := hom_ext fun _ ↦ Subtype.ext (by simp [eqToHom_apply_coe])
  isInclusionPreserving_functor := ⟨fun h ↦ ⟨(preDualSubspace_le_iff _ _).mpr h, by simp⟩⟩
  isInclusionPreserving_inverse := ⟨fun h ↦ ⟨(dualSubspace_le_iff _ _).mpr h, by simp⟩⟩
@[simp] theorem finDimSubspaceDualNormalCatIso_functor_obj (K : FinDimSubspaceCat 𝕜
    (StrongDual 𝕜 H)) : finDimSubspaceDualNormalCatIso.functor.obj K = preDualSubspace K := by rfl
@[simp] theorem finDimSubspaceDualNormalCatIso_inverse_obj (M : FinDimSubspaceCat 𝕜 H) :
    finDimSubspaceDualNormalCatIso.inverse.obj M = dualSubspace M := by rfl
theorem finDimSubspaceDualNormalCatIso_functor_map {K₁ K₂ : FinDimSubspaceCat 𝕜
    (StrongDual 𝕜 H)} (φ : K₁ ⟶ K₂) :
    finDimSubspaceDualNormalCatIso.functor.map φ =
      eqToHom (finDimSubspaceDualNormalCatIso_functor_obj K₁) ≫ preDualHomOfMap φ ≫
        eqToHom (finDimSubspaceDualNormalCatIso_functor_obj K₂).symm := by rfl
theorem finDimSubspaceDualNormalCatIso_inverse_map {M N : FinDimSubspaceCat 𝕜 H} (A : M ⟶ N) :
    finDimSubspaceDualNormalCatIso.inverse.map A =
      eqToHom (finDimSubspaceDualNormalCatIso_inverse_obj M) ≫ dualHomOfMap A ≫
        eqToHom (finDimSubspaceDualNormalCatIso_inverse_obj N).symm := by rfl
theorem finDimSubspaceDualNormalCatIso_symm_mapCone_app_apply_coe
    (γ : Cone (FinDimSubspaceCat 𝕜 H)) (M' : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H))
    (f : M'.toSubmodule) :
    (hom ((finDimSubspaceDualNormalCatIso.symm.mapCone γ).app M') f : StrongDual 𝕜 H) =
      toDual 𝕜 H (hom (γ.app (preDualSubspace M'))
        ⟨(toDual 𝕜 H).symm f.1, (mem_preDualSubspace_iff M' _).mpr (by simp)⟩).1 := by
  change (hom (eqToHom (dualSubspace_preDualSubspace M').symm ≫
      dualHomOfMap (γ.app (preDualSubspace M'))) f : StrongDual 𝕜 H) = _
  rw [FinDimSubspaceCat.comp_apply, dualHomOfMap_apply_coe]
  simp only [eqToHom_apply_coe]
/-- Normal category structure on $\mathscr{F}(H')$ via Fréchet–Riesz duality. -/
noncomputable instance FinDimSubspaceCat.instNormalCategoryStrongDual : NormalCategory
    (FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)) := finDimSubspaceDualNormalCatIso.normalCategoryOfRight
/-- Forward functor $F : \mathscr{F}(H') \to B^*\mathscr{F}(H)$ sending $K$ (`= N'`) to
$H(\gamma^{P_N}, -)$ and $\varphi$ to $\mu_{T^*}$ (`sn-article.tex:194–205`). -/
noncomputable def dualToBoundedNormalDualFunctor :
    FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H) ⥤ BoundedNormalDual 𝕜 H where
  obj K := BoundedNormalDual.mkObj (preDualSubspace K)
  map {K₁ K₂} φ :=
    let N₁ := preDualSubspace K₁; let N₂ := preDualSubspace K₂
    muTransform (isIdempotentElem_starProjLinearOp N₁) (isIdempotentElem_starProjLinearOp N₂)
      (eqToHom (projSubspace_starProjLinearOp N₂) ≫ LinearMap.adjoint (hom (preDualHomOfMap φ)) ≫
        eqToHom (projSubspace_starProjLinearOp N₁).symm)
  map_id K := by
    have hid : LinearMap.adjoint (hom (preDualHomOfMap (𝟙 K))) = 𝟙 (preDualSubspace K) := by
      rw [preDualHomOfMap_id]; exact LinearMap.adjoint_id
    change muTransform _ _ (eqToHom _ ≫ _ ≫ eqToHom _) = 𝟙 (BoundedNormalDual.mkObj _)
    rw [hid, Category.id_comp, eqToHom_trans, eqToHom_refl, muTransform_id]; rfl
  map_comp {K₁ K₂ K₃} φ₁ φ₂ := by
    let adj {A B : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)} (φ : A ⟶ B) :
        preDualSubspace B ⟶ preDualSubspace A := LinearMap.adjoint (hom (preDualHomOfMap φ))
    have hcomp : adj (φ₁ ≫ φ₂) = adj φ₂ ≫ adj φ₁ := by
      change LinearMap.adjoint (hom (preDualHomOfMap (φ₁ ≫ φ₂))) = (adj φ₁).comp (adj φ₂)
      rw [preDualHomOfMap_comp]; exact LinearMap.adjoint_comp _ _
    change muTransform _ _ (eqToHom _ ≫ adj (φ₁ ≫ φ₂) ≫ eqToHom _) =
      muTransform _ _ (eqToHom _ ≫ adj φ₁ ≫ eqToHom _) ≫
        muTransform _ _ (eqToHom _ ≫ adj φ₂ ≫ eqToHom _)
    rw [hcomp, muTransform_comp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
theorem dualToBoundedNormalDualFunctor_def : (dualToBoundedNormalDualFunctor (𝕜 := 𝕜)
    (H := H)).obj = fun K ↦ BoundedNormalDual.mkObj (preDualSubspace K) := by rfl
@[simp, grind =] theorem dualToBoundedNormalDualFunctor_obj (K : FinDimSubspaceCat 𝕜
    (StrongDual 𝕜 H)) : dualToBoundedNormalDualFunctor.obj K =
      BoundedNormalDual.mkObj (preDualSubspace K) := by rfl
theorem dualToBoundedNormalDualFunctor_obj_dualSubspace (M : FinDimSubspaceCat 𝕜 H) :
    dualToBoundedNormalDualFunctor.obj (dualSubspace M) = BoundedNormalDual.mkObj M := by simp
theorem dualToBoundedNormalDualFunctor_map {K₁ K₂ : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)}
    (φ : K₁ ⟶ K₂) : BoundedNormalDual.hom (dualToBoundedNormalDualFunctor.map φ) =
      eqToHom ((congrArg BoundedNormalDual.toNormalDual (dualToBoundedNormalDualFunctor_obj
        K₁)).trans (BoundedNormalDual.mkObj_toNormalDual _)) ≫ muTransform
          (isIdempotentElem_starProjLinearOp (preDualSubspace K₁))
          (isIdempotentElem_starProjLinearOp (preDualSubspace K₂))
          (eqToHom (projSubspace_starProjLinearOp (preDualSubspace K₂)) ≫ LinearMap.adjoint
            (hom (preDualHomOfMap φ)) ≫ eqToHom (projSubspace_starProjLinearOp _).symm) ≫
        eqToHom ((congrArg BoundedNormalDual.toNormalDual (dualToBoundedNormalDualFunctor_obj
          K₂)).trans (BoundedNormalDual.mkObj_toNormalDual _)).symm := by
  apply NormalDual.hom_ext_val; intro M x
  simp only [NormalDual.eqToHom_comp_hom_comp_eqToHom_apply_coe]; rfl
/-- Explicit action of `dualToBoundedNormalDualFunctor` on `(P_{N_2} T P_{N_1})'|_{N_1'}`,
returning $\mu_{T^*}$ (`sn-article.tex:196–197`). -/
theorem dualToBoundedNormalDualFunctor_map_dualMapOfHom {N₁ N₂ : FinDimSubspaceCat 𝕜 H}
    (T : N₂ ⟶ N₁) : BoundedNormalDual.hom (dualToBoundedNormalDualFunctor.map (dualMapOfHom T)) =
      eqToHom ((congrArg BoundedNormalDual.toNormalDual
          (dualToBoundedNormalDualFunctor_obj_dualSubspace N₁)).trans
        (BoundedNormalDual.mkObj_toNormalDual N₁)) ≫ muTransform
          (isIdempotentElem_starProjLinearOp N₁) (isIdempotentElem_starProjLinearOp N₂)
          (eqToHom (projSubspace_starProjLinearOp N₂) ≫ T ≫
            eqToHom (projSubspace_starProjLinearOp N₁).symm) ≫ eqToHom ((congrArg
          BoundedNormalDual.toNormalDual (dualToBoundedNormalDualFunctor_obj_dualSubspace
          N₂)).trans (BoundedNormalDual.mkObj_toNormalDual N₂)).symm := by
  have hM₁ := preDualSubspace_dualSubspace N₁; have hM₂ := preDualSubspace_dualSubspace N₂
  have hpre : preDualHomOfMap (dualMapOfHom T) = eqToHom hM₁ ≫ LinearMap.adjoint (hom T) ≫
      eqToHom hM₂.symm := hom_ext fun _ ↦ Subtype.ext <| by
    simp only [FinDimSubspaceCat.comp_apply, eqToHom_apply_coe, preDualHomOfMap_apply_coe,
      dualMapOfHom_def, dualHomOfMap_apply_coe, LinearIsometryEquiv.symm_apply_apply]
    exact congrArg (fun u : N₁.toSubmodule ↦ (LinearMap.adjoint (hom T) u : H))
      (Subtype.ext (eqToHom_apply_coe hM₁ _).symm)
  let L (M₁ M₂ : FinDimSubspaceCat 𝕜 H) (A : M₂ ⟶ M₁) := muTransform
    (isIdempotentElem_starProjLinearOp M₁) (isIdempotentElem_starProjLinearOp M₂)
    (eqToHom (projSubspace_starProjLinearOp M₂) ≫ A ≫
      eqToHom (projSubspace_starProjLinearOp M₁).symm)
  have hMain : ∀ {M₁ M₂} (e₁ : M₁ = N₁) (e₂ : M₂ = N₂) (B : M₁ ⟶ M₂),
      B = eqToHom e₁ ≫ LinearMap.adjoint (hom T) ≫ eqToHom e₂.symm → ∀ {F₁ F₂} (p₁ : F₁ = _)
        (p₂ : _ = F₂) (q₁ : F₁ = _) (q₂ : _ = F₂), eqToHom p₁ ≫ L M₁ M₂ (LinearMap.adjoint (hom B))
        ≫ eqToHom p₂ = eqToHom q₁ ≫ L N₁ N₂ T ≫ eqToHom q₂ := by
    rintro M₁ M₂ rfl rfl B rfl F₁ F₂ p₁ p₂ q₁ q₂; simp [L, LinearMap.adjoint_adjoint]
  rw [dualToBoundedNormalDualFunctor_map]; exact hMain hM₁ hM₂ _ hpre _ _ _ _
private theorem dualToBoundedNormalDualFunctor_map_incl
    {K₁ K₂ : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)} (hK : subLE K₁ K₂) :
    dualToBoundedNormalDualFunctor.map (incl hK) = incl ((starProj_subLE_iff (preDualSubspace K₁)
      (preDualSubspace K₂)).mpr ((preDualSubspace_le_iff K₁ K₂).mpr hK)) := by
  let N₁ := preDualSubspace K₁; let N₂ := preDualSubspace K₂
  have hN : N₁.toSubmodule ≤ N₂.toSubmodule := (preDualSubspace_le_iff K₁ K₂).mpr hK
  have hAdj : LinearMap.adjoint (hom (preDualHomOfMap (incl hK))) =
      N₁.toSubmodule.orthogonalProjectionOnto.toLinearMap.comp N₂.toSubmodule.subtype := by
    rw [preDualHomOfMap_incl hK, eq_comm, LinearMap.eq_adjoint_iff]; intro n₂ n₁
    simp only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
      Submodule.coe_subtype, Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply]
    rw [← ContinuousLinearMap.adjoint_inner_right N₁.toSubmodule.starProjection,
      (isSelfAdjoint_starProjection N₁.toSubmodule).adjoint_eq,
      Submodule.starProjection_eq_self_iff.mpr n₁.2, incl_apply_coe]
  apply BoundedNormalDual.hom_ext_val; intro M ⟨γ, hγ⟩
  obtain ⟨A, rfl⟩ := (mem_normalDual_mkObj_iff_eq_coneOfFiniteRankOp
    (isIdempotentElem_starProjLinearOp N₁)).mp hγ
  rw [BoundedNormalDual.incl_hom]; erw [muTransform_apply_coe, NormalDual.incl_app_apply_coe]
  congr 1; ext x; rw [liftFinDimHom_apply, liftFinDimHom_apply, FinDimSubspaceCat.comp_apply]
  refine congrArg (fun w : (projSubspace (starProjLinearOp N₁)).toSubmodule ↦ (hom A w : H))
    (Subtype.ext ?_)
  rw [FinDimSubspaceCat.comp_apply, FinDimSubspaceCat.comp_apply, eqToHom_apply_coe, hAdj]
  change (N₁.toSubmodule.orthogonalProjectionOnto (hom (eqToHom (projSubspace_starProjLinearOp
    N₂)) ⟨starProjLinearOp N₂ x, ⟨x, rfl⟩⟩ : H) : H) = starProjLinearOp N₁ x
  rw [eqToHom_apply_coe]; dsimp only; rw [starProjLinearOp_apply, starProjLinearOp_apply,
    Submodule.orthogonalProjectionOnto_starProjection_of_le hN, Submodule.starProjection_apply]
noncomputable instance isInclusionPreserving_dualToBoundedNormalDualFunctor :
    IsInclusionPreserving (dualToBoundedNormalDualFunctor (𝕜 := 𝕜) (H := H)) where
  map_incl h := ⟨(starProj_subLE_iff _ _).mpr ((preDualSubspace_le_iff _ _).mpr h),
    dualToBoundedNormalDualFunctor_map_incl h⟩
noncomputable instance full_dualToBoundedNormalDualFunctor :
    (dualToBoundedNormalDualFunctor (𝕜 := 𝕜) (H := H)).Full where
  map_surjective {K₁ K₂} μ := by
    let N₁ := preDualSubspace K₁; let N₂ := preDualSubspace K₂
    obtain ⟨T', hT', -⟩ := existsUnique_muTransform
      (isIdempotentElem_starProjLinearOp N₁) (isIdempotentElem_starProjLinearOp N₂) μ
    let T : N₂ ⟶ N₁ := eqToHom (projSubspace_starProjLinearOp N₂).symm ≫ T' ≫
      eqToHom (projSubspace_starProjLinearOp N₁)
    let φ : K₁ ⟶ K₂ := eqToHom (dualSubspace_preDualSubspace K₁).symm ≫
      dualHomOfMap (LinearMap.adjoint (hom T)) ≫ eqToHom (dualSubspace_preDualSubspace K₂)
    have hpre : preDualHomOfMap φ = LinearMap.adjoint (hom T) :=
      hom_ext fun _ ↦ Subtype.ext (by simp [φ, eqToHom_apply_coe])
    refine ⟨φ, ?_⟩; change muTransform _ _ _ = μ
    rw [show eqToHom (projSubspace_starProjLinearOp N₂) ≫ LinearMap.adjoint (hom
        (preDualHomOfMap φ)) ≫ eqToHom (projSubspace_starProjLinearOp N₁).symm = T' by
      rw [hpre, LinearMap.adjoint_adjoint]; simp [T], ← hT']
noncomputable instance faithful_dualToBoundedNormalDualFunctor :
    (dualToBoundedNormalDualFunctor (𝕜 := 𝕜) (H := H)).Faithful where
  map_injective {K₁ K₂ φ₁ φ₂} hEq := by
    let N₁ := preDualSubspace K₁; let N₂ := preDualSubspace K₂
    have hT : LinearMap.adjoint (hom (preDualHomOfMap φ₁)) =
        LinearMap.adjoint (hom (preDualHomOfMap φ₂)) := by
      simpa [Category.assoc] using congrArg (fun f ↦
        eqToHom (projSubspace_starProjLinearOp N₂).symm ≫ f ≫
          eqToHom (projSubspace_starProjLinearOp N₁))
        (muTransform_injective (isIdempotentElem_starProjLinearOp N₁)
          (isIdempotentElem_starProjLinearOp N₂) hEq)
    have hpre : preDualHomOfMap φ₁ = preDualHomOfMap φ₂ := by
      simpa only [LinearMap.adjoint_adjoint] using congrArg LinearMap.adjoint hT
    exact hom_ext fun f ↦ Subtype.ext <| (toDual 𝕜 H).symm.injective <| by
      simpa only [preDualHomOfMap_apply_toDual_symm] using congrArg
        (fun ψ : preDualSubspace K₁ ⟶ preDualSubspace K₂ ↦
          (hom ψ ⟨(toDual 𝕜 H).symm f.1, toDual_symm_mem_preDualSubspace f.2⟩ : H)) hpre
/-- Chosen inverse object map $F \mapsto N$ satisfying $F = H(\gamma^{P_N}, -)$. -/
noncomputable def boundedNormalDualSubspace (F : BoundedNormalDual 𝕜 H) : FinDimSubspaceCat 𝕜 H :=
  Classical.choose ((isBoundedNormalDualObj_iff_exists_starProj F.toNormalDual).mp F.isBoundedObj)
theorem boundedNormalDualSubspace_def (F : BoundedNormalDual 𝕜 H) : boundedNormalDualSubspace F =
    Classical.choose ((isBoundedNormalDualObj_iff_exists_starProj F.toNormalDual).mp
      F.isBoundedObj) := by rfl
theorem boundedNormalDualSubspace_spec (F : BoundedNormalDual 𝕜 H) : F = BoundedNormalDual.mkObj
    (boundedNormalDualSubspace F) := BoundedNormalDual.ext (Classical.choose_spec
  ((isBoundedNormalDualObj_iff_exists_starProj F.toNormalDual).mp F.isBoundedObj))
@[simp] theorem boundedNormalDualSubspace_mkObj (N : FinDimSubspaceCat 𝕜 H) :
    boundedNormalDualSubspace (BoundedNormalDual.mkObj N) = N :=
  boundedNormalDual_mkObj_injective (boundedNormalDualSubspace_spec _).symm
/-- Inverse functor $B^*\mathscr{F}(H) \to \mathscr{F}(H')$. -/
noncomputable def boundedNormalDualToDualFunctor :
    BoundedNormalDual 𝕜 H ⥤ FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H) where
  obj F := dualSubspace (boundedNormalDualSubspace F)
  map {F₁ F₂} μ := dualToBoundedNormalDualFunctor.preimage (eqToHom
    ((dualToBoundedNormalDualFunctor_obj_dualSubspace _).trans
      (boundedNormalDualSubspace_spec F₁).symm) ≫ μ ≫ eqToHom
    ((dualToBoundedNormalDualFunctor_obj_dualSubspace _).trans
      (boundedNormalDualSubspace_spec F₂).symm).symm)
  map_id F := dualToBoundedNormalDualFunctor.map_injective (by simp [Functor.map_preimage])
  map_comp _ _ := dualToBoundedNormalDualFunctor.map_injective <| by
    simp only [CategoryTheory.Functor.map_comp, Functor.map_preimage, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
theorem boundedNormalDualToDualFunctor_def : (boundedNormalDualToDualFunctor (𝕜 := 𝕜)
    (H := H)).obj = fun F ↦ dualSubspace (boundedNormalDualSubspace F) := by rfl
@[simp, grind =] theorem boundedNormalDualToDualFunctor_obj (F : BoundedNormalDual 𝕜 H) :
    boundedNormalDualToDualFunctor.obj F = dualSubspace (boundedNormalDualSubspace F) := by rfl
theorem dualToBoundedNormalDualFunctor_obj_inv (F : BoundedNormalDual 𝕜 H) :
    dualToBoundedNormalDualFunctor.obj (boundedNormalDualToDualFunctor.obj F) = F := by
  simp [← boundedNormalDualSubspace_spec F]
theorem boundedNormalDualToDualFunctor_map {F₁ F₂ : BoundedNormalDual 𝕜 H} (μ : F₁ ⟶ F₂) :
    dualToBoundedNormalDualFunctor.map (boundedNormalDualToDualFunctor.map μ) = eqToHom
      (dualToBoundedNormalDualFunctor_obj_inv F₁) ≫ μ ≫
        eqToHom (dualToBoundedNormalDualFunctor_obj_inv F₂).symm := Functor.map_preimage _ _
noncomputable instance isInclusionPreserving_boundedNormalDualToDualFunctor :
    IsInclusionPreserving (boundedNormalDualToDualFunctor (𝕜 := 𝕜) (H := H)) where
  map_incl {F₁ F₂} hF := by
    have hK : subLE (boundedNormalDualToDualFunctor.obj F₁)
        (boundedNormalDualToDualFunctor.obj F₂) := (dualSubspace_le_iff _ _).mpr <| by
      rw [← starProj_subLE_iff, ← boundedNormalDualSubspace_spec F₁,
        ← boundedNormalDualSubspace_spec F₂]; exact hF
    refine ⟨hK, dualToBoundedNormalDualFunctor.map_injective ?_⟩
    rw [boundedNormalDualToDualFunctor_map,
      isInclusionPreserving_dualToBoundedNormalDualFunctor.map_incl_eq hK]
    exact BoundedNormalDual.hom_ext_val fun _ _ ↦ by simp only [BoundedNormalDual.comp_hom,
      BoundedNormalDual.eqToHom_hom, BoundedNormalDual.incl_hom,
      NormalDual.eqToHom_comp_hom_comp_eqToHom_apply_coe, NormalDual.incl_app_apply_coe]
private lemma map_eqToHom_local {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {a b : C} (h : a = b) : F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by subst h; simp
/-- **Theorem (`sn-article.tex:207–209`)**: normal category isomorphism
$\mathscr{F}(H') \cong B^*\mathscr{F}(H)$. -/
noncomputable def dualCategoryIsoBoundedNormalDual :
    NormalCatIso (FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)) (BoundedNormalDual 𝕜 H) where
  functor := dualToBoundedNormalDualFunctor; inverse := boundedNormalDualToDualFunctor
  inv_obj_functor K := by simp
  functor_obj_inv F := dualToBoundedNormalDualFunctor_obj_inv F
  inv_map_functor _ := dualToBoundedNormalDualFunctor.map_injective <| by
    simp only [CategoryTheory.Functor.map_comp, map_eqToHom_local,
      boundedNormalDualToDualFunctor_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, eqToHom_trans, Category.comp_id]
  functor_map_inv _ := by
    change eqToHom _ ≫ dualToBoundedNormalDualFunctor.map (boundedNormalDualToDualFunctor.map _)
      ≫ eqToHom _ = _
    simp only [boundedNormalDualToDualFunctor_map, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp, eqToHom_trans, Category.comp_id]
  isInclusionPreserving_functor := isInclusionPreserving_dualToBoundedNormalDualFunctor
  isInclusionPreserving_inverse := isInclusionPreserving_boundedNormalDualToDualFunctor
@[simp, grind =] theorem dualCategoryIsoBoundedNormalDual_functor :
    (dualCategoryIsoBoundedNormalDual (𝕜 := 𝕜) (H := H)).functor =
      dualToBoundedNormalDualFunctor := by rfl
@[simp, grind =] theorem dualCategoryIsoBoundedNormalDual_inverse :
    (dualCategoryIsoBoundedNormalDual (𝕜 := 𝕜) (H := H)).inverse =
      boundedNormalDualToDualFunctor := by rfl
/-- **Theorem (`sn-article.tex:207–209`)**: `BoundedNormalDual 𝕜 H` ($B^*\mathscr{F}(H)$) is a
normal category, transported from $\mathscr{F}(H')$ along `dualCategoryIsoBoundedNormalDual`. -/
noncomputable instance BoundedNormalDual.instNormalCategory : NormalCategory
    (BoundedNormalDual 𝕜 H) := dualCategoryIsoBoundedNormalDual.symm.normalCategoryOfRight
end DualCategoryAndIso
end Papers.arxiv_2606_17796
