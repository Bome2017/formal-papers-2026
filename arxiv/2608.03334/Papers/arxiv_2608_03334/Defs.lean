module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Ranjan Bhuia, "Nearly invariant
   subspaces and weighted dual truncated Toeplitz operators", arXiv:2608.03334,
   https://arxiv.org/abs/2608.03334. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Fourier.Hardy.Hankel.Basic
public import PaperLib.Analysis.Complex.HardySpace.ModelSpace.CompressedShift
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Shared Definitions and Operator APIs for Weighted Dual Truncated Toeplitz Operators

Core definitions and basic Hilbert-space APIs for the formalization of Sudip Ranjan Bhuia,
*Nearly invariant subspaces and weighted dual truncated Toeplitz operators* (`arXiv:2608.03334`),
built directly on canonical `TauCeti.HardySpace` and `HardyModelSpace.hardyModelSpace` carriers.

## Main declarations

* `Papers.arxiv_2608_03334.IsNearlyBackwardShiftInvariant` — nearly $S^*$-invariant subspaces of
  $H^2(\mathbb{T})$.
* `Papers.arxiv_2608_03334.IsExtremalFunction` — extremal function $h \in \mathcal{M}$.
* `Papers.arxiv_2608_03334.IsIsometricMultiplier` — isometric multiplication $\mathcal{M} = h K$.
* `Papers.arxiv_2608_03334.hittUnitary` and `Papers.arxiv_2608_03334.hittIsometry` — canonical
  unitary $V : K \simeqₗᵢ[ℂ] \mathcal{M}$ and ambient isometry $V : K \toₗᵢ[ℂ] L^2(\mathbb{T})$.
* `Papers.arxiv_2608_03334.dualToeplitz`, `Papers.arxiv_2608_03334.symbolFlip`, and
  `Papers.arxiv_2608_03334.hardyFlip_conj_dualToeplitz` — classical dual Toeplitz operator
  $S_\varphi$ and its unitary equivalence $U S_\varphi U^* = T_{\tilde\varphi}$.
* `Papers.arxiv_2608_03334.classicalTTO`, `Papers.arxiv_2608_03334.classicalBigHankel`,
  `Papers.arxiv_2608_03334.classicalDTTO` — classical operators $A_\varphi, B_\varphi, D_\varphi$.
* `Papers.arxiv_2608_03334.weightedDTTO` — weighted dual truncated Toeplitz operator
  $D_\varphi^{\mathcal{M}} = P_{\mathcal{M}^\perp} M_\varphi|_{\mathcal{M}^\perp}$
  (Definition 3.1).
* `Papers.arxiv_2608_03334.weightedCompression`, `Papers.arxiv_2608_03334.weightedBigHankel`,
  `Papers.arxiv_2608_03334.defectCompression`, `Papers.arxiv_2608_03334.weightedHankel`, and
  `Papers.arxiv_2608_03334.generalizedDualShift` — $A_\varphi^{\mathcal{M}}$,
  $B_\varphi^{\mathcal{M}}$, $T_\varphi^{\mathcal{N}}$, $H_\varphi^{\mathcal{M}}$, and
  $S_{\mathcal{M}^\perp} = D_z^{\mathcal{M}}$.
-/

namespace Papers.arxiv_2608_03334

open MeasureTheory Complex Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

/-! ### Ambient spaces and subspaces -/

@[expose] public section

/-- The ambient Hilbert space $L^2(\mathbb{T})$ with normalized Haar measure. -/
abbrev L2T : Type := Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))

/-- The symbol algebra $L^\infty(\mathbb{T})$ with normalized Haar measure. -/
abbrev LinfT : Type := Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))

/-- Normalized Haar measure on the unit circle $\mathbb{T} = \mathbb{R}/\mathbb{Z}$. -/
noncomputable abbrev haarT : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle (T := 1)

/-- Embed a submodule $\mathcal{M} \subseteq H^2(\mathbb{T})$ into $L^2(\mathbb{T})$. -/
noncomputable def ambientSubspace (M : Submodule ℂ TauCeti.HardySpace) : Submodule ℂ L2T :=
  M.map TauCeti.hardySubmodule.subtype

/-- The model space $K_u \subseteq H^2(\mathbb{T})$ viewed as a submodule of $L^2(\mathbb{T})$. -/
noncomputable def ambientModelSpace (u : LinfT) : Submodule ℂ L2T :=
  ambientSubspace (HardyModelSpace.hardyModelSpace u)

/-- The analytic defect space $\mathcal{N} = H^2 \ominus \mathcal{M}$ inside $H^2(\mathbb{T})$. -/
noncomputable def analyticDefectSpace (M : Submodule ℂ TauCeti.HardySpace) :
    Submodule ℂ TauCeti.HardySpace :=
  Mᗮ

end

public section

/-- Membership in `ambientSubspace M` means lying in $H^2$ with the corresponding element in `M`. -/
@[simp]
theorem mem_ambientSubspace_iff {M : Submodule ℂ TauCeti.HardySpace} {f : L2T} :
    f ∈ ambientSubspace M ↔ ∃ g : TauCeti.HardySpace, g ∈ M ∧ (g : L2T) = f := by
  simp [ambientSubspace]

/-- `ambientSubspace M` is always contained in `TauCeti.hardySubmodule`. -/
theorem ambientSubspace_le_hardySubmodule (M : Submodule ℂ TauCeti.HardySpace) :
    ambientSubspace M ≤ TauCeti.hardySubmodule := by
  rintro f ⟨g, _, rfl⟩
  exact g.property

/-- Hence $H^2_- = (H^2)^\perp$ is contained in $\mathcal{M}^\perp$. -/
theorem hardySubmodule_orthogonal_le_ambientSubspace_orthogonal
    (M : Submodule ℂ TauCeti.HardySpace) :
    TauCeti.hardySubmoduleᗮ ≤ (ambientSubspace M)ᗮ :=
  Submodule.orthogonal_le (ambientSubspace_le_hardySubmodule M)

/-- The canonical unitary identification between `M` and `ambientSubspace M`. -/
noncomputable def ambientSubspaceEquiv (M : Submodule ℂ TauCeti.HardySpace) :
    M ≃ₗᵢ[ℂ] ambientSubspace M :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap :=
        { toFun := fun x ↦ ⟨(x.1 : L2T), ⟨x.1, x.2, rfl⟩⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      norm_map' := fun _ ↦ rfl }
    (fun ⟨_, g, hg, hgf⟩ ↦ ⟨⟨g, hg⟩, Subtype.ext hgf⟩)

/-- Coercion formula for `ambientSubspaceEquiv`. -/
@[simp]
theorem coe_ambientSubspaceEquiv (M : Submodule ℂ TauCeti.HardySpace) (x : M) :
    ((ambientSubspaceEquiv M x : ambientSubspace M) : L2T) = (x.1 : L2T) := by
  rfl

/-- Coercion formula for `ambientSubspaceEquiv.symm`. -/
@[simp]
theorem coe_ambientSubspaceEquiv_symm (M : Submodule ℂ TauCeti.HardySpace)
    (x : ambientSubspace M) :
    (((ambientSubspaceEquiv M).symm x : M).1 : L2T) = (x : L2T) := by
  have h := congrArg (fun y : ambientSubspace M ↦ (y : L2T))
    ((ambientSubspaceEquiv M).apply_symm_apply x)
  simpa only [coe_ambientSubspaceEquiv] using h

/-- Completeness of `ambientSubspace M` whenever `M` is complete (closed in $H^2$). -/
instance instCompleteSpaceAmbientSubspace (M : Submodule ℂ TauCeti.HardySpace)
    [CompleteSpace M] : CompleteSpace (ambientSubspace M) :=
  (ambientSubspaceEquiv M).toIsometryEquiv.completeSpace_iff.mp inferInstance

/-- `ambientSubspace M` is closed in $L^2(\mathbb{T})$ whenever `M` is complete. -/
theorem isClosed_ambientSubspace (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M] :
    IsClosed (ambientSubspace M : Set L2T) :=
  IsComplete.isClosed (completeSpace_coe_iff_isComplete.mp (instCompleteSpaceAmbientSubspace M))

/-- `ambientModelSpace u` is always complete. -/
instance instCompleteSpaceAmbientModelSpace (u : LinfT) :
    CompleteSpace (ambientModelSpace u) := by
  unfold ambientModelSpace
  infer_instance

/-- The orthogonal complement of any submodule in $L^2(\mathbb{T})$ is complete. -/
instance instCompleteSpaceAmbientOrthogonal (M : Submodule ℂ TauCeti.HardySpace) :
    CompleteSpace (ambientSubspace M)ᗮ :=
  (Submodule.isClosed_orthogonal _).completeSpace_coe

/-- The analytic defect space $\mathcal{N} = M^\perp \subseteq H^2$ is complete. -/
instance instCompleteSpaceAnalyticDefectSpace (M : Submodule ℂ TauCeti.HardySpace) :
    CompleteSpace (analyticDefectSpace M) :=
  (Submodule.isClosed_orthogonal _).completeSpace_coe

/-- `ambientSubspace (analyticDefectSpace M)` lies in `(ambientSubspace M)ᗮ`. -/
theorem ambientSubspace_analyticDefectSpace_le_orthogonal (M : Submodule ℂ TauCeti.HardySpace) :
    ambientSubspace (analyticDefectSpace M) ≤ (ambientSubspace M)ᗮ := by
  rintro _ ⟨g, hg, rfl⟩ _ ⟨m, hm, rfl⟩
  exact hg m hm

/-- Orthogonal decomposition $\mathcal{M}^\perp = \mathcal{N} \oplus H^2_-$ in $L^2(\mathbb{T})$. -/
theorem ambientSubspace_orthogonal_eq_sup (M : Submodule ℂ TauCeti.HardySpace) :
    (ambientSubspace M)ᗮ =
      ambientSubspace (analyticDefectSpace M) ⊔ TauCeti.hardySubmoduleᗮ := by
  apply le_antisymm
  · intro f hf
    have hf_split : f = (TauCeti.hardySubmodule.orthogonalProjectionOnto f : L2T) +
        (TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto f : L2T) :=
      (Submodule.starProjection_add_starProjection_orthogonal f).symm
    rw [hf_split]
    refine Submodule.add_mem_sup ?_ (TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto f).property
    refine ⟨TauCeti.hardySubmodule.orthogonalProjectionOnto f, ?_, rfl⟩
    intro m hm
    have hfm : ⟪(m : L2T), f⟫_ℂ = 0 := hf (m : L2T) ⟨m, hm, rfl⟩
    have hm_orth :
        ⟪(m : L2T), (TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto f : L2T)⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal TauCeti.hardySubmodule _).mp
        (TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto f).property (m : L2T) m.property
    change ⟪(m : L2T), (TauCeti.hardySubmodule.orthogonalProjectionOnto f : L2T)⟫_ℂ = 0
    rw [hf_split, inner_add_right, hm_orth, add_zero] at hfm
    exact hfm
  · exact sup_le (ambientSubspace_analyticDefectSpace_le_orthogonal M)
      (hardySubmodule_orthogonal_le_ambientSubspace_orthogonal M)

/-- The projection identity $P_{\mathcal{M}^\perp} = P_{\mathcal{N}} + P_-$ on $L^2(\mathbb{T})$. -/
theorem starProjection_ambientSubspace_orthogonal_eq_add
    (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M] :
    (ambientSubspace M)ᗮ.starProjection =
      (ambientSubspace (analyticDefectSpace M)).starProjection +
        TauCeti.hardySubmoduleᗮ.starProjection := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [add_apply]
  have h1 : (ambientSubspace (analyticDefectSpace M)).starProjection f +
      TauCeti.hardySubmoduleᗮ.starProjection f ∈ (ambientSubspace M)ᗮ := by
    rw [ambientSubspace_orthogonal_eq_sup M]
    exact Submodule.add_mem_sup
      (Submodule.starProjection_apply_mem _ f) (Submodule.starProjection_apply_mem _ f)
  have h2 : f - ((ambientSubspace (analyticDefectSpace M)).starProjection f +
      TauCeti.hardySubmoduleᗮ.starProjection f) ∈ (ambientSubspace M)ᗮᗮ := by
    rw [Submodule.orthogonal_orthogonal]
    have hsplit : f = TauCeti.hardySubmodule.starProjection f +
        TauCeti.hardySubmoduleᗮ.starProjection f :=
      (Submodule.starProjection_add_starProjection_orthogonal f).symm
    have hsub : f - ((ambientSubspace (analyticDefectSpace M)).starProjection f +
        TauCeti.hardySubmoduleᗮ.starProjection f) =
        TauCeti.hardySubmodule.starProjection f -
          (ambientSubspace (analyticDefectSpace M)).starProjection f := by
      have hsub' : TauCeti.hardySubmodule.starProjection f +
          TauCeti.hardySubmoduleᗮ.starProjection f -
          ((ambientSubspace (analyticDefectSpace M)).starProjection f +
            TauCeti.hardySubmoduleᗮ.starProjection f) =
          TauCeti.hardySubmodule.starProjection f -
            (ambientSubspace (analyticDefectSpace M)).starProjection f := by
        abel
      rwa [← hsplit] at hsub'
    rw [hsub]
    set g : TauCeti.HardySpace := TauCeti.hardySubmodule.orthogonalProjectionOnto f
    have hN : (ambientSubspace (analyticDefectSpace M)).starProjection f =
        ((analyticDefectSpace M).starProjection g : L2T) := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
        ⟨(analyticDefectSpace M).starProjection g,
          Submodule.starProjection_apply_mem _ g, rfl⟩ ?_
      rintro _ ⟨n, hn, rfl⟩
      have hn_orth : ⟪(n : L2T), TauCeti.hardySubmoduleᗮ.starProjection f⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal TauCeti.hardySubmodule _).mp
          (Submodule.starProjection_apply_mem TauCeti.hardySubmoduleᗮ f) (n : L2T) n.property
      have hfg : ⟪(n : L2T), f⟫_ℂ = ⟪(n : L2T), (g : L2T)⟫_ℂ := by
        conv_lhs => rw [hsplit]
        rw [inner_add_right, hn_orth, add_zero]
        rfl
      rw [← inner_conj_symm, inner_sub_right]
      change starRingEnd ℂ (⟪(n : L2T), f⟫_ℂ -
        ⟪(n : L2T), ((analyticDefectSpace M).starProjection g : L2T)⟫_ℂ) = 0
      rw [hfg]
      have h0 : ⟪n, g⟫_ℂ - ⟪n, (analyticDefectSpace M).starProjection g⟫_ℂ = 0 := by
        rw [← inner_sub_right]
        exact Submodule.inner_right_of_mem_orthogonal hn
          (Submodule.sub_starProjection_mem_orthogonal g)
      change starRingEnd ℂ (⟪n, g⟫_ℂ - ⟪n, (analyticDefectSpace M).starProjection g⟫_ℂ) = 0
      rw [h0, map_zero]
    rw [hN]
    have hg_split : g - (analyticDefectSpace M).starProjection g = M.starProjection g := by
      have h := Submodule.starProjection_add_starProjection_orthogonal (K := M) g
      change M.starProjection g + (analyticDefectSpace M).starProjection g = g at h
      exact sub_eq_of_eq_add h.symm
    have hcoe : (g : L2T) - ((analyticDefectSpace M).starProjection g : L2T) =
        ((M.starProjection g : TauCeti.HardySpace) : L2T) := by
      rw [← hg_split]; rfl
    change (g : L2T) - ((analyticDefectSpace M).starProjection g : L2T) ∈ ambientSubspace M
    rw [hcoe]
    exact ⟨M.starProjection g, Submodule.starProjection_apply_mem M g, rfl⟩
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero h1 fun w hw ↦ by
    rw [← inner_conj_symm, h2 w hw, map_zero]

/-! ### Nearly $S^*$-invariant subspaces, extremal functions, and isometric multipliers -/

/-- A closed subspace $\mathcal{M} \subseteq H^2(\mathbb{T})$ is *nearly $S^*$-invariant* if
$f \in \mathcal{M}$ and $f(0) = 0$ implies $S^* f \in \mathcal{M}$. -/
def IsNearlyBackwardShiftInvariant (M : Submodule ℂ TauCeti.HardySpace) : Prop :=
  IsClosed (M : Set TauCeti.HardySpace) ∧
    ∀ f ∈ M, f.diskFunction 0 = 0 → ContinuousLinearMap.adjoint TauCeti.hardyShift f ∈ M

/-- Definitional formula for `IsNearlyBackwardShiftInvariant`. -/
theorem isNearlyBackwardShiftInvariant_def (M : Submodule ℂ TauCeti.HardySpace) :
    IsNearlyBackwardShiftInvariant M =
      (IsClosed (M : Set TauCeti.HardySpace) ∧
        ∀ f ∈ M, f.diskFunction 0 = 0 → ContinuousLinearMap.adjoint TauCeti.hardyShift f ∈ M) := by
  rfl

/-- Unfolding lemma for `IsNearlyBackwardShiftInvariant`. -/
@[simp]
theorem isNearlyBackwardShiftInvariant_iff {M : Submodule ℂ TauCeti.HardySpace} :
    IsNearlyBackwardShiftInvariant M ↔
      IsClosed (M : Set TauCeti.HardySpace) ∧
        ∀ f ∈ M, f.diskFunction 0 = 0 → ContinuousLinearMap.adjoint TauCeti.hardyShift f ∈ M := by
  rfl

/-- An element $h \in \mathcal{M}$ is the *extremal function* of $\mathcal{M} \subseteq H^2$ if
$\|h\|_2 = 1$, $h(0) > 0$ (as a positive real number), and $h \perp \{f \in \mathcal{M} :
f(0) = 0\}$. -/
def IsExtremalFunction (M : Submodule ℂ TauCeti.HardySpace) (h : TauCeti.HardySpace) : Prop :=
  h ∈ M ∧ ‖h‖ = 1 ∧ 0 < (h.diskFunction 0).re ∧ (h.diskFunction 0).im = 0 ∧
    ∀ f ∈ M, f.diskFunction 0 = 0 → ⟪f, h⟫_ℂ = 0

/-- Definitional formula for `IsExtremalFunction`. -/
theorem isExtremalFunction_def (M : Submodule ℂ TauCeti.HardySpace) (h : TauCeti.HardySpace) :
    IsExtremalFunction M h =
      (h ∈ M ∧ ‖h‖ = 1 ∧ 0 < (h.diskFunction 0).re ∧ (h.diskFunction 0).im = 0 ∧
        ∀ f ∈ M, f.diskFunction 0 = 0 → ⟪f, h⟫_ℂ = 0) := by
  rfl

/-- Unfolding lemma for `IsExtremalFunction`. -/
@[simp]
theorem isExtremalFunction_iff {M : Submodule ℂ TauCeti.HardySpace} {h : TauCeti.HardySpace} :
    IsExtremalFunction M h ↔
      h ∈ M ∧ ‖h‖ = 1 ∧ 0 < (h.diskFunction 0).re ∧ (h.diskFunction 0).im = 0 ∧
        ∀ f ∈ M, f.diskFunction 0 = 0 → ⟪f, h⟫_ℂ = 0 := by
  rfl

/-- An extremal function is always nonzero. -/
theorem IsExtremalFunction.ne_zero {M : Submodule ℂ TauCeti.HardySpace} {h : TauCeti.HardySpace}
    (hh : IsExtremalFunction M h) : h ≠ 0 := by
  intro h0
  have hn := hh.2.1
  rw [h0, norm_zero] at hn
  norm_num at hn

/-- Pointwise multiplication by $h \in H^2$ is an *isometric multiplier* from $K \subseteq H^2$
onto $\mathcal{M} \subseteq H^2$ if $h K = \mathcal{M}$ (via a.e. pointwise multiplication on
$\mathbb{T}$) and $\|h k\|_2 = \|k\|_2$ for all $k \in K$. -/
def IsIsometricMultiplier (h : TauCeti.HardySpace)
    (K M : Submodule ℂ TauCeti.HardySpace) : Prop :=
  (∀ k ∈ K, ∃ f ∈ M,
      (f : L2T) =ᵐ[haarT] (fun t ↦ (h : L2T) t * (k : L2T) t) ∧ ‖f‖ = ‖k‖) ∧
    (∀ f ∈ M, ∃ k ∈ K,
      (f : L2T) =ᵐ[haarT] (fun t ↦ (h : L2T) t * (k : L2T) t))

/-- Definitional formula for `IsIsometricMultiplier`. -/
theorem isIsometricMultiplier_def (h : TauCeti.HardySpace)
    (K M : Submodule ℂ TauCeti.HardySpace) :
    IsIsometricMultiplier h K M =
      ((∀ k ∈ K, ∃ f ∈ M,
          (f : L2T) =ᵐ[haarT] (fun t ↦ (h : L2T) t * (k : L2T) t) ∧ ‖f‖ = ‖k‖) ∧
        (∀ f ∈ M, ∃ k ∈ K,
          (f : L2T) =ᵐ[haarT] (fun t ↦ (h : L2T) t * (k : L2T) t))) := by
  rfl

/-- Unfolding lemma for `IsIsometricMultiplier`. -/
@[simp]
theorem isIsometricMultiplier_iff {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} :
    IsIsometricMultiplier h K M ↔
      (∀ k ∈ K, ∃ f ∈ M,
          (f : L2T) =ᵐ[haarT] (fun t ↦ (h : L2T) t * (k : L2T) t) ∧ ‖f‖ = ‖k‖) ∧
        (∀ f ∈ M, ∃ k ∈ K,
          (f : L2T) =ᵐ[haarT] (fun t ↦ (h : L2T) t * (k : L2T) t)) := by
  rfl

private noncomputable def hittMulFun {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} (hmul : IsIsometricMultiplier h K M) (k : K) : M :=
  ⟨(hmul.1 k.1 k.2).choose, (hmul.1 k.1 k.2).choose_spec.1⟩

private lemma hittMulFun_ae {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} (hmul : IsIsometricMultiplier h K M) (k : K) :
    ((hittMulFun hmul k : M).1 : L2T) =ᵐ[haarT] fun t ↦ (h : L2T) t * (k.1 : L2T) t :=
  (hmul.1 k.1 k.2).choose_spec.2.1

private lemma hittMulFun_add {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} (hmul : IsIsometricMultiplier h K M) (k₁ k₂ : K) :
    hittMulFun hmul (k₁ + k₂) = hittMulFun hmul k₁ + hittMulFun hmul k₂ := by
  apply Subtype.ext; apply Subtype.ext; apply Lp.ext
  have h12 := hittMulFun_ae hmul (k₁ + k₂)
  have h1 := hittMulFun_ae hmul k₁
  have h2 := hittMulFun_ae hmul k₂
  filter_upwards [h12, h1, h2, Lp.coeFn_add (k₁.1 : L2T) (k₂.1 : L2T),
    Lp.coeFn_add ((hittMulFun hmul k₁ : M).1 : L2T) ((hittMulFun hmul k₂ : M).1 : L2T)]
    with t ht12 ht1 ht2 hka hfa
  change ((hittMulFun hmul (k₁ + k₂) : M).1 : L2T) t =
    (((hittMulFun hmul k₁ : M).1 : L2T) + ((hittMulFun hmul k₂ : M).1 : L2T)) t
  rw [ht12, hfa, Pi.add_apply, ht1, ht2]
  have hks : (((k₁ + k₂ : K).1 : TauCeti.HardySpace) : L2T) t =
      (k₁.1 : L2T) t + (k₂.1 : L2T) t := by
    change ((k₁.1 : L2T) + (k₂.1 : L2T)) t = _
    rw [hka, Pi.add_apply]
  rw [hks, mul_add]

private lemma hittMulFun_smul {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} (hmul : IsIsometricMultiplier h K M)
    (c : ℂ) (k : K) :
    hittMulFun hmul (c • k) = c • hittMulFun hmul k := by
  apply Subtype.ext; apply Subtype.ext; apply Lp.ext
  have hck := hittMulFun_ae hmul (c • k)
  have hk := hittMulFun_ae hmul k
  filter_upwards [hck, hk, Lp.coeFn_smul c (k.1 : L2T),
    Lp.coeFn_smul c ((hittMulFun hmul k : M).1 : L2T)] with t htck htk hks hfs
  change ((hittMulFun hmul (c • k) : M).1 : L2T) t =
    (c • ((hittMulFun hmul k : M).1 : L2T)) t
  rw [htck, hfs, Pi.smul_apply, smul_eq_mul, htk]
  have hksm : (((c • k : K).1 : TauCeti.HardySpace) : L2T) t = c * (k.1 : L2T) t := by
    change (c • (k.1 : L2T)) t = _
    rw [hks, Pi.smul_apply, smul_eq_mul]
  rw [hksm]
  ring

private lemma hittMulFun_surjective {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} (hmul : IsIsometricMultiplier h K M) :
    Function.Surjective (hittMulFun hmul) := fun f ↦ by
  obtain ⟨k, hkK, hfk⟩ := hmul.2 f.1 f.2
  refine ⟨⟨k, hkK⟩, ?_⟩
  apply Subtype.ext; apply Subtype.ext; apply Lp.ext
  exact (hittMulFun_ae hmul ⟨k, hkK⟩).trans hfk.symm

/-- Given an isometric multiplier $h \in H^2$ from $K$ onto $\mathcal{M}$, construct the canonical
unitary $V : K \simeqₗᵢ[ℂ] \mathcal{M}$ sending $k \mapsto h k$. -/
noncomputable def hittUnitary {h : TauCeti.HardySpace} {K M : Submodule ℂ TauCeti.HardySpace}
    (hmul : IsIsometricMultiplier h K M) : K ≃ₗᵢ[ℂ] M :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap :=
        { toFun := hittMulFun hmul
          map_add' := hittMulFun_add hmul
          map_smul' := hittMulFun_smul hmul }
      norm_map' := fun k ↦ (hmul.1 k.1 k.2).choose_spec.2.2 }
    (hittMulFun_surjective hmul)

/-- Pointwise a.e. multiplication formula for `hittUnitary`. -/
theorem hittUnitary_ae {h : TauCeti.HardySpace} {K M : Submodule ℂ TauCeti.HardySpace}
    (hmul : IsIsometricMultiplier h K M) (k : K) :
    (((hittUnitary hmul k : M).1 : TauCeti.HardySpace) : L2T) =ᵐ[haarT]
      fun t ↦ (h : L2T) t * (k.1 : L2T) t :=
  hittMulFun_ae hmul k

/-- The canonical ambient isometry $V : K \toₗᵢ[ℂ] L^2(\mathbb{T})$ sending $k \mapsto h k$,
with range `ambientSubspace M`. -/
noncomputable def hittIsometry {h : TauCeti.HardySpace} {K M : Submodule ℂ TauCeti.HardySpace}
    (hmul : IsIsometricMultiplier h K M) : K →ₗᵢ[ℂ] L2T :=
  ((ambientSubspace M).subtypeₗᵢ.comp (ambientSubspaceEquiv M).toLinearIsometry).comp
    (hittUnitary hmul).toLinearIsometry

/-- Continuous linear map version of `hittIsometry`. -/
noncomputable def hittIsometryCLM {h : TauCeti.HardySpace} {K M : Submodule ℂ TauCeti.HardySpace}
    (hmul : IsIsometricMultiplier h K M) : K →L[ℂ] L2T :=
  (hittIsometry hmul).toContinuousLinearMap

/-- Pointwise a.e. formula for `hittIsometry`. -/
theorem hittIsometry_ae {h : TauCeti.HardySpace} {K M : Submodule ℂ TauCeti.HardySpace}
    (hmul : IsIsometricMultiplier h K M) (k : K) :
    (hittIsometry hmul k : L2T) =ᵐ[haarT] fun t ↦ (h : L2T) t * (k.1 : L2T) t :=
  hittUnitary_ae hmul k

/-- Applying `hittIsometryCLM` agrees with `hittIsometry`. -/
@[simp]
theorem hittIsometryCLM_apply {h : TauCeti.HardySpace} {K M : Submodule ℂ TauCeti.HardySpace}
    (hmul : IsIsometricMultiplier h K M) (k : K) :
    hittIsometryCLM hmul k = hittIsometry hmul k := by
  rfl

/-- `hittIsometry hmul k` always lies in `ambientSubspace M`. -/
theorem hittIsometry_mem_ambientSubspace {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace}
    (hmul : IsIsometricMultiplier h K M) (k : K) :
    hittIsometry hmul k ∈ ambientSubspace M :=
  ⟨(hittUnitary hmul k).1, (hittUnitary hmul k).2, rfl⟩

/-- The range of `hittIsometryCLM` is `ambientSubspace M`. -/
theorem range_hittIsometryCLM {h : TauCeti.HardySpace} {K M : Submodule ℂ TauCeti.HardySpace}
    (hmul : IsIsometricMultiplier h K M) :
    LinearMap.range (hittIsometryCLM hmul : K →ₗ[ℂ] L2T) = ambientSubspace M := by
  ext f
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, hittIsometryCLM_apply,
    mem_ambientSubspace_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨(hittUnitary hmul k).1, (hittUnitary hmul k).2, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    refine ⟨(hittUnitary hmul).symm ⟨g, hg⟩, ?_⟩
    change (((hittUnitary hmul ((hittUnitary hmul).symm ⟨g, hg⟩) : M).1 :
      TauCeti.HardySpace) : L2T) = (g : L2T)
    rw [(hittUnitary hmul).apply_symm_apply]

/-- $V^* V = I_K$. -/
@[simp]
theorem adjoint_hittIsometryCLM_comp_self {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace K]
    (hmul : IsIsometricMultiplier h K M) :
    ContinuousLinearMap.adjoint (hittIsometryCLM hmul) ∘L hittIsometryCLM hmul =
      ContinuousLinearMap.id ℂ K := by
  refine ContinuousLinearMap.ext fun k ↦ ext_inner_left ℂ fun l ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.adjoint_inner_right]
  exact (hittIsometry hmul).inner_map_map l k

/-- $V V^* = P_{\mathcal{M}}$ (the orthogonal projection of $L^2(\mathbb{T})$ onto
$\mathcal{M}$). -/
@[simp]
theorem hittIsometryCLM_comp_adjoint {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace K] [CompleteSpace M]
    (hmul : IsIsometricMultiplier h K M) :
    hittIsometryCLM hmul ∘L ContinuousLinearMap.adjoint (hittIsometryCLM hmul) =
      (ambientSubspace M).starProjection := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [ContinuousLinearMap.comp_apply]
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hittIsometry_mem_ambientSubspace hmul _) ?_).symm
  intro w hw
  obtain ⟨k, rfl⟩ : w ∈ LinearMap.range (hittIsometryCLM hmul : K →ₗ[ℂ] L2T) := by
    rwa [range_hittIsometryCLM hmul]
  rw [← inner_conj_symm]
  change starRingEnd ℂ ⟪hittIsometryCLM hmul k,
    f - hittIsometryCLM hmul (ContinuousLinearMap.adjoint (hittIsometryCLM hmul) f)⟫_ℂ = 0
  rw [inner_sub_right, hittIsometryCLM_apply, hittIsometryCLM_apply,
    (hittIsometry hmul).inner_map_map, ← hittIsometryCLM_apply,
    ContinuousLinearMap.adjoint_inner_right, sub_self, map_zero]

/-- For $k \in K$, $V^* (V k) = k$. -/
@[simp]
theorem adjoint_hittIsometryCLM_apply_self {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace K]
    (hmul : IsIsometricMultiplier h K M) (k : K) :
    ContinuousLinearMap.adjoint (hittIsometryCLM hmul) (hittIsometry hmul k) = k := by
  have h := congrArg (fun T : K →L[ℂ] K ↦ T k) (adjoint_hittIsometryCLM_comp_self hmul)
  exact h

/-- For $f \in L^2(\mathbb{T})$, $V (V^* f) = P_{\mathcal{M}} f$. -/
@[simp]
theorem hittIsometryCLM_adjoint_apply {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace K] [CompleteSpace M]
    (hmul : IsIsometricMultiplier h K M) (f : L2T) :
    hittIsometry hmul (ContinuousLinearMap.adjoint (hittIsometryCLM hmul) f) =
      (ambientSubspace M).starProjection f := by
  have h := congrArg (fun T : L2T →L[ℂ] L2T ↦ T f) (hittIsometryCLM_comp_adjoint hmul)
  exact h

/-- The unitary $V_{\mathrm{amb}} : K \simeqₗᵢ[ℂ] \mathcal{M}_{\mathrm{amb}}$ into
`ambientSubspace M`. -/
noncomputable def hittAmbientUnitary {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace}
    (hmul : IsIsometricMultiplier h K M) : K ≃ₗᵢ[ℂ] ambientSubspace M :=
  (hittUnitary hmul).trans (ambientSubspaceEquiv M)

/-- Coercion formula for `hittAmbientUnitary`. -/
@[simp]
theorem coe_hittAmbientUnitary {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace}
    (hmul : IsIsometricMultiplier h K M) (k : K) :
    ((hittAmbientUnitary hmul k : ambientSubspace M) : L2T) = hittIsometry hmul k := by
  rfl

/-! ### Classical Dual Toeplitz Operators and Unitary Equivalence with Toeplitz Operators -/

/-- Symbol reflection $\widetilde\varphi(z) = \varphi(\bar z)$ (i.e. $t \mapsto \varphi(-t)$ on
$\mathbb{R}/\mathbb{Z}$). -/
noncomputable def symbolFlip (φ : LinfT) : LinfT :=
  Lp.compMeasurePreserving (fun t : AddCircle (1 : ℝ) ↦ -t)
    (Measure.measurePreserving_neg haarT) φ

/-- Definitional formula for `symbolFlip`. -/
theorem symbolFlip_def (φ : LinfT) :
    symbolFlip φ =
      Lp.compMeasurePreserving (fun t : AddCircle (1 : ℝ) ↦ -t)
        (Measure.measurePreserving_neg haarT) φ := by
  rfl

/-- `symbolFlip` is an involution. -/
@[simp]
theorem symbolFlip_symbolFlip (φ : LinfT) : symbolFlip (symbolFlip φ) = φ := by
  rw [symbolFlip_def, symbolFlip_def]
  set mp := Measure.measurePreserving_neg haarT
  have h1 := Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving _ mp φ) mp
  have h2 := mp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving φ mp)
  refine Lp.ext ?_
  filter_upwards [h1, h2] with t ht1 ht2
  rw [ht1, Function.comp_apply]
  simpa [Function.comp_apply, neg_neg] using ht2

/-- `symbolFlip` preserves the $L^\infty$ norm. -/
@[simp]
theorem norm_symbolFlip (φ : LinfT) : ‖symbolFlip φ‖ = ‖φ‖ :=
  Lp.norm_compMeasurePreserving φ (Measure.measurePreserving_neg haarT)

/-- `symbolFlip` is injective. -/
theorem symbolFlip_injective : Function.Injective symbolFlip :=
  Function.LeftInverse.injective symbolFlip_symbolFlip

/-- `symbolFlip 0 = 0`. -/
@[simp]
theorem symbolFlip_zero : symbolFlip 0 = 0 := by
  rw [symbolFlip_def]
  exact map_zero _

/-- `symbolFlip φ = 0 ↔ φ = 0`. -/
@[simp]
theorem symbolFlip_eq_zero_iff (φ : LinfT) : symbolFlip φ = 0 ↔ φ = 0 :=
  ⟨fun h ↦ symbolFlip_injective (h.trans symbolFlip_zero.symm), fun h ↦ h ▸ symbolFlip_zero⟩

/-- `symbolFlip` is multiplicative:
$\widetilde{\varphi \psi} = \widetilde\varphi \widetilde\psi$. -/
theorem symbolFlip_mul (φ ψ : LinfT) : symbolFlip (φ * ψ) = symbolFlip φ * symbolFlip ψ := by
  set mp := Measure.measurePreserving_neg haarT
  have hmul_comp := mp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_mul φ ψ)
  have h1 := Lp.coeFn_compMeasurePreserving (φ * ψ) mp
  have h2 := Lp.coeFn_compMeasurePreserving φ mp
  have h3 := Lp.coeFn_compMeasurePreserving ψ mp
  refine Lp.ext ?_
  filter_upwards [h1, h2, h3, Lp.coeFn_mul (symbolFlip φ) (symbolFlip ψ), hmul_comp]
    with t ht1 ht2 ht3 ht4 ht5
  rw [ht4, Pi.mul_apply, symbolFlip_def (φ * ψ), symbolFlip_def φ, symbolFlip_def ψ,
    ht1, ht2, ht3, Function.comp_apply, Function.comp_apply, Function.comp_apply]
  exact ht5

/-- `symbolFlip` commutes with complex conjugation (`star`). -/
theorem symbolFlip_star (φ : LinfT) : symbolFlip (star φ) = star (symbolFlip φ) := by
  set mp := Measure.measurePreserving_neg haarT
  have hst_comp := mp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_star φ)
  have h1 := Lp.coeFn_compMeasurePreserving (star φ) mp
  have h2 := Lp.coeFn_compMeasurePreserving φ mp
  refine Lp.ext ?_
  filter_upwards [h1, h2, Lp.coeFn_star (symbolFlip φ), hst_comp] with t ht1 ht2 ht3 ht4
  rw [ht3, Pi.star_apply, symbolFlip_def (star φ), symbolFlip_def φ, ht1, ht2,
    Function.comp_apply, Function.comp_apply]
  exact ht4

/-- Fourier coefficients of `symbolFlip φ` are reflected. -/
theorem fourierCoeff_symbolFlip (φ : LinfT) (n : ℤ) :
    fourierCoeff (symbolFlip φ : AddCircle (1 : ℝ) → ℂ) n =
      fourierCoeff (φ : AddCircle (1 : ℝ) → ℂ) (-n) :=
  Lp.fourierCoeff_compMeasurePreserving_neg φ n

/-- The classical *dual Toeplitz operator* $S_\varphi = P_- M_\varphi|_{H^2_-}$ on $H^2_-$. -/
noncomputable def dualToeplitz (φ : LinfT) :
    ↥TauCeti.hardySubmoduleᗮ →L[ℂ] ↥TauCeti.hardySubmoduleᗮ :=
  TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto ∘L
    Lp.multiplicationOperator φ ∘L TauCeti.hardySubmoduleᗮ.subtypeL

/-- Definitional formula for `dualToeplitz`. -/
theorem dualToeplitz_def (φ : LinfT) :
    dualToeplitz φ =
      TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto ∘L
        Lp.multiplicationOperator φ ∘L TauCeti.hardySubmoduleᗮ.subtypeL := by
  rfl

/-- Pointwise application of `dualToeplitz`. -/
@[simp]
theorem dualToeplitz_apply (φ : LinfT) (f : ↥TauCeti.hardySubmoduleᗮ) :
    dualToeplitz φ f =
      TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto (Lp.multiplicationOperator φ (f : L2T)) := by
  rfl

/-- Ambient $L^2$ coercion of `dualToeplitz`. -/
theorem coe_dualToeplitz_apply (φ : LinfT) (f : ↥TauCeti.hardySubmoduleᗮ) :
    (dualToeplitz φ f : L2T) =
      TauCeti.hardySubmoduleᗮ.starProjection (Lp.multiplicationOperator φ (f : L2T)) := by
  rfl

/-- Matrix entries of `dualToeplitz` in `negativeHardyBasis`. -/
theorem inner_negativeHardyBasis_dualToeplitz (φ : LinfT) (m n : ℕ) :
    ⟪TauCeti.negativeHardyBasis m, dualToeplitz φ (TauCeti.negativeHardyBasis n)⟫_ℂ =
      fourierCoeff (φ : AddCircle (1 : ℝ) → ℂ) ((n : ℤ) - (m : ℤ)) := by
  rw [dualToeplitz_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  change ⟪(TauCeti.negativeHardyBasis m : L2T),
    Lp.multiplicationOperator φ (TauCeti.negativeHardyBasis n : L2T)⟫_ℂ = _
  rw [TauCeti.coe_negativeHardyBasis, TauCeti.coe_negativeHardyBasis,
    Lp.multiplicationOperator_apply, ← HilbertBasis.repr_apply_apply,
    fourierBasis_repr, TauCeti.fourierCoeff_smul_fourierBasis]
  congr 1
  omega

private lemma clm_eq_of_hardyBasis_eq {S T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace}
    (h : ∀ n : ℕ, S (TauCeti.hardyBasis n) = T (TauCeti.hardyBasis n)) : S = T := by
  have hker : Submodule.span ℂ (Set.range TauCeti.hardyBasis) ≤ LinearMap.ker (S - T).toLinearMap :=
    Submodule.span_le.mpr fun x ⟨n, hn⟩ ↦ by
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        sub_apply, ← hn, h n, sub_self]
  have hclosed : IsClosed (LinearMap.ker (S - T).toLinearMap : Set TauCeti.HardySpace) :=
    isClosed_singleton.preimage (S - T).continuous
  have htop : (Submodule.span ℂ (Set.range TauCeti.hardyBasis)).topologicalClosure ≤
      LinearMap.ker (S - T).toLinearMap :=
    Submodule.topologicalClosure_minimal _ hker hclosed
  rw [TauCeti.hardyBasis.dense_span] at htop
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hf : f ∈ LinearMap.ker (S - T).toLinearMap := htop (by trivial)
  exact sub_eq_zero.mp hf

/-- Unitary equivalence $U S_\varphi U^* = T_{\widetilde\varphi}$ (equation (2.4) of the paper),
where $U = \mathrm{hardyFlip} : H^2_- \simeqₗᵢ[ℂ] H^2$. -/
theorem hardyFlip_conj_dualToeplitz (φ : LinfT) :
    TauCeti.hardyFlip.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      dualToeplitz φ ∘L
      TauCeti.hardyFlip.symm.toContinuousLinearEquiv.toContinuousLinearMap =
      TauCeti.toeplitz (symbolFlip φ) := by
  refine clm_eq_of_hardyBasis_eq fun n ↦
    TauCeti.hardyBasis.repr.injective (lp.ext <| funext fun m ↦ ?_)
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change ⟪TauCeti.hardyBasis m,
    TauCeti.hardyFlip (dualToeplitz φ (TauCeti.hardyFlip.symm (TauCeti.hardyBasis n)))⟫_ℂ =
    ⟪TauCeti.hardyBasis m, TauCeti.toeplitz (symbolFlip φ) (TauCeti.hardyBasis n)⟫_ℂ
  rw [TauCeti.inner_hardyBasis_toeplitz_hardyBasis, fourierCoeff_symbolFlip,
    TauCeti.hardyFlip_symm_hardyBasis, ← TauCeti.hardyFlip_negativeHardyBasis m,
    TauCeti.hardyFlip.inner_map_map, inner_negativeHardyBasis_dualToeplitz]
  congr 1
  omega

/-- Norm of `dualToeplitz`: $\|S_\varphi\| = \|\varphi\|_\infty$. -/
@[simp]
theorem norm_dualToeplitz (φ : LinfT) : ‖dualToeplitz φ‖ = ‖φ‖ := by
  have hconj := hardyFlip_conj_dualToeplitz φ
  have hle1 : ‖TauCeti.toeplitz (symbolFlip φ)‖ ≤ ‖dualToeplitz φ‖ := by
    rw [← hconj]
    calc ‖(TauCeti.hardyFlip.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            dualToeplitz φ) ∘L
            TauCeti.hardyFlip.symm.toContinuousLinearEquiv.toContinuousLinearMap‖
        ≤ ‖TauCeti.hardyFlip.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            dualToeplitz φ‖ *
            ‖TauCeti.hardyFlip.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖TauCeti.hardyFlip.toContinuousLinearEquiv.toContinuousLinearMap‖ *
            ‖dualToeplitz φ‖) *
            ‖TauCeti.hardyFlip.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ := by
          gcongr
          exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (1 * ‖dualToeplitz φ‖) * 1 := by
          have h1 : ‖TauCeti.hardyFlip.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
              simp [TauCeti.hardyFlip.norm_map]
          have h2 :
              ‖TauCeti.hardyFlip.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
              simp [TauCeti.hardyFlip.symm.norm_map]
          gcongr
      _ = ‖dualToeplitz φ‖ := by ring
  have hle2 : ‖dualToeplitz φ‖ ≤ ‖φ‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun f ↦ ?_
    rw [dualToeplitz_apply]
    calc ‖TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto
            (Lp.multiplicationOperator φ (f : L2T))‖
        ≤ ‖Lp.multiplicationOperator φ (f : L2T)‖ :=
          Submodule.norm_orthogonalProjectionOnto_apply_le _ _
      _ ≤ ‖φ‖ * ‖(f : L2T)‖ := Lp.norm_multiplicationOperator_apply_le φ (f : L2T)
      _ = ‖φ‖ * ‖f‖ := rfl
  rw [TauCeti.norm_toeplitz, norm_symbolFlip] at hle1
  exact le_antisymm hle2 hle1

/-! ### Classical Model-Space Operators ($A_\varphi, B_\varphi, D_\varphi$) -/

/-- Classical truncated Toeplitz operator $A_\varphi = P_u M_\varphi|_{K_u}$ on $K_u$. -/
noncomputable def classicalTTO (u φ : LinfT) :
    HardyModelSpace.hardyModelSpace u →L[ℂ] HardyModelSpace.hardyModelSpace u :=
  (HardyModelSpace.hardyModelSpace u).orthogonalProjectionOnto ∘L
    TauCeti.toeplitz φ ∘L (HardyModelSpace.hardyModelSpace u).subtypeL

/-- Classical big truncated Hankel operator $B_\varphi = (I - P_u) M_\varphi|_{K_u}$. -/
noncomputable def classicalBigHankel (u φ : LinfT) :
    HardyModelSpace.hardyModelSpace u →L[ℂ] ↥(ambientModelSpace u)ᗮ :=
  (ambientModelSpace u)ᗮ.orthogonalProjectionOnto ∘L
    Lp.multiplicationOperator φ ∘L
    (ambientModelSpace u).subtypeL ∘L
    (ambientSubspaceEquiv
      (HardyModelSpace.hardyModelSpace u)).toContinuousLinearEquiv.toContinuousLinearMap

/-- Classical dual truncated Toeplitz operator $D_\varphi = (I - P_u) M_\varphi|_{K_u^\perp}$. -/
noncomputable def classicalDTTO (u φ : LinfT) :
    ↥(ambientModelSpace u)ᗮ →L[ℂ] ↥(ambientModelSpace u)ᗮ :=
  (ambientModelSpace u)ᗮ.orthogonalProjectionOnto ∘L
    Lp.multiplicationOperator φ ∘L (ambientModelSpace u)ᗮ.subtypeL

/-- Pointwise formula for `classicalBigHankel`. -/
@[simp]
theorem classicalBigHankel_apply (u φ : LinfT) (k : HardyModelSpace.hardyModelSpace u) :
    classicalBigHankel u φ k =
      (ambientModelSpace u)ᗮ.orthogonalProjectionOnto
        (Lp.multiplicationOperator φ ((k : TauCeti.HardySpace) : L2T)) := by
  rfl

/-- Pointwise formula for `classicalDTTO`. -/
@[simp]
theorem classicalDTTO_apply (u φ : LinfT) (f : ↥(ambientModelSpace u)ᗮ) :
    classicalDTTO u φ f =
      (ambientModelSpace u)ᗮ.orthogonalProjectionOnto
        (Lp.multiplicationOperator φ (f : L2T)) := by
  rfl

/-! ### Weighted Dual Truncated Toeplitz and Associated Operators -/

/-- The *weighted dual truncated Toeplitz operator* (Definition 3.1 of the paper):
$D_\varphi^{\mathcal{M}} = P_{\mathcal{M}^\perp} M_\varphi|_{\mathcal{M}^\perp}$ acting on
$\mathcal{M}^\perp \subseteq L^2(\mathbb{T})$. -/
noncomputable def weightedDTTO (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (φ : LinfT) :
    ↥(ambientSubspace M)ᗮ →L[ℂ] ↥(ambientSubspace M)ᗮ :=
  (ambientSubspace M)ᗮ.orthogonalProjectionOnto ∘L
    Lp.multiplicationOperator φ ∘L (ambientSubspace M)ᗮ.subtypeL

/-- Definitional formula for `weightedDTTO`. -/
theorem weightedDTTO_def (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M] (φ : LinfT) :
    weightedDTTO M φ =
      (ambientSubspace M)ᗮ.orthogonalProjectionOnto ∘L
        Lp.multiplicationOperator φ ∘L (ambientSubspace M)ᗮ.subtypeL := by
  rfl

/-- Pointwise formula for `weightedDTTO`. -/
@[simp]
theorem weightedDTTO_apply (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (φ : LinfT) (f : ↥(ambientSubspace M)ᗮ) :
    weightedDTTO M φ f =
      (ambientSubspace M)ᗮ.orthogonalProjectionOnto (Lp.multiplicationOperator φ (f : L2T)) := by
  rfl

/-- Ambient $L^2$ coercion of `weightedDTTO`. -/
theorem coe_weightedDTTO_apply (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (φ : LinfT) (f : ↥(ambientSubspace M)ᗮ) :
    (weightedDTTO M φ f : L2T) =
      (ambientSubspace M)ᗮ.starProjection (Lp.multiplicationOperator φ (f : L2T)) := by
  rfl

/-- `weightedDTTO` at the zero symbol is zero. -/
@[simp]
theorem weightedDTTO_zero (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M] :
    weightedDTTO M 0 = 0 := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp [weightedDTTO_apply, Lp.multiplicationOperator_zero]

/-- `weightedDTTO` at the unit symbol $1$ is the identity operator on $\mathcal{M}^\perp$. -/
@[simp]
theorem weightedDTTO_one (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M] :
    weightedDTTO M (1 : LinfT) = ContinuousLinearMap.id ℂ ↥(ambientSubspace M)ᗮ := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have h1 : Lp.multiplicationOperator (E := ℂ) (1 : LinfT) =
      ContinuousLinearMap.id ℂ L2T := by
    have ha : (1 : LinfT) = algebraMap ℂ LinfT 1 := (map_one _).symm
    rw [ha, Lp.multiplicationOperator_algebraMap, one_smul]
  simp [weightedDTTO_apply, h1]

/-- Adjoint of `weightedDTTO`: $(D_\varphi^{\mathcal{M}})^* = D_{\bar\varphi}^{\mathcal{M}}$
(Section 3, lines 734–751). -/
@[simp]
theorem adjoint_weightedDTTO (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (φ : LinfT) :
    ContinuousLinearMap.adjoint (weightedDTTO M φ) = weightedDTTO M (star φ) := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun g ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, weightedDTTO_apply, weightedDTTO_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  change ⟪Lp.multiplicationOperator φ (g : L2T), (f : L2T)⟫_ℂ =
    ⟪(g : L2T), Lp.multiplicationOperator (star φ) (f : L2T)⟫_ℂ
  rw [← Lp.adjoint_multiplicationOperator, ContinuousLinearMap.adjoint_inner_right]

/-- The weighted compression $A_\varphi^{\mathcal{M}} = V^* M_\varphi V$ on $K_u$
(Section 3.4, lines 1248–1262). -/
noncomputable def weightedCompression {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace K]
    (hmul : IsIsometricMultiplier h K M) (φ : LinfT) : K →L[ℂ] K :=
  ContinuousLinearMap.adjoint (hittIsometryCLM hmul) ∘L
    Lp.multiplicationOperator φ ∘L hittIsometryCLM hmul

/-- Definitional formula for `weightedCompression`. -/
theorem weightedCompression_def {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace K]
    (hmul : IsIsometricMultiplier h K M) (φ : LinfT) :
    weightedCompression hmul φ =
      ContinuousLinearMap.adjoint (hittIsometryCLM hmul) ∘L
        Lp.multiplicationOperator φ ∘L hittIsometryCLM hmul := by
  rfl

/-- Pointwise application of `weightedCompression`. -/
@[simp]
theorem weightedCompression_apply {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace K]
    (hmul : IsIsometricMultiplier h K M) (φ : LinfT) (k : K) :
    weightedCompression hmul φ k =
      ContinuousLinearMap.adjoint (hittIsometryCLM hmul)
        (Lp.multiplicationOperator φ (hittIsometryCLM hmul k)) := by
  rfl

/-- Equivalence $A_\varphi^{\mathcal{M}} = V^* P_{\mathcal{M}} M_\varphi V$. -/
theorem weightedCompression_eq_comp_starProjection {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace K] [CompleteSpace M]
    (hmul : IsIsometricMultiplier h K M) (φ : LinfT) :
    weightedCompression hmul φ =
      ContinuousLinearMap.adjoint (hittIsometryCLM hmul) ∘L (ambientSubspace M).starProjection ∘L
        Lp.multiplicationOperator φ ∘L hittIsometryCLM hmul := by
  refine ContinuousLinearMap.ext fun k ↦ ?_
  simp only [weightedCompression_apply, ContinuousLinearMap.comp_apply,
    ← hittIsometryCLM_adjoint_apply hmul, adjoint_hittIsometryCLM_apply_self]

/-- The *weighted big truncated Hankel operator* (Definition 3.12):
$B_\varphi^{\mathcal{M}} = P_{\mathcal{M}^\perp} M_\varphi|_{\mathcal{M}} :
\mathcal{M} \to \mathcal{M}^\perp$. -/
noncomputable def weightedBigHankel (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (φ : LinfT) :
    ↥(ambientSubspace M) →L[ℂ] ↥(ambientSubspace M)ᗮ :=
  (ambientSubspace M)ᗮ.orthogonalProjectionOnto ∘L
    Lp.multiplicationOperator φ ∘L (ambientSubspace M).subtypeL

/-- Definitional formula for `weightedBigHankel`. -/
theorem weightedBigHankel_def (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (φ : LinfT) :
    weightedBigHankel M φ =
      (ambientSubspace M)ᗮ.orthogonalProjectionOnto ∘L
        Lp.multiplicationOperator φ ∘L (ambientSubspace M).subtypeL := by
  rfl

/-- Pointwise application of `weightedBigHankel`. -/
@[simp]
theorem weightedBigHankel_apply (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (φ : LinfT) (x : ↥(ambientSubspace M)) :
    weightedBigHankel M φ x =
      (ambientSubspace M)ᗮ.orthogonalProjectionOnto (Lp.multiplicationOperator φ (x : L2T)) := by
  rfl

/-- Adjoint of `weightedBigHankel`: $(B_\varphi^{\mathcal{M}})^* =
P_{\mathcal{M}} M_{\bar\varphi}|_{\mathcal{M}^\perp}$. -/
@[simp]
theorem adjoint_weightedBigHankel (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (φ : LinfT) :
    ContinuousLinearMap.adjoint (weightedBigHankel M φ) =
      (ambientSubspace M).orthogonalProjectionOnto ∘L
        Lp.multiplicationOperator (star φ) ∘L (ambientSubspace M)ᗮ.subtypeL := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, weightedBigHankel_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  change ⟪Lp.multiplicationOperator φ (x : L2T), (f : L2T)⟫_ℂ =
    ⟪(x : L2T), Lp.multiplicationOperator (star φ) (f : L2T)⟫_ℂ
  rw [← Lp.adjoint_multiplicationOperator, ContinuousLinearMap.adjoint_inner_right]

/-- The compression $T_\varphi^{\mathcal{N}} = P_{\mathcal{N}} M_\varphi|_{\mathcal{N}}$ on the
analytic defect space $\mathcal{N} = H^2 \ominus \mathcal{M}$. -/
noncomputable def defectCompression (M : Submodule ℂ TauCeti.HardySpace) (φ : LinfT) :
    ↥(analyticDefectSpace M) →L[ℂ] ↥(analyticDefectSpace M) :=
  (analyticDefectSpace M).orthogonalProjectionOnto ∘L
    TauCeti.toeplitz φ ∘L (analyticDefectSpace M).subtypeL

/-- Pointwise formula for `defectCompression`. -/
@[simp]
theorem defectCompression_apply (M : Submodule ℂ TauCeti.HardySpace) (φ : LinfT)
    (f : ↥(analyticDefectSpace M)) :
    defectCompression M φ f =
      (analyticDefectSpace M).orthogonalProjectionOnto
        (TauCeti.toeplitz φ (f : TauCeti.HardySpace)) := by
  rfl

/-- The *weighted truncated Hankel operator* (Definition 4.1):
$H_\varphi^{\mathcal{M}} = P_{\mathcal{M}^\perp} M_\varphi V : K \to \mathcal{M}^\perp$. -/
noncomputable def weightedHankel {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace M]
    (hmul : IsIsometricMultiplier h K M) (φ : LinfT) :
    K →L[ℂ] ↥(ambientSubspace M)ᗮ :=
  (ambientSubspace M)ᗮ.orthogonalProjectionOnto ∘L
    Lp.multiplicationOperator φ ∘L hittIsometryCLM hmul

/-- Definitional formula for `weightedHankel`. -/
theorem weightedHankel_def {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace M]
    (hmul : IsIsometricMultiplier h K M) (φ : LinfT) :
    weightedHankel hmul φ =
      (ambientSubspace M)ᗮ.orthogonalProjectionOnto ∘L
        Lp.multiplicationOperator φ ∘L hittIsometryCLM hmul := by
  rfl

/-- Pointwise formula for `weightedHankel`. -/
@[simp]
theorem weightedHankel_apply {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace M]
    (hmul : IsIsometricMultiplier h K M) (φ : LinfT) (k : K) :
    weightedHankel hmul φ k =
      (ambientSubspace M)ᗮ.orthogonalProjectionOnto
        (Lp.multiplicationOperator φ (hittIsometryCLM hmul k)) := by
  rfl

/-- Factorization $H_\varphi^{\mathcal{M}} = B_\varphi^{\mathcal{M}} V_{\mathrm{amb}}$. -/
theorem weightedHankel_eq_weightedBigHankel_comp {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace M]
    (hmul : IsIsometricMultiplier h K M) (φ : LinfT) :
    weightedHankel hmul φ =
      weightedBigHankel M φ ∘L
        (hittAmbientUnitary hmul).toContinuousLinearEquiv.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun k ↦ ?_
  simp [weightedHankel_apply, weightedBigHankel_apply, coe_hittAmbientUnitary]

/-- Adjoint of `weightedHankel`: $(H_\varphi^{\mathcal{M}})^* =
V^* M_{\bar\varphi} P_{\mathcal{M}^\perp}$. -/
@[simp]
theorem adjoint_weightedHankel {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace K] [CompleteSpace M]
    (hmul : IsIsometricMultiplier h K M) (φ : LinfT) :
    ContinuousLinearMap.adjoint (weightedHankel hmul φ) =
      ContinuousLinearMap.adjoint (hittIsometryCLM hmul) ∘L
        Lp.multiplicationOperator (star φ) ∘L (ambientSubspace M)ᗮ.subtypeL := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun k ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, weightedHankel_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  change ⟪Lp.multiplicationOperator φ (hittIsometryCLM hmul k), (f : L2T)⟫_ℂ =
    ⟪hittIsometryCLM hmul k, Lp.multiplicationOperator (star φ) (f : L2T)⟫_ℂ
  rw [← Lp.adjoint_multiplicationOperator, ContinuousLinearMap.adjoint_inner_right]

/-- The *generalized dual shift* $S_{\mathcal{M}^\perp} = D_z^{\mathcal{M}} =
P_{\mathcal{M}^\perp} M_z|_{\mathcal{M}^\perp}$ on $\mathcal{M}^\perp$ (Section 5). -/
noncomputable def generalizedDualShift (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M] :
    ↥(ambientSubspace M)ᗮ →L[ℂ] ↥(ambientSubspace M)ᗮ :=
  weightedDTTO M (fourierLp (T := 1) ∞ 1)

/-- Definitional formula for `generalizedDualShift`. -/
theorem generalizedDualShift_def (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M] :
    generalizedDualShift M = weightedDTTO M (fourierLp (T := 1) ∞ 1) := by
  rfl

/-- Adjoint of the generalized dual shift: $S_{\mathcal{M}^\perp}^* = D_{\bar z}^{\mathcal{M}}$. -/
@[simp]
theorem adjoint_generalizedDualShift (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M] :
    ContinuousLinearMap.adjoint (generalizedDualShift M) =
      weightedDTTO M (fourierLp (T := 1) ∞ (-1)) := by
  rw [generalizedDualShift_def, adjoint_weightedDTTO, TauCeti.star_fourierLp]

end

end Papers.arxiv_2608_03334
