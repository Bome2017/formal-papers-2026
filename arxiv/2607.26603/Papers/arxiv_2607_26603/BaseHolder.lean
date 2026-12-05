module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiao Tang, "Holder regularity of Hartman-Grobman theorem on vector bundle", arXiv:2607.26603,
https://arxiv.org/abs/2607.26603. Original paper copyright (c) 2026 Xiao Tang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2607_26603.BaseHolderOperator

/-!
# Basewise Hölder Regularity of Hyperbolic Bundle Linearizations (`arXiv:2607.26603`, Thm. 2)

This module proves Lemma 3.2 (`lm-Holder-along.base`) and Theorem 2 (`thm2`) of
`arXiv:2607.26603` under standard Lean axioms (inside `namespace Papers.arxiv_2607_26603`):

- `isBaseHolderFiberMap_zero`: the zero perturbation satisfies `IsBaseHolderFiberMap`.
- `lemma_3_2_base_holder_perturbed_admissibleExp` and `lemma_3_2_base_holder_perturbed`: for any
  bi-Lipschitz base homeomorphism `f` and zero-section-vanishing admissible perturbations `φ, ψ`
  satisfying `(1.7)`–`(1.8)`, the unique conjugacy `Id + h` (`Id + htilde`) from Lemma 3.1 is
  simultaneously fiberwise `α`-Hölder and locally basewise `(alphatilde, α)`-Hölder for an
  exponent `0 < alphatilde ≤ α * β` (`alphatilde < 1`) on a finite restricted trivialization cover
  with Lebesgue radius `r₀ > 0`.
- `theorem_2_base_holder_linearization_admissibleExp`, `theorem_2_base_holder_linearization`, and
  `IsHyperbolicBundleAuto.exists_base_fiber_holder_linearization`: specialization to `ψ = 0`
  linearizing `A + φ` to `A` both over an adapted splitting norm and intrinsically from
  `IsHyperbolicBundleAuto`.

## Main declarations

- `isBaseHolderFiberMap_zero`
- `lemma_3_2_base_holder_perturbed_admissibleExp`, `lemma_3_2_base_holder_perturbed`
- `theorem_2_base_holder_linearization_admissibleExp`, `theorem_2_base_holder_linearization`
- `IsHyperbolicBundleAuto.exists_base_fiber_holder_linearization`

## Source correspondence

- Section 1, Theorem 2 (`arXiv:2607.26603`, lines 240–260) and Remark 2 (lines 277–280).
- Section 3, Lemma 3.2 (`lm-Holder-along.base`, lines 631–888).

## Formalization Notes

- As documented in `README.md#formalization-notes` and `ErrataBase.lean`, Theorem 2 requires
  the repaired hypotheses `∀ x, φ x 0 = 0` (and `∀ x, ψ x 0 = 0` in Lemma 3.2) and
  `IsBiLipschitzHomeomorph f ℓf Lf` (rather than forward-only Lipschitzness of `f`). Moreover,
  Theorem 2 is proved without assuming smallness of `B_φ` (`B_ψ`).
-/

public section

open Bundle Filter Function Metric Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2607_26603

section LocalRestrOpenHelpers

private lemma base_isLinear_restrOpen {X F : Type*} {E : X → Type*} [TopologicalSpace X]
    [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
    [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] {W : Set X} (hW : IsOpen W) :
    (e.restrOpen W hW).IsLinear ℝ :=
  ⟨fun _ hb ↦ e.linear ℝ hb.1⟩

private lemma base_restrOpen_baseSet_of_subset {X F : Type*} {E : X → Type*} [TopologicalSpace X]
    [TopologicalSpace F] [TopologicalSpace (TotalSpace F E)] (e : Trivialization F (π F E))
    {W : Set X} (hW : IsOpen W) (hW_sub : W ⊆ e.baseSet) : (e.restrOpen W hW).baseSet = W :=
  Set.inter_eq_right.mpr hW_sub

private lemma base_continuousLinearMapAt_restrOpen_eq {X F : Type*} {E : X → Type*}
    [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommMonoid (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] (e : Trivialization F (π F E)) [e.IsLinear ℝ] {W : Set X}
    (hW : IsOpen W) {x : X} (hxW : x ∈ W) (hx : x ∈ e.baseSet) :
    let _ : (e.restrOpen W hW).IsLinear ℝ := base_isLinear_restrOpen e hW
    (e.restrOpen W hW).continuousLinearMapAt ℝ x = e.continuousLinearMapAt ℝ x := by
  let _ : (e.restrOpen W hW).IsLinear ℝ := base_isLinear_restrOpen e hW
  ext v
  rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) (e.restrOpen W hW) ⟨hx, hxW⟩,
    Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hx]
  rfl

private lemma base_symmL_restrOpen_eq {X F : Type*} {E : X → Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] {W : Set X} (hW : IsOpen W) {x : X}
    (hxW : x ∈ W) (hx : x ∈ e.baseSet) :
    let _ : (e.restrOpen W hW).IsLinear ℝ := base_isLinear_restrOpen e hW
    (e.restrOpen W hW).symmL ℝ x = e.symmL ℝ x := by
  let _ : (e.restrOpen W hW).IsLinear ℝ := base_isLinear_restrOpen e hW
  ext w
  have hw : e.continuousLinearMapAt ℝ x ((e.restrOpen W hW).symmL ℝ x w) = w := by
    rw [← base_continuousLinearMapAt_restrOpen_eq e hW hxW hx]
    exact (e.restrOpen W hW).continuousLinearMapAt_symmL (R := ℝ) ⟨hx, hxW⟩ w
  rw [← e.symmL_continuousLinearMapAt (R := ℝ) hx ((e.restrOpen W hW).symmL ℝ x w), hw]

end LocalRestrOpenHelpers

/-- The zero fiber map `(x, _) ↦ 0` satisfies `IsBaseHolderFiberMap` with constant `1` for any
exponent `0 < β < 1`. -/
theorem isBaseHolderFiberMap_zero {X F : Type*} {E : X → Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    (f : X → X) {ι : Type*} (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    IsBaseHolderFiberMap f (fun x (_ : E x) ↦ (0 : E (f x))) e 1 β := by
  rw [isBaseHolderFiberMap_iff]
  refine ⟨one_pos, hβ0, hβ1, fun i j x x' v _ _ _ _ ↦ ?_⟩
  simp only [map_zero, sub_self, norm_zero]
  positivity

section LocalBaseHolderBridge

private lemma isLocalBaseHolderFiberMap_of_mem_baseHolderSectionSet
    {X F : Type*} {E : X → Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {nrm : ∀ x : X, E x → ℝ}
    {ι κ : Type*} {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ]
    {idx : κ → ι} {c : κ → X} {W : κ → Set X} {M α alphatilde Mtilde R_norm c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hα0 : 0 < α) (halphatilde0 : 0 < alphatilde)
    (hMt_pos : 0 < Mtilde)
    (hW : ∀ k : κ, c k ∈ W k ∧ IsOpen (W k) ∧ W k ⊆ (e (idx k)).baseSet)
    (hW_eqv : ∀ (k : κ) (w : F),
      c₁ * ‖w‖ ≤ chartNorm nrm e idx c k w ∧ chartNorm nrm e idx c k w ≤ c₂ * ‖w‖)
    {σ : BoundedBundleSection F E nrm}
    (hσ : σ ∈ BaseHolderSectionSet nrm e idx W (chartNorm nrm e idx c) M α alphatilde Mtilde
      R_norm) :
    let eW : κ → Trivialization F (π F E) := fun k ↦ (e (idx k)).restrOpen (W k) (hW k).2.1
    let _ : ∀ k, (eW k).IsLinear ℝ := fun k ↦ base_isLinear_restrOpen (e (idx k)) (hW k).2.1
    IsLocalBaseHolderFiberMap eW (c₁⁻¹ * Mtilde * c₂ ^ α) alphatilde α σ.val := by
  intro eW heW_lin
  have hbase_eq : ∀ k : κ, (eW k).baseSet = W k :=
    fun k ↦ base_restrOpen_baseSet_of_subset (e (idx k)) (hW k).2.1 (hW k).2.2
  have hσ_base := (mem_baseHolderSectionSet_iff.mp hσ).2.2.2
  rw [isLocalBaseHolderFiberMap_iff]
  refine ⟨mul_pos (mul_pos (inv_pos.mpr hc₁) hMt_pos) (Real.rpow_pos_of_pos hc₂ α),
    halphatilde0, fun k x x' v hx hx' ↦ ?_⟩
  have hxW : x ∈ W k := by rwa [← hbase_eq k]
  have hx'W : x' ∈ W k := by rwa [← hbase_eq k]
  have hxe : x ∈ (e (idx k)).baseSet := (hW k).2.2 hxW
  have hx'e : x' ∈ (e (idx k)).baseSet := (hW k).2.2 hx'W
  let d_vec :=
    (e (idx k)).continuousLinearMapAt ℝ x (σ.val x ((e (idx k)).symmL ℝ x v)) -
      (e (idx k)).continuousLinearMapAt ℝ x' (σ.val x' ((e (idx k)).symmL ℝ x' v))
  have heq : (eW k).continuousLinearMapAt ℝ x (σ.val x ((eW k).symmL ℝ x v)) -
      (eW k).continuousLinearMapAt ℝ x' (σ.val x' ((eW k).symmL ℝ x' v)) = d_vec := by
    rw [base_continuousLinearMapAt_restrOpen_eq (e (idx k)) (hW k).2.1 hxW hxe,
      base_continuousLinearMapAt_restrOpen_eq (e (idx k)) (hW k).2.1 hx'W hx'e,
      base_symmL_restrOpen_eq (e (idx k)) (hW k).2.1 hxW hxe,
      base_symmL_restrOpen_eq (e (idx k)) (hW k).2.1 hx'W hx'e]
  rw [heq]
  have h1 : ‖d_vec‖ ≤ c₁⁻¹ * chartNorm nrm e idx c k d_vec :=
    (le_inv_mul_iff₀ hc₁).mpr (hW_eqv k d_vec).1
  have h2 : chartNorm nrm e idx c k d_vec ≤
      Mtilde * dist x x' ^ alphatilde * chartNorm nrm e idx c k v ^ α :=
    hσ_base k x x' v hxW hx'W
  have hnv0 : 0 ≤ chartNorm nrm e idx c k v :=
    (mul_nonneg hc₁.le (norm_nonneg v)).trans (hW_eqv k v).1
  have h3 : chartNorm nrm e idx c k v ^ α ≤ c₂ ^ α * ‖v‖ ^ α :=
    (Real.rpow_le_rpow hnv0 (hW_eqv k v).2 hα0.le).trans_eq
      (Real.mul_rpow hc₂.le (norm_nonneg v))
  calc ‖d_vec‖
      ≤ c₁⁻¹ * chartNorm nrm e idx c k d_vec := h1
    _ ≤ c₁⁻¹ * (Mtilde * dist x x' ^ alphatilde * chartNorm nrm e idx c k v ^ α) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc₁.le)
    _ ≤ c₁⁻¹ * (Mtilde * dist x x' ^ alphatilde * (c₂ ^ α * ‖v‖ ^ α)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h3 (mul_nonneg hMt_pos.le (Real.rpow_nonneg dist_nonneg _)))
          (inv_nonneg.mpr hc₁.le)
    _ = (c₁⁻¹ * Mtilde * c₂ ^ α) * dist x x' ^ alphatilde * ‖v‖ ^ α := by ring

end LocalBaseHolderBridge

section Lemma32AndTheorem2

variable {X F : Type*} {E : X → Type*} [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E]
  {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)} {P : ∀ x : X, E x →L[ℝ] E x}
  {nrm : ∀ x : X, E x → ℝ} {τ ℓ L δ : ℝ} {φ ψ : ∀ x : X, E x → E (f x)}
  (hA : IsContinuousBundleMap F E f (fun x v ↦ A x v)) (hP_idem : ∀ x : X, IsIdempotentElem (P x))
  (hcomm : ∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
    (P (f x)).comp (A x).toContinuousLinearMap)
  (hP_cont : IsContinuousBundleMap F E id (fun x v ↦ P x v))
  (hnrm : IsContinuousBundleNorm F E nrm)
  (hequiv : IsUniformlyEquivBundleNorms E (riemannianBundleNorm E) nrm)
  (hadapt : IsAdaptedBundleNorm f A P nrm τ) (hmax : IsMaxSplittingNorm P nrm)
  (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)

include hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds

private lemma lemma_3_2_core
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ) (hφ0 : ∀ x : X, φ x 0 = 0)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ) (hψ0 : ∀ x : X, ψ x 0 = 0)
    {ℓf Lf : ℝ} (hf : IsBiLipschitzHomeomorph f ℓf Lf)
    {ι : Type*} [Finite ι] {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ]
    (hcover : IsLinearTrivCover F E e)
    {M_A M_φ M_ψ β : ℝ}
    (hHolderA : IsBaseHolderAuto f (fun x ↦ (A x).toContinuousLinearMap) e M_A β)
    (hHolderφ : IsBaseHolderFiberMap f φ e M_φ β)
    (hHolderψ : IsBaseHolderFiberMap f ψ e M_ψ β) :
    ∃ (H : TotalSpace F E ≃ₜ TotalSpace F E) (h htilde : ∀ x : X, E x → E x),
      (∀ p : TotalSpace F E, H p = ⟨p.proj, p.2 + h p.proj p.2⟩) ∧
      (∀ p : TotalSpace F E, H.symm p = ⟨p.proj, p.2 + htilde p.proj p.2⟩) ∧
      IsConjugacyOverId f (fun x v ↦ A x v + φ x v) (fun x v ↦ A x v + ψ x v)
        (fun x v ↦ v + h x v) ∧
      IsConjugacyOverId f (fun x v ↦ A x v + ψ x v) (fun x v ↦ A x v + φ x v)
        (fun x v ↦ v + htilde x v) ∧
      IsFiberBounded E nrm h ∧ IsFiberBounded E (riemannianBundleNorm E) h ∧
      IsFiberBounded E nrm htilde ∧ IsFiberBounded E (riemannianBundleNorm E) htilde ∧
      (∀ x : X, h x 0 = 0) ∧ (∀ x : X, htilde x 0 = 0) ∧
      (∀ α : ℝ, IsAdmissibleFiberExponent τ ℓ L δ α →
        ∃ (κ : Type) (_ : Fintype κ) (eW : κ → Trivialization F (π F E))
          (_ : ∀ k, (eW k).IsLinear ℝ) (r₀ alphatilde M M_r M_base : ℝ),
          0 < r₀ ∧ 0 < alphatilde ∧ alphatilde ≤ α * β ∧ alphatilde < 1 ∧
          0 < M ∧ 0 < M_r ∧ 0 < M_base ∧
          IsLinearTrivCover F E eW ∧
          (∀ k : κ, ∃ (i : ι) (W : Set X) (hW : IsOpen W),
            W ⊆ (e i).baseSet ∧ eW k = (e i).restrOpen W hW) ∧
          (∀ x : X, ∃ k : κ, Metric.closedBall x r₀ ⊆ (eW k).baseSet) ∧
          IsFiberHolder E nrm M α h ∧ IsFiberHolder E nrm M α htilde ∧
          IsFiberHolder E (riemannianBundleNorm E) M_r α h ∧
          IsFiberHolder E (riemannianBundleNorm E) M_r α htilde ∧
          IsLocalBaseHolderFiberMap eW M_base alphatilde α h ∧
          IsLocalBaseHolderFiberMap eW M_base alphatilde α htilde) ∧
      (∀ α : ℝ, 0 < α →
        α < min (Real.log (τ + δ) / Real.log (ℓ - δ))
          (Real.log ((1 - δ) / τ) / Real.log (L + δ)) →
        ∃ (κ : Type) (_ : Fintype κ) (eW : κ → Trivialization F (π F E))
          (_ : ∀ k, (eW k).IsLinear ℝ) (r₀ alphatilde M M_r M_base : ℝ),
          0 < r₀ ∧ 0 < alphatilde ∧ alphatilde ≤ α * β ∧ alphatilde < 1 ∧
          0 < M ∧ 0 < M_r ∧ 0 < M_base ∧
          IsLinearTrivCover F E eW ∧
          (∀ k : κ, ∃ (i : ι) (W : Set X) (hW : IsOpen W),
            W ⊆ (e i).baseSet ∧ eW k = (e i).restrOpen W hW) ∧
          (∀ x : X, ∃ k : κ, Metric.closedBall x r₀ ⊆ (eW k).baseSet) ∧
          IsFiberHolder E nrm M α h ∧ IsFiberHolder E nrm M α htilde ∧
          IsFiberHolder E (riemannianBundleNorm E) M_r α h ∧
          IsFiberHolder E (riemannianBundleNorm E) M_r α htilde ∧
          IsLocalBaseHolderFiberMap eW M_base alphatilde α h ∧
          IsLocalBaseHolderFiberMap eW M_base alphatilde α htilde) := by
  let hSec := pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ
  let htildeSec :=
    pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hψ hφ
  have hnrm_ax : IsBundleNorm nrm := (isContinuousBundleNorm_iff.mp hnrm).1
  have hriem_ax : IsBundleNorm (riemannianBundleNorm E) :=
    (isContinuousBundleNorm_iff.mp (isContinuousBundleNorm_riemannian (F := F) (E := E))).1
  have hadm_case : ∀ α : ℝ, IsAdmissibleFiberExponent τ ℓ L δ α →
      ∃ (κ : Type) (_ : Fintype κ) (eW : κ → Trivialization F (π F E))
        (_ : ∀ k, (eW k).IsLinear ℝ) (r₀ alphatilde M M_r M_base : ℝ),
        0 < r₀ ∧ 0 < alphatilde ∧ alphatilde ≤ α * β ∧ alphatilde < 1 ∧
        0 < M ∧ 0 < M_r ∧ 0 < M_base ∧
        IsLinearTrivCover F E eW ∧
        (∀ k : κ, ∃ (i : ι) (W : Set X) (hW : IsOpen W),
          W ⊆ (e i).baseSet ∧ eW k = (e i).restrOpen W hW) ∧
        (∀ x : X, ∃ k : κ, Metric.closedBall x r₀ ⊆ (eW k).baseSet) ∧
        IsFiberHolder E nrm M α hSec.val ∧ IsFiberHolder E nrm M α htildeSec.val ∧
        IsFiberHolder E (riemannianBundleNorm E) M_r α hSec.val ∧
        IsFiberHolder E (riemannianBundleNorm E) M_r α htildeSec.val ∧
        IsLocalBaseHolderFiberMap eW M_base alphatilde α hSec.val ∧
        IsLocalBaseHolderFiberMap eW M_base alphatilde α htildeSec.val := fun α hα ↦ by
    obtain ⟨κ, hfin, idx, c, W, r₀, ε, γ, alphatilde, M, Mtilde, R_norm, c₁, c₂,
      hr₀, _, _, hγ0, _, hγ1, halphatilde0, halphatilde, halphatilde_β, hM_pos, hMt_pos, _,
      hc₁, hc₂, _, hW, hleb, hcov, _, _, hW_eqv, hfix1, hfix2⟩ :=
      exists_baseHolder_pushforwardFixedPoint_remark1 hA hP_idem hcomm hP_cont hnrm hequiv
        hadapt hmax hbounds hφ hφ0 hψ hψ0 hf hcover hHolderA hHolderφ hHolderψ hα
    rcases isAdmissibleFiberExponent_iff.mp hα with ⟨hα0, hα1, _, _⟩
    let eW : κ → Trivialization F (π F E) := fun k ↦ (e (idx k)).restrOpen (W k) (hW k).2.1
    let heW_lin : ∀ k, (eW k).IsLinear ℝ := fun k ↦ base_isLinear_restrOpen (e (idx k)) (hW k).2.1
    have heW_base : ∀ k : κ, (eW k).baseSet = W k :=
      fun k ↦ base_restrOpen_baseSet_of_subset (e (idx k)) (hW k).2.1 (hW k).2.2
    have hcoverW : IsLinearTrivCover F E eW :=
      isLinearTrivCover_iff.mpr ⟨heW_lin, by simp_rw [heW_base]; exact hcov⟩
    have hlebW : ∀ x : X, ∃ k : κ, Metric.closedBall x r₀ ⊆ (eW k).baseSet := fun x ↦ by
      obtain ⟨k, hk⟩ := hleb x; exact ⟨k, by rwa [heW_base k]⟩
    have hh_nrm : IsFiberHolder E nrm M α hSec.val := (mem_baseHolderSectionSet_iff.mp hfix1).2.2.1
    have hht_nrm : IsFiberHolder E nrm M α htildeSec.val :=
      (mem_baseHolderSectionSet_iff.mp hfix2).2.2.1
    obtain ⟨M_r, hMr_pos, hh_r, hht_r⟩ :=
      hequiv.symm.exists_pos_isFiberHolder hnrm_ax hriem_ax hM_pos hh_nrm hht_nrm
    have halphatilde_lt1 : alphatilde < 1 := by
      have hαγ : α * γ < 1 := by nlinarith
      exact halphatilde.trans_lt hαγ
    exact ⟨κ, hfin, eW, heW_lin, r₀, alphatilde, M, M_r, c₁⁻¹ * Mtilde * c₂ ^ α,
      hr₀, halphatilde0, halphatilde_β, halphatilde_lt1, hM_pos, hMr_pos,
      mul_pos (mul_pos (inv_pos.mpr hc₁) hMt_pos) (Real.rpow_pos_of_pos hc₂ α),
      hcoverW, fun k ↦ ⟨idx k, W k, (hW k).2.1, (hW k).2.2, rfl⟩, hlebW,
      hh_nrm, hht_nrm, hh_r, hht_r,
      isLocalBaseHolderFiberMap_of_mem_baseHolderSectionSet hc₁ hc₂ hα0 halphatilde0 hMt_pos hW
        hW_eqv hfix1,
      isLocalBaseHolderFiberMap_of_mem_baseHolderSectionSet hc₁ hc₂ hα0 halphatilde0 hMt_pos hW
        hW_eqv hfix2⟩
  refine ⟨conjugacyBundleHomeo hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ,
    hSec.val, htildeSec.val,
    fun p ↦ conjugacyBundleHomeo_apply hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
      hφ hψ p,
    fun p ↦ conjugacyBundleHomeo_symm_apply hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax
      hbounds hφ hψ p,
    isConjugacyOverId_pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax
      hbounds hφ hψ,
    isConjugacyOverId_pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax
      hbounds hψ hφ,
    hSec.bounded, hequiv.symm.isFiberBounded hSec.bounded,
    htildeSec.bounded, hequiv.symm.isFiberBounded htildeSec.bounded,
    pushforwardFixedPoint_zero hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ
      hφ0 hψ0,
    pushforwardFixedPoint_zero hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hψ hφ
      hψ0 hφ0,
    hadm_case, fun α hα0 hα ↦ ?_⟩
  by_cases hne : ∃ (x : X) (v : E x), v ≠ 0
  · exact hadm_case α (isAdmissibleFiberExponent_of_lt_log_min_of_ne_zero hnrm_ax hP_idem hadapt
      hbounds hφ.nonneg hφ.lt_min hne hα0 hα)
  · push Not at hne
    have hβ0 : 0 < β := (isBaseHolderAuto_iff.mp hHolderA).2.1
    let alphatilde : ℝ := min (α * β) (1 / 2)
    have halphatilde0 : 0 < alphatilde := lt_min (mul_pos hα0 hβ0) (by norm_num)
    have halphatilde_β : alphatilde ≤ α * β := min_le_left _ _
    have halphatilde_lt1 : alphatilde < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hh_nrm : IsFiberHolder E nrm 1 α hSec.val := isFiberHolder_iff.mpr
      ⟨zero_le_one, hα0, fun x v₁ v₂ ↦ by
        rw [hne x (hSec.val x v₁ - hSec.val x v₂), hnrm_ax.zero]
        exact mul_nonneg zero_le_one (Real.rpow_nonneg (hnrm_ax.nonneg x _) α)⟩
    have hht_nrm : IsFiberHolder E nrm 1 α htildeSec.val := isFiberHolder_iff.mpr
      ⟨zero_le_one, hα0, fun x v₁ v₂ ↦ by
        rw [hne x (htildeSec.val x v₁ - htildeSec.val x v₂), hnrm_ax.zero]
        exact mul_nonneg zero_le_one (Real.rpow_nonneg (hnrm_ax.nonneg x _) α)⟩
    have hh_r : IsFiberHolder E (riemannianBundleNorm E) 1 α hSec.val := isFiberHolder_iff.mpr
      ⟨zero_le_one, hα0, fun x v₁ v₂ ↦ by
        rw [hne x (hSec.val x v₁ - hSec.val x v₂), hriem_ax.zero]
        exact mul_nonneg zero_le_one (Real.rpow_nonneg (hriem_ax.nonneg x _) α)⟩
    have hht_r : IsFiberHolder E (riemannianBundleNorm E) 1 α htildeSec.val := isFiberHolder_iff.mpr
      ⟨zero_le_one, hα0, fun x v₁ v₂ ↦ by
        rw [hne x (htildeSec.val x v₁ - htildeSec.val x v₂), hriem_ax.zero]
        exact mul_nonneg zero_le_one (Real.rpow_nonneg (hriem_ax.nonneg x _) α)⟩
    by_cases hX : IsEmpty X
    · let eW : Empty → Trivialization F (π F E) := Empty.elim
      let heW_lin : ∀ k : Empty, (eW k).IsLinear ℝ := fun k ↦ Empty.elim k
      refine ⟨Empty, inferInstance, eW, heW_lin, 1, alphatilde, 1, 1, 1,
        one_pos, halphatilde0, halphatilde_β, halphatilde_lt1, one_pos, one_pos, one_pos,
        isLinearTrivCover_iff.mpr ⟨heW_lin, by ext x; exact IsEmpty.elim hX x⟩,
        fun k ↦ Empty.elim k, fun x ↦ IsEmpty.elim hX x, hh_nrm, hht_nrm, hh_r, hht_r,
        isLocalBaseHolderFiberMap_iff.mpr ⟨one_pos, halphatilde0, fun k ↦ Empty.elim k⟩,
        isLocalBaseHolderFiberMap_iff.mpr ⟨one_pos, halphatilde0, fun k ↦ Empty.elim k⟩⟩
    · obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin ι
      let eW : Fin n → Trivialization F (π F E) :=
        fun k ↦ (e (eqv.symm k)).restrOpen (e (eqv.symm k)).baseSet (e (eqv.symm k)).open_baseSet
      let heW_lin : ∀ k, (eW k).IsLinear ℝ :=
        fun k ↦ base_isLinear_restrOpen (e (eqv.symm k)) (e (eqv.symm k)).open_baseSet
      have heW_base : ∀ k : Fin n, (eW k).baseSet = (e (eqv.symm k)).baseSet :=
        fun k ↦ base_restrOpen_baseSet_of_subset (e (eqv.symm k))
          (e (eqv.symm k)).open_baseSet Subset.rfl
      have hcovW : (⋃ k : Fin n, (eW k).baseSet) = Set.univ := by
        ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        have hx : x ∈ ⋃ i : ι, (e i).baseSet := (isLinearTrivCover_iff.mp hcover).2 ▸ Set.mem_univ x
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        refine ⟨eqv i, ?_⟩
        simpa only [heW_base, Equiv.symm_apply_apply] using hi
      obtain ⟨r₁, hr₁, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
        (fun k : Fin n ↦ (eW k).open_baseSet) (by rw [hcovW])
      have htriv_base : ∀ g : ∀ x : X, E x → E x,
          IsLocalBaseHolderFiberMap eW 1 alphatilde α g := fun g ↦
        isLocalBaseHolderFiberMap_iff.mpr ⟨one_pos, halphatilde0, fun k x x' v _ _ ↦ by
          rw [hne x (g x _), hne x' (g x' _), map_zero, map_zero, sub_self, norm_zero]
          positivity⟩
      exact ⟨Fin n, inferInstance, eW, heW_lin, r₁ / 2, alphatilde, 1, 1, 1,
        half_pos hr₁, halphatilde0, halphatilde_β, halphatilde_lt1, one_pos, one_pos, one_pos,
        isLinearTrivCover_iff.mpr ⟨heW_lin, hcovW⟩,
        fun k ↦ ⟨eqv.symm k, (e (eqv.symm k)).baseSet, (e (eqv.symm k)).open_baseSet,
          Subset.rfl, rfl⟩,
        fun x ↦ let ⟨k, hk⟩ := hleb x (Set.mem_univ x);
          ⟨k, (Metric.closedBall_subset_ball (half_lt_self hr₁)).trans hk⟩,
        hh_nrm, hht_nrm, hh_r, hht_r, htriv_base _, htriv_base _⟩

/-- Lemma 3.2 (`lm-Holder-along.base`, admissible-exponent version): perturbed-to-perturbed bundle
conjugacy `H = Id + h` with inverse `Id + htilde` that is simultaneously fiberwise `α`-Hölder and
locally basewise `(alphatilde, α)`-Hölder for every `IsAdmissibleFiberExponent τ ℓ L δ α`. -/
theorem lemma_3_2_base_holder_perturbed_admissibleExp
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ) (hφ0 : ∀ x : X, φ x 0 = 0)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ) (hψ0 : ∀ x : X, ψ x 0 = 0)
    {ℓf Lf : ℝ} (hf : IsBiLipschitzHomeomorph f ℓf Lf)
    {ι : Type*} [Finite ι] {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ]
    (hcover : IsLinearTrivCover F E e)
    {M_A M_φ M_ψ β : ℝ}
    (hHolderA : IsBaseHolderAuto f (fun x ↦ (A x).toContinuousLinearMap) e M_A β)
    (hHolderφ : IsBaseHolderFiberMap f φ e M_φ β)
    (hHolderψ : IsBaseHolderFiberMap f ψ e M_ψ β) :
    ∃ (H : TotalSpace F E ≃ₜ TotalSpace F E) (h htilde : ∀ x : X, E x → E x),
      (∀ p : TotalSpace F E, H p = ⟨p.proj, p.2 + h p.proj p.2⟩) ∧
      (∀ p : TotalSpace F E, H.symm p = ⟨p.proj, p.2 + htilde p.proj p.2⟩) ∧
      IsConjugacyOverId f (fun x v ↦ A x v + φ x v) (fun x v ↦ A x v + ψ x v)
        (fun x v ↦ v + h x v) ∧
      IsConjugacyOverId f (fun x v ↦ A x v + ψ x v) (fun x v ↦ A x v + φ x v)
        (fun x v ↦ v + htilde x v) ∧
      IsFiberBounded E nrm h ∧ IsFiberBounded E (riemannianBundleNorm E) h ∧
      IsFiberBounded E nrm htilde ∧ IsFiberBounded E (riemannianBundleNorm E) htilde ∧
      (∀ x : X, h x 0 = 0) ∧ (∀ x : X, htilde x 0 = 0) ∧
      ∀ α : ℝ, IsAdmissibleFiberExponent τ ℓ L δ α →
        ∃ (κ : Type) (_ : Fintype κ) (eW : κ → Trivialization F (π F E))
          (_ : ∀ k, (eW k).IsLinear ℝ) (r₀ alphatilde M M_r M_base : ℝ),
          0 < r₀ ∧ 0 < alphatilde ∧ alphatilde ≤ α * β ∧ alphatilde < 1 ∧
          0 < M ∧ 0 < M_r ∧ 0 < M_base ∧
          IsLinearTrivCover F E eW ∧
          (∀ k : κ, ∃ (i : ι) (W : Set X) (hW : IsOpen W),
            W ⊆ (e i).baseSet ∧ eW k = (e i).restrOpen W hW) ∧
          (∀ x : X, ∃ k : κ, Metric.closedBall x r₀ ⊆ (eW k).baseSet) ∧
          IsFiberHolder E nrm M α h ∧ IsFiberHolder E nrm M α htilde ∧
          IsFiberHolder E (riemannianBundleNorm E) M_r α h ∧
          IsFiberHolder E (riemannianBundleNorm E) M_r α htilde ∧
          IsLocalBaseHolderFiberMap eW M_base alphatilde α h ∧
          IsLocalBaseHolderFiberMap eW M_base alphatilde α htilde := by
  obtain ⟨H, h, htilde, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hadm, _⟩ :=
    lemma_3_2_core hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hφ0 hψ hψ0 hf
      hcover hHolderA hHolderφ hHolderψ
  exact ⟨H, h, htilde, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hadm⟩

/-- Lemma 3.2 (`lm-Holder-along.base`, logarithm-ratio exponent version): perturbed-to-perturbed
bundle conjugacy `H = Id + h` with inverse `Id + htilde` that is simultaneously fiberwise `α`-Hölder
and locally basewise `(alphatilde, α)`-Hölder for every exponent `α` in `(1.6)`. -/
theorem lemma_3_2_base_holder_perturbed
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ) (hφ0 : ∀ x : X, φ x 0 = 0)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ) (hψ0 : ∀ x : X, ψ x 0 = 0)
    {ℓf Lf : ℝ} (hf : IsBiLipschitzHomeomorph f ℓf Lf)
    {ι : Type*} [Finite ι] {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ]
    (hcover : IsLinearTrivCover F E e)
    {M_A M_φ M_ψ β : ℝ}
    (hHolderA : IsBaseHolderAuto f (fun x ↦ (A x).toContinuousLinearMap) e M_A β)
    (hHolderφ : IsBaseHolderFiberMap f φ e M_φ β)
    (hHolderψ : IsBaseHolderFiberMap f ψ e M_ψ β) :
    ∃ (H : TotalSpace F E ≃ₜ TotalSpace F E) (h htilde : ∀ x : X, E x → E x),
      (∀ p : TotalSpace F E, H p = ⟨p.proj, p.2 + h p.proj p.2⟩) ∧
      (∀ p : TotalSpace F E, H.symm p = ⟨p.proj, p.2 + htilde p.proj p.2⟩) ∧
      IsConjugacyOverId f (fun x v ↦ A x v + φ x v) (fun x v ↦ A x v + ψ x v)
        (fun x v ↦ v + h x v) ∧
      IsConjugacyOverId f (fun x v ↦ A x v + ψ x v) (fun x v ↦ A x v + φ x v)
        (fun x v ↦ v + htilde x v) ∧
      IsFiberBounded E nrm h ∧ IsFiberBounded E (riemannianBundleNorm E) h ∧
      IsFiberBounded E nrm htilde ∧ IsFiberBounded E (riemannianBundleNorm E) htilde ∧
      (∀ x : X, h x 0 = 0) ∧ (∀ x : X, htilde x 0 = 0) ∧
      ∀ α : ℝ, 0 < α →
        α < min (Real.log (τ + δ) / Real.log (ℓ - δ))
          (Real.log ((1 - δ) / τ) / Real.log (L + δ)) →
        ∃ (κ : Type) (_ : Fintype κ) (eW : κ → Trivialization F (π F E))
          (_ : ∀ k, (eW k).IsLinear ℝ) (r₀ alphatilde M M_r M_base : ℝ),
          0 < r₀ ∧ 0 < alphatilde ∧ alphatilde ≤ α * β ∧ alphatilde < 1 ∧
          0 < M ∧ 0 < M_r ∧ 0 < M_base ∧
          IsLinearTrivCover F E eW ∧
          (∀ k : κ, ∃ (i : ι) (W : Set X) (hW : IsOpen W),
            W ⊆ (e i).baseSet ∧ eW k = (e i).restrOpen W hW) ∧
          (∀ x : X, ∃ k : κ, Metric.closedBall x r₀ ⊆ (eW k).baseSet) ∧
          IsFiberHolder E nrm M α h ∧ IsFiberHolder E nrm M α htilde ∧
          IsFiberHolder E (riemannianBundleNorm E) M_r α h ∧
          IsFiberHolder E (riemannianBundleNorm E) M_r α htilde ∧
          IsLocalBaseHolderFiberMap eW M_base alphatilde α h ∧
          IsLocalBaseHolderFiberMap eW M_base alphatilde α htilde := by
  obtain ⟨H, h, htilde, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, hlog⟩ :=
    lemma_3_2_core hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hφ0 hψ hψ0 hf
      hcover hHolderA hHolderφ hHolderψ
  exact ⟨H, h, htilde, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hlog⟩

private lemma theorem_2_core
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ) (hφ0 : ∀ x : X, φ x 0 = 0)
    {ℓf Lf : ℝ} (hf : IsBiLipschitzHomeomorph f ℓf Lf)
    {ι : Type*} [Finite ι] {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ]
    (hcover : IsLinearTrivCover F E e)
    {M_A M_φ β : ℝ}
    (hHolderA : IsBaseHolderAuto f (fun x ↦ (A x).toContinuousLinearMap) e M_A β)
    (hHolderφ : IsBaseHolderFiberMap f φ e M_φ β) :
    ∃ (H : TotalSpace F E ≃ₜ TotalSpace F E) (h htilde : ∀ x : X, E x → E x),
      (∀ p : TotalSpace F E, H p = ⟨p.proj, p.2 + h p.proj p.2⟩) ∧
      (∀ p : TotalSpace F E, H.symm p = ⟨p.proj, p.2 + htilde p.proj p.2⟩) ∧
      IsConjugacyOverId f (fun x v ↦ A x v + φ x v) (fun x v ↦ A x v)
        (fun x v ↦ v + h x v) ∧
      IsConjugacyOverId f (fun x v ↦ A x v) (fun x v ↦ A x v + φ x v)
        (fun x v ↦ v + htilde x v) ∧
      IsFiberBounded E nrm h ∧ IsFiberBounded E (riemannianBundleNorm E) h ∧
      IsFiberBounded E nrm htilde ∧ IsFiberBounded E (riemannianBundleNorm E) htilde ∧
      (∀ x : X, h x 0 = 0) ∧ (∀ x : X, htilde x 0 = 0) ∧
      (∀ α : ℝ, IsAdmissibleFiberExponent τ ℓ L δ α →
        ∃ (κ : Type) (_ : Fintype κ) (eW : κ → Trivialization F (π F E))
          (_ : ∀ k, (eW k).IsLinear ℝ) (r₀ alphatilde M M_r M_base : ℝ),
          0 < r₀ ∧ 0 < alphatilde ∧ alphatilde ≤ α * β ∧ alphatilde < 1 ∧
          0 < M ∧ 0 < M_r ∧ 0 < M_base ∧
          IsLinearTrivCover F E eW ∧
          (∀ k : κ, ∃ (i : ι) (W : Set X) (hW : IsOpen W),
            W ⊆ (e i).baseSet ∧ eW k = (e i).restrOpen W hW) ∧
          (∀ x : X, ∃ k : κ, Metric.closedBall x r₀ ⊆ (eW k).baseSet) ∧
          IsFiberHolder E nrm M α h ∧ IsFiberHolder E nrm M α htilde ∧
          IsFiberHolder E (riemannianBundleNorm E) M_r α h ∧
          IsFiberHolder E (riemannianBundleNorm E) M_r α htilde ∧
          IsLocalBaseHolderFiberMap eW M_base alphatilde α h ∧
          IsLocalBaseHolderFiberMap eW M_base alphatilde α htilde) ∧
      (∀ α : ℝ, 0 < α →
        α < min (Real.log (τ + δ) / Real.log (ℓ - δ))
          (Real.log ((1 - δ) / τ) / Real.log (L + δ)) →
        ∃ (κ : Type) (_ : Fintype κ) (eW : κ → Trivialization F (π F E))
          (_ : ∀ k, (eW k).IsLinear ℝ) (r₀ alphatilde M M_r M_base : ℝ),
          0 < r₀ ∧ 0 < alphatilde ∧ alphatilde ≤ α * β ∧ alphatilde < 1 ∧
          0 < M ∧ 0 < M_r ∧ 0 < M_base ∧
          IsLinearTrivCover F E eW ∧
          (∀ k : κ, ∃ (i : ι) (W : Set X) (hW : IsOpen W),
            W ⊆ (e i).baseSet ∧ eW k = (e i).restrOpen W hW) ∧
          (∀ x : X, ∃ k : κ, Metric.closedBall x r₀ ⊆ (eW k).baseSet) ∧
          IsFiberHolder E nrm M α h ∧ IsFiberHolder E nrm M α htilde ∧
          IsFiberHolder E (riemannianBundleNorm E) M_r α h ∧
          IsFiberHolder E (riemannianBundleNorm E) M_r α htilde ∧
          IsLocalBaseHolderFiberMap eW M_base alphatilde α h ∧
          IsLocalBaseHolderFiberMap eW M_base alphatilde α htilde) := by
  have hnrm_ax : IsBundleNorm nrm := (isContinuousBundleNorm_iff.mp hnrm).1
  have hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ (fun _ _ ↦ 0) :=
    isAdmissiblePerturbation_zero f.continuous A hnrm_ax hφ.nonneg hφ.lt_min
  have hHolder0 : IsBaseHolderFiberMap f (fun _ _ ↦ (0 : E (f _))) e 1 β :=
    isBaseHolderFiberMap_zero f e (isBaseHolderAuto_iff.mp hHolderA).2.1
      (isBaseHolderAuto_iff.mp hHolderA).2.2.1
  simpa only [add_zero] using
    lemma_3_2_core hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hφ0 hψ
      (fun _ ↦ rfl) hf hcover hHolderA hHolderφ hHolder0

/-- Theorem 2 (`thm2`, admissible-exponent version): global fiberwise and basewise Hölder
linearization of `A + φ` to `A` over an adapted splitting norm. -/
theorem theorem_2_base_holder_linearization_admissibleExp
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ) (hφ0 : ∀ x : X, φ x 0 = 0)
    {ℓf Lf : ℝ} (hf : IsBiLipschitzHomeomorph f ℓf Lf)
    {ι : Type*} [Finite ι] {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ]
    (hcover : IsLinearTrivCover F E e)
    {M_A M_φ β : ℝ}
    (hHolderA : IsBaseHolderAuto f (fun x ↦ (A x).toContinuousLinearMap) e M_A β)
    (hHolderφ : IsBaseHolderFiberMap f φ e M_φ β) :
    ∃ (H : TotalSpace F E ≃ₜ TotalSpace F E) (h htilde : ∀ x : X, E x → E x),
      (∀ p : TotalSpace F E, H p = ⟨p.proj, p.2 + h p.proj p.2⟩) ∧
      (∀ p : TotalSpace F E, H.symm p = ⟨p.proj, p.2 + htilde p.proj p.2⟩) ∧
      IsConjugacyOverId f (fun x v ↦ A x v + φ x v) (fun x v ↦ A x v)
        (fun x v ↦ v + h x v) ∧
      IsConjugacyOverId f (fun x v ↦ A x v) (fun x v ↦ A x v + φ x v)
        (fun x v ↦ v + htilde x v) ∧
      IsFiberBounded E nrm h ∧ IsFiberBounded E (riemannianBundleNorm E) h ∧
      IsFiberBounded E nrm htilde ∧ IsFiberBounded E (riemannianBundleNorm E) htilde ∧
      (∀ x : X, h x 0 = 0) ∧ (∀ x : X, htilde x 0 = 0) ∧
      ∀ α : ℝ, IsAdmissibleFiberExponent τ ℓ L δ α →
        ∃ (κ : Type) (_ : Fintype κ) (eW : κ → Trivialization F (π F E))
          (_ : ∀ k, (eW k).IsLinear ℝ) (r₀ alphatilde M M_r M_base : ℝ),
          0 < r₀ ∧ 0 < alphatilde ∧ alphatilde ≤ α * β ∧ alphatilde < 1 ∧
          0 < M ∧ 0 < M_r ∧ 0 < M_base ∧
          IsLinearTrivCover F E eW ∧
          (∀ k : κ, ∃ (i : ι) (W : Set X) (hW : IsOpen W),
            W ⊆ (e i).baseSet ∧ eW k = (e i).restrOpen W hW) ∧
          (∀ x : X, ∃ k : κ, Metric.closedBall x r₀ ⊆ (eW k).baseSet) ∧
          IsFiberHolder E nrm M α h ∧ IsFiberHolder E nrm M α htilde ∧
          IsFiberHolder E (riemannianBundleNorm E) M_r α h ∧
          IsFiberHolder E (riemannianBundleNorm E) M_r α htilde ∧
          IsLocalBaseHolderFiberMap eW M_base alphatilde α h ∧
          IsLocalBaseHolderFiberMap eW M_base alphatilde α htilde := by
  obtain ⟨H, h, htilde, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hadm, _⟩ :=
    theorem_2_core hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hφ0 hf hcover
      hHolderA hHolderφ
  exact ⟨H, h, htilde, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hadm⟩

/-- Theorem 2 (`thm2`, logarithm-ratio exponent version): global fiberwise and basewise Hölder
linearization of `A + φ` to `A` over an adapted splitting norm. -/
theorem theorem_2_base_holder_linearization
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ) (hφ0 : ∀ x : X, φ x 0 = 0)
    {ℓf Lf : ℝ} (hf : IsBiLipschitzHomeomorph f ℓf Lf)
    {ι : Type*} [Finite ι] {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ]
    (hcover : IsLinearTrivCover F E e)
    {M_A M_φ β : ℝ}
    (hHolderA : IsBaseHolderAuto f (fun x ↦ (A x).toContinuousLinearMap) e M_A β)
    (hHolderφ : IsBaseHolderFiberMap f φ e M_φ β) :
    ∃ (H : TotalSpace F E ≃ₜ TotalSpace F E) (h htilde : ∀ x : X, E x → E x),
      (∀ p : TotalSpace F E, H p = ⟨p.proj, p.2 + h p.proj p.2⟩) ∧
      (∀ p : TotalSpace F E, H.symm p = ⟨p.proj, p.2 + htilde p.proj p.2⟩) ∧
      IsConjugacyOverId f (fun x v ↦ A x v + φ x v) (fun x v ↦ A x v)
        (fun x v ↦ v + h x v) ∧
      IsConjugacyOverId f (fun x v ↦ A x v) (fun x v ↦ A x v + φ x v)
        (fun x v ↦ v + htilde x v) ∧
      IsFiberBounded E nrm h ∧ IsFiberBounded E (riemannianBundleNorm E) h ∧
      IsFiberBounded E nrm htilde ∧ IsFiberBounded E (riemannianBundleNorm E) htilde ∧
      (∀ x : X, h x 0 = 0) ∧ (∀ x : X, htilde x 0 = 0) ∧
      ∀ α : ℝ, 0 < α →
        α < min (Real.log (τ + δ) / Real.log (ℓ - δ))
          (Real.log ((1 - δ) / τ) / Real.log (L + δ)) →
        ∃ (κ : Type) (_ : Fintype κ) (eW : κ → Trivialization F (π F E))
          (_ : ∀ k, (eW k).IsLinear ℝ) (r₀ alphatilde M M_r M_base : ℝ),
          0 < r₀ ∧ 0 < alphatilde ∧ alphatilde ≤ α * β ∧ alphatilde < 1 ∧
          0 < M ∧ 0 < M_r ∧ 0 < M_base ∧
          IsLinearTrivCover F E eW ∧
          (∀ k : κ, ∃ (i : ι) (W : Set X) (hW : IsOpen W),
            W ⊆ (e i).baseSet ∧ eW k = (e i).restrOpen W hW) ∧
          (∀ x : X, ∃ k : κ, Metric.closedBall x r₀ ⊆ (eW k).baseSet) ∧
          IsFiberHolder E nrm M α h ∧ IsFiberHolder E nrm M α htilde ∧
          IsFiberHolder E (riemannianBundleNorm E) M_r α h ∧
          IsFiberHolder E (riemannianBundleNorm E) M_r α htilde ∧
          IsLocalBaseHolderFiberMap eW M_base alphatilde α h ∧
          IsLocalBaseHolderFiberMap eW M_base alphatilde α htilde := by
  obtain ⟨H, h, htilde, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, hlog⟩ :=
    theorem_2_core hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hφ0 hf hcover
      hHolderA hHolderφ
  exact ⟨H, h, htilde, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hlog⟩

end Lemma32AndTheorem2

/-- Intrinsic hyperbolic vector bundle automorphism formulation of Theorem 2: constructing the
continuous adapted splitting norm and two-sided bounds from `IsHyperbolicBundleAuto`, every
zero-section-vanishing admissible perturbation satisfying `(1.8)` over a basewise Hölder
bi-Lipschitz bundle map linearizes via `H = Id + h` with simultaneous fiberwise and local
basewise Hölder regularity. -/
theorem IsHyperbolicBundleAuto.exists_base_fiber_holder_linearization
    {X F : Type*} {E : X → Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    [IsContinuousRiemannianBundle F E]
    {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)}
    (hA_hyp : IsHyperbolicBundleAuto F E f A)
    {ℓf Lf : ℝ} (hf : IsBiLipschitzHomeomorph f ℓf Lf)
    {ι : Type*} [Finite ι] {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ]
    (hcover : IsLinearTrivCover F E e)
    {M_A β : ℝ} (hHolderA : IsBaseHolderAuto f (fun x ↦ (A x).toContinuousLinearMap) e M_A β) :
    ∃ (P : ∀ x : X, E x →L[ℝ] E x) (nrm : ∀ x : X, E x → ℝ) (τ ℓ L : ℝ),
      IsContinuousBundleNorm F E nrm ∧
      IsUniformlyEquivBundleNorms E (riemannianBundleNorm E) nrm ∧
      IsAdaptedBundleNorm f A P nrm τ ∧
      IsMaxSplittingNorm P nrm ∧
      HasTwoSidedBundleBounds f A nrm ℓ L ∧
      ∀ (δ M_φ : ℝ) (φ : ∀ x : X, E x → E (f x)),
        IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ →
        (∀ x : X, φ x 0 = 0) →
        IsBaseHolderFiberMap f φ e M_φ β →
        ∃ (H : TotalSpace F E ≃ₜ TotalSpace F E) (h htilde : ∀ x : X, E x → E x),
          (∀ p : TotalSpace F E, H p = ⟨p.proj, p.2 + h p.proj p.2⟩) ∧
          (∀ p : TotalSpace F E, H.symm p = ⟨p.proj, p.2 + htilde p.proj p.2⟩) ∧
          IsConjugacyOverId f (fun x v ↦ A x v + φ x v) (fun x v ↦ A x v)
            (fun x v ↦ v + h x v) ∧
          IsConjugacyOverId f (fun x v ↦ A x v) (fun x v ↦ A x v + φ x v)
            (fun x v ↦ v + htilde x v) ∧
          IsFiberBounded E nrm h ∧ IsFiberBounded E (riemannianBundleNorm E) h ∧
          IsFiberBounded E nrm htilde ∧ IsFiberBounded E (riemannianBundleNorm E) htilde ∧
          (∀ x : X, h x 0 = 0) ∧ (∀ x : X, htilde x 0 = 0) ∧
          (∀ α : ℝ, IsAdmissibleFiberExponent τ ℓ L δ α →
            ∃ (κ : Type) (_ : Fintype κ) (eW : κ → Trivialization F (π F E))
              (_ : ∀ k, (eW k).IsLinear ℝ) (r₀ alphatilde M M_r M_base : ℝ),
              0 < r₀ ∧ 0 < alphatilde ∧ alphatilde ≤ α * β ∧ alphatilde < 1 ∧
              0 < M ∧ 0 < M_r ∧ 0 < M_base ∧
              IsLinearTrivCover F E eW ∧
              (∀ k : κ, ∃ (i : ι) (W : Set X) (hW : IsOpen W),
                W ⊆ (e i).baseSet ∧ eW k = (e i).restrOpen W hW) ∧
              (∀ x : X, ∃ k : κ, Metric.closedBall x r₀ ⊆ (eW k).baseSet) ∧
              IsFiberHolder E nrm M α h ∧ IsFiberHolder E nrm M α htilde ∧
              IsFiberHolder E (riemannianBundleNorm E) M_r α h ∧
              IsFiberHolder E (riemannianBundleNorm E) M_r α htilde ∧
              IsLocalBaseHolderFiberMap eW M_base alphatilde α h ∧
              IsLocalBaseHolderFiberMap eW M_base alphatilde α htilde) ∧
          (∀ α : ℝ, 0 < α →
            α < min (Real.log (τ + δ) / Real.log (ℓ - δ))
              (Real.log ((1 - δ) / τ) / Real.log (L + δ)) →
            ∃ (κ : Type) (_ : Fintype κ) (eW : κ → Trivialization F (π F E))
              (_ : ∀ k, (eW k).IsLinear ℝ) (r₀ alphatilde M M_r M_base : ℝ),
              0 < r₀ ∧ 0 < alphatilde ∧ alphatilde ≤ α * β ∧ alphatilde < 1 ∧
              0 < M ∧ 0 < M_r ∧ 0 < M_base ∧
              IsLinearTrivCover F E eW ∧
              (∀ k : κ, ∃ (i : ι) (W : Set X) (hW : IsOpen W),
                W ⊆ (e i).baseSet ∧ eW k = (e i).restrOpen W hW) ∧
              (∀ x : X, ∃ k : κ, Metric.closedBall x r₀ ⊆ (eW k).baseSet) ∧
              IsFiberHolder E nrm M α h ∧ IsFiberHolder E nrm M α htilde ∧
              IsFiberHolder E (riemannianBundleNorm E) M_r α h ∧
              IsFiberHolder E (riemannianBundleNorm E) M_r α htilde ∧
              IsLocalBaseHolderFiberMap eW M_base alphatilde α h ∧
              IsLocalBaseHolderFiberMap eW M_base alphatilde α htilde) := by
  rcases isHyperbolicBundleAuto_iff.mp hA_hyp with ⟨P, _, _, hwith⟩
  obtain ⟨nrm, τ, hnrm, hequiv, hadapt, hmax⟩ := hwith.exists_adaptedBundleNorm
  rcases isHyperbolicBundleAutoWith_iff.mp hwith with
    ⟨_, _, _, hA_cont, hP_idem, hcomm, hP_cont, _, _⟩
  obtain ⟨ℓ, L, hbounds⟩ := exists_hasTwoSidedBundleBounds f A hA_cont hnrm
  refine ⟨P, nrm, τ, ℓ, L, hnrm, hequiv, hadapt, hmax, hbounds,
    fun δ M_φ φ hφ hφ0 hHolderφ ↦
      theorem_2_core hA_cont hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hφ0 hf
        hcover hHolderA hHolderφ⟩

end Papers.arxiv_2607_26603
