module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoni López-Martínez, Quentin Menet,
   "Expansive operators on Fréchet spaces without continuous norm", arXiv:2610.19954,
   https://arxiv.org/abs/2610.19954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_19954.BanachPlusOmega
public import Papers.arxiv_2610_19954.OmegaTwoSided
public import PaperLib.Analysis.UnconditionalBasisRigidity.ReflexivityBasis
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Data.Nat.Pairing
public import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Classical Banach Space Corollaries, Infinite `ω`-Products, and Finite-Dimensional Sharpness

This module formalizes the remaining results of Section 3 of Antoni López-Martínez and Quentin
Menet, *Expansive operators on Fréchet spaces without continuous norm* (`arXiv:2610.19954`):

- **Corollary 3.3 (four classical families admitting invertible positively expansive and two-sided
  expansive operators on `X × (ℕ → 𝕜)`)**:
  1. `exists_expansive_lp_prod_pi_nat`: `X = ℓ^p(ℕ, 𝕜)` for `1 ≤ p < ∞` (`[Fact (1 ≤ p)]`, `p ≠ ⊤`).
  2. `exists_expansive_zeroAtInfty_prod_pi_nat`: `X = C₀(ℕ, 𝕜)` (`c₀`).
  3. `exists_expansive_hilbert_prod_pi_nat`: any infinite-dimensional Hilbert space `H`
     (`[InnerProductSpace 𝕜 H] [CompleteSpace H]`, `¬ FiniteDimensional 𝕜 H`, without any
     separability assumption).
  4. `exists_expansive_nonreflexive_unconditionalBasis_prod_pi_nat`: any non-reflexive Banach space
     `X` (`¬ Function.Surjective (inclusionInDoubleDual 𝕜 X)`) admitting an `ℕ`-indexed
     `UnconditionalSchauderBasis ℕ 𝕜 X`, via James's theorem
     (`UnconditionalSchauderBasis.surjective_inclusionInDoubleDual_of_no_complemented_zeroAtInfty`).
- **Proposition 3.4**: `exists_expansive_pi_nat_lp` and `exists_expansive_pi_nat_zeroAtInfty`,
  constructing invertible positively expansive and two-sided expansive operators on the infinite
  `ω`-products `ℕ → ℓ^p(ℕ, 𝕜)` (`1 ≤ p ≤ ∞`) and `ℕ → C₀(ℕ, 𝕜)`.
- **Concluding finite-dimensional sharpness remark (Section 3, after Problem 3.5)**:
  `not_isPositivelyExpansive_prod_pi_nat_of_finiteDimensional` and
  `not_isTwoSidedExpansive_prod_pi_nat_of_finiteDimensional`, proving that if `X` is
  finite-dimensional then `X × (ℕ → 𝕜) ≃L[𝕜] (ℕ → 𝕜)` (`prodPiNatEquivOfFiniteDimensional`) and
  therefore `X × (ℕ → 𝕜)` admits neither positively expansive nor two-sided expansive operators.
- **Concrete intended-domain non-vacuity checks** (`nonvacuity_*`) instantiating Corollary 3.3 and
  Proposition 3.4 on `ℓ^2(ℕ, ℝ) × (ℕ → ℝ)`, `C₀(ℕ, ℝ) × (ℕ → ℝ)`, and `ℕ → ℓ^2(ℕ, ℝ)` equipped
  with their canonical Fréchet metrics.

## Source correspondence

Corresponds to Section 3 (Corollary 3.3, Proposition 3.4, Problem 3.5 concluding remark) of
`2026_10_14_arXiv_Expansivity_on_omega.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2610_19954

open Filter Function Topology NormedSpace
open scoped ENNReal NNReal lp ZeroAtInfty

section ModelShiftsOnLpAndC0

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Forward shift `e_k ↦ e_{k+1}` on `ℓ^p(ℕ, 𝕜)` (`1 ≤ p`). -/
private noncomputable def lpForwardShift (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ℓ^p(ℕ, 𝕜) →L[𝕜] ℓ^p(ℕ, 𝕜) :=
  have hinj : ({i : ℕ | 1 ≤ i} : Set ℕ).InjOn (fun i ↦ i - 1) :=
    fun a (ha : 1 ≤ a) b (hb : 1 ≤ b) (h : a - 1 = b - 1) ↦ by omega
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨({i : ℕ | 1 ≤ i} : Set ℕ).indicator (f ∘ fun i ↦ i - 1),
        Memℓp.indicator_comp (lp.memℓp f) hinj⟩
      map_add' := fun f g ↦ by
        ext i; simp only [lp.coeFn_add, Pi.add_apply]
        by_cases hi : 1 ≤ i <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hi]
      map_smul' := fun c f ↦ by
        ext i; simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply]
        by_cases hi : 1 ≤ i <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hi] }
    1 fun f ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_eq_indicator_comp hinj fun _ ↦ rfl

/-- Backward shift `e_0 ↦ 0`, `e_{k+1} ↦ e_k` on `ℓ^p(ℕ, 𝕜)` (`1 ≤ p`). -/
private noncomputable def lpBackwardShift (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ℓ^p(ℕ, 𝕜) →L[𝕜] ℓ^p(ℕ, 𝕜) :=
  have hinj : (Set.univ : Set ℕ).InjOn (fun i : ℕ ↦ i + 1) := fun _ _ _ _ h ↦ Nat.succ.inj h
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨(Set.univ : Set ℕ).indicator (f ∘ fun i ↦ i + 1),
        Memℓp.indicator_comp (lp.memℓp f) hinj⟩
      map_add' := fun f g ↦ by
        ext i; simp only [lp.coeFn_add, Pi.add_apply, Set.indicator_univ, Function.comp_apply]
      map_smul' := fun c f ↦ by
        ext i
        simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, Set.indicator_univ,
          Function.comp_apply] }
    1 fun f ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_eq_indicator_comp hinj fun _ ↦ rfl

private lemma lpForwardShift_single (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) :
    lpForwardShift (𝕜 := 𝕜) p (lp.single p k 1) = lp.single p (k + 1) 1 := by
  ext i
  change ({j : ℕ | 1 ≤ j} : Set ℕ).indicator ((lp.single p k (1 : 𝕜)) ∘ fun j ↦ j - 1) i =
    (lp.single p (k + 1) (1 : 𝕜) : ℓ^p(ℕ, 𝕜)) i
  by_cases hi : 1 ≤ i
  · have hmem : i ∈ ({j : ℕ | 1 ≤ j} : Set ℕ) := hi
    rw [Set.indicator_of_mem hmem, Function.comp_apply, lp.single_apply, lp.single_apply,
      Pi.single_apply, Pi.single_apply]
    by_cases hik : i - 1 = k
    · have hik' : i = k + 1 := by omega
      simp [hik']
    · have hik' : i ≠ k + 1 := by omega
      simp [hik, hik']
  · have hi0 : i = 0 := by omega
    subst hi0
    simp [lp.single_apply]

private lemma lpBackwardShift_single_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lpBackwardShift (𝕜 := 𝕜) p (lp.single p 0 1) = 0 := by
  ext i
  change (Set.univ : Set ℕ).indicator ((lp.single p 0 (1 : 𝕜)) ∘ fun j ↦ j + 1) i = 0
  simp [lp.single_apply]

private lemma lpBackwardShift_single_succ (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) :
    lpBackwardShift (𝕜 := 𝕜) p (lp.single p (k + 1) 1) = lp.single p k 1 := by
  ext i
  change (Set.univ : Set ℕ).indicator ((lp.single p (k + 1) (1 : 𝕜)) ∘ fun j ↦ j + 1) i =
    (lp.single p k (1 : 𝕜) : ℓ^p(ℕ, 𝕜)) i
  simp [lp.single_apply, Pi.single_apply]

/-- Forward shift `e_k ↦ e_{k+1}` on `C₀(ℕ, 𝕜)`. -/
noncomputable def c0ForwardShift : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ZeroAtInftyContinuousMap.cons 0 f
      map_add' := fun f g ↦ by rw [← ZeroAtInftyContinuousMap.cons_add, add_zero]
      map_smul' := fun c f ↦ by
        rw [← ZeroAtInftyContinuousMap.cons_smul, smul_zero, RingHom.id_apply] }
    1 fun f ↦ by
      rw [one_mul]
      refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).2 fun n ↦ ?_
      cases n with
      | zero => simp [ZeroAtInftyContinuousMap.cons_apply_zero]
      | succ m =>
        simpa [ZeroAtInftyContinuousMap.cons_apply_succ] using
          ZeroAtInftyContinuousMap.norm_coe_le_norm f m

/-- Backward shift `e_0 ↦ 0`, `e_{k+1} ↦ e_k` on `C₀(ℕ, 𝕜)`. -/
noncomputable def c0BackwardShift : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ZeroAtInftyContinuousMap.mkOfDiscrete (fun n ↦ f (n + 1)) (by
        rw [Nat.cofinite_eq_atTop]
        exact (Nat.cofinite_eq_atTop ▸ f.tendsto_cofinite : Tendsto f atTop (𝓝 0)).comp
          ((StrictMono.tendsto_atTop) fun i j h ↦ Nat.succ_lt_succ h))
      map_add' := fun _ _ ↦ by ext n; simp
      map_smul' := fun _ _ ↦ by ext n; simp }
    1 fun f ↦ by
      rw [one_mul]
      exact (ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).2 fun n ↦ by
        simpa using ZeroAtInftyContinuousMap.norm_coe_le_norm f (n + 1)

private lemma c0ForwardShift_apply (f : C₀(ℕ, 𝕜)) :
    c0ForwardShift f = ZeroAtInftyContinuousMap.cons 0 f := by
  change ZeroAtInftyContinuousMap.cons 0 f = ZeroAtInftyContinuousMap.cons 0 f
  rfl

private lemma c0BackwardShift_apply (f : C₀(ℕ, 𝕜)) (n : ℕ) :
    c0BackwardShift f n = f (n + 1) := by
  change ZeroAtInftyContinuousMap.mkOfDiscrete (fun m ↦ f (m + 1)) _ n = f (n + 1)
  rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]

private lemma c0ForwardShift_single (k : ℕ) :
    c0ForwardShift (𝕜 := 𝕜) (ZeroAtInftyContinuousMap.single k 1) =
      ZeroAtInftyContinuousMap.single (k + 1) 1 := by
  rw [c0ForwardShift_apply]
  ext (_ | j)
  · simp [ZeroAtInftyContinuousMap.single_apply]
  · simp [ZeroAtInftyContinuousMap.single_apply]

private lemma c0BackwardShift_single_zero :
    c0BackwardShift (𝕜 := 𝕜) (ZeroAtInftyContinuousMap.single 0 1) = 0 := by
  ext j
  rw [c0BackwardShift_apply]
  simp [ZeroAtInftyContinuousMap.single_apply]

private lemma c0BackwardShift_single_succ (k : ℕ) :
    c0BackwardShift (𝕜 := 𝕜) (ZeroAtInftyContinuousMap.single (k + 1) 1) =
      ZeroAtInftyContinuousMap.single k 1 := by
  ext j
  rw [c0BackwardShift_apply]
  simp [ZeroAtInftyContinuousMap.single_apply]

/-- Transport Theorem 3.2 data along a continuous linear equivalence `e : M ≃L[𝕜] E` from a
complemented subspace `M ≤ X` to a Banach model `E` admitting a normalized unconditional basis
with continuous forward and backward shifts. -/
private lemma exists_expansive_of_complemented_equiv_shiftModel
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {M : Submodule 𝕜 X} (hM_compl : M.ClosedComplemented) (e : M ≃L[𝕜] E)
    (bE : UnconditionalSchauderBasis ℕ 𝕜 E) (hbE_norm : bE.IsNormalized)
    {FE BE : E →L[𝕜] E} (hFE : ∀ k : ℕ, FE (bE k) = bE (k + 1))
    (hBE0 : BE (bE 0) = 0) (hBE_succ : ∀ k : ℕ, BE (bE (k + 1)) = bE k) :
    ∃ T : (X × (ℕ → 𝕜)) ≃L[𝕜] (X × (ℕ → 𝕜)),
      Dynamics.IsPositivelyExpansiveCLM (T : (X × (ℕ → 𝕜)) →L[𝕜] (X × (ℕ → 𝕜))) ∧
      Dynamics.IsExpansiveCLM T ∧
      ∀ (pm : PseudoMetricSpace (X × (ℕ → 𝕜)))
        (htop : pm.toUniformSpace.toTopologicalSpace = instTopologicalSpaceProd),
        (∀ x y z : X × (ℕ → 𝕜), @dist _ pm.toDist (x + z) (y + z) = @dist _ pm.toDist x y) →
        @Dynamics.IsPositivelyExpansive (X × (ℕ → 𝕜)) pm ⇑T ∧
          @Dynamics.IsTwoSidedExpansive (X × (ℕ → 𝕜)) pm
            (cleToHomeomorph T pm.toUniformSpace.toTopologicalSpace htop) := by
  let bM_unc : UnconditionalSchauderBasis ℕ 𝕜 M := bE.map e.symm
  have hbM_semi : bM_unc.IsSeminormalized := hbE_norm.isSeminormalized.map e.symm
  let bM : SchauderBasis 𝕜 M := bM_unc.toSchauderBasis
  obtain ⟨⟨δ, hδ, hb_low⟩, _⟩ := GeneralSchauderBasis.isSeminormalized_iff.mp hbM_semi
  have hbM_low : ∀ k : ℕ, δ ≤ ‖bM k‖ := fun k ↦ by
    simpa [bM] using hb_low k
  let FM : M →L[𝕜] M := (e.symm : E →L[𝕜] M).comp (FE.comp (e : M →L[𝕜] E))
  let BM : M →L[𝕜] M := (e.symm : E →L[𝕜] M).comp (BE.comp (e : M →L[𝕜] E))
  have hFM : ∀ k : ℕ, FM (bM k) = bM (k + 1) := fun k ↦ by
    simp only [FM, bM, bM_unc, UnconditionalSchauderBasis.coe_toSchauderBasis,
      GeneralSchauderBasis.map_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, e.apply_symm_apply, hFE k]
  have hBM0 : BM (bM 0) = 0 := by
    simp only [BM, bM, bM_unc, UnconditionalSchauderBasis.coe_toSchauderBasis,
      GeneralSchauderBasis.map_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, e.apply_symm_apply, hBE0, map_zero]
  have hBM_succ : ∀ k : ℕ, BM (bM (k + 1)) = bM k := fun k ↦ by
    simp only [BM, bM, bM_unc, UnconditionalSchauderBasis.coe_toSchauderBasis,
      GeneralSchauderBasis.map_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, e.apply_symm_apply, hBE_succ k]
  exact exists_expansive_prod_pi_nat_of_schauderBasis hM_compl bM ⟨δ, hδ, hbM_low⟩
    hFM hBM0 hBM_succ

end ModelShiftsOnLpAndC0

section Corollary33

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Canonical continuous linear equivalence `(⊤ : Submodule 𝕜 E) ≃L[𝕜] E`. -/
private def submoduleTopCLE (𝕜 E : Type*) [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] : (⊤ : Submodule 𝕜 E) ≃L[𝕜] E where
  toLinearEquiv := Submodule.topEquiv
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- **Corollary 3.3(i)**: for every `p ∈ [1, ∞)` (`[Fact (1 ≤ p)]`, `p ≠ ⊤`), the Fréchet space
`ℓ^p(ℕ, 𝕜) × (ℕ → 𝕜)` (`ℓ^p ⊕ ω`) admits an invertible continuous linear operator that is
positively expansive and two-sided expansive. -/
theorem exists_expansive_lp_prod_pi_nat {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ∃ T : (ℓ^p(ℕ, 𝕜) × (ℕ → 𝕜)) ≃L[𝕜] (ℓ^p(ℕ, 𝕜) × (ℕ → 𝕜)),
      Dynamics.IsPositivelyExpansiveCLM
        (T : (ℓ^p(ℕ, 𝕜) × (ℕ → 𝕜)) →L[𝕜] (ℓ^p(ℕ, 𝕜) × (ℕ → 𝕜))) ∧
      Dynamics.IsExpansiveCLM T ∧
      ∀ (pm : PseudoMetricSpace (ℓ^p(ℕ, 𝕜) × (ℕ → 𝕜)))
        (htop : pm.toUniformSpace.toTopologicalSpace = instTopologicalSpaceProd),
        (∀ x y z : ℓ^p(ℕ, 𝕜) × (ℕ → 𝕜),
          @dist _ pm.toDist (x + z) (y + z) = @dist _ pm.toDist x y) →
        @Dynamics.IsPositivelyExpansive (ℓ^p(ℕ, 𝕜) × (ℕ → 𝕜)) pm ⇑T ∧
          @Dynamics.IsTwoSidedExpansive (ℓ^p(ℕ, 𝕜) × (ℕ → 𝕜)) pm
            (cleToHomeomorph T pm.toUniformSpace.toTopologicalSpace htop) :=
  exists_expansive_of_complemented_equiv_shiftModel Submodule.closedComplemented_top
    (submoduleTopCLE 𝕜 ℓ^p(ℕ, 𝕜))
    (lp.unconditionalBasis hp) (lp.isNormalized_unconditionalBasis hp)
    (FE := lpForwardShift p) (BE := lpBackwardShift p)
    (fun k ↦ by simpa [lp.unconditionalBasis_apply] using lpForwardShift_single (𝕜 := 𝕜) p k)
    (by simpa [lp.unconditionalBasis_apply] using lpBackwardShift_single_zero (𝕜 := 𝕜) p)
    (fun k ↦ by simpa [lp.unconditionalBasis_apply] using lpBackwardShift_single_succ (𝕜 := 𝕜) p k)

/-- **Corollary 3.3(ii)**: the Fréchet space `C₀(ℕ, 𝕜) × (ℕ → 𝕜)` (`c₀ ⊕ ω`) admits an invertible
continuous linear operator that is positively expansive and two-sided expansive. -/
theorem exists_expansive_zeroAtInfty_prod_pi_nat :
    ∃ T : (C₀(ℕ, 𝕜) × (ℕ → 𝕜)) ≃L[𝕜] (C₀(ℕ, 𝕜) × (ℕ → 𝕜)),
      Dynamics.IsPositivelyExpansiveCLM
        (T : (C₀(ℕ, 𝕜) × (ℕ → 𝕜)) →L[𝕜] (C₀(ℕ, 𝕜) × (ℕ → 𝕜))) ∧
      Dynamics.IsExpansiveCLM T ∧
      ∀ (pm : PseudoMetricSpace (C₀(ℕ, 𝕜) × (ℕ → 𝕜)))
        (htop : pm.toUniformSpace.toTopologicalSpace = instTopologicalSpaceProd),
        (∀ x y z : C₀(ℕ, 𝕜) × (ℕ → 𝕜),
          @dist _ pm.toDist (x + z) (y + z) = @dist _ pm.toDist x y) →
        @Dynamics.IsPositivelyExpansive (C₀(ℕ, 𝕜) × (ℕ → 𝕜)) pm ⇑T ∧
          @Dynamics.IsTwoSidedExpansive (C₀(ℕ, 𝕜) × (ℕ → 𝕜)) pm
            (cleToHomeomorph T pm.toUniformSpace.toTopologicalSpace htop) :=
  exists_expansive_of_complemented_equiv_shiftModel Submodule.closedComplemented_top
    (submoduleTopCLE 𝕜 C₀(ℕ, 𝕜))
    ZeroAtInftyContinuousMap.unconditionalBasis
    ZeroAtInftyContinuousMap.isNormalized_unconditionalBasis
    (FE := c0ForwardShift) (BE := c0BackwardShift)
    (fun k ↦ by
      simpa [ZeroAtInftyContinuousMap.unconditionalBasis_apply] using
        c0ForwardShift_single (𝕜 := 𝕜) k)
    (by
      simpa [ZeroAtInftyContinuousMap.unconditionalBasis_apply] using
        c0BackwardShift_single_zero (𝕜 := 𝕜))
    (fun k ↦ by
      simpa [ZeroAtInftyContinuousMap.unconditionalBasis_apply] using
        c0BackwardShift_single_succ (𝕜 := 𝕜) k)

/-- Every infinite-dimensional Hilbert space `H` over `ℝ` or `ℂ` (without any separability
hypothesis) admits a countable orthonormal sequence `v : ℕ → H`. -/
private lemma exists_nat_orthonormal_of_not_finiteDimensional
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (hH_inf : ¬ FiniteDimensional 𝕜 H) :
    ∃ v : ℕ → H, Orthonormal 𝕜 v := by
  classical
  have hex_unit : ∀ (S : Finset H), ∃ u : H, ‖u‖ = 1 ∧ ∀ w ∈ S, inner 𝕜 w u = 0 := by
    intro S
    let K : Submodule 𝕜 H := Submodule.span 𝕜 (S : Set H)
    have : FiniteDimensional 𝕜 K := FiniteDimensional.span_of_finite 𝕜 S.finite_toSet
    have : CompleteSpace K := K.isComplete_of_finiteDimensional.completeSpace_coe
    have hK_ne_top : K ≠ ⊤ := fun htop ↦
      hH_inf (Module.Finite.equiv (Submodule.topEquiv.symm.trans
        (LinearEquiv.ofEq ⊤ K htop.symm)).symm)
    have hperp_ne : Kᗮ ≠ ⊥ := by
      intro hbot
      have hcod := K.isCompl_orthogonal.sup_eq_top
      rw [hbot, sup_bot_eq] at hcod
      exact hK_ne_top hcod
    obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hperp_ne
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    let u : H := ((‖x‖ : ℝ) : 𝕜)⁻¹ • x
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']
    have hu_mem : u ∈ Kᗮ := Kᗮ.smul_mem _ hx_mem
    refine ⟨u, hu_norm, fun w hw ↦ ?_⟩
    exact (K.mem_orthogonal u).mp hu_mem w (Submodule.subset_span hw)
  let buildFin : ∀ n : ℕ, { f : Fin n → H //
      (∀ i : Fin n, ‖f i‖ = 1) ∧ ∀ i j : Fin n, i < j → inner 𝕜 (f i) (f j) = 0 } :=
    Nat.rec ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩ fun n prev ↦
      let S : Finset H := Finset.univ.image prev.1
      let u := (hex_unit S).choose
      have hu_spec := (hex_unit S).choose_spec
      ⟨Fin.snoc (α := fun _ ↦ H) prev.1 u, fun i ↦ by
        refine i.lastCases ?_ fun j ↦ ?_
        · simpa using hu_spec.1
        · simpa using prev.2.1 j,
      fun i j ↦ by
        refine j.lastCases (fun hij ↦ ?_) (fun j₀ hij ↦ ?_)
        · have hi_lt : (i : ℕ) < n := hij
          let i₀ : Fin n := ⟨i, hi_lt⟩
          have hi_eq : i = i₀.castSucc := Fin.ext rfl
          rw [hi_eq, Fin.snoc_castSucc, Fin.snoc_last]
          exact hu_spec.2 (prev.1 i₀) (Finset.mem_image_of_mem prev.1 (Finset.mem_univ i₀))
        · have hi_lt : (i : ℕ) < (j₀ : ℕ) := hij
          let i₀ : Fin n := ⟨i, hi_lt.trans j₀.isLt⟩
          have hi_eq : i = i₀.castSucc := Fin.ext rfl
          rw [hi_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact prev.2.2 i₀ j₀ hi_lt⟩
  have hcompat : ∀ (n : ℕ) (i : Fin n),
      (buildFin (n + 1)).1 i.castSucc = (buildFin n).1 i := fun n i ↦ by
    change Fin.snoc (α := fun _ ↦ H) (buildFin n).1 _ i.castSucc = (buildFin n).1 i
    exact Fin.snoc_castSucc _ _ _
  have hcompat_le : ∀ {m n : ℕ} (hmn : m ≤ n) (i : Fin m),
      (buildFin n).1 (i.castLE hmn) = (buildFin m).1 i := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => intro i; rfl
    | succ k hmk ih =>
      intro i
      have hcast : i.castLE (Nat.le_succ_of_le hmk) = (i.castLE hmk).castSucc := rfl
      rw [hcast, hcompat k (i.castLE hmk), ih i]
  let v : ℕ → H := fun n ↦ (buildFin (n + 1)).1 (Fin.last n)
  refine ⟨v, ⟨fun n ↦ (buildFin (n + 1)).2.1 (Fin.last n), fun i j hij ↦ ?_⟩⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hi_eq : v i = (buildFin (j + 1)).1 ⟨i, Nat.lt_succ_of_lt hlt⟩ := by
      dsimp only [v]
      have h1 := hcompat_le (Nat.succ_le_succ hlt.le) (Fin.last i)
      exact h1.symm
    rw [hi_eq]
    exact (buildFin (j + 1)).2.2 ⟨i, Nat.lt_succ_of_lt hlt⟩ (Fin.last j) hlt
  · have hj_eq : v j = (buildFin (i + 1)).1 ⟨j, Nat.lt_succ_of_lt hgt⟩ := by
      dsimp only [v]
      have h1 := hcompat_le (Nat.succ_le_succ hgt.le) (Fin.last j)
      exact h1.symm
    have hortho : inner 𝕜 (v j) (v i) = 0 := by
      rw [hj_eq]
      exact (buildFin (i + 1)).2.2 ⟨j, Nat.lt_succ_of_lt hgt⟩ (Fin.last i) hgt
    rw [← inner_conj_symm, hortho, map_zero]

/-- **Corollary 3.3(iii)**: for every infinite-dimensional Hilbert space `H` over `ℝ` or `ℂ` (not
assumed separable), the Fréchet space `H × (ℕ → 𝕜)` (`H ⊕ ω`) admits an invertible continuous
linear operator that is positively expansive and two-sided expansive. -/
theorem exists_expansive_hilbert_prod_pi_nat
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (hH_inf : ¬ FiniteDimensional 𝕜 H) :
    ∃ T : (H × (ℕ → 𝕜)) ≃L[𝕜] (H × (ℕ → 𝕜)),
      Dynamics.IsPositivelyExpansiveCLM (T : (H × (ℕ → 𝕜)) →L[𝕜] (H × (ℕ → 𝕜))) ∧
      Dynamics.IsExpansiveCLM T ∧
      ∀ (pm : PseudoMetricSpace (H × (ℕ → 𝕜)))
        (htop : pm.toUniformSpace.toTopologicalSpace = instTopologicalSpaceProd),
        (∀ x y z : H × (ℕ → 𝕜), @dist _ pm.toDist (x + z) (y + z) = @dist _ pm.toDist x y) →
        @Dynamics.IsPositivelyExpansive (H × (ℕ → 𝕜)) pm ⇑T ∧
          @Dynamics.IsTwoSidedExpansive (H × (ℕ → 𝕜)) pm
            (cleToHomeomorph T pm.toUniformSpace.toTopologicalSpace htop) := by
  obtain ⟨v, hv⟩ := exists_nat_orthonormal_of_not_finiteDimensional (𝕜 := 𝕜) hH_inf
  let M : Submodule 𝕜 H := (Submodule.span 𝕜 (Set.range v)).topologicalClosure
  have : CompleteSpace M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hM_compl : M.ClosedComplemented := M.isTopCompl_orthogonal.closedComplemented
  let vM : ℕ → M := fun n ↦
    ⟨v n, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)⟩
  have hvM : Orthonormal 𝕜 vM := by
    refine ⟨fun n ↦ hv.1 n, fun i j hij ↦ ?_⟩
    exact hv.2 hij
  have hdenseM : ⊤ ≤ (Submodule.span 𝕜 (Set.range vM)).topologicalClosure := by
    intro ⟨x, hx⟩ _
    change (⟨x, hx⟩ : M) ∈ closure (Submodule.span 𝕜 (Set.range vM) : Set M)
    change x ∈ closure (Submodule.span 𝕜 (Set.range v) : Set H) at hx
    rw [mem_closure_iff_nhds] at hx ⊢
    intro U hU
    rw [nhds_induced, Filter.mem_comap] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    obtain ⟨y, hyV, hy_span⟩ := hx V hV
    have hyM : y ∈ M := Submodule.le_topologicalClosure _ hy_span
    have hy_sub : (⟨y, hyM⟩ : M) ∈ Submodule.span 𝕜 (Set.range vM) := by
      have hmap : (Submodule.span 𝕜 (Set.range vM)).map M.subtype =
          Submodule.span 𝕜 (Set.range v) := by
        rw [LinearMap.map_span]
        congr 1
        ext w
        simp [vM]
      obtain ⟨z, hz, hzy⟩ := hmap.symm ▸ hy_span
      have hzeq : z = ⟨y, hyM⟩ := Subtype.ext hzy
      exact hzeq ▸ hz
    exact ⟨⟨y, hyM⟩, hVU hyV, hy_sub⟩
  let hb : HilbertBasis ℕ 𝕜 M := HilbertBasis.mk hvM hdenseM
  let eL2 : M ≃L[𝕜] ℓ^2(ℕ, 𝕜) := hb.repr.toContinuousLinearEquiv
  have h2_ne : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  exact exists_expansive_of_complemented_equiv_shiftModel hM_compl eL2
    (lp.unconditionalBasis h2_ne) (lp.isNormalized_unconditionalBasis h2_ne)
    (FE := lpForwardShift 2) (BE := lpBackwardShift 2)
    (fun k ↦ by simpa [lp.unconditionalBasis_apply] using lpForwardShift_single (𝕜 := 𝕜) 2 k)
    (by simpa [lp.unconditionalBasis_apply] using lpBackwardShift_single_zero (𝕜 := 𝕜) 2)
    (fun k ↦ by simpa [lp.unconditionalBasis_apply] using lpBackwardShift_single_succ (𝕜 := 𝕜) 2 k)

/-- **Corollary 3.3(iv)**: for every non-reflexive Banach space `X` over `ℝ` or `ℂ`
(`¬ Function.Surjective (inclusionInDoubleDual 𝕜 X)`) admitting an `ℕ`-indexed unconditional
Schauder basis `b : UnconditionalSchauderBasis ℕ 𝕜 X`, the Fréchet space `X × (ℕ → 𝕜)` (`X ⊕ ω`)
admits an invertible continuous linear operator that is positively expansive and two-sided
expansive. -/
theorem exists_expansive_nonreflexive_unconditionalBasis_prod_pi_nat
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (hnrefl : ¬ Function.Surjective (inclusionInDoubleDual 𝕜 X)) :
    ∃ T : (X × (ℕ → 𝕜)) ≃L[𝕜] (X × (ℕ → 𝕜)),
      Dynamics.IsPositivelyExpansiveCLM (T : (X × (ℕ → 𝕜)) →L[𝕜] (X × (ℕ → 𝕜))) ∧
      Dynamics.IsExpansiveCLM T ∧
      ∀ (pm : PseudoMetricSpace (X × (ℕ → 𝕜)))
        (htop : pm.toUniformSpace.toTopologicalSpace = instTopologicalSpaceProd),
        (∀ x y z : X × (ℕ → 𝕜), @dist _ pm.toDist (x + z) (y + z) = @dist _ pm.toDist x y) →
        @Dynamics.IsPositivelyExpansive (X × (ℕ → 𝕜)) pm ⇑T ∧
          @Dynamics.IsTwoSidedExpansive (X × (ℕ → 𝕜)) pm
            (cleToHomeomorph T pm.toUniformSpace.toTopologicalSpace htop) := by
  have h_or : (∃ M : Submodule 𝕜 X, M.ClosedComplemented ∧ Nonempty (M ≃L[𝕜] C₀(ℕ, 𝕜))) ∨
      (∃ N : Submodule 𝕜 X, N.ClosedComplemented ∧ Nonempty (N ≃L[𝕜] ℓ^1(ℕ, 𝕜))) := by
    by_contra! hnone
    exact hnrefl (b.surjective_inclusionInDoubleDual_of_no_complemented_zeroAtInfty
      (fun M hM ↦ hnone.1 M hM)
      (fun N hN ↦ hnone.2 N hN))
  rcases h_or with ⟨M, hMc, ⟨eM⟩⟩ | ⟨N, hNc, ⟨eN⟩⟩
  · exact exists_expansive_of_complemented_equiv_shiftModel hMc eM
      ZeroAtInftyContinuousMap.unconditionalBasis
      ZeroAtInftyContinuousMap.isNormalized_unconditionalBasis
      (FE := c0ForwardShift) (BE := c0BackwardShift)
      (fun k ↦ by
        simpa [ZeroAtInftyContinuousMap.unconditionalBasis_apply] using
          c0ForwardShift_single (𝕜 := 𝕜) k)
      (by
        simpa [ZeroAtInftyContinuousMap.unconditionalBasis_apply] using
          c0BackwardShift_single_zero (𝕜 := 𝕜))
      (fun k ↦ by
        simpa [ZeroAtInftyContinuousMap.unconditionalBasis_apply] using
          c0BackwardShift_single_succ (𝕜 := 𝕜) k)
  · exact exists_expansive_of_complemented_equiv_shiftModel hNc eN
      (lp.unconditionalBasis ENNReal.one_ne_top)
      (lp.isNormalized_unconditionalBasis ENNReal.one_ne_top)
      (FE := lpForwardShift 1) (BE := lpBackwardShift 1)
      (fun k ↦ by simpa [lp.unconditionalBasis_apply] using lpForwardShift_single (𝕜 := 𝕜) 1 k)
      (by simpa [lp.unconditionalBasis_apply] using lpBackwardShift_single_zero (𝕜 := 𝕜) 1)
      (fun k ↦ by
        simpa [lp.unconditionalBasis_apply] using lpBackwardShift_single_succ (𝕜 := 𝕜) 1 k)

end Corollary33

section Proposition34

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Abstract `ω(X)` shift-product scheme from the proof of Proposition 3.4: given a Banach space
`X` and norm-nonincreasing operators `F_A, B_A, I_A, Q_A : X →L[𝕜] X` realizing a countable
partition into copies (`B_A ∘ F_A = id`, `B_A ∘ I_A = 0`, `Q_A ∘ F_A = 0`, `Q_A ∘ I_A = id`,
`F_A ∘ B_A + I_A ∘ Q_A = id`, and isometric orthogonal sum `‖F_A x + I_A y‖ ≥ ‖F_A x‖ = ‖x‖`),
the operator `T(x) = (2 F_A(x 0) + I_A(x 1), x 2, x 3, …)` is a continuous linear automorphism of
`ℕ → X` that is positively expansive and two-sided expansive. -/
private lemma exists_expansive_pi_nat_of_blockShift
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (FA BA IA QA : X →L[𝕜] X)
    (hBF : BA.comp FA = ContinuousLinearMap.id 𝕜 X)
    (hBI : BA.comp IA = 0)
    (hQF : QA.comp FA = 0)
    (hQI : QA.comp IA = ContinuousLinearMap.id 𝕜 X)
    (hdecomp : FA.comp BA + IA.comp QA = ContinuousLinearMap.id 𝕜 X)
    (hnorm_lower : ∀ x y : X, ‖x‖ ≤ ‖(2 : 𝕜) • FA x + IA y‖ ∧
      (2 : ℝ) * ‖x‖ ≤ ‖(2 : 𝕜) • FA x + IA y‖)
    (hI_inj_zero : ∀ y : X, ‖(2 : 𝕜) • FA 0 + IA y‖ = 0 → y = 0) :
    ∃ T : (ℕ → X) ≃L[𝕜] (ℕ → X),
      Dynamics.IsPositivelyExpansiveCLM (T : (ℕ → X) →L[𝕜] (ℕ → X)) ∧
      Dynamics.IsExpansiveCLM T ∧
      ∀ (pm : PseudoMetricSpace (ℕ → X))
        (htop : pm.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace),
        (∀ x y z : ℕ → X, @dist _ pm.toDist (x + z) (y + z) = @dist _ pm.toDist x y) →
        @Dynamics.IsPositivelyExpansive (ℕ → X) pm ⇑T ∧
          @Dynamics.IsTwoSidedExpansive (ℕ → X) pm
            (cleToHomeomorph T pm.toUniformSpace.toTopologicalSpace htop) := by
  have h2_ne : (2 : 𝕜) ≠ 0 := two_ne_zero
  let S : (ℕ → X) →L[𝕜] (ℕ → X) :=
    { toFun := fun x j ↦ match j with
        | 0 => (2 : 𝕜) • FA (x 0) + IA (x 1)
        | k + 1 => x (k + 2)
      map_add' := fun x y ↦ funext fun j ↦ by
        cases j with
        | zero => simp [map_add, smul_add]; abel
        | succ k => rfl
      map_smul' := fun c x ↦ funext fun j ↦ by
        cases j with
        | zero => simp [map_smul, smul_add, smul_comm (2 : 𝕜) c]
        | succ k => rfl
      cont := continuous_pi fun j ↦ by
        cases j with
        | zero =>
          exact ((FA.continuous.comp (continuous_apply 0)).const_smul (2 : 𝕜)).add
            (IA.continuous.comp (continuous_apply 1))
        | succ k => exact continuous_apply (k + 2) }
  let Sinv : (ℕ → X) →L[𝕜] (ℕ → X) :=
    { toFun := fun x j ↦ match j with
        | 0 => (2 : 𝕜)⁻¹ • BA (x 0)
        | 1 => QA (x 0)
        | k + 2 => x (k + 1)
      map_add' := fun x y ↦ funext fun j ↦ by
        rcases j with _ | _ | k <;> simp [map_add, smul_add]
      map_smul' := fun c x ↦ funext fun j ↦ by
        rcases j with _ | _ | k
        · simp [map_smul, smul_comm (2 : 𝕜)⁻¹ c]
        · simp [map_smul]
        · rfl
      cont := continuous_pi fun j ↦ by
        rcases j with _ | _ | k
        · exact (BA.continuous.comp (continuous_apply 0)).const_smul (2 : 𝕜)⁻¹
        · exact QA.continuous.comp (continuous_apply 0)
        · exact continuous_apply (k + 1) }
  have hBF_x : ∀ u : X, BA (FA u) = u := fun u ↦ DFunLike.congr_fun hBF u
  have hBI_x : ∀ u : X, BA (IA u) = 0 := fun u ↦ DFunLike.congr_fun hBI u
  have hQF_x : ∀ u : X, QA (FA u) = 0 := fun u ↦ DFunLike.congr_fun hQF u
  have hQI_x : ∀ u : X, QA (IA u) = u := fun u ↦ DFunLike.congr_fun hQI u
  have hdecomp_x : ∀ u : X, FA (BA u) + IA (QA u) = u := fun u ↦ DFunLike.congr_fun hdecomp u
  have hleft : Function.LeftInverse Sinv S := fun x ↦ funext fun j ↦ by
    rcases j with _ | _ | k
    · change (2 : 𝕜)⁻¹ • BA ((2 : 𝕜) • FA (x 0) + IA (x 1)) = x 0
      rw [map_add, map_smul, hBF_x, hBI_x, add_zero, smul_smul, inv_mul_cancel₀ h2_ne, one_smul]
    · change QA ((2 : 𝕜) • FA (x 0) + IA (x 1)) = x 1
      rw [map_add, map_smul, hQF_x, smul_zero, zero_add, hQI_x]
    · rfl
  have hright : Function.RightInverse Sinv S := fun x ↦ funext fun j ↦ by
    cases j with
    | zero =>
      change (2 : 𝕜) • FA ((2 : 𝕜)⁻¹ • BA (x 0)) + IA (QA (x 0)) = x 0
      rw [map_smul, smul_smul, mul_inv_cancel₀ h2_ne, one_smul]
      exact hdecomp_x (x 0)
    | succ k => rfl
  let T : (ℕ → X) ≃L[𝕜] (ℕ → X) := ContinuousLinearEquiv.equivOfInverse S Sinv hleft hright
  have hT_coe : (T : (ℕ → X) →L[𝕜] (ℕ → X)) = S := rfl
  have hS_tail : ∀ (n k : ℕ) (x : ℕ → X), ((S ^ n) x) (k + 1) = x (k + 1 + n) := by
    intro n
    induction n with
    | zero => intro k x; simp
    | succ n ih =>
      intro k x
      rw [pow_succ']
      change ((S ^ n) x) (k + 2) = x (k + 1 + (n + 1))
      have hk2 : k + 2 = (k + 1) + 1 := rfl
      rw [hk2, ih (k + 1) x]
      congr 1
      omega
  have hS_norm_pow : ∀ (n : ℕ) (x : ℕ → X), (2 : ℝ) ^ n * ‖x 0‖ ≤ ‖((S ^ n) x) 0‖ := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ', pow_succ']
      change (2 : ℝ) * (2 : ℝ) ^ n * ‖x 0‖ ≤
        ‖(2 : 𝕜) • FA (((S ^ n) x) 0) + IA (((S ^ n) x) 1)‖
      have hstep := (hnorm_lower (((S ^ n) x) 0) (((S ^ n) x) 1)).2
      have hmul : (2 : ℝ) * ((2 : ℝ) ^ n * ‖x 0‖) ≤ (2 : ℝ) * ‖((S ^ n) x) 0‖ :=
        mul_le_mul_of_nonneg_left (ih x) zero_le_two
      linarith
  let q : Seminorm 𝕜 (ℕ → X) := omegaBanachSeminorm 𝕜 X 0
  have hq_apply : ∀ x : ℕ → X, q x = ‖x 0‖ := fun x ↦
    le_antisymm
      ((omegaBanachSeminorm_apply_le_iff 𝕜 X (norm_nonneg (x 0))).mpr fun j hj ↦ by
        cases Nat.le_zero.mp hj
        exact le_rfl)
      (norm_apply_le_omegaBanachSeminorm 𝕜 X le_rfl x)
  have hq_cont : Continuous q :=
    (withSeminorms_omegaBanachSeminorm 𝕜 X).continuous_seminorm 0
  have hunb : ∀ x : ℕ → X, x ≠ 0 →
      ¬ BddAbove (Set.range fun n : ℕ ↦ q (((T : (ℕ → X) →L[𝕜] (ℕ → X)) ^ n) x)) := by
    rw [hT_coe]
    intro x hx ⟨B_ub, hB_ub⟩
    have hex_nz : ∃ j : ℕ, x j ≠ 0 := by
      by_contra! hall
      exact hx (funext hall)
    have hp1_nonzero : ∃ m : ℕ, ((S ^ m) x) 0 ≠ 0 := by
      classical
      let j₀ : ℕ := Nat.find hex_nz
      have hj₀_ne : x j₀ ≠ 0 := Nat.find_spec hex_nz
      have hj₀_zero : ∀ i < j₀, x i = 0 := fun i hi ↦
        Classical.not_not.mp (Nat.find_min hex_nz hi)
      cases h_j0 : j₀ with
      | zero =>
        exact ⟨0, by simpa [h_j0] using hj₀_ne⟩
      | succ r =>
        refine ⟨r + 1, ?_⟩
        have hprev_zero : ∀ t ≤ r, ((S ^ t) x) 0 = 0 := by
          intro t ht
          induction t with
          | zero => exact hj₀_zero 0 (by omega)
          | succ t iht =>
            rw [pow_succ']
            change (2 : 𝕜) • FA (((S ^ t) x) 0) + IA (((S ^ t) x) 1) = 0
            rw [iht (by omega), hS_tail t 0 x, hj₀_zero (1 + t) (by omega), map_zero,
              smul_zero, map_zero, add_zero]
        intro h0_eq
        rw [pow_succ'] at h0_eq
        change (2 : 𝕜) • FA (((S ^ r) x) 0) + IA (((S ^ r) x) 1) = 0 at h0_eq
        rw [hprev_zero r le_rfl, hS_tail r 0 x] at h0_eq
        have h1r : 1 + r = j₀ := by omega
        rw [h1r] at h0_eq
        exact hj₀_ne (hI_inj_zero (x j₀) (by rw [h0_eq, norm_zero]))
    obtain ⟨m, hm_ne⟩ := hp1_nonzero
    have hm_pos : 0 < ‖((S ^ m) x) 0‖ := norm_pos_iff.mpr hm_ne
    have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n * ‖((S ^ m) x) 0‖) atTop atTop :=
      Tendsto.atTop_mul_const hm_pos (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp htend (B_ub + 1)).exists
    have hpow_le := hS_norm_pow n ((S ^ m) x)
    have hcomb : ((S ^ n) ((S ^ m) x)) 0 = ((S ^ (n + m)) x) 0 := by
      rw [pow_add S n m]
      rfl
    rw [hcomb] at hpow_le
    have hub := hB_ub ⟨n + m, rfl⟩
    dsimp only at hub
    rw [hq_apply] at hub
    linarith
  obtain ⟨hpos_clm, hpos_met⟩ :=
    isPositivelyExpansive_of_exists_fixed_seminorm_unbounded hq_cont hunb
  obtain ⟨hexp_clm, hexp_met⟩ :=
    isTwoSidedExpansive_of_exists_fixed_seminorm_unbounded hq_cont hunb
  exact ⟨T, hpos_clm, hexp_clm, fun pm htop hinv ↦ ⟨hpos_met pm htop hinv, hexp_met pm htop hinv⟩⟩

/-- **Proposition 3.4 (`ω(ℓ^p)` case)**: for every `p ∈ [1, ∞]` (`[Fact (1 ≤ p)]`, generalizing
`p ∈ [1, ∞)`), the Fréchet space `ℕ → ℓ^p(ℕ, 𝕜)` (`ω(ℓ^p)`) admits an invertible continuous linear
operator that is positively expansive and two-sided expansive. -/
theorem exists_expansive_pi_nat_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∃ T : (ℕ → ℓ^p(ℕ, 𝕜)) ≃L[𝕜] (ℕ → ℓ^p(ℕ, 𝕜)),
      Dynamics.IsPositivelyExpansiveCLM (T : (ℕ → ℓ^p(ℕ, 𝕜)) →L[𝕜] (ℕ → ℓ^p(ℕ, 𝕜))) ∧
      Dynamics.IsExpansiveCLM T ∧
      ∀ (pm : PseudoMetricSpace (ℕ → ℓ^p(ℕ, 𝕜)))
        (htop : pm.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace),
        (∀ x y z : ℕ → ℓ^p(ℕ, 𝕜), @dist _ pm.toDist (x + z) (y + z) = @dist _ pm.toDist x y) →
        @Dynamics.IsPositivelyExpansive (ℕ → ℓ^p(ℕ, 𝕜)) pm ⇑T ∧
          @Dynamics.IsTwoSidedExpansive (ℕ → ℓ^p(ℕ, 𝕜)) pm
            (cleToHomeomorph T pm.toUniformSpace.toTopologicalSpace htop) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  let S_pos : Set ℕ := {n : ℕ | 1 ≤ (Nat.unpair n).1}
  let S_zero : Set ℕ := {n : ℕ | (Nat.unpair n).1 = 0}
  have hinj_FA : S_pos.InjOn (fun n ↦ Nat.pair ((Nat.unpair n).1 - 1) (Nat.unpair n).2) := by
    intro a (ha : 1 ≤ (Nat.unpair a).1) b (hb : 1 ≤ (Nat.unpair b).1) h
    rcases Nat.pair_eq_pair.mp h with ⟨h1, h2⟩
    have hunp : Nat.unpair a = Nat.unpair b := Prod.ext (by omega) h2
    rw [← Nat.pair_unpair a, ← Nat.pair_unpair b, hunp]
  have hinj_BA : (Set.univ : Set ℕ).InjOn
      (fun n ↦ Nat.pair ((Nat.unpair n).1 + 1) (Nat.unpair n).2) := by
    intro a _ b _ h
    rcases Nat.pair_eq_pair.mp h with ⟨h1, h2⟩
    have hunp : Nat.unpair a = Nat.unpair b := Prod.ext (by omega) h2
    rw [← Nat.pair_unpair a, ← Nat.pair_unpair b, hunp]
  have hinj_IA : S_zero.InjOn (fun n ↦ (Nat.unpair n).2) := by
    intro a (ha : (Nat.unpair a).1 = 0) b (hb : (Nat.unpair b).1 = 0) (h2 : (Nat.unpair a).2 = _)
    have hunp : Nat.unpair a = Nat.unpair b := Prod.ext (ha.trans hb.symm) h2
    rw [← Nat.pair_unpair a, ← Nat.pair_unpair b, hunp]
  have hinj_QA : (Set.univ : Set ℕ).InjOn (fun k : ℕ ↦ Nat.pair 0 k) := by
    intro a _ b _ h
    exact (Nat.pair_eq_pair.mp h).2
  let FA : ℓ^p(ℕ, 𝕜) →L[𝕜] ℓ^p(ℕ, 𝕜) := LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨S_pos.indicator
          (f ∘ fun n ↦ Nat.pair ((Nat.unpair n).1 - 1) (Nat.unpair n).2),
        Memℓp.indicator_comp (lp.memℓp f) hinj_FA⟩
      map_add' := fun f g ↦ by
        ext n; simp only [lp.coeFn_add, Pi.add_apply]
        by_cases hn : n ∈ S_pos <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hn]
      map_smul' := fun c f ↦ by
        ext n; simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply]
        by_cases hn : n ∈ S_pos <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hn] }
    1 fun f ↦ by rw [one_mul]; exact lp.norm_le_of_forall_eq_indicator_comp hinj_FA fun _ ↦ rfl
  let BA : ℓ^p(ℕ, 𝕜) →L[𝕜] ℓ^p(ℕ, 𝕜) := LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨(Set.univ : Set ℕ).indicator
          (f ∘ fun n ↦ Nat.pair ((Nat.unpair n).1 + 1) (Nat.unpair n).2),
        Memℓp.indicator_comp (lp.memℓp f) hinj_BA⟩
      map_add' := fun f g ↦ by
        ext n; simp only [lp.coeFn_add, Pi.add_apply, Set.indicator_univ, Function.comp_apply]
      map_smul' := fun c f ↦ by
        ext n
        simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, Set.indicator_univ,
          Function.comp_apply] }
    1 fun f ↦ by rw [one_mul]; exact lp.norm_le_of_forall_eq_indicator_comp hinj_BA fun _ ↦ rfl
  let IA : ℓ^p(ℕ, 𝕜) →L[𝕜] ℓ^p(ℕ, 𝕜) := LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨S_zero.indicator (f ∘ fun n ↦ (Nat.unpair n).2),
        Memℓp.indicator_comp (lp.memℓp f) hinj_IA⟩
      map_add' := fun f g ↦ by
        ext n; simp only [lp.coeFn_add, Pi.add_apply]
        by_cases hn : n ∈ S_zero <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hn]
      map_smul' := fun c f ↦ by
        ext n; simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply]
        by_cases hn : n ∈ S_zero <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hn] }
    1 fun f ↦ by rw [one_mul]; exact lp.norm_le_of_forall_eq_indicator_comp hinj_IA fun _ ↦ rfl
  let QA : ℓ^p(ℕ, 𝕜) →L[𝕜] ℓ^p(ℕ, 𝕜) := LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨(Set.univ : Set ℕ).indicator (f ∘ fun k ↦ Nat.pair 0 k),
        Memℓp.indicator_comp (lp.memℓp f) hinj_QA⟩
      map_add' := fun f g ↦ by
        ext n; simp only [lp.coeFn_add, Pi.add_apply, Set.indicator_univ, Function.comp_apply]
      map_smul' := fun c f ↦ by
        ext n
        simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, Set.indicator_univ,
          Function.comp_apply] }
    1 fun f ↦ by rw [one_mul]; exact lp.norm_le_of_forall_eq_indicator_comp hinj_QA fun _ ↦ rfl
  have hFA_apply : ∀ (f : ℓ^p(ℕ, 𝕜)) (n : ℕ),
      FA f n = if 1 ≤ (Nat.unpair n).1 then f (Nat.pair ((Nat.unpair n).1 - 1) (Nat.unpair n).2)
        else 0 := fun f n ↦ by
    change S_pos.indicator (f ∘ fun m ↦ Nat.pair ((Nat.unpair m).1 - 1) (Nat.unpair m).2) n = _
    by_cases hn : 1 ≤ (Nat.unpair n).1 <;> simp [S_pos, hn]
  have hBA_apply : ∀ (f : ℓ^p(ℕ, 𝕜)) (n : ℕ),
      BA f n = f (Nat.pair ((Nat.unpair n).1 + 1) (Nat.unpair n).2) := fun f n ↦ by
    change (Set.univ : Set ℕ).indicator
      (f ∘ fun m ↦ Nat.pair ((Nat.unpair m).1 + 1) (Nat.unpair m).2) n = _
    simp
  have hIA_apply : ∀ (f : ℓ^p(ℕ, 𝕜)) (n : ℕ),
      IA f n = if (Nat.unpair n).1 = 0 then f (Nat.unpair n).2 else 0 := fun f n ↦ by
    change S_zero.indicator (f ∘ fun m ↦ (Nat.unpair m).2) n = _
    by_cases hn : (Nat.unpair n).1 = 0 <;> simp [S_zero, hn]
  have hQA_apply : ∀ (f : ℓ^p(ℕ, 𝕜)) (k : ℕ), QA f k = f (Nat.pair 0 k) := fun f k ↦ by
    change (Set.univ : Set ℕ).indicator (f ∘ fun m ↦ Nat.pair 0 m) k = _
    simp
  refine exists_expansive_pi_nat_of_blockShift FA BA IA QA ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ext f n
    simp [hBA_apply, hFA_apply]
  · ext f n
    simp [hBA_apply, hIA_apply]
  · ext f k
    simp [hQA_apply, hFA_apply]
  · ext f k
    simp [hQA_apply, hIA_apply]
  · ext f n
    simp only [add_apply, ContinuousLinearMap.comp_apply, lp.coeFn_add,
      Pi.add_apply, ContinuousLinearMap.id_apply, hFA_apply, hBA_apply, hIA_apply, hQA_apply]
    rcases h_fst : (Nat.unpair n).1 with _ | j
    · simp only [zero_lt_one, not_le_of_gt, ↓reduceIte, zero_add]
      have hp_eq : Nat.pair 0 (Nat.unpair n).2 = n := by rw [← h_fst, Nat.pair_unpair]
      rw [hp_eq]
    · simp only [Nat.le_add_left, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        add_zero, Nat.unpair_pair]
      have hp_eq : Nat.pair (j + 1 - 1 + 1) (Nat.unpair n).2 = n := by
        have hsub : j + 1 - 1 + 1 = (Nat.unpair n).1 := by omega
        rw [hsub, Nat.pair_unpair]
      rw [hp_eq]
  · intro x y
    have hdom : ∀ n : ℕ, ‖((2 : 𝕜) • FA x) n‖ ≤ ‖((2 : 𝕜) • FA x + IA y) n‖ := fun n ↦ by
      simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, hFA_apply, hIA_apply]
      rcases h1 : (Nat.unpair n).1 with _ | j
      · simp
      · simp
    have hFA_iso : ‖FA x‖ = ‖x‖ := by
      refine le_antisymm
        (lp.norm_le_of_forall_eq_indicator_comp hinj_FA fun _ ↦ rfl) ?_
      have hxb : BA (FA x) = x := by ext n; simp [hBA_apply, hFA_apply]
      calc ‖x‖ = ‖BA (FA x)‖ := congrArg norm hxb.symm
        _ ≤ ‖FA x‖ := lp.norm_le_of_forall_eq_indicator_comp hinj_BA fun _ ↦ rfl
    have hmono : ‖(2 : 𝕜) • FA x‖ ≤ ‖(2 : 𝕜) • FA x + IA y‖ :=
      lp.norm_mono hp0 hdom
    have h2norm : ‖(2 : 𝕜) • FA x‖ = (2 : ℝ) * ‖x‖ := by
      rw [norm_smul, hFA_iso]
      norm_num
    rw [h2norm] at hmono
    exact ⟨by linarith [norm_nonneg x], hmono⟩
  · intro y hy0
    rw [map_zero, smul_zero, zero_add, norm_eq_zero] at hy0
    ext k
    have hk := congrArg (fun f : ℓ^p(ℕ, 𝕜) ↦ QA f k) hy0
    simpa [hQA_apply, hIA_apply] using hk

/-- **Proposition 3.4 (`ω(c₀)` case)**: the Fréchet space `ℕ → C₀(ℕ, 𝕜)` (`ω(c₀)`) admits an
invertible continuous linear operator that is positively expansive and two-sided expansive. -/
theorem exists_expansive_pi_nat_zeroAtInfty :
    ∃ T : (ℕ → C₀(ℕ, 𝕜)) ≃L[𝕜] (ℕ → C₀(ℕ, 𝕜)),
      Dynamics.IsPositivelyExpansiveCLM (T : (ℕ → C₀(ℕ, 𝕜)) →L[𝕜] (ℕ → C₀(ℕ, 𝕜))) ∧
      Dynamics.IsExpansiveCLM T ∧
      ∀ (pm : PseudoMetricSpace (ℕ → C₀(ℕ, 𝕜)))
        (htop : pm.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace),
        (∀ x y z : ℕ → C₀(ℕ, 𝕜), @dist _ pm.toDist (x + z) (y + z) = @dist _ pm.toDist x y) →
        @Dynamics.IsPositivelyExpansive (ℕ → C₀(ℕ, 𝕜)) pm ⇑T ∧
          @Dynamics.IsTwoSidedExpansive (ℕ → C₀(ℕ, 𝕜)) pm
            (cleToHomeomorph T pm.toUniformSpace.toTopologicalSpace htop) := by
  have hFA_tend : ∀ f : C₀(ℕ, 𝕜), Tendsto
      (fun n : ℕ ↦ if 1 ≤ (Nat.unpair n).1 then
        f (Nat.pair ((Nat.unpair n).1 - 1) (Nat.unpair n).2) else 0)
      cofinite (𝓝 0) := by
    intro f
    refine NormedAddGroup.tendsto_nhds_zero.mpr fun ε hε ↦ eventually_cofinite.mpr ?_
    have hfin : {m : ℕ | ¬ ‖f m‖ < ε}.Finite :=
      eventually_cofinite.mp (NormedAddGroup.tendsto_nhds_zero.mp f.tendsto_cofinite ε hε)
    let img : ℕ → ℕ := fun m ↦ Nat.pair ((Nat.unpair m).1 + 1) (Nat.unpair m).2
    refine (hfin.image img).subset fun n hn ↦ ?_
    by_cases h1 : 1 ≤ (Nat.unpair n).1
    · have hn' : ¬ ‖f (Nat.pair ((Nat.unpair n).1 - 1) (Nat.unpair n).2)‖ < ε := by
        simpa [h1] using hn
      refine ⟨Nat.pair ((Nat.unpair n).1 - 1) (Nat.unpair n).2, hn', ?_⟩
      dsimp only [img]
      rw [Nat.unpair_pair]
      have hadd : (Nat.unpair n).1 - 1 + 1 = (Nat.unpair n).1 := by omega
      rw [hadd, Nat.pair_unpair]
    · exfalso
      apply hn
      simp [h1, hε]
  have hBA_inj : Function.Injective
      (fun n : ℕ ↦ Nat.pair ((Nat.unpair n).1 + 1) (Nat.unpair n).2) := by
    intro a b h
    rcases Nat.pair_eq_pair.mp h with ⟨h1, h2⟩
    have hunp : Nat.unpair a = Nat.unpair b := Prod.ext (by omega) h2
    rw [← Nat.pair_unpair a, ← Nat.pair_unpair b, hunp]
  have hIA_tend : ∀ f : C₀(ℕ, 𝕜), Tendsto
      (fun n : ℕ ↦ if (Nat.unpair n).1 = 0 then f (Nat.unpair n).2 else 0)
      cofinite (𝓝 0) := by
    intro f
    refine NormedAddGroup.tendsto_nhds_zero.mpr fun ε hε ↦ eventually_cofinite.mpr ?_
    have hfin : {k : ℕ | ¬ ‖f k‖ < ε}.Finite :=
      eventually_cofinite.mp (NormedAddGroup.tendsto_nhds_zero.mp f.tendsto_cofinite ε hε)
    refine (hfin.image fun k ↦ Nat.pair 0 k).subset fun n hn ↦ ?_
    by_cases h0 : (Nat.unpair n).1 = 0
    · have hn' : ¬ ‖f (Nat.unpair n).2‖ < ε := by
        simpa [h0] using hn
      refine ⟨(Nat.unpair n).2, hn', ?_⟩
      nth_rw 2 [← Nat.pair_unpair n]
      rw [h0]
    · exfalso
      apply hn
      simp [h0, hε]
  have hQA_inj : Function.Injective (fun k : ℕ ↦ Nat.pair 0 k) :=
    fun _ _ h ↦ (Nat.pair_eq_pair.mp h).2
  let FA : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜) := LinearMap.mkContinuous
    { toFun := fun f ↦ ZeroAtInftyContinuousMap.mkOfDiscrete _ (hFA_tend f)
      map_add' := fun f g ↦ by
        ext n
        simp only [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, FunLike.coe_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c f ↦ by
        ext n
        simp only [RingHom.id_apply, ZeroAtInftyContinuousMap.coe_mkOfDiscrete,
          FunLike.coe_smul, Pi.smul_apply]
        split_ifs <;> simp }
    1 fun f ↦ by
      rw [one_mul]
      refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).2 fun n ↦ ?_
      change ‖ZeroAtInftyContinuousMap.mkOfDiscrete _ (hFA_tend f) n‖ ≤ ‖f‖
      rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
      split_ifs
      · exact ZeroAtInftyContinuousMap.norm_coe_le_norm f _
      · simp
  let BA : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜) := LinearMap.mkContinuous
    { toFun := fun f ↦ ZeroAtInftyContinuousMap.mkOfDiscrete
        (fun n ↦ f (Nat.pair ((Nat.unpair n).1 + 1) (Nat.unpair n).2))
        (f.tendsto_cofinite.comp hBA_inj.tendsto_cofinite)
      map_add' := fun _ _ ↦ by ext n; simp
      map_smul' := fun _ _ ↦ by ext n; simp }
    1 fun f ↦ by
      rw [one_mul]
      refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).2 fun n ↦ ?_
      change ‖ZeroAtInftyContinuousMap.mkOfDiscrete _ _ n‖ ≤ ‖f‖
      rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
      exact ZeroAtInftyContinuousMap.norm_coe_le_norm f _
  let IA : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜) := LinearMap.mkContinuous
    { toFun := fun f ↦ ZeroAtInftyContinuousMap.mkOfDiscrete _ (hIA_tend f)
      map_add' := fun f g ↦ by
        ext n
        simp only [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, FunLike.coe_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c f ↦ by
        ext n
        simp only [RingHom.id_apply, ZeroAtInftyContinuousMap.coe_mkOfDiscrete,
          FunLike.coe_smul, Pi.smul_apply]
        split_ifs <;> simp }
    1 fun f ↦ by
      rw [one_mul]
      refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).2 fun n ↦ ?_
      change ‖ZeroAtInftyContinuousMap.mkOfDiscrete _ (hIA_tend f) n‖ ≤ ‖f‖
      rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
      split_ifs
      · exact ZeroAtInftyContinuousMap.norm_coe_le_norm f _
      · simp
  let QA : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜) := LinearMap.mkContinuous
    { toFun := fun f ↦ ZeroAtInftyContinuousMap.mkOfDiscrete (fun k ↦ f (Nat.pair 0 k))
        (f.tendsto_cofinite.comp hQA_inj.tendsto_cofinite)
      map_add' := fun _ _ ↦ by ext n; simp
      map_smul' := fun _ _ ↦ by ext n; simp }
    1 fun f ↦ by
      rw [one_mul]
      refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).2 fun k ↦ ?_
      change ‖ZeroAtInftyContinuousMap.mkOfDiscrete _ _ k‖ ≤ ‖f‖
      rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
      exact ZeroAtInftyContinuousMap.norm_coe_le_norm f _
  have hFA_apply : ∀ (f : C₀(ℕ, 𝕜)) (n : ℕ),
      FA f n = if 1 ≤ (Nat.unpair n).1 then f (Nat.pair ((Nat.unpair n).1 - 1) (Nat.unpair n).2)
        else 0 := fun f n ↦ by
    change ZeroAtInftyContinuousMap.mkOfDiscrete _ (hFA_tend f) n = _
    rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
  have hBA_apply : ∀ (f : C₀(ℕ, 𝕜)) (n : ℕ),
      BA f n = f (Nat.pair ((Nat.unpair n).1 + 1) (Nat.unpair n).2) := fun f n ↦ by
    change ZeroAtInftyContinuousMap.mkOfDiscrete _ _ n = _
    rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
  have hIA_apply : ∀ (f : C₀(ℕ, 𝕜)) (n : ℕ),
      IA f n = if (Nat.unpair n).1 = 0 then f (Nat.unpair n).2 else 0 := fun f n ↦ by
    change ZeroAtInftyContinuousMap.mkOfDiscrete _ (hIA_tend f) n = _
    rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
  have hQA_apply : ∀ (f : C₀(ℕ, 𝕜)) (k : ℕ), QA f k = f (Nat.pair 0 k) := fun f k ↦ by
    change ZeroAtInftyContinuousMap.mkOfDiscrete _ _ k = _
    rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
  refine exists_expansive_pi_nat_of_blockShift FA BA IA QA ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ext f n; simp [hBA_apply, hFA_apply]
  · ext f n; simp [hBA_apply, hIA_apply]
  · ext f k; simp [hQA_apply, hFA_apply]
  · ext f k; simp [hQA_apply, hIA_apply]
  · ext f n
    change FA (BA f) n + IA (QA f) n = f n
    simp only [hFA_apply, hBA_apply, hIA_apply, hQA_apply]
    rcases h_fst : (Nat.unpair n).1 with _ | j
    · simp only [zero_lt_one, not_le_of_gt, ↓reduceIte, zero_add]
      have hp_eq : Nat.pair 0 (Nat.unpair n).2 = n := by rw [← h_fst, Nat.pair_unpair]
      rw [hp_eq]
    · simp only [Nat.le_add_left, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        add_zero, Nat.unpair_pair]
      have hp_eq : Nat.pair (j + 1 - 1 + 1) (Nat.unpair n).2 = n := by
        have hsub : j + 1 - 1 + 1 = (Nat.unpair n).1 := by omega
        rw [hsub, Nat.pair_unpair]
      rw [hp_eq]
  · intro x y
    have h2le : (2 : ℝ) * ‖x‖ ≤ ‖(2 : 𝕜) • FA x + IA y‖ := by
      obtain ⟨m, hm⟩ := ZeroAtInftyContinuousMap.exists_norm_coe_eq_norm x
      let n : ℕ := Nat.pair ((Nat.unpair m).1 + 1) (Nat.unpair m).2
      have hval : ((2 : 𝕜) • FA x + IA y) n = (2 : 𝕜) • x m := by
        change (2 : 𝕜) • FA x n + IA y n = (2 : 𝕜) • x m
        simp [n, hFA_apply, hIA_apply, Nat.pair_unpair]
      have hle := ZeroAtInftyContinuousMap.norm_coe_le_norm ((2 : 𝕜) • FA x + IA y) n
      rw [hval, norm_smul, hm] at hle
      norm_num at hle
      exact hle
    exact ⟨by linarith [norm_nonneg x], h2le⟩
  · intro y hy0
    rw [map_zero, smul_zero, zero_add, norm_eq_zero] at hy0
    ext k
    have hk := congrArg (fun f : C₀(ℕ, 𝕜) ↦ QA f k) hy0
    simpa [hQA_apply, hIA_apply] using hk

end Proposition34

section FiniteDimensionalSharpnessAndNonvacuity

/-- When `X` is a finite-dimensional Hausdorff topological vector space over a complete
nontrivially normed field `𝕜`, the direct sum `X × (ℕ → 𝕜)` (`X ⊕ ω`) is topologically linearly
isomorphic to `ω = ℕ → 𝕜` (Section 3, concluding remark after Problem 3.5). -/
noncomputable def prodPiNatEquivOfFiniteDimensional
    {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [T2Space X] [FiniteDimensional 𝕜 X] :
    (X × (ℕ → 𝕜)) ≃L[𝕜] (ℕ → 𝕜) := by
  let d : ℕ := Module.finrank 𝕜 X
  let eFin : X ≃L[𝕜] (Fin d → 𝕜) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun 𝕜 (n := d)).symm
  let eProd : (X × (ℕ → 𝕜)) ≃L[𝕜] ((Fin d → 𝕜) × (ℕ → 𝕜)) :=
    { toLinearEquiv := eFin.toLinearEquiv.prodCongr (LinearEquiv.refl 𝕜 (ℕ → 𝕜))
      continuous_toFun := (eFin.continuous.comp continuous_fst).prodMk continuous_snd
      continuous_invFun := (eFin.symm.continuous.comp continuous_fst).prodMk continuous_snd }
  let eShift : ((Fin d → 𝕜) × (ℕ → 𝕜)) ≃L[𝕜] (ℕ → 𝕜) :=
    { toFun := fun p j ↦ if h : j < d then p.1 ⟨j, h⟩ else p.2 (j - d)
      invFun := fun w ↦ (fun i ↦ w i.1, fun k ↦ w (k + d))
      left_inv := fun ⟨f, g⟩ ↦ Prod.ext
        (funext fun ⟨i, hi⟩ ↦ by simp [hi])
        (funext fun k ↦ by
          have hnot : ¬ (k + d < d) := by omega
          have hsub : k + d - d = k := by omega
          simp [hnot, hsub])
      right_inv := fun w ↦ funext fun j ↦ by
        by_cases hj : j < d
        · simp [hj]
        · have hadd : j - d + d = j := by omega
          simp [hj, hadd]
      map_add' := fun p q ↦ funext fun j ↦ by
        by_cases hj : j < d <;> simp [hj]
      map_smul' := fun c p ↦ funext fun j ↦ by
        by_cases hj : j < d <;> simp [hj]
      continuous_toFun := continuous_pi fun j ↦ by
        by_cases hj : j < d
        · simp only [hj, ↓reduceDIte]
          exact (continuous_apply (⟨j, hj⟩ : Fin d)).comp continuous_fst
        · simp only [hj, ↓reduceDIte]
          exact (continuous_apply (j - d)).comp continuous_snd
      continuous_invFun := continuous_prodMk.mpr
        ⟨continuous_pi fun i ↦ continuous_apply i.1,
         continuous_pi fun k ↦ continuous_apply (k + d)⟩ }
  exact eProd.trans eShift

/-- **Concluding sharpness remark (Section 3, positive expansivity)**: if `X` is finite-dimensional,
then `X × (ℕ → 𝕜)` admits no metrically positively expansive continuous linear operator with
respect to any pseudometric inducing the product topology. -/
theorem not_isPositivelyExpansive_prod_pi_nat_of_finiteDimensional
    {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [T2Space X] [FiniteDimensional 𝕜 X]
    (T : (X × (ℕ → 𝕜)) →L[𝕜] (X × (ℕ → 𝕜)))
    (pm : PseudoMetricSpace (X × (ℕ → 𝕜)))
    (htop : pm.toUniformSpace.toTopologicalSpace = instTopologicalSpaceProd) :
    ¬ @Dynamics.IsPositivelyExpansive (X × (ℕ → 𝕜)) pm ⇑T := by
  intro ⟨c, hexp⟩
  let e : (X × (ℕ → 𝕜)) ≃L[𝕜] (ℕ → 𝕜) := prodPiNatEquivOfFiniteDimensional
  let pm_omega : PseudoMetricSpace (ℕ → 𝕜) := pm.induced e.symm
  have htop_omega : pm_omega.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace := by
    change TopologicalSpace.induced e.symm pm.toUniformSpace.toTopologicalSpace =
      Pi.topologicalSpace
    rw [htop]
    exact e.toHomeomorph.symm.isInducing.eq_induced.symm
  let S : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜) :=
    (e : (X × (ℕ → 𝕜)) →L[𝕜] (ℕ → 𝕜)).comp (T.comp (e.symm : (ℕ → 𝕜) →L[𝕜] (X × (ℕ → 𝕜))))
  have hiter : ∀ (n : ℕ) (w : ℕ → 𝕜), e.symm ((⇑S)^[n] w) = (⇑T)^[n] (e.symm w) := by
    intro n
    induction n with
    | zero => intro w; rfl
    | succ n ih =>
      intro w
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change e.symm (e (T (e.symm ((⇑S)^[n] w)))) = T ((⇑T)^[n] (e.symm w))
      rw [e.symm_apply_apply, ih w]
  refine not_isPositivelyExpansive_pi_nat S pm_omega htop_omega ⟨c, ?_⟩
  obtain ⟨hc, hsep⟩ := Dynamics.isPositivelyExpansiveWith_iff_exists_gt.mp hexp
  refine (@Dynamics.isPositivelyExpansiveWith_iff_exists_gt (ℕ → 𝕜) pm_omega c ⇑S).mpr
    ⟨hc, fun w₁ w₂ hw ↦ ?_⟩
  obtain ⟨n, hn⟩ := hsep (e.symm.injective.ne hw)
  refine ⟨n, ?_⟩
  change @dist (X × (ℕ → 𝕜)) pm.toDist (e.symm ((⇑S)^[n] w₁)) (e.symm ((⇑S)^[n] w₂)) > c
  rwa [hiter n w₁, hiter n w₂]

/-- **Concluding sharpness remark (Section 3, two-sided expansivity)**: if `X` is
finite-dimensional, then `X × (ℕ → 𝕜)` admits no metrically two-sided expansive continuous linear
automorphism with respect to any pseudometric inducing the product topology. -/
theorem not_isTwoSidedExpansive_prod_pi_nat_of_finiteDimensional
    {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [T2Space X] [FiniteDimensional 𝕜 X]
    (T : (X × (ℕ → 𝕜)) ≃L[𝕜] (X × (ℕ → 𝕜)))
    (pm : PseudoMetricSpace (X × (ℕ → 𝕜)))
    (htop : pm.toUniformSpace.toTopologicalSpace = instTopologicalSpaceProd) :
    ¬ @Dynamics.IsTwoSidedExpansive (X × (ℕ → 𝕜)) pm
      (cleToHomeomorph T pm.toUniformSpace.toTopologicalSpace htop) := by
  intro ⟨c, hexp⟩
  let e : (X × (ℕ → 𝕜)) ≃L[𝕜] (ℕ → 𝕜) := prodPiNatEquivOfFiniteDimensional
  let pm_omega : PseudoMetricSpace (ℕ → 𝕜) := pm.induced e.symm
  have htop_omega : pm_omega.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace := by
    change TopologicalSpace.induced e.symm pm.toUniformSpace.toTopologicalSpace =
      Pi.topologicalSpace
    rw [htop]
    exact e.toHomeomorph.symm.isInducing.eq_induced.symm
  let S : (ℕ → 𝕜) ≃L[𝕜] (ℕ → 𝕜) := e.symm.trans (T.trans e)
  have hzpow : ∀ (n : ℤ) (w : ℕ → 𝕜), e.symm ((S ^ n) w) = (T ^ n) (e.symm w) := by
    intro n w
    induction n using Int.induction_on generalizing w with
    | zero => rfl
    | succ k ih =>
      rw [zpow_add, zpow_one, zpow_add, zpow_one]
      change e.symm ((S ^ (k : ℤ)) (S w)) = (T ^ (k : ℤ)) (T (e.symm w))
      rw [ih (S w)]
      have hSw : e.symm (S w) = T (e.symm w) := e.symm_apply_apply _
      rw [hSw]
    | pred k ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, zpow_add, zpow_neg_one]
      change e.symm ((S ^ (-(k : ℤ))) (S.symm w)) = (T ^ (-(k : ℤ))) (T.symm (e.symm w))
      rw [ih (S.symm w)]
      have hSinvw : e.symm (S.symm w) = T.symm (e.symm w) := by
        change e.symm (e (T.symm (e.symm w))) = T.symm (e.symm w)
        exact e.symm_apply_apply _
      rw [hSinvw]
  refine not_isTwoSidedExpansive_pi_nat S pm_omega htop_omega ⟨c, ?_⟩
  obtain ⟨hc, hsep⟩ := Dynamics.isTwoSidedExpansiveWith_iff_exists_gt.mp hexp
  refine (@Dynamics.isTwoSidedExpansiveWith_iff_exists_gt (ℕ → 𝕜) pm_omega c
    (cleToHomeomorph S pm_omega.toUniformSpace.toTopologicalSpace htop_omega)).mpr
    ⟨hc, fun w₁ w₂ hw ↦ ?_⟩
  obtain ⟨n, hn⟩ := hsep (e.symm.injective.ne hw)
  refine ⟨n, ?_⟩
  change @dist (X × (ℕ → 𝕜)) pm.toDist
    (e.symm (((cleToHomeomorph S pm_omega.toUniformSpace.toTopologicalSpace htop_omega) ^ n) w₁))
    (e.symm (((cleToHomeomorph S pm_omega.toUniformSpace.toTopologicalSpace htop_omega) ^ n) w₂))
    > c
  rw [cleToHomeomorph_zpow_apply (t' := pm_omega.toUniformSpace.toTopologicalSpace) S htop_omega,
    cleToHomeomorph_zpow_apply (t' := pm_omega.toUniformSpace.toTopologicalSpace) S htop_omega,
    hzpow n w₁, hzpow n w₂,
    ← cleToHomeomorph_zpow_apply (t' := pm.toUniformSpace.toTopologicalSpace) T htop,
    ← cleToHomeomorph_zpow_apply (t' := pm.toUniformSpace.toTopologicalSpace) T htop]
  exact hn

/-- Concrete non-vacuity check on `ℓ^2(ℕ, ℝ) × (ℕ → ℝ)`: `ℓ^2(ℕ, ℝ) × (ℕ → ℝ)` has no continuous
norm yet admits an invertible positively and two-sided expansive operator with respect to an
explicit translation-invariant product metric inducing its Fréchet topology. -/
theorem nonvacuity_lp_two_prod_omega :
    (¬ ∃ q : Seminorm ℝ (ℓ^2(ℕ, ℝ) × (ℕ → ℝ)),
      Continuous q ∧ ∀ z, q z = 0 → z = 0) ∧
    ∃ (ms : MetricSpace (ℓ^2(ℕ, ℝ) × (ℕ → ℝ)))
      (htop : ms.toUniformSpace.toTopologicalSpace = instTopologicalSpaceProd)
      (T : (ℓ^2(ℕ, ℝ) × (ℕ → ℝ)) ≃L[ℝ] (ℓ^2(ℕ, ℝ) × (ℕ → ℝ))),
      @Dynamics.IsPositivelyExpansive (ℓ^2(ℕ, ℝ) × (ℕ → ℝ)) ms.toPseudoMetricSpace ⇑T ∧
      @Dynamics.IsTwoSidedExpansive (ℓ^2(ℕ, ℝ) × (ℕ → ℝ)) ms.toPseudoMetricSpace
        (cleToHomeomorph T ms.toUniformSpace.toTopologicalSpace htop) := by
  refine ⟨not_exists_continuous_norm_prod_pi_nat ℝ ℓ^2(ℕ, ℝ), ?_⟩
  let pProd : SeminormFamily ℝ (ℓ^2(ℕ, ℝ) × (ℕ → ℝ)) ℕ := fun k ↦
    ((normSeminorm ℝ ℓ^2(ℕ, ℝ)).comp (LinearMap.fst ℝ ℓ^2(ℕ, ℝ) (ℕ → ℝ))) ⊔
      ((omegaSeminorm ℝ k).comp (LinearMap.snd ℝ ℓ^2(ℕ, ℝ) (ℕ → ℝ)))
  have hpProd : WithSeminorms pProd := by
    refine (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).mpr ?_
    have h1_nhds : 𝓝 (0 : ℓ^2(ℕ, ℝ)) = (𝓝 (0 : ℝ)).comap (normSeminorm ℝ ℓ^2(ℕ, ℝ)) :=
      ((SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).mp
        (norm_withSeminorms ℝ ℓ^2(ℕ, ℝ))).trans iInf_const
    have h2_nhds : 𝓝 (0 : ℕ → ℝ) = ⨅ k : ℕ, (𝓝 (0 : ℝ)).comap (omegaSeminorm ℝ k) :=
      (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).mp (withSeminorms_omegaSeminorm ℝ)
    rw [nhds_prod_eq, Filter.prod_eq_inf, Prod.fst_zero, Prod.snd_zero, h1_nhds, h2_nhds,
      Filter.comap_comap, Filter.comap_iInf]
    refine le_antisymm (le_iInf fun k ↦ ?_) (le_inf ?_ (le_iInf fun k ↦ ?_))
    · refine Filter.le_def.mpr fun U hU ↦ ?_
      rw [Filter.mem_comap] at hU
      obtain ⟨V, hV, hVU⟩ := hU
      rcases Metric.mem_nhds_iff.mp hV with ⟨ε, hε, hball⟩
      have ha : {z : ℓ^2(ℕ, ℝ) × (ℕ → ℝ) | ‖z.1‖ < ε} ∈
          (𝓝 (0 : ℝ)).comap ((normSeminorm ℝ ℓ^2(ℕ, ℝ)) ∘ Prod.fst) :=
        Filter.mem_comap.mpr ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun z hz ↦ by
          simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hz⟩
      have hb : {z : ℓ^2(ℕ, ℝ) × (ℕ → ℝ) | omegaSeminorm ℝ k z.2 < ε} ∈
          ⨅ i : ℕ, ((𝓝 (0 : ℝ)).comap (omegaSeminorm ℝ i)).comap Prod.snd := by
        refine Filter.mem_iInf_of_mem k ?_
        rw [Filter.comap_comap]
        exact Filter.mem_comap.mpr ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun z hz ↦ by
          simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (apply_nonneg _ _)] using hz⟩
      refine Filter.mem_of_superset (Filter.inter_mem_inf ha hb) fun z ⟨hz1, hz2⟩ ↦ hVU (hball ?_)
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg _ _)]
      exact max_lt hz1 hz2
    · refine le_trans (iInf_le _ 0) (Filter.le_def.mpr fun U hU ↦ ?_)
      rw [Filter.mem_comap] at hU ⊢
      obtain ⟨V, hV, hVU⟩ := hU
      rcases Metric.mem_nhds_iff.mp hV with ⟨ε, hε, hball⟩
      refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun z hz ↦ hVU (hball ?_)⟩
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_nonneg (apply_nonneg _ _)] at hz
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, Function.comp_apply,
        abs_of_nonneg (apply_nonneg _ _)]
      exact lt_of_le_of_lt (le_max_left _ _) hz
    · rw [Filter.comap_comap]
      refine le_trans (iInf_le _ k) (Filter.le_def.mpr fun U hU ↦ ?_)
      rw [Filter.mem_comap] at hU ⊢
      obtain ⟨V, hV, hVU⟩ := hU
      rcases Metric.mem_nhds_iff.mp hV with ⟨ε, hε, hball⟩
      refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun z hz ↦ hVU (hball ?_)⟩
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_nonneg (apply_nonneg _ _)] at hz
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, Function.comp_apply,
        abs_of_nonneg (apply_nonneg _ _)]
      exact lt_of_le_of_lt (le_max_right _ _) hz
  let ms : MetricSpace (ℓ^2(ℕ, ℝ) × (ℕ → ℝ)) := frechetMetricSpace hpProd
  have htop : ms.toUniformSpace.toTopologicalSpace = instTopologicalSpaceProd :=
    frechetMetricSpace_toTopologicalSpace hpProd
  obtain ⟨T, _, _, hmet⟩ := exists_expansive_lp_prod_pi_nat (𝕜 := ℝ) (p := 2) ENNReal.ofNat_ne_top
  exact ⟨ms, htop, T, hmet ms.toPseudoMetricSpace htop (frechetDist_add_right pProd)⟩

/-- Concrete non-vacuity check on `ℕ → ℓ^2(ℕ, ℝ)`: `ω(ℓ^2(ℕ, ℝ))` has no continuous norm yet admits
an invertible positively and two-sided expansive operator with respect to its canonical Fréchet
metric. -/
theorem nonvacuity_pi_nat_lp_two :
    (¬ ∃ q : Seminorm ℝ (ℕ → ℓ^2(ℕ, ℝ)), Continuous q ∧ ∀ z, q z = 0 → z = 0) ∧
    ∃ (ms : MetricSpace (ℕ → ℓ^2(ℕ, ℝ)))
      (htop : ms.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace)
      (T : (ℕ → ℓ^2(ℕ, ℝ)) ≃L[ℝ] (ℕ → ℓ^2(ℕ, ℝ))),
      @Dynamics.IsPositivelyExpansive (ℕ → ℓ^2(ℕ, ℝ)) ms.toPseudoMetricSpace ⇑T ∧
      @Dynamics.IsTwoSidedExpansive (ℕ → ℓ^2(ℕ, ℝ)) ms.toPseudoMetricSpace
        (cleToHomeomorph T ms.toUniformSpace.toTopologicalSpace htop) := by
  have : Nontrivial ℓ^2(ℕ, ℝ) :=
    (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := 2) ENNReal.ofNat_ne_top).nontrivial_of_nonempty
  refine ⟨not_exists_continuous_norm_pi_nat ℝ ℓ^2(ℕ, ℝ), ?_⟩
  let ms : MetricSpace (ℕ → ℓ^2(ℕ, ℝ)) :=
    frechetMetricSpace (withSeminorms_omegaBanachSeminorm ℝ ℓ^2(ℕ, ℝ))
  have htop : ms.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace :=
    frechetMetricSpace_toTopologicalSpace (withSeminorms_omegaBanachSeminorm ℝ ℓ^2(ℕ, ℝ))
  obtain ⟨T, _, _, hmet⟩ := exists_expansive_pi_nat_lp (𝕜 := ℝ) (p := 2)
  exact ⟨ms, htop, T,
    hmet ms.toPseudoMetricSpace htop (frechetDist_add_right (omegaBanachSeminorm ℝ ℓ^2(ℕ, ℝ)))⟩

end FiniteDimensionalSharpnessAndNonvacuity

end Papers.arxiv_2610_19954
