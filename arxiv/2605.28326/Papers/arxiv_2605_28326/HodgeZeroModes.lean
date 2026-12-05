module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoshi Kanno, Rei Nishimura, Hiroshi
   Yamauchi, Yoshi-aki Shimada, "Gauge Geometry of Hodge Zero-Mode Transport in
   Parameter-Dependent Topological Data Analysis", arXiv:2605.28326v1,
   https://arxiv.org/abs/2605.28326. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.Hodge
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Analysis.InnerProductSpace.HodgeLaplacian

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Hodge Zero-Mode Spaces and Smooth Hodge-Type Operators

Formalization of arXiv:2605.28326v1 (§3.1 and §3.2) by Kanno, Nishimura, Yamauchi, and Shimada,
*Gauge Geometry of Hodge Zero-Mode Transport in Parameter-Dependent Topological Data Analysis*,
proved under standard Lean axioms: parameter-dependent filtrations, ambient chain space `H_q`,
natural and extended Hodge Laplacians, zero-mode spaces and Proposition 1, smooth activation
weights and smooth Hodge-type operators `Δ_q^ε`, Proposition 2 (self-adjointness, positive
semidefiniteness, and sharp `C^r` regularity), the face-monotone Case-1 counterexample for `C^1`
cutoffs taking the value `0`, and the real-to-complex Hilbert-space complexification bridge to
Sections 3.2–3.5.
-/

public section

open scoped InnerProductSpace
open AbstractSimplicialComplex (RealizationCell)

universe u v

namespace Papers.arxiv_2605_28326

/-! ### 1. Parameter-dependent filtrations, ambient chain space, and Proposition 1 -/

section AmbientAndExtendedHodge

/-- Parameter-dependent simplicial filtration on vertex set `V` over `(d, λ) ∈ A × Λ`. -/
structure ParameterDependentFiltration (V : Type u) (A : Set ℝ) (Λ : Type v) where
  /-- Simplicial complex `K(d, λ)` at filtration parameter `d` and external parameter `λ`. -/
  complex : A → Λ → AbstractSimplicialComplex V
  /-- Monotonicity in the filtration parameter for each fixed `λ ∈ Λ`. -/
  mono : ∀ (l : Λ) {a b : A}, (a : ℝ) ≤ (b : ℝ) → complex a l ≤ complex b l

/-- The ambient `q`-chain Hilbert space `H_q = C_q(K_max)` on the maximal complex `⊤`. -/
abbrev ambientChainSpace (V : Type u) (q : ℕ) : Type u :=
  (⊤ : AbstractSimplicialComplex V).HilbertChain q

variable {V : Type u} (K : AbstractSimplicialComplex V) (q : ℕ)

/-- Inclusion of `q`-cells of `K` into the `q`-cells of the maximal complex `⊤`. -/
def cellInclusion : K.RealizationCell q → (⊤ : AbstractSimplicialComplex V).RealizationCell q :=
  fun c ↦ ⟨⟨c.1.1, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
    (Finset.card_pos.mp (by rw [c.2]; exact Nat.succ_pos q))⟩, c.2⟩

/-- Definitional formula for `cellInclusion`. -/
theorem cellInclusion_def :
    cellInclusion K q = fun c ↦
      ⟨⟨c.1.1, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
        (Finset.card_pos.mp (by rw [c.2]; exact Nat.succ_pos q))⟩, c.2⟩ := by rfl

/-- The underlying vertex set of `cellInclusion K q c` equals that of `c`. -/
@[simp, grind =]
theorem cellInclusion_val (c : K.RealizationCell q) : (cellInclusion K q c).1.1 = c.1.1 := by rfl

/-- The cell inclusion `cellInclusion K q` is injective. -/
theorem cellInclusion_injective : Function.Injective (cellInclusion K q) := fun _ _ h ↦
  RealizationCell.ext (congrArg (fun x ↦ x.1.1) h)

section FiniteVertex

variable [Finite V]

private noncomputable def extendChainFun (x : K.HilbertChain q)
    (d : (⊤ : AbstractSimplicialComplex V).RealizationCell q) : ℝ := by
  classical
  exact if hd : d.1.1 ∈ K then x ⟨⟨d.1.1, hd⟩, d.2⟩ else 0

/-- Isometric extension-by-zero embedding `C_q(K) ↪ H_q`. -/
noncomputable def chainInclusion : K.HilbertChain q →ₗᵢ[ℝ] ambientChainSpace V q where
  toLinearMap :=
    { toFun := fun x ↦ ⟨extendChainFun K q x, Memℓp.all _⟩
      map_add' := fun x y ↦ by
        classical
        ext d; change extendChainFun K q (x + y) d = extendChainFun K q x d + extendChainFun K q y d
        simp only [extendChainFun]; split_ifs <;> simp
      map_smul' := fun r x ↦ by
        classical
        ext d; change extendChainFun K q (r • x) d = r * extendChainFun K q x d
        simp only [extendChainFun]; split_ifs <;> simp }
  norm_map' x := by
    classical
    let y : ambientChainSpace V q := ⟨extendChainFun K q x, Memℓp.all _⟩
    change ‖y‖ = ‖x‖
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      let _ := Fintype.ofFinite ((⊤ : AbstractSimplicialComplex V).RealizationCell q)
      let _ := Fintype.ofFinite (K.RealizationCell q)
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, lp.inner_eq_tsum,
        lp.inner_eq_tsum, tsum_fintype, tsum_fintype,
        ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (cellInclusion K q)))]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ cellInclusion_injective K q h)]
        exact Finset.sum_congr rfl fun c _ ↦ by simp [y, extendChainFun, c.1.2]
      · intro d _ hd
        have hnot : d.1.1 ∉ K := fun hm ↦ hd <| Finset.mem_image.mpr
          ⟨⟨⟨d.1.1, hm⟩, d.2⟩, Finset.mem_univ _, RealizationCell.ext rfl⟩
        simp [y, extendChainFun, hnot]
    nlinarith [norm_nonneg y, norm_nonneg x]

/-- Evaluating `chainInclusion K q x` at `cellInclusion K q c` recovers `x c`. -/
@[simp, grind =]
theorem chainInclusion_apply_cellInclusion (x : K.HilbertChain q) (c : K.RealizationCell q) :
    chainInclusion K q x (cellInclusion K q c) = x c := by
  classical
  change extendChainFun K q x (cellInclusion K q c) = x c; simp [extendChainFun, c.1.2]

/-- Evaluating `chainInclusion K q x` at a cell outside `K` gives `0`. -/
theorem chainInclusion_apply_of_notMem (x : K.HilbertChain q)
    {d : (⊤ : AbstractSimplicialComplex V).RealizationCell q} (hd : d.1.1 ∉ K) :
    chainInclusion K q x d = 0 := by
  classical
  change extendChainFun K q x d = 0; simp [extendChainFun, hd]

/-- The chain subspace `C_q(K) ⊂ H_q` realized as the range of `chainInclusion K q`. -/
noncomputable def subcomplexChainSubspace : Submodule ℝ (ambientChainSpace V q) :=
  LinearMap.range (chainInclusion K q).toLinearMap

/-- Definitional formula for `subcomplexChainSubspace`. -/
theorem subcomplexChainSubspace_def :
    subcomplexChainSubspace K q = LinearMap.range (chainInclusion K q).toLinearMap := by rfl

/-- Membership characterization for `subcomplexChainSubspace`. -/
@[simp, grind =]
theorem mem_subcomplexChainSubspace_iff {y : ambientChainSpace V q} :
    y ∈ subcomplexChainSubspace K q ↔ ∃ x : K.HilbertChain q, chainInclusion K q x = y := by
  rw [subcomplexChainSubspace_def]; rfl

private lemma adjoint_chainInclusion_apply_chainInclusion (x : K.HilbertChain q) :
    (chainInclusion K q).toContinuousLinearMap.adjoint (chainInclusion K q x) = x :=
  ext_inner_right ℝ fun z ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left]; exact (chainInclusion K q).inner_map_map x z

private lemma adjoint_chainInclusion_apply_mem_orthogonal {y : ambientChainSpace V q}
    (hy : y ∈ (subcomplexChainSubspace K q)ᗮ) :
    (chainInclusion K q).toContinuousLinearMap.adjoint y = 0 :=
  ext_inner_right ℝ fun z ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
    exact (Submodule.mem_orthogonal' _ _).mp hy (chainInclusion K q z) ⟨z, rfl⟩

section OrderedFinite

variable [LinearOrder V]

/-- The natural combinatorial Hodge Laplacian `Δ_q^{Hodge, nat}(K)` with unit weights. -/
noncomputable def naturalHodgeLaplacian : K.HilbertChain q →L[ℝ] K.HilbertChain q :=
  K.hodgeLaplacian K.isPositiveSimplicialWeight_unitSimplicialWeight q

/-- Definitional formula for `naturalHodgeLaplacian`. -/
theorem naturalHodgeLaplacian_def :
    naturalHodgeLaplacian K q =
      K.hodgeLaplacian K.isPositiveSimplicialWeight_unitSimplicialWeight q := by rfl

/-- The extended Hodge Laplacian `Δ_q^{Hodge}(K) = Δ_q^{Hodge, nat}(K) ⊕ I` on `H_q`. -/
noncomputable def extendedHodgeLaplacian : ambientChainSpace V q →L[ℝ] ambientChainSpace V q :=
  (chainInclusion K q).toContinuousLinearMap ∘L naturalHodgeLaplacian K q ∘L
    (chainInclusion K q).toContinuousLinearMap.adjoint +
    (subcomplexChainSubspace K q)ᗮ.starProjection

/-- Definitional formula for `extendedHodgeLaplacian`. -/
theorem extendedHodgeLaplacian_def :
    extendedHodgeLaplacian K q =
      (chainInclusion K q).toContinuousLinearMap ∘L naturalHodgeLaplacian K q ∘L
        (chainInclusion K q).toContinuousLinearMap.adjoint +
        (subcomplexChainSubspace K q)ᗮ.starProjection := by rfl

/-- On `C_q(K)`, `extendedHodgeLaplacian` agrees with `naturalHodgeLaplacian`. -/
@[simp, grind =]
theorem extendedHodgeLaplacian_apply_chainInclusion (x : K.HilbertChain q) :
    extendedHodgeLaplacian K q (chainInclusion K q x) =
      chainInclusion K q (naturalHodgeLaplacian K q x) := by
  rw [extendedHodgeLaplacian_def]; simp only [add_apply, ContinuousLinearMap.comp_apply]
  have hproj : (subcomplexChainSubspace K q)ᗮ.starProjection (chainInclusion K q x) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).mpr
      (Submodule.le_orthogonal_orthogonal _ ⟨x, rfl⟩)
  rw [adjoint_chainInclusion_apply_chainInclusion, hproj, add_zero]; rfl

/-- On `C_q(K)ᗮ`, `extendedHodgeLaplacian` acts as the identity. -/
theorem extendedHodgeLaplacian_apply_mem_orthogonal {y : ambientChainSpace V q}
    (hy : y ∈ (subcomplexChainSubspace K q)ᗮ) : extendedHodgeLaplacian K q y = y := by
  rw [extendedHodgeLaplacian_def]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    adjoint_chainInclusion_apply_mem_orthogonal K q hy, map_zero, zero_add]
  exact Submodule.starProjection_eq_self_iff.mpr hy

/-- The extended Hodge Laplacian is positive semidefinite. -/
theorem isPositive_extendedHodgeLaplacian : (extendedHodgeLaplacian K q).IsPositive := by
  rw [extendedHodgeLaplacian_def]
  refine ((K.isPositive_hodgeLaplacian K.isPositiveSimplicialWeight_unitSimplicialWeight
    q).conj_adjoint (chainInclusion K q).toContinuousLinearMap).add ?_
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨fun x y ↦ Submodule.inner_starProjection_left_eq_right _ x y, fun y ↦ ?_⟩
  have hidem := Submodule.starProjection_eq_self_iff.mpr
    (Submodule.starProjection_apply_mem (subcomplexChainSubspace K q)ᗮ y)
  rw [← hidem, Submodule.inner_starProjection_left_eq_right, real_inner_self_eq_norm_sq]
  exact sq_nonneg _

/-- The extended Hodge Laplacian is self-adjoint. -/
theorem isSelfAdjoint_extendedHodgeLaplacian : IsSelfAdjoint (extendedHodgeLaplacian K q) :=
  (isPositive_extendedHodgeLaplacian K q).isSelfAdjoint

/-- The `q`-th zero-mode space `E_0(K) = ker Δ_q^{Hodge}(K) ⊂ H_q`. -/
noncomputable def zeroModeSpace : Submodule ℝ (ambientChainSpace V q) :=
  LinearMap.ker (extendedHodgeLaplacian K q).toLinearMap

/-- Definitional formula for `zeroModeSpace`. -/
theorem zeroModeSpace_def :
    zeroModeSpace K q = LinearMap.ker (extendedHodgeLaplacian K q).toLinearMap := by rfl

/-- Membership characterization for `zeroModeSpace`. -/
@[simp, grind =]
theorem mem_zeroModeSpace_iff {y : ambientChainSpace V q} :
    y ∈ zeroModeSpace K q ↔ extendedHodgeLaplacian K q y = 0 := by rw [zeroModeSpace_def]; rfl

/-- Extending by `I` on `C_q(K)ᗮ` creates no extra zero modes: `E_0(K)` is the image of
`K.harmonicSubspace` under `chainInclusion K q`. -/
theorem zeroModeSpace_eq_map_harmonicSubspace :
    zeroModeSpace K q =
      (K.harmonicSubspace K.isPositiveSimplicialWeight_unitSimplicialWeight q).map
        (chainInclusion K q).toLinearMap := by
  ext y; rw [mem_zeroModeSpace_iff, Submodule.mem_map]
  refine ⟨fun hy ↦ ?_, fun ⟨x, hx, hxy⟩ ↦ ?_⟩
  · have horth : (subcomplexChainSubspace K q)ᗮ.starProjection y = 0 := by
      have hinner : ⟪extendedHodgeLaplacian K q y,
          (subcomplexChainSubspace K q)ᗮ.starProjection y⟫_ℝ = 0 := by rw [hy, inner_zero_left]
      rw [extendedHodgeLaplacian_def] at hinner
      simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_left] at hinner
      have hfirst : ⟪(chainInclusion K q).toContinuousLinearMap
          (naturalHodgeLaplacian K q ((chainInclusion K q).toContinuousLinearMap.adjoint y)),
          (subcomplexChainSubspace K q)ᗮ.starProjection y⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal _ _).mp (Submodule.starProjection_apply_mem _ y) _ ⟨_, rfl⟩
      rw [hfirst, zero_add, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hinner
      exact hinner
    have hy_mem : y ∈ subcomplexChainSubspace K q := by
      simpa [Submodule.orthogonal_orthogonal] using
        (Submodule.starProjection_apply_eq_zero_iff _).mp horth
    rcases hy_mem with ⟨x, rfl⟩
    refine ⟨x, ?_, rfl⟩
    rw [K.mem_harmonicSubspace_iff]
    rw [LinearIsometry.coe_toLinearMap, extendedHodgeLaplacian_apply_chainInclusion] at hy
    exact (chainInclusion K q).injective (by simpa [naturalHodgeLaplacian_def] using hy)
  · rw [← hxy, LinearIsometry.coe_toLinearMap, extendedHodgeLaplacian_apply_chainInclusion,
      naturalHodgeLaplacian_def, (K.mem_harmonicSubspace_iff _ _).mp hx, map_zero]

/-- **Proposition 1 (Part 1)**: `E_0(K) ≃ₗ[ℝ] H_q(K; ℝ)`. -/
noncomputable def zeroModeSpaceEquivHomology :
    zeroModeSpace K q ≃ₗ[ℝ] K.SimplicialHomology ℝ q :=
  (LinearEquiv.ofEq _ _ (zeroModeSpace_eq_map_harmonicSubspace K q)).trans
    ((Submodule.equivMapOfInjective (chainInclusion K q).toLinearMap
      (chainInclusion K q).injective
      (K.harmonicSubspace K.isPositiveSimplicialWeight_unitSimplicialWeight q)).symm.trans
      (K.harmonicHomologyEquiv K.isPositiveSimplicialWeight_unitSimplicialWeight q))

/-- **Proposition 1 (Part 2)**: `dim E_0(K) = β_q(K)`. -/
theorem finrank_zeroModeSpace : Module.finrank ℝ (zeroModeSpace K q) = K.bettiNumber ℝ q := by
  rw [zeroModeSpace_eq_map_harmonicSubspace,
    (Submodule.equivMapOfInjective (chainInclusion K q).toLinearMap
      (chainInclusion K q).injective _).symm.finrank_eq, K.finrank_harmonicSubspace]

/-- Proposition 1 (Part 1) instantiated for a parameter-dependent filtration `F` at `(d, λ)`. -/
noncomputable def ParameterDependentFiltration.zeroModeSpaceEquivHomology {A : Set ℝ} {Λ : Type v}
    (F : ParameterDependentFiltration V A Λ) (d : A) (l : Λ) (q : ℕ) :
    zeroModeSpace (F.complex d l) q ≃ₗ[ℝ] (F.complex d l).SimplicialHomology ℝ q :=
  Papers.arxiv_2605_28326.zeroModeSpaceEquivHomology (F.complex d l) q

/-- Proposition 1 (Part 2) instantiated for a parameter-dependent filtration `F` at `(d, λ)`. -/
theorem ParameterDependentFiltration.finrank_zeroModeSpace {A : Set ℝ} {Λ : Type v}
    (F : ParameterDependentFiltration V A Λ) (d : A) (l : Λ) (q : ℕ) :
    Module.finrank ℝ (zeroModeSpace (F.complex d l) q) = (F.complex d l).bettiNumber ℝ q :=
  Papers.arxiv_2605_28326.finrank_zeroModeSpace (F.complex d l) q

end OrderedFinite
end FiniteVertex
end AmbientAndExtendedHodge

/-! ### 2. Smooth activation weights, smooth Hodge-type operator, and Proposition 2 -/

section SmoothHodgeOperator

/-- The sigmoid activation profile `ρ_ε(s) = (1 + exp(-s / ε))⁻¹`. -/
noncomputable def sigmoidActivation (ε s : ℝ) : ℝ := (1 + Real.exp (-s / ε))⁻¹

/-- Definitional formula for `sigmoidActivation`. -/
theorem sigmoidActivation_def (ε : ℝ) :
    sigmoidActivation ε = fun s ↦ (1 + Real.exp (-s / ε))⁻¹ := by rfl

/-- Evaluation formula for `sigmoidActivation`. -/
@[simp, grind =]
theorem sigmoidActivation_apply (ε s : ℝ) :
    sigmoidActivation ε s = (1 + Real.exp (-s / ε))⁻¹ := by rfl

/-- The sigmoid activation profile is strictly positive. -/
theorem sigmoidActivation_pos (ε s : ℝ) : 0 < sigmoidActivation ε s := by
  rw [sigmoidActivation_apply]; exact inv_pos.mpr (by positivity)

/-- The sigmoid activation profile is strictly less than `1`. -/
theorem sigmoidActivation_lt_one (ε s : ℝ) : sigmoidActivation ε s < 1 := by
  rw [sigmoidActivation_apply]; exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-s / ε)])

/-- The sigmoid activation profile takes values in `(0, 1)`. -/
theorem sigmoidActivation_mem_Ioo (ε s : ℝ) : sigmoidActivation ε s ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨sigmoidActivation_pos ε s, sigmoidActivation_lt_one ε s⟩

/-- The sigmoid activation profile is `C^r` (analytic) for every `ε : ℝ` and `r : WithTop ℕ∞`. -/
theorem contDiff_sigmoidActivation (ε : ℝ) (r : WithTop ℕ∞) :
    ContDiff ℝ r (sigmoidActivation ε) := by
  rw [sigmoidActivation_def]
  exact (contDiff_const.add ((contDiff_id.neg.div_const ε).exp)).inv
    fun s ↦ ne_of_gt (by positivity)

section ActivationWeight

variable {V : Type u} {Λ : Type v} {q : ℕ} (ρ : ℝ → ℝ)
  (r : (⊤ : AbstractSimplicialComplex V).RealizationCell q → Λ → ℝ)
  (σ : (⊤ : AbstractSimplicialComplex V).RealizationCell q)

/-- Smooth activation weight `w_σ^ε(d, λ) = ρ(d - r_σ(λ))` for activation profile `ρ` and
filtration thresholds `r`. -/
def smoothActivationWeight (x : ℝ × Λ) : ℝ := ρ (x.1 - r σ x.2)

/-- Definitional formula for `smoothActivationWeight`. -/
theorem smoothActivationWeight_def :
    smoothActivationWeight ρ r σ = fun x ↦ ρ (x.1 - r σ x.2) := by rfl

/-- Evaluation formula for `smoothActivationWeight`. -/
@[simp, grind =]
theorem smoothActivationWeight_apply (x : ℝ × Λ) :
    smoothActivationWeight ρ r σ x = ρ (x.1 - r σ x.2) := by rfl

end ActivationWeight

section WeightOperators

variable {V : Type u} [Finite V] {q : ℕ}
  (w : (⊤ : AbstractSimplicialComplex V).RealizationCell q → ℝ)

/-- Diagonal weight operator `W_q(w) : H_q →L[ℝ] H_q` multiplying coordinate `c` by `w c`. -/
noncomputable def weightOperator : ambientChainSpace V q →L[ℝ] ambientChainSpace V q :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ⟨fun c ↦ w c * x c, Memℓp.all _⟩
      map_add' := fun x y ↦ by ext c; change w c * (x c + y c) = w c * x c + w c * y c; ring
      map_smul' := fun r x ↦ by ext c; change w c * (r * x c) = r * (w c * x c); ring }

/-- Coordinate evaluation of `weightOperator`. -/
@[simp, grind =]
theorem weightOperator_apply (x : ambientChainSpace V q)
    (c : (⊤ : AbstractSimplicialComplex V).RealizationCell q) :
    weightOperator w x c = w c * x c := by rfl

/-- Action of `weightOperator` on a standard basis vector `hilbertBasis`. -/
@[simp, grind =]
theorem weightOperator_hilbertBasis [LinearOrder V]
    (c : (⊤ : AbstractSimplicialComplex V).RealizationCell q) :
    weightOperator w ((⊤ : AbstractSimplicialComplex V).hilbertBasis q c) =
      w c • (⊤ : AbstractSimplicialComplex V).hilbertBasis q c := by
  ext d; by_cases h : d = c <;> simp [h]

/-- `I - W_q(w)` equals the diagonal weight operator `W_q(1 - w)`. -/
theorem one_sub_weightOperator :
    (1 : ambientChainSpace V q →L[ℝ] ambientChainSpace V q) - weightOperator w =
      weightOperator (fun c ↦ 1 - w c) := by ext x c; simp [sub_mul]

/-- Every real diagonal weight operator is self-adjoint. -/
theorem isSelfAdjoint_weightOperator : IsSelfAdjoint (weightOperator w) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y; rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun c ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  change y c * (weightOperator w x c) = (weightOperator w y c) * x c
  simp only [weightOperator_apply]; ring

/-- A diagonal weight operator with nonnegative weights is positive semidefinite. -/
theorem isPositive_weightOperator {w : (⊤ : AbstractSimplicialComplex V).RealizationCell q → ℝ}
    (hw : ∀ c, 0 ≤ w c) : (weightOperator w).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨isSelfAdjoint_weightOperator w, fun x ↦ ?_⟩
  let _ := Fintype.ofFinite ((⊤ : AbstractSimplicialComplex V).RealizationCell q)
  rw [lp.inner_eq_tsum, tsum_fintype]
  refine Finset.sum_nonneg fun c _ ↦ ?_
  simp only [weightOperator_apply, RCLike.inner_apply, conj_trivial]
  nlinarith [hw c, sq_nonneg (x c)]

/-- When `w c ≤ 1` for all `c`, the penalty operator `I - W_q(w)` is positive semidefinite. -/
theorem isPositive_one_sub_weightOperator
    {w : (⊤ : AbstractSimplicialComplex V).RealizationCell q → ℝ} (hw : ∀ c, w c ≤ 1) :
    ((1 : ambientChainSpace V q →L[ℝ] ambientChainSpace V q) - weightOperator w).IsPositive := by
  rw [one_sub_weightOperator]; exact isPositive_weightOperator fun c ↦ sub_nonneg.mpr (hw c)

/-- If every coordinate weight `x ↦ w c x` is `C^r` on `U`, then `x ↦ weightOperator (w · x)` is
`C^r` on `U`. -/
theorem contDiffOn_weightOperator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {r : WithTop ℕ∞}
    (w : (⊤ : AbstractSimplicialComplex V).RealizationCell q → E → ℝ)
    (hw : ∀ c, ContDiffOn ℝ r (w c) U) :
    ContDiffOn ℝ r (fun x ↦ weightOperator (fun c ↦ w c x)) U := by
  let _ := Fintype.ofFinite ((⊤ : AbstractSimplicialComplex V).RealizationCell q)
  let L : ((⊤ : AbstractSimplicialComplex V).RealizationCell q → ℝ) →L[ℝ]
      (ambientChainSpace V q →L[ℝ] ambientChainSpace V q) :=
    LinearMap.toContinuousLinearMap
      { toFun := weightOperator
        map_add' := fun u v ↦ by ext x c; simp [add_mul]
        map_smul' := fun a u ↦ by ext x c; simp [mul_assoc] }
  exact L.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hw)

end WeightOperators

section WeightedBoundaryAndSmoothHodge

variable {V : Type u} [LinearOrder V] [Finite V]

section FixedWeights

variable (w : ∀ n, (⊤ : AbstractSimplicialComplex V).RealizationCell n → ℝ)

/-- Weighted boundary operator `∂_{q+1}^ε = (W_q^ε)^{1/2} ∂_{q+1} (W_{q+1}^ε)^{1/2}`. -/
noncomputable def weightedBoundaryOp (q : ℕ) :
    ambientChainSpace V (q + 1) →L[ℝ] ambientChainSpace V q :=
  weightOperator (fun c ↦ Real.sqrt (w q c)) ∘L
    ((⊤ : AbstractSimplicialComplex V).weightedBoundary
      (⊤ : AbstractSimplicialComplex V).isPositiveSimplicialWeight_unitSimplicialWeight q) ∘L
    weightOperator (fun c ↦ Real.sqrt (w (q + 1) c))

/-- Definitional formula for `weightedBoundaryOp`. -/
theorem weightedBoundaryOp_def (q : ℕ) :
    weightedBoundaryOp w q =
      weightOperator (fun c ↦ Real.sqrt (w q c)) ∘L
        ((⊤ : AbstractSimplicialComplex V).weightedBoundary
          (⊤ : AbstractSimplicialComplex V).isPositiveSimplicialWeight_unitSimplicialWeight q) ∘L
        weightOperator (fun c ↦ Real.sqrt (w (q + 1) c)) := by rfl

/-- Outgoing weighted boundary `∂_q^ε`: `0` in degree `0` and `weightedBoundaryOp w n` in degree
`n + 1`. -/
noncomputable def weightedOutBoundaryOp :
    (q : ℕ) → ambientChainSpace V q →L[ℝ] (⊤ : AbstractSimplicialComplex V).PrevHilbertChain q
  | 0 => 0
  | n + 1 => weightedBoundaryOp w n

/-- In degree `0`, `weightedOutBoundaryOp` vanishes. -/
@[simp, grind =]
theorem weightedOutBoundaryOp_zero : weightedOutBoundaryOp w 0 = 0 := by rfl

/-- In degree `n + 1`, `weightedOutBoundaryOp` equals `weightedBoundaryOp w n`. -/
@[simp, grind =]
theorem weightedOutBoundaryOp_succ (n : ℕ) :
    weightedOutBoundaryOp w (n + 1) = weightedBoundaryOp w n := by rfl

end FixedWeights

/-- The smooth Hodge-type operator
`Δ_q^ε = (∂_q^ε)* ∂_q^ε + ∂_{q+1}^ε (∂_{q+1}^ε)* + μ (I - W_q^ε)` on `H_q`. -/
noncomputable def smoothHodgeOp (μ : ℝ)
    (w : ∀ n, (⊤ : AbstractSimplicialComplex V).RealizationCell n → ℝ) (q : ℕ) :
    ambientChainSpace V q →L[ℝ] ambientChainSpace V q :=
  (weightedBoundaryOp w q).hodgeLaplacian (weightedOutBoundaryOp w q) +
    μ • (1 - weightOperator (w q))

/-- Definitional formula for `smoothHodgeOp`. -/
theorem smoothHodgeOp_def (μ : ℝ)
    (w : ∀ n, (⊤ : AbstractSimplicialComplex V).RealizationCell n → ℝ) (q : ℕ) :
    smoothHodgeOp μ w q =
      (weightedBoundaryOp w q).hodgeLaplacian (weightedOutBoundaryOp w q) +
        μ • (1 - weightOperator (w q)) := by rfl

/-- Explicit expanded formula for `smoothHodgeOp` in degree `q`. -/
theorem smoothHodgeOp_eq_add (μ : ℝ)
    (w : ∀ n, (⊤ : AbstractSimplicialComplex V).RealizationCell n → ℝ) (q : ℕ) :
    smoothHodgeOp μ w q =
      (weightedOutBoundaryOp w q).adjoint ∘L weightedOutBoundaryOp w q +
      weightedBoundaryOp w q ∘L (weightedBoundaryOp w q).adjoint +
      μ • (1 - weightOperator (w q)) := by
  rw [smoothHodgeOp_def, ContinuousLinearMap.hodgeLaplacian_def,
    add_comm (weightedBoundaryOp w q ∘L _)]

/-- **Proposition 2 (Part 1)**: The smooth Hodge-type operator is self-adjoint. -/
theorem isSelfAdjoint_smoothHodgeOp (μ : ℝ)
    (w : ∀ n, (⊤ : AbstractSimplicialComplex V).RealizationCell n → ℝ) (q : ℕ) :
    IsSelfAdjoint (smoothHodgeOp μ w q) := by
  have h1 := (weightedBoundaryOp w q).isSelfAdjoint_hodgeLaplacian (weightedOutBoundaryOp w q)
  have h2 : star ((1 : ambientChainSpace V q →L[ℝ] ambientChainSpace V q) -
      weightOperator (w q)) = 1 - weightOperator (w q) := by
    rw [one_sub_weightOperator]; exact isSelfAdjoint_weightOperator _
  rw [smoothHodgeOp_def, IsSelfAdjoint, star_add, star_smul, star_trivial μ, h1, h2]

/-- **Proposition 2 (Part 2)**: For `μ ≥ 0` and weights `w q c ≤ 1`, the smooth Hodge-type
operator is positive semidefinite. -/
theorem isPositive_smoothHodgeOp {μ : ℝ}
    {w : ∀ n, (⊤ : AbstractSimplicialComplex V).RealizationCell n → ℝ} {q : ℕ}
    (hμ : 0 ≤ μ) (hw : ∀ c, w q c ≤ 1) : (smoothHodgeOp μ w q).IsPositive := by
  rw [smoothHodgeOp_def]
  exact ((weightedBoundaryOp w q).isPositive_hodgeLaplacian (weightedOutBoundaryOp w q)).add
    ((isPositive_one_sub_weightOperator hw).smul_of_nonneg hμ)

section Regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {r : WithTop ℕ∞}

private theorem contDiffOn_weightedBoundaryOp
    (w : ∀ n, (⊤ : AbstractSimplicialComplex V).RealizationCell n → E → ℝ) (q : ℕ)
    (hq : ∀ c, ContDiffOn ℝ r (fun x ↦ Real.sqrt (w q c x)) U)
    (hsucc : ∀ c, ContDiffOn ℝ r (fun x ↦ Real.sqrt (w (q + 1) c x)) U) :
    ContDiffOn ℝ r (fun x ↦ weightedBoundaryOp (fun n c ↦ w n c x) q) U := by
  simp only [weightedBoundaryOp_def]
  exact (contDiffOn_weightOperator (fun c x ↦ Real.sqrt (w q c x)) hq).clm_comp
    (contDiffOn_const.clm_comp
      (contDiffOn_weightOperator (fun c x ↦ Real.sqrt (w (q + 1) c x)) hsucc))

private theorem contDiffOn_adjoint_clm {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {f : E → (H₁ →L[ℝ] H₂)} (hf : ContDiffOn ℝ r f U) :
    ContDiffOn ℝ r (fun x ↦ (f x).adjoint) U := by
  let A : (H₁ →L[ℝ] H₂) →L[ℝ] (H₂ →L[ℝ] H₁) :=
    { toLinearMap :=
        { toFun := ContinuousLinearMap.adjoint
          map_add' := fun u v ↦ map_add ContinuousLinearMap.adjoint u v
          map_smul' := fun _ _ ↦ by simp }
      cont := ContinuousLinearMap.adjoint.continuous }
  exact A.contDiff.comp_contDiffOn hf

/-- **Proposition 2 (Part 3, sharp repaired regularity)**: Over any real normed space `E`, if
the degree-`q` weights and the square-root weights in degrees `q - 1` (for `q ≥ 1`), `q`, and
`q + 1` are `C^r` on `U`, then `x ↦ smoothHodgeOp μ (w · x) q` is `C^r` on `U`. -/
theorem contDiffOn_smoothHodgeOp (μ : ℝ)
    (w : ∀ n, (⊤ : AbstractSimplicialComplex V).RealizationCell n → E → ℝ) (q : ℕ)
    (hwq : ∀ c, ContDiffOn ℝ r (w q c) U)
    (hsqrt_q : ∀ c, ContDiffOn ℝ r (fun x ↦ Real.sqrt (w q c x)) U)
    (hsqrt_succ : ∀ c, ContDiffOn ℝ r (fun x ↦ Real.sqrt (w (q + 1) c x)) U)
    (hsqrt_pred : 0 < q → ∀ c, ContDiffOn ℝ r (fun x ↦ Real.sqrt (w (q - 1) c x)) U) :
    ContDiffOn ℝ r (fun x ↦ smoothHodgeOp μ (fun n c ↦ w n c x) q) U := by
  have hA := contDiffOn_weightedBoundaryOp w q hsqrt_q hsqrt_succ
  have hB : ContDiffOn ℝ r (fun x ↦ weightedOutBoundaryOp (fun n c ↦ w n c x) q) U := by
    cases q with
    | zero => simpa using (contDiffOn_const : ContDiffOn ℝ r (fun _ : E ↦
        (0 : ambientChainSpace V 0 →L[ℝ]
          (⊤ : AbstractSimplicialComplex V).PrevHilbertChain 0)) U)
    | succ m => exact contDiffOn_weightedBoundaryOp w m (hsqrt_pred (Nat.succ_pos m)) hsqrt_q
  have hW := contDiffOn_weightOperator (w q) hwq
  have hpen : ContDiffOn ℝ r
      (fun x ↦ μ • ((1 : ambientChainSpace V q →L[ℝ] ambientChainSpace V q) -
        weightOperator (fun c ↦ w q c x))) U := (contDiffOn_const.sub hW).const_smul μ
  simpa only [smoothHodgeOp_def, ContinuousLinearMap.hodgeLaplacian_def] using
    ((hA.clm_comp (contDiffOn_adjoint_clm hA)).add
      ((contDiffOn_adjoint_clm hB).clm_comp hB)).add hpen

/-- Corollary of Proposition 2: strictly positive `C^r` weights yield a `C^r` smooth Hodge-type
operator. -/
theorem contDiffOn_smoothHodgeOp_of_pos (μ : ℝ)
    (w : ∀ n, (⊤ : AbstractSimplicialComplex V).RealizationCell n → E → ℝ) (q : ℕ)
    (hw : ∀ n c, ContDiffOn ℝ r (w n c) U) (hpos : ∀ n c, ∀ x ∈ U, 0 < w n c x) :
    ContDiffOn ℝ r (fun x ↦ smoothHodgeOp μ (fun n c ↦ w n c x) q) U := by
  have hsqrt : ∀ n c, ContDiffOn ℝ r (fun x ↦ Real.sqrt (w n c x)) U := fun n c x hx ↦ by
    have hs : ContDiffAt ℝ r Real.sqrt (w n c x) := by
      rw [show Real.sqrt = fun t : ℝ ↦ t ^ ((1 : ℝ) / 2) from funext Real.sqrt_eq_rpow]
      exact Real.contDiffAt_rpow_const_of_ne (ne_of_gt (hpos n c x hx))
    exact hs.comp_contDiffWithinAt x (hw n c x hx)
  exact contDiffOn_smoothHodgeOp μ w q (hw q) (hsqrt q) (hsqrt (q + 1)) (fun _ ↦ hsqrt (q - 1))

end Regularity

/-- Corollary of Proposition 2 for the sigmoid activation model: `C^r` filtration thresholds
yield a `C^r` smooth Hodge-type operator on `U ⊂ ℝ × Λ`. -/
theorem contDiffOn_smoothHodgeOp_sigmoid {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {U : Set (ℝ × Λ)} {r : WithTop ℕ∞} (ε μ : ℝ)
    (thresh : ∀ n, (⊤ : AbstractSimplicialComplex V).RealizationCell n → Λ → ℝ) (q : ℕ)
    (hthresh : ∀ n c, ContDiffOn ℝ r (fun x : ℝ × Λ ↦ thresh n c x.2) U) :
    ContDiffOn ℝ r
      (fun x ↦ smoothHodgeOp μ
        (fun n c ↦ smoothActivationWeight (sigmoidActivation ε) (thresh n) c x) q) U := by
  refine contDiffOn_smoothHodgeOp_of_pos μ
    (fun n c x ↦ smoothActivationWeight (sigmoidActivation ε) (thresh n) c x) q
    (fun n c ↦ ?_) (fun n c x _ ↦ sigmoidActivation_pos ε _)
  change ContDiffOn ℝ r ((sigmoidActivation ε) ∘ fun x : ℝ × Λ ↦ x.1 - thresh n c x.2) U
  exact (contDiff_sigmoidActivation ε r).comp_contDiffOn (contDiffOn_fst.sub (hthresh n c))

end WeightedBoundaryAndSmoothHodge
end SmoothHodgeOperator

/-! ### 3. Case-1 counterexample to Proposition 2 without square-root regularity -/

section Counterexample

private noncomputable def c1Cutoff (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if s ≤ 1 then 3 * s ^ 2 - 2 * s ^ 3 else 1

private noncomputable def c1CutoffDeriv (s : ℝ) : ℝ := max 0 (6 * s * (1 - s))

private lemma c1Cutoff_of_nonpos {s : ℝ} (hs : s ≤ 0) : c1Cutoff s = 0 := by simp [c1Cutoff, hs]

private lemma c1Cutoff_of_ge_one {s : ℝ} (hs : 1 ≤ s) : c1Cutoff s = 1 := by
  unfold c1Cutoff; split_ifs <;> nlinarith

private lemma c1Cutoff_of_Icc {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    c1Cutoff s = 3 * s ^ 2 - 2 * s ^ 3 := by unfold c1Cutoff; split_ifs <;> nlinarith

private lemma hasDerivAt_of_left_right {f g₁ g₂ : ℝ → ℝ} {a d : ℝ}
    (hg₁ : HasDerivAt g₁ d a) (hg₂ : HasDerivAt g₂ d a)
    (h1 : f =ᶠ[nhdsWithin a (Set.Iic a)] g₁) (h1a : f a = g₁ a)
    (h2 : f =ᶠ[nhdsWithin a (Set.Ici a)] g₂) (h2a : f a = g₂ a) : HasDerivAt f d a := by
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := a)]
  exact (hg₁.hasDerivWithinAt.congr_of_eventuallyEq h1 h1a).union
    (hg₂.hasDerivWithinAt.congr_of_eventuallyEq h2 h2a)

private lemma hasDerivAt_c1Cutoff (s : ℝ) : HasDerivAt c1Cutoff (c1CutoffDeriv s) s := by
  have hp : ∀ x, HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 - 2 * t ^ 3) (6 * x * (1 - x)) x := fun x ↦ by
    convert ((hasDerivAt_pow 2 x).const_mul 3).sub ((hasDerivAt_pow 3 x).const_mul 2) using 1; ring
  rcases lt_trichotomy s 0 with hs | rfl | hs0
  · rw [show c1CutoffDeriv s = 0 from max_eq_left (by nlinarith)]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (gt_mem_nhds hs) fun t ht ↦ c1Cutoff_of_nonpos ht.le)
  · rw [show c1CutoffDeriv 0 = 0 by simp [c1CutoffDeriv]]
    refine hasDerivAt_of_left_right (hasDerivAt_const 0 0) (by simpa using hp 0)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ c1Cutoff_of_nonpos ht)
      (c1Cutoff_of_nonpos le_rfl) ?_ (by simp [c1Cutoff_of_nonpos le_rfl])
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
      self_mem_nhdsWithin] with t h1' h2'; exact c1Cutoff_of_Icc h2' h1'.le
  · rcases lt_trichotomy s 1 with hs1 | rfl | hs1
    · rw [show c1CutoffDeriv s = 6 * s * (1 - s) from max_eq_right (by nlinarith)]
      exact (hp s).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hs0 hs1) fun t ht ↦ c1Cutoff_of_Icc ht.1.le ht.2.le)
    · rw [show c1CutoffDeriv 1 = 0 by simp [c1CutoffDeriv]]
      refine hasDerivAt_of_left_right (by convert hp 1 using 1; norm_num) (hasDerivAt_const 1 1) ?_
        (by rw [c1Cutoff_of_ge_one le_rfl]; norm_num)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ c1Cutoff_of_ge_one ht)
        (c1Cutoff_of_ge_one le_rfl)
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one),
        self_mem_nhdsWithin] with t h1' h2'; exact c1Cutoff_of_Icc h1'.le h2'
    · rw [show c1CutoffDeriv s = 0 from max_eq_left (by nlinarith)]
      exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hs1) fun t ht ↦ c1Cutoff_of_ge_one ht.le)

private lemma contDiff_c1Cutoff : ContDiff ℝ 1 c1Cutoff := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_c1Cutoff s).differentiableAt, ?_⟩
  rw [show deriv c1Cutoff = c1CutoffDeriv from funext fun s ↦ (hasDerivAt_c1Cutoff s).deriv]
  unfold c1CutoffDeriv; fun_prop

private lemma monotone_c1Cutoff : Monotone c1Cutoff :=
  monotone_of_deriv_nonneg (fun s ↦ (hasDerivAt_c1Cutoff s).differentiableAt) fun s ↦ by
    rw [(hasDerivAt_c1Cutoff s).deriv]; exact le_max_left 0 _

private lemma c1Cutoff_mem_Icc (s : ℝ) : 0 ≤ c1Cutoff s ∧ c1Cutoff s ≤ 1 := by
  unfold c1Cutoff; split_ifs
  · norm_num
  · constructor <;> nlinarith [sq_nonneg s, sq_nonneg (1 - s)]
  · norm_num

private abbrev topFin3 : AbstractSimplicialComplex (Fin 3) := ⊤

private def edge01 : topFin3.RealizationCell 1 :=
  (RealizationCell.vertex topFin3 0).cone 1 (by simp [RealizationCell.vertex_val])
    (TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by simp))

private def edge02 : topFin3.RealizationCell 1 :=
  (RealizationCell.vertex topFin3 0).cone 2 (by simp [RealizationCell.vertex_val])
    (TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by simp))

private noncomputable def counterexampleThresh : ∀ n, topFin3.RealizationCell n → ℝ
  | 0, _ => -2
  | 1, c => if c.1.1 = {0, 1} then -2 else if c.1.1 = {0, 2} then 0 else 2
  | _ + 2, _ => 2

private lemma counterexampleThresh_mono {m n : ℕ}
    (c₁ : topFin3.RealizationCell m) (c₂ : topFin3.RealizationCell n)
    (hsub : c₁.1.1 ⊆ c₂.1.1) :
    counterexampleThresh m c₁ ≤ counterexampleThresh n c₂ := by
  have hcard : m ≤ n := by
    have := Finset.card_le_card hsub; rw [c₁.2, c₂.2] at this; omega
  match m, n with
  | 0, 0 => simp [counterexampleThresh]
  | 0, 1 => dsimp [counterexampleThresh]; split_ifs <;> norm_num
  | 0, _ + 2 => norm_num [counterexampleThresh]
  | 1, 0 => omega
  | 1, 1 =>
    have heq : c₁.1.1 = c₂.1.1 :=
      Finset.eq_of_subset_of_card_le hsub (by rw [c₁.2, c₂.2])
    dsimp [counterexampleThresh]; rw [heq]
  | 1, _ + 2 => dsimp [counterexampleThresh]; split_ifs <;> norm_num
  | _ + 2, 0 => omega
  | _ + 2, 1 => omega
  | _ + 2, _ + 2 => simp [counterexampleThresh]

/-- **Case-1 counterexample to Proposition 2**: A monotone `C^1` cutoff `ρ : ℝ → ℝ` into `[0, 1]`
(`0` on `(-∞, 0]`, `1` on `[1, ∞)`) and face-monotone constant thresholds `r` on
`(⊤ : AbstractSimplicialComplex (Fin 3))` yield `C^1` weights `d ↦ ρ (d - r n c)` in `[0, 1]`,
yet `d ↦ smoothHodgeOp 1 (fun n c ↦ ρ (d - r n c)) 1` is not differentiable at `0`. -/
theorem smoothHodgeOp_not_differentiable_counterexample :
    ∃ (ρ : ℝ → ℝ) (r : ∀ n, (⊤ : AbstractSimplicialComplex (Fin 3)).RealizationCell n → ℝ),
      ContDiff ℝ 1 ρ ∧ Monotone ρ ∧
      (∀ s ≤ 0, ρ s = 0) ∧ (∀ s ≥ 1, ρ s = 1) ∧
      (∀ s, 0 ≤ ρ s ∧ ρ s ≤ 1) ∧
      (∀ {m n} (c₁ : (⊤ : AbstractSimplicialComplex (Fin 3)).RealizationCell m)
          (c₂ : (⊤ : AbstractSimplicialComplex (Fin 3)).RealizationCell n),
          c₁.1.1 ⊆ c₂.1.1 → r m c₁ ≤ r n c₂) ∧
      (∀ n c, ContDiff ℝ 1 (fun d : ℝ ↦ ρ (d - r n c))) ∧
      ¬ DifferentiableAt ℝ
        (fun d : ℝ ↦ smoothHodgeOp 1 (fun n c ↦ ρ (d - r n c)) 1) 0 := by
  refine ⟨c1Cutoff, counterexampleThresh, contDiff_c1Cutoff, monotone_c1Cutoff,
    fun _ ↦ c1Cutoff_of_nonpos, fun _ ↦ c1Cutoff_of_ge_one, c1Cutoff_mem_Icc,
    fun c₁ c₂ hsub ↦ counterexampleThresh_mono c₁ c₂ hsub,
    fun n c ↦ contDiff_c1Cutoff.comp (contDiff_id.sub contDiff_const), fun hdiff ↦ ?_⟩
  let w : ℝ → ∀ n, topFin3.RealizationCell n → ℝ :=
    fun d n c ↦ c1Cutoff (d - counterexampleThresh n c)
  let b1 : ambientChainSpace (Fin 3) 1 := topFin3.hilbertBasis 1 edge01
  let b2 : ambientChainSpace (Fin 3) 1 := topFin3.hilbertBasis 1 edge02
  let f : ℝ → ℝ := fun d ↦ ⟪smoothHodgeOp 1 (w d) 1 b1, b2⟫_ℝ
  have hf_diff : DifferentiableAt ℝ f 0 := by
    let φ : (ambientChainSpace (Fin 3) 1 →L[ℝ] ambientChainSpace (Fin 3) 1) →L[ℝ] ℝ :=
      (innerSL ℝ b2).comp (ContinuousLinearMap.apply ℝ (ambientChainSpace (Fin 3) 1) b1)
    rw [show f = fun d ↦ φ (smoothHodgeOp 1 (w d) 1) from funext fun _ ↦ by
      simp [f, φ, real_inner_comm]]
    exact φ.differentiableAt.comp 0 hdiff
  have he1_val : edge01.1.1 = {0, 1} := by
    simp only [edge01, RealizationCell.cone_val, RealizationCell.vertex_val]; decide
  have he2_val : edge02.1.1 = {0, 2} := by
    simp only [edge02, RealizationCell.cone_val, RealizationCell.vertex_val]; decide
  have hf_eq : ∀ d : ℝ, |d| < 1 / 2 → f d = Real.sqrt (c1Cutoff d) := fun d hd ↦ by
    have ⟨hd_lo, hd_hi⟩ := abs_lt.mp hd
    have hup : weightedBoundaryOp (w d) 1 = 0 := by
      rw [weightedBoundaryOp_def]
      have hW2 : weightOperator (fun t : topFin3.RealizationCell 2 ↦ Real.sqrt (w d 2 t)) = 0 := by
        ext x t
        have ht : w d 2 t = 0 := c1Cutoff_of_nonpos (by simp only [counterexampleThresh]; linarith)
        simp [ht]
      rw [hW2, ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]
    have hpen : ⟪((1 : ambientChainSpace (Fin 3) 1 →L[ℝ] ambientChainSpace (Fin 3) 1) -
        weightOperator (w d 1)) b1, b2⟫_ℝ = 0 := by
      rw [one_sub_weightOperator, weightOperator_hilbertBasis, inner_smul_left, conj_trivial]
      have hne : edge01 ≠ edge02 := fun h ↦ by
        have hv := congrArg (fun c : topFin3.RealizationCell 1 ↦ c.1.1) h
        rw [he1_val, he2_val] at hv; exact absurd hv (by decide)
      rw [topFin3.inner_hilbertBasis_right 1 b1 edge02, topFin3.hilbertBasis_apply_of_ne 1 hne.symm,
        mul_zero]
    have hdown : f d = ⟪weightedBoundaryOp (w d) 0 b1, weightedBoundaryOp (w d) 0 b2⟫_ℝ := by
      change ⟪smoothHodgeOp 1 (w d) 1 b1, b2⟫_ℝ = _
      rw [smoothHodgeOp_def, ContinuousLinearMap.hodgeLaplacian_def, hup,
        ContinuousLinearMap.zero_comp, zero_add, one_smul]
      simp only [add_apply, inner_add_left, hpen, add_zero]
      change ⟪((weightedBoundaryOp (w d) 0).adjoint ∘L weightedBoundaryOp (w d) 0) b1, b2⟫_ℝ = _
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    rw [hdown]
    have hv : ∀ k : Fin 3, w d 0 (RealizationCell.vertex topFin3 k) = 1 := fun k ↦
      c1Cutoff_of_ge_one (by simp [counterexampleThresh]; linarith)
    have hbd : ∀ (e : topFin3.RealizationCell 1) (k : Fin 3),
        e.face 0 = RealizationCell.vertex topFin3 k → e.face 1 = RealizationCell.vertex topFin3 0 →
        weightedBoundaryOp (w d) 0 (topFin3.hilbertBasis 1 e) =
          Real.sqrt (w d 1 e) • (topFin3.hilbertBasis 0 (RealizationCell.vertex topFin3 k) -
            topFin3.hilbertBasis 0 (RealizationCell.vertex topFin3 0)) := by
      intro e k hf0 hf1
      rw [weightedBoundaryOp_def]
      simp only [ContinuousLinearMap.comp_apply, weightOperator_hilbertBasis, map_smul,
        topFin3.weightedBoundary_hilbertBasis, topFin3.unitSimplicialWeight_apply, div_one,
        Real.sqrt_one, mul_one]
      rw [Fin.sum_univ_two]
      simp only [hf0, hf1, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
        map_add, map_neg, weightOperator_hilbertBasis, hv, Real.sqrt_one, sub_eq_add_neg]
    have hv_ortho : ∀ i j : Fin 3, i ≠ j →
        ⟪topFin3.hilbertBasis 0 (RealizationCell.vertex topFin3 i),
          topFin3.hilbertBasis 0 (RealizationCell.vertex topFin3 j)⟫_ℝ = 0 := by
      intro i j hij
      rw [topFin3.inner_hilbertBasis_right 0, topFin3.hilbertBasis_apply_of_ne 0]
      intro h
      have hval := congrArg (fun c : topFin3.RealizationCell 0 ↦ c.1.1) h
      simp only [RealizationCell.vertex_val, Finset.singleton_inj] at hval
      exact hij hval.symm
    have he1_w : w d 1 edge01 = 1 :=
      c1Cutoff_of_ge_one (by simp [counterexampleThresh, he1_val]; linarith)
    have he2_w : w d 1 edge02 = c1Cutoff d := by
      have hne : ({0, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
      simp [w, counterexampleThresh, he2_val, hne]
    rw [show b1 = topFin3.hilbertBasis 1 edge01 from rfl,
      show b2 = topFin3.hilbertBasis 1 edge02 from rfl,
      hbd edge01 1 (RealizationCell.face_cone_zero _ _ _ _)
        (RealizationCell.face_cone_last _ _ _ _),
      hbd edge02 2 (RealizationCell.face_cone_zero _ _ _ _)
        (RealizationCell.face_cone_last _ _ _ _),
      he1_w, he2_w, Real.sqrt_one, one_smul, inner_smul_right,
      inner_sub_left, inner_sub_right, inner_sub_right,
      hv_ortho 1 2 (by decide), hv_ortho 1 0 (by decide), hv_ortho 0 2 (by decide),
      real_inner_self_eq_norm_sq, topFin3.norm_hilbertBasis, one_pow]
    ring
  have hnhd : Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ∈ nhds (0 : ℝ) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  have hleft : HasDerivWithinAt f 0 (Set.Iic 0) 0 := by
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds hnhd, self_mem_nhdsWithin] with t ht1 ht2
      rw [hf_eq t (abs_lt.mpr ht1), c1Cutoff_of_nonpos ht2, Real.sqrt_zero]
    · rw [hf_eq 0 (by norm_num), c1Cutoff_of_nonpos le_rfl, Real.sqrt_zero]
  have hright : HasDerivWithinAt f (Real.sqrt 3) (Set.Ici 0) 0 := by
    have hg1 : HasDerivAt (fun t : ℝ ↦ 3 - 2 * t) (-2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_sub (3 : ℝ)
    have hg2 := (Real.hasDerivAt_sqrt (by norm_num : (3 - 2 * (0 : ℝ)) ≠ 0)).comp 0 hg1
    have hprod : HasDerivAt (fun t : ℝ ↦ t * Real.sqrt (3 - 2 * t)) (Real.sqrt 3) 0 := by
      convert (hasDerivAt_id (0 : ℝ)).mul hg2 using 1
      · ext t; rfl
      · simp
    refine hprod.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds hnhd, self_mem_nhdsWithin] with t ht1 ht2
      rw [hf_eq t (abs_lt.mpr ht1), c1Cutoff_of_Icc ht2 (by linarith [ht1.2]),
        show 3 * t ^ 2 - 2 * t ^ 3 = t ^ 2 * (3 - 2 * t) by ring,
        Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht2]
    · rw [hf_eq 0 (by norm_num), c1Cutoff_of_nonpos le_rfl, Real.sqrt_zero, zero_mul]
  have hd0 := hf_diff.hasDerivAt
  have h1 := (hd0.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
    (hleft.derivWithin (uniqueDiffWithinAt_Iic 0))
  have h2 := (hd0.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hright.derivWithin (uniqueDiffWithinAt_Ici 0))
  exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne' (h2.symm.trans h1)

end Counterexample

/-! ### 4. Real-to-complex Hilbert-space complexification bridge -/

section ComplexificationBridge

/-- The complexified ambient `q`-chain Hilbert space `H_q ⊗_ℝ ℂ = ℓ²(\mathcal{C}_q(⊤); ℂ)`. -/
abbrev complexAmbientChainSpace (V : Type u) (q : ℕ) : Type u :=
  lp (fun _ : (⊤ : AbstractSimplicialComplex V).RealizationCell q ↦ ℂ) 2

/-- When `V` is finite, `complexAmbientChainSpace V q` is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_complexAmbientChainSpace (V : Type u) [Finite V] (q : ℕ) :
    FiniteDimensional ℂ (complexAmbientChainSpace V q) := by
  let _ := Fintype.ofFinite ((⊤ : AbstractSimplicialComplex V).RealizationCell q)
  let e : complexAmbientChainSpace V q ≃ₗ[ℂ]
      ((⊤ : AbstractSimplicialComplex V).RealizationCell q → ℂ) :=
    { toFun := fun z c ↦ z c
      invFun := fun f ↦ ⟨f, Memℓp.all f⟩
      left_inv := fun z ↦ by ext c; rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact FiniteDimensional.of_injective e.toLinearMap e.injective

variable {V : Type u} [Finite V] {q : ℕ}

private noncomputable def rePart (z : complexAmbientChainSpace V q) : ambientChainSpace V q :=
  ⟨fun c ↦ (z c).re, Memℓp.all _⟩

private noncomputable def imPart (z : complexAmbientChainSpace V q) : ambientChainSpace V q :=
  ⟨fun c ↦ (z c).im, Memℓp.all _⟩

private lemma rePart_add (z w : complexAmbientChainSpace V q) :
    rePart (z + w) = rePart z + rePart w := by
  ext c; exact Complex.add_re (z c) (w c)

private lemma imPart_add (z w : complexAmbientChainSpace V q) :
    imPart (z + w) = imPart z + imPart w := by
  ext c; exact Complex.add_im (z c) (w c)

private lemma rePart_smul (a : ℂ) (z : complexAmbientChainSpace V q) :
    rePart (a • z) = a.re • rePart z - a.im • imPart z := by
  ext c; exact Complex.mul_re a (z c)

private lemma imPart_smul (a : ℂ) (z : complexAmbientChainSpace V q) :
    imPart (a • z) = a.re • imPart z + a.im • rePart z := by
  ext c; exact Complex.mul_im a (z c)

/-- Complexification `T_ℂ` of a bounded real-linear operator `T` on `ambientChainSpace V q`,
acting separately on real and imaginary coordinate parts. -/
noncomputable def complexifyAmbientOp
    (T : ambientChainSpace V q →L[ℝ] ambientChainSpace V q) :
    complexAmbientChainSpace V q →L[ℂ] complexAmbientChainSpace V q := by
  let _ : FiniteDimensional ℂ (complexAmbientChainSpace V q) :=
    finiteDimensional_complexAmbientChainSpace V q
  exact LinearMap.toContinuousLinearMap
    { toFun := fun z ↦
        ⟨fun c ↦ (T (rePart z) c : ℂ) + Complex.I * (T (imPart z) c : ℂ), Memℓp.all _⟩
      map_add' := fun z w ↦ by
        ext c
        change (T (rePart (z + w)) c : ℂ) + Complex.I * (T (imPart (z + w)) c : ℂ) =
          ((T (rePart z) c : ℂ) + Complex.I * (T (imPart z) c : ℂ)) +
            ((T (rePart w) c : ℂ) + Complex.I * (T (imPart w) c : ℂ))
        rw [rePart_add, imPart_add, map_add, map_add]
        simp only [lp.coeFn_add, Pi.add_apply, Complex.ofReal_add]
        ring
      map_smul' := fun a z ↦ by
        ext c
        change (T (rePart (a • z)) c : ℂ) + Complex.I * (T (imPart (a • z)) c : ℂ) =
          a * ((T (rePart z) c : ℂ) + Complex.I * (T (imPart z) c : ℂ))
        rw [rePart_smul, imPart_smul, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
        simp only [lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        apply Complex.ext <;> simp }

/-- Coordinate evaluation formula for `complexifyAmbientOp`. -/
@[simp, grind =]
theorem complexifyAmbientOp_apply
    (T : ambientChainSpace V q →L[ℝ] ambientChainSpace V q)
    (z : complexAmbientChainSpace V q)
    (c : (⊤ : AbstractSimplicialComplex V).RealizationCell q) :
    complexifyAmbientOp T z c =
      (T ⟨fun i ↦ (z i).re, Memℓp.all _⟩ c : ℂ) +
        Complex.I * (T ⟨fun i ↦ (z i).im, Memℓp.all _⟩ c : ℂ) := by rfl

private lemma rePart_complexifyAmbientOp
    (T : ambientChainSpace V q →L[ℝ] ambientChainSpace V q)
    (z : complexAmbientChainSpace V q) :
    rePart (complexifyAmbientOp T z) = T (rePart z) := by
  ext c; change (complexifyAmbientOp T z c).re = T (rePart z) c
  rw [complexifyAmbientOp_apply]; simp [rePart]

private lemma imPart_complexifyAmbientOp
    (T : ambientChainSpace V q →L[ℝ] ambientChainSpace V q)
    (z : complexAmbientChainSpace V q) :
    imPart (complexifyAmbientOp T z) = T (imPart z) := by
  ext c; change (complexifyAmbientOp T z c).im = T (imPart z) c
  rw [complexifyAmbientOp_apply]; simp [imPart]

private lemma complex_inner_eq_re_im (x y : complexAmbientChainSpace V q) :
    ⟪x, y⟫_ℂ = ((⟪rePart x, rePart y⟫_ℝ + ⟪imPart x, imPart y⟫_ℝ : ℝ) : ℂ) +
      Complex.I * ((⟪rePart x, imPart y⟫_ℝ - ⟪imPart x, rePart y⟫_ℝ : ℝ) : ℂ) := by
  let _ := Fintype.ofFinite ((⊤ : AbstractSimplicialComplex V).RealizationCell q)
  rw [lp.inner_eq_tsum, tsum_fintype]
  have hre : ∀ u v : ambientChainSpace V q, ⟪u, v⟫_ℝ = ∑ c, u c * v c := fun u v ↦ by
    rw [lp.inner_eq_tsum, tsum_fintype]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]; ring
  rw [hre, hre, hre, hre]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.re_sum,
      RCLike.inner_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [rePart, imPart, Complex.conj_re, Complex.conj_im]; ring
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add, Complex.im_sum, RCLike.inner_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [rePart, imPart, Complex.conj_re, Complex.conj_im]; ring

/-- Complexifying a self-adjoint real operator yields a self-adjoint complex operator. -/
theorem isSelfAdjoint_complexifyAmbientOp
    {T : ambientChainSpace V q →L[ℝ] ambientChainSpace V q}
    (hT : IsSelfAdjoint T) : IsSelfAdjoint (complexifyAmbientOp T) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hT ⊢
  intro x y
  simp only [ContinuousLinearMap.coe_coe]
  rw [complex_inner_eq_re_im, complex_inner_eq_re_im,
    rePart_complexifyAmbientOp, imPart_complexifyAmbientOp,
    rePart_complexifyAmbientOp, imPart_complexifyAmbientOp]
  have hs : ∀ u v : ambientChainSpace V q, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ := fun u v ↦ hT u v
  rw [hs (rePart x) (rePart y), hs (imPart x) (imPart y),
    hs (rePart x) (imPart y), hs (imPart x) (rePart y)]

/-- Complexifying a positive semidefinite real operator yields a positive semidefinite complex
operator. -/
theorem isPositive_complexifyAmbientOp
    {T : ambientChainSpace V q →L[ℝ] ambientChainSpace V q}
    (hT : T.IsPositive) : (complexifyAmbientOp T).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff'] at hT ⊢
  refine ⟨isSelfAdjoint_complexifyAmbientOp hT.1, fun x ↦ ?_⟩
  rw [complex_inner_eq_re_im, rePart_complexifyAmbientOp, imPart_complexifyAmbientOp,
    Complex.nonneg_iff]
  have hs : ∀ u v : ambientChainSpace V q, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT.1
  have him : ⟪T (rePart x), imPart x⟫_ℝ - ⟪T (imPart x), rePart x⟫_ℝ = 0 := by
    rw [hs (rePart x) (imPart x), real_inner_comm (rePart x) (T (imPart x)), sub_self]
  constructor
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    exact add_nonneg (hT.2 (rePart x)) (hT.2 (imPart x))
  · simp [him]

private noncomputable def mkComplex (u v : ambientChainSpace V q) :
    complexAmbientChainSpace V q :=
  ⟨fun c ↦ (u c : ℂ) + Complex.I * (v c : ℂ), Memℓp.all _⟩

private lemma rePart_mkComplex (u v : ambientChainSpace V q) :
    rePart (mkComplex u v) = u := by
  ext c
  change ((u c : ℂ) + Complex.I * (v c : ℂ)).re = u c
  simp

private lemma imPart_mkComplex (u v : ambientChainSpace V q) :
    imPart (mkComplex u v) = v := by
  ext c
  change ((u c : ℂ) + Complex.I * (v c : ℂ)).im = v c
  simp

private lemma mkComplex_rePart_imPart (z : complexAmbientChainSpace V q) :
    mkComplex (rePart z) (imPart z) = z := by
  ext c
  change ((z c).re : ℂ) + Complex.I * ((z c).im : ℂ) = z c
  apply Complex.ext <;> simp

/-- Complexification preserves kernel dimension: `dim_ℂ ker(T_ℂ) = dim_ℝ ker(T)`. -/
theorem finrank_ker_complexifyAmbientOp
    (T : ambientChainSpace V q →L[ℝ] ambientChainSpace V q) :
    Module.finrank ℂ (LinearMap.ker (complexifyAmbientOp T).toLinearMap) =
      Module.finrank ℝ (LinearMap.ker T.toLinearMap) := by
  have : FiniteDimensional ℂ (complexAmbientChainSpace V q) :=
    finiteDimensional_complexAmbientChainSpace V q
  have hmem : ∀ z : complexAmbientChainSpace V q,
      z ∈ LinearMap.ker (complexifyAmbientOp T).toLinearMap ↔
        rePart z ∈ LinearMap.ker T.toLinearMap ∧ imPart z ∈ LinearMap.ker T.toLinearMap := by
    intro z
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    constructor
    · intro hz
      have hre : T (rePart z) = 0 := by
        rw [← rePart_complexifyAmbientOp, hz]; ext c; exact Complex.zero_re
      have him : T (imPart z) = 0 := by
        rw [← imPart_complexifyAmbientOp, hz]; ext c; exact Complex.zero_im
      exact ⟨hre, him⟩
    · rintro ⟨hre, him⟩
      ext c
      rw [complexifyAmbientOp_apply]
      change (T (rePart z) c : ℂ) + Complex.I * (T (imPart z) c : ℂ) = 0
      rw [hre, him]; simp
  have he : ∀ {n : ℕ} (b : LinearMap.ker T.toLinearMap ≃ₗ[ℝ] (Fin n → ℝ)),
      Nonempty (LinearMap.ker (complexifyAmbientOp T).toLinearMap ≃ₗ[ℂ] (Fin n → ℂ)) := by
    intro n b
    let toKerRe : LinearMap.ker (complexifyAmbientOp T).toLinearMap →
        LinearMap.ker T.toLinearMap :=
      fun z ↦ ⟨rePart z.1, ((hmem z.1).mp z.2).1⟩
    let toKerIm : LinearMap.ker (complexifyAmbientOp T).toLinearMap →
        LinearMap.ker T.toLinearMap :=
      fun z ↦ ⟨imPart z.1, ((hmem z.1).mp z.2).2⟩
    refine ⟨{
      toFun := fun z i ↦ (b (toKerRe z) i : ℂ) + Complex.I * (b (toKerIm z) i : ℂ)
      invFun := fun f ↦
        ⟨mkComplex (b.symm (fun i ↦ (f i).re)).1 (b.symm (fun i ↦ (f i).im)).1,
          (hmem _).mpr ⟨by rw [rePart_mkComplex]; exact (b.symm _).2,
            by rw [imPart_mkComplex]; exact (b.symm _).2⟩⟩
      map_add' := fun z w ↦ by
        ext i
        have hre : toKerRe (z + w) = toKerRe z + toKerRe w := Subtype.ext (rePart_add z.1 w.1)
        have him : toKerIm (z + w) = toKerIm z + toKerIm w := Subtype.ext (imPart_add z.1 w.1)
        change (b (toKerRe (z + w)) i : ℂ) + Complex.I * (b (toKerIm (z + w)) i : ℂ) =
          ((b (toKerRe z) i : ℂ) + Complex.I * (b (toKerIm z) i : ℂ)) +
            ((b (toKerRe w) i : ℂ) + Complex.I * (b (toKerIm w) i : ℂ))
        rw [hre, him, map_add, map_add, Pi.add_apply, Pi.add_apply,
          Complex.ofReal_add, Complex.ofReal_add]
        ring
      map_smul' := fun a z ↦ by
        ext i
        have hre : toKerRe (a • z) = a.re • toKerRe z - a.im • toKerIm z :=
          Subtype.ext (rePart_smul a z.1)
        have him : toKerIm (a • z) = a.re • toKerIm z + a.im • toKerRe z :=
          Subtype.ext (imPart_smul a z.1)
        change (b (toKerRe (a • z)) i : ℂ) + Complex.I * (b (toKerIm (a • z)) i : ℂ) =
          a * ((b (toKerRe z) i : ℂ) + Complex.I * (b (toKerIm z) i : ℂ))
        rw [hre, him, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        apply Complex.ext <;> simp
      left_inv := fun z ↦ by
        apply Subtype.ext
        have hre : (fun i ↦ ((b (toKerRe z) i : ℂ) + Complex.I * (b (toKerIm z) i : ℂ)).re) =
            b (toKerRe z) := by ext i; simp
        have him : (fun i ↦ ((b (toKerRe z) i : ℂ) + Complex.I * (b (toKerIm z) i : ℂ)).im) =
            b (toKerIm z) := by ext i; simp
        dsimp only
        rw [hre, him, b.symm_apply_apply, b.symm_apply_apply]
        exact mkComplex_rePart_imPart z.1
      right_inv := fun f ↦ by
        ext i
        have hre : ∀ (u v : LinearMap.ker T.toLinearMap) (hm),
            toKerRe ⟨mkComplex u.1 v.1, hm⟩ = u := fun _ _ _ ↦ Subtype.ext (rePart_mkComplex _ _)
        have him : ∀ (u v : LinearMap.ker T.toLinearMap) (hm),
            toKerIm ⟨mkComplex u.1 v.1, hm⟩ = v := fun _ _ _ ↦ Subtype.ext (imPart_mkComplex _ _)
        dsimp only
        rw [hre, him, b.apply_symm_apply, b.apply_symm_apply]
        apply Complex.ext <;> simp }⟩
  obtain ⟨e⟩ := he (Module.finBasis ℝ (LinearMap.ker T.toLinearMap)).equivFun
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- Complexifying the extended Hodge Laplacian preserves the Betti number as the complex
dimension of its zero-mode space (Proposition 1 over `ℂ`). -/
theorem finrank_ker_complexify_extendedHodgeLaplacian [LinearOrder V]
    (K : AbstractSimplicialComplex V) (q : ℕ) :
    Module.finrank ℂ (LinearMap.ker (complexifyAmbientOp (extendedHodgeLaplacian K q)).toLinearMap)
      = K.bettiNumber ℝ q := by
  rw [finrank_ker_complexifyAmbientOp, ← zeroModeSpace_def, finrank_zeroModeSpace]

/-- Complexification preserves `C^r` regularity of real-parameterized operator families. -/
theorem contDiffOn_complexifyAmbientOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {r : WithTop ℕ∞}
    {f : E → (ambientChainSpace V q →L[ℝ] ambientChainSpace V q)}
    (hf : ContDiffOn ℝ r f U) :
    ContDiffOn ℝ r (fun x ↦ complexifyAmbientOp (f x)) U := by
  let L : (ambientChainSpace V q →L[ℝ] ambientChainSpace V q) →L[ℝ]
      (complexAmbientChainSpace V q →L[ℂ] complexAmbientChainSpace V q) :=
    LinearMap.toContinuousLinearMap
      { toFun := complexifyAmbientOp
        map_add' := fun S T ↦ by
          ext z c; simp only [complexifyAmbientOp_apply, add_apply,
            lp.coeFn_add, Pi.add_apply, Complex.ofReal_add]; ring
        map_smul' := fun a T ↦ by
          ext z c; simp only [complexifyAmbientOp_apply, smul_apply,
            lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
            Complex.real_smul]; ring }
  exact L.contDiff.comp_contDiffOn hf

/-- The complexified smooth Hodge-type operator is self-adjoint on `complexAmbientChainSpace`. -/
theorem isSelfAdjoint_complexify_smoothHodgeOp [LinearOrder V] (μ : ℝ)
    (w : ∀ n, (⊤ : AbstractSimplicialComplex V).RealizationCell n → ℝ) (q : ℕ) :
    IsSelfAdjoint (complexifyAmbientOp (smoothHodgeOp μ w q)) :=
  isSelfAdjoint_complexifyAmbientOp (isSelfAdjoint_smoothHodgeOp μ w q)

/-- For `μ ≥ 0` and weights `w q c ≤ 1`, the complexified smooth Hodge-type operator is positive
semidefinite on `complexAmbientChainSpace`. -/
theorem isPositive_complexify_smoothHodgeOp [LinearOrder V] {μ : ℝ}
    {w : ∀ n, (⊤ : AbstractSimplicialComplex V).RealizationCell n → ℝ} {q : ℕ}
    (hμ : 0 ≤ μ) (hw : ∀ c, w q c ≤ 1) :
    (complexifyAmbientOp (smoothHodgeOp μ w q)).IsPositive :=
  isPositive_complexifyAmbientOp (isPositive_smoothHodgeOp hμ hw)

/-- Under the sigmoid activation model with `C^r` thresholds, the complexified smooth Hodge-type
operator is `C^r` on `U ⊂ ℝ × Λ`, directly feeding the Riesz projection and bundle framework of
Sections 3.2–3.5. -/
theorem contDiffOn_complexify_smoothHodgeOp_sigmoid [LinearOrder V]
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {U : Set (ℝ × Λ)} {r : WithTop ℕ∞} (ε μ : ℝ)
    (thresh : ∀ n, (⊤ : AbstractSimplicialComplex V).RealizationCell n → Λ → ℝ) (q : ℕ)
    (hthresh : ∀ n c, ContDiffOn ℝ r (fun x : ℝ × Λ ↦ thresh n c x.2) U) :
    ContDiffOn ℝ r
      (fun x ↦ complexifyAmbientOp (smoothHodgeOp μ
        (fun n c ↦ smoothActivationWeight (sigmoidActivation ε) (thresh n) c x) q)) U :=
  contDiffOn_complexifyAmbientOp (contDiffOn_smoothHodgeOp_sigmoid ε μ thresh q hthresh)

end ComplexificationBridge

end Papers.arxiv_2605_28326
