module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungbae Chun, "The Geometric Cost of
   Normalization: Affine Bounds on the Bayesian Complexity of Neural Networks", arXiv:2603.27432
   (v1), https://arxiv.org/abs/2603.27432v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_27432.NormalizationGeometry
public import Papers.arxiv_2603_27432.SymmetrySpace
public import PaperLib.Statistics.Bayesian.SingularLearning.Quadratic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Symmetry-Induced RLCT Reduction and Normalization Bayesian Complexity Bounds

Formalizes the local learning coefficient (RLCT) reduction theorems and architectural corollaries
from Sungbae Chun, *"The Geometric Cost of Normalization: Affine Bounds on the Bayesian Complexity
of Neural Networks"* (`arXiv:2603.27432v1`, compiled `.tex` labels `lem:symmetry_llc`,
`cor:llc_drop`, `cor:additivity`, `cor:affine_llc`, `prop:simplex_duality`, `conj:postln`, and
`sec:curvature`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Coordinate flattening & expected squared loss**: `matrixCoordEquiv`, `affineCoordEquiv`,
   trace identity `expectedSquaredLoss_eq_trace`, symmetry invariance
   `expectedSquaredLoss_add_left_of_mem_symmetrySpace`, and span non-degeneracy
   `IsNonDegenerateOnSpan`.
2. **Exact quadratic local RLCT (`hasLocalRLCTAt_expectedSquaredLoss`)**: orthogonal splitting of
   `ℝ^d` into `span ℝ ℳ` and `(span ℝ ℳ)ᗮ` yields exact local RLCT `m * finrank (span ℝ ℳ) / 2`
   and multiplicity `1`.
3. **Symmetry-Induced RLCT Reduction (`lem:symmetry_llc`, `symmetryInducedRLCTReduction`)**:
   combines the free symmetry action, zero-loss manifold codimension, and local RLCT formula to
   obtain `Δλ = m * (d - finrank (span ℝ ℳ)) / 2`.
4. **Normalization, affine, simplex, and curvature corollaries**: `llcDrop_normalization`,
   `llcDrop_layerNorm` (`Δλ = m / 2`), `llcDrop_rmsNorm` (`Δλ = 0`),
   `WrLLCSingleLayerReductionHypothesis` & `wrLLC_layerwise_additivity`, `affineLLCDrop`,
   `simplexBiasDuality_linear` & `simplexBiasDuality_affine`, `PostLayerNormSmuggledBiasConjecture`,
   and `gaussianBump_binary_rlct_threshold`.
-/

public section

namespace Papers.arxiv_2603_27432

open ProbabilityTheory PaperLib.ProbabilityTheory
open scoped BigOperators Matrix

/-! ### 1. Coordinate Flattening and Quadratic Expected Squared Loss -/

section QuadraticExpectedLoss

/-- Linear equivalence flattening an `m × d` real matrix into `Fin m × Fin d → ℝ`. -/
def matrixCoordEquiv (m d : ℕ) : Matrix (Fin m) (Fin d) ℝ ≃ₗ[ℝ] (Fin m × Fin d → ℝ) where
  toFun W p := W p.1 p.2
  invFun z := Matrix.of fun i j ↦ z (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := by ext i j; rfl
  right_inv _ := by ext ⟨i, j⟩; rfl

/-- Evaluation of `matrixCoordEquiv` at `(i, j)`. -/
@[simp]
theorem matrixCoordEquiv_apply (m d : ℕ) (W : Matrix (Fin m) (Fin d) ℝ) (p : Fin m × Fin d) :
    matrixCoordEquiv m d W p = W p.1 p.2 := by
  unfold matrixCoordEquiv; rfl

/-- Entry `(i, j)` of `(matrixCoordEquiv m d).symm z`. -/
@[simp]
theorem matrixCoordEquiv_symm_apply (m d : ℕ) (z : Fin m × Fin d → ℝ) (i : Fin m) (j : Fin d) :
    (matrixCoordEquiv m d).symm z i j = z (i, j) := by
  unfold matrixCoordEquiv; rfl

/-- Linear equivalence flattening `(W, b)` into homogeneous coordinates `Fin m × Fin (d + 1) → ℝ`,
placing `b i` in the final column `Fin.last d`. -/
def affineCoordEquiv (m d : ℕ) :
    (Matrix (Fin m) (Fin d) ℝ × (Fin m → ℝ)) ≃ₗ[ℝ] (Fin m × Fin (d + 1) → ℝ) where
  toFun wb p := Fin.lastCases (wb.2 p.1) (fun k ↦ wb.1 p.1 k) p.2
  invFun z := (Matrix.of fun i k ↦ z (i, k.castSucc), fun i ↦ z (i, Fin.last d))
  map_add' _ _ := by ext ⟨i, j⟩; refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp
  map_smul' _ _ := by ext ⟨i, j⟩; refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp
  left_inv _ := by refine Prod.ext ?_ ?_ <;> [ext i k; ext i] <;> simp
  right_inv _ := by ext ⟨i, j⟩; refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp

/-- Evaluation of `affineCoordEquiv` at `(i, j)`. -/
@[simp]
theorem affineCoordEquiv_apply (m d : ℕ)
    (wb : Matrix (Fin m) (Fin d) ℝ × (Fin m → ℝ)) (p : Fin m × Fin (d + 1)) :
    affineCoordEquiv m d wb p = Fin.lastCases (wb.2 p.1) (fun k ↦ wb.1 p.1 k) p.2 := by
  unfold affineCoordEquiv; rfl

/-- Unfolding of `(affineCoordEquiv m d).symm z`. -/
@[simp]
theorem affineCoordEquiv_symm_apply (m d : ℕ) (z : Fin m × Fin (d + 1) → ℝ) :
    (affineCoordEquiv m d).symm z =
      (Matrix.of fun i k ↦ z (i, k.castSucc), fun i ↦ z (i, Fin.last d)) := by
  unfold affineCoordEquiv; rfl

/-- Expected squared loss `L(W) = ∑ i, ⟪(W - W_star) i, Sigma *ᵥ (W - W_star) i⟫` (`Section 2.4`,
`Theorem 1`). -/
def expectedSquaredLoss {m d : ℕ} (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (W_star W : Matrix (Fin m) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin m, dotProduct ((W - W_star) i) (Sigma.mulVec ((W - W_star) i))

/-- Definitional unfolding of `expectedSquaredLoss`. -/
lemma expectedSquaredLoss_def {m d : ℕ} (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (W_star W : Matrix (Fin m) (Fin d) ℝ) :
    expectedSquaredLoss Sigma W_star W =
      ∑ i : Fin m, dotProduct ((W - W_star) i) (Sigma.mulVec ((W - W_star) i)) := by
  unfold expectedSquaredLoss; rfl

/-- Trace identity `expectedSquaredLoss Sigma W_star W = tr((W - W_star) * Sigma * (W - W_star)ᵀ)`
(`Section 2.4`, `Theorem 1`). -/
theorem expectedSquaredLoss_eq_trace {m d : ℕ} (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (W_star W : Matrix (Fin m) (Fin d) ℝ) :
    expectedSquaredLoss Sigma W_star W = Matrix.trace ((W - W_star) * Sigma * (W - W_star)ᵀ) := by
  let ΔW := W - W_star
  change (∑ i : Fin m, dotProduct (ΔW i) (Sigma.mulVec (ΔW i))) =
    Matrix.trace (ΔW * Sigma * ΔWᵀ)
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Non-degeneracy of a symmetric input second-moment matrix `Sigma` on `Submodule.span ℝ ℳ`
(`Section 2.4`, `Theorem 1`). -/
def IsNonDegenerateOnSpan {d : ℕ} (ℳ : Set (Fin d → ℝ)) (Sigma : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Sigma.IsSymm ∧ (∀ u : Fin d → ℝ, (∀ x ∈ ℳ, dotProduct u x = 0) → Sigma.mulVec u = 0) ∧
    (∀ v ∈ Submodule.span ℝ ℳ, v ≠ 0 → 0 < dotProduct v (Sigma.mulVec v))

/-- Definitional unfolding of `IsNonDegenerateOnSpan`. -/
lemma isNonDegenerateOnSpan_def {d : ℕ} (ℳ : Set (Fin d → ℝ)) (Sigma : Matrix (Fin d) (Fin d) ℝ) :
    IsNonDegenerateOnSpan ℳ Sigma =
      (Sigma.IsSymm ∧ (∀ u : Fin d → ℝ, (∀ x ∈ ℳ, dotProduct u x = 0) → Sigma.mulVec u = 0) ∧
        (∀ v ∈ Submodule.span ℝ ℳ, v ≠ 0 → 0 < dotProduct v (Sigma.mulVec v))) := by
  unfold IsNonDegenerateOnSpan; rfl

/-- Characterization of `IsNonDegenerateOnSpan`. -/
theorem isNonDegenerateOnSpan_iff {d : ℕ} {ℳ : Set (Fin d → ℝ)} {Sigma : Matrix (Fin d) (Fin d) ℝ} :
    IsNonDegenerateOnSpan ℳ Sigma ↔
      Sigma.IsSymm ∧ (∀ u : Fin d → ℝ, (∀ x ∈ ℳ, dotProduct u x = 0) → Sigma.mulVec u = 0) ∧
        (∀ v ∈ Submodule.span ℝ ℳ, v ≠ 0 → 0 < dotProduct v (Sigma.mulVec v)) :=
  Iff.rfl

/-- Standard full-rank isotropic covariance matrix `I_d` (`Section 2.4`). -/
def fullRankCovariance (d : ℕ) : Matrix (Fin d) (Fin d) ℝ := 1

/-- Definitional unfolding of `fullRankCovariance`. -/
lemma fullRankCovariance_def (d : ℕ) : fullRankCovariance d = (1 : Matrix (Fin d) (Fin d) ℝ) := by
  unfold fullRankCovariance; rfl

/-- The identity covariance `fullRankCovariance d` is non-degenerate on any spanning set `ℳ`. -/
theorem isNonDegenerateOnSpan_fullRank {d : ℕ} {ℳ : Set (Fin d → ℝ)}
    (hspan : Submodule.span ℝ ℳ = ⊤) : IsNonDegenerateOnSpan ℳ (fullRankCovariance d) := by
  refine ⟨Matrix.isSymm_one, fun u hu ↦ ?_, fun v _ hv ↦ ?_⟩
  · have horth : ∀ y ∈ Submodule.span ℝ ℳ, dotProduct u y = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem z hz => exact hu z hz
      | zero => exact dotProduct_zero u
      | add a b _ _ iha ihb => rw [dotProduct_add, iha, ihb, add_zero]
      | smul c a _ iha => rw [dotProduct_smul, iha, smul_zero]
    have hu_mem : u ∈ Submodule.span ℝ ℳ := by rw [hspan]; trivial
    have hu0 : u = 0 := by
      ext i
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (u j)).mp
        (horth u hu_mem)
      exact mul_self_eq_zero.mp (hsq i (Finset.mem_univ i))
    rw [hu0, Matrix.mulVec_zero]
  · rw [fullRankCovariance_def, Matrix.one_mulVec]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    exact lt_of_lt_of_le (mul_self_pos.mpr hi₀)
      (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i₀))

private lemma dotProduct_mulVec_symm {d : ℕ} {Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : Sigma.IsSymm) (u v : Fin d → ℝ) :
    dotProduct u (Sigma.mulVec v) = dotProduct (Sigma.mulVec u) v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm.eq]

/-- Adding a symmetry perturbation `U ∈ symmetrySpace m ℳ` leaves `expectedSquaredLoss`
invariant when `Sigma` is supported on `span ℝ ℳ` (`Section 2.4`, `Theorem 1`). -/
theorem expectedSquaredLoss_add_left_of_mem_symmetrySpace {m d : ℕ} {ℳ : Set (Fin d → ℝ)}
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : IsNonDegenerateOnSpan ℳ Sigma)
    (W_star W : Matrix (Fin m) (Fin d) ℝ) {U : Matrix (Fin m) (Fin d) ℝ}
    (hU : U ∈ symmetrySpace m ℳ) :
    expectedSquaredLoss Sigma W_star (W + U) = expectedSquaredLoss Sigma W_star W := by
  simp only [expectedSquaredLoss_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hUi_null : Sigma.mulVec (U i) = 0 := by
    refine hSigma.2.1 (U i) fun x hx ↦ ?_
    simpa [Matrix.mulVec] using congr_fun (mem_symmetrySpace_iff.mp hU x hx) i
  have hsymm_cross : dotProduct (U i) (Sigma.mulVec ((W - W_star) i)) = 0 := by
    rw [dotProduct_mulVec_symm hSigma.1, hUi_null, zero_dotProduct]
  have hrow : (W + U - W_star) i = (W - W_star) i + U i := by ext j; simp [add_sub_right_comm]
  rw [hrow, Matrix.mulVec_add, hUi_null, add_zero, add_dotProduct, hsymm_cross, add_zero]

end QuadraticExpectedLoss

/-! ### 2. Core Quadratic Local RLCT Theorem -/

section CoreQuadraticRLCT

/-- Orthogonal-splitting coordinate equivalence on `Fin d → ℝ` aligned with `Submodule.span ℝ ℳ`
and its orthogonal complement in `EuclideanSpace ℝ (Fin d)`. -/
private theorem exists_spanOrthSplitting {d : ℕ} {ℳ : Set (Fin d → ℝ)}
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : IsNonDegenerateOnSpan ℳ Sigma) :
    ∃ (ψ : (Fin (Module.finrank ℝ (Submodule.span ℝ ℳ)) ⊕
          Fin (d - Module.finrank ℝ (Submodule.span ℝ ℳ)) → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))
      (G : Matrix (Fin (Module.finrank ℝ (Submodule.span ℝ ℳ)))
          (Fin (Module.finrank ℝ (Submodule.span ℝ ℳ))) ℝ),
      G.PosDef ∧
      ∀ w, dotProduct (ψ w) (Sigma.mulVec (ψ w)) =
        dotProduct (w ∘ Sum.inl) (G.mulVec (w ∘ Sum.inl)) := by
  let d_s := Module.finrank ℝ (Submodule.span ℝ ℳ)
  let eLp : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] (Fin d → ℝ) := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.map (eLp.symm : (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (Submodule.span ℝ ℳ)
  have hfinS : Module.finrank ℝ S = d_s :=
    (eLp.symm.submoduleMap (Submodule.span ℝ ℳ)).finrank_eq.symm
  have hfinTot : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
    rw [eLp.finrank_eq, Module.finrank_fin_fun]
  have hfinOrth : Module.finrank ℝ Sᗮ = d - d_s := by
    have hsum := Submodule.finrank_add_finrank_orthogonal S; omega
  let b₁ : OrthonormalBasis (Fin d_s) ℝ S := (stdOrthonormalBasis ℝ S).reindex (finCongr hfinS)
  let b₂ : OrthonormalBasis (Fin (d - d_s)) ℝ Sᗮ :=
    (stdOrthonormalBasis ℝ Sᗮ).reindex (finCongr hfinOrth)
  let splitSum :
      (Fin d_s ⊕ Fin (d - d_s) → ℝ) ≃ₗ[ℝ] (Fin d_s → ℝ) × (Fin (d - d_s) → ℝ) :=
    { toFun := fun w ↦ (w ∘ Sum.inl, w ∘ Sum.inr)
      invFun := fun p ↦ Sum.elim p.1 p.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun w ↦ by ext s; rcases s with k | l <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let ψ : (Fin d_s ⊕ Fin (d - d_s) → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    (splitSum.trans (b₁.toBasis.equivFun.symm.prodCongr b₂.toBasis.equivFun.symm)).trans
      ((Submodule.prodEquivOfIsCompl S Sᗮ (Submodule.isCompl_orthogonal S)).trans eLp)
  have hdecomp : ∀ w, ∃ v₁ v₂ : Fin d → ℝ,
      ψ w = v₁ + v₂ ∧ v₁ ∈ Submodule.span ℝ ℳ ∧
      (∀ x ∈ ℳ, dotProduct v₂ x = 0) ∧ (v₁ = 0 ↔ w ∘ Sum.inl = 0) := by
    intro w
    let u₁ : S := b₁.toBasis.equivFun.symm (w ∘ Sum.inl)
    let u₂ : Sᗮ := b₂.toBasis.equivFun.symm (w ∘ Sum.inr)
    refine ⟨eLp u₁.1, eLp u₂.1, map_add eLp u₁.1 u₂.1, ?_, ?_, ?_⟩
    · rcases Submodule.mem_map.mp u₁.2 with ⟨y, hy, hy_eq⟩
      have hy' : eLp u₁.1 = y := by rw [← hy_eq]; exact eLp.apply_symm_apply y
      rwa [hy']
    · intro x hx
      have hxS : eLp.symm x ∈ S := Submodule.mem_map_of_mem (Submodule.subset_span hx)
      have hinner : inner ℝ (eLp.symm x) u₂.1 = 0 :=
        Submodule.inner_right_of_mem_orthogonal hxS u₂.2
      have heLp_symm : (eLp.symm x).ofLp = x := rfl
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, heLp_symm] at hinner
      exact hinner
    · refine ⟨fun hv₁ ↦ ?_, fun hwinl ↦ ?_⟩
      · have hu₁ : u₁ = 0 := Subtype.ext (eLp.injective (hv₁.trans (map_zero eLp).symm))
        exact (LinearEquiv.map_eq_zero_iff b₁.toBasis.equivFun.symm).mp hu₁
      · have hu₁ : u₁ = 0 := by dsimp [u₁]; rw [hwinl, map_zero]
        rw [hu₁, Submodule.coe_zero, map_zero]
  let e : Fin d_s → (Fin d → ℝ) := fun k ↦ ψ (Sum.elim (Pi.single k 1) 0)
  let G : Matrix (Fin d_s) (Fin d_s) ℝ :=
    Matrix.of fun k₁ k₂ ↦ dotProduct (e k₁) (Sigma.mulVec (e k₂))
  have hquad : ∀ w, dotProduct (ψ w) (Sigma.mulVec (ψ w)) =
      dotProduct (w ∘ Sum.inl) (G.mulVec (w ∘ Sum.inl)) := by
    intro w
    have hact : ψ (Sum.elim (w ∘ Sum.inl) 0) = ∑ k : Fin d_s, (w ∘ Sum.inl) k • e k := by
      have hsum_w : (Sum.elim (w ∘ Sum.inl) (0 : Fin (d - d_s) → ℝ)) =
          ∑ k : Fin d_s, (w ∘ Sum.inl) k • Sum.elim (Pi.single k (1 : ℝ)) 0 := by
        ext s; rcases s with k | l <;> simp [Finset.sum_apply, Pi.single_apply]
      rw [hsum_w, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ map_smul ψ _ _
    have hsplit : ψ w = ψ (Sum.elim (w ∘ Sum.inl) 0) + ψ (Sum.elim 0 (w ∘ Sum.inr)) := by
      rw [← map_add]; congr 1; ext s; rcases s with k | l <;> simp
    obtain ⟨_, u₂, heq_inr, _, hu₂_orth, hu₁_zero⟩ := hdecomp (Sum.elim 0 (w ∘ Sum.inr))
    have hnull_inr : Sigma.mulVec (ψ (Sum.elim 0 (w ∘ Sum.inr))) = 0 := by
      rw [heq_inr, hu₁_zero.mpr rfl, zero_add]; exact hSigma.2.1 u₂ hu₂_orth
    have horth_inr : dotProduct (ψ (Sum.elim 0 (w ∘ Sum.inr)))
        (Sigma.mulVec (ψ (Sum.elim (w ∘ Sum.inl) 0))) = 0 := by
      rw [dotProduct_mulVec_symm hSigma.1, hnull_inr, zero_dotProduct]
    calc
      dotProduct (ψ w) (Sigma.mulVec (ψ w))
        = dotProduct (ψ (Sum.elim (w ∘ Sum.inl) 0) + ψ (Sum.elim 0 (w ∘ Sum.inr)))
            (Sigma.mulVec (ψ (Sum.elim (w ∘ Sum.inl) 0) + ψ (Sum.elim 0 (w ∘ Sum.inr)))) := by
          rw [hsplit]
      _ = dotProduct (ψ (Sum.elim (w ∘ Sum.inl) 0))
            (Sigma.mulVec (ψ (Sum.elim (w ∘ Sum.inl) 0))) := by
          rw [Matrix.mulVec_add, hnull_inr, add_zero, add_dotProduct, horth_inr, add_zero]
      _ = dotProduct (∑ k : Fin d_s, (w ∘ Sum.inl) k • e k)
            (Sigma.mulVec (∑ k : Fin d_s, (w ∘ Sum.inl) k • e k)) := by rw [hact]
      _ = ∑ k₁ : Fin d_s, ∑ k₂ : Fin d_s,
            (w ∘ Sum.inl) k₁ * (dotProduct (e k₁) (Sigma.mulVec (e k₂)) * (w ∘ Sum.inl) k₂) := by
          simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, sum_dotProduct, dotProduct_sum,
            smul_dotProduct, dotProduct_smul, smul_eq_mul]
          refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
          rw [dotProduct_mulVec_symm hSigma.1, dotProduct_comm (Sigma.mulVec (e k₂)) (e k₁)]
          ring
      _ = dotProduct (w ∘ Sum.inl) (G.mulVec (w ∘ Sum.inl)) := by
          simp only [dotProduct, Matrix.mulVec, G, Matrix.of_apply, Finset.mul_sum]
  refine ⟨ψ, G, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun u hu ↦ ?_, hquad⟩
  · ext k₁ k₂
    simp only [Matrix.conjTranspose_apply, star_trivial, G, Matrix.of_apply]
    rw [dotProduct_mulVec_symm hSigma.1, dotProduct_comm]
  · simp only [star_trivial]
    have hq := hquad (Sum.elim u 0)
    change dotProduct (ψ (Sum.elim u 0)) (Sigma.mulVec (ψ (Sum.elim u 0))) =
      dotProduct u (G.mulVec u) at hq
    rw [← hq]
    obtain ⟨v₁, v₂, heq, hv₁, hv₂_orth, hv₁_zero⟩ := hdecomp (Sum.elim u 0)
    have hnull : Sigma.mulVec v₂ = 0 := hSigma.2.1 v₂ hv₂_orth
    have horth : dotProduct v₂ (Sigma.mulVec v₁) = 0 := by
      rw [dotProduct_mulVec_symm hSigma.1, hnull, zero_dotProduct]
    rw [heq, Matrix.mulVec_add, hnull, add_zero, add_dotProduct, horth, add_zero]
    exact hSigma.2.2 v₁ hv₁ fun h0 ↦ hu (hv₁_zero.mp h0)

private def liftCoordEquiv (m α β γ : ℕ) (ψ : (Fin α ⊕ Fin β → ℝ) ≃ₗ[ℝ] (Fin γ → ℝ)) :
    ((Fin m × Fin α) ⊕ (Fin m × Fin β) → ℝ) ≃ₗ[ℝ] (Fin m × Fin γ → ℝ) where
  toFun z p := ψ (Sum.elim (fun k ↦ z (Sum.inl (p.1, k))) (fun l ↦ z (Sum.inr (p.1, l)))) p.2
  invFun y s := match s with
    | Sum.inl (i, k) => ψ.symm (fun j ↦ y (i, j)) (Sum.inl k)
    | Sum.inr (i, l) => ψ.symm (fun j ↦ y (i, j)) (Sum.inr l)
  map_add' z₁ z₂ := by
    ext ⟨i, j⟩
    have hsum : (Sum.elim (fun k ↦ (z₁ + z₂) (Sum.inl (i, k)))
        (fun l ↦ (z₁ + z₂) (Sum.inr (i, l)))) =
      (Sum.elim (fun k ↦ z₁ (Sum.inl (i, k))) (fun l ↦ z₁ (Sum.inr (i, l)))) +
        (Sum.elim (fun k ↦ z₂ (Sum.inl (i, k))) (fun l ↦ z₂ (Sum.inr (i, l)))) := by
      ext s; rcases s with k | l <;> rfl
    rw [hsum, map_add]; rfl
  map_smul' c z := by
    ext ⟨i, j⟩
    have hsmul : (Sum.elim (fun k ↦ (c • z) (Sum.inl (i, k)))
        (fun l ↦ (c • z) (Sum.inr (i, l)))) =
      c • (Sum.elim (fun k ↦ z (Sum.inl (i, k))) (fun l ↦ z (Sum.inr (i, l)))) := by
      ext s; rcases s with k | l <;> rfl
    rw [hsmul, map_smul]; rfl
  left_inv z := by ext s; rcases s with ⟨i, k⟩ | ⟨i, l⟩ <;> simp
  right_inv y := by
    ext ⟨i, j⟩; dsimp only
    have hrow : (Sum.elim (fun k ↦ ψ.symm (fun r ↦ y (i, r)) (Sum.inl k))
        (fun l ↦ ψ.symm (fun r ↦ y (i, r)) (Sum.inr l))) = ψ.symm (fun r ↦ y (i, r)) := by
      ext s; rcases s with k | l <;> rfl
    rw [hrow, LinearEquiv.apply_symm_apply]

private def blockDiagMatrix (m α : ℕ) (G : Matrix (Fin α) (Fin α) ℝ) :
    Matrix (Fin m × Fin α) (Fin m × Fin α) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then G p.2 q.2 else 0

private lemma dotProduct_blockDiagMatrix_mulVec (m α : ℕ) (G : Matrix (Fin α) (Fin α) ℝ)
    (ξ : Fin m × Fin α → ℝ) :
    dotProduct ξ ((blockDiagMatrix m α G).mulVec ξ) =
      ∑ i : Fin m, dotProduct (fun k ↦ ξ (i, k)) (G.mulVec (fun k ↦ ξ (i, k))) := by
  simp only [dotProduct, Matrix.mulVec, blockDiagMatrix, Matrix.of_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ ?_
  congr 1; rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'; simp [hi'.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma blockDiagMatrix_posDef (m α : ℕ) {G : Matrix (Fin α) (Fin α) ℝ} (hG : G.PosDef) :
    (blockDiagMatrix m α G).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun ξ hξ ↦ ?_
  · ext p q
    simp only [Matrix.conjTranspose_apply, star_trivial, blockDiagMatrix, Matrix.of_apply]
    by_cases hpq : p.1 = q.1
    · have hsymm : G q.2 p.2 = G p.2 q.2 := (congr_fun (congr_fun hG.1.eq q.2) p.2).symm
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hpq.symm h,
        ite_eq_left_iff.mpr fun h ↦ absurd hpq h, hsymm]
    · have hqp : q.1 ≠ p.1 := fun h ↦ hpq h.symm
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpq, ite_eq_right_iff.mpr fun h ↦ absurd h hqp]
  · simp only [star_trivial]; rw [dotProduct_blockDiagMatrix_mulVec]
    obtain ⟨⟨i₀, k₀⟩, hne₀⟩ := Function.ne_iff.mp hξ
    have hpos₀ : 0 < dotProduct (fun k ↦ ξ (i₀, k)) (G.mulVec (fun k ↦ ξ (i₀, k))) := by
      simpa [star_trivial] using hG.dotProduct_mulVec_pos fun h ↦ hne₀ (congr_fun h k₀)
    refine lt_of_lt_of_le hpos₀
      (Finset.single_le_sum
        (f := fun i : Fin m ↦ dotProduct (fun k ↦ ξ (i, k)) (G.mulVec (fun k ↦ ξ (i, k))))
        (fun i _ ↦ ?_) (Finset.mem_univ i₀))
    by_cases hrow : (fun k ↦ ξ (i, k)) = 0
    · simp [hrow]
    · exact le_of_lt (by simpa [star_trivial] using hG.dotProduct_mulVec_pos hrow)

/-- Exact local RLCT of the single-layer quadratic expected squared loss at any parameter
matrix `W₀ ∈ zeroLossManifold W_star ℳ`: `λ = m * finrank (span ℝ ℳ) / 2` with multiplicity `1`
(`Section 2.4`, `Theorem 1`). -/
theorem hasLocalRLCTAt_expectedSquaredLoss {m d : ℕ} {ℳ : Set (Fin d → ℝ)}
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : IsNonDegenerateOnSpan ℳ Sigma)
    (W_star : Matrix (Fin m) (Fin d) ℝ) {W₀ : Matrix (Fin m) (Fin d) ℝ}
    (hW₀ : W₀ ∈ zeroLossManifold W_star ℳ) :
    HasLocalRLCTAt (fun z ↦ expectedSquaredLoss Sigma W_star ((matrixCoordEquiv m d).symm z))
      (matrixCoordEquiv m d W₀) ((m * Module.finrank ℝ (Submodule.span ℝ ℳ) : ℝ) / 2) 1 := by
  let d_s := Module.finrank ℝ (Submodule.span ℝ ℳ)
  let K : (Fin m × Fin d → ℝ) → ℝ :=
    fun z ↦ expectedSquaredLoss Sigma W_star ((matrixCoordEquiv m d).symm z)
  let K_shift : (Fin m × Fin d → ℝ) → ℝ :=
    fun y ↦ expectedSquaredLoss Sigma W_star (W_star + (matrixCoordEquiv m d).symm y)
  obtain ⟨ψ, G, hG_pos, hψ_quad⟩ := exists_spanOrthSplitting hSigma
  let Φ := liftCoordEquiv m d_s (d - d_s) d ψ
  have hpos := hasLocalRLCTAt_of_matrixPosDef (blockDiagMatrix_posDef m d_s hG_pos)
  have hcard : ((Fintype.card (Fin m × Fin d_s) : ℝ) / 2) = (m * d_s : ℝ) / 2 := by
    simp [Fintype.card_prod]
  rw [hcard] at hpos
  have hsum := hpos.sum_inl (0 : Fin m × Fin (d - d_s) → ℝ)
  have hzero_elim : Sum.elim (0 : Fin m × Fin d_s → ℝ) (0 : Fin m × Fin (d - d_s) → ℝ) = 0 := by
    ext s; rcases s with p | q <;> rfl
  rw [hzero_elim] at hsum
  have hcard_sum : Fintype.card ((Fin m × Fin d_s) ⊕ (Fin m × Fin (d - d_s))) =
      Fintype.card (Fin m × Fin d) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hd_le : d_s ≤ d := by
      simpa [d_s, Module.finrank_fin_fun] using Submodule.finrank_le (Submodule.span ℝ ℳ)
    rw [← Nat.mul_add]; congr 1; omega
  let eIdx : (Fin m × Fin d_s) ⊕ (Fin m × Fin (d - d_s)) ≃ Fin m × Fin d :=
    Fintype.equivOfCardEq hcard_sum
  have hsum_idx := hsum.comp_equiv eIdx.symm
  have hzero_idx : ((0 : (Fin m × Fin d_s) ⊕ (Fin m × Fin (d - d_s)) → ℝ) ∘ eIdx.symm) = 0 := rfl
  rw [hzero_idx, Equiv.symm_symm] at hsum_idx
  let Φ' : (Fin m × Fin d → ℝ) ≃ₗ[ℝ] (Fin m × Fin d → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ eIdx).trans Φ
  have hcomp_eq : (K_shift ∘ Φ') = fun x ↦
      dotProduct ((x ∘ eIdx) ∘ Sum.inl)
        ((blockDiagMatrix m d_s G).mulVec ((x ∘ eIdx) ∘ Sum.inl)) := by
    funext x; change K_shift (Φ (x ∘ eIdx)) = _
    simp only [K_shift, expectedSquaredLoss_def, add_sub_cancel_left]
    have hquad_sum :
        (∑ i : Fin m, dotProduct (((matrixCoordEquiv m d).symm (Φ (x ∘ eIdx))) i)
          (Sigma.mulVec (((matrixCoordEquiv m d).symm (Φ (x ∘ eIdx))) i))) =
        ∑ i : Fin m, dotProduct (fun k ↦ (x ∘ eIdx) (Sum.inl (i, k)))
          (G.mulVec (fun k ↦ (x ∘ eIdx) (Sum.inl (i, k)))) :=
      Finset.sum_congr rfl fun i _ ↦ by
        dsimp [Φ, liftCoordEquiv]
        exact hψ_quad (Sum.elim (fun k ↦ (x ∘ eIdx) (Sum.inl (i, k)))
          (fun l ↦ (x ∘ eIdx) (Sum.inr (i, l))))
    rw [hquad_sum, dotProduct_blockDiagMatrix_mulVec]; rfl
  have hK_shift_cont : Continuous K_shift := by
    simp only [K_shift, expectedSquaredLoss, dotProduct, Matrix.mulVec, Matrix.sub_apply,
      Matrix.add_apply, matrixCoordEquiv_symm_apply]
    fun_prop
  let eCL : (Fin m × Fin d → ℝ) ≃L[ℝ] (Fin m × Fin d → ℝ) := Φ'.toContinuousLinearEquiv
  have hK_shift_rlct : HasLocalRLCTAt K_shift 0 ((m * d_s : ℝ) / 2) 1 := by
    have hφ0 : eCL 0 = 0 := map_zero eCL
    rw [← hφ0]
    refine HasLocalRLCTAt.of_comp_contDiffAt
      hK_shift_cont.measurable eCL.contDiff.contDiffAt eCL.hasFDerivAt ?_
    change HasLocalRLCTAt (K_shift ∘ Φ') 0 ((m * d_s : ℝ) / 2) 1
    rw [hcomp_eq]; exact hsum_idx
  have hW₀_trans : W₀ ∈ (fun U ↦ W_star + U) '' (symmetrySpace m ℳ) := by
    rwa [← zeroLossManifold_eq_translate W_star ℳ]
  rcases hW₀_trans with ⟨U₀, hU₀, rfl⟩
  rw [← hasLocalRLCTAt_comp_add_right_iff]
  have hshift_eq : (fun y ↦ K (y + matrixCoordEquiv m d (W_star + U₀))) = K_shift := by
    funext y; simp only [K, K_shift, map_add, LinearEquiv.symm_apply_apply]
    have hmat : (matrixCoordEquiv m d).symm y + (W_star + U₀) =
        (W_star + (matrixCoordEquiv m d).symm y) + U₀ := by abel
    rw [hmat]; exact expectedSquaredLoss_add_left_of_mem_symmetrySpace hSigma W_star _ hU₀
  rw [hshift_eq]; exact hK_shift_rlct

/-- Exact value of `localRLCT` for `expectedSquaredLoss` at any
`W₀ ∈ zeroLossManifold W_star ℳ` (`Section 2.4`, `Theorem 1`). -/
theorem localRLCT_expectedSquaredLoss {m d : ℕ} {ℳ : Set (Fin d → ℝ)}
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : IsNonDegenerateOnSpan ℳ Sigma)
    (W_star : Matrix (Fin m) (Fin d) ℝ) {W₀ : Matrix (Fin m) (Fin d) ℝ}
    (hW₀ : W₀ ∈ zeroLossManifold W_star ℳ) :
    localRLCT (fun z ↦ expectedSquaredLoss Sigma W_star ((matrixCoordEquiv m d).symm z))
      (matrixCoordEquiv m d W₀) =
      (m * Module.finrank ℝ (Submodule.span ℝ ℳ) : ℝ) / 2 :=
  (hasLocalRLCTAt_expectedSquaredLoss hSigma W_star hW₀).localRLCT_eq

end CoreQuadraticRLCT

/-! ### 3. Theorem 1: Symmetry-Induced RLCT Reduction (`lem:symmetry_llc`) -/

section SymmetryInducedReduction

/-- RLCT reduction `Δλ = λ₀ - λ` relative to a full-rank baseline `λ₀` (`Section 2.4`,
`Theorem 1`). -/
def rlctDrop (lam₀ lam : ℝ) : ℝ := lam₀ - lam

/-- Definitional unfolding of `rlctDrop`. -/
lemma rlctDrop_def (lam₀ lam : ℝ) : rlctDrop lam₀ lam = lam₀ - lam := by unfold rlctDrop; rfl

/-- Evaluation of `rlctDrop`. -/
@[simp]
theorem rlctDrop_apply (lam₀ lam : ℝ) : rlctDrop lam₀ lam = lam₀ - lam := by unfold rlctDrop; rfl

/-- **Theorem 1 (`lem:symmetry_llc`, Symmetry-Induced RLCT Reduction)**:
Combines `(i)` the free action of `symmetrySpace m ℳ` on `zeroLossManifold W_star ℳ`,
`(ii)` the zero-loss manifold translation and codimension `m * d_s`, and `(iii)` the exact local
RLCT `λ = m * d_s / 2` and RLCT reduction `Δλ = m * (d - d_s) / 2`. -/
theorem symmetryInducedRLCTReduction {m d : ℕ} {ℳ : Set (Fin d → ℝ)}
    {Sigma₀ Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hSigma₀ : IsNonDegenerateOnSpan Set.univ Sigma₀) (hSigma : IsNonDegenerateOnSpan ℳ Sigma)
    (W_star : Matrix (Fin m) (Fin d) ℝ) {W₀ : Matrix (Fin m) (Fin d) ℝ}
    (hW₀ : W₀ ∈ zeroLossManifold W_star ℳ) :
    (∀ {U W : Matrix (Fin m) (Fin d) ℝ},
      U ∈ symmetrySpace m ℳ → W ∈ zeroLossManifold W_star ℳ →
      W + U ∈ zeroLossManifold W_star ℳ ∧ (W + U = W → U = 0)) ∧
    (zeroLossManifold W_star ℳ = (fun U ↦ W_star + U) '' (symmetrySpace m ℳ) ∧
      m * d - Module.finrank ℝ (symmetrySpace m ℳ) =
        m * Module.finrank ℝ (Submodule.span ℝ ℳ)) ∧
    (localRLCT (fun z ↦ expectedSquaredLoss Sigma W_star ((matrixCoordEquiv m d).symm z))
        (matrixCoordEquiv m d W₀) =
      (m * Module.finrank ℝ (Submodule.span ℝ ℳ) : ℝ) / 2 ∧
      rlctDrop
        (localRLCT (fun z ↦ expectedSquaredLoss Sigma₀ W_star ((matrixCoordEquiv m d).symm z))
          (matrixCoordEquiv m d W_star))
        (localRLCT (fun z ↦ expectedSquaredLoss Sigma W_star ((matrixCoordEquiv m d).symm z))
          (matrixCoordEquiv m d W₀)) =
        (m * (d - Module.finrank ℝ (Submodule.span ℝ ℳ)) : ℝ) / 2) := by
  refine ⟨fun hU hW ↦ symmetrySpace_free_action W_star ℳ hU hW,
    ⟨zeroLossManifold_eq_translate W_star ℳ, codim_zeroLossSubspace m ℳ⟩,
    ⟨localRLCT_expectedSquaredLoss hSigma W_star hW₀, ?_⟩⟩
  have hW_star_univ : W_star ∈ zeroLossManifold W_star Set.univ :=
    mem_zeroLossManifold_iff.mpr fun _ _ ↦ rfl
  have hfin_univ : Module.finrank ℝ (Submodule.span ℝ (Set.univ : Set (Fin d → ℝ))) = d := by
    rw [Submodule.span_univ, finrank_top, Module.finrank_fin_fun]
  rw [rlctDrop_apply, localRLCT_expectedSquaredLoss hSigma₀ W_star hW_star_univ, hfin_univ,
    localRLCT_expectedSquaredLoss hSigma W_star hW₀]
  ring

end SymmetryInducedReduction

/-! ### 4. Corollaries 1–3, Simplex-Bias Duality, Conjecture 1, and Curvature RLCT -/

section CorollariesAndApplications

/-- **Corollary 1 (`cor:llc_drop`, LLC Drop for Normalization Layers)**:
For inputs confined to `ℳ ⊆ ℝ^d` with span dimension `d_s`, `Δλ = m * (d - d_s) / 2`. -/
theorem llcDrop_normalization {m d : ℕ} {ℳ : Set (Fin d → ℝ)}
    {Sigma₀ Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hSigma₀ : IsNonDegenerateOnSpan Set.univ Sigma₀) (hSigma : IsNonDegenerateOnSpan ℳ Sigma)
    (W_star : Matrix (Fin m) (Fin d) ℝ) {W₀ : Matrix (Fin m) (Fin d) ℝ}
    (hW₀ : W₀ ∈ zeroLossManifold W_star ℳ) :
    rlctDrop
      (localRLCT (fun z ↦ expectedSquaredLoss Sigma₀ W_star ((matrixCoordEquiv m d).symm z))
        (matrixCoordEquiv m d W_star))
      (localRLCT (fun z ↦ expectedSquaredLoss Sigma W_star ((matrixCoordEquiv m d).symm z))
        (matrixCoordEquiv m d W₀)) =
      (m * (d - Module.finrank ℝ (Submodule.span ℝ ℳ)) : ℝ) / 2 :=
  (symmetryInducedRLCTReduction hSigma₀ hSigma W_star hW₀).2.2.2

/-- **Corollary 1 (`cor:llc_drop`, `LayerNorm` specialization)**:
For `2 ≤ d`, `LayerNorm` confines inputs to `layerNormSphere d`, yielding `Δλ = m / 2`. -/
theorem llcDrop_layerNorm {m d : ℕ} (hd : 2 ≤ d) {Sigma₀ Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hSigma₀ : IsNonDegenerateOnSpan Set.univ Sigma₀)
    (hSigma : IsNonDegenerateOnSpan (layerNormSphere d) Sigma)
    (W_star : Matrix (Fin m) (Fin d) ℝ) {W₀ : Matrix (Fin m) (Fin d) ℝ}
    (hW₀ : W₀ ∈ zeroLossManifold W_star (layerNormSphere d)) :
    rlctDrop
      (localRLCT (fun z ↦ expectedSquaredLoss Sigma₀ W_star ((matrixCoordEquiv m d).symm z))
        (matrixCoordEquiv m d W_star))
      (localRLCT (fun z ↦ expectedSquaredLoss Sigma W_star ((matrixCoordEquiv m d).symm z))
        (matrixCoordEquiv m d W₀)) = (m : ℝ) / 2 := by
  rw [llcDrop_normalization hSigma₀ hSigma W_star hW₀, finrank_span_layerNormSphere hd]
  have hsub : d - (d - 1) = 1 := by omega
  rw [← Nat.cast_sub (Nat.sub_le d 1), hsub, Nat.cast_one, mul_one]

/-- **Corollary 1 (`cor:llc_drop`, `RMSNorm` specialization)**:
For `0 < d`, `RMSNorm` projects onto `rmsNormSphere d`, incurring zero RLCT drop (`Δλ = 0`). -/
theorem llcDrop_rmsNorm {m d : ℕ} (hd : 0 < d) {Sigma₀ Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hSigma₀ : IsNonDegenerateOnSpan Set.univ Sigma₀)
    (hSigma : IsNonDegenerateOnSpan (rmsNormSphere d) Sigma)
    (W_star : Matrix (Fin m) (Fin d) ℝ) {W₀ : Matrix (Fin m) (Fin d) ℝ}
    (hW₀ : W₀ ∈ zeroLossManifold W_star (rmsNormSphere d)) :
    rlctDrop
      (localRLCT (fun z ↦ expectedSquaredLoss Sigma₀ W_star ((matrixCoordEquiv m d).symm z))
        (matrixCoordEquiv m d W_star))
      (localRLCT (fun z ↦ expectedSquaredLoss Sigma W_star ((matrixCoordEquiv m d).symm z))
        (matrixCoordEquiv m d W₀)) = 0 := by
  rw [llcDrop_normalization hSigma₀ hSigma W_star hW₀, finrank_span_rmsNormSphere hd, sub_self,
    mul_zero, zero_div]

/-- Single-layer Morse-Bott reduction conjecture for weight-restricted LLC (`wrLLC`) in deep
networks (`Section 2.4`, Remark). -/
def WrLLCSingleLayerReductionHypothesis {L : ℕ} {m d : Fin L → ℕ}
    (ℳ : (l : Fin L) → Set (Fin (d l) → ℝ))
    (Sigma : (l : Fin L) → Matrix (Fin (d l)) (Fin (d l)) ℝ)
    (W_star W₀ : (l : Fin L) → Matrix (Fin (m l)) (Fin (d l)) ℝ)
    (lossFrozen : (l : Fin L) → Matrix (Fin (m l)) (Fin (d l)) ℝ → ℝ) : Prop :=
  ∀ l : Fin L, IsNonDegenerateOnSpan (ℳ l) (Sigma l) →
    W₀ l ∈ zeroLossManifold (W_star l) (ℳ l) →
    localRLCT (fun z ↦ lossFrozen l ((matrixCoordEquiv (m l) (d l)).symm z))
        (matrixCoordEquiv (m l) (d l) (W₀ l)) =
      localRLCT (fun z ↦
          expectedSquaredLoss (Sigma l) (W_star l) ((matrixCoordEquiv (m l) (d l)).symm z))
        (matrixCoordEquiv (m l) (d l) (W₀ l))

/-- Definitional expansion of `WrLLCSingleLayerReductionHypothesis`. -/
lemma wrLLCSingleLayerReductionHypothesis_def {L : ℕ} {m d : Fin L → ℕ}
    (ℳ : (l : Fin L) → Set (Fin (d l) → ℝ))
    (Sigma : (l : Fin L) → Matrix (Fin (d l)) (Fin (d l)) ℝ)
    (W_star W₀ : (l : Fin L) → Matrix (Fin (m l)) (Fin (d l)) ℝ)
    (lossFrozen : (l : Fin L) → Matrix (Fin (m l)) (Fin (d l)) ℝ → ℝ) :
    WrLLCSingleLayerReductionHypothesis ℳ Sigma W_star W₀ lossFrozen =
      (∀ l : Fin L, IsNonDegenerateOnSpan (ℳ l) (Sigma l) →
        W₀ l ∈ zeroLossManifold (W_star l) (ℳ l) →
        localRLCT (fun z ↦ lossFrozen l ((matrixCoordEquiv (m l) (d l)).symm z))
            (matrixCoordEquiv (m l) (d l) (W₀ l)) =
          localRLCT (fun z ↦
              expectedSquaredLoss (Sigma l) (W_star l) ((matrixCoordEquiv (m l) (d l)).symm z))
            (matrixCoordEquiv (m l) (d l) (W₀ l))) := by
  unfold WrLLCSingleLayerReductionHypothesis
  rfl

/-- Characterization of `WrLLCSingleLayerReductionHypothesis`. -/
theorem wrLLCSingleLayerReductionHypothesis_iff {L : ℕ} {m d : Fin L → ℕ}
    {ℳ : (l : Fin L) → Set (Fin (d l) → ℝ)}
    {Sigma : (l : Fin L) → Matrix (Fin (d l)) (Fin (d l)) ℝ}
    {W_star W₀ : (l : Fin L) → Matrix (Fin (m l)) (Fin (d l)) ℝ}
    {lossFrozen : (l : Fin L) → Matrix (Fin (m l)) (Fin (d l)) ℝ → ℝ} :
    WrLLCSingleLayerReductionHypothesis ℳ Sigma W_star W₀ lossFrozen ↔
      ∀ l : Fin L, IsNonDegenerateOnSpan (ℳ l) (Sigma l) →
        W₀ l ∈ zeroLossManifold (W_star l) (ℳ l) →
        localRLCT (fun z ↦ lossFrozen l ((matrixCoordEquiv (m l) (d l)).symm z))
            (matrixCoordEquiv (m l) (d l) (W₀ l)) =
          localRLCT (fun z ↦
              expectedSquaredLoss (Sigma l) (W_star l) ((matrixCoordEquiv (m l) (d l)).symm z))
            (matrixCoordEquiv (m l) (d l) (W₀ l)) := by
  unfold WrLLCSingleLayerReductionHypothesis
  exact Iff.rfl

/-- **Corollary 2 (`cor:additivity`, Layer-wise Additivity under wrLLC, conditional)**:
Assuming `WrLLCSingleLayerReductionHypothesis`, each layer `l` incurs independent RLCT drop
`Δλ_l = m_l * (d_l - d_{s,l}) / 2`, and the total reduction across layers sums additively. -/
theorem wrLLC_layerwise_additivity {L : ℕ} {m d : Fin L → ℕ}
    {ℳ : (l : Fin L) → Set (Fin (d l) → ℝ)}
    {Sigma₀ Sigma : (l : Fin L) → Matrix (Fin (d l)) (Fin (d l)) ℝ}
    (hSigma₀ : ∀ l : Fin L, IsNonDegenerateOnSpan Set.univ (Sigma₀ l))
    (hSigma : ∀ l : Fin L, IsNonDegenerateOnSpan (ℳ l) (Sigma l))
    (W_star W₀ : (l : Fin L) → Matrix (Fin (m l)) (Fin (d l)) ℝ)
    (hW₀ : ∀ l : Fin L, W₀ l ∈ zeroLossManifold (W_star l) (ℳ l))
    (lossFrozen : (l : Fin L) → Matrix (Fin (m l)) (Fin (d l)) ℝ → ℝ)
    (h_conj : WrLLCSingleLayerReductionHypothesis ℳ Sigma W_star W₀ lossFrozen) :
    (∀ l : Fin L,
      rlctDrop
        (localRLCT (fun z ↦
            expectedSquaredLoss (Sigma₀ l) (W_star l) ((matrixCoordEquiv (m l) (d l)).symm z))
          (matrixCoordEquiv (m l) (d l) (W_star l)))
        (localRLCT (fun z ↦ lossFrozen l ((matrixCoordEquiv (m l) (d l)).symm z))
          (matrixCoordEquiv (m l) (d l) (W₀ l))) =
        (m l * (d l - Module.finrank ℝ (Submodule.span ℝ (ℳ l))) : ℝ) / 2) ∧
    (∑ l : Fin L,
      rlctDrop
        (localRLCT (fun z ↦
            expectedSquaredLoss (Sigma₀ l) (W_star l) ((matrixCoordEquiv (m l) (d l)).symm z))
          (matrixCoordEquiv (m l) (d l) (W_star l)))
        (localRLCT (fun z ↦ lossFrozen l ((matrixCoordEquiv (m l) (d l)).symm z))
          (matrixCoordEquiv (m l) (d l) (W₀ l)))) =
      ∑ l : Fin L, (m l * (d l - Module.finrank ℝ (Submodule.span ℝ (ℳ l))) : ℝ) / 2 := by
  have hlayer : ∀ l : Fin L,
      rlctDrop
        (localRLCT (fun z ↦
            expectedSquaredLoss (Sigma₀ l) (W_star l) ((matrixCoordEquiv (m l) (d l)).symm z))
          (matrixCoordEquiv (m l) (d l) (W_star l)))
        (localRLCT (fun z ↦ lossFrozen l ((matrixCoordEquiv (m l) (d l)).symm z))
          (matrixCoordEquiv (m l) (d l) (W₀ l))) =
        (m l * (d l - Module.finrank ℝ (Submodule.span ℝ (ℳ l))) : ℝ) / 2 := fun l ↦ by
    rw [rlctDrop_apply, h_conj l (hSigma l) (hW₀ l), ← rlctDrop_apply]
    exact llcDrop_normalization (hSigma₀ l) (hSigma l) (W_star l) (hW₀ l)
  exact ⟨hlayer, Finset.sum_congr rfl fun l _ ↦ hlayer l⟩

/-- Expected squared loss for an affine layer `x ↦ W *ᵥ x + b` via homogeneous coordinates
`[W, b]` on `homogLiftSet ℳ` (`Section 2.6`, `Corollary 3`). -/
def affineExpectedSquaredLoss {m d : ℕ}
    (Sigma_tilde : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (W_star : Matrix (Fin m) (Fin d) ℝ) (b_star : Fin m → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) : ℝ :=
  expectedSquaredLoss Sigma_tilde
    ((matrixCoordEquiv m (d + 1)).symm (affineCoordEquiv m d (W_star, b_star)))
    ((matrixCoordEquiv m (d + 1)).symm (affineCoordEquiv m d (W, b)))

/-- Definitional unfolding of `affineExpectedSquaredLoss`. -/
lemma affineExpectedSquaredLoss_def {m d : ℕ}
    (Sigma_tilde : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (W_star : Matrix (Fin m) (Fin d) ℝ) (b_star : Fin m → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    affineExpectedSquaredLoss Sigma_tilde W_star b_star W b =
      expectedSquaredLoss Sigma_tilde
        ((matrixCoordEquiv m (d + 1)).symm (affineCoordEquiv m d (W_star, b_star)))
        ((matrixCoordEquiv m (d + 1)).symm (affineCoordEquiv m d (W, b))) := by
  unfold affineExpectedSquaredLoss; rfl

/-- **Corollary 3 (`cor:affine_llc`, Affine LLC Drop)**:
For an affine layer `f(x) = W *ᵥ x + b` on a nonempty manifold `ℳ ⊆ ℝ^d` with affine span
dimension `d_a = finrank (vectorSpan ℝ ℳ)`, `finrank (affineSymmetrySpace m ℳ) = m * (d - d_a)`
and `Δλ = m * (d - d_a) / 2`. -/
theorem affineLLCDrop {m d : ℕ} {ℳ : Set (Fin d → ℝ)} (hne : ℳ.Nonempty)
    {Sigma₀_tilde Sigma_tilde : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hSigma₀ : IsNonDegenerateOnSpan Set.univ Sigma₀_tilde)
    (hSigma : IsNonDegenerateOnSpan (homogLiftSet ℳ) Sigma_tilde)
    (W_star : Matrix (Fin m) (Fin d) ℝ) (b_star : Fin m → ℝ)
    {W₀ : Matrix (Fin m) (Fin d) ℝ} {b₀ : Fin m → ℝ}
    (hWb₀ : ∀ x ∈ ℳ, W₀.mulVec x + b₀ = W_star.mulVec x + b_star) :
    Module.finrank ℝ (affineSymmetrySpace m ℳ) =
      m * (d - Module.finrank ℝ (vectorSpan ℝ ℳ)) ∧
    rlctDrop
      (localRLCT (fun z ↦ affineExpectedSquaredLoss Sigma₀_tilde W_star b_star
          ((affineCoordEquiv m d).symm z).1 ((affineCoordEquiv m d).symm z).2)
        (affineCoordEquiv m d (W_star, b_star)))
      (localRLCT (fun z ↦ affineExpectedSquaredLoss Sigma_tilde W_star b_star
          ((affineCoordEquiv m d).symm z).1 ((affineCoordEquiv m d).symm z).2)
        (affineCoordEquiv m d (W₀, b₀))) =
      (m * (d - Module.finrank ℝ (vectorSpan ℝ ℳ)) : ℝ) / 2 := by
  refine ⟨finrank_affineSymmetrySpace m ℳ hne, ?_⟩
  let W_tilde_star : Matrix (Fin m) (Fin (d + 1)) ℝ :=
    (matrixCoordEquiv m (d + 1)).symm (affineCoordEquiv m d (W_star, b_star))
  let W_tilde₀ : Matrix (Fin m) (Fin (d + 1)) ℝ :=
    (matrixCoordEquiv m (d + 1)).symm (affineCoordEquiv m d (W₀, b₀))
  have hW_tilde₀ : W_tilde₀ ∈ zeroLossManifold W_tilde_star (homogLiftSet ℳ) := by
    rw [mem_zeroLossManifold_iff]
    intro y hy; rw [mem_homogLiftSet_iff] at hy; rcases hy with ⟨x, hx, rfl⟩
    ext i
    have hi := congr_fun (hWb₀ x hx) i
    simp only [W_tilde₀, W_tilde_star, Matrix.mulVec, dotProduct, matrixCoordEquiv_symm_apply,
      affineCoordEquiv_apply, Fin.sum_univ_castSucc, Fin.lastCases_castSucc, homogLift_castSucc,
      Fin.lastCases_last, homogLift_last, mul_one]
    simpa [Matrix.mulVec, dotProduct] using hi
  have hloss_eq : ∀ S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ,
      (fun z ↦ affineExpectedSquaredLoss S W_star b_star
        ((affineCoordEquiv m d).symm z).1 ((affineCoordEquiv m d).symm z).2) =
      (fun z ↦ expectedSquaredLoss S W_tilde_star ((matrixCoordEquiv m (d + 1)).symm z)) := by
    intro S; funext z; rw [affineExpectedSquaredLoss_def]; congr 1
    exact congrArg (matrixCoordEquiv m (d + 1)).symm
      (LinearEquiv.apply_symm_apply (affineCoordEquiv m d) z)
  have hpt_star : affineCoordEquiv m d (W_star, b_star) =
      matrixCoordEquiv m (d + 1) W_tilde_star := by simp [W_tilde_star]
  have hpt₀ : affineCoordEquiv m d (W₀, b₀) = matrixCoordEquiv m (d + 1) W_tilde₀ := by
    simp [W_tilde₀]
  rw [hloss_eq Sigma₀_tilde, hloss_eq Sigma_tilde, hpt_star, hpt₀,
    llcDrop_normalization hSigma₀ hSigma W_tilde_star hW_tilde₀, finrank_span_homogLiftSet hne]
  push_cast; ring

/-- **Proposition 1 (`prop:simplex_duality`, `(i)` Strictly linear layer on the simplex)**:
For inputs on `openSimplex d` (`0 < d`), a strictly linear layer `y = W *ᵥ x` has `Δλ = 0`. -/
theorem simplexBiasDuality_linear {m d : ℕ} (hd : 0 < d) {Sigma₀ Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hSigma₀ : IsNonDegenerateOnSpan Set.univ Sigma₀)
    (hSigma : IsNonDegenerateOnSpan (openSimplex d) Sigma)
    (W_star : Matrix (Fin m) (Fin d) ℝ) {W₀ : Matrix (Fin m) (Fin d) ℝ}
    (hW₀ : W₀ ∈ zeroLossManifold W_star (openSimplex d)) :
    rlctDrop
      (localRLCT (fun z ↦ expectedSquaredLoss Sigma₀ W_star ((matrixCoordEquiv m d).symm z))
        (matrixCoordEquiv m d W_star))
      (localRLCT (fun z ↦ expectedSquaredLoss Sigma W_star ((matrixCoordEquiv m d).symm z))
        (matrixCoordEquiv m d W₀)) = 0 := by
  rw [llcDrop_normalization hSigma₀ hSigma W_star hW₀, finrank_span_openSimplex hd, sub_self,
    mul_zero, zero_div]

/-- **Proposition 1 (`prop:simplex_duality`, `(ii)` Affine layer on the simplex)**:
For inputs on `openSimplex d` (`0 < d`), adding an explicit bias `y = W *ᵥ x + b` couples with
`smuggledBias W`, creating an `m`-dimensional affine symmetry space and `Δλ = m / 2`. -/
theorem simplexBiasDuality_affine {m d : ℕ} (hd : 0 < d)
    {Sigma₀_tilde Sigma_tilde : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hSigma₀ : IsNonDegenerateOnSpan Set.univ Sigma₀_tilde)
    (hSigma : IsNonDegenerateOnSpan (homogLiftSet (openSimplex d)) Sigma_tilde)
    (W_star : Matrix (Fin m) (Fin d) ℝ) (b_star : Fin m → ℝ)
    {W₀ : Matrix (Fin m) (Fin d) ℝ} {b₀ : Fin m → ℝ}
    (hWb₀ : ∀ x ∈ openSimplex d, W₀.mulVec x + b₀ = W_star.mulVec x + b_star) :
    Module.finrank ℝ (affineSymmetrySpace m (openSimplex d)) = m ∧
    rlctDrop
      (localRLCT (fun z ↦ affineExpectedSquaredLoss Sigma₀_tilde W_star b_star
          ((affineCoordEquiv m d).symm z).1 ((affineCoordEquiv m d).symm z).2)
        (affineCoordEquiv m d (W_star, b_star)))
      (localRLCT (fun z ↦ affineExpectedSquaredLoss Sigma_tilde W_star b_star
          ((affineCoordEquiv m d).symm z).1 ((affineCoordEquiv m d).symm z).2)
        (affineCoordEquiv m d (W₀, b₀))) = (m : ℝ) / 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hne : (openSimplex d).Nonempty :=
    ⟨(1 / (d : ℝ)) • allOnesVec d, (mem_openSimplex_iff ((1 / (d : ℝ)) • allOnesVec d)).mpr
      ⟨fun _ ↦ by simp only [Pi.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one]; positivity,
       by simp [mul_inv_cancel₀ hd_pos.ne']⟩⟩
  obtain ⟨hdim, hdrop⟩ := affineLLCDrop hne hSigma₀ hSigma W_star b_star hWb₀
  rw [finrank_vectorSpan_openSimplex hd] at hdim hdrop
  have hsub : d - (d - 1) = 1 := by omega
  rw [hsub, mul_one] at hdim
  rw [← Nat.cast_sub (Nat.sub_le d 1), hsub, Nat.cast_one, mul_one] at hdrop
  exact ⟨hdim, hdrop⟩

/-- Standard isotropic Gaussian measure `𝒩(0, I_d)` on `Fin d → ℝ` (`Section 2.3`,
`Section 4.2`). -/
noncomputable def stdGaussianMeasure (d : ℕ) : MeasureTheory.Measure (Fin d → ℝ) :=
  MeasureTheory.Measure.pi (fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1)

/-- Definitional unfolding of `stdGaussianMeasure`. -/
lemma stdGaussianMeasure_def (d : ℕ) :
    stdGaussianMeasure d =
      MeasureTheory.Measure.pi (fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1) := by
  unfold stdGaussianMeasure; rfl

/-- Second-moment matrix `(Σ_μ)_{i,j} = ∫ x_i x_j dμ(x)` of a measure `μ` on `Fin d → ℝ`
(`Section 2.3`, `Section 2.4`). -/
noncomputable def secondMomentMatrix {d : ℕ} (μ : MeasureTheory.Measure (Fin d → ℝ)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ x, x i * x j ∂μ

/-- Definitional unfolding of `secondMomentMatrix`. -/
lemma secondMomentMatrix_def {d : ℕ} (μ : MeasureTheory.Measure (Fin d → ℝ)) :
    secondMomentMatrix μ = Matrix.of fun i j ↦ ∫ x, x i * x j ∂μ := by
  unfold secondMomentMatrix; rfl

/-- Expected squared loss on `layerNormUnit` outputs with respect to an input measure `μ`
(`Section 2.3`, `Conjecture 1`). -/
noncomputable def postLayerNormExpectedSquaredLoss {m d : ℕ}
    (μ : MeasureTheory.Measure (Fin d → ℝ)) (W_star W : Matrix (Fin m) (Fin d) ℝ) : ℝ :=
  ∫ x, ∑ i : Fin m, (layerNormUnit (W.mulVec x) i - layerNormUnit (W_star.mulVec x) i) ^ 2 ∂μ

/-- Definitional unfolding of `postLayerNormExpectedSquaredLoss`. -/
lemma postLayerNormExpectedSquaredLoss_def {m d : ℕ}
    (μ : MeasureTheory.Measure (Fin d → ℝ)) (W_star W : Matrix (Fin m) (Fin d) ℝ) :
    postLayerNormExpectedSquaredLoss μ W_star W =
      ∫ x, ∑ i : Fin m,
        (layerNormUnit (W.mulVec x) i - layerNormUnit (W_star.mulVec x) i) ^ 2 ∂μ := by
  unfold postLayerNormExpectedSquaredLoss; rfl

/-- **Conjecture 1 (`conj:postln`, Post-`LayerNorm` Smuggled-Bias Degeneracy)**:
For inputs on `openSimplex d` (`2 ≤ d`) under a non-degenerate probability measure `μ`, followed
by `LayerNorm` on `ℝ^m` (`2 ≤ m`) with a full-rank teacher `W_star` having positive coordinate
variance a.e., `LayerNorm`'s translation invariance renders `smuggledBias W` unobservable and
yields `Δλ = m / 2` relative to the Gaussian-input Post-`LayerNorm` baseline
`stdGaussianMeasure d`. -/
def PostLayerNormSmuggledBiasConjecture : Prop :=
  ∀ (d m : ℕ), 2 ≤ d → 2 ≤ m →
    ∀ (W_star : Matrix (Fin m) (Fin d) ℝ) (μ : MeasureTheory.Measure (Fin d → ℝ)),
      MeasureTheory.IsProbabilityMeasure μ → μ (openSimplex d)ᶜ = 0 →
      IsNonDegenerateOnSpan (openSimplex d) (secondMomentMatrix μ) →
      W_star.rank = min m d →
      (∀ᵐ x ∂μ, 0 < NeuralNetwork.coordVar (W_star.mulVec x)) →
      (∀ᵐ x ∂(stdGaussianMeasure d), 0 < NeuralNetwork.coordVar (W_star.mulVec x)) →
      rlctDrop
        (localRLCT (fun z ↦ postLayerNormExpectedSquaredLoss (stdGaussianMeasure d) W_star
            ((matrixCoordEquiv m d).symm z)) (matrixCoordEquiv m d W_star))
        (localRLCT (fun z ↦ postLayerNormExpectedSquaredLoss μ W_star
            ((matrixCoordEquiv m d).symm z)) (matrixCoordEquiv m d W_star)) = (m : ℝ) / 2

/-- Definitional unfolding of `PostLayerNormSmuggledBiasConjecture`. -/
lemma PostLayerNormSmuggledBiasConjecture_def :
    PostLayerNormSmuggledBiasConjecture ↔
      ∀ (d m : ℕ), 2 ≤ d → 2 ≤ m →
        ∀ (W_star : Matrix (Fin m) (Fin d) ℝ) (μ : MeasureTheory.Measure (Fin d → ℝ)),
          MeasureTheory.IsProbabilityMeasure μ → μ (openSimplex d)ᶜ = 0 →
          IsNonDegenerateOnSpan (openSimplex d) (secondMomentMatrix μ) →
          W_star.rank = min m d →
          (∀ᵐ x ∂μ, 0 < NeuralNetwork.coordVar (W_star.mulVec x)) →
          (∀ᵐ x ∂(stdGaussianMeasure d), 0 < NeuralNetwork.coordVar (W_star.mulVec x)) →
          rlctDrop
            (localRLCT (fun z ↦ postLayerNormExpectedSquaredLoss (stdGaussianMeasure d) W_star
                ((matrixCoordEquiv m d).symm z)) (matrixCoordEquiv m d W_star))
            (localRLCT (fun z ↦ postLayerNormExpectedSquaredLoss μ W_star
                ((matrixCoordEquiv m d).symm z)) (matrixCoordEquiv m d W_star)) =
            (m : ℝ) / 2 := by
  unfold PostLayerNormSmuggledBiasConjecture; rfl

/-- Binary curvature-vs-flatness RLCT threshold for `gaussianBumpSet (k + 1) A α` (`1 ≤ k`,
`0 < α`, `Section 3`): `Δλ = m / 2` at `A = 0` and jumps to `Δλ = 0` for every `A ≠ 0`. -/
theorem gaussianBump_binary_rlct_threshold {m k : ℕ} (hk : 1 ≤ k) {A α : ℝ} (hα : 0 < α)
    {Sigma₀ Sigma : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hSigma₀ : IsNonDegenerateOnSpan Set.univ Sigma₀)
    (hSigma : IsNonDegenerateOnSpan (gaussianBumpSet (k + 1) A α) Sigma)
    (W_star : Matrix (Fin m) (Fin (k + 1)) ℝ) {W₀ : Matrix (Fin m) (Fin (k + 1)) ℝ}
    (hW₀ : W₀ ∈ zeroLossManifold W_star (gaussianBumpSet (k + 1) A α)) :
    (A = 0 →
      rlctDrop
        (localRLCT (fun z ↦ expectedSquaredLoss Sigma₀ W_star ((matrixCoordEquiv m (k + 1)).symm z))
          (matrixCoordEquiv m (k + 1) W_star))
        (localRLCT (fun z ↦ expectedSquaredLoss Sigma W_star ((matrixCoordEquiv m (k + 1)).symm z))
          (matrixCoordEquiv m (k + 1) W₀)) = (m : ℝ) / 2) ∧
    (A ≠ 0 →
      rlctDrop
        (localRLCT (fun z ↦ expectedSquaredLoss Sigma₀ W_star ((matrixCoordEquiv m (k + 1)).symm z))
          (matrixCoordEquiv m (k + 1) W_star))
        (localRLCT (fun z ↦ expectedSquaredLoss Sigma W_star ((matrixCoordEquiv m (k + 1)).symm z))
          (matrixCoordEquiv m (k + 1) W₀)) = 0) := by
  obtain ⟨hflat, hcurved⟩ := finrank_span_gaussianBumpSet hk hα
  exact ⟨fun hA0 ↦ by
      rw [llcDrop_normalization hSigma₀ hSigma W_star hW₀, hflat hA0]; push_cast; ring,
    fun hAne ↦ by rw [llcDrop_normalization hSigma₀ hSigma W_star hW₀, hcurved hAne]; simp⟩

end CorollariesAndApplications

end Papers.arxiv_2603_27432

end
