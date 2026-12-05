module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gye Jin Lee, Sunghyeon Jo, "Fidelity
   Estimation to a Known Quantum State Is Nearly Quadratic in the Smaller Rank",
   arXiv:2608.01770, https://arxiv.org/abs/2608.01770. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01770.Defs
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character
public import TauCeti.RepresentationTheory.Symmetric.Specht.Module
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.MixedMoments
import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality

/-!
# Schur--Weyl Projectors and Doubly Correlated Wishart Moments (Section 3.2 & Appendix A)

This module formalizes the Schur--Weyl central projectors, the complex Wick tensor identity
(Appendix A), and Lemma 3.5 (`lem:wishart-schur`) of *Fidelity Estimation to a Known Quantum State
Is Nearly Quadratic in the Smaller Rank* (`arXiv:2608.01770`, Gye Jin Lee and Sunghyeon Jo).

## Main definitions

* `permMatrix`, `spechtDim`, `schurProj`, `schurPolyEval`: tensor-factor permutation matrices
  `P_π`, Specht dimensions `f^μ`, central Schur--Weyl orthogonal projectors `P_μ`, and Schur
  polynomial evaluation `s_μ(W)` on matrices.
* `weylDim`: Weyl dimension `d_μ = s_μ(1, …, 1)`.

## Main results

* `sum_spechtChar_mul_spechtChar_inv_mul`: character convolution identity for `S_m`.
* `trace_schurProj_mul_diag_mul_perm`: block trace identity `tr(P_μ A^{⊗m} P_π) = s_μ(a) χ^μ(π)`
  (`eq:trace-block`, `eq:appendix-block-trace`).
* `sum_spechtDim_mul_schurPoly`: `(∑ i, x i)^m = ∑_μ f^μ s_μ(x)` (`eq:p1-schur`).
* `ginibre_wishart_tensor_expectation`: complex Wick tensor identity
  `𝔼[(Z B Z^*)^{⊗m}] = ∑_π p_π(b) P_π` (`eq:wick-tensor`, Appendix A).
* `wishart_schur_moment`: doubly correlated Wishart Schur moment (`lem:wishart-schur`).
-/

public section

open Matrix Cslib.Quantum MeasureTheory ProbabilityTheory Filter
open scoped MatrixOrder ComplexOrder Kronecker BigOperators NNReal Topology

namespace Papers.arxiv_2608_01770

/-! ### Permutation action and Schur--Weyl central projectors -/

section SchurWeylProjectors

/-- The tensor-factor permutation matrix `P_π` on `(ℂ^r)^{⊗m}` sending `|g⟩ ↦ |g ∘ π⁻¹⟩`, with
entry `(P_π)_{f, g} = 1` iff `f ∘ π = g` (`app:wick`, `main.tex:1587-1589`). -/
def permMatrix (r m : ℕ) (π : Equiv.Perm (Fin m)) :
    Matrix (Fin m → Fin r) (Fin m → Fin r) ℂ :=
  Matrix.of fun f g ↦ if (fun t ↦ f (π t)) = g then 1 else 0

/-- Dimension `f^μ = dim(S^μ)` of the Specht irrep of `S_m` indexed by `μ ⊢ m`. -/
noncomputable def spechtDim {m : ℕ} (μ : m.Partition) : ℕ :=
  Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ)

/-- Central Schur--Weyl orthogonal projector `P_μ = (f^μ / m!) ∑_{π ∈ S_m} χ^μ(π) P_π` onto the
`μ`-isotypic subspace of `(ℂ^r)^{⊗m}`. -/
noncomputable def schurProj (r m : ℕ) (μ : m.Partition) :
    Matrix (Fin m → Fin r) (Fin m → Fin r) ℂ :=
  ((spechtDim μ : ℂ) / (m.factorial : ℂ)) •
    ∑ π : Equiv.Perm (Fin m), (TauCeti.spechtChar μ π : ℂ) • permMatrix r m π

/-- Schur polynomial `s_μ(W) = (f^μ)⁻¹ tr(P_μ W^{⊗m})` evaluated on a square matrix `W`
(`main.tex:726-727`, `1609-1610`). -/
noncomputable def schurPolyEval {r m : ℕ} (W : Matrix (Fin r) (Fin r) ℂ) (μ : m.Partition) : ℂ :=
  ((spechtDim μ : ℂ)⁻¹) * (schurProj r m μ * tensorPowMatrix W m).trace

/-- Polynomial `U(r)` Weyl dimension `d_μ = s_μ(1, …, 1)` (`main.tex:254`). -/
noncomputable def weylDim (r : ℕ) {m : ℕ} (μ : m.Partition) : ℝ :=
  MvPolynomial.aeval (fun _ : Fin r ↦ (1 : ℝ)) (TauCeti.schurPoly (Fin r) ℝ μ)

theorem spechtDim_pos {m : ℕ} (μ : m.Partition) : 0 < spechtDim μ := by
  have h := TauCeti.spechtChar_one_pos μ
  rw [TauCeti.spechtChar_one] at h
  exact_mod_cast h

theorem weylDim_cast (r m : ℕ) (μ : m.Partition) :
    (weylDim r μ : ℂ) = MvPolynomial.aeval (fun _ : Fin r ↦ (1 : ℂ))
      (TauCeti.schurPoly (Fin r) ℂ μ) := by
  unfold weylDim
  have h := TauCeti.map_schurPoly (σ := Fin r) (R := ℝ) (S := ℂ) (μ := μ) (algebraMap ℝ ℂ)
  rw [← h, MvPolynomial.aeval_map_algebraMap]
  induction (TauCeti.schurPoly (Fin r) ℝ μ) using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]; rfl
  | add p q hp hq => simp only [map_add, Complex.ofReal_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, mul_one, hp]

theorem weylDim_eq_zero_of_lt_parts {r m : ℕ} {μ : m.Partition} (hμ : r < μ.parts.card) :
    weylDim r μ = 0 := by
  unfold weylDim
  have h0 :=
    TauCeti.schurPoly_eq_zero_of_card_lt (σ := Fin r) (R := ℝ) (μ := μ) (by simpa using hμ)
  rw [h0, map_zero]

theorem trace_schurProj_mul_tensorPowMatrix {r m : ℕ}
    (W : Matrix (Fin r) (Fin r) ℂ) (μ : m.Partition) :
    (schurProj r m μ * tensorPowMatrix W m).trace =
      (spechtDim μ : ℂ) * schurPolyEval W μ := by
  unfold schurPolyEval
  have hf : (spechtDim μ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (spechtDim_pos μ))
  rw [← mul_assoc, mul_inv_cancel₀ hf, one_mul]

theorem schurPolyEval_eq_inv_spechtDim_mul_trace {r m : ℕ}
    (W : Matrix (Fin r) (Fin r) ℂ) (μ : m.Partition) :
    schurPolyEval W μ =
      ((spechtDim μ : ℂ)⁻¹) * (schurProj r m μ * tensorPowMatrix W m).trace := by
  unfold schurPolyEval; rfl

theorem permMatrix_apply (r m : ℕ) (π : Equiv.Perm (Fin m)) (f g : Fin m → Fin r) :
    permMatrix r m π f g = if (fun t ↦ f (π t)) = g then 1 else 0 := by
  unfold permMatrix; rfl

theorem permMatrix_one (r m : ℕ) : permMatrix r m 1 = 1 := by
  ext f g
  simp only [permMatrix_apply, Matrix.one_apply, Equiv.Perm.one_apply]
  rfl

theorem permMatrix_mul (r m : ℕ) (σ τ : Equiv.Perm (Fin m)) :
    permMatrix r m σ * permMatrix r m τ = permMatrix r m (σ * τ) := by
  ext f g
  simp only [Matrix.mul_apply, permMatrix_apply]
  rw [Finset.sum_eq_single (fun t ↦ f (σ t))]
  · simp only [↓reduceIte, one_mul, Equiv.Perm.mul_apply]; rfl
  · intro h _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem permMatrix_conjTranspose (r m : ℕ) (π : Equiv.Perm (Fin m)) :
    (permMatrix r m π)ᴴ = permMatrix r m π⁻¹ := by
  ext f g
  simp only [Matrix.conjTranspose_apply, permMatrix_apply]
  have hiff : (fun t ↦ g (π t)) = f ↔ (fun t ↦ f (π.symm t)) = g := by
    constructor
    · rintro rfl; ext t; simp
    · rintro rfl; ext t; simp
  change star (if (fun t ↦ g (π t)) = f then (1 : ℂ) else 0) =
    if (fun t ↦ f (π.symm t)) = g then 1 else 0
  by_cases h : (fun t ↦ g (π t)) = f
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

theorem permMatrix_commute_tensorPowMatrix {r m : ℕ} (π : Equiv.Perm (Fin m))
    (A : Matrix (Fin r) (Fin r) ℂ) :
    permMatrix r m π * tensorPowMatrix A m = tensorPowMatrix A m * permMatrix r m π := by
  ext f g
  simp only [Matrix.mul_apply, permMatrix_apply, tensorPowMatrix_apply]
  rw [Finset.sum_eq_single (fun t ↦ f (π t)), Finset.sum_eq_single (fun t ↦ g (π⁻¹ t))]
  · have hg : (fun t ↦ g (π⁻¹ (π t))) = g := funext fun t ↦ by simp
    simp only [↓reduceIte, one_mul, hg, mul_one]
    exact (Finset.prod_congr rfl fun t _ ↦ by simp).trans
      (Equiv.prod_comp π (fun t ↦ A (f t) (g (π⁻¹ t))))
  · intro h _ hne
    have hneq : (fun t ↦ h (π t)) ≠ g := fun heq ↦ hne (by ext t; rw [← heq]; simp)
    simp [hneq]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem permMatrix_mulVec_tensorPowVec {r m : ℕ} (π : Equiv.Perm (Fin m))
    (ψ : EuclideanSpace ℂ (Fin r)) :
    permMatrix r m π *ᵥ (tensorPowVec ψ m).ofLp = (tensorPowVec ψ m).ofLp := by
  ext f
  simp only [Matrix.mulVec, dotProduct, permMatrix_apply, tensorPowVec_apply]
  rw [Finset.sum_eq_single (fun t ↦ f (π t))]
  · simp only [↓reduceIte, one_mul]
    exact Equiv.prod_comp π (fun t ↦ ψ.ofLp (f t))
  · intro g _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Trace of `P_π * diag(a)^{⊗m}` equals the cycle power-sum polynomial `p_π(a)`. -/
theorem trace_permMatrix_mul_tensorPowMatrix_diagonal {r m : ℕ} (π : Equiv.Perm (Fin m))
    (a : Fin r → ℂ) :
    (permMatrix r m π * tensorPowMatrix (Matrix.diagonal a) m).trace =
      MvPolynomial.aeval a (MvPolynomial.psumPart (Fin r) ℂ π.partition) := by
  rw [TauCeti.psumPart_partition_eq_sum_prod_X, map_sum]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, permMatrix_apply, tensorPowMatrix_apply,
    Matrix.diagonal_apply, map_prod, MvPolynomial.aeval_X]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.sum_eq_single (fun t ↦ f (π t))]
  · simp only [↓reduceIte, one_mul]
    by_cases hfix : f ∘ π = f
    · simp only [hfix, ↓reduceIte]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      have ht : f (π t) = f t := congrFun hfix t
      simp [ht]
    · simp only [hfix, ↓reduceIte]
      obtain ⟨t, ht⟩ : ∃ t, f (π t) ≠ f t := Function.ne_iff.mp hfix
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])
  · intro g _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Invariant cycle partition under inversion of permutations. -/
theorem perm_inv_partition {m : ℕ} (π : Equiv.Perm (Fin m)) :
    π⁻¹.partition = π.partition := by
  ext
  simp [Equiv.Perm.partition, Equiv.Perm.cycleType_inv]

/-- Specht characters are invariant under inversion: `χ^μ(π⁻¹) = χ^μ(π)`. -/
theorem spechtChar_inv {m : ℕ} (μ : m.Partition) (π : Equiv.Perm (Fin m)) :
    TauCeti.spechtChar μ π⁻¹ = TauCeti.spechtChar μ π :=
  TauCeti.spechtChar_eq_of_partition_eq μ (perm_inv_partition π)

/-- Generalized character convolution identity for `S_m` via Schur's lemma on `spechtModuleℂ`:
`∑_{σ ∈ S_m} χ^μ(σ) χ^ν(σ⁻¹ τ) = δ_{μ, ν} (m! / f^μ) χ^μ(τ)`. -/
theorem sum_spechtChar_mul_spechtChar_inv_mul {m : ℕ} (μ ν : m.Partition)
    (τ : Equiv.Perm (Fin m)) :
    ∑ σ : Equiv.Perm (Fin m),
        (TauCeti.spechtChar μ σ : ℂ) * (TauCeti.spechtChar ν (σ⁻¹ * τ) : ℂ) =
      if μ = ν then
        ((m.factorial : ℂ) / (spechtDim μ : ℂ)) * (TauCeti.spechtChar μ τ : ℂ)
      else 0 := by
  let V := TauCeti.spechtModuleℂ ν
  let ρ := V.ρ
  let T : V →ₗ[ℂ] V :=
    ∑ σ : Equiv.Perm (Fin m), (TauCeti.spechtChar μ σ : ℂ) • ρ σ⁻¹
  have hT_comm (g : Equiv.Perm (Fin m)) : ρ g ∘ₗ T = T ∘ₗ ρ g := by
    ext v
    simp only [T, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
      map_smul]
    refine Fintype.sum_equiv (Equiv.mulRight g⁻¹ |>.trans (Equiv.mulLeft g)) _ _ fun σ ↦ ?_
    change (TauCeti.spechtChar μ σ : ℂ) • (ρ g) ((ρ σ⁻¹) v) =
      (TauCeti.spechtChar μ (g * (σ * g⁻¹)) : ℂ) • (ρ (g * (σ * g⁻¹))⁻¹) ((ρ g) v)
    rw [← mul_assoc]
    have hconj : TauCeti.spechtChar μ (g * σ * g⁻¹) = TauCeti.spechtChar μ σ :=
      TauCeti.spechtChar_conj μ σ g
    rw [hconj]
    congr 1
    have h1 : (g * σ * g⁻¹)⁻¹ = g * σ⁻¹ * g⁻¹ := by group
    rw [h1]
    change ρ g (ρ σ⁻¹ v) = ρ (g * σ⁻¹ * g⁻¹) (ρ g v)
    rw [map_mul, map_mul]
    simp [← mul_apply_eq_comp, ← map_mul]
  have hscalar : ∃ c : ℂ, T = c • LinearMap.id := by
    have : CategoryTheory.Simple V := TauCeti.instSimpleSpechtModuleℂ ν
    have : Nontrivial V := by
      rw [← Module.finrank_pos_iff (R := ℂ), TauCeti.finrank_spechtModuleℂ]
      exact spechtDim_pos ν
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
    let K : Subrepresentation ρ :=
      { toSubmodule := LinearMap.ker (T - c • LinearMap.id)
        apply_mem_toSubmodule := fun g v hv ↦ by
          rw [LinearMap.mem_ker] at hv ⊢
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at hv ⊢
          have hTv : T (ρ g v) = ρ g (T v) :=
            (congrFun (congrArg DFunLike.coe (hT_comm g)) v).symm
          rw [hTv, show T v = c • v from sub_eq_zero.mp hv, map_smul, sub_self] }
    have hK_ne_bot : K ≠ ⊥ := by
      obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
      intro hbot
      have hv_mem : v ∈ K.toSubmodule := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          Module.End.mem_eigenspace_iff.mp hv.1, sub_self]
      rw [hbot] at hv_mem
      exact hv.2 (by simpa using hv_mem)
    have hK_top : K = ⊤ := by
      have hirr : Representation.IsIrreducible ρ := FDRep.isIrreducible_of_simple V
      exact (hirr.eq_bot_or_eq_top K).resolve_left hK_ne_bot
    refine ⟨c, ?_⟩
    ext v
    have hv : v ∈ LinearMap.ker (T - c • LinearMap.id) := by
      change v ∈ K.toSubmodule
      rw [hK_top]; trivial
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at hv
    exact sub_eq_zero.mp hv
  obtain ⟨c, hc⟩ := hscalar
  have htrT : LinearMap.trace ℂ V T = if μ = ν then (m.factorial : ℂ) else 0 := by
    dsimp [T]
    rw [map_sum]
    have hterm (σ : Equiv.Perm (Fin m)) :
        LinearMap.trace ℂ V ((TauCeti.spechtChar μ σ : ℂ) • ρ σ⁻¹) =
        ((TauCeti.spechtChar μ σ * TauCeti.spechtChar ν σ : ℤ) : ℂ) := by
      rw [map_smul, smul_eq_mul]
      have hch : LinearMap.trace ℂ V (ρ σ⁻¹) = (TauCeti.spechtChar ν σ⁻¹ : ℂ) :=
        TauCeti.character_spechtModuleℂ_intCast ν σ⁻¹
      rw [hch, spechtChar_inv]
      push_cast; ring
    simp_rw [hterm, ← Int.cast_sum, TauCeti.sum_perm_spechtChar_mul_spechtChar]
    split_ifs <;> simp
  have hc_eq : c = if μ = ν then (m.factorial : ℂ) / (spechtDim μ : ℂ) else 0 := by
    have hdim : LinearMap.trace ℂ V T = c * (spechtDim ν : ℂ) := by
      rw [hc, map_smul, LinearMap.trace_id, smul_eq_mul, TauCeti.finrank_spechtModuleℂ]
      rfl
    have hdim_ne : (spechtDim ν : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (spechtDim_pos ν))
    rw [htrT] at hdim
    by_cases hμν : μ = ν
    · subst hμν
      simp only [↓reduceIte] at hdim ⊢
      exact eq_div_of_mul_eq hdim_ne hdim.symm
    · simp only [hμν, ↓reduceIte] at hdim ⊢
      exact (mul_eq_zero.mp hdim.symm).resolve_right hdim_ne
  have hcomp : LinearMap.trace ℂ V (T ∘ₗ ρ τ) =
      ∑ σ : Equiv.Perm (Fin m),
        (TauCeti.spechtChar μ σ : ℂ) * (TauCeti.spechtChar ν (σ⁻¹ * τ) : ℂ) := by
    have hTτ : T ∘ₗ ρ τ =
        ∑ σ : Equiv.Perm (Fin m), (TauCeti.spechtChar μ σ : ℂ) • (ρ σ⁻¹ ∘ₗ ρ τ) := by
      ext v
      simp [T, LinearMap.sum_apply]
    rw [hTτ, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    congr 1
    have hmul : ρ σ⁻¹ ∘ₗ ρ τ = ρ (σ⁻¹ * τ) := (map_mul ρ σ⁻¹ τ).symm
    rw [hmul]
    exact TauCeti.character_spechtModuleℂ_intCast ν (σ⁻¹ * τ)
  have htrτ : LinearMap.trace ℂ V (ρ τ) = (TauCeti.spechtChar ν τ : ℂ) :=
    TauCeti.character_spechtModuleℂ_intCast ν τ
  rw [← hcomp, hc, LinearMap.smul_comp, LinearMap.id_comp, map_smul, smul_eq_mul, htrτ, hc_eq]
  split_ifs with hμν
  · subst hμν; rfl
  · simp

theorem schurProj_eq_sum_permMatrix (r m : ℕ) (μ : m.Partition) :
    schurProj r m μ =
      ((spechtDim μ : ℂ) / (m.factorial : ℂ)) •
        ∑ π : Equiv.Perm (Fin m), (TauCeti.spechtChar μ π : ℂ) • permMatrix r m π := by
  unfold schurProj; rfl

theorem schurProj_commute_permMatrix (r m : ℕ) (μ : m.Partition) (π : Equiv.Perm (Fin m)) :
    schurProj r m μ * permMatrix r m π = permMatrix r m π * schurProj r m μ := by
  unfold schurProj
  rw [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight π |>.trans (Equiv.mulLeft π⁻¹)) _ _ fun σ ↦ ?_
  change (TauCeti.spechtChar μ σ : ℂ) • permMatrix r m σ * permMatrix r m π =
    permMatrix r m π * ((TauCeti.spechtChar μ (π⁻¹ * (σ * π)) : ℂ) •
      permMatrix r m (π⁻¹ * (σ * π)))
  rw [Matrix.smul_mul, Matrix.mul_smul, permMatrix_mul, permMatrix_mul]
  have hconj : π⁻¹ * (σ * π) = π⁻¹ * σ * (π⁻¹)⁻¹ := by group
  rw [hconj, TauCeti.spechtChar_conj]
  congr 2
  group

theorem schurProj_isHermitian (r m : ℕ) (μ : m.Partition) :
    (schurProj r m μ).IsHermitian := by
  unfold schurProj
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hstar_coeff : star ((spechtDim μ : ℂ) / (m.factorial : ℂ)) =
      (spechtDim μ : ℂ) / (m.factorial : ℂ) := by
    simp
  rw [hstar_coeff]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin m))) _ _ fun π ↦ ?_
  simp only [Equiv.inv_apply, Matrix.conjTranspose_smul, permMatrix_conjTranspose,
    Complex.star_def, map_intCast, spechtChar_inv]

theorem schurProj_mul (r m : ℕ) (μ ν : m.Partition) :
    schurProj r m μ * schurProj r m ν = if μ = ν then schurProj r m μ else 0 := by
  unfold schurProj
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, permMatrix_mul]
  have hrew :
      ∑ σ : Equiv.Perm (Fin m), ∑ ρ : Equiv.Perm (Fin m),
        ((TauCeti.spechtChar μ σ : ℂ) * (TauCeti.spechtChar ν ρ : ℂ)) • permMatrix r m (σ * ρ) =
      ∑ τ : Equiv.Perm (Fin m),
        (∑ σ : Equiv.Perm (Fin m),
          (TauCeti.spechtChar μ σ : ℂ) * (TauCeti.spechtChar ν (σ⁻¹ * τ) : ℂ)) •
          permMatrix r m τ := by
    have hinner (σ : Equiv.Perm (Fin m)) :
        ∑ ρ : Equiv.Perm (Fin m),
          ((TauCeti.spechtChar μ σ : ℂ) * (TauCeti.spechtChar ν ρ : ℂ)) • permMatrix r m (σ * ρ) =
        ∑ τ : Equiv.Perm (Fin m),
          ((TauCeti.spechtChar μ σ : ℂ) * (TauCeti.spechtChar ν (σ⁻¹ * τ) : ℂ)) •
            permMatrix r m τ :=
      Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun ρ ↦ by simp
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Finset.sum_smul]
  rw [hrew]
  simp_rw [sum_spechtChar_mul_spechtChar_inv_mul]
  split_ifs with hμν
  · subst hμν
    simp_rw [mul_smul, ← Finset.smul_sum, smul_smul]
    congr 1
    have hf : (spechtDim μ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (spechtDim_pos μ))
    have hm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hf, hm]
  · simp

theorem schurProj_posSemidef (r m : ℕ) (μ : m.Partition) :
    (schurProj r m μ).PosSemidef := by
  have hsq : (schurProj r m μ)ᴴ * schurProj r m μ = schurProj r m μ := by
    rw [(schurProj_isHermitian r m μ).eq, schurProj_mul]
    simp
  rw [← hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem schurProj_commute_tensorPowMatrix {r m : ℕ} (μ : m.Partition)
    (A : Matrix (Fin r) (Fin r) ℂ) :
    schurProj r m μ * tensorPowMatrix A m = tensorPowMatrix A m * schurProj r m μ := by
  unfold schurProj
  rw [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, permMatrix_commute_tensorPowMatrix]

theorem sum_schurProj (r m : ℕ) : ∑ μ : m.Partition, schurProj r m μ = 1 := by
  unfold schurProj
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hterm (π : Equiv.Perm (Fin m)) :
      ∑ μ : m.Partition,
        ((spechtDim μ : ℂ) / (m.factorial : ℂ) * (TauCeti.spechtChar μ π : ℂ)) •
          permMatrix r m π =
      (if π = 1 then (1 : ℂ) else 0) • permMatrix r m π := by
    rw [← Finset.sum_smul]
    congr 1
    have hreg := TauCeti.sum_finrank_spechtModule_mul_spechtChar π
    have hregC :
        ∑ μ : m.Partition, (spechtDim μ : ℂ) * (TauCeti.spechtChar μ π : ℂ) =
          if π = 1 then (m.factorial : ℂ) else 0 := by
      have hcast :
          ((∑ μ : m.Partition, (spechtDim μ : ℤ) * TauCeti.spechtChar μ π : ℤ) : ℂ) =
          ((if π = 1 then (m.factorial : ℤ) else 0 : ℤ) : ℂ) := by
        exact_mod_cast hreg
      simpa [Int.cast_sum, spechtDim] using hcast
    have hm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    calc
      ∑ μ : m.Partition, (spechtDim μ : ℂ) / (m.factorial : ℂ) * (TauCeti.spechtChar μ π : ℂ)
        = (m.factorial : ℂ)⁻¹ *
            ∑ μ : m.Partition, (spechtDim μ : ℂ) * (TauCeti.spechtChar μ π : ℂ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ ↦ by ring
      _ = (m.factorial : ℂ)⁻¹ * (if π = 1 then (m.factorial : ℂ) else 0) := by rw [hregC]
      _ = if π = 1 then 1 else 0 := by split_ifs <;> simp [hm]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
  · simp [permMatrix_one]
  · intro π _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Block trace identity (`eq:trace-block`, `eq:appendix-block-trace`)**:
`tr(P_μ diag(a)^{⊗m} P_π) = s_μ(a) χ^μ(π)`. -/
theorem trace_schurProj_mul_diag_mul_perm {r m : ℕ} (μ : m.Partition)
    (a : Fin r → ℂ) (π : Equiv.Perm (Fin m)) :
    (schurProj r m μ * tensorPowMatrix (Matrix.diagonal a) m * permMatrix r m π).trace =
      MvPolynomial.aeval a (TauCeti.schurPoly (Fin r) ℂ μ) * (TauCeti.spechtChar μ π : ℂ) := by
  unfold schurProj
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Finset.sum_mul,
    Finset.sum_mul, Matrix.trace_sum]
  have hterm (σ : Equiv.Perm (Fin m)) :
      ((TauCeti.spechtChar μ σ : ℂ) • permMatrix r m σ *
        tensorPowMatrix (Matrix.diagonal a) m * permMatrix r m π).trace =
      (TauCeti.spechtChar μ σ : ℂ) *
        MvPolynomial.aeval a (MvPolynomial.psumPart (Fin r) ℂ (σ * π).partition) := by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    rw [Matrix.mul_assoc, ← permMatrix_commute_tensorPowMatrix π, ← Matrix.mul_assoc,
      permMatrix_mul, trace_permMatrix_mul_tensorPowMatrix_diagonal]
  simp_rw [hterm]
  have hshift :
      ∑ σ : Equiv.Perm (Fin m),
        (TauCeti.spechtChar μ σ : ℂ) *
          MvPolynomial.aeval a (MvPolynomial.psumPart (Fin r) ℂ (σ * π).partition) =
      ∑ τ : Equiv.Perm (Fin m),
        (TauCeti.spechtChar μ (τ * π⁻¹) : ℂ) *
          MvPolynomial.aeval a (MvPolynomial.psumPart (Fin r) ℂ τ.partition) :=
    Fintype.sum_equiv (Equiv.mulRight π) _ _ fun σ ↦ by simp
  rw [hshift]
  have hp_expand (τ : Equiv.Perm (Fin m)) :
      MvPolynomial.aeval a (MvPolynomial.psumPart (Fin r) ℂ τ.partition) =
      ∑ ν : m.Partition,
        (TauCeti.spechtChar ν τ : ℂ) * MvPolynomial.aeval a (TauCeti.schurPoly (Fin r) ℂ ν) := by
    let ρ : m.Partition := (TauCeti.partitionEquivConjClasses m).symm (ConjClasses.mk τ)
    have hρ : ConjClasses.mk τ = TauCeti.partitionEquivConjClasses m ρ :=
      ((TauCeti.partitionEquivConjClasses m).apply_symm_apply (ConjClasses.mk τ)).symm
    have hpart :
        MvPolynomial.psumPart (Fin r) ℂ τ.partition = MvPolynomial.psumPart (Fin r) ℂ ρ :=
      (TauCeti.psumPart_eq_psumPart_partition (σ := Fin r) ℂ hρ).symm
    rw [hpart, TauCeti.psumPart_eq_sum_spechtCharValue_smul_schurPoly (σ := Fin r) (R := ℂ) ρ,
      map_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [map_zsmul, zsmul_eq_mul]
    congr 1
    exact_mod_cast TauCeti.spechtCharValue_eq_spechtChar ν ρ hρ
  have hinner (ν : m.Partition) :
      ∑ τ : Equiv.Perm (Fin m),
        (TauCeti.spechtChar μ (τ * π⁻¹) : ℂ) *
          ((TauCeti.spechtChar ν τ : ℂ) * MvPolynomial.aeval a (TauCeti.schurPoly (Fin r) ℂ ν)) =
      (if ν = μ then
        ((m.factorial : ℂ) / (spechtDim ν : ℂ)) * (TauCeti.spechtChar ν π : ℂ) else 0) *
        MvPolynomial.aeval a (TauCeti.schurPoly (Fin r) ℂ ν) := by
    have hrw :
        ∑ τ : Equiv.Perm (Fin m),
          (TauCeti.spechtChar μ (τ * π⁻¹) : ℂ) *
            ((TauCeti.spechtChar ν τ : ℂ) *
              MvPolynomial.aeval a (TauCeti.schurPoly (Fin r) ℂ ν)) =
        (∑ τ : Equiv.Perm (Fin m),
          (TauCeti.spechtChar ν τ : ℂ) * (TauCeti.spechtChar μ (τ⁻¹ * π) : ℂ)) *
          MvPolynomial.aeval a (TauCeti.schurPoly (Fin r) ℂ ν) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hinv : TauCeti.spechtChar μ (τ⁻¹ * π) = TauCeti.spechtChar μ (τ * π⁻¹) := by
        rw [← spechtChar_inv μ (τ⁻¹ * π)]
        have : (τ⁻¹ * π)⁻¹ = π⁻¹ * τ := by group
        rw [this]
        have hconj : π⁻¹ * τ = π⁻¹ * (τ * π⁻¹) * (π⁻¹)⁻¹ := by group
        rw [hconj, TauCeti.spechtChar_conj]
      rw [hinv]; ring
    rw [hrw, sum_spechtChar_mul_spechtChar_inv_mul]
  have hsum_comm :
      ∑ τ : Equiv.Perm (Fin m),
        (TauCeti.spechtChar μ (τ * π⁻¹) : ℂ) *
          MvPolynomial.aeval a (MvPolynomial.psumPart (Fin r) ℂ τ.partition) =
      ∑ ν : m.Partition,
        (if ν = μ then
          ((m.factorial : ℂ) / (spechtDim ν : ℂ)) * (TauCeti.spechtChar ν π : ℂ) else 0) *
          MvPolynomial.aeval a (TauCeti.schurPoly (Fin r) ℂ ν) := by
    calc
      ∑ τ : Equiv.Perm (Fin m),
          (TauCeti.spechtChar μ (τ * π⁻¹) : ℂ) *
            MvPolynomial.aeval a (MvPolynomial.psumPart (Fin r) ℂ τ.partition)
        = ∑ τ : Equiv.Perm (Fin m), ∑ ν : m.Partition,
            (TauCeti.spechtChar μ (τ * π⁻¹) : ℂ) *
              ((TauCeti.spechtChar ν τ : ℂ) *
                MvPolynomial.aeval a (TauCeti.schurPoly (Fin r) ℂ ν)) := by
            refine Finset.sum_congr rfl fun τ _ ↦ ?_
            rw [hp_expand τ, Finset.mul_sum]
      _ = ∑ ν : m.Partition, ∑ τ : Equiv.Perm (Fin m),
            (TauCeti.spechtChar μ (τ * π⁻¹) : ℂ) *
              ((TauCeti.spechtChar ν τ : ℂ) *
                MvPolynomial.aeval a (TauCeti.schurPoly (Fin r) ℂ ν)) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun ν _ ↦ hinner ν
  rw [hsum_comm, Finset.sum_eq_single μ]
  · simp only [↓reduceIte]
    have hf : (spechtDim μ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (spechtDim_pos μ))
    have hm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hf, hm]
  · intro ν _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- For a Hermitian matrix `W` with eigenvalues `λ`, `schurPolyEval W μ = s_μ(λ)`. -/
theorem schurPolyEval_of_isHermitian {r m : ℕ} {W : Matrix (Fin r) (Fin r) ℂ}
    (hW : W.IsHermitian) (μ : m.Partition) :
    schurPolyEval W μ =
      MvPolynomial.aeval (fun i : Fin r ↦ (hW.eigenvalues i : ℂ))
        (TauCeti.schurPoly (Fin r) ℂ μ) := by
  unfold schurPolyEval
  let U : Matrix (Fin r) (Fin r) ℂ := (hW.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin r) ℂ := hW.eigenvectorUnitary.2
  have hspec : W = U * Matrix.diagonal (fun i ↦ (hW.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      hW.spectral_theorem
  have hU_inv : tensorPowMatrix Uᴴ m * tensorPowMatrix U m = 1 := by
    have h1 : Uᴴ * U = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU_mem
    rw [← tensorPowMatrix_mul, h1, tensorPowMatrix_one]
  have htr :
      (schurProj r m μ * tensorPowMatrix W m).trace =
      (schurProj r m μ *
        tensorPowMatrix (Matrix.diagonal (fun i ↦ (hW.eigenvalues i : ℂ))) m).trace := by
    let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i ↦ (hW.eigenvalues i : ℂ))
    change (schurProj r m μ * tensorPowMatrix W m).trace =
      (schurProj r m μ * tensorPowMatrix D m).trace
    calc
      (schurProj r m μ * tensorPowMatrix W m).trace
        = (schurProj r m μ *
            (tensorPowMatrix U m * tensorPowMatrix D m * tensorPowMatrix Uᴴ m)).trace := by
          rw [hspec, tensorPowMatrix_mul, tensorPowMatrix_mul]
      _ = ((schurProj r m μ * tensorPowMatrix U m * tensorPowMatrix D m) *
            tensorPowMatrix Uᴴ m).trace := by
          simp only [Matrix.mul_assoc]
      _ = (tensorPowMatrix Uᴴ m *
            (schurProj r m μ * tensorPowMatrix U m * tensorPowMatrix D m)).trace :=
          Matrix.trace_mul_comm _ _
      _ = ((tensorPowMatrix Uᴴ m * tensorPowMatrix U m) *
            (schurProj r m μ * tensorPowMatrix D m)).trace := by
          rw [schurProj_commute_tensorPowMatrix]; simp only [Matrix.mul_assoc]
      _ = (schurProj r m μ * tensorPowMatrix D m).trace := by
          rw [hU_inv, Matrix.one_mul]
  rw [htr]
  have hdiag := trace_schurProj_mul_diag_mul_perm μ (fun i ↦ (hW.eigenvalues i : ℂ)) 1
  rw [permMatrix_one, Matrix.mul_one, TauCeti.spechtChar_one] at hdiag
  rw [hdiag]
  have hf : (spechtDim μ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (spechtDim_pos μ))
  change (spechtDim μ : ℂ)⁻¹ *
      (MvPolynomial.aeval (fun i ↦ (hW.eigenvalues i : ℂ)) (TauCeti.schurPoly (Fin r) ℂ μ) *
        (spechtDim μ : ℂ)) = _
  field_simp [hf]

/-- Schur polynomial homogeneity on matrices: `s_μ(c • W) = c^m * s_μ(W)`. -/
theorem schurPolyEval_smul {r m : ℕ} (c : ℂ) (W : Matrix (Fin r) (Fin r) ℂ) (μ : m.Partition) :
    schurPolyEval (c • W) μ = c ^ m * schurPolyEval W μ := by
  unfold schurPolyEval
  rw [tensorPowMatrix_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Identity `(∑ i, x i)^m = ∑_{μ ⊢ m} f^μ s_μ(x)` (`eq:p1-schur`). -/
theorem sum_spechtDim_mul_schurPoly (r m : ℕ) (x : Fin r → ℂ) :
    ∑ μ : m.Partition,
        (spechtDim μ : ℂ) * MvPolynomial.aeval x (TauCeti.schurPoly (Fin r) ℂ μ) =
      (∑ i : Fin r, x i) ^ m := by
  have hterm (μ : m.Partition) :
      (spechtDim μ : ℂ) * MvPolynomial.aeval x (TauCeti.schurPoly (Fin r) ℂ μ) =
      (schurProj r m μ * tensorPowMatrix (Matrix.diagonal x) m).trace := by
    have h := trace_schurProj_mul_diag_mul_perm μ x 1
    rw [permMatrix_one, Matrix.mul_one, TauCeti.spechtChar_one] at h
    rw [h, mul_comm]
    rfl
  simp_rw [hterm]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, sum_schurProj, Matrix.one_mul, tensorPowMatrix_trace,
    Matrix.trace_diagonal]

end SchurWeylProjectors

/-! ### Appendix A and Lemma 3.5: Doubly correlated Wishart Schur moment (`lem:wishart-schur`) -/

section WishartSchur

private lemma ginibreComplex_eq_map_unvec (r : ℕ) :
    complexGinibre r r =
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin r × Fin r → ℂ) 1).map
        (fun v : Fin r × Fin r → ℂ ↦ Matrix.of fun i j ↦ v (j, i)) := by
  let unvec : (Fin r × Fin r → ℂ) → Matrix (Fin r) (Fin r) ℂ :=
    fun v ↦ Matrix.of fun i j ↦ v (j, i)
  have hunvec_cont : Continuous unvec :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (j, i)
  have hvec_cont : Continuous (Matrix.vec (m := Fin r) (n := Fin r) (R := ℂ)) :=
    continuous_pi fun p : Fin r × Fin r ↦ (continuous_apply p.1).comp (continuous_apply p.2)
  rw [← map_vec_complexGinibre r r,
    Measure.map_map hunvec_cont.measurable hvec_cont.measurable]
  have hid : unvec ∘ Matrix.vec = id := by ext X i j; rfl
  rw [hid, Measure.map_id]

/-- Entrywise integrability of `(Z diag(b) Z^*)^{⊗m}` under the complex Ginibre law. -/
theorem integrable_tensorPowMatrix_ginibre {r m : ℕ} (b : Fin r → ℂ) (f g : Fin m → Fin r) :
    Integrable (fun Z : Matrix (Fin r) (Fin r) ℂ ↦
      tensorPowMatrix (Z * Matrix.diagonal b * Zᴴ) m f g)
      (complexGinibre r r) := by
  let unvec : (Fin r × Fin r → ℂ) → Matrix (Fin r) (Fin r) ℂ :=
    fun v ↦ Matrix.of fun i j ↦ v (j, i)
  have hunvec_cont : Continuous unvec :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (j, i)
  rw [ginibreComplex_eq_map_unvec r, integrable_map_measure]
  · have hentry (v : Fin r × Fin r → ℂ) :
        tensorPowMatrix (unvec v * Matrix.diagonal b * (unvec v)ᴴ) m f g =
        ∑ α : Fin m → Fin r,
          (∏ t : Fin m, b (α t)) *
          ((∏ t : Fin m, v (α t, f t)) * (∏ t : Fin m, star (v (α t, g t)))) := by
      simp only [tensorPowMatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.conjTranspose_apply, unvec, Matrix.of_apply]
      have hfactor (t : Fin m) :
          (∑ x : Fin r, (∑ y : Fin r, v (y, f t) * (if y = x then b y else 0)) *
            star (v (x, g t))) =
          ∑ x : Fin r, b x * (v (x, f t) * star (v (x, g t))) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_eq_single x]
        · simp; ring
        · intro y _ hy; simp [hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hfactor]
      rw [Fintype.prod_sum (fun t x ↦ b x * (v (x, f t) * star (v (x, g t))))]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp_rw [Finset.prod_mul_distrib]
    change Integrable (fun v ↦ tensorPowMatrix (unvec v * Matrix.diagonal b * (unvec v)ᴴ) m f g) _
    simp_rw [hentry]
    refine integrable_finsetSum _ fun α _ ↦ ?_
    have hi := TauCeti.Probability.integrable_prod_mul_prod_conj_sub_properComplexGaussianMeasure
      (m := (0 : Fin r × Fin r → ℂ)) (C := 1) Finset.univ Finset.univ
      (fun t : Fin m ↦ (α t, f t)) (fun t : Fin m ↦ (α t, g t)) 0 0
    simpa using hi.const_mul (∏ t : Fin m, b (α t))
  · refine Continuous.aestronglyMeasurable ?_
    simp only [tensorPowMatrix_apply]
    refine continuous_finsetProd _ fun t _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine continuous_finsetSum _ fun x _ ↦ ?_
    refine Continuous.mul ?_ (Complex.continuous_conj.comp
      ((continuous_apply x).comp (continuous_apply (g t))))
    refine continuous_finsetSum _ fun y _ ↦ ?_
    have hZ : Continuous (fun Z : Matrix (Fin r) (Fin r) ℂ ↦ Z (f t) y) :=
      (continuous_apply y).comp (continuous_apply (f t))
    exact hZ.mul continuous_const
  · exact hunvec_cont.measurable.aemeasurable

/-- **Appendix A (`eq:wick-tensor`)**: for a standard `r × r` complex Ginibre matrix `Z` and
diagonal matrix `B = diag(b)`, `𝔼[(Z B Z^*)^{⊗m}] = ∑_{π ∈ S_m} p_π(b) P_π`. -/
theorem ginibre_wishart_tensor_expectation {r m : ℕ} (b : Fin r → ℂ) :
    matrixIntegral (fun Z : Matrix (Fin r) (Fin r) ℂ ↦
      tensorPowMatrix (Z * Matrix.diagonal b * Zᴴ) m)
      (complexGinibre r r) =
    ∑ π : Equiv.Perm (Fin m),
      MvPolynomial.aeval b (MvPolynomial.psumPart (Fin r) ℂ π.partition) • permMatrix r m π := by
  let unvec : (Fin r × Fin r → ℂ) → Matrix (Fin r) (Fin r) ℂ :=
    fun v ↦ Matrix.of fun i j ↦ v (j, i)
  have hunvec_cont : Continuous unvec :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (j, i)
  ext f g
  rw [matrixIntegral_apply, ginibreComplex_eq_map_unvec r]
  have hcont_entry :
      Continuous (fun Z : Matrix (Fin r) (Fin r) ℂ ↦
        tensorPowMatrix (Z * Matrix.diagonal b * Zᴴ) m f g) := by
    simp only [tensorPowMatrix_apply]
    refine continuous_finsetProd _ fun t _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine continuous_finsetSum _ fun x _ ↦ ?_
    refine Continuous.mul ?_ (Complex.continuous_conj.comp
      ((continuous_apply x).comp (continuous_apply (g t))))
    refine continuous_finsetSum _ fun y _ ↦ ?_
    have hZ : Continuous (fun Z : Matrix (Fin r) (Fin r) ℂ ↦ Z (f t) y) :=
      (continuous_apply y).comp (continuous_apply (f t))
    exact hZ.mul continuous_const
  rw [integral_map hunvec_cont.measurable.aemeasurable hcont_entry.aestronglyMeasurable]
  have hentry (v : Fin r × Fin r → ℂ) :
      tensorPowMatrix (unvec v * Matrix.diagonal b * (unvec v)ᴴ) m f g =
      ∑ α : Fin m → Fin r,
        (∏ t : Fin m, b (α t)) *
        ((∏ t : Fin m, (v (α t, f t) - 0)) * (∏ t : Fin m, star (v (α t, g t) - 0))) := by
    simp only [sub_zero, tensorPowMatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, unvec, Matrix.of_apply]
    have hfactor (t : Fin m) :
        (∑ x : Fin r, (∑ y : Fin r, v (y, f t) * (if y = x then b y else 0)) *
          star (v (x, g t))) =
        ∑ x : Fin r, b x * (v (x, f t) * star (v (x, g t))) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single x]
      · simp; ring
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hfactor]
    rw [Fintype.prod_sum (fun t x ↦ b x * (v (x, f t) * star (v (x, g t))))]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp_rw [Finset.prod_mul_distrib]
  simp_rw [hentry]
  rw [integral_finsetSum _ fun α _ ↦ by
    have hi := TauCeti.Probability.integrable_prod_mul_prod_conj_sub_properComplexGaussianMeasure
      (m := (0 : Fin r × Fin r → ℂ)) (C := 1) Finset.univ Finset.univ
      (fun t : Fin m ↦ (α t, f t)) (fun t : Fin m ↦ (α t, g t)) 0 0
    simpa using hi.const_mul (∏ t : Fin m, b (α t))]
  have hwick (α : Fin m → Fin r) :
      (∫ v, (∏ t : Fin m, b (α t)) *
          ((∏ t : Fin m, (v (α t, f t) - 0)) * (∏ t : Fin m, star (v (α t, g t) - 0)))
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 1) =
      (∏ t : Fin m, b (α t)) *
        ∑ π : Equiv.Perm (Fin m),
          ∏ t : Fin m, if (α t, f t) = (α (π t), g (π t)) then (1 : ℂ) else 0 := by
    rw [integral_const_mul]
    congr 1
    have hw :=
      TauCeti.Probability.integral_prod_mul_prod_conj_sub_properComplexGaussianMeasure_eq_permanent
        (m := (0 : Fin r × Fin r → ℂ)) (C := 1) Matrix.PosSemidef.one
        (fun t : Fin m ↦ (α t, f t)) (fun t : Fin m ↦ (α t, g t))
    simp only [Pi.zero_apply, sub_zero, Matrix.permanent, Matrix.submatrix_apply,
      Matrix.one_apply] at hw ⊢
    rw [hw]
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin m))) _ _ fun π ↦ ?_
    refine (Equiv.prod_comp π.symm (fun t ↦
      if (α (π t), f (π t)) = (α t, g t) then (1 : ℂ) else 0)).symm.trans ?_
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp only [Equiv.apply_symm_apply, Equiv.inv_apply]
    rfl
  simp_rw [hwick, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum_α (π : Equiv.Perm (Fin m)) :
      (∑ α : Fin m → Fin r, (∏ t : Fin m, b (α t)) *
        ∏ t : Fin m, if (α t, f t) = (α (π t), g (π t)) then (1 : ℂ) else 0) =
      MvPolynomial.aeval b (MvPolynomial.psumPart (Fin r) ℂ π.partition) *
        permMatrix r m π⁻¹ f g := by
    rw [TauCeti.psumPart_partition_eq_sum_prod_X, map_sum, Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [map_prod, MvPolynomial.aeval_X, permMatrix_apply]
    have hiff : (∀ t, (α t, f t) = (α (π t), g (π t))) ↔
        (α ∘ π = α ∧ (fun t ↦ f (π.symm t)) = g) := by
      constructor
      · intro h
        refine ⟨funext fun t ↦ (Prod.mk.inj (h t)).1.symm, funext fun t ↦ ?_⟩
        have ht := (Prod.mk.inj (h (π.symm t))).2
        simpa using ht
      · rintro ⟨hα, hfg⟩ t
        have h1 : α (π t) = α t := congrFun hα t
        have h2 : f t = g (π t) := by
          have := congrFun hfg (π t)
          simpa using this
        exact Prod.ext h1.symm h2
    change (∏ t, b (α t)) *
        (∏ t, if (α t, f t) = (α (π t), g (π t)) then (1 : ℂ) else 0) =
      (if α ∘ ⇑π = α then ∏ t, b (α t) else 0) *
        if (fun t ↦ f (π.symm t)) = g then 1 else 0
    by_cases hcond : ∀ t, (α t, f t) = (α (π t), g (π t))
    · rcases hiff.mp hcond with ⟨hα, hfg⟩
      have hprod1 :
          (∏ t : Fin m, if (α t, f t) = (α (π t), g (π t)) then (1 : ℂ) else 0) = 1 :=
        Finset.prod_eq_one fun t _ ↦ by simp [hcond t]
      rw [hprod1, mul_one]
      simp [hα, hfg]
    · have hprod0 :
          (∏ t : Fin m, if (α t, f t) = (α (π t), g (π t)) then (1 : ℂ) else 0) = 0 := by
        push Not at hcond
        obtain ⟨t, ht⟩ := hcond
        exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])
      rw [hprod0, mul_zero]
      have hnot : ¬ (α ∘ π = α ∧ (fun t ↦ f (π.symm t)) = g) := mt hiff.mpr hcond
      by_cases hα : α ∘ π = α
      · have hfg : (fun t ↦ f (π.symm t)) ≠ g := fun h ↦ hnot ⟨hα, h⟩
        simp [hα, hfg]
      · simp [hα]
  simp_rw [hsum_α]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin m))) _ _ fun π ↦ ?_
  simp only [Equiv.inv_apply, perm_inv_partition]

/-- **Lemma 3.5 (Doubly correlated Wishart Schur moment, `lem:wishart-schur`)**:
for nonnegative vectors `a, b : Fin r → ℝ`, `A = diag(a)`, `B = diag(b)`, and
`W = A^{1/2} Z B Z^* A^{1/2}` with `Z ~ complexGinibre r r`,
`𝔼[s_μ(W)] = (m! / f^μ) s_μ(a) s_μ(b)`. -/
theorem wishart_schur_moment {r m : ℕ} (a b : Fin r → ℝ) (ha : ∀ i, 0 ≤ a i)
    (μ : m.Partition) :
    (∫ Z : Matrix (Fin r) (Fin r) ℂ,
      schurPolyEval
        (Matrix.diagonal (fun i ↦ (Real.sqrt (a i) : ℂ)) * Z *
          Matrix.diagonal (fun i ↦ (b i : ℂ)) * Zᴴ *
          Matrix.diagonal (fun i ↦ (Real.sqrt (a i) : ℂ))) μ
      ∂complexGinibre r r) =
    ((m.factorial : ℂ) / (spechtDim μ : ℂ)) *
      MvPolynomial.aeval (fun i ↦ (a i : ℂ)) (TauCeti.schurPoly (Fin r) ℂ μ) *
      MvPolynomial.aeval (fun i ↦ (b i : ℂ)) (TauCeti.schurPoly (Fin r) ℂ μ) := by
  let Ahalf : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i ↦ (Real.sqrt (a i) : ℂ))
  let A : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i ↦ (a i : ℂ))
  let B : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i ↦ (b i : ℂ))
  have hAsq : Ahalf * Ahalf = A := by
    ext i j
    simp only [Ahalf, A, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ha i)]
    · rfl
  have htr_eq (Z : Matrix (Fin r) (Fin r) ℂ) :
      schurPolyEval (Ahalf * Z * B * Zᴴ * Ahalf) μ =
      ((spechtDim μ : ℂ)⁻¹) *
        (schurProj r m μ * tensorPowMatrix A m * tensorPowMatrix (Z * B * Zᴴ) m).trace := by
    unfold schurPolyEval
    congr 1
    have hassoc : Ahalf * Z * B * Zᴴ * Ahalf = Ahalf * (Z * B * Zᴴ) * Ahalf := by
      simp [Matrix.mul_assoc]
    rw [hassoc, tensorPowMatrix_mul, tensorPowMatrix_mul]
    calc
      (schurProj r m μ * (tensorPowMatrix Ahalf m * tensorPowMatrix (Z * B * Zᴴ) m *
          tensorPowMatrix Ahalf m)).trace
        = (tensorPowMatrix Ahalf m * (schurProj r m μ * tensorPowMatrix Ahalf m *
            tensorPowMatrix (Z * B * Zᴴ) m)).trace := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = ((tensorPowMatrix Ahalf m * tensorPowMatrix Ahalf m) *
            (schurProj r m μ * tensorPowMatrix (Z * B * Zᴴ) m)).trace := by
          rw [schurProj_commute_tensorPowMatrix]; simp only [Matrix.mul_assoc]
      _ = (tensorPowMatrix A m * (schurProj r m μ * tensorPowMatrix (Z * B * Zᴴ) m)).trace := by
          rw [← tensorPowMatrix_mul, hAsq]
      _ = (schurProj r m μ * tensorPowMatrix A m * tensorPowMatrix (Z * B * Zᴴ) m).trace := by
          rw [← Matrix.mul_assoc, ← schurProj_commute_tensorPowMatrix]
  change (∫ Z : Matrix (Fin r) (Fin r) ℂ,
      schurPolyEval (Ahalf * Z * B * Zᴴ * Ahalf) μ
      ∂complexGinibre r r) = _
  simp_rw [htr_eq]
  rw [integral_const_mul]
  let P : Matrix (Fin m → Fin r) (Fin m → Fin r) ℂ := schurProj r m μ * tensorPowMatrix A m
  have hint := integrable_tensorPowMatrix_ginibre (m := m) (fun i ↦ (b i : ℂ))
  have htr_int :
      (∫ Z : Matrix (Fin r) (Fin r) ℂ, (P * tensorPowMatrix (Z * B * Zᴴ) m).trace
        ∂complexGinibre r r) =
      (P * matrixIntegral (fun Z ↦ tensorPowMatrix (Z * B * Zᴴ) m)
        (complexGinibre r r)).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, matrixIntegral_apply]
    rw [integral_finsetSum _ fun f _ ↦
      integrable_finsetSum _ fun g _ ↦ (hint g f).const_mul (P f g)]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [integral_finsetSum _ fun g _ ↦ (hint g f).const_mul (P f g)]
    refine Finset.sum_congr rfl fun g _ ↦ integral_const_mul _ _
  rw [htr_int, ginibre_wishart_tensor_expectation]
  dsimp only [P]
  rw [Finset.mul_sum, Matrix.trace_sum]
  have hterm (π : Equiv.Perm (Fin m)) :
      (schurProj r m μ * tensorPowMatrix A m *
        (MvPolynomial.aeval (fun i ↦ (b i : ℂ)) (MvPolynomial.psumPart (Fin r) ℂ π.partition) •
          permMatrix r m π)).trace =
      MvPolynomial.aeval (fun i ↦ (a i : ℂ)) (TauCeti.schurPoly (Fin r) ℂ μ) *
        ((TauCeti.spechtChar μ π : ℂ) *
          MvPolynomial.aeval (fun i ↦ (b i : ℂ))
            (MvPolynomial.psumPart (Fin r) ℂ π.partition)) := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      trace_schurProj_mul_diag_mul_perm μ (fun i ↦ (a i : ℂ)) π]
    ring
  rw [Finset.sum_congr rfl fun π _ ↦ hterm π, ← Finset.mul_sum]
  have hfrob :
      ∑ π : Equiv.Perm (Fin m),
        (TauCeti.spechtChar μ π : ℂ) *
          MvPolynomial.aeval (fun i ↦ (b i : ℂ)) (MvPolynomial.psumPart (Fin r) ℂ π.partition) =
      (m.factorial : ℂ) *
        MvPolynomial.aeval (fun i ↦ (b i : ℂ)) (TauCeti.schurPoly (Fin r) ℂ μ) := by
    have h := congrArg (MvPolynomial.aeval (fun i ↦ (b i : ℂ)))
      (TauCeti.sum_spechtChar_smul_psumPart (σ := Fin r) (R := ℂ) μ)
    simpa [map_sum, map_zsmul, map_nsmul, zsmul_eq_mul, nsmul_eq_mul] using h
  rw [hfrob]
  ring

end WishartSchur

end Papers.arxiv_2608_01770
