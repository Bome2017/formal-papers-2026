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

public import Papers.arxiv_2608_01770.WishartSchur
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Kronecker.Power
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.RepresentationTheory.ClassicalGroups.TensorPower.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.UnitaryTrick
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Character
import TauCeti.RepresentationTheory.Symmetric.ClassSize
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality
import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic
import TauCeti.RepresentationTheory.Symmetric.TensorAction.GeneralLinear

/-!
# Explicit Local-Unitary Twirl and Twirl Block Operators (Section 3.5 & Appendix B)

This module formalizes Appendix B and Lemma 3.6 (`lem:twirl`) of *Fidelity Estimation to a Known
Quantum State Is Nearly Quadratic in the Smaller Rank* (`arXiv:2608.01770`, Gye Jin Lee and
Sunghyeon Jo).

## Main definitions

* `diagSymProj`, `omegaBlock`: diagonal-permutation projector and explicit normalized twirl block
  density operators `Ω_μ` (`eq:Omega-lambda-explicit`, Appendix B).

## Main results

* `weylDim_pos_of_parts_le`: positivity of `d_μ` for `ℓ(μ) ≤ r`.
* `diagSymProj_properties`, `isDensityMatrix_omegaBlock`: Appendix B checks for `Ω_μ`.
* `explicit_local_unitary_twirl`: explicit local-unitary twirl (`lem:twirl`).
-/

public section

open Matrix Cslib.Quantum MeasureTheory ProbabilityTheory Filter
open scoped MatrixOrder ComplexOrder Kronecker BigOperators NNReal Topology

namespace Papers.arxiv_2608_01770

/-! ### Appendix B: Explicit twirl block operators `Ω_μ` -/

section OmegaBlocks

/-- Diagonal-permutation projector `(1 / m!) ∑_{π ∈ S_m} (P_μ P_π) ⊗ (P_μ P_π)` onto the
symmetric-group invariant subspace of the `(μ, μ)` Schur block. -/
noncomputable def diagSymProj (r m : ℕ) (μ : m.Partition) :
    Matrix ((Fin m → Fin r) × (Fin m → Fin r)) ((Fin m → Fin r) × (Fin m → Fin r)) ℂ :=
  ((m.factorial : ℂ)⁻¹) •
    ∑ π : Equiv.Perm (Fin m),
      (schurProj r m μ * permMatrix r m π) ⊗ₖ (schurProj r m μ * permMatrix r m π)

/-- Explicit normalized density operator `Ω_μ = d_μ⁻² (1 / m!) ∑_π (P_μ P_π) ⊗ (P_μ P_π)`
corresponding to `(I_{Q_μ^A} / d_μ) ⊗ (I_{Q_μ^B} / d_μ) ⊗ |Φ_μ^P⟩⟨Φ_μ^P|`
(`eq:Omega-lambda-explicit`, `app:twirl-checks`). -/
noncomputable def omegaBlock (r m : ℕ) (μ : m.Partition) :
    Matrix ((Fin m → Fin r) × (Fin m → Fin r)) ((Fin m → Fin r) × (Fin m → Fin r)) ℂ :=
  (((weylDim r μ : ℂ) ^ 2)⁻¹) • diagSymProj r m μ

private lemma kronecker_conjTranspose {ι κ : Type*} (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']

private lemma kronecker_sum_left {ι κ α : Type*} (s : Finset α) (f : α → Matrix ι ι ℂ)
    (B : Matrix κ κ ℂ) : (∑ a ∈ s, f a) ⊗ₖ B = ∑ a ∈ s, (f a ⊗ₖ B) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

private lemma kronecker_sum_right {ι κ α : Type*} (s : Finset α) (A : Matrix ι ι ℂ)
    (f : α → Matrix κ κ ℂ) : A ⊗ₖ (∑ a ∈ s, f a) = ∑ a ∈ s, (A ⊗ₖ f a) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

private theorem weylDim_eq_finrank_weylModule (r m : ℕ) (μ : m.Partition) :
    weylDim r μ =
      (Module.finrank ℂ
        (TauCeti.weylModuleOfShape ℂ r (YoungDiagram.ofPartition μ)).toSubmodule : ℝ) := by
  have hch := TauCeti.char_weylFDRepOfShape_ofPartition_diagonal (k := ℂ) (n := r) μ (fun _ ↦ 1)
  have hdiag1 : TauCeti.diagGL (fun _ : Fin r ↦ (1 : ℂˣ)) = 1 := map_one TauCeti.diagGL
  rw [hdiag1] at hch
  have hchar1 : (TauCeti.weylFDRepOfShape ℂ r (YoungDiagram.ofPartition μ)).character 1 =
      (Module.finrank ℂ
        (TauCeti.weylModuleOfShape ℂ r (YoungDiagram.ofPartition μ)).toSubmodule : ℂ) := by
    simp [FDRep.character]
  rw [hchar1] at hch
  have heval : MvPolynomial.eval (fun _ : Fin r ↦ ((1 : ℂˣ) : ℂ))
      (TauCeti.schurPoly (Fin r) ℂ μ) = (weylDim r μ : ℂ) := by
    rw [weylDim_cast]
    rfl
  rw [heval] at hch
  exact_mod_cast hch.symm

theorem weylDim_pos_of_parts_le {r m : ℕ} {μ : m.Partition} (hμ : μ.parts.card ≤ r) :
    0 < weylDim r μ := by
  rw [weylDim_eq_finrank_weylModule]
  have hcol : (YoungDiagram.ofPartition μ).colLen 0 ≤ r := by
    simpa [YoungDiagram.colLen_zero_ofPartition] using hμ
  have : Nontrivial (TauCeti.weylModuleOfShape ℂ r (YoungDiagram.ofPartition μ)).toSubmodule :=
    TauCeti.nontrivial_weylModuleOfShape (k := ℂ) (n := r) (YoungDiagram.ofPartition μ) hcol
  exact_mod_cast (Module.finrank_pos (R := ℂ)
    (M := (TauCeti.weylModuleOfShape ℂ r (YoungDiagram.ofPartition μ)).toSubmodule))

/-- Appendix B check: `diagSymProj r m μ` is Hermitian, idempotent, PSD, and has trace `d_μ²`. -/
theorem diagSymProj_properties (r m : ℕ) (μ : m.Partition) :
    (diagSymProj r m μ).IsHermitian ∧
    diagSymProj r m μ * diagSymProj r m μ = diagSymProj r m μ ∧
    (diagSymProj r m μ).PosSemidef ∧
    (diagSymProj r m μ).trace = (weylDim r μ : ℂ) ^ 2 := by
  have hcomm (π : Equiv.Perm (Fin m)) :
      schurProj r m μ * permMatrix r m π = permMatrix r m π * schurProj r m μ :=
    schurProj_commute_permMatrix r m μ π
  have hherm : (diagSymProj r m μ).IsHermitian := by
    unfold diagSymProj
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    simp only [Complex.star_def, map_inv₀, Complex.conj_natCast]
    congr 1
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin m))) _ _ fun π ↦ ?_
    simp only [Equiv.inv_apply, kronecker_conjTranspose, Matrix.conjTranspose_mul,
      (schurProj_isHermitian r m μ).eq, permMatrix_conjTranspose, ← hcomm]
  have hidem : diagSymProj r m μ * diagSymProj r m μ = diagSymProj r m μ := by
    unfold diagSymProj
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← Matrix.mul_kronecker_mul]
    have hprod (σ τ : Equiv.Perm (Fin m)) :
        (schurProj r m μ * permMatrix r m σ) * (schurProj r m μ * permMatrix r m τ) =
          schurProj r m μ * permMatrix r m (σ * τ) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (permMatrix r m σ), ← hcomm σ, Matrix.mul_assoc,
        ← Matrix.mul_assoc (schurProj r m μ), schurProj_mul]
      simp [permMatrix_mul]
    simp_rw [hprod]
    have hinner (σ : Equiv.Perm (Fin m)) :
        ∑ τ : Equiv.Perm (Fin m),
          (schurProj r m μ * permMatrix r m (σ * τ)) ⊗ₖ
          (schurProj r m μ * permMatrix r m (σ * τ)) =
        ∑ ρ : Equiv.Perm (Fin m),
          (schurProj r m μ * permMatrix r m ρ) ⊗ₖ
          (schurProj r m μ * permMatrix r m ρ) :=
      Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ ↦ rfl
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have hm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    congr 1
    field_simp [hm]
  have hpsd : (diagSymProj r m μ).PosSemidef := by
    have hsq : (diagSymProj r m μ)ᴴ * diagSymProj r m μ = diagSymProj r m μ := by
      rw [hherm.eq, hidem]
    rw [← hsq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have htr : (diagSymProj r m μ).trace = (weylDim r μ : ℂ) ^ 2 := by
    unfold diagSymProj
    rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
    have hterm (π : Equiv.Perm (Fin m)) :
        ((schurProj r m μ * permMatrix r m π) ⊗ₖ (schurProj r m μ * permMatrix r m π)).trace =
        (weylDim r μ : ℂ) ^ 2 * ((TauCeti.spechtChar μ π * TauCeti.spechtChar μ π : ℤ) : ℂ) := by
      rw [Matrix.trace_kronecker]
      have h1 := trace_schurProj_mul_diag_mul_perm μ (fun _ : Fin r ↦ (1 : ℂ)) π
      rw [Matrix.diagonal_one, tensorPowMatrix_one, Matrix.mul_one, ← weylDim_cast] at h1
      rw [h1]
      push_cast; ring
    simp_rw [hterm, ← Finset.mul_sum, ← Int.cast_sum,
      TauCeti.sum_perm_spechtChar_mul_spechtChar]
    simp only [↓reduceIte]
    have hm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    push_cast
    field_simp [hm]
  exact ⟨hherm, hidem, hpsd, htr⟩

theorem diagSymProj_eq_zero_of_lt_parts {r m : ℕ} {μ : m.Partition} (hμ : r < μ.parts.card) :
    diagSymProj r m μ = 0 := by
  obtain ⟨hherm, hidem, _, htr⟩ := diagSymProj_properties r m μ
  have htr0 : ((diagSymProj r m μ)ᴴ * diagSymProj r m μ).trace = 0 := by
    rw [hherm.eq, hidem, htr, weylDim_eq_zero_of_lt_parts hμ]
    simp
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htr0

/-- Appendix B check: for `μ.parts.card ≤ r`, `omegaBlock r m μ` is a density matrix supported
inside the `(μ, μ)` Schur block (`schurProj r m μ ⊗ₖ schurProj r m μ`). -/
theorem isDensityMatrix_omegaBlock {r m : ℕ} {μ : m.Partition} (hμ : μ.parts.card ≤ r) :
    IsDensityMatrix (omegaBlock r m μ) := by
  obtain ⟨_, _, hpsd, htr⟩ := diagSymProj_properties r m μ
  have hd_pos : 0 < weylDim r μ := weylDim_pos_of_parts_le hμ
  refine ⟨?_, ?_⟩
  · unfold omegaBlock
    have hnonneg : (0 : ℝ) ≤ (weylDim r μ ^ 2)⁻¹ := by positivity
    have hsmul : ((weylDim r μ : ℂ) ^ 2)⁻¹ • diagSymProj r m μ =
        ((weylDim r μ ^ 2)⁻¹ : ℝ) • diagSymProj r m μ := by
      ext p q
      simp [Matrix.smul_apply, Complex.real_smul]
    rw [hsmul]
    exact hpsd.smul hnonneg
  · unfold omegaBlock
    rw [Matrix.trace_smul, smul_eq_mul, htr]
    have hd_ne : (weylDim r μ : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt hd_pos))
    exact inv_mul_cancel₀ hd_ne

theorem schurProj_kronecker_mul_omegaBlock (r m : ℕ) (μ : m.Partition) :
    (schurProj r m μ ⊗ₖ schurProj r m μ) * omegaBlock r m μ = omegaBlock r m μ := by
  unfold omegaBlock diagSymProj
  rw [Matrix.mul_smul, Matrix.mul_smul, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, schurProj_mul]
  simp

end OmegaBlocks

/-! ### Lemma 3.6: Explicit local-unitary twirl (`lem:twirl`) -/

section LocalUnitaryTwirl

private theorem mem_span_permMatrix_of_commute_unitary {r m : ℕ}
    {M : Matrix (Fin m → Fin r) (Fin m → Fin r) ℂ}
    (hM : ∀ U : Matrix.unitaryGroup (Fin r) ℂ,
      M * tensorPowMatrix (U : Matrix (Fin r) (Fin r) ℂ) m =
      tensorPowMatrix (U : Matrix (Fin r) (Fin r) ℂ) m * M) :
    M ∈ Submodule.span ℂ (Set.range (permMatrix r m)) := by
  let b := TauCeti.tensorPowerBasis ℂ r m
  let φ : PiTensorProduct ℂ (fun _ : Fin m ↦ Fin r → ℂ) →ₗ[ℂ]
      PiTensorProduct ℂ (fun _ : Fin m ↦ Fin r → ℂ) :=
    (LinearMap.toMatrix b b).symm M
  have hM_eq : LinearMap.toMatrix b b φ = M := (LinearMap.toMatrix b b).apply_symm_apply M
  have htoMat_tensor (g : GL (Fin r) ℂ) :
      LinearMap.toMatrix b b (TauCeti.tensorPowerRep ℂ r m g) =
        tensorPowMatrix (g : Matrix (Fin r) (Fin r) ℂ) m := by
    have h1 := Matrix.toMatrix_piTensorProductMap_tensorPowerBasis (R := ℂ) (n := r) (d := m)
      (g : Matrix (Fin r) (Fin r) ℂ)
    have h2 : (g : Matrix (Fin r) (Fin r) ℂ).kroneckerPower (Fin m) =
        tensorPowMatrix (g : Matrix (Fin r) (Fin r) ℂ) m := by
      ext f h; simp [Matrix.kroneckerPower_apply, tensorPowMatrix_apply]
    rw [← h2, ← h1]
    simp only [b, Representation.tensorPower_apply, TauCeti.stdRep_apply]
  have htoMat_perm (π : Equiv.Perm (Fin m)) :
      LinearMap.toMatrix b b (TauCeti.permTensorAction ℂ r m π) = permMatrix r m π := by
    ext f g
    rw [LinearMap.toMatrix_apply, TauCeti.permTensorAction_tensorPowerBasis, b.repr_self,
      Finsupp.single_apply, permMatrix_apply]
    have hiff : (fun i ↦ g (π.symm i)) = f ↔ (fun t ↦ f (π t)) = g := by
      constructor
      · rintro rfl; ext t; simp
      · rintro rfl; ext i; simp
    by_cases h : (fun i ↦ g (π.symm i)) = f
    · simp [h, hiff.mp h]
    · simp [h, mt hiff.mpr h]
  have hcomm_U :
      Representation.IsIntertwiningMap
        ((TauCeti.tensorPowerRep ℂ r m).comp
          (Unitary.toUnits : Matrix.unitaryGroup (Fin r) ℂ →* GL (Fin r) ℂ))
        ((TauCeti.tensorPowerRep ℂ r m).comp Unitary.toUnits) φ := by
    refine ⟨fun U v ↦ ?_⟩
    have hcomp : φ.comp (TauCeti.tensorPowerRep ℂ r m (Unitary.toUnits U)) =
        (TauCeti.tensorPowerRep ℂ r m (Unitary.toUnits U)).comp φ := by
      apply (LinearMap.toMatrix b b).injective
      rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_comp b b b, hM_eq,
        show LinearMap.toMatrix b b (TauCeti.tensorPowerRep ℂ r m (Unitary.toUnits U)) =
          tensorPowMatrix (U : Matrix (Fin r) (Fin r) ℂ) m from htoMat_tensor (Unitary.toUnits U)]
      exact hM U
    exact congrArg (fun f : PiTensorProduct ℂ (fun _ : Fin m ↦ Fin r → ℂ) →ₗ[ℂ] _ ↦ f v) hcomp
  have hrat : TauCeti.IsRationalRep (TauCeti.tensorPowerRep ℂ r m) :=
    (TauCeti.isPolynomialRep_tensorPowerRep (n := r) (d := m)).isRationalRep
  have hcomm_GL : ∀ g : GL (Fin r) ℂ, Commute φ (TauCeti.tensorPowerRep ℂ r m g) := by
    have hint := hrat.isIntertwiningMap_of_comp_toUnits hrat hcomm_U
    intro g
    exact LinearMap.ext fun v ↦ hint.isIntertwining g v
  have : NeZero (m.factorial : ℂ) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)⟩
  have hmem_range : φ ∈ (TauCeti.permTensorActionAlgHom ℂ r m).range :=
    (TauCeti.mem_range_permTensorActionAlgHom_iff_forall_commute_tensorPowerRep φ).mpr hcomm_GL
  rcases hmem_range with ⟨a, ha⟩
  change TauCeti.permTensorActionAlgHom ℂ r m a = φ at ha
  rw [← hM_eq, ← ha, TauCeti.permTensorActionAlgHom_eq_sum, map_sum]
  refine Submodule.sum_mem _ fun π _ ↦ ?_
  rw [map_smul, htoMat_perm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨π, rfl⟩)

private theorem mem_span_kronecker_of_slices {ι κ : Type*} [Finite ι] [Finite κ]
    {S₁ : Submodule ℂ (Matrix ι ι ℂ)} {S₂ : Submodule ℂ (Matrix κ κ ℂ)}
    {X : Matrix (ι × κ) (ι × κ) ℂ}
    (h1 : ∀ b₁ b₂ : κ, (Matrix.of fun a₁ a₂ ↦ X (a₁, b₁) (a₂, b₂)) ∈ S₁)
    (h2 : ∀ a₁ a₂ : ι, (Matrix.of fun b₁ b₂ ↦ X (a₁, b₁) (a₂, b₂)) ∈ S₂) :
    X ∈ Submodule.span ℂ {M | ∃ A ∈ S₁, ∃ B ∈ S₂, M = A ⊗ₖ B} := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  classical
  let bS₁ := Module.Basis.ofVectorSpace ℂ S₁
  obtain ⟨f, hf⟩ : ∃ f : Module.Basis.ofVectorSpaceIndex ℂ S₁ → Module.Dual ℂ (Matrix ι ι ℂ),
      ∀ A : S₁, ∑ i, f i (A : Matrix ι ι ℂ) • (bS₁ i : Matrix ι ι ℂ) = (A : Matrix ι ι ℂ) := by
    let p : Matrix ι ι ℂ →ₗ[ℂ] S₁ :=
      (S₁.subtype.exists_leftInverse_of_injective S₁.ker_subtype).choose
    have hp : p.comp S₁.subtype = LinearMap.id :=
      (S₁.subtype.exists_leftInverse_of_injective S₁.ker_subtype).choose_spec
    refine ⟨fun i ↦ (bS₁.coord i).comp p, fun A ↦ ?_⟩
    have hA : p (A : Matrix ι ι ℂ) = A := congrArg (fun L ↦ L A) hp
    have hsum := bS₁.sum_repr A
    have hcoe := congrArg S₁.subtype hsum
    simp only [map_sum, map_smul, Submodule.coe_subtype] at hcoe
    convert hcoe using 2 with i
    simp [hA]
  let B : Module.Basis.ofVectorSpaceIndex ℂ S₁ → Matrix κ κ ℂ :=
    fun i ↦ Matrix.of fun b₁ b₂ ↦ f i (Matrix.of fun a₁ a₂ ↦ X (a₁, b₁) (a₂, b₂))
  have hB_mem (i : Module.Basis.ofVectorSpaceIndex ℂ S₁) : B i ∈ S₂ := by
    have hlin : B i = ∑ a₁ : ι, ∑ a₂ : ι,
        f i (Matrix.single a₁ a₂ (1 : ℂ)) • Matrix.of (fun b₁ b₂ ↦ X (a₁, b₁) (a₂, b₂)) := by
      ext b₁ b₂
      simp only [B, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have hdecomp :
          (Matrix.of fun a₁ a₂ ↦ X (a₁, b₁) (a₂, b₂)) =
          ∑ a₁ : ι, ∑ a₂ : ι, X (a₁, b₁) (a₂, b₂) • Matrix.single a₁ a₂ (1 : ℂ) := by
        ext x y
        simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
          smul_eq_mul]
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single y]
          · simp
          · intro y' _ hy'; simp [hy']
          · intro hy; exact absurd (Finset.mem_univ _) hy
        · intro x' _ hx'
          exact Finset.sum_eq_zero fun y' _ ↦ by simp [hx']
        · intro hx; exact absurd (Finset.mem_univ _) hx
      rw [hdecomp, map_sum]
      refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [hlin]
    refine Submodule.sum_mem _ fun a₁ _ ↦ Submodule.sum_mem _ fun a₂ _ ↦ ?_
    exact Submodule.smul_mem _ _ (h2 a₁ a₂)
  have hX_eq : X = ∑ i, (bS₁ i : Matrix ι ι ℂ) ⊗ₖ B i := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, B, Matrix.of_apply]
    have hslice := hf ⟨Matrix.of fun x y ↦ X (x, b₁) (y, b₂), h1 b₁ b₂⟩
    have hentry := congrFun (congrFun hslice a₁) a₂
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at hentry
    rw [← hentry]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hX_eq]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ?_
  exact ⟨(bS₁ i : Matrix ι ι ℂ), (bS₁ i).2, B i, hB_mem i, rfl⟩

private theorem matrixIntegral_mul_left {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (A : Matrix ι ι ℂ) {F : Ω → Matrix ι ι ℂ}
    (hF : ∀ i j, Integrable (fun ω ↦ F ω i j) μ) :
    A * matrixIntegral F μ = matrixIntegral (fun ω ↦ A * F ω) μ := by
  ext i j
  simp only [Matrix.mul_apply, matrixIntegral_apply]
  rw [integral_finsetSum _ fun k _ ↦ (hF k j).const_mul (A i k)]
  refine Finset.sum_congr rfl fun k _ ↦ (integral_const_mul (A i k) _).symm

private theorem matrixIntegral_mul_right {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {F : Ω → Matrix ι ι ℂ} (B : Matrix ι ι ℂ)
    (hF : ∀ i j, Integrable (fun ω ↦ F ω i j) μ) :
    matrixIntegral F μ * B = matrixIntegral (fun ω ↦ F ω * B) μ := by
  ext i j
  simp only [Matrix.mul_apply, matrixIntegral_apply]
  rw [integral_finsetSum _ fun k _ ↦ (hF i k).mul_const (B k j)]
  refine Finset.sum_congr rfl fun k _ ↦ (integral_mul_const (B k j) _).symm

private theorem trace_kronecker_one_mul {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (M : Matrix (ι × κ) (ι × κ) ℂ) :
    ((A ⊗ₖ (1 : Matrix κ κ ℂ)) * M).trace = (A * partialTraceRight M).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, partialTraceRight_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hlk; simp [Ne.symm hlk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- **Lemma 3.6 (Explicit local-unitary twirl, `lem:twirl`)**: for any bipartite pure state
`ψ ∈ ℂ^r ⊗ ℂ^r` with reduced state `ρ = partialTraceRight (pureState ψ)` having eigenvalues `p`,
the `m`-copy local-unitary Haar twirl in `(Fin m → Fin r) × (Fin m → Fin r)` coordinates equals
`∑_{μ ⊢ m, ℓ(μ) ≤ r} f^μ s_μ(p) Ω_μ`. -/
theorem explicit_local_unitary_twirl {r m : ℕ} (ψ : EuclideanSpace ℂ (Fin r × Fin r)) :
    let hρ : (partialTraceRight (pureState ψ)).IsHermitian :=
      (posSemidef_partialTraceRight (posSemidef_pureState ψ)).isHermitian
    let μHaar : Measure (Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin r) ℂ) :=
      (TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ)).prod
        (TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ))
    matrixIntegral (fun pUV ↦
      (tensorPowMatrix (pUV.1 : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
        tensorPowMatrix (pUV.2 : Matrix (Fin r) (Fin r) ℂ) m) *
      ((tensorPowMatrix (pureState ψ) m).submatrix
        (piProdEquiv m (Fin r) (Fin r)).symm (piProdEquiv m (Fin r) (Fin r)).symm) *
      (tensorPowMatrix (pUV.1 : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
        tensorPowMatrix (pUV.2 : Matrix (Fin r) (Fin r) ℂ) m)ᴴ) μHaar =
    ∑ μ ∈ Finset.univ.filter (fun μ : m.Partition ↦ μ.parts.card ≤ r),
      ((spechtDim μ : ℂ) *
        MvPolynomial.aeval (fun i : Fin r ↦ (hρ.eigenvalues i : ℂ))
          (TauCeti.schurPoly (Fin r) ℂ μ)) • omegaBlock r m μ := by
  classical
  dsimp only
  set ρ := partialTraceRight (pureState ψ)
  have hρ : ρ.IsHermitian := (posSemidef_partialTraceRight (posSemidef_pureState ψ)).isHermitian
  let ν := TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ)
  let μHaar := ν.prod ν
  let M₀ : Matrix ((Fin m → Fin r) × (Fin m → Fin r))
      ((Fin m → Fin r) × (Fin m → Fin r)) ℂ :=
    (tensorPowMatrix (pureState ψ) m).submatrix
      (piProdEquiv m (Fin r) (Fin r)).symm (piProdEquiv m (Fin r) (Fin r)).symm
  let F : Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin r) ℂ →
      Matrix ((Fin m → Fin r) × (Fin m → Fin r))
        ((Fin m → Fin r) × (Fin m → Fin r)) ℂ :=
    fun pUV ↦
      (tensorPowMatrix (pUV.1 : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
        tensorPowMatrix (pUV.2 : Matrix (Fin r) (Fin r) ℂ) m) * M₀ *
      (tensorPowMatrix (pUV.1 : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
        tensorPowMatrix (pUV.2 : Matrix (Fin r) (Fin r) ℂ) m)ᴴ
  have hF_entry_cont (p q : (Fin m → Fin r) × (Fin m → Fin r)) :
      Continuous (fun pUV ↦ F pUV p q) := by
    have hU_cont : Continuous (fun pUV :
        Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin r) ℂ ↦
        (pUV.1 : Matrix (Fin r) (Fin r) ℂ)) := continuous_subtype_val.comp continuous_fst
    have hV_cont : Continuous (fun pUV :
        Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin r) ℂ ↦
        (pUV.2 : Matrix (Fin r) (Fin r) ℂ)) := continuous_subtype_val.comp continuous_snd
    have htp (g : Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin r) ℂ →
        Matrix (Fin r) (Fin r) ℂ) (hg : Continuous g) (a b : Fin m → Fin r) :
        Continuous (fun x ↦ tensorPowMatrix (g x) m a b) := by
      simp only [tensorPowMatrix_apply]
      exact continuous_finsetProd _ fun t _ ↦
        (continuous_apply (b t)).comp ((continuous_apply (a t)).comp hg)
    simp only [F, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
    refine continuous_finsetSum _ fun x _ ↦ ?_
    refine Continuous.mul ?_
      (Complex.continuous_conj.comp ((htp _ hU_cont q.1 x.1).mul (htp _ hV_cont q.2 x.2)))
    refine continuous_finsetSum _ fun y _ ↦ ?_
    exact ((htp _ hU_cont p.1 y.1).mul (htp _ hV_cont p.2 y.2)).mul continuous_const
  have hF_meas (p q : (Fin m → Fin r) × (Fin m → Fin r)) :
      Measurable (fun pUV ↦ F pUV p q) := by
    have hU_meas (a b : Fin m → Fin r) :
        Measurable (fun pUV :
          Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin r) ℂ ↦
          tensorPowMatrix (pUV.1 : Matrix (Fin r) (Fin r) ℂ) m a b) := by
      have hc : Continuous (fun U : Matrix.unitaryGroup (Fin r) ℂ ↦
          tensorPowMatrix (U : Matrix (Fin r) (Fin r) ℂ) m a b) := by
        simp only [tensorPowMatrix_apply]
        exact continuous_finsetProd _ fun t _ ↦
          (continuous_apply (b t)).comp ((continuous_apply (a t)).comp continuous_subtype_val)
      exact hc.measurable.comp measurable_fst
    have hV_meas (a b : Fin m → Fin r) :
        Measurable (fun pUV :
          Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin r) ℂ ↦
          tensorPowMatrix (pUV.2 : Matrix (Fin r) (Fin r) ℂ) m a b) := by
      have hc : Continuous (fun V : Matrix.unitaryGroup (Fin r) ℂ ↦
          tensorPowMatrix (V : Matrix (Fin r) (Fin r) ℂ) m a b) := by
        simp only [tensorPowMatrix_apply]
        exact continuous_finsetProd _ fun t _ ↦
          (continuous_apply (b t)).comp ((continuous_apply (a t)).comp continuous_subtype_val)
      exact hc.measurable.comp measurable_snd
    simp only [F, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
    refine Finset.measurable_sum _ fun x _ ↦ Measurable.mul ?_ ?_
    · refine Finset.measurable_sum _ fun y _ ↦ Measurable.mul ?_ measurable_const
      exact (hU_meas p.1 y.1).mul (hV_meas p.2 y.2)
    · exact Complex.continuous_conj.measurable.comp ((hU_meas q.1 x.1).mul (hV_meas q.2 x.2))
  have hF_int (p q : (Fin m → Fin r) × (Fin m → Fin r)) :
      Integrable (fun pUV ↦ F pUV p q) μHaar := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (hF_entry_cont p q).continuousOn
    exact Integrable.of_bound (hF_meas p q).aestronglyMeasurable C
      (.of_forall fun pUV ↦ hC pUV (Set.mem_univ _))
  set X := matrixIntegral F μHaar
  -- Step 1: `X` commutes with `U^{⊗m} ⊗ V^{⊗m}` for all `U, V ∈ U(r)`.
  have hX_comm (U V : Matrix.unitaryGroup (Fin r) ℂ) :
      (tensorPowMatrix (U : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
        tensorPowMatrix (V : Matrix (Fin r) (Fin r) ℂ) m) * X =
      X * (tensorPowMatrix (U : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
        tensorPowMatrix (V : Matrix (Fin r) (Fin r) ℂ) m) := by
    let W := tensorPowMatrix (U : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
      tensorPowMatrix (V : Matrix (Fin r) (Fin r) ℂ) m
    have hconj : W * X * Wᴴ = X := by
      have hWF_int (p q : (Fin m → Fin r) × (Fin m → Fin r)) :
          Integrable (fun pUV ↦ (W * F pUV) p q) μHaar := by
        simp only [Matrix.mul_apply]
        exact integrable_finsetSum _ fun k _ ↦ (hF_int k q).const_mul (W p k)
      rw [show X = matrixIntegral F μHaar from rfl,
        matrixIntegral_mul_left W hF_int, matrixIntegral_mul_right Wᴴ hWF_int]
      have hshift (pUV : Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin r) ℂ) :
          W * F pUV * Wᴴ = F ((U, V) * pUV) := by
        dsimp [F, W]
        have h1 :
            (tensorPowMatrix (U : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
              tensorPowMatrix (V : Matrix (Fin r) (Fin r) ℂ) m) *
            (tensorPowMatrix (pUV.1 : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
              tensorPowMatrix (pUV.2 : Matrix (Fin r) (Fin r) ℂ) m) =
            tensorPowMatrix ((U * pUV.1 : Matrix.unitaryGroup (Fin r) ℂ) :
                Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
              tensorPowMatrix ((V * pUV.2 : Matrix.unitaryGroup (Fin r) ℂ) :
                Matrix (Fin r) (Fin r) ℂ) m := by
          rw [← Matrix.mul_kronecker_mul, ← tensorPowMatrix_mul, ← tensorPowMatrix_mul]
          rfl
        have h2 :
            (tensorPowMatrix (pUV.1 : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
              tensorPowMatrix (pUV.2 : Matrix (Fin r) (Fin r) ℂ) m)ᴴ *
            (tensorPowMatrix (U : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
              tensorPowMatrix (V : Matrix (Fin r) (Fin r) ℂ) m)ᴴ =
            (tensorPowMatrix ((U * pUV.1 : Matrix.unitaryGroup (Fin r) ℂ) :
                Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
              tensorPowMatrix ((V * pUV.2 : Matrix.unitaryGroup (Fin r) ℂ) :
                Matrix (Fin r) (Fin r) ℂ) m)ᴴ := by
          rw [← Matrix.conjTranspose_mul, h1]
        calc
          (tensorPowMatrix (U : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
              tensorPowMatrix (V : Matrix (Fin r) (Fin r) ℂ) m) *
            ((tensorPowMatrix (pUV.1 : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
              tensorPowMatrix (pUV.2 : Matrix (Fin r) (Fin r) ℂ) m) * M₀ *
            (tensorPowMatrix (pUV.1 : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
              tensorPowMatrix (pUV.2 : Matrix (Fin r) (Fin r) ℂ) m)ᴴ) *
            (tensorPowMatrix (U : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
              tensorPowMatrix (V : Matrix (Fin r) (Fin r) ℂ) m)ᴴ
            = ((tensorPowMatrix (U : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
                tensorPowMatrix (V : Matrix (Fin r) (Fin r) ℂ) m) *
              (tensorPowMatrix (pUV.1 : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
                tensorPowMatrix (pUV.2 : Matrix (Fin r) (Fin r) ℂ) m)) * M₀ *
              ((tensorPowMatrix (pUV.1 : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
                tensorPowMatrix (pUV.2 : Matrix (Fin r) (Fin r) ℂ) m)ᴴ *
              (tensorPowMatrix (U : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
                tensorPowMatrix (V : Matrix (Fin r) (Fin r) ℂ) m)ᴴ) := by
                simp only [Matrix.mul_assoc]
          _ = _ := by rw [h1, h2]; rfl
      ext p q
      simp only [matrixIntegral_apply, hshift]
      have hshift_int : Integrable (fun pUV ↦ F ((U, V) * pUV) p q) μHaar := by
        have hcont : Continuous (fun pUV ↦ F ((U, V) * pUV) p q) :=
          (hF_entry_cont p q).comp (continuous_const.mul continuous_id)
        obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
        have hm : Measurable (fun pUV :
            Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin r) ℂ ↦
            ((U * pUV.1, V * pUV.2) :
              Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin r) ℂ)) :=
          (measurable_const_mul U |>.comp measurable_fst).prodMk
            (measurable_const_mul V |>.comp measurable_snd)
        exact Integrable.of_bound ((hF_meas p q).comp hm).aestronglyMeasurable C
          (.of_forall fun pUV ↦ hC pUV (Set.mem_univ _))
      dsimp only [μHaar]
      rw [MeasureTheory.integral_prod _ hshift_int, MeasureTheory.integral_prod _ (hF_int p q)]
      have hinner (u : Matrix.unitaryGroup (Fin r) ℂ) :
          (∫ v, F ((U, V) * (u, v)) p q ∂ν) = ∫ v, F (U * u, v) p q ∂ν := by
        simpa [Prod.mk_mul_mk] using
          MeasureTheory.integral_mul_left_eq_self (fun v ↦ F (U * u, v) p q) V
      simp_rw [hinner]
      exact MeasureTheory.integral_mul_left_eq_self
        (fun u ↦ ∫ v, F (u, v) p q ∂ν) U
    calc
      W * X = W * X * 1 := (Matrix.mul_one _).symm
      _ = W * X * (Wᴴ * W) := by
          have hW' : Wᴴ * W = 1 := by
            dsimp [W]
            have hU' : (U : Matrix (Fin r) (Fin r) ℂ)ᴴ * U = 1 := by
              simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
            have hV' : (V : Matrix (Fin r) (Fin r) ℂ)ᴴ * V = 1 := by
              simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.2
            rw [kronecker_conjTranspose, ← Matrix.mul_kronecker_mul,
              tensorPowMatrix_conjTranspose, tensorPowMatrix_conjTranspose,
              ← tensorPowMatrix_mul, ← tensorPowMatrix_mul, hU', hV',
              tensorPowMatrix_one, Matrix.one_kronecker_one]
          rw [hW']
      _ = (W * X * Wᴴ) * W := by simp only [Matrix.mul_assoc]
      _ = X * W := by rw [hconj]
  -- Step 2: By Schur--Weyl + unitary trick slice-by-slice, `X ∈ span {P_σ ⊗ₖ P_τ}`.
  have hX_span : X ∈ Submodule.span ℂ
      (Set.range fun p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m) ↦
        permMatrix r m p.1 ⊗ₖ permMatrix r m p.2) := by
    let S := Submodule.span ℂ (Set.range (permMatrix r m))
    have hslice1 (b₁ b₂ : Fin m → Fin r) :
        (Matrix.of fun a₁ a₂ ↦ X (a₁, b₁) (a₂, b₂)) ∈ S := by
      refine mem_span_permMatrix_of_commute_unitary fun U ↦ ?_
      have h := (hX_comm U 1).symm
      ext a₁ a₂
      have hentry := congrFun (congrFun h (a₁, b₁)) (a₂, b₂)
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, OneMemClass.coe_one,
        tensorPowMatrix_one, Matrix.one_apply, Fintype.sum_prod_type] at hentry
      simpa [Matrix.mul_apply, Matrix.of_apply] using hentry
    have hslice2 (a₁ a₂ : Fin m → Fin r) :
        (Matrix.of fun b₁ b₂ ↦ X (a₁, b₁) (a₂, b₂)) ∈ S := by
      refine mem_span_permMatrix_of_commute_unitary fun V ↦ ?_
      have h := (hX_comm 1 V).symm
      ext b₁ b₂
      have hentry := congrFun (congrFun h (a₁, b₁)) (a₂, b₂)
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, OneMemClass.coe_one,
        tensorPowMatrix_one, Matrix.one_apply, Fintype.sum_prod_type] at hentry
      simpa [Matrix.mul_apply, Matrix.of_apply] using hentry
    have hmem := mem_span_kronecker_of_slices hslice1 hslice2
    refine Submodule.span_le.mpr ?_ hmem
    rintro _ ⟨A, hA, B, hB, rfl⟩
    refine Submodule.span_induction (p := fun A _ ↦ A ⊗ₖ B ∈
        Submodule.span ℂ (Set.range fun p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m) ↦
          permMatrix r m p.1 ⊗ₖ permMatrix r m p.2)) ?_ ?_ ?_ ?_ hA
    · rintro _ ⟨σ, rfl⟩
      refine Submodule.span_induction (p := fun B _ ↦ permMatrix r m σ ⊗ₖ B ∈
          Submodule.span ℂ (Set.range fun p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m) ↦
            permMatrix r m p.1 ⊗ₖ permMatrix r m p.2)) ?_ ?_ ?_ ?_ hB
      · rintro _ ⟨τ, rfl⟩
        exact Submodule.subset_span ⟨(σ, τ), rfl⟩
      · simp
      · intro B₁ B₂ _ _ h1 h2; rw [Matrix.kronecker_add]; exact Submodule.add_mem _ h1 h2
      · intro c B₁ _ h1; rw [Matrix.kronecker_smul]; exact Submodule.smul_mem _ c h1
    · simp
    · intro A₁ A₂ _ _ h1 h2; rw [Matrix.add_kronecker]; exact Submodule.add_mem _ h1 h2
    · intro c A₁ _ h1; rw [Matrix.smul_kronecker]; exact Submodule.smul_mem _ c h1
  -- Step 3: `X` is left- and right-invariant under `P_π ⊗ₖ P_π` for every `π ∈ S_m`.
  have hM0_diag_left (π : Equiv.Perm (Fin m)) :
      (permMatrix r m π ⊗ₖ permMatrix r m π) * M₀ = M₀ := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, permMatrix_apply, M₀,
      Matrix.submatrix_apply, tensorPowMatrix_apply, piProdEquiv_symm_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (fun t ↦ a₁ (π t))]
    · rw [Finset.sum_eq_single (fun t ↦ b₁ (π t))]
      · simp only [↓reduceIte, mul_one, one_mul, pureState_apply, Finset.prod_mul_distrib]
        congr 1
        exact Equiv.prod_comp π (fun t ↦ ψ.ofLp (a₁ t, b₁ t))
      · intro y _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hne
      exact Finset.sum_eq_zero fun y _ ↦ by simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hM0_diag_right (π : Equiv.Perm (Fin m)) :
      M₀ * (permMatrix r m π ⊗ₖ permMatrix r m π) = M₀ := by
    have hherm : M₀ᴴ = M₀ := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp [M₀, Matrix.conjTranspose_apply, tensorPowMatrix_apply, pureState_apply,
        piProdEquiv_symm_apply, mul_comm]
    have := congrArg Matrix.conjTranspose (hM0_diag_left π⁻¹)
    simpa [Matrix.conjTranspose_mul, kronecker_conjTranspose, permMatrix_conjTranspose,
      hherm] using this
  have hX_diag_left (π : Equiv.Perm (Fin m)) :
      (permMatrix r m π ⊗ₖ permMatrix r m π) * X = X := by
    rw [show X = matrixIntegral F μHaar from rfl,
      matrixIntegral_mul_left (permMatrix r m π ⊗ₖ permMatrix r m π) hF_int]
    refine matrixIntegral_congr_ae (.of_forall fun pUV ↦ ?_)
    dsimp [F]
    calc
      (permMatrix r m π ⊗ₖ permMatrix r m π) *
        ((tensorPowMatrix (pUV.1 : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
          tensorPowMatrix (pUV.2 : Matrix (Fin r) (Fin r) ℂ) m) * M₀ *
        (tensorPowMatrix (pUV.1 : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
          tensorPowMatrix (pUV.2 : Matrix (Fin r) (Fin r) ℂ) m)ᴴ)
        = ((permMatrix r m π ⊗ₖ permMatrix r m π) *
            (tensorPowMatrix (pUV.1 : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
              tensorPowMatrix (pUV.2 : Matrix (Fin r) (Fin r) ℂ) m)) * M₀ *
          (tensorPowMatrix (pUV.1 : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
            tensorPowMatrix (pUV.2 : Matrix (Fin r) (Fin r) ℂ) m)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = ((tensorPowMatrix (pUV.1 : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
              tensorPowMatrix (pUV.2 : Matrix (Fin r) (Fin r) ℂ) m) *
            (permMatrix r m π ⊗ₖ permMatrix r m π)) * M₀ *
          (tensorPowMatrix (pUV.1 : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
            tensorPowMatrix (pUV.2 : Matrix (Fin r) (Fin r) ℂ) m)ᴴ := by
            rw [← Matrix.mul_kronecker_mul, permMatrix_commute_tensorPowMatrix,
              permMatrix_commute_tensorPowMatrix, Matrix.mul_kronecker_mul]
      _ = (tensorPowMatrix (pUV.1 : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
            tensorPowMatrix (pUV.2 : Matrix (Fin r) (Fin r) ℂ) m) *
          ((permMatrix r m π ⊗ₖ permMatrix r m π) * M₀) *
          (tensorPowMatrix (pUV.1 : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
            tensorPowMatrix (pUV.2 : Matrix (Fin r) (Fin r) ℂ) m)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [hM0_diag_left π]
  have hX_diag_right (π : Equiv.Perm (Fin m)) :
      X * (permMatrix r m π ⊗ₖ permMatrix r m π) = X := by
    rw [show X = matrixIntegral F μHaar from rfl,
      matrixIntegral_mul_right (permMatrix r m π ⊗ₖ permMatrix r m π) hF_int]
    refine matrixIntegral_congr_ae (.of_forall fun pUV ↦ ?_)
    dsimp [F]
    rw [Matrix.mul_assoc, kronecker_conjTranspose, tensorPowMatrix_conjTranspose,
      tensorPowMatrix_conjTranspose, ← Matrix.mul_kronecker_mul,
      ← permMatrix_commute_tensorPowMatrix, ← permMatrix_commute_tensorPowMatrix,
      Matrix.mul_kronecker_mul, ← Matrix.mul_assoc _ (permMatrix r m π ⊗ₖ permMatrix r m π),
      Matrix.mul_assoc _ M₀ _, hM0_diag_right π]
  -- Step 4: Any element in `span {P_σ ⊗ₖ P_τ}` bi-invariant under diagonal `S_m` is a linear
  -- combination of `diagSymProj r m μ`.
  have hX_lincomb : ∃ a : m.Partition → ℂ, X = ∑ μ : m.Partition, a μ • diagSymProj r m μ := by
    rw [Submodule.mem_span_range_iff_exists_fun] at hX_span
    obtain ⟨c, hc⟩ := hX_span
    let avg : Matrix ((Fin m → Fin r) × (Fin m → Fin r))
        ((Fin m → Fin r) × (Fin m → Fin r)) ℂ :=
      ((m.factorial : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin m), permMatrix r m π ⊗ₖ permMatrix r m π
    have havg_X : avg * X * avg = X := by
      have hm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have h1 : avg * X = X := by
        dsimp [avg]
        rw [Matrix.smul_mul, Finset.sum_mul]
        simp_rw [hX_diag_left, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
          Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hm, one_smul]
      rw [h1]
      dsimp [avg]
      rw [Matrix.mul_smul, Finset.mul_sum]
      simp_rw [hX_diag_right, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hm, one_smul]
    have havg_elem (σ τ : Equiv.Perm (Fin m)) :
        avg * (permMatrix r m σ ⊗ₖ permMatrix r m τ) * avg =
        ∑ μ : m.Partition,
          ((TauCeti.spechtChar μ (σ * τ⁻¹) : ℂ) / (spechtDim μ : ℂ)) • diagSymProj r m μ := by
      have h1 :
          avg * (permMatrix r m σ ⊗ₖ permMatrix r m τ) * avg =
          (((m.factorial : ℂ)⁻¹) •
            ∑ α : Equiv.Perm (Fin m), permMatrix r m (α * (σ * τ⁻¹) * α⁻¹) ⊗ₖ 1) * avg := by
        dsimp [avg]
        have hL :
            (((m.factorial : ℂ)⁻¹) • ∑ β : Equiv.Perm (Fin m),
              permMatrix r m β ⊗ₖ permMatrix r m β) *
            (permMatrix r m σ ⊗ₖ permMatrix r m τ) *
            (((m.factorial : ℂ)⁻¹) • ∑ α : Equiv.Perm (Fin m),
              permMatrix r m α ⊗ₖ permMatrix r m α) =
            ((m.factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) •
              ∑ β : Equiv.Perm (Fin m), ∑ α : Equiv.Perm (Fin m),
                permMatrix r m (β * σ * α) ⊗ₖ permMatrix r m (β * τ * α) := by
          rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul,
            Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, permMatrix_mul,
            permMatrix_mul, permMatrix_mul, permMatrix_mul]
        have hR :
            (((m.factorial : ℂ)⁻¹) • ∑ β : Equiv.Perm (Fin m),
              permMatrix r m (β * (σ * τ⁻¹) * β⁻¹) ⊗ₖ 1) *
            (((m.factorial : ℂ)⁻¹) • ∑ δ : Equiv.Perm (Fin m),
              permMatrix r m δ ⊗ₖ permMatrix r m δ) =
            ((m.factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) •
              ∑ β : Equiv.Perm (Fin m), ∑ δ : Equiv.Perm (Fin m),
                permMatrix r m (β * (σ * τ⁻¹) * β⁻¹ * δ) ⊗ₖ permMatrix r m δ := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun δ _ ↦ ?_
          rw [← Matrix.mul_kronecker_mul, permMatrix_mul, Matrix.one_mul]
        rw [hL, hR]
        congr 1
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        refine Fintype.sum_equiv (Equiv.mulLeft (β * τ)) _ _ fun α ↦ ?_
        dsimp only [Equiv.coe_mulLeft]
        congr 1
        congr 1
        group
      rw [h1]
      have hclass (g : Equiv.Perm (Fin m)) :
          ((m.factorial : ℂ)⁻¹) • ∑ α : Equiv.Perm (Fin m), permMatrix r m (α * g * α⁻¹) =
          ∑ μ : m.Partition,
            ((TauCeti.spechtChar μ g : ℂ) / (spechtDim μ : ℂ)) • schurProj r m μ := by
        simp_rw [schurProj_eq_sum_permMatrix, smul_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        have hm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hrhs (π : Equiv.Perm (Fin m)) :
            ∑ μ : m.Partition,
              ((TauCeti.spechtChar μ g : ℂ) / (spechtDim μ : ℂ) *
                ((spechtDim μ : ℂ) / (m.factorial : ℂ)) *
                (TauCeti.spechtChar μ π : ℂ)) • permMatrix r m π =
            ((m.factorial : ℂ)⁻¹ *
              (if IsConj g π then (TauCeti.zPart g.partition : ℂ) else 0)) • permMatrix r m π := by
          rw [← Finset.sum_smul]
          congr 1
          have hcol := TauCeti.sum_spechtChar_mul_spechtChar g π
          have hcolC :
              ∑ μ : m.Partition, (TauCeti.spechtChar μ g : ℂ) * (TauCeti.spechtChar μ π : ℂ) =
                if IsConj g π then (TauCeti.zPart g.partition : ℂ) else 0 := by
            have hcast :
                ((∑ μ : m.Partition, TauCeti.spechtChar μ g * TauCeti.spechtChar μ π : ℤ) : ℂ) =
                ((if IsConj g π then (TauCeti.zPart g.partition : ℤ) else 0 : ℤ) : ℂ) := by
              exact_mod_cast hcol
            simpa [Int.cast_sum] using hcast
          rw [← hcolC, Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          have hf : (spechtDim μ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (spechtDim_pos μ))
          field_simp [hf, hm]
        simp_rw [hrhs]
        have hlhs :
            ∑ α : Equiv.Perm (Fin m), permMatrix r m (α * g * α⁻¹) =
            ∑ π : Equiv.Perm (Fin m),
              ((Finset.univ.filter fun α : Equiv.Perm (Fin m) ↦ α * g * α⁻¹ = π).card : ℂ) •
                permMatrix r m π := by
          rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
            (g := fun α : Equiv.Perm (Fin m) ↦ α * g * α⁻¹) (fun _ _ ↦ Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun π _ ↦ ?_
          have hconst :
              ∑ α ∈ Finset.univ.filter (fun α : Equiv.Perm (Fin m) ↦ α * g * α⁻¹ = π),
                permMatrix r m (α * g * α⁻¹) =
              ∑ _α ∈ Finset.univ.filter (fun α : Equiv.Perm (Fin m) ↦ α * g * α⁻¹ = π),
                permMatrix r m π :=
            Finset.sum_congr rfl fun α hα ↦ by rw [(Finset.mem_filter.mp hα).2]
          rw [hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
        rw [← Finset.smul_sum, hlhs, Finset.smul_sum]
        refine Finset.sum_congr rfl fun π _ ↦ ?_
        rw [smul_smul]
        congr 1
        by_cases hconj : IsConj g π
        · simp only [hconj, ↓reduceIte]
          congr 1
          obtain ⟨β, hβ⟩ := isConj_iff.mp hconj
          have hbij :
              (Finset.univ.filter fun α : Equiv.Perm (Fin m) ↦ α * g * α⁻¹ = π).card =
              (Finset.univ.filter fun α : Equiv.Perm (Fin m) ↦ α * g * α⁻¹ = g).card := by
            refine Finset.card_bij (fun α _ ↦ β⁻¹ * α) ?_ ?_ ?_
            · intro α hα
              have h1 := (Finset.mem_filter.mp hα).2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              calc
                β⁻¹ * α * g * (β⁻¹ * α)⁻¹ = β⁻¹ * (α * g * α⁻¹) * β := by group
                _ = β⁻¹ * π * β := by rw [h1]
                _ = β⁻¹ * (β * g * β⁻¹) * β := by rw [hβ]
                _ = g := by group
            · intro a _ b _ hab; exact mul_left_cancel hab
            · intro α hα
              have h1 := (Finset.mem_filter.mp hα).2
              refine ⟨β * α, ?_, by group⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              calc
                β * α * g * (β * α)⁻¹ = β * (α * g * α⁻¹) * β⁻¹ := by group
                _ = β * g * β⁻¹ := by rw [h1]
                _ = π := hβ
          rw [hbij]
          have hcent :
              (Finset.univ.filter fun α : Equiv.Perm (Fin m) ↦ α * g * α⁻¹ = g).card =
                TauCeti.zPart g.partition := by
            rw [← TauCeti.nat_card_centralizer_eq_zPart g]
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
            refine congrArg Finset.card (Finset.filter_congr fun α _ ↦ ?_)
            rw [Subgroup.mem_centralizer_iff]
            constructor
            · intro h x hx
              rw [Set.mem_singleton_iff] at hx
              rw [hx]
              calc
                g * α = α * g * α⁻¹ * α := by rw [h]
                _ = α * g := by group
            · intro h
              have hg := h g rfl
              calc
                α * g * α⁻¹ = g * α * α⁻¹ := by rw [← hg]
                _ = g := by group
          rw [hcent]
        · simp only [hconj, ↓reduceIte, mul_zero]
          have hempty :
              (Finset.univ.filter fun α : Equiv.Perm (Fin m) ↦ α * g * α⁻¹ = π) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro α _ hα
            exact hconj (isConj_iff.mpr ⟨α, hα⟩)
          rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]
      have hproj_avg (μ : m.Partition) :
          (schurProj r m μ ⊗ₖ 1) * avg = diagSymProj r m μ := by
        have horth_sum (ν : m.Partition) :
            ∑ π : Equiv.Perm (Fin m),
              (schurProj r m μ * permMatrix r m π) ⊗ₖ (schurProj r m ν * permMatrix r m π) =
            if μ = ν then
              ∑ π : Equiv.Perm (Fin m),
                (schurProj r m μ * permMatrix r m π) ⊗ₖ (schurProj r m μ * permMatrix r m π)
            else 0 := by
          split_ifs with hμν
          · subst hμν; rfl
          · simp_rw [schurProj_eq_sum_permMatrix, Matrix.smul_mul, Finset.sum_mul,
              Matrix.smul_mul, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
              ← Finset.smul_sum]
            suffices hzero :
                ∑ π : Equiv.Perm (Fin m),
                  (∑ α : Equiv.Perm (Fin m),
                    (TauCeti.spechtChar μ α : ℂ) • (permMatrix r m α * permMatrix r m π)) ⊗ₖ
                  (∑ β : Equiv.Perm (Fin m),
                    (TauCeti.spechtChar ν β : ℂ) • (permMatrix r m β * permMatrix r m π)) = 0 by
              rw [hzero, smul_zero]
            have hexp (π : Equiv.Perm (Fin m)) :
                (∑ α : Equiv.Perm (Fin m),
                  (TauCeti.spechtChar μ α : ℂ) • (permMatrix r m α * permMatrix r m π)) ⊗ₖ
                (∑ β : Equiv.Perm (Fin m),
                  (TauCeti.spechtChar ν β : ℂ) • (permMatrix r m β * permMatrix r m π)) =
                ∑ u : Equiv.Perm (Fin m), ∑ v : Equiv.Perm (Fin m),
                  ((TauCeti.spechtChar μ (u * π⁻¹) : ℂ) * (TauCeti.spechtChar ν (v * π⁻¹) : ℂ)) •
                    (permMatrix r m u ⊗ₖ permMatrix r m v) := by
              rw [kronecker_sum_left]
              refine Fintype.sum_equiv (Equiv.mulRight π) _ _ fun α ↦ ?_
              rw [kronecker_sum_right]
              refine Fintype.sum_equiv (Equiv.mulRight π) _ _ fun β ↦ ?_
              simp only [Equiv.coe_mulRight, permMatrix_mul, Matrix.smul_kronecker,
                Matrix.kronecker_smul, smul_smul, mul_inv_cancel_right]
              rw [mul_comm]
            simp_rw [hexp]
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun u _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun v _ ↦ ?_
            rw [← Finset.sum_smul]
            have hcoeff :
                ∑ π : Equiv.Perm (Fin m),
                  (TauCeti.spechtChar μ (u * π⁻¹) : ℂ) *
                    (TauCeti.spechtChar ν (v * π⁻¹) : ℂ) = 0 := by
              have hshift :
                  ∑ π : Equiv.Perm (Fin m),
                    (TauCeti.spechtChar μ (u * π⁻¹) : ℂ) * (TauCeti.spechtChar ν (v * π⁻¹) : ℂ) =
                  ∑ ρ : Equiv.Perm (Fin m),
                    (TauCeti.spechtChar μ ρ : ℂ) *
                      (TauCeti.spechtChar ν (ρ⁻¹ * (u * v⁻¹)) : ℂ) := by
                refine Fintype.sum_equiv
                  ((Equiv.inv (Equiv.Perm (Fin m))).trans (Equiv.mulLeft u)) _ _ fun π ↦ ?_
                simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft]
                congr 1
                have hinv : (u * π⁻¹)⁻¹ * (u * v⁻¹) = π * v⁻¹ := by group
                rw [hinv, ← spechtChar_inv ν (π * v⁻¹)]
                have hinv2 : (π * v⁻¹)⁻¹ = v * π⁻¹ := by group
                rw [hinv2]
              rw [hshift, sum_spechtChar_mul_spechtChar_inv_mul]
              simp [hμν]
            rw [hcoeff, zero_smul]
        calc
          (schurProj r m μ ⊗ₖ 1) * avg
            = (schurProj r m μ ⊗ₖ ∑ ν : m.Partition, schurProj r m ν) * avg := by
              rw [sum_schurProj]
          _ = ∑ ν : m.Partition, ((schurProj r m μ ⊗ₖ schurProj r m ν) * avg) := by
              rw [kronecker_sum_right, Finset.sum_mul]
          _ = ∑ ν : m.Partition,
                ((m.factorial : ℂ)⁻¹) •
                  ∑ π : Equiv.Perm (Fin m),
                    (schurProj r m μ * permMatrix r m π) ⊗ₖ
                      (schurProj r m ν * permMatrix r m π) := by
              refine Finset.sum_congr rfl fun ν _ ↦ ?_
              dsimp [avg]
              rw [Matrix.mul_smul, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun π _ ↦ (Matrix.mul_kronecker_mul _ _ _ _).symm
          _ = ∑ ν : m.Partition, if μ = ν then diagSymProj r m μ else 0 := by
              refine Finset.sum_congr rfl fun ν _ ↦ ?_
              rw [horth_sum ν]
              split_ifs
              · rfl
              · rw [smul_zero]
          _ = diagSymProj r m μ := by simp
      have hclass_kron :
          (((m.factorial : ℂ)⁻¹) •
            ∑ α : Equiv.Perm (Fin m),
              permMatrix r m (α * (σ * τ⁻¹) * α⁻¹) ⊗ₖ
                (1 : Matrix (Fin m → Fin r) (Fin m → Fin r) ℂ)) =
          ∑ μ : m.Partition,
            ((TauCeti.spechtChar μ (σ * τ⁻¹) : ℂ) / (spechtDim μ : ℂ)) •
              (schurProj r m μ ⊗ₖ (1 : Matrix (Fin m → Fin r) (Fin m → Fin r) ℂ)) := by
        rw [← kronecker_sum_left, ← Matrix.smul_kronecker, hclass (σ * τ⁻¹),
          kronecker_sum_left]
        refine Finset.sum_congr rfl fun μ _ ↦ by rw [Matrix.smul_kronecker]
      rw [hclass_kron, Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Matrix.smul_mul, hproj_avg μ]
    refine ⟨fun μ ↦ ∑ p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m),
      c p * ((TauCeti.spechtChar μ (p.1 * p.2⁻¹) : ℂ) / (spechtDim μ : ℂ)), ?_⟩
    rw [← havg_X, ← hc, Finset.mul_sum, Finset.sum_mul]
    simp_rw [Matrix.mul_smul, Matrix.smul_mul, havg_elem, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ by rw [Finset.sum_smul]
  obtain ⟨a, ha⟩ := hX_lincomb
  -- Step 5: Identify `a μ` for each `μ` with `μ.parts.card ≤ r` via trace against `P_μ ⊗ₖ 1`.
  have htr_proj (ν : m.Partition) :
      ((schurProj r m ν ⊗ₖ (1 : Matrix (Fin m → Fin r) (Fin m → Fin r) ℂ)) * X).trace =
      (spechtDim ν : ℂ) *
        MvPolynomial.aeval (fun i : Fin r ↦ (hρ.eigenvalues i : ℂ))
          (TauCeti.schurPoly (Fin r) ℂ ν) := by
    let Pν := schurProj r m ν ⊗ₖ (1 : Matrix (Fin m → Fin r) (Fin m → Fin r) ℂ)
    have htr_F (pUV : Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin r) ℂ) :
        (Pν * F pUV).trace = (Pν * M₀).trace := by
      let W := tensorPowMatrix (pUV.1 : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
        tensorPowMatrix (pUV.2 : Matrix (Fin r) (Fin r) ℂ) m
      have hW' : Wᴴ * W = 1 := by
        dsimp [W]
        have hU' : (pUV.1 : Matrix (Fin r) (Fin r) ℂ)ᴴ * pUV.1 = 1 := by
          simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp pUV.1.2
        have hV' : (pUV.2 : Matrix (Fin r) (Fin r) ℂ)ᴴ * pUV.2 = 1 := by
          simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp pUV.2.2
        rw [kronecker_conjTranspose, ← Matrix.mul_kronecker_mul,
          tensorPowMatrix_conjTranspose, tensorPowMatrix_conjTranspose,
          ← tensorPowMatrix_mul, ← tensorPowMatrix_mul, hU', hV',
          tensorPowMatrix_one, Matrix.one_kronecker_one]
      have hcommP : Pν * W = W * Pν := by
        dsimp [Pν, W]
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          schurProj_commute_tensorPowMatrix, Matrix.one_mul, Matrix.mul_one]
      change (Pν * (W * M₀ * Wᴴ)).trace = (Pν * M₀).trace
      calc
        (Pν * (W * M₀ * Wᴴ)).trace = ((Pν * W) * (M₀ * Wᴴ)).trace := by
          simp only [Matrix.mul_assoc]
        _ = ((W * Pν) * (M₀ * Wᴴ)).trace := by rw [hcommP]
        _ = (W * (Pν * M₀) * Wᴴ).trace := by simp only [Matrix.mul_assoc]
        _ = (Wᴴ * W * (Pν * M₀)).trace := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
        _ = (Pν * M₀).trace := by rw [hW', Matrix.one_mul]
    have htr_X : (Pν * X).trace = (Pν * M₀).trace := by
      rw [show X = matrixIntegral F μHaar from rfl, matrixIntegral_mul_left Pν hF_int]
      simp only [Matrix.trace, Matrix.diag, matrixIntegral_apply]
      rw [← integral_finsetSum _ fun p _ ↦ by
        simp only [Matrix.mul_apply]
        exact integrable_finsetSum _ fun q _ ↦ (hF_int q p).const_mul (Pν p q)]
      have hconst : (fun pUV ↦ ∑ p, (Pν * F pUV) p p) = fun _ ↦ (Pν * M₀).trace :=
        funext fun pUV ↦ htr_F pUV
      rw [hconst, integral_const]
      simp [Matrix.trace, Matrix.diag]
    rw [htr_X]
    dsimp only [Pν, M₀]
    rw [trace_kronecker_one_mul, partialTraceRight_reindex_tensorPowMatrix,
      trace_schurProj_mul_tensorPowMatrix, schurPolyEval_of_isHermitian hρ ν]
  have htr_lhs (ν : m.Partition) :
      ((schurProj r m ν ⊗ₖ (1 : Matrix (Fin m → Fin r) (Fin m → Fin r) ℂ)) * X).trace =
      a ν * (weylDim r ν : ℂ) ^ 2 := by
    rw [ha, Finset.mul_sum, Matrix.trace_sum]
    have hterm (μ : m.Partition) :
        ((schurProj r m ν ⊗ₖ (1 : Matrix (Fin m → Fin r) (Fin m → Fin r) ℂ)) *
          (a μ • diagSymProj r m μ)).trace =
        if μ = ν then a ν * (weylDim r ν : ℂ) ^ 2 else 0 := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have hprod :
          (schurProj r m ν ⊗ₖ (1 : Matrix (Fin m → Fin r) (Fin m → Fin r) ℂ)) *
            diagSymProj r m μ =
          if μ = ν then diagSymProj r m ν else 0 := by
        unfold diagSymProj
        rw [Matrix.mul_smul, Finset.mul_sum]
        have hstep (π : Equiv.Perm (Fin m)) :
            (schurProj r m ν ⊗ₖ (1 : Matrix (Fin m → Fin r) (Fin m → Fin r) ℂ)) *
              ((schurProj r m μ * permMatrix r m π) ⊗ₖ (schurProj r m μ * permMatrix r m π)) =
            if μ = ν then
              (schurProj r m ν * permMatrix r m π) ⊗ₖ (schurProj r m ν * permMatrix r m π)
            else 0 := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, schurProj_mul, Matrix.one_mul]
          by_cases hμν : μ = ν
          · subst hμν; simp
          · have hνμ : ν ≠ μ := Ne.symm hμν
            simp [hμν, hνμ]
        simp_rw [hstep]
        split_ifs
        · rfl
        · simp
      rw [hprod]
      split_ifs with hμν
      · subst hμν; rw [(diagSymProj_properties r m μ).2.2.2]
      · simp
    simp_rw [hterm]
    simp
  rw [ha, ← Finset.sum_subset
    (Finset.filter_subset (fun μ : m.Partition ↦ μ.parts.card ≤ r) Finset.univ)]
  · refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    have hcard : μ.parts.card ≤ r := (Finset.mem_filter.mp hμ).2
    have hd_pos : 0 < weylDim r μ := weylDim_pos_of_parts_le hcard
    have hd_ne : (weylDim r μ : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt hd_pos))
    have ha_eq : a μ * (weylDim r μ : ℂ) ^ 2 =
        (spechtDim μ : ℂ) *
          MvPolynomial.aeval (fun i : Fin r ↦ (hρ.eigenvalues i : ℂ))
            (TauCeti.schurPoly (Fin r) ℂ μ) :=
      (htr_lhs μ).symm.trans (htr_proj μ)
    have ha_val : a μ =
        ((spechtDim μ : ℂ) *
          MvPolynomial.aeval (fun i : Fin r ↦ (hρ.eigenvalues i : ℂ))
            (TauCeti.schurPoly (Fin r) ℂ μ)) * ((weylDim r μ : ℂ) ^ 2)⁻¹ := by
      rw [← ha_eq, mul_assoc, mul_inv_cancel₀ hd_ne, mul_one]
    unfold omegaBlock
    rw [smul_smul, ha_val]
  · intro μ _ hμ
    have hgt : r < μ.parts.card :=
      Nat.lt_of_not_ge (fun h ↦ hμ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    rw [diagSymProj_eq_zero_of_lt_parts hgt, smul_zero]

end LocalUnitaryTwirl

end Papers.arxiv_2608_01770
