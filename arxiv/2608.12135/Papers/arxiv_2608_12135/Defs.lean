module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengkai Zhu, Xin Wang, "The Min-Rains
   Relative Entropy Is Not Tight for Exact PPT Entanglement Distillation", arXiv:2608.12135,
   https://arxiv.org/abs/2608.12135. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2608_12135.MatrixNorms

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Exact PPT Entanglement Distillation and Min-Rains Definitions

This module defines the operational and SDP quantities from Section 2 of *The Min-Rains Relative
Entropy Is Not Tight for Exact PPT Entanglement Distillation* (`arXiv:2608.12135`,
`main.tex` lines 378–466) and proves the Wang–Duan (2016)
exact one-shot SDP characterization under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2608_12135.IsCompletelyPositive`, `IsTracePreserving`, `IsCPTP`,
  `IsPPTOperation`: quantum channels and completely PPT-preserving operations.
* `Papers.arxiv_2608_12135.maxEntangledState`: the maximally entangled state `Φ_M` on
  `ℂ^M ⊗ ℂ^M`.
* `Papers.arxiv_2608_12135.swapOp`, `symProj`, `antisymProj`: swap operator and symmetric /
  antisymmetric projections on `ℂ^d ⊗ ℂ^d`.
* `Papers.arxiv_2608_12135.W₀`: exact PPT distillation SDP value
  `min { ‖E^Γ‖_∞ : P ≤ E ≤ 1 }` (Eq. (2.2)).
* `Papers.arxiv_2608_12135.oneShotDistillableOperational` (`\widehat{E}_{0,\mathrm{PPT}}^{(1)}`,
  Eq. (2.1)), `oneShotDistillable` (`E_{0,\mathrm{PPT}}^{(1)}`, Eq. (2.3)), and
  `regularizedDistillable` (`E_{0,\mathrm{PPT}}^\infty`, Eq. (2.4)).
* `Papers.arxiv_2608_12135.rainsSet` (`\mathsf{PPT}'`, Eq. (2.6)), `divZero` (`D_0`, Eq. (2.7)),
  `minRainsVal` (`M(P)` primal, Eq. (2.9)), `minRainsDualVal` (dual, Eq. (2.10)), and
  `minRainsRelativeEntropy` (`R_{\min}(\rho)`, Eq. (2.8)).

## Main results

* `Papers.arxiv_2608_12135.exists_W0_attained`: the SDP minimum `W₀ P` is attained.
* `Papers.arxiv_2608_12135.exists_pptOperation_iff_le_inv_W0` and
  `Papers.arxiv_2608_12135.oneShotDistillableOperational_eq_logb_floor`: the Wang–Duan (2016)
  exact one-shot PPT distillation characterization.
-/

public section

namespace Papers.arxiv_2608_12135

open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ### Maximally entangled state, swap operator, and (anti)symmetric projections -/

section SwapAndMaxEntangled

/-- The maximally entangled state `Φ_M = |Φ_M⟩⟨Φ_M|` on `ℂ^M ⊗ ℂ^M`, reusing
`Cslib.Quantum.pureState` and `Cslib.Quantum.maxEntangled`. -/
noncomputable def maxEntangledState (M : ℕ) :
    Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ :=
  Cslib.Quantum.pureState (Cslib.Quantum.maxEntangled (Fin M))

/-- Entrywise formula for `maxEntangledState M`. -/
theorem maxEntangledState_apply (M : ℕ) (i j k l : Fin M) :
    maxEntangledState M (i, j) (k, l) = if i = j ∧ k = l then (M : ℂ)⁻¹ else 0 := by
  unfold maxEntangledState
  simp only [Cslib.Quantum.pureState_apply, Cslib.Quantum.maxEntangled_apply, Fintype.card_fin]
  by_cases h1 : i = j <;> by_cases h2 : k = l
  · simp only [h1, h2, ↓reduceIte, and_self, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg M),
      Complex.ofReal_inv, Complex.ofReal_natCast]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- `maxEntangledState M` is a density matrix for `1 ≤ M`. -/
theorem isDensityMatrix_maxEntangledState {M : ℕ} (hM : 1 ≤ M) :
    Cslib.Quantum.IsDensityMatrix (maxEntangledState M) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  exact Cslib.Quantum.isDensityMatrix_pureState (Cslib.Quantum.norm_maxEntangled (ι := Fin M))

/-- `maxEntangledState M` is an orthogonal projection for `1 ≤ M`. -/
theorem isOrthProj_maxEntangledState {M : ℕ} (hM : 1 ≤ M) :
    IsOrthProj (maxEntangledState M) := by
  have hρ := isDensityMatrix_maxEntangledState hM
  refine ⟨hρ.posSemidef.isHermitian, ?_⟩
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, maxEntangledState_apply]
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
  by_cases hij : i = j
  · subst hij
    by_cases hkl : k = l
    · subst hkl
      simp only [true_and, ↓reduceIte, maxEntangledState_apply]
      calc ∑ x : Fin M, ∑ y : Fin M,
              (if x = y then (M : ℂ)⁻¹ else 0) *
                (if x = y ∧ True then (M : ℂ)⁻¹ else 0)
          = ∑ x : Fin M, ((M : ℂ)⁻¹ * (M : ℂ)⁻¹) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy.symm]) (by simp)]
            simp
        _ = (M : ℂ) * ((M : ℂ)⁻¹ * (M : ℂ)⁻¹) := by simp
        _ = (M : ℂ)⁻¹ := by field_simp [hMne]
    · simp only [true_and, hkl, ↓reduceIte, maxEntangledState_apply]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by simp
  · simp only [hij, false_and, ↓reduceIte, maxEntangledState_apply]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by simp

/-- The swap operator `F` on `ℂ^d ⊗ ℂ^d`: `F (i, j) (k, l) = δ_{i,l} δ_{j,k}`. -/
@[expose] def swapOp (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

@[simp] theorem swapOp_apply (d : ℕ) (i j k l : Fin d) :
    swapOp d (i, j) (k, l) = if i = l ∧ j = k then 1 else 0 :=
  rfl

/-- `swapOp d` is Hermitian. -/
theorem isHermitian_swapOp (d : ℕ) : (swapOp d).IsHermitian := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [conjTranspose_apply, swapOp_apply]
  by_cases h1 : i = l <;> by_cases h2 : j = k <;> simp [h1, h2, eq_comm]

/-- `swapOp d` squares to the identity. -/
theorem swapOp_mul_self (d : ℕ) : swapOp d * swapOp d = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp [Prod.mk.injEq, and_comm]
    · intro y _ hy; simp [hy.symm]
    · simp
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [hx.symm]
  · simp

/-- Partial transpose of `swapOp d` is `d • Φ_d` (Appendix B, line 1265). -/
theorem partialTranspose_swapOp (d : ℕ) :
    partialTranspose (swapOp d) = (d : ℂ) • maxEntangledState d := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [partialTranspose_apply, swapOp_apply, Matrix.smul_apply, smul_eq_mul,
    maxEntangledState_apply]
  by_cases hd : d = 0
  · exact Fin.elim0 (hd ▸ i)
  · have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    by_cases h : i = j ∧ k = l
    · rcases h with ⟨rfl, rfl⟩
      simp [mul_inv_cancel₀ hdC]
    · have h' : ¬ (i = j ∧ l = k) := fun ⟨h1, h2⟩ => h ⟨h1, h2.symm⟩
      simp [h, h']

/-- Partial transpose of `maxEntangledState M` is `M⁻¹ • swapOp M`. -/
theorem partialTranspose_maxEntangledState {M : ℕ} (hM : 1 ≤ M) :
    partialTranspose (maxEntangledState M) = ((M : ℂ)⁻¹) • swapOp M := by
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
  have h := congrArg partialTranspose (partialTranspose_swapOp M)
  rw [partialTranspose_partialTranspose, partialTranspose_smul] at h
  have h' := congrArg ((M : ℂ)⁻¹ • ·) h
  rw [smul_smul, inv_mul_cancel₀ hMne, one_smul] at h'
  exact h'.symm

/-- The symmetric projection `P_+ = (1 + F) / 2` on `ℂ^d ⊗ ℂ^d`. -/
@[expose] noncomputable def symProj (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (2⁻¹ : ℂ) • (1 + swapOp d)

/-- The antisymmetric projection `P_- = (1 - F) / 2` on `ℂ^d ⊗ ℂ^d`. -/
@[expose] noncomputable def antisymProj (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (2⁻¹ : ℂ) • (1 - swapOp d)

/-- `symProj d` is an orthogonal projection. -/
theorem isOrthProj_symProj (d : ℕ) : IsOrthProj (symProj d) := by
  refine ⟨?_, ?_⟩
  · rw [IsHermitian, symProj, conjTranspose_smul, conjTranspose_add, conjTranspose_one,
      (isHermitian_swapOp d).eq]
    simp
  · unfold symProj
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add, mul_add,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, swapOp_mul_self]
    ext p q
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring

/-- `antisymProj d` is an orthogonal projection. -/
theorem isOrthProj_antisymProj (d : ℕ) : IsOrthProj (antisymProj d) := by
  refine ⟨?_, ?_⟩
  · rw [IsHermitian, antisymProj, conjTranspose_smul, conjTranspose_sub, conjTranspose_one,
      (isHermitian_swapOp d).eq]
    simp
  · unfold antisymProj
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sub_mul, mul_sub, mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, swapOp_mul_self]
    ext p q
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring

theorem symProj_add_antisymProj (d : ℕ) : symProj d + antisymProj d = 1 := by
  ext p q
  simp only [Matrix.add_apply, symProj, antisymProj, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul]
  ring

theorem symProj_sub_antisymProj (d : ℕ) : symProj d - antisymProj d = swapOp d := by
  ext p q
  simp only [Matrix.sub_apply, symProj, antisymProj, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul]
  ring

/-- `swapOp d` satisfies `-1 ≤ swapOp d ≤ 1`. -/
theorem neg_one_le_swapOp_and_le_one (d : ℕ) :
    -(1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ≤ swapOp d ∧
      swapOp d ≤ 1 := by
  constructor
  · rw [Matrix.le_iff, sub_neg_eq_add]
    have h : swapOp d + 1 = ((2 : ℝ) : ℂ) • symProj d := by
      ext p q; simp only [Matrix.add_apply, Matrix.smul_apply, symProj, smul_eq_mul]; norm_num; ring
    rw [h]
    exact (isOrthProj_symProj d).posSemidef.smul (Complex.zero_le_real.mpr (by norm_num))
  · rw [Matrix.le_iff]
    have h : (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) - swapOp d =
        ((2 : ℝ) : ℂ) • antisymProj d := by
      ext p q
      simp only [Matrix.sub_apply, Matrix.smul_apply, antisymProj, smul_eq_mul]
      norm_num; ring
    rw [h]
    exact (isOrthProj_antisymProj d).posSemidef.smul (Complex.zero_le_real.mpr (by norm_num))

end SwapAndMaxEntangled

/-! ### Completely positive maps, quantum channels, and PPT operations -/

section Channels

variable {ι κ α β α' β' : Type*}

/-- Action of `id_{M_k} ⊗ 𝒩` on block matrices in `Matrix (Fin k × ι) (Fin k × ι) ℂ`. -/
@[expose] def idTensor (k : ℕ) (𝒩 : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (X : Matrix (Fin k × ι) (Fin k × ι) ℂ) : Matrix (Fin k × κ) (Fin k × κ) ℂ :=
  fun p q => 𝒩 (fun i j => X (p.1, i) (q.1, j)) p.2 q.2

/-- A linear map `𝒩` is completely positive if `id_{M_k} ⊗ 𝒩` preserves positive semidefiniteness
for every ancilla dimension `k : ℕ`. -/
def IsCompletelyPositive (𝒩 : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) : Prop :=
  ∀ (k : ℕ) (X : Matrix (Fin k × ι) (Fin k × ι) ℂ),
    X.PosSemidef → (idTensor k 𝒩 X).PosSemidef

/-- A linear map `𝒩` is trace-preserving if `Tr(𝒩(X)) = Tr(X)` for all `X`. -/
def IsTracePreserving [Fintype ι] [Fintype κ]
    (𝒩 : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) : Prop :=
  ∀ X : Matrix ι ι ℂ, (𝒩 X).trace = X.trace

/-- A quantum channel is a completely positive, trace-preserving (CPTP) linear map. -/
structure IsCPTP [Fintype ι] [Fintype κ]
    (𝒩 : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) : Prop where
  /-- The map is completely positive. -/
  cp : IsCompletelyPositive 𝒩
  /-- The map is trace-preserving. -/
  tp : IsTracePreserving 𝒩

/-- A bipartite quantum channel `𝒩 : ℒ(ℋ_A ⊗ ℋ_B) → ℒ(ℋ_{A'} ⊗ ℋ_{B'})` is a **PPT operation**
if it is CPTP and `Γ_{B'} ∘ 𝒩 ∘ Γ_B` is completely positive (`main.tex` lines 381–382). -/
structure IsPPTOperation [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    (𝒩 : Matrix (α × β) (α × β) ℂ →ₗ[ℂ] Matrix (α' × β') (α' × β') ℂ) : Prop where
  /-- The map is a CPTP quantum channel. -/
  cptp : IsCPTP 𝒩
  /-- The partially transposed map `Γ_{B'} ∘ 𝒩 ∘ Γ_B` is completely positive. -/
  ppt : IsCompletelyPositive
    ((partialTransposeLinearMap α' β').comp (𝒩.comp (partialTransposeLinearMap α β)))

/-- Every completely positive map is positive (taking `k = 1`). -/
theorem IsCompletelyPositive.posSemidef {𝒩 : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    (h𝒩 : IsCompletelyPositive 𝒩) {X : Matrix ι ι ℂ} (hX : X.PosSemidef) :
    (𝒩 X).PosSemidef := by
  let e : Fin 1 × ι ≃ ι := (Equiv.uniqueProd ι (Fin 1))
  let X' : Matrix (Fin 1 × ι) (Fin 1 × ι) ℂ := reindex e.symm e.symm X
  have hX' : X'.PosSemidef := (posSemidef_reindex_iff e.symm X).mpr hX
  have hY := h𝒩 1 X' hX'
  let e' : Fin 1 × κ ≃ κ := (Equiv.uniqueProd κ (Fin 1))
  have heq : reindex e' e' (idTensor 1 𝒩 X') = 𝒩 X := by
    ext a b
    have hblock : (fun i j => X' (0, i) (0, j)) = X := by
      ext i j; rfl
    change 𝒩 (fun i j => X' (0, i) (0, j)) a b = 𝒩 X a b
    rw [hblock]
  exact heq ▸ (posSemidef_reindex_iff e' _).mpr hY

/-- A sum of two completely positive maps is completely positive. -/
theorem IsCompletelyPositive.add {𝒩₁ 𝒩₂ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    (h₁ : IsCompletelyPositive 𝒩₁) (h₂ : IsCompletelyPositive 𝒩₂) :
    IsCompletelyPositive (𝒩₁ + 𝒩₂) := by
  intro k X hX
  have hsum : idTensor k (𝒩₁ + 𝒩₂) X = idTensor k 𝒩₁ X + idTensor k 𝒩₂ X := by
    ext ⟨r, a⟩ ⟨s, b⟩; rfl
  rw [hsum]
  exact (h₁ k X hX).add (h₂ k X hX)

/-- The measure-and-prepare rank-one map `X ↦ Tr(A * X) • B` as a `ℂ`-linear map. -/
@[expose] def measurePrepareMap [Fintype ι] (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ where
  toFun X := (A * X).trace • B
  map_add' X Y := by rw [Matrix.mul_add, trace_add, add_smul]
  map_smul' c X := by rw [Matrix.mul_smul, trace_smul, smul_assoc]; rfl

/-- A measure-and-prepare map `X ↦ Tr(A * X) • B` is completely positive when `A ≥ 0`, `B ≥ 0`. -/
theorem isCompletelyPositive_measurePrepareMap [Fintype ι] [Finite κ]
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    IsCompletelyPositive (measurePrepareMap A B) := by
  classical
  let := Fintype.ofFinite κ
  intro k X hX
  let M : Matrix (Fin k) (Fin k) ℂ :=
    Matrix.of fun r s => (A * Matrix.of fun i j => X (r, i) (s, j)).trace
  have htensor : idTensor k (measurePrepareMap A B) X = M ⊗ₖ B := by
    ext ⟨r, a⟩ ⟨s, b⟩; rfl
  rw [htensor]
  have hM : M.PosSemidef := by
    let C : Matrix ι ι ℂ := CFC.sqrt A
    have hC_psd : C.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
    have hC_mul : Cᴴ * C = A := by
      rw [hC_psd.isHermitian.eq]
      exact CFC.sqrt_mul_sqrt_self A hA.nonneg
    apply PosSemidef.of_dotProduct_mulVec_nonneg
    · ext r s
      simp only [conjTranspose_apply, M, Matrix.of_apply, Matrix.trace, diag_apply,
        Matrix.mul_apply, Complex.star_def, map_sum, map_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hAji : (starRingEnd ℂ) (A j i) = A i j := by
        simpa [conjTranspose_apply, Complex.star_def] using
          congrFun (congrFun hA.isHermitian.eq i) j
      have hXji : (starRingEnd ℂ) (X (s, i) (r, j)) = X (r, j) (s, i) := by
        simpa [conjTranspose_apply, Complex.star_def] using
          congrFun (congrFun hX.isHermitian.eq (r, j)) (s, i)
      rw [hAji, hXji]
    · intro w
      have hquad : star w ⬝ᵥ (M *ᵥ w) =
          ∑ p : ι,
            star (fun q : Fin k × ι => w q.1 * star (C p q.2)) ⬝ᵥ
              (X *ᵥ fun q : Fin k × ι => w q.1 * star (C p q.2)) := by
        have hlhs : star w ⬝ᵥ (M *ᵥ w) =
            ∑ r : Fin k, ∑ s : Fin k, ∑ i : ι, ∑ j : ι, ∑ p : ι,
              star (w r) * (star (C p i) * C p j) * X (r, j) (s, i) * w s := by
          simp only [dotProduct, Matrix.mulVec, M, Matrix.of_apply, Matrix.trace, diag_apply,
            Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hAij : A i j = ∑ p : ι, star (C p i) * C p j := by
            simpa [Matrix.mul_apply, conjTranspose_apply] using congrFun (congrFun hC_mul.symm i) j
          rw [hAij, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by simp only [Pi.star_apply]; ring
        have hrhs : (∑ p : ι,
            star (fun q : Fin k × ι => w q.1 * star (C p q.2)) ⬝ᵥ
              (X *ᵥ fun q : Fin k × ι => w q.1 * star (C p q.2))) =
            ∑ p : ι, ∑ r : Fin k, ∑ s : Fin k, ∑ i : ι, ∑ j : ι,
              star (w r) * (star (C p i) * C p j) * X (r, j) (s, i) * w s := by
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply,
            star_mul', star_star, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hlhs, hrhs]
        calc ∑ r : Fin k, ∑ s : Fin k, ∑ i : ι, ∑ j : ι, ∑ p : ι,
              star (w r) * (star (C p i) * C p j) * X (r, j) (s, i) * w s
            = ∑ r : Fin k, ∑ s : Fin k, ∑ i : ι, ∑ p : ι, ∑ j : ι,
                star (w r) * (star (C p i) * C p j) * X (r, j) (s, i) * w s :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ r : Fin k, ∑ s : Fin k, ∑ p : ι, ∑ i : ι, ∑ j : ι,
                star (w r) * (star (C p i) * C p j) * X (r, j) (s, i) * w s :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ r : Fin k, ∑ p : ι, ∑ s : Fin k, ∑ i : ι, ∑ j : ι,
                star (w r) * (star (C p i) * C p j) * X (r, j) (s, i) * w s :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ p : ι, ∑ r : Fin k, ∑ s : Fin k, ∑ i : ι, ∑ j : ι,
                star (w r) * (star (C p i) * C p j) * X (r, j) (s, i) * w s := Finset.sum_comm
      rw [hquad]
      exact Finset.sum_nonneg fun p _ => hX.dotProduct_mulVec_nonneg _
  exact hM.kronecker hB

/-- The Hilbert–Schmidt adjoint `𝒩†` of a linear map `𝒩 : M_ι → M_κ`, characterized by
`Tr(𝒩†(Y) * X) = Tr(Y * 𝒩(X))`. -/
@[expose] def hsAdjoint [Fintype κ] [DecidableEq ι]
    (𝒩 : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) : Matrix κ κ ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun Y := fun i j => (Y * 𝒩 (Matrix.single j i 1)).trace
  map_add' Y₁ Y₂ := by
    ext i j
    change ((Y₁ + Y₂) * 𝒩 (Matrix.single j i 1)).trace =
      (Y₁ * 𝒩 (Matrix.single j i 1)).trace + (Y₂ * 𝒩 (Matrix.single j i 1)).trace
    rw [Matrix.add_mul, trace_add]
  map_smul' c Y := by
    ext i j
    change ((c • Y) * 𝒩 (Matrix.single j i 1)).trace =
      c * (Y * 𝒩 (Matrix.single j i 1)).trace
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul]

/-- Adjoint identity `Tr(𝒩†(Y) * X) = Tr(Y * 𝒩(X))`. -/
theorem trace_hsAdjoint_mul [Fintype ι] [Fintype κ] [DecidableEq ι]
    (𝒩 : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (Y : Matrix κ κ ℂ) (X : Matrix ι ι ℂ) :
    (hsAdjoint 𝒩 Y * X).trace = (Y * 𝒩 X).trace := by
  have hX : X = ∑ j : ι, ∑ i : ι, X j i • Matrix.single j i (1 : ℂ) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b (fun i _ hi => by simp [hi]) (by simp)]
      simp
    · intro j _ hj
      refine Finset.sum_eq_zero fun i _ => by simp [hj]
    · simp
  conv_rhs => rw [hX]
  simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul,
    smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, hsAdjoint, LinearMap.coe_mk]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- A matrix `A` whose quadratic form `vᴴ A v` is real-nonnegative for all `v : ι → ℂ`
is Hermitian (by complex polarization) and hence positive semidefinite. -/
private theorem posSemidef_of_forall_dotProduct_mulVec_nonneg [Fintype ι]
    {A : Matrix ι ι ℂ} (h : ∀ v : ι → ℂ, 0 ≤ star v ⬝ᵥ (A *ᵥ v)) : A.PosSemidef := by
  classical
  apply PosSemidef.of_dotProduct_mulVec_nonneg _ h
  ext i j
  have him : ∀ v : ι → ℂ, (star v ⬝ᵥ (A *ᵥ v)).im = 0 := fun v =>
    (Complex.nonneg_iff.mp (h v)).2.symm
  have hdiag (k : ι) : (A k k).im = 0 := by
    have hk := him (Pi.single k 1)
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hk
  have h1 := him (Pi.single i 1 + Pi.single j 1)
  have h2 := him (Pi.single i 1 + Complex.I • Pi.single j 1)
  have hquad (c : ℂ) :
      star (Pi.single i 1 + c • Pi.single j 1) ⬝ᵥ (A *ᵥ (Pi.single i 1 + c • Pi.single j 1)) =
        A i i + c * A i j + star c * A j i + (star c * c) * A j j := by
    have hs : star (Pi.single i (1 : ℂ) + c • Pi.single j 1) =
        Pi.single i 1 + star c • Pi.single j 1 := by
      ext k
      by_cases hki : k = i <;> by_cases hkj : k = j
      · subst hki; subst hkj; simp
      · subst hki; simp [hkj]
      · subst hkj; simp [hki]
      · simp [hki, hkj]
    have hsd (a b : ι) : Pi.single a (1 : ℂ) ⬝ᵥ (A *ᵥ Pi.single b 1) = A a b := by
      simp [Matrix.mulVec_single, dotProduct, Pi.single_apply]
    rw [hs, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct,
      hsd, hsd, hsd, hsd]
    simp only [smul_eq_mul]
    ring
  have h1' := hquad 1
  simp only [one_smul, one_mul, star_one] at h1'
  rw [h1'] at h1
  have h2' := hquad Complex.I
  rw [h2'] at h2
  have him1 : (A i j).im + (A j i).im = 0 := by
    simp only [Complex.add_im, hdiag i, hdiag j, zero_add, add_zero] at h1
    linarith
  have him2 : (A i j).re - (A j i).re = 0 := by
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.star_def,
      Complex.conj_I, Complex.neg_re, Complex.neg_im, hdiag i, hdiag j] at h2
    linarith
  rw [conjTranspose_apply, Complex.star_def]
  apply Complex.ext
  · simp [Complex.conj_re]; linarith
  · simp [Complex.conj_im]; linarith

/-- The Hilbert–Schmidt adjoint of a completely positive map is positive. -/
theorem hsAdjoint_posSemidef [Finite ι] [Fintype κ] [DecidableEq ι]
    {𝒩 : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (h𝒩 : IsCompletelyPositive 𝒩)
    {Y : Matrix κ κ ℂ} (hY : Y.PosSemidef) : (hsAdjoint 𝒩 Y).PosSemidef := by
  let := Fintype.ofFinite ι
  apply posSemidef_of_forall_dotProduct_mulVec_nonneg
  intro v
  have hquad : star v ⬝ᵥ (hsAdjoint 𝒩 Y *ᵥ v) =
      (hsAdjoint 𝒩 Y * vecMulVec v (star v)).trace := by
    simp only [dotProduct, Matrix.mulVec, Matrix.trace, diag_apply, Matrix.mul_apply,
      vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hquad, trace_hsAdjoint_mul]
  exact hY.trace_mul_nonneg (h𝒩.posSemidef (posSemidef_vecMulVec_self_star v))

/-- The Hilbert–Schmidt adjoint of a trace-preserving map is unital (`𝒩†(1) = 1`). -/
theorem hsAdjoint_one [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {𝒩 : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (h𝒩 : IsTracePreserving 𝒩) :
    hsAdjoint 𝒩 1 = 1 := by
  ext i j
  change (1 * 𝒩 (Matrix.single j i 1)).trace = (1 : Matrix ι ι ℂ) i j
  rw [Matrix.one_mul, h𝒩, Matrix.trace, Matrix.one_apply]
  simp only [diag_apply, Matrix.single_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk.symm]) (by simp)]
    simp
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hkj : j = k
    · subst hkj; simp [hij]
    · simp [hkj]

/-- Partial transpose commutes with `hsAdjoint`. -/
theorem hsAdjoint_partialTranspose_comp [Finite α] [Finite β] [Fintype α'] [Fintype β']
    [DecidableEq α] [DecidableEq β]
    (𝒩 : Matrix (α × β) (α × β) ℂ →ₗ[ℂ] Matrix (α' × β') (α' × β') ℂ)
    (Y : Matrix (α' × β') (α' × β') ℂ) :
    hsAdjoint ((partialTransposeLinearMap α' β').comp (𝒩.comp (partialTransposeLinearMap α β))) Y =
      partialTranspose (hsAdjoint 𝒩 (partialTranspose Y)) := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  ext p q
  have h1 : (hsAdjoint ((partialTransposeLinearMap α' β').comp
      (𝒩.comp (partialTransposeLinearMap α β))) Y * Matrix.single q p 1).trace =
      (partialTranspose (hsAdjoint 𝒩 (partialTranspose Y)) * Matrix.single q p 1).trace := by
    rw [trace_hsAdjoint_mul]
    simp only [LinearMap.comp_apply, partialTransposeLinearMap_apply]
    rw [← trace_partialTranspose_mul_partialTranspose Y (partialTranspose _),
      partialTranspose_partialTranspose, ← trace_hsAdjoint_mul,
      ← trace_partialTranspose_mul_partialTranspose _ (partialTranspose _),
      partialTranspose_partialTranspose]
  have htr (A : Matrix (α × β) (α × β) ℂ) : (A * Matrix.single q p 1).trace = A p q := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Matrix.single_apply, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q (fun r _ hr => by simp [hr.symm]) (by simp)]
      simp
    · intro r _ hr
      refine Finset.sum_eq_zero fun s _ => by simp [hr.symm]
    · simp
  rwa [htr, htr] at h1

end Channels

/-! ### Exact PPT distillation SDP `W₀`, operational rates, and Wang–Duan characterization -/

/-- The set of positive semidefinite matrices is closed in `Matrix n n ℂ`. -/
theorem isClosed_posSemidef {n : Type*} [Finite n] :
    IsClosed { X : Matrix n n ℂ | X.PosSemidef } := by
  classical
  let := Fintype.ofFinite n
  have heq : { X : Matrix n n ℂ | X.PosSemidef } =
      { X : Matrix n n ℂ | Xᴴ = X } ∩
        ⋂ v : n → ℂ, { X : Matrix n n ℂ | 0 ≤ (star v ⬝ᵥ (X *ᵥ v)).re ∧
          (star v ⬝ᵥ (X *ᵥ v)).im = 0 } := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      posSemidef_iff_dotProduct_mulVec, IsHermitian, Complex.nonneg_iff]
    constructor
    · rintro ⟨hH, hq⟩
      exact ⟨hH, fun v => ⟨(hq v).1, (hq v).2.symm⟩⟩
    · rintro ⟨hH, hq⟩
      exact ⟨hH, fun v => ⟨(hq v).1, (hq v).2.symm⟩⟩
  rw [heq]
  have hcont_entry (i j : n) : Continuous (fun X : Matrix n n ℂ => X i j) := by
    let f : Matrix n n ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun X => X i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact LinearMap.continuous_of_finiteDimensional f
  refine IsClosed.inter ?_ (isClosed_iInter fun v => ?_)
  · have hH : { X : Matrix n n ℂ | Xᴴ = X } =
        ⋂ i : n, ⋂ j : n, { X : Matrix n n ℂ | star (X j i) = X i j } := by
      ext X
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h i j => by simpa [conjTranspose_apply] using congrFun (congrFun h i) j,
        fun h => by ext i j; simpa [conjTranspose_apply] using h i j⟩
    rw [hH]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (continuous_star.comp (hcont_entry j i)) (hcont_entry i j)
  · have hqcont : Continuous (fun X : Matrix n n ℂ => star v ⬝ᵥ (X *ᵥ v)) := by
      let f : Matrix n n ℂ →ₗ[ℂ] ℂ :=
        { toFun := fun X => star v ⬝ᵥ (X *ᵥ v)
          map_add' := fun X Y => by rw [add_mulVec, dotProduct_add]
          map_smul' := fun c X => by
            simp only [RingHom.id_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
              Matrix.smul_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring }
      exact LinearMap.continuous_of_finiteDimensional f
    exact IsClosed.inter
      (isClosed_le continuous_const (Complex.continuous_re.comp hqcont))
      (isClosed_eq (Complex.continuous_im.comp hqcont) continuous_const)

/-- The SDP feasible set `{ E : P ≤ E ≤ 1 }` is compact for any positive semidefinite `P`. -/
theorem isCompact_feasible_W0 {α β : Type*} [Finite α] [Finite β] [DecidableEq α] [DecidableEq β]
    {P : Matrix (α × β) (α × β) ℂ} (hP : P.PosSemidef) :
    IsCompact { E : Matrix (α × β) (α × β) ℂ | P ≤ E ∧ E ≤ 1 } := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  have hclosed : IsClosed { E : Matrix (α × β) (α × β) ℂ | P ≤ E ∧ E ≤ 1 } := by
    have heq : { E : Matrix (α × β) (α × β) ℂ | P ≤ E ∧ E ≤ 1 } =
        (fun E => E - P) ⁻¹' { X | X.PosSemidef } ∩
          (fun E => 1 - E) ⁻¹' { X | X.PosSemidef } := by
      ext E; simp [Matrix.le_iff]
    rw [heq]
    exact (isClosed_posSemidef.preimage (continuous_id.sub continuous_const)).inter
      (isClosed_posSemidef.preimage (continuous_const.sub continuous_id))
  have hbdd : Bornology.IsBounded { E : Matrix (α × β) (α × β) ℂ | P ≤ E ∧ E ≤ 1 } := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun E ⟨hPE, hE1⟩ => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hE_psd : E.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (hP.nonneg.trans hPE)
    refine (l2_opNorm_le_iff_of_isHermitian hE_psd.isHermitian zero_le_one).mpr ⟨?_, ?_⟩
    · have hneg : -((1 : ℝ) : ℂ) • (1 : Matrix (α × β) (α × β) ℂ) ≤ 0 := by
        rw [Matrix.le_iff, zero_sub, neg_smul, neg_neg, Complex.ofReal_one, one_smul]
        exact PosSemidef.one
      exact hneg.trans hE_psd.nonneg
    · simpa only [Complex.ofReal_one, one_smul] using hE1
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

section Distillation

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The exact one-shot PPT distillation SDP value
`W₀(P) := min { ‖E^Γ‖_∞ : P ≤ E ≤ 1 }` (`main.tex` Eq. (2.2)). -/
noncomputable def W₀ (P : Matrix (α × β) (α × β) ℂ) : ℝ :=
  sInf { r : ℝ | ∃ E : Matrix (α × β) (α × β) ℂ, P ≤ E ∧ E ≤ 1 ∧ ‖partialTranspose E‖ = r }

/-- The map `E ↦ ‖partialTranspose E‖` is continuous. -/
theorem continuous_norm_partialTranspose :
    Continuous (fun E : Matrix (α × β) (α × β) ℂ => ‖partialTranspose E‖) := by
  have hlin : Continuous (partialTransposeLinearMap α β) :=
    LinearMap.continuous_of_finiteDimensional _
  exact continuous_norm.comp hlin

/-- Any feasible `E` with `P ≤ E ≤ 1` bounds `W₀ P` from above. -/
theorem W0_le_of_feasible {P E : Matrix (α × β) (α × β) ℂ} (hPE : P ≤ E) (hE1 : E ≤ 1) :
    W₀ P ≤ ‖partialTranspose E‖ := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨F, _, _, rfl⟩
    exact norm_nonneg _
  · exact ⟨E, hPE, hE1, rfl⟩

/-- The minimum in `W₀ P` is attained for every orthogonal projection `P`. -/
theorem exists_W0_attained {P : Matrix (α × β) (α × β) ℂ} (hP : IsOrthProj P) :
    ∃ E : Matrix (α × β) (α × β) ℂ, P ≤ E ∧ E ≤ 1 ∧ ‖partialTranspose E‖ = W₀ P := by
  let S := { E : Matrix (α × β) (α × β) ℂ | P ≤ E ∧ E ≤ 1 }
  have hne : S.Nonempty := ⟨1, hP.le_one, le_rfl⟩
  have hcomp : IsCompact S := isCompact_feasible_W0 hP.posSemidef
  obtain ⟨E₀, hE₀, hmin⟩ :=
    hcomp.exists_isMinOn hne continuous_norm_partialTranspose.continuousOn
  refine ⟨E₀, hE₀.1, hE₀.2, le_antisymm ?_ (W0_le_of_feasible hE₀.1 hE₀.2)⟩
  apply le_csInf
  · exact ⟨‖partialTranspose E₀‖, E₀, hE₀.1, hE₀.2, rfl⟩
  · rintro r ⟨E, hPE, hE1, rfl⟩
    exact hmin ⟨hPE, hE1⟩

/-- Every feasible `E` satisfies `‖E^Γ‖_∞ ≥ Tr(P) / dim(ℋ_{AB})`. -/
theorem trace_div_card_le_norm_partialTranspose {P E : Matrix (α × β) (α × β) ℂ}
    (hP : IsOrthProj P) (hPE : P ≤ E) :
    P.trace.re / (Fintype.card (α × β) : ℝ) ≤ ‖partialTranspose E‖ := by
  by_cases hne : Nonempty (α × β)
  · have hcard_pos : (0 : ℝ) < Fintype.card (α × β) := by exact_mod_cast Fintype.card_pos
    rw [div_le_iff₀ hcard_pos]
    have hE_psd : E.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (hP.nonneg.trans hPE)
    have htr_le : P.trace.re ≤ E.trace.re := by
      have h := posSemidef_trace_re_nonneg (Matrix.le_iff.mp hPE)
      rw [trace_sub, Complex.sub_re] at h
      linarith
    have hnorm_tr : E.trace.re ≤ ‖(partialTranspose E).trace‖ := by
      rw [trace_partialTranspose]
      exact Complex.re_le_norm E.trace
    have hbound := Matrix.norm_trace_le_card_mul_l2_opNorm (partialTranspose E)
    linarith
  · have : IsEmpty (α × β) := not_nonempty_iff.mp hne
    simp [Fintype.card_eq_zero]

/-- For a nonzero orthogonal projection `P`, `0 < P.trace.re / card(α × β) ≤ W₀ P ≤ 1`. -/
theorem W0_bounds {P : Matrix (α × β) (α × β) ℂ} (hP : IsOrthProj P) (hne : P ≠ 0) :
    0 < P.trace.re / (Fintype.card (α × β) : ℝ) ∧
      P.trace.re / (Fintype.card (α × β) : ℝ) ≤ W₀ P ∧ W₀ P ≤ 1 := by
  have hnonempty : Nonempty (α × β) := by
    by_contra hempty
    have : IsEmpty (α × β) := not_nonempty_iff.mp hempty
    exact hne (Subsingleton.elim P 0)
  have hcard_pos : (0 : ℝ) < Fintype.card (α × β) := by exact_mod_cast Fintype.card_pos
  have hpos : 0 < P.trace.re / (Fintype.card (α × β) : ℝ) :=
    div_pos (hP.trace_re_pos_of_ne_zero hne) hcard_pos
  obtain ⟨E₀, hPE₀, hE₀1, hW₀⟩ := exists_W0_attained hP
  refine ⟨hpos, hW₀ ▸ trace_div_card_le_norm_partialTranspose hP hPE₀, ?_⟩
  calc W₀ P ≤ ‖partialTranspose (1 : Matrix (α × β) (α × β) ℂ)‖ :=
        W0_le_of_feasible hP.le_one le_rfl
    _ = ‖(1 : Matrix (α × β) (α × β) ℂ)‖ := by rw [partialTranspose_one]
    _ ≤ 1 := Matrix.l2_opNorm_one_le

/-- `0 < W₀ P` for any nonzero orthogonal projection `P`. -/
theorem W0_pos {P : Matrix (α × β) (α × β) ℂ} (hP : IsOrthProj P) (hne : P ≠ 0) :
    0 < W₀ P :=
  lt_of_lt_of_le (W0_bounds hP hne).1 (W0_bounds hP hne).2.1

/-- `W₀ P ≤ 1` for any orthogonal projection `P`. -/
theorem W0_le_one {P : Matrix (α × β) (α × β) ℂ} (hP : IsOrthProj P) : W₀ P ≤ 1 := by
  calc W₀ P ≤ ‖partialTranspose (1 : Matrix (α × β) (α × β) ℂ)‖ :=
        W0_le_of_feasible hP.le_one le_rfl
    _ = ‖(1 : Matrix (α × β) (α × β) ℂ)‖ := by rw [partialTranspose_one]
    _ ≤ 1 := Matrix.l2_opNorm_one_le

/-- `W₀` is invariant under bipartite coordinate reindexing `eA × eB`. -/
theorem W0_reindex_prod {α' β' : Type*} [Fintype α'] [Fintype β'] [DecidableEq α'] [DecidableEq β']
    (eA : α ≃ α') (eB : β ≃ β') (P : Matrix (α × β) (α × β) ℂ) :
    W₀ (reindex (eA.prodCongr eB) (eA.prodCongr eB) P) = W₀ P := by
  let e := eA.prodCongr eB
  have hset : { r : ℝ | ∃ E', reindex e e P ≤ E' ∧ E' ≤ 1 ∧ ‖partialTranspose E'‖ = r } =
      { r : ℝ | ∃ E, P ≤ E ∧ E ≤ 1 ∧ ‖partialTranspose E‖ = r } := by
    ext r
    constructor
    · rintro ⟨E', h1, h2, rfl⟩
      refine ⟨reindex e.symm e.symm E', ?_, ?_, ?_⟩
      · have := (reindex_le_reindex_iff e.symm _ _).mpr h1
        simpa [reindex_apply] using this
      · have := (reindex_le_reindex_iff e.symm _ _).mpr h2
        have h1e : reindex e.symm e.symm (1 : Matrix (α' × β') (α' × β') ℂ) = 1 :=
          map_one (reindexStarAlgEquiv ℂ ℂ e.symm)
        rwa [h1e] at this
      · change ‖partialTranspose (reindex (eA.symm.prodCongr eB.symm)
            (eA.symm.prodCongr eB.symm) E')‖ = ‖partialTranspose E'‖
        rw [partialTranspose_reindex_prod, l2_opNorm_reindex]
    · rintro ⟨E, h1, h2, rfl⟩
      refine ⟨reindex e e E, (reindex_le_reindex_iff e P E).mpr h1, ?_, ?_⟩
      · have h1e : reindex e e (1 : Matrix (α × β) (α × β) ℂ) = 1 :=
          map_one (reindexStarAlgEquiv ℂ ℂ e)
        simpa only [h1e] using (reindex_le_reindex_iff e E 1).mpr h2
      · rw [partialTranspose_reindex_prod, l2_opNorm_reindex]
  unfold W₀
  rw [hset]

/-- The operational one-shot exact PPT distillable entanglement
`\widehat{E}_{0,\mathrm{PPT}}^{(1)}(\rho)` (`main.tex` Eq. (2.1)). -/
noncomputable def oneShotDistillableOperational (ρ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  sSup { r : ℝ | ∃ M : ℕ, 1 ≤ M ∧
    (∃ 𝒩 : Matrix (α × β) (α × β) ℂ →ₗ[ℂ] Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ,
      IsPPTOperation 𝒩 ∧ 𝒩 ρ = maxEntangledState M) ∧
    r = Real.logb 2 (M : ℝ) }

/-- The continuous one-shot exact PPT distillable entanglement
`E_{0,\mathrm{PPT}}^{(1)}(\rho) := -\log_2 W_0(P)` (`main.tex` Eq. (2.3)). -/
@[expose] noncomputable def oneShotDistillable (ρ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  -Real.logb 2 (W₀ (supportProj ρ))

/-- The regularized exact PPT distillable entanglement
`E_{0,\mathrm{PPT}}^\infty(\rho)` (`main.tex` Eq. (2.4)). -/
@[expose] noncomputable def regularizedDistillable (ρ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  ⨆ n : { n : ℕ // 1 ≤ n },
    (1 / (n.1 : ℝ)) * oneShotDistillableOperational (bipartitePow ρ n.1)

omit [DecidableEq α] [DecidableEq β] in
/-- Congruence of `regularizedDistillable` with any sequence matching the operational rates on
all tensor powers `n ≥ 1`. -/
theorem regularizedDistillable_eq_iSup_of_eq {ρ : Matrix (α × β) (α × β) ℂ} {f : ℕ → ℝ}
    (hf : ∀ n : ℕ, 1 ≤ n → oneShotDistillableOperational (bipartitePow ρ n) = f n) :
    regularizedDistillable ρ = ⨆ n : { n : ℕ // 1 ≤ n }, f n.1 / (n.1 : ℝ) := by
  unfold regularizedDistillable
  congr 1
  ext ⟨n, hn⟩
  rw [hf n hn, one_div_mul_eq_div]

/-- **Wang–Duan (2016) exact one-shot PPT distillation characterization** (`main.tex` lines
392–403): exact distillation from `ρ` to `Φ_M` (`M ≥ 1`) by a PPT operation is possible if and
only if `M ≤ W₀(supportProj ρ)⁻¹`. -/
theorem exists_pptOperation_iff_le_inv_W0 {ρ : Matrix (α × β) (α × β) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) {M : ℕ} (hM : 1 ≤ M) :
    (∃ 𝒩 : Matrix (α × β) (α × β) ℂ →ₗ[ℂ] Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ,
      IsPPTOperation 𝒩 ∧ 𝒩 ρ = maxEntangledState M) ↔
    (M : ℝ) ≤ (W₀ (supportProj ρ))⁻¹ := by
  let P := supportProj ρ
  have hP : IsOrthProj P := isOrthProj_supportProj ρ
  have hPne : P ≠ 0 := supportProj_ne_zero_of_isDensityMatrix hρ
  have hWpos : 0 < W₀ P := W0_pos hP hPne
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  constructor
  · rintro ⟨𝒩, h𝒩, hdist⟩
    let E : Matrix (α × β) (α × β) ℂ := hsAdjoint 𝒩 (maxEntangledState M)
    have hΦ_proj : IsOrthProj (maxEntangledState M) := isOrthProj_maxEntangledState hM
    have hE_psd : E.PosSemidef := hsAdjoint_posSemidef h𝒩.cptp.cp hΦ_proj.posSemidef
    have hE_le_one : E ≤ 1 := by
      rw [Matrix.le_iff, ← hsAdjoint_one h𝒩.cptp.tp, ← map_sub]
      exact hsAdjoint_posSemidef h𝒩.cptp.cp hΦ_proj.one_sub.posSemidef
    have h1subE_mul_ρ : (1 - E) * ρ = 0 := by
      have htr0 : ((1 - E) * ρ).trace = 0 := by
        rw [sub_mul, Matrix.one_mul, trace_sub, hρ.trace_eq_one, trace_hsAdjoint_mul, hdist,
          hΦ_proj.mul_self, (isDensityMatrix_maxEntangledState hM).trace_eq_one, sub_self]
      have h1E_psd : (1 - E).PosSemidef := Matrix.le_iff.mp hE_le_one
      exact (h1E_psd.trace_mul_eq_zero_iff hρ.posSemidef).mp htr0
    have h1subE_mul_P : (1 - E) * P = 0 := by
      ext i j
      have hcol : ∀ v : α × β → ℂ, (1 - E) *ᵥ (P *ᵥ v) = 0 := by
        intro v
        have hmem : P.toEuclideanLin (WithLp.toLp 2 v) ∈ LinearMap.range ρ.toEuclideanLin := by
          have hp := toEuclideanLin_supportProj ρ
          change (supportProj ρ).toEuclideanLin (WithLp.toLp 2 v) ∈ _
          rw [hp]
          exact Submodule.starProjection_apply_mem (LinearMap.range ρ.toEuclideanLin) _
        obtain ⟨u, hu⟩ := hmem
        have hPv : P *ᵥ v = ρ *ᵥ u.ofLp := (congrArg WithLp.ofLp hu).symm
        rw [hPv, mulVec_mulVec, h1subE_mul_ρ, zero_mulVec]
      have h := congrFun (hcol (Pi.single j 1)) i
      rw [mulVec_mulVec] at h
      simpa [Matrix.mulVec_single] using h
    have hEP : E * P = P := by
      have : P - E * P = 0 := by simpa [sub_mul, Matrix.one_mul] using h1subE_mul_P
      exact (sub_eq_zero.mp this).symm
    have hPE_eq : P * E = P := by
      have h := congrArg conjTranspose hEP
      rwa [conjTranspose_mul, hP.isHermitian.eq, hE_psd.isHermitian.eq] at h
    have hPE : P ≤ E := by
      rw [Matrix.le_iff]
      have hdecomp : E - P = (1 - P) * E * (1 - P) := by
        rw [sub_mul, Matrix.one_mul, mul_sub, Matrix.mul_one, sub_mul, Matrix.mul_assoc, hEP,
          hPE_eq, hP.mul_self]
        abel
      rw [hdecomp]
      have h := hE_psd.mul_mul_conjTranspose_same (1 - P)
      rwa [hP.one_sub.isHermitian.eq] at h
    -- Now bound `‖partialTranspose E‖ ≤ 1 / M` using the PPT condition.
    let 𝒩' := (partialTransposeLinearMap (Fin M) (Fin M)).comp
      (𝒩.comp (partialTransposeLinearMap α β))
    have h𝒩'_tp : IsTracePreserving 𝒩' := fun X => by
      simp only [𝒩', LinearMap.comp_apply, partialTransposeLinearMap_apply,
        trace_partialTranspose]
      rw [h𝒩.cptp.tp, trace_partialTranspose]
    have hEpt : partialTranspose E = hsAdjoint 𝒩' (partialTranspose (maxEntangledState M)) := by
      rw [hsAdjoint_partialTranspose_comp, partialTranspose_partialTranspose]
    have hswap := neg_one_le_swapOp_and_le_one M
    let invM : ℝ := (M : ℝ)⁻¹
    have hinvM_nn : 0 ≤ invM := inv_nonneg.mpr hMpos.le
    have hinvM_eq : (invM : ℂ) = (M : ℂ)⁻¹ := by simp [invM]
    have hΦpt_le : partialTranspose (maxEntangledState M) ≤ (invM : ℂ) • 1 := by
      rw [partialTranspose_maxEntangledState hM, Matrix.le_iff, ← hinvM_eq, ← smul_sub]
      exact (Matrix.le_iff.mp hswap.2).smul (Complex.zero_le_real.mpr hinvM_nn)
    have hneg_le_Φpt : -(invM : ℂ) • (1 : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) ≤
        partialTranspose (maxEntangledState M) := by
      rw [partialTranspose_maxEntangledState hM, Matrix.le_iff, neg_smul, sub_neg_eq_add,
        ← hinvM_eq, ← smul_add]
      have h1 : (swapOp M + 1).PosSemidef := by
        simpa [Matrix.le_iff, sub_neg_eq_add] using hswap.1
      exact h1.smul (Complex.zero_le_real.mpr hinvM_nn)
    have hEpt_le : partialTranspose E ≤ (invM : ℂ) • 1 := by
      rw [hEpt, Matrix.le_iff, ← hsAdjoint_one h𝒩'_tp, ← map_smul, ← map_sub]
      exact hsAdjoint_posSemidef h𝒩.ppt (Matrix.le_iff.mp hΦpt_le)
    have hneg_le_Ept : -(invM : ℂ) • (1 : Matrix (α × β) (α × β) ℂ) ≤
        partialTranspose E := by
      rw [hEpt, Matrix.le_iff, ← hsAdjoint_one h𝒩'_tp, neg_smul, ← map_smul, ← map_neg, ← map_sub]
      have hsub : (partialTranspose (maxEntangledState M) -
          -((invM : ℂ) • (1 : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ))).PosSemidef := by
        simpa [Matrix.le_iff, neg_smul] using hneg_le_Φpt
      exact hsAdjoint_posSemidef h𝒩.ppt hsub
    have hnorm : ‖partialTranspose E‖ ≤ invM :=
      (l2_opNorm_le_iff_of_isHermitian (isHermitian_partialTranspose hE_psd.isHermitian)
        hinvM_nn).mpr ⟨hneg_le_Ept, hEpt_le⟩
    have hWle : W₀ P ≤ (M : ℝ)⁻¹ := (W0_le_of_feasible hPE hE_le_one).trans hnorm
    exact (le_inv_comm₀ hMpos hWpos).mpr hWle
  · intro hMle
    have hWle : W₀ P ≤ (M : ℝ)⁻¹ := (le_inv_comm₀ hMpos hWpos).mp hMle
    obtain ⟨E, hPE, hE1, hEnorm⟩ := exists_W0_attained hP
    have hE_psd : E.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (hP.nonneg.trans hPE)
    have h1E_psd : (1 - E).PosSemidef := Matrix.le_iff.mp hE1
    -- `E` fixes `P` on the left (support rigidity): `(1 - E) P = 0`, so `Tr(E ρ) = 1`.
    have hEP : E * P = P := by
      have htr0 : ((1 - E) * P).trace = 0 := by
        have hnn : 0 ≤ ((1 - E) * P).trace.re :=
          re_trace_mul_nonneg_of_posSemidef h1E_psd hP.posSemidef
        have hle : (P * P).trace.re ≤ (E * P).trace.re :=
          re_trace_mul_mono_left hPE hP.posSemidef
        rw [hP.mul_self] at hle
        have hsub : ((1 - E) * P).trace.re = P.trace.re - (E * P).trace.re := by
          rw [sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re]
        have hre0 : ((1 - E) * P).trace.re = 0 := by linarith
        exact Complex.ext hre0 (posSemidef_trace_mul_im_eq_zero h1E_psd hP.posSemidef)
      have h0 : (1 - E) * P = 0 := (h1E_psd.trace_mul_eq_zero_iff hP.posSemidef).mp htr0
      rw [sub_mul, Matrix.one_mul, sub_eq_zero] at h0
      exact h0.symm
    have hTrEρ : (E * ρ).trace = 1 := by
      calc (E * ρ).trace = (E * (P * ρ)).trace := by rw [supportProj_mul_self]
        _ = ((E * P) * ρ).trace := by rw [Matrix.mul_assoc]
        _ = (P * ρ).trace := by rw [hEP]
        _ = ρ.trace := by rw [supportProj_mul_self]
        _ = 1 := hρ.trace_eq_one
    by_cases hM1 : M = 1
    · subst hM1
      let 𝒩 := measurePrepareMap (1 : Matrix (α × β) (α × β) ℂ) (maxEntangledState 1)
      refine ⟨𝒩, ⟨⟨isCompletelyPositive_measurePrepareMap PosSemidef.one
          (isDensityMatrix_maxEntangledState le_rfl).posSemidef, fun X => ?_⟩, ?_⟩, ?_⟩
      · simp [𝒩, measurePrepareMap, trace_smul,
          (isDensityMatrix_maxEntangledState le_rfl).trace_eq_one]
      · have hcomp : (partialTransposeLinearMap (Fin 1) (Fin 1)).comp
            (𝒩.comp (partialTransposeLinearMap α β)) = 𝒩 := by
          apply LinearMap.ext; intro X
          ext ⟨a, b⟩ ⟨c, d⟩
          have hb : b = d := Subsingleton.elim b d
          subst hb
          simp [𝒩, measurePrepareMap, trace_partialTranspose]
        rw [hcomp]
        exact isCompletelyPositive_measurePrepareMap PosSemidef.one
          (isDensityMatrix_maxEntangledState le_rfl).posSemidef
      · simp [𝒩, measurePrepareMap, hρ.trace_eq_one]
    · have hM2 : 2 ≤ M := by omega
      have hM2_pos : (0 : ℝ) < (M : ℝ) ^ 2 - 1 := by
        have : (2 : ℝ) ≤ M := by exact_mod_cast hM2
        nlinarith
      let invM2 : ℝ := ((M : ℝ) ^ 2 - 1)⁻¹
      have hinvM2_nn : 0 ≤ invM2 := inv_nonneg.mpr hM2_pos.le
      let σ_perp : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ :=
        (invM2 : ℂ) • (1 - maxEntangledState M)
      have hσ_psd : σ_perp.PosSemidef :=
        (isOrthProj_maxEntangledState hM).one_sub.posSemidef.smul
          (Complex.zero_le_real.mpr hinvM2_nn)
      have hσ_tr : σ_perp.trace = 1 := by
        simp only [σ_perp, trace_smul, trace_sub, trace_one, Fintype.card_prod, Fintype.card_fin,
          (isDensityMatrix_maxEntangledState hM).trace_eq_one, smul_eq_mul]
        have hcast : ((M * M : ℕ) : ℂ) - 1 = (((M : ℝ) ^ 2 - 1 : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, ← Complex.ofReal_mul, inv_mul_cancel₀ hM2_pos.ne', Complex.ofReal_one]
      let 𝒩 := measurePrepareMap E (maxEntangledState M) + measurePrepareMap (1 - E) σ_perp
      have h𝒩_cp : IsCompletelyPositive 𝒩 :=
        (isCompletelyPositive_measurePrepareMap hE_psd
          (isDensityMatrix_maxEntangledState hM).posSemidef).add
          (isCompletelyPositive_measurePrepareMap h1E_psd hσ_psd)
      have h𝒩_tp : IsTracePreserving 𝒩 := fun X => by
        simp only [𝒩, LinearMap.add_apply, measurePrepareMap, LinearMap.coe_mk, AddHom.coe_mk,
          trace_add, trace_smul, smul_eq_mul,
          (isDensityMatrix_maxEntangledState hM).trace_eq_one, hσ_tr, mul_one]
        rw [sub_mul, Matrix.one_mul, trace_sub]
        ring
      have h𝒩_dist : 𝒩 ρ = maxEntangledState M := by
        simp only [𝒩, LinearMap.add_apply, measurePrepareMap, LinearMap.coe_mk, AddHom.coe_mk,
          hTrEρ, one_smul]
        have h1Eρ : ((1 - E) * ρ).trace = 0 := by
          rw [sub_mul, Matrix.one_mul, trace_sub, hρ.trace_eq_one, hTrEρ, sub_self]
        rw [h1Eρ, zero_smul, add_zero]
      -- Verify `Γ_{B'} ∘ 𝒩 ∘ Γ_B` is a sum of two PSD measure-and-prepare maps.
      let invM : ℝ := (M : ℝ)⁻¹
      have hEpt_bounds := (l2_opNorm_le_iff_of_isHermitian
        (isHermitian_partialTranspose hE_psd.isHermitian) (inv_nonneg.mpr hMpos.le)).mp
        (hEnorm.le.trans hWle)
      let c_plus : ℝ := ((M : ℝ) * (M + 1))⁻¹
      let c_minus : ℝ := ((M : ℝ) * (M - 1))⁻¹
      have hc_plus_nn : 0 ≤ c_plus := by positivity
      have hc_minus_nn : 0 ≤ c_minus := by
        have hMsub : (0 : ℝ) < (M : ℝ) - 1 := by
          have : (2 : ℝ) ≤ M := by exact_mod_cast hM2
          linarith
        exact inv_nonneg.mpr (mul_nonneg hMpos.le hMsub.le)
      let A_plus : Matrix (α × β) (α × β) ℂ :=
        (c_plus : ℂ) • (1 + (M : ℂ) • partialTranspose E)
      let A_minus : Matrix (α × β) (α × β) ℂ :=
        (c_minus : ℂ) • (1 - (M : ℂ) • partialTranspose E)
      have hA_plus_psd : A_plus.PosSemidef := by
        have h1 : (1 + (M : ℂ) • partialTranspose E).PosSemidef := by
          have h := Matrix.le_iff.mp hEpt_bounds.1
          have hsm' : (((M : ℝ) : ℂ) • (partialTranspose E - -(invM : ℂ) • 1)).PosSemidef :=
            h.smul (Complex.zero_le_real.mpr hMpos.le)
          have heq' : ((M : ℝ) : ℂ) • (partialTranspose E - -(invM : ℂ) • 1) =
              1 + (M : ℂ) • partialTranspose E := by
            rw [neg_smul, sub_neg_eq_add, smul_add, smul_smul]
            have hMneC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
            simp [invM, mul_inv_cancel₀ hMneC, add_comm]
          rwa [heq'] at hsm'
        exact h1.smul (Complex.zero_le_real.mpr hc_plus_nn)
      have hA_minus_psd : A_minus.PosSemidef := by
        have h1 : (1 - (M : ℂ) • partialTranspose E).PosSemidef := by
          have h := Matrix.le_iff.mp hEpt_bounds.2
          have hsm' : (((M : ℝ) : ℂ) • ((invM : ℂ) • 1 - partialTranspose E)).PosSemidef :=
            h.smul (Complex.zero_le_real.mpr hMpos.le)
          have heq' : ((M : ℝ) : ℂ) • ((invM : ℂ) • 1 - partialTranspose E) =
              1 - (M : ℂ) • partialTranspose E := by
            rw [smul_sub, smul_smul]
            have hMneC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
            simp [invM, mul_inv_cancel₀ hMneC]
          rwa [heq'] at hsm'
        exact h1.smul (Complex.zero_le_real.mpr hc_minus_nn)
      have hdecomp_ppt :
          (partialTransposeLinearMap (Fin M) (Fin M)).comp
            (𝒩.comp (partialTransposeLinearMap α β)) =
          measurePrepareMap A_plus (symProj M) + measurePrepareMap A_minus (antisymProj M) := by
        apply LinearMap.ext
        intro X
        simp only [LinearMap.comp_apply, partialTransposeLinearMap_apply, 𝒩, LinearMap.add_apply,
          measurePrepareMap, LinearMap.coe_mk, AddHom.coe_mk, partialTranspose_add,
          partialTranspose_smul, σ_perp, partialTranspose_sub, partialTranspose_one,
          partialTranspose_maxEntangledState hM]
        have htrE : (E * partialTranspose X).trace = (partialTranspose E * X).trace := by
          rw [← trace_partialTranspose_mul_partialTranspose E (partialTranspose X),
            partialTranspose_partialTranspose]
        have htr1E : ((1 - E) * partialTranspose X).trace =
            (X.trace - (partialTranspose E * X).trace) := by
          rw [sub_mul, Matrix.one_mul, trace_sub, trace_partialTranspose, htrE]
        have htrAp : (A_plus * X).trace =
            (c_plus : ℂ) * (X.trace + (M : ℂ) * (partialTranspose E * X).trace) := by
          simp only [A_plus, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, trace_smul,
            trace_add, smul_eq_mul]
        have htrAm : (A_minus * X).trace =
            (c_minus : ℂ) * (X.trace - (M : ℂ) * (partialTranspose E * X).trace) := by
          simp only [A_minus, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, trace_smul,
            trace_sub, smul_eq_mul]
        rw [htrE, htr1E, htrAp, htrAm]
        have h1_eq : (1 : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) =
            symProj M + antisymProj M := (symProj_add_antisymProj M).symm
        have hF_eq : swapOp M = symProj M - antisymProj M := (symProj_sub_antisymProj M).symm
        have hMneC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
        have hMp1 : (M : ℂ) + 1 ≠ 0 := by
          have : (0 : ℝ) < (M : ℝ) + 1 := by positivity
          exact_mod_cast this.ne'
        have hMm1 : (M : ℂ) - 1 ≠ 0 := by
          have : (0 : ℝ) < (M : ℝ) - 1 := by
            have : (2 : ℝ) ≤ M := by exact_mod_cast hM2
            linarith
          exact_mod_cast this.ne'
        have hcp_val : (c_plus : ℂ) = ((M : ℂ) * ((M : ℂ) + 1))⁻¹ := by
          simp only [c_plus]; push_cast; rfl
        have hcm_val : (c_minus : ℂ) = ((M : ℂ) * ((M : ℂ) - 1))⁻¹ := by
          simp only [c_minus]; push_cast; rfl
        have hM2_val : (invM2 : ℂ) = (((M : ℂ) + 1) * ((M : ℂ) - 1))⁻¹ := by
          simp only [invM2]; push_cast; congr 1; ring
        rw [hcp_val, hcm_val, hM2_val]
        conv_lhs => rw [h1_eq, hF_eq]
        ext p q
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [hMneC, hMp1, hMm1]
        ring
      have h𝒩_ppt : IsCompletelyPositive
          ((partialTransposeLinearMap (Fin M) (Fin M)).comp
            (𝒩.comp (partialTransposeLinearMap α β))) := by
        rw [hdecomp_ppt]
        exact (isCompletelyPositive_measurePrepareMap hA_plus_psd
          (isOrthProj_symProj M).posSemidef).add
          (isCompletelyPositive_measurePrepareMap hA_minus_psd
            (isOrthProj_antisymProj M).posSemidef)
      exact ⟨𝒩, ⟨⟨h𝒩_cp, h𝒩_tp⟩, h𝒩_ppt⟩, h𝒩_dist⟩

/-- Operational one-shot exact PPT distillable entanglement equals
`\log_2 \lfloor W_0(P)^{-1} \rfloor` (`main.tex` lines 401–403). -/
theorem oneShotDistillableOperational_eq_logb_floor {ρ : Matrix (α × β) (α × β) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    oneShotDistillableOperational ρ =
      Real.logb 2 (Nat.floor (W₀ (supportProj ρ))⁻¹ : ℝ) := by
  let P := supportProj ρ
  have hP : IsOrthProj P := isOrthProj_supportProj ρ
  have hPne : P ≠ 0 := supportProj_ne_zero_of_isDensityMatrix hρ
  have hWpos : 0 < W₀ P := W0_pos hP hPne
  have hWle : W₀ P ≤ 1 := W0_le_one hP
  have hinv_ge : (1 : ℝ) ≤ (W₀ P)⁻¹ := one_le_inv₀ hWpos |>.mpr hWle
  let M₀ : ℕ := Nat.floor (W₀ P)⁻¹
  have hM₀_ge : 1 ≤ M₀ := Nat.le_floor (by simpa using hinv_ge)
  have hM₀_le : (M₀ : ℝ) ≤ (W₀ P)⁻¹ := Nat.floor_le (by positivity)
  have hM₀_pos : (0 : ℝ) < M₀ := by exact_mod_cast hM₀_ge
  have hM₀_mem : Real.logb 2 (M₀ : ℝ) ∈
      { r : ℝ | ∃ M : ℕ, 1 ≤ M ∧
        (∃ 𝒩 : Matrix (α × β) (α × β) ℂ →ₗ[ℂ] Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ,
          IsPPTOperation 𝒩 ∧ 𝒩 ρ = maxEntangledState M) ∧
        r = Real.logb 2 (M : ℝ) } :=
    ⟨M₀, hM₀_ge, (exists_pptOperation_iff_le_inv_W0 hρ hM₀_ge).mpr hM₀_le, rfl⟩
  unfold oneShotDistillableOperational
  apply le_antisymm
  · refine csSup_le ⟨_, hM₀_mem⟩ ?_
    rintro r ⟨M, hM1, hEx, rfl⟩
    have hMle : (M : ℝ) ≤ (W₀ P)⁻¹ := (exists_pptOperation_iff_le_inv_W0 hρ hM1).mp hEx
    have hM_le_M₀ : M ≤ M₀ := Nat.le_floor hMle
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
    exact Real.logb_le_logb_of_le one_lt_two hMpos (by exact_mod_cast hM_le_M₀)
  · refine le_csSup ?_ hM₀_mem
    refine ⟨Real.logb 2 (M₀ : ℝ), ?_⟩
    rintro r ⟨M, hM1, hEx, rfl⟩
    have hMle : (M : ℝ) ≤ (W₀ P)⁻¹ := (exists_pptOperation_iff_le_inv_W0 hρ hM1).mp hEx
    have hM_le_M₀ : M ≤ M₀ := Nat.le_floor hMle
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
    exact Real.logb_le_logb_of_le one_lt_two hMpos (by exact_mod_cast hM_le_M₀)

/-- Comparison between integer-output and continuous one-shot exact distillation rates
(`main.tex` line 413):
`E_{0,\mathrm{PPT}}^{(1)}(\rho) - 1 ≤ \widehat{E}_{0,\mathrm{PPT}}^{(1)}(\rho)` and
`\widehat{E}_{0,\mathrm{PPT}}^{(1)}(\rho) ≤ E_{0,\mathrm{PPT}}^{(1)}(\rho)`. -/
theorem oneShotDistillable_sub_one_le_and_le {ρ : Matrix (α × β) (α × β) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    oneShotDistillable ρ - 1 ≤ oneShotDistillableOperational ρ ∧
      oneShotDistillableOperational ρ ≤ oneShotDistillable ρ := by
  rw [oneShotDistillableOperational_eq_logb_floor hρ]
  unfold oneShotDistillable
  let P := supportProj ρ
  have hP : IsOrthProj P := isOrthProj_supportProj ρ
  have hPne : P ≠ 0 := supportProj_ne_zero_of_isDensityMatrix hρ
  have hWpos : 0 < W₀ P := W0_pos hP hPne
  have hWle : W₀ P ≤ 1 := W0_le_one hP
  let x : ℝ := (W₀ P)⁻¹
  have hx1 : 1 ≤ x := (one_le_inv₀ hWpos).mpr hWle
  have hxpos : 0 < x := by linarith
  have hfloor_ge : 1 ≤ Nat.floor x := Nat.le_floor (by simpa using hx1)
  have hfloor_pos : (0 : ℝ) < (Nat.floor x : ℝ) := by exact_mod_cast hfloor_ge
  have hlogx : -Real.logb 2 (W₀ P) = Real.logb 2 x := by
    simp [x, Real.logb_inv]
  rw [hlogx]
  constructor
  · have hhalf : x / 2 ≤ (Nat.floor x : ℝ) := by
      by_cases hx2 : x < 2
      · have h1 : (1 : ℝ) ≤ (Nat.floor x : ℝ) := by exact_mod_cast hfloor_ge
        linarith
      · push Not at hx2
        have hsub : x - 1 < (Nat.floor x : ℝ) := Nat.sub_one_lt_floor x
        linarith
    have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity : 0 < x / 2) hhalf
    rw [Real.logb_div hxpos.ne' two_ne_zero, Real.logb_self_eq_one one_lt_two] at hlog
    exact hlog
  · exact Real.logb_le_logb_of_le one_lt_two hfloor_pos (Nat.floor_le hxpos.le)

end Distillation

/-! ### Rains set and min-Rains relative entropy -/

section RainsDefs

/-- The Rains set `\mathsf{PPT}'(A:B) := \{ \sigma \ge 0 : \|\sigma^\Gamma\|_1 \le 1 \}`
(`main.tex` Eq. (2.6)). -/
def rainsSet (α β : Type*) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] :
    Set (Matrix (α × β) (α × β) ℂ) :=
  { σ | σ.PosSemidef ∧ (partialTranspose σ).traceNorm ≤ 1 }

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Order-zero (support) quantum divergence `D_0(\rho \| \sigma) := -\log_2 \mathrm{Tr}(P\sigma)`,
taking value `⊤` when `\mathrm{Tr}(P\sigma) \le 0` (`main.tex` Eq. (2.7)). -/
noncomputable def divZero (ρ σ : Matrix (α × β) (α × β) ℂ) : WithTop ℝ :=
  @ite _ (0 < (supportProj ρ * σ).trace.re) (Classical.propDecidable _)
    ((-Real.logb 2 (supportProj ρ * σ).trace.re : ℝ) : WithTop ℝ)
    ⊤

/-- Primal min-Rains support program
`M(P) := \max \{ \mathrm{Tr}(PV) : V \ge 0,\ \|V^\Gamma\|_1 \le 1 \}` (`main.tex` Eq. (2.9)). -/
noncomputable def minRainsVal (P : Matrix (α × β) (α × β) ℂ) : ℝ :=
  sSup { r : ℝ | ∃ V ∈ rainsSet α β, (P * V).trace.re = r }

/-- Dual min-Rains support program
`\min \{ \|R^\Gamma\|_\infty : R \ge P \}` (`main.tex` Eq. (2.10)). -/
noncomputable def minRainsDualVal (P : Matrix (α × β) (α × β) ℂ) : ℝ :=
  sInf { r : ℝ | ∃ R : Matrix (α × β) (α × β) ℂ, P ≤ R ∧ ‖partialTranspose R‖ = r }

/-- The min-Rains relative entropy `R_{\min}(\rho) := -\log_2 M(P)` (`main.tex` Eqs. (2.7)–(2.8)).
Proven equal to `\min_{\sigma \in \mathsf{PPT}'} D_0(\rho \| \sigma)` in `RainsDuality.lean`. -/
@[expose] noncomputable def minRainsRelativeEntropy (ρ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  -Real.logb 2 (minRainsVal (supportProj ρ))

/-- Membership characterization for the Rains set `PPT'`. -/
theorem mem_rainsSet_iff {σ : Matrix (α × β) (α × β) ℂ} :
    σ ∈ rainsSet α β ↔ σ.PosSemidef ∧ (partialTranspose σ).traceNorm ≤ 1 :=
  Iff.rfl

/-- The zero operator belongs to `rainsSet`. -/
theorem zero_mem_rainsSet : (0 : Matrix (α × β) (α × β) ℂ) ∈ rainsSet α β :=
  ⟨PosSemidef.zero, by simp⟩

/-- Order-zero divergence evaluates to `-log₂ Tr(P σ)` whenever `0 < Re Tr(P σ)`. -/
theorem divZero_of_pos {ρ σ : Matrix (α × β) (α × β) ℂ}
    (h : 0 < (supportProj ρ * σ).trace.re) :
    divZero ρ σ = ((-Real.logb 2 (supportProj ρ * σ).trace.re : ℝ) : WithTop ℝ) := by
  unfold divZero
  exact ite_eq_left h

/-- Order-zero divergence equals `⊤` whenever `¬ (0 < Re Tr(P σ))`. -/
theorem divZero_of_not_pos {ρ σ : Matrix (α × β) (α × β) ℂ}
    (h : ¬ 0 < (supportProj ρ * σ).trace.re) :
    divZero ρ σ = ⊤ := by
  unfold divZero
  exact ite_eq_right h

/-- Weak duality for the min-Rains support program: for every `R ≥ P` and every `V ∈ rainsSet`,
`Tr(P V) ≤ ‖R^Γ‖_∞`. -/
theorem re_trace_mul_le_norm_partialTranspose_of_le {P R V : Matrix (α × β) (α × β) ℂ}
    (hPR : P ≤ R) (hV : V ∈ rainsSet α β) :
    (P * V).trace.re ≤ ‖partialTranspose R‖ := by
  have h1 : (P * V).trace.re ≤ (R * V).trace.re := re_trace_mul_mono_left hPR hV.1
  have h2 : (R * V).trace.re ≤ ‖(R * V).trace‖ := Complex.re_le_norm _
  have h3 : (R * V).trace = (partialTranspose R * partialTranspose V).trace :=
    (trace_partialTranspose_mul_partialTranspose R V).symm
  have h4 := norm_trace_mul_le_l2_opNorm_mul_traceNorm (partialTranspose R) (partialTranspose V)
  calc (P * V).trace.re ≤ (R * V).trace.re := h1
    _ ≤ ‖(R * V).trace‖ := h2
    _ = ‖(partialTranspose R * partialTranspose V).trace‖ := by rw [h3]
    _ ≤ ‖partialTranspose R‖ * (partialTranspose V).traceNorm := h4
    _ ≤ ‖partialTranspose R‖ * 1 :=
        mul_le_mul_of_nonneg_left hV.2 (norm_nonneg _)
    _ = ‖partialTranspose R‖ := mul_one _

/-- Any primal-feasible `V ∈ rainsSet` bounds `minRainsVal P` from below. -/
theorem le_minRainsVal_of_mem_rainsSet {P V : Matrix (α × β) (α × β) ℂ}
    (hV : V ∈ rainsSet α β) : (P * V).trace.re ≤ minRainsVal P := by
  unfold minRainsVal
  refine le_csSup ?_ ⟨V, hV, rfl⟩
  refine ⟨‖partialTranspose P‖, ?_⟩
  rintro r ⟨W, hW, rfl⟩
  exact re_trace_mul_le_norm_partialTranspose_of_le le_rfl hW

/-- `minRainsVal P` is always nonnegative. -/
theorem minRainsVal_nonneg (P : Matrix (α × β) (α × β) ℂ) : 0 ≤ minRainsVal P := by
  have h := le_minRainsVal_of_mem_rainsSet (P := P) zero_mem_rainsSet
  simpa using h

/-- Upper-bound characterization of `minRainsVal P` over all primal-feasible `V ∈ rainsSet`. -/
theorem minRainsVal_le_of_forall {P : Matrix (α × β) (α × β) ℂ} {c : ℝ}
    (h : ∀ V ∈ rainsSet α β, (P * V).trace.re ≤ c) : minRainsVal P ≤ c := by
  unfold minRainsVal
  refine csSup_le ⟨0, 0, zero_mem_rainsSet, by simp⟩ ?_
  rintro r ⟨V, hV, rfl⟩
  exact h V hV

/-- Strictly below `minRainsVal P`, there is a primal-feasible `V ∈ rainsSet` exceeding `t`. -/
theorem exists_mem_rainsSet_gt {P : Matrix (α × β) (α × β) ℂ} {t : ℝ}
    (ht : t < minRainsVal P) : ∃ V ∈ rainsSet α β, t < (P * V).trace.re := by
  unfold minRainsVal at ht
  have hne : { r : ℝ | ∃ V ∈ rainsSet α β, (P * V).trace.re = r }.Nonempty :=
    ⟨0, 0, zero_mem_rainsSet, by simp⟩
  obtain ⟨r, ⟨V, hV, rfl⟩, htr⟩ := exists_lt_of_lt_csSup hne ht
  exact ⟨V, hV, htr⟩

/-- Weak duality upper bound: any dual-feasible `R ≥ P` satisfies `minRainsVal P ≤ ‖R^Γ‖_∞`. -/
theorem minRainsVal_le_of_le {P R : Matrix (α × β) (α × β) ℂ} (hPR : P ≤ R) :
    minRainsVal P ≤ ‖partialTranspose R‖ :=
  minRainsVal_le_of_forall fun _ hV => re_trace_mul_le_norm_partialTranspose_of_le hPR hV

/-- Any dual-feasible `R ≥ P` bounds `minRainsDualVal P` from above. -/
theorem minRainsDualVal_le_of_le {P R : Matrix (α × β) (α × β) ℂ} (hPR : P ≤ R) :
    minRainsDualVal P ≤ ‖partialTranspose R‖ := by
  unfold minRainsDualVal
  refine csInf_le ⟨0, ?_⟩ ⟨R, hPR, rfl⟩
  rintro r ⟨R', _, rfl⟩
  exact norm_nonneg _

/-- Lower-bound characterization of `minRainsDualVal P` over all dual-feasible `R ≥ P`. -/
theorem le_minRainsDualVal_of_forall {P : Matrix (α × β) (α × β) ℂ} {c : ℝ}
    (h : ∀ R : Matrix (α × β) (α × β) ℂ, P ≤ R → c ≤ ‖partialTranspose R‖) :
    c ≤ minRainsDualVal P := by
  unfold minRainsDualVal
  refine le_csInf ⟨‖partialTranspose P‖, P, le_rfl, rfl⟩ ?_
  rintro r ⟨R, hPR, rfl⟩
  exact h R hPR

/-- Strictly above `minRainsDualVal P`, there is a dual-feasible `R ≥ P` with `‖R^Γ‖_∞ < t`. -/
theorem exists_le_norm_partialTranspose_lt {P : Matrix (α × β) (α × β) ℂ} {t : ℝ}
    (ht : minRainsDualVal P < t) :
    ∃ R : Matrix (α × β) (α × β) ℂ, P ≤ R ∧ ‖partialTranspose R‖ < t := by
  unfold minRainsDualVal at ht
  have hne :
      { r : ℝ | ∃ R : Matrix (α × β) (α × β) ℂ, P ≤ R ∧ ‖partialTranspose R‖ = r }.Nonempty :=
    ⟨‖partialTranspose P‖, P, le_rfl, rfl⟩
  obtain ⟨r, ⟨R, hPR, rfl⟩, hrt⟩ := exists_lt_of_csInf_lt hne ht
  exact ⟨R, hPR, hrt⟩

/-- Weak duality: `minRainsVal P ≤ minRainsDualVal P`. -/
theorem minRainsVal_le_minRainsDualVal (P : Matrix (α × β) (α × β) ℂ) :
    minRainsVal P ≤ minRainsDualVal P :=
  le_minRainsDualVal_of_forall fun _ hPR => minRainsVal_le_of_le hPR

/-- `minRainsVal P ≤ W₀ P` (`main.tex` line 455). -/
theorem minRainsVal_le_W0 {P : Matrix (α × β) (α × β) ℂ} (hP : IsOrthProj P) :
    minRainsVal P ≤ W₀ P := by
  obtain ⟨E, hPE, _, hW⟩ := exists_W0_attained hP
  exact hW ▸ minRainsVal_le_of_le hPE

/-- For any nonzero orthogonal projection `P`, `0 < minRainsVal P`. -/
theorem minRainsVal_pos {P : Matrix (α × β) (α × β) ℂ} (hP : IsOrthProj P) (hne : P ≠ 0) :
    0 < minRainsVal P := by
  have hnonempty : Nonempty (α × β) := by
    by_contra hempty
    have : IsEmpty (α × β) := not_nonempty_iff.mp hempty
    exact hne (Subsingleton.elim P 0)
  have hcard_pos : (0 : ℝ) < Fintype.card (α × β) := by exact_mod_cast Fintype.card_pos
  let invD : ℝ := (Fintype.card (α × β) : ℝ)⁻¹
  have hinvD_nn : 0 ≤ invD := inv_nonneg.mpr hcard_pos.le
  let V : Matrix (α × β) (α × β) ℂ := (invD : ℂ) • 1
  have hV_mem : V ∈ rainsSet α β := by
    refine ⟨PosSemidef.one.smul (Complex.zero_le_real.mpr hinvD_nn), ?_⟩
    rw [partialTranspose_smul, partialTranspose_one, traceNorm_smul,
      Complex.norm_real, Real.norm_of_nonneg hinvD_nn]
    have h1n : (1 : Matrix (α × β) (α × β) ℂ).traceNorm = (Fintype.card (α × β) : ℝ) := by
      have hdiag : (1 : Matrix (α × β) (α × β) ℂ) = diagonal (fun _ => (1 : ℂ)) :=
        Matrix.diagonal_one.symm
      rw [hdiag, traceNorm_diagonal]
      simp
    rw [h1n]
    exact (inv_mul_cancel₀ hcard_pos.ne').le
  have hle := le_minRainsVal_of_mem_rainsSet (P := P) hV_mem
  have hval : (P * V).trace.re = invD * P.trace.re := by
    simp only [V, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hval] at hle
  exact lt_of_lt_of_le (mul_pos (inv_pos.mpr hcard_pos) (hP.trace_re_pos_of_ne_zero hne)) hle

/-- Dual feasibility immediately gives `-log₂ ‖R^Γ‖_∞ ≤ R_min(ρ)` (used in Corollary 2.3 and
Theorem 3.1). -/
theorem neg_logb_le_minRainsRelativeEntropy_of_le {ρ R : Matrix (α × β) (α × β) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hPR : supportProj ρ ≤ R) :
    -Real.logb 2 ‖partialTranspose R‖ ≤ minRainsRelativeEntropy ρ := by
  unfold minRainsRelativeEntropy
  have hpos : 0 < minRainsVal (supportProj ρ) :=
    minRainsVal_pos (isOrthProj_supportProj ρ) (supportProj_ne_zero_of_isDensityMatrix hρ)
  have hle : minRainsVal (supportProj ρ) ≤ ‖partialTranspose R‖ := minRainsVal_le_of_le hPR
  linarith [Real.logb_le_logb_of_le one_lt_two hpos hle]

end RainsDefs

end Papers.arxiv_2608_12135
