module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bachmayr, Sebastian Krämer, Max
   Pfeffer, "Low-rank eigenvalue solvers for block-sparse matrix product states",
   arXiv:2604.16118v1, https://arxiv.org/abs/2604.16118. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Truncation
public import Papers.arxiv_2604_16118.SecondQuantization

/-!
# Matrix Product Operator Representations and Fermionic Rank Bounds

Formalization of matrix product operator (MPO) representations on the `K`-orbital fermionic Fock
space `(ℝ^2)^{⊗ K}` via the canonical `TensorTrain K 4` carrier, the multiplicative rank-growth
bound for MPO action on matrix product states (MPS), and the general and banded rank bounds for
second-quantized one- and two-particle operators from `arXiv:2604.16118v1` under standard Lean
axioms.

## Main declarations

- `pairToFin4`, `matrixToMpoTensor`, `mpoRankVec`, `maxMpoRank`, `HasMpoRep`,
  `hasMpoRep_iff_maxMpoRank_le`.
- `ttRankVec_mulVec_le`, `maxTTRank_mulVec_le`.
- `mpoRankVec_kronProdMatrix_le_one`, `maxMpoRank_kronProdMatrix_le_one`,
  `mpoRankVec_add_le`, `mpoRankVec_smul_le`, `mpoRankVec_sum_le`,
  `maxMpoRank_add_le`, `maxMpoRank_smul_le`, `maxMpoRank_sum_le`.
- `maxMpoRank_oneParticleOp_le`, `oneParticleOp_hasMpoRep`,
  `maxMpoRank_twoParticleOp_le`, `maxMpoRank_twoParticleOp_le_real`, `twoParticleOp_hasMpoRep`.
- `maxMpoRank_oneParticleOp_banded_le`, `oneParticleOp_banded_hasMpoRep`,
  `maxMpoRank_twoParticleOp_banded_le`, `twoParticleOp_banded_hasMpoRep`.
- `twoParticleOp_eq_zero_of_band_zero`, `maxMpoRank_twoParticleOp_band_zero`,
  `erratum_thm_opranks_d_tilde_zero`.

## Source correspondence

Corresponds to `BKPsqpinvit.tex` (`arXiv:2604.16118v1`):
- Section 2.4 (`L718–727`): `pairToFin4`, `matrixToMpoTensor`, `mpoRankVec`, `maxMpoRank`,
  `HasMpoRep`, `hasMpoRep_iff_maxMpoRank_le`, `ttRankVec_mulVec_le`, `maxTTRank_mulVec_le`.
- Theorem `thm:opranks`(i) (`L728–731`): `maxMpoRank_oneParticleOp_le`, `oneParticleOp_hasMpoRep`,
  `maxMpoRank_twoParticleOp_le`, `maxMpoRank_twoParticleOp_le_real`, `twoParticleOp_hasMpoRep`.
- Theorem `thm:opranks`(ii) (`L732–736`): `maxMpoRank_oneParticleOp_banded_le`,
  `oneParticleOp_banded_hasMpoRep`, `maxMpoRank_twoParticleOp_banded_le`,
  `twoParticleOp_banded_hasMpoRep`.

## Formalization Notes

In `thm:opranks`(ii) (`BKPsqpinvit.tex`, L733–735), allowing `d̃ = 0` yields the negative even
formula value `d̃^2 + 3 d̃ - 2 = -2 < 0`, whereas `twoParticleOp v = 0` has MPO rank `0`
(`twoParticleOp_eq_zero_of_band_zero`, `erratum_thm_opranks_d_tilde_zero`). The bound holds for
all `d̃ ≥ 1`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2604_16118

/-! ### 1. MPO Carrier, Equivalence with TT Ranks, and Action on MPS -/

section MpoCarrier

/-- Canonical equivalence encoding a single-site operator index pair `(a, b) : Fin 2 × Fin 2` as
an element of `Fin 4`. -/
def pairToFin4 : Fin 2 × Fin 2 ≃ Fin 4 where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun c := (⟨c.1 / 2, by omega⟩, ⟨c.1 % 2, by omega⟩)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv c := by ext; dsimp; omega

/-- Definitional expansion of `pairToFin4`. -/
theorem pairToFin4_def : pairToFin4 =
    { toFun := fun p ↦ ⟨2 * p.1.1 + p.2.1, by omega⟩
      invFun := fun c ↦ (⟨c.1 / 2, by omega⟩, ⟨c.1 % 2, by omega⟩)
      left_inv := fun p ↦ by ext <;> dsimp <;> omega
      right_inv := fun c ↦ by ext; dsimp; omega } := by rfl

@[simp] theorem pairToFin4_apply (p : Fin 2 × Fin 2) :
    pairToFin4 p = ⟨2 * p.1.1 + p.2.1, by omega⟩ := by rfl

@[simp] theorem pairToFin4_symm_apply (c : Fin 4) :
    pairToFin4.symm c = (⟨c.1 / 2, by omega⟩, ⟨c.1 % 2, by omega⟩) := by rfl

/-- Reshaping of a Fock-space operator `M` on `(ℝ^2)^{⊗ K}` as a mode-size-`4` order-`K` tensor. -/
def matrixToMpoTensor {K : ℕ} (M : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ) :
    (Fin K → Fin 4) → ℝ :=
  fun γ ↦ M (fun k ↦ (pairToFin4.symm (γ k)).1) (fun k ↦ (pairToFin4.symm (γ k)).2)

/-- Definitional expansion of `matrixToMpoTensor`. -/
theorem matrixToMpoTensor_def {K : ℕ} (M : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ) :
    matrixToMpoTensor M =
      fun γ ↦ M (fun k ↦ (pairToFin4.symm (γ k)).1) (fun k ↦ (pairToFin4.symm (γ k)).2) := by
  rfl

@[simp] theorem matrixToMpoTensor_apply {K : ℕ}
    (M : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ) (γ : Fin K → Fin 4) :
    matrixToMpoTensor M γ =
      M (fun k ↦ (pairToFin4.symm (γ k)).1) (fun k ↦ (pairToFin4.symm (γ k)).2) := by rfl

@[simp] theorem matrixToMpoTensor_zero {K : ℕ} :
    matrixToMpoTensor (0 : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ) = 0 := by rfl

@[simp] theorem matrixToMpoTensor_add {K : ℕ} (M N : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ) :
    matrixToMpoTensor (M + N) = matrixToMpoTensor M + matrixToMpoTensor N := by rfl

@[simp] theorem matrixToMpoTensor_smul {K : ℕ} (c : ℝ)
    (M : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ) :
    matrixToMpoTensor (c • M) = c • matrixToMpoTensor M := by rfl

@[simp] theorem matrixToMpoTensor_sum {K : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ) :
    matrixToMpoTensor (∑ i ∈ s, f i) = ∑ i ∈ s, matrixToMpoTensor (f i) := by
  funext γ; simp only [matrixToMpoTensor_apply, Matrix.sum_apply, Finset.sum_apply]

/-- Interior MPO unfolding rank vector of a Fock-space operator `M`. -/
noncomputable def mpoRankVec {K : ℕ} (M : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ) :
    Fin (K - 1) → ℕ := TensorTrain.ttRankVec (matrixToMpoTensor M)

/-- Definitional expansion of `mpoRankVec`. -/
theorem mpoRankVec_def {K : ℕ} (M : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ) :
    mpoRankVec M = TensorTrain.ttRankVec (matrixToMpoTensor M) := by rfl

@[simp] theorem mpoRankVec_apply {K : ℕ} (M : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ)
    (k : Fin (K - 1)) : mpoRankVec M k = TensorTrain.ttRankVec (matrixToMpoTensor M) k := by rfl

@[simp] theorem mpoRankVec_zero {K : ℕ} :
    mpoRankVec (0 : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ) = 0 := by
  rw [mpoRankVec_def, matrixToMpoTensor_zero, TensorTrain.ttRankVec_zero]

/-- Maximum interior MPO unfolding rank of a Fock-space operator `M`. -/
noncomputable def maxMpoRank {K : ℕ} (M : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ) : ℕ :=
  TensorTrain.maxTTRank (matrixToMpoTensor M)

/-- Definitional expansion of `maxMpoRank`. -/
theorem maxMpoRank_def {K : ℕ} (M : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ) :
    maxMpoRank M = TensorTrain.maxTTRank (matrixToMpoTensor M) := by rfl

/-- Each interior MPO rank is bounded by `maxMpoRank M`. -/
theorem mpoRankVec_le_maxMpoRank {K : ℕ} (M : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ)
    (k : Fin (K - 1)) : mpoRankVec M k ≤ maxMpoRank M :=
  TensorTrain.ttRankVec_le_maxTTRank (matrixToMpoTensor M) k

@[simp] theorem maxMpoRank_le_iff {K : ℕ} {M : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ}
    {R : ℕ} : maxMpoRank M ≤ R ↔ ∀ k : Fin (K - 1), mpoRankVec M k ≤ R :=
  TensorTrain.maxTTRank_le_iff

@[simp] theorem maxMpoRank_zero {K : ℕ} :
    maxMpoRank (0 : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ) = 0 := by
  rw [maxMpoRank_def, matrixToMpoTensor_zero, TensorTrain.maxTTRank_zero]

/-- Existence of a `TensorTrain K 4` MPO representation of `M` with interior bond dimensions
bounded by `R`. -/
def HasMpoRep {K : ℕ} (M : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ) (R : ℕ) : Prop :=
  ∃ T : TensorTrain K 4,
    (∀ k : Fin (K - 1), T.rank ⟨k.1 + 1, by omega⟩ ≤ R) ∧ T.eval = matrixToMpoTensor M

/-- Definitional expansion of `HasMpoRep`. -/
theorem hasMpoRep_def {K : ℕ} (M : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ) (R : ℕ) :
    HasMpoRep M R ↔ ∃ T : TensorTrain K 4,
      (∀ k : Fin (K - 1), T.rank ⟨k.1 + 1, by omega⟩ ≤ R) ∧ T.eval = matrixToMpoTensor M := by rfl

@[simp] theorem hasMpoRep_iff {K : ℕ} {M : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ} {R : ℕ} :
    HasMpoRep M R ↔ ∃ T : TensorTrain K 4,
      (∀ k : Fin (K - 1), T.rank ⟨k.1 + 1, by omega⟩ ≤ R) ∧ T.eval = matrixToMpoTensor M := by rfl

/-- For `K ≥ 1`, `M` admits an MPO representation of bond dimension at most `R` if and only if
`maxMpoRank M ≤ R`. -/
theorem hasMpoRep_iff_maxMpoRank_le {K : ℕ} (hK : 1 ≤ K)
    (M : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ) (R : ℕ) :
    HasMpoRep M R ↔ maxMpoRank M ≤ R := by
  constructor
  · rintro ⟨T, hR, hT⟩; rw [maxMpoRank_le_iff]; intro k
    rw [mpoRankVec_apply, ← hT]; exact (TensorTrain.ttRankVec_eval_le T k).trans (hR k)
  · intro hmax
    obtain ⟨T, _, hr, hT⟩ :=
      TensorTrain.exists_leftOrthogonal_eval_eq_and_rank_eq hK (matrixToMpoTensor M)
    refine ⟨T, fun k ↦ ?_, hT⟩; rw [hr k]; exact (mpoRankVec_le_maxMpoRank M k).trans hmax

/-- Subadditivity of `mpoRankVec` under matrix addition. -/
theorem mpoRankVec_add_le {K : ℕ} (M N : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ)
    (k : Fin (K - 1)) : mpoRankVec (M + N) k ≤ mpoRankVec M k + mpoRankVec N k := by
  rw [mpoRankVec_apply, matrixToMpoTensor_add]
  exact TensorTrain.ttRankVec_add_le (matrixToMpoTensor M) (matrixToMpoTensor N) k

/-- Scalar multiplication does not increase `mpoRankVec`. -/
theorem mpoRankVec_smul_le {K : ℕ} (c : ℝ) (M : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ)
    (k : Fin (K - 1)) : mpoRankVec (c • M) k ≤ mpoRankVec M k := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [mpoRankVec_apply, matrixToMpoTensor_smul,
      TensorTrain.ttRankVec_smul_of_ne_zero hc (matrixToMpoTensor M)]
    exact le_rfl

/-- Subadditivity of `mpoRankVec` over finite sums of matrices. -/
theorem mpoRankVec_sum_le {K : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ) (k : Fin (K - 1)) :
    mpoRankVec (∑ i ∈ s, f i) k ≤ ∑ i ∈ s, mpoRankVec (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (mpoRankVec_add_le _ _ k).trans (Nat.add_le_add_left ih _)

/-- Subadditivity of `maxMpoRank` under matrix addition. -/
theorem maxMpoRank_add_le {K : ℕ} (M N : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ) :
    maxMpoRank (M + N) ≤ maxMpoRank M + maxMpoRank N := by
  rw [maxMpoRank_le_iff]; intro k
  exact (mpoRankVec_add_le M N k).trans
    (Nat.add_le_add (mpoRankVec_le_maxMpoRank M k) (mpoRankVec_le_maxMpoRank N k))

/-- Scalar multiplication does not increase `maxMpoRank`. -/
theorem maxMpoRank_smul_le {K : ℕ} (c : ℝ) (M : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ) :
    maxMpoRank (c • M) ≤ maxMpoRank M := by
  rw [maxMpoRank_le_iff]; intro k
  exact (mpoRankVec_smul_le c M k).trans (mpoRankVec_le_maxMpoRank M k)

/-- Subadditivity of `maxMpoRank` over finite sums of matrices. -/
theorem maxMpoRank_sum_le {K : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ) :
    maxMpoRank (∑ i ∈ s, f i) ≤ ∑ i ∈ s, maxMpoRank (f i) := by
  rw [maxMpoRank_le_iff]; intro k
  exact (mpoRankVec_sum_le s f k).trans
    (Finset.sum_le_sum fun i _ ↦ mpoRankVec_le_maxMpoRank (f i) k)

private lemma rank_sum_vecMulVec_le {α β ι : Type*} [Fintype β]
    (s : Finset ι) (f : ι → α → ℝ) (g : ι → β → ℝ) :
    (∑ t ∈ s, Matrix.vecMulVec (f t) (g t)).rank ≤ s.card := by
  let P : Matrix α s ℝ := Matrix.of fun a t ↦ f t.1 a
  let Q : Matrix s β ℝ := Matrix.of fun t b ↦ g t.1 b
  have hmul : ∑ t ∈ s, Matrix.vecMulVec (f t) (g t) = P * Q := by
    ext a b; rw [Matrix.sum_apply, Matrix.mul_apply, ← Finset.sum_coe_sort s]; rfl
  rw [hmul]
  exact (Matrix.rank_mul_le_left P Q).trans
    ((Matrix.rank_le_card_width P).trans_eq (Fintype.card_coe s))

private lemma exists_rank_factorization {α β : Type*} [Fintype β] (A : Matrix α β ℝ) :
    ∃ (P : Matrix α (Fin A.rank) ℝ) (Q : Matrix (Fin A.rank) β ℝ), A = P * Q := by
  classical
  let R := LinearMap.range A.mulVecLin
  let b : Module.Basis (Fin A.rank) ℝ R := Module.finBasisOfFinrankEq ℝ R rfl
  have hcol : ∀ j : β, (fun i ↦ A i j) ∈ R := fun j ↦ ⟨Pi.single j 1, funext fun i ↦ by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
  refine ⟨Matrix.of fun i t ↦ (b t).1 i, Matrix.of fun t j ↦ b.repr ⟨fun i ↦ A i j, hcol j⟩ t,
    ?_⟩
  ext i j; rw [Matrix.mul_apply]
  have heval := congrArg (fun v : R ↦ v.1 i) (b.sum_repr ⟨fun i ↦ A i j, hcol j⟩)
  simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul,
    Pi.smul_apply, smul_eq_mul] at heval
  rw [← heval]; refine Finset.sum_congr rfl fun t _ ↦ ?_; simp only [Matrix.of_apply, mul_comm]

/-- Tensor product of a left operator on the first `m` orbitals and a right operator on the
remaining `K - m` orbitals. -/
private def splitKron {K m : ℕ} (hm : m ≤ K)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℝ)
    (R : Matrix (Fin (K - m) → Fin 2) (Fin (K - m) → Fin 2) ℝ) :
    Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ :=
  Matrix.of fun α β ↦
    L (TensorTrain.finSplitEquiv K m hm α).1 (TensorTrain.finSplitEquiv K m hm β).1 *
    R (TensorTrain.finSplitEquiv K m hm α).2 (TensorTrain.finSplitEquiv K m hm β).2

private lemma splitKron_apply {K m : ℕ} (hm : m ≤ K)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℝ)
    (R : Matrix (Fin (K - m) → Fin 2) (Fin (K - m) → Fin 2) ℝ)
    (α β : Fin K → Fin 2) :
    splitKron hm L R α β =
      L (TensorTrain.finSplitEquiv K m hm α).1 (TensorTrain.finSplitEquiv K m hm β).1 *
      R (TensorTrain.finSplitEquiv K m hm α).2 (TensorTrain.finSplitEquiv K m hm β).2 := by
  rfl

private lemma splitKron_mul {K m : ℕ} (hm : m ≤ K)
    (L₁ L₂ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℝ)
    (R₁ R₂ : Matrix (Fin (K - m) → Fin 2) (Fin (K - m) → Fin 2) ℝ) :
    splitKron hm L₁ R₁ * splitKron hm L₂ R₂ = splitKron hm (L₁ * L₂) (R₁ * R₂) := by
  ext α β
  rw [Matrix.mul_apply, splitKron_apply, Matrix.mul_apply, Matrix.mul_apply]
  let e := TensorTrain.finSplitEquiv K m hm (α := Fin 2)
  have hreindex : (∑ γ : Fin K → Fin 2, splitKron hm L₁ R₁ α γ * splitKron hm L₂ R₂ γ β) =
      ∑ p : (Fin m → Fin 2) × (Fin (K - m) → Fin 2),
        (L₁ (e α).1 p.1 * L₂ p.1 (e β).1) * (R₁ (e α).2 p.2 * R₂ p.2 (e β).2) := by
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    simp only [splitKron_apply, e]; ring
  rw [hreindex, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl

private lemma splitKron_smul_left {K m : ℕ} (hm : m ≤ K) (c : ℝ)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℝ)
    (R : Matrix (Fin (K - m) → Fin 2) (Fin (K - m) → Fin 2) ℝ) :
    c • splitKron hm L R = splitKron hm (c • L) R := by
  ext α β; simp [splitKron_apply, mul_assoc]

private lemma splitKron_smul_right {K m : ℕ} (hm : m ≤ K) (c : ℝ)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℝ)
    (R : Matrix (Fin (K - m) → Fin 2) (Fin (K - m) → Fin 2) ℝ) :
    c • splitKron hm L R = splitKron hm L (c • R) := by
  ext α β; simp [splitKron_apply]; ring

private lemma splitKron_sum_left {K m : ℕ} {ι : Type*} (hm : m ≤ K) (s : Finset ι)
    (L : ι → Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℝ)
    (R : Matrix (Fin (K - m) → Fin 2) (Fin (K - m) → Fin 2) ℝ) :
    ∑ t ∈ s, splitKron hm (L t) R = splitKron hm (∑ t ∈ s, L t) R := by
  ext α β; simp only [Matrix.sum_apply, splitKron_apply, Finset.sum_mul]

private lemma splitKron_sum_right {K m : ℕ} {ι : Type*} (hm : m ≤ K) (s : Finset ι)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℝ)
    (R : ι → Matrix (Fin (K - m) → Fin 2) (Fin (K - m) → Fin 2) ℝ) :
    ∑ t ∈ s, splitKron hm L (R t) = splitKron hm L (∑ t ∈ s, R t) := by
  ext α β; simp only [Matrix.sum_apply, splitKron_apply, Finset.mul_sum]

private lemma unfolding_matrixToMpoTensor_splitKron {K m : ℕ} (hm : m ≤ K)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℝ)
    (R : Matrix (Fin (K - m) → Fin 2) (Fin (K - m) → Fin 2) ℝ) :
    TensorTrain.unfolding m hm (matrixToMpoTensor (splitKron hm L R)) =
      Matrix.vecMulVec (matrixToMpoTensor L) (matrixToMpoTensor R) := by
  ext γL γR
  rw [TensorTrain.unfolding_apply, matrixToMpoTensor_apply, splitKron_apply,
    Matrix.vecMulVec_apply, matrixToMpoTensor_apply, matrixToMpoTensor_apply]
  let φ := fun k : Fin K ↦ pairToFin4.symm ((TensorTrain.finSplitEquiv K m hm).symm (γL, γR) k)
  have hL : ∀ f : Fin 2 × Fin 2 → Fin 2,
      (TensorTrain.finSplitEquiv K m hm (fun k ↦ f (φ k))).1 = fun i ↦ f (pairToFin4.symm (γL i)) :=
    fun f ↦ funext fun i ↦ by
      rw [TensorTrain.finSplitEquiv_apply_fst]; simp [φ, TensorTrain.finSplitEquiv_symm_apply, i.2]
  have hR : ∀ f : Fin 2 × Fin 2 → Fin 2,
      (TensorTrain.finSplitEquiv K m hm (fun k ↦ f (φ k))).2 = fun j ↦ f (pairToFin4.symm (γR j)) :=
    fun f ↦ funext fun j ↦ by
      rw [TensorTrain.finSplitEquiv_apply_snd]
      have hnot : ¬ (m + j.1 < m) := by omega
      simp [φ, TensorTrain.finSplitEquiv_symm_apply, hnot]
  rw [hL Prod.fst, hL Prod.snd, hR Prod.fst, hR Prod.snd]

private lemma mpoRankVec_sum_splitKron_le {K : ℕ} {ι : Type*} (k : Fin (K - 1))
    (s : Finset ι)
    (L : ι → Matrix (Fin (k.1 + 1) → Fin 2) (Fin (k.1 + 1) → Fin 2) ℝ)
    (R : ι → Matrix (Fin (K - (k.1 + 1)) → Fin 2) (Fin (K - (k.1 + 1)) → Fin 2) ℝ) :
    mpoRankVec (∑ t ∈ s, splitKron (by omega : k.1 + 1 ≤ K) (L t) (R t)) k ≤ s.card := by
  have hm : k.1 + 1 ≤ K := by omega
  rw [mpoRankVec_apply, TensorTrain.ttRankVec_apply]
  have hunf : TensorTrain.unfolding (k.1 + 1) hm
      (matrixToMpoTensor (∑ t ∈ s, splitKron hm (L t) (R t))) =
      ∑ t ∈ s, Matrix.vecMulVec (matrixToMpoTensor (L t)) (matrixToMpoTensor (R t)) := by
    ext γL γR
    rw [matrixToMpoTensor_sum, TensorTrain.unfolding_apply, Finset.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simpa only [TensorTrain.unfolding_apply] using
      congrFun (congrFun (unfolding_matrixToMpoTensor_splitKron hm (L t) (R t)) γL) γR
  rw [hunf]; exact rank_sum_vecMulVec_le s _ _

private lemma mpoRankVec_splitKron_le_one {K : ℕ} (k : Fin (K - 1))
    (L : Matrix (Fin (k.1 + 1) → Fin 2) (Fin (k.1 + 1) → Fin 2) ℝ)
    (R : Matrix (Fin (K - (k.1 + 1)) → Fin 2) (Fin (K - (k.1 + 1)) → Fin 2) ℝ) :
    mpoRankVec (splitKron (by omega : k.1 + 1 ≤ K) L R) k ≤ 1 := by
  simpa using mpoRankVec_sum_splitKron_le k ({()} : Finset Unit) (fun _ ↦ L) (fun _ ↦ R)

private lemma fin_prod_split {K m : ℕ} (hm : m ≤ K) (f : Fin K → ℝ) :
    ∏ k : Fin K, f k = (∏ i : Fin m, f ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩) *
      (∏ j : Fin (K - m), f ⟨m + j.1, by omega⟩) := by
  let e : Fin K ≃ Fin m ⊕ Fin (K - m) :=
    { toFun := fun k ↦ if h : k.1 < m then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - m, by omega⟩
      invFun := Sum.elim (fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩)
        (fun j ↦ ⟨m + j.1, by omega⟩)
      left_inv := fun k ↦ by
        by_cases h : k.1 < m
        · simp [h]
        · simp only [h, ↓reduceDIte, Sum.elim_inr]; ext; dsimp; omega
      right_inv := fun s ↦ by
        rcases s with i | j
        · simp [i.2]
        · have hnot : ¬ (m + j.1 < m) := by omega
          simp only [Sum.elim_inr, hnot, ↓reduceDIte]; congr 1; ext; dsimp; omega }
  rw [(e.symm.prod_comp f).symm, Fintype.prod_sum_type]; rfl

private lemma kronProdMatrix_eq_splitKron {K m : ℕ} (hm : m ≤ K)
    (F : Fin K → Matrix (Fin 2) (Fin 2) ℝ) :
    kronProdMatrix F =
      splitKron hm (kronProdMatrix fun i : Fin m ↦ F ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩)
        (kronProdMatrix fun j : Fin (K - m) ↦ F ⟨m + j.1, by omega⟩) := by
  ext α β; rw [kronProdMatrix_apply, splitKron_apply, kronProdMatrix_apply, kronProdMatrix_apply,
    fin_prod_split hm]; rfl

/-- Every Kronecker product matrix `kronProdMatrix F` has interior MPO ranks at most `1`. -/
theorem mpoRankVec_kronProdMatrix_le_one {K : ℕ} (F : Fin K → Matrix (Fin 2) (Fin 2) ℝ)
    (k : Fin (K - 1)) : mpoRankVec (kronProdMatrix F) k ≤ 1 := by
  rw [kronProdMatrix_eq_splitKron (by omega : k.1 + 1 ≤ K) F]
  exact mpoRankVec_splitKron_le_one k _ _

/-- Every Kronecker product matrix `kronProdMatrix F` has maximum MPO rank at most `1`. -/
theorem maxMpoRank_kronProdMatrix_le_one {K : ℕ} (F : Fin K → Matrix (Fin 2) (Fin 2) ℝ) :
    maxMpoRank (kronProdMatrix F) ≤ 1 := by
  rw [maxMpoRank_le_iff]; exact mpoRankVec_kronProdMatrix_le_one F

/-- Multiplicative rank-growth bound for MPO action on an MPS: at every interior bond `k`,
applying `M` to `x` multiplies the TT unfolding rank by at most `mpoRankVec M k`. -/
theorem ttRankVec_mulVec_le {K : ℕ} (M : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ)
    (x : (Fin K → Fin 2) → ℝ) (k : Fin (K - 1)) :
    TensorTrain.ttRankVec (M *ᵥ x) k ≤ mpoRankVec M k * TensorTrain.ttRankVec x k := by
  have hm : k.1 + 1 ≤ K := by omega
  let m := k.1 + 1
  let UM := TensorTrain.unfolding m hm (matrixToMpoTensor M)
  let Ux := TensorTrain.unfolding m hm x
  obtain ⟨PM, QM, hM⟩ := exists_rank_factorization UM
  obtain ⟨Px, Qx, hx⟩ := exists_rank_factorization Ux
  let L : Fin UM.rank → Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℝ :=
    fun u ↦ Matrix.of fun αL βL ↦ PM (fun i ↦ pairToFin4 (αL i, βL i)) u
  let R : Fin UM.rank → Matrix (Fin (K - m) → Fin 2) (Fin (K - m) → Fin 2) ℝ :=
    fun u ↦ Matrix.of fun αR βR ↦ QM u (fun j ↦ pairToFin4 (αR j, βR j))
  let f : Fin Ux.rank → (Fin m → Fin 2) → ℝ := fun v αL ↦ Px αL v
  let g : Fin Ux.rank → (Fin (K - m) → Fin 2) → ℝ := fun v αR ↦ Qx v αR
  have hM_eq : M = ∑ u : Fin UM.rank, splitKron hm (L u) (R u) := by
    ext α β
    let e := TensorTrain.finSplitEquiv K m hm (α := Fin 2)
    let γL : Fin m → Fin 4 := fun i ↦ pairToFin4 ((e α).1 i, (e β).1 i)
    let γR : Fin (K - m) → Fin 4 := fun j ↦ pairToFin4 ((e α).2 j, (e β).2 j)
    have hUM_entry : UM γL γR = M α β := by
      change TensorTrain.unfolding m hm (matrixToMpoTensor M) γL γR = M α β
      rw [TensorTrain.unfolding_apply, matrixToMpoTensor_apply]
      congr 1
      · funext t; rw [TensorTrain.finSplitEquiv_symm_apply]; split_ifs with ht
        · simp only [γL, pairToFin4.symm_apply_apply, e, TensorTrain.finSplitEquiv_apply_fst]
        · simp only [γR, pairToFin4.symm_apply_apply, e, TensorTrain.finSplitEquiv_apply_snd]
          congr 1; ext; dsimp; omega
      · funext t; rw [TensorTrain.finSplitEquiv_symm_apply]; split_ifs with ht
        · simp only [γL, pairToFin4.symm_apply_apply, e, TensorTrain.finSplitEquiv_apply_fst]
        · simp only [γR, pairToFin4.symm_apply_apply, e, TensorTrain.finSplitEquiv_apply_snd]
          congr 1; ext; dsimp; omega
    have hfac := congrFun (congrFun hM γL) γR
    rw [hUM_entry, Matrix.mul_apply] at hfac
    rw [hfac, Matrix.sum_apply]; rfl
  have hx_eq : ∀ β : Fin K → Fin 2, x β = ∑ v : Fin Ux.rank,
      f v (TensorTrain.finSplitEquiv K m hm β).1 * g v (TensorTrain.finSplitEquiv K m hm β).2 :=
    fun β ↦ by
      have hUx_entry :
          Ux (TensorTrain.finSplitEquiv K m hm β).1 (TensorTrain.finSplitEquiv K m hm β).2 =
            x β := by
        change TensorTrain.unfolding m hm x _ _ = x β
        rw [TensorTrain.unfolding_apply, Prod.mk.eta, Equiv.symm_apply_apply]
      have hfac := congrFun (congrFun hx (TensorTrain.finSplitEquiv K m hm β).1)
        (TensorTrain.finSplitEquiv K m hm β).2
      rw [hUx_entry, Matrix.mul_apply] at hfac; exact hfac
  have hunf : TensorTrain.unfolding m hm (M *ᵥ x) =
      ∑ p : Fin UM.rank × Fin Ux.rank, Matrix.vecMulVec (L p.1 *ᵥ f p.2) (R p.1 *ᵥ g p.2) := by
    ext αL αR
    rw [TensorTrain.unfolding_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply]
    let e := TensorTrain.finSplitEquiv K m hm (α := Fin 2)
    have hsplit : (∑ β : Fin K → Fin 2, M (e.symm (αL, αR)) β * x β) =
        ∑ βL : Fin m → Fin 2, ∑ βR : Fin (K - m) → Fin 2,
          (∑ u : Fin UM.rank, L u αL βL * R u αR βR) * (∑ v : Fin Ux.rank, f v βL * g v βR) := by
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun βL _ ↦ Finset.sum_congr rfl fun βR _ ↦ ?_
      rw [hM_eq, Matrix.sum_apply, hx_eq (e.symm (βL, βR))]
      simp only [splitKron_apply, e, m, Equiv.apply_symm_apply]
    rw [hsplit]
    calc
      (∑ βL : Fin m → Fin 2, ∑ βR : Fin (K - m) → Fin 2,
          (∑ u : Fin UM.rank, L u αL βL * R u αR βR) * (∑ v : Fin Ux.rank, f v βL * g v βR))
          = ∑ βL : Fin m → Fin 2, ∑ βR : Fin (K - m) → Fin 2, ∑ u : Fin UM.rank, ∑ v : Fin Ux.rank,
              (L u αL βL * f v βL) * (R u αR βR * g v βR) := by
            refine Finset.sum_congr rfl fun βL _ ↦ Finset.sum_congr rfl fun βR _ ↦ ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by ring
      _ = ∑ u : Fin UM.rank, ∑ v : Fin Ux.rank, (∑ βL : Fin m → Fin 2, L u αL βL * f v βL) *
            (∑ βR : Fin (K - m) → Fin 2, R u αR βR * g v βR) := by
            rw [Finset.sum_comm]
            simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin (K - m) → Fin 2))]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = ∑ p : Fin UM.rank × Fin Ux.rank,
            Matrix.vecMulVec (L p.1 *ᵥ f p.2) (R p.1 *ᵥ g p.2) αL αR := by
            rw [Fintype.sum_prod_type]; rfl
  rw [TensorTrain.ttRankVec_apply, hunf]
  refine (rank_sum_vecMulVec_le Finset.univ _ _).trans_eq ?_
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    mpoRankVec_apply, TensorTrain.ttRankVec_apply, TensorTrain.ttRankVec_apply]

/-- Maximum-rank multiplicative growth bound for MPO action on an MPS. -/
theorem maxTTRank_mulVec_le {K : ℕ} (M : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ)
    (x : (Fin K → Fin 2) → ℝ) :
    TensorTrain.maxTTRank (M *ᵥ x) ≤ maxMpoRank M * TensorTrain.maxTTRank x := by
  rw [TensorTrain.maxTTRank_le_iff]; intro k
  exact (ttRankVec_mulVec_le M x k).trans
    (Nat.mul_le_mul (mpoRankVec_le_maxMpoRank M k) (TensorTrain.ttRankVec_le_maxTTRank x k))

end MpoCarrier

/-! ### 2. General One- and Two-Particle MPO Rank Bounds (Theorem `thm:opranks`(i)) -/

section GeneralRankBounds

private lemma splitKron_transpose {K m : ℕ} (hm : m ≤ K)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℝ)
    (R : Matrix (Fin (K - m) → Fin 2) (Fin (K - m) → Fin 2) ℝ) :
    (splitKron hm L R)ᵀ = splitKron hm Lᵀ Rᵀ := by ext α β; rfl

private noncomputable def parityOp (m : ℕ) : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℝ :=
  kronProdMatrix (fun _ : Fin m ↦ jordanS)

private lemma parityOp_mul_self (m : ℕ) : parityOp m * parityOp m = 1 := by
  rw [parityOp, kronProdMatrix_mul]; simp only [jordanS_mul_jordanS, kronProdMatrix_one]

private lemma parityOp_transpose (m : ℕ) : (parityOp m)ᵀ = parityOp m := by
  rw [parityOp, kronProdMatrix_transpose]; simp only [jordanS_transpose]

private noncomputable def annihL (m : ℕ) {K : ℕ} (i : Fin K) :
    Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℝ :=
  if h : i.1 < m then annihOp m ⟨i.1, h⟩ else 0

private noncomputable def creatL (m : ℕ) {K : ℕ} (i : Fin K) :
    Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℝ := (annihL m i)ᵀ

private noncomputable def annihR (K m : ℕ) (i : Fin K) :
    Matrix (Fin (K - m) → Fin 2) (Fin (K - m) → Fin 2) ℝ :=
  if _ : m ≤ i.1 then annihOp (K - m) ⟨i.1 - m, by omega⟩ else 0

private noncomputable def creatR (K m : ℕ) (i : Fin K) :
    Matrix (Fin (K - m) → Fin 2) (Fin (K - m) → Fin 2) ℝ := (annihR K m i)ᵀ

private lemma annihOp_split_lt {K m : ℕ} (hm : m ≤ K) {i : Fin K} (hi : i.1 < m) :
    annihOp K i = splitKron hm (annihL m i) 1 := by
  rw [annihL, dite_eq_left hi, annihOp_def, kronProdMatrix_eq_splitKron hm,
    ← kronProdMatrix_one (K - m)]
  congr 1
  · rw [annihOp_def]; congr 1; funext t; simp only [jordanFactor_def, Fin.lt_def, Fin.ext_iff]
  · congr 1; funext j
    have hgt : i < ⟨m + j.1, by omega⟩ := by rw [Fin.lt_def]; dsimp; omega
    rw [jordanFactor_of_gt hgt, jordanI_def]

private lemma creatOp_split_lt {K m : ℕ} (hm : m ≤ K) {i : Fin K} (hi : i.1 < m) :
    creatOp K i = splitKron hm (creatL m i) 1 := by
  rw [creatOp_def, annihOp_split_lt hm hi, splitKron_transpose, Matrix.transpose_one, creatL]

private lemma annihOp_split_ge {K m : ℕ} (hm : m ≤ K) {i : Fin K} (hi : m ≤ i.1) :
    annihOp K i = splitKron hm (parityOp m) (annihR K m i) := by
  rw [annihR, dite_eq_left hi, annihOp_def, kronProdMatrix_eq_splitKron hm]
  congr 1
  · rw [parityOp]; congr 1; funext t
    have hlt : ⟨t.1, Nat.lt_of_lt_of_le t.2 hm⟩ < i := by rw [Fin.lt_def]; dsimp; omega
    rw [jordanFactor_of_lt hlt]
  · rw [annihOp_def]; congr 1; funext j
    simp only [jordanFactor_def, Fin.lt_def, Fin.ext_iff]; split_ifs <;> first | rfl | omega

private lemma creatOp_split_ge {K m : ℕ} (hm : m ≤ K) {i : Fin K} (hi : m ≤ i.1) :
    creatOp K i = splitKron hm (parityOp m) (creatR K m i) := by
  rw [creatOp_def, annihOp_split_ge hm hi, splitKron_transpose, parityOp_transpose, creatR]

private lemma mpoRankVec_sum_leftKey_le {K : ℕ} {α β : Type*}
    (k : Fin (K - 1)) (S : Finset α) (φ : α → β) (T : Finset β) (hφ : ∀ a ∈ S, φ a ∈ T)
    (c : α → ℝ) (f : α → Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ)
    (L : β → Matrix (Fin (k.1 + 1) → Fin 2) (Fin (k.1 + 1) → Fin 2) ℝ)
    (R : α → Matrix (Fin (K - (k.1 + 1)) → Fin 2) (Fin (K - (k.1 + 1)) → Fin 2) ℝ)
    (hsplit : ∀ a ∈ S, f a = splitKron (by omega : k.1 + 1 ≤ K) (L (φ a)) (R a)) :
    mpoRankVec (∑ a ∈ S, c a • f a) k ≤ T.card := by
  classical
  have hm : k.1 + 1 ≤ K := by omega
  have hgrp : (∑ a ∈ S, c a • f a) =
      ∑ b ∈ T, splitKron hm (L b) (∑ a ∈ S with φ a = b, c a • R a) := by
    rw [← Finset.sum_fiberwise_of_maps_to hφ]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← splitKron_sum_right]; refine Finset.sum_congr rfl fun a ha ↦ ?_
    rcases Finset.mem_filter.mp ha with ⟨haS, hab⟩
    rw [hsplit a haS, hab, splitKron_smul_right]
  rw [hgrp]; exact mpoRankVec_sum_splitKron_le k T L _

private lemma mpoRankVec_sum_rightKey_le {K : ℕ} {α β : Type*}
    (k : Fin (K - 1)) (S : Finset α) (φ : α → β) (T : Finset β) (hφ : ∀ a ∈ S, φ a ∈ T)
    (c : α → ℝ) (f : α → Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ)
    (L : α → Matrix (Fin (k.1 + 1) → Fin 2) (Fin (k.1 + 1) → Fin 2) ℝ)
    (R : β → Matrix (Fin (K - (k.1 + 1)) → Fin 2) (Fin (K - (k.1 + 1)) → Fin 2) ℝ)
    (hsplit : ∀ a ∈ S, f a = splitKron (by omega : k.1 + 1 ≤ K) (L a) (R (φ a))) :
    mpoRankVec (∑ a ∈ S, c a • f a) k ≤ T.card := by
  classical
  have hm : k.1 + 1 ≤ K := by omega
  have hgrp : (∑ a ∈ S, c a • f a) =
      ∑ b ∈ T, splitKron hm (∑ a ∈ S with φ a = b, c a • L a) (R b) := by
    rw [← Finset.sum_fiberwise_of_maps_to hφ]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← splitKron_sum_left]; refine Finset.sum_congr rfl fun a ha ↦ ?_
    rcases Finset.mem_filter.mp ha with ⟨haS, hab⟩
    rw [hsplit a haS, hab, splitKron_smul_left]
  rw [hgrp]; exact mpoRankVec_sum_splitKron_le k T _ R

private lemma two_dvd_mul_pred (n : ℕ) : 2 ∣ n * (n - 1) := by
  cases n with
  | zero => exact dvd_zero 2
  | succ m =>
    rw [Nat.add_sub_cancel]
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨(r + r + 1) * r, by ring⟩
    · exact ⟨(r + 1) * (2 * r + 1), by ring⟩

private lemma card_interval_above_le {K : ℕ} (m r : ℕ) (S : Finset (Fin K))
    (h : ∀ x ∈ S, m ≤ x.1 ∧ x.1 < m + r) : S.card ≤ r := by
  simpa using Finset.card_le_card_of_injOn (f := fun x : Fin K ↦ x.1 - m) (t := Finset.range r)
    (fun x hx ↦ Finset.mem_range.mpr (by dsimp only; have := h x hx; omega))
    (fun x hx y hy hxy ↦ Fin.ext (by dsimp only at hxy; have := h x hx; have := h y hy; omega))

private lemma card_interval_below_le {K : ℕ} (m r : ℕ) (S : Finset (Fin K))
    (h : ∀ x ∈ S, x.1 < m ∧ m ≤ x.1 + r) : S.card ≤ r := by
  simpa using Finset.card_le_card_of_injOn (f := fun x : Fin K ↦ m - 1 - x.1) (t := Finset.range r)
    (fun x hx ↦ Finset.mem_range.mpr (by dsimp only; have := h x hx; omega))
    (fun x hx y hy hxy ↦ Fin.ext (by dsimp only at hxy; have := h x hx; have := h y hy; omega))

private lemma card_orderedPairs_range (n : ℕ) :
    ((Finset.range n ×ˢ Finset.range n).filter fun p ↦ p.1 < p.2).card = n * (n - 1) / 2 := by
  let U := Finset.range n ×ˢ Finset.range n
  let L := U.filter fun p ↦ p.1 < p.2
  let E := U.filter fun p ↦ p.1 = p.2
  let G := U.filter fun p ↦ p.2 < p.1
  have hG : G.card = L.card := by
    refine Finset.card_bij (fun p _ ↦ p.swap)
      (fun p hp ↦ by
        simp only [L, G, U, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap, by
        simp only [L, G, U, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, Prod.swap_swap p⟩)
  have hE : E.card = n := by
    have hbij : E.card = (Finset.range n).card := by
      refine Finset.card_bij (fun p _ ↦ p.1)
        (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
        (fun p₁ hp₁ p₂ hp₂ h ↦ by
          have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext h (by rw [← h1, h, h2]))
        (fun i hi ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hi⟩, rfl⟩, rfl⟩)
    simpa using hbij
  have hdisj1 : Disjoint L E := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ (ne_of_lt h1) h2
  have hdisj2 : Disjoint (L ∪ E) G := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2,
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ (ne_of_gt h2) h1⟩
  have hunion : L ∪ E ∪ G = U := by
    ext p; simp only [Finset.mem_union, L, E, G, U, Finset.mem_filter]
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro hp; rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl ⟨hp, h⟩)
      · exact Or.inl (Or.inr ⟨hp, h⟩)
      · exact Or.inr ⟨hp, h⟩
  have hsum : L.card + E.card + G.card = n * n := by
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2, hunion]
    simp [U]
  have hmul : n * n = n * (n - 1) + n := by
    cases n with | zero => simp | succ m => simp [Nat.mul_add, add_comm]
  have hdiv : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' (two_dvd_mul_pred n)
  change L.card = n * (n - 1) / 2; omega

private lemma card_ordered_above_le {K : ℕ} (m r : ℕ) (S : Finset (Fin K × Fin K))
    (h : ∀ p ∈ S, m ≤ p.1.1 ∧ p.1 < p.2 ∧ p.2.1 < m + r) : S.card ≤ r * (r - 1) / 2 := by
  rw [← card_orderedPairs_range r]
  refine Finset.card_le_card_of_injOn (f := fun p : Fin K × Fin K ↦ (p.1.1 - m, p.2.1 - m)) ?_ ?_
  · intro p hp; have hph := h p hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
        Finset.mem_range.mpr (by dsimp only; omega)⟩, by dsimp only; omega⟩
  · intro p₁ hp₁ p₂ hp₂ heq; have h1 := h p₁ hp₁; have h2 := h p₂ hp₂
    simp only [Prod.mk.injEq] at heq; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private lemma card_ordered_below_le {K : ℕ} (m r : ℕ) (S : Finset (Fin K × Fin K))
    (h : ∀ p ∈ S, p.1 < p.2 ∧ p.2.1 < m ∧ m ≤ p.1.1 + r) : S.card ≤ r * (r - 1) / 2 := by
  rw [← card_orderedPairs_range r]
  refine Finset.card_le_card_of_injOn
    (f := fun p : Fin K × Fin K ↦ (m - 1 - p.2.1, m - 1 - p.1.1)) ?_ ?_
  · intro p hp; have hph := h p hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
        Finset.mem_range.mpr (by dsimp only; omega)⟩, by dsimp only; omega⟩
  · intro p₁ hp₁ p₂ hp₂ heq; have h1 := h p₁ hp₁; have h2 := h p₂ hp₂
    simp only [Prod.mk.injEq] at heq; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private lemma card_sq_above_le {K : ℕ} (m r : ℕ) (S : Finset (Fin K × Fin K))
    (h : ∀ p ∈ S, m ≤ p.1.1 ∧ p.1.1 < m + r ∧ m ≤ p.2.1 ∧ p.2.1 < m + r) : S.card ≤ r ^ 2 := by
  simpa [sq] using Finset.card_le_card_of_injOn
    (f := fun p : Fin K × Fin K ↦ (p.1.1 - m, p.2.1 - m)) (t := Finset.range r ×ˢ Finset.range r)
    (fun p hp ↦ Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; have := h p hp; omega),
      Finset.mem_range.mpr (by dsimp only; have := h p hp; omega)⟩)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by
      have h1 := h p₁ hp₁; have h2 := h p₂ hp₂; simp only [Prod.mk.injEq] at heq
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

private lemma card_sq_below_le {K : ℕ} (m r : ℕ) (S : Finset (Fin K × Fin K))
    (h : ∀ p ∈ S, p.1.1 < m ∧ m ≤ p.1.1 + r ∧ p.2.1 < m ∧ m ≤ p.2.1 + r) : S.card ≤ r ^ 2 := by
  simpa [sq] using Finset.card_le_card_of_injOn
    (f := fun p : Fin K × Fin K ↦ (m - 1 - p.1.1, m - 1 - p.2.1))
    (t := Finset.range r ×ˢ Finset.range r)
    (fun p hp ↦ Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; have := h p hp; omega),
      Finset.mem_range.mpr (by dsimp only; have := h p hp; omega)⟩)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by
      have h1 := h p₁ hp₁; have h2 := h p₂ hp₂; simp only [Prod.mk.injEq] at heq
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

private lemma oneParticleOp_eq_sum_filter {K : ℕ} (t : Fin K → Fin K → ℝ) :
    oneParticleOp t = ∑ p ∈ (Finset.univ : Finset (Fin K × Fin K)).filter (fun p ↦ t p.1 p.2 ≠ 0),
        t p.1 p.2 • (creatOp K p.1 * annihOp K p.2) := by
  rw [oneParticleOp_def, ← Fintype.sum_prod_type', Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs with h
  · rfl
  · push Not at h; simp [h]

private lemma mpoRankVec_oneParticleOp_split_le {K : ℕ} (t : Fin K → Fin K → ℝ)
    (k : Fin (K - 1)) {r₁ r₂ : ℕ}
    (h₁ : ∀ S : Finset (Fin K × Fin K),
      (∀ p ∈ S, t p.1 p.2 ≠ 0 ∧ p.1.1 < k.1 + 1 ∧ k.1 + 1 ≤ p.2.1) →
      mpoRankVec (∑ p ∈ S, t p.1 p.2 • (creatOp K p.1 * annihOp K p.2)) k ≤ r₁)
    (h₂ : ∀ S : Finset (Fin K × Fin K),
      (∀ p ∈ S, t p.1 p.2 ≠ 0 ∧ k.1 + 1 ≤ p.1.1 ∧ p.2.1 < k.1 + 1) →
      mpoRankVec (∑ p ∈ S, t p.1 p.2 • (creatOp K p.1 * annihOp K p.2)) k ≤ r₂) :
    mpoRankVec (oneParticleOp t) k ≤ 2 + r₁ + r₂ := by
  have hm : k.1 + 1 ≤ K := by omega
  let m := k.1 + 1
  let S := (Finset.univ : Finset (Fin K × Fin K)).filter (fun p ↦ t p.1 p.2 ≠ 0)
  let tag : Fin K × Fin K → Fin 4 := fun p ↦
    if p.1.1 < m then (if p.2.1 < m then 0 else 1) else (if p.2.1 < m then 2 else 3)
  have hpart : oneParticleOp t =
      ∑ c : Fin 4, ∑ p ∈ S.filter (fun p ↦ tag p = c),
        t p.1 p.2 • (creatOp K p.1 * annihOp K p.2) := by
    rw [oneParticleOp_eq_sum_filter,
      ← Finset.sum_fiberwise_of_maps_to (g := tag) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
  rw [hpart]; refine (mpoRankVec_sum_le Finset.univ _ k).trans ?_; rw [Fin.sum_univ_four]
  have hb0 : mpoRankVec (∑ p ∈ S.filter (fun p ↦ tag p = 0),
      t p.1 p.2 • (creatOp K p.1 * annihOp K p.2)) k ≤ 1 := by
    refine (mpoRankVec_sum_rightKey_le k (S.filter (fun p ↦ tag p = 0))
      (fun _ ↦ ()) ({()} : Finset Unit) (fun _ _ ↦ Finset.mem_singleton_self _)
      (fun p ↦ t p.1 p.2) (fun p ↦ creatOp K p.1 * annihOp K p.2)
      (fun p ↦ creatL m p.1 * annihL m p.2) (fun _ ↦ 1) fun p hp ↦ ?_).trans_eq (by simp)
    have htag : tag p = 0 := (Finset.mem_filter.mp hp).2
    have hlt : p.1.1 < m ∧ p.2.1 < m := by
      dsimp [tag] at htag; split_ifs at htag with h1 h2 <;> [exact ⟨h1, h2⟩; contradiction;
        contradiction; contradiction]
    rw [creatOp_split_lt hm hlt.1, annihOp_split_lt hm hlt.2, splitKron_mul, Matrix.mul_one]
  have hb3 : mpoRankVec (∑ p ∈ S.filter (fun p ↦ tag p = 3),
      t p.1 p.2 • (creatOp K p.1 * annihOp K p.2)) k ≤ 1 := by
    refine (mpoRankVec_sum_leftKey_le k (S.filter (fun p ↦ tag p = 3))
      (fun _ ↦ ()) ({()} : Finset Unit) (fun _ _ ↦ Finset.mem_singleton_self _)
      (fun p ↦ t p.1 p.2) (fun p ↦ creatOp K p.1 * annihOp K p.2) (fun _ ↦ 1)
      (fun p ↦ creatR K m p.1 * annihR K m p.2) fun p hp ↦ ?_).trans_eq (by simp)
    have htag : tag p = 3 := (Finset.mem_filter.mp hp).2
    have hge : m ≤ p.1.1 ∧ m ≤ p.2.1 := by
      dsimp [tag] at htag; split_ifs at htag with h1 _ h3 <;>
        [contradiction; contradiction; contradiction; exact ⟨by omega, by omega⟩]
    rw [creatOp_split_ge hm hge.1, annihOp_split_ge hm hge.2, splitKron_mul, parityOp_mul_self]
  have hb1 : mpoRankVec (∑ p ∈ S.filter (fun p ↦ tag p = 1),
      t p.1 p.2 • (creatOp K p.1 * annihOp K p.2)) k ≤ r₁ := by
    refine h₁ _ fun p hp ↦ ?_; rcases Finset.mem_filter.mp hp with ⟨hpS, htag⟩
    dsimp [tag] at htag; split_ifs at htag with h1 h2 <;>
      [contradiction; exact ⟨(Finset.mem_filter.mp hpS).2, h1, by omega⟩; contradiction;
        contradiction]
  have hb2 : mpoRankVec (∑ p ∈ S.filter (fun p ↦ tag p = 2),
      t p.1 p.2 • (creatOp K p.1 * annihOp K p.2)) k ≤ r₂ := by
    refine h₂ _ fun p hp ↦ ?_; rcases Finset.mem_filter.mp hp with ⟨hpS, htag⟩
    dsimp [tag] at htag; split_ifs at htag with _ _ h3 <;>
      [contradiction; contradiction; exact ⟨(Finset.mem_filter.mp hpS).2, by omega, h3⟩;
        contradiction]
  omega

private lemma oneTerm_split_LR {K m : ℕ} (hm : m ≤ K) {i j : Fin K}
    (hi : i.1 < m) (hj : m ≤ j.1) :
    creatOp K i * annihOp K j = splitKron hm (creatL m i * parityOp m) (annihR K m j) := by
  rw [creatOp_split_lt hm hi, annihOp_split_ge hm hj, splitKron_mul, Matrix.one_mul]

private lemma oneTerm_split_RL {K m : ℕ} (hm : m ≤ K) {i j : Fin K}
    (hi : m ≤ i.1) (hj : j.1 < m) :
    creatOp K i * annihOp K j = splitKron hm (parityOp m * annihL m j) (creatR K m i) := by
  rw [creatOp_split_ge hm hi, annihOp_split_lt hm hj, splitKron_mul, Matrix.mul_one]

/-- General MPO rank bound for a one-particle operator (Theorem `thm:opranks`(i)):
`maxMpoRank (oneParticleOp t) ≤ K + 2`. -/
theorem maxMpoRank_oneParticleOp_le {K : ℕ} (t : Fin K → Fin K → ℝ) :
    maxMpoRank (oneParticleOp t) ≤ K + 2 := by
  rw [maxMpoRank_le_iff]; intro k; let m := k.1 + 1; have hm : m ≤ K := by omega
  have hbound : mpoRankVec (oneParticleOp t) k ≤ 2 + min m (K - m) + min m (K - m) := by
    refine mpoRankVec_oneParticleOp_split_le t k (fun S hS ↦ ?_) (fun S hS ↦ ?_)
    · rw [le_min_iff]; refine ⟨?_, ?_⟩
      · let T := (Finset.univ : Finset (Fin K)).filter fun i ↦ i.1 < m
        refine (mpoRankVec_sum_leftKey_le k S Prod.fst T
          (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS p hp).2.1⟩)
          (fun p ↦ t p.1 p.2) (fun p ↦ creatOp K p.1 * annihOp K p.2)
          (fun i ↦ creatL m i * parityOp m) (fun p ↦ annihR K m p.2)
          (fun p hp ↦ oneTerm_split_LR hm (hS p hp).2.1 (hS p hp).2.2)).trans
          (card_interval_below_le m m T fun x hx ↦ by have := (Finset.mem_filter.mp hx).2; omega)
      · let T := (Finset.univ : Finset (Fin K)).filter fun j ↦ m ≤ j.1
        refine (mpoRankVec_sum_rightKey_le k S Prod.snd T
          (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS p hp).2.2⟩)
          (fun p ↦ t p.1 p.2) (fun p ↦ creatOp K p.1 * annihOp K p.2)
          (fun p ↦ creatL m p.1 * parityOp m) (fun j ↦ annihR K m j)
          (fun p hp ↦ oneTerm_split_LR hm (hS p hp).2.1 (hS p hp).2.2)).trans
          (card_interval_above_le m (K - m) T fun x hx ↦ by
            have := (Finset.mem_filter.mp hx).2; omega)
    · rw [le_min_iff]; refine ⟨?_, ?_⟩
      · let T := (Finset.univ : Finset (Fin K)).filter fun j ↦ j.1 < m
        refine (mpoRankVec_sum_leftKey_le k S Prod.snd T
          (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS p hp).2.2⟩)
          (fun p ↦ t p.1 p.2) (fun p ↦ creatOp K p.1 * annihOp K p.2)
          (fun j ↦ parityOp m * annihL m j) (fun p ↦ creatR K m p.1)
          (fun p hp ↦ oneTerm_split_RL hm (hS p hp).2.1 (hS p hp).2.2)).trans
          (card_interval_below_le m m T fun x hx ↦ by have := (Finset.mem_filter.mp hx).2; omega)
      · let T := (Finset.univ : Finset (Fin K)).filter fun i ↦ m ≤ i.1
        refine (mpoRankVec_sum_rightKey_le k S Prod.fst T
          (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS p hp).2.1⟩)
          (fun p ↦ t p.1 p.2) (fun p ↦ creatOp K p.1 * annihOp K p.2)
          (fun p ↦ parityOp m * annihL m p.2) (fun i ↦ creatR K m i)
          (fun p hp ↦ oneTerm_split_RL hm (hS p hp).2.1 (hS p hp).2.2)).trans
          (card_interval_above_le m (K - m) T fun x hx ↦ by
            have := (Finset.mem_filter.mp hx).2; omega)
  omega

/-- Theorem `thm:opranks`(i) for one-particle operators: for `K ≥ 1`, `oneParticleOp t` admits an
MPO representation of rank at most `K + 2`. -/
theorem oneParticleOp_hasMpoRep {K : ℕ} (hK : 1 ≤ K) (t : Fin K → Fin K → ℝ) :
    HasMpoRep (oneParticleOp t) (K + 2) :=
  (hasMpoRep_iff_maxMpoRank_le hK _ _).mpr (maxMpoRank_oneParticleOp_le t)

private def antiSymCoeff {K : ℕ} (v : Fin K → Fin K → Fin K → Fin K → ℝ)
    (i j k l : Fin K) : ℝ := v i j k l - v j i k l - v i j l k + v j i l k

private lemma sum_antisym_pairs {K : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
    (c : Fin K → Fin K → ℝ) (f : Fin K → Fin K → M)
    (hself : ∀ i, f i i = 0) (hanti : ∀ i j, f i j + f j i = 0) :
    (∑ i : Fin K, ∑ j : Fin K, c i j • f i j) =
      ∑ p ∈ (Finset.univ : Finset (Fin K × Fin K)).filter (fun p ↦ p.1 < p.2),
        (c p.1 p.2 - c p.2 p.1) • f p.1 p.2 := by
  let U := (Finset.univ : Finset (Fin K × Fin K))
  let L := U.filter fun p ↦ p.1 < p.2
  let E := U.filter fun p ↦ p.1 = p.2
  let G := U.filter fun p ↦ p.2 < p.1
  have hdisj1 : Disjoint L E := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ (ne_of_lt h1) h2
  have hdisj2 : Disjoint (L ∪ E) G := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2,
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ (ne_of_gt h2) h1⟩
  have hunion : L ∪ E ∪ G = U := by
    ext p; simp only [Finset.mem_union, L, E, G, U, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  conv_lhs =>
    rw [← Fintype.sum_prod_type', show Finset.univ = L ∪ E ∪ G from hunion.symm,
      Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hE0 : ∑ p ∈ E, c p.1 p.2 • f p.1 p.2 = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2, hself, smul_zero]
  have hGeq : ∑ p ∈ G, c p.1 p.2 • f p.1 p.2 = ∑ p ∈ L, -(c p.2 p.1 • f p.1 p.2) := by
    refine Finset.sum_bij (fun p _ ↦ p.swap)
      (fun p hp ↦ by
        simp only [L, G, U, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap, by
        simp only [L, G, U, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp,
        Prod.swap_swap p⟩)
      (fun p _ ↦ by
        have hneg : f p.1 p.2 = -f p.2 p.1 := eq_neg_of_add_eq_zero_left (hanti p.1 p.2)
        simp [hneg])
  rw [hE0, add_zero, hGeq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [sub_smul, sub_eq_add_neg]

private lemma twoParticleOp_eq_sum_orderedPairs {K : ℕ}
    (v : Fin K → Fin K → Fin K → Fin K → ℝ) :
    twoParticleOp v =
      ∑ q ∈ (Finset.univ : Finset ((Fin K × Fin K) × (Fin K × Fin K))).filter
        (fun q ↦ q.1.1 < q.1.2 ∧ q.2.1 < q.2.2 ∧
          antiSymCoeff v q.1.1 q.1.2 q.2.1 q.2.2 ≠ 0),
        antiSymCoeff v q.1.1 q.1.2 q.2.1 q.2.2 •
          (creatOp K q.1.1 * creatOp K q.1.2 * annihOp K q.2.1 * annihOp K q.2.2) := by
  let P := (Finset.univ : Finset (Fin K × Fin K)).filter (fun p ↦ p.1 < p.2)
  have h1 : twoParticleOp v = ∑ i : Fin K, ∑ j : Fin K, ∑ p₂ ∈ P,
      (v i j p₂.1 p₂.2 - v i j p₂.2 p₂.1) •
        (creatOp K i * creatOp K j * annihOp K p₂.1 * annihOp K p₂.2) := by
    rw [twoParticleOp_def]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hkl := sum_antisym_pairs (fun k l ↦ v i j k l)
      (fun k l ↦ (creatOp K i * creatOp K j) * (annihOp K k * annihOp K l))
      (fun k ↦ by rw [annihOp_mul_self, Matrix.mul_zero])
      (fun k l ↦ by rw [← Matrix.mul_add, annihOp_mul_annihOp_add, Matrix.mul_zero])
    simp_rw [← Matrix.mul_assoc (creatOp K i * creatOp K j)] at hkl; exact hkl
  have h2 : twoParticleOp v = ∑ p₁ ∈ P, ∑ p₂ ∈ P, antiSymCoeff v p₁.1 p₁.2 p₂.1 p₂.2 •
      (creatOp K p₁.1 * creatOp K p₁.2 * annihOp K p₂.1 * annihOp K p₂.2) := by
    rw [h1]
    have hswap : (∑ i : Fin K, ∑ j : Fin K, ∑ p₂ ∈ P, (v i j p₂.1 p₂.2 - v i j p₂.2 p₂.1) •
          (creatOp K i * creatOp K j * annihOp K p₂.1 * annihOp K p₂.2)) =
        ∑ p₂ ∈ P, ∑ i : Fin K, ∑ j : Fin K, (v i j p₂.1 p₂.2 - v i j p₂.2 p₂.1) •
          (creatOp K i * creatOp K j * annihOp K p₂.1 * annihOp K p₂.2) := by
      calc _ = ∑ i : Fin K, ∑ p₂ ∈ P, ∑ j : Fin K, (v i j p₂.1 p₂.2 - v i j p₂.2 p₂.1) •
              (creatOp K i * creatOp K j * annihOp K p₂.1 * annihOp K p₂.2) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hswap]
    have houter : (∑ p₂ ∈ P, ∑ i : Fin K, ∑ j : Fin K, (v i j p₂.1 p₂.2 - v i j p₂.2 p₂.1) •
          (creatOp K i * creatOp K j * annihOp K p₂.1 * annihOp K p₂.2)) =
        ∑ p₂ ∈ P, ∑ p₁ ∈ P, antiSymCoeff v p₁.1 p₁.2 p₂.1 p₂.2 •
          (creatOp K p₁.1 * creatOp K p₁.2 * annihOp K p₂.1 * annihOp K p₂.2) := by
      refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
      have hij := sum_antisym_pairs (fun i j ↦ v i j p₂.1 p₂.2 - v i j p₂.2 p₂.1)
        (fun i j ↦ (creatOp K i * creatOp K j) * (annihOp K p₂.1 * annihOp K p₂.2))
        (fun i ↦ by rw [creatOp_mul_self, Matrix.zero_mul])
        (fun i j ↦ by rw [← Matrix.add_mul, creatOp_mul_creatOp_add, Matrix.zero_mul])
      simp_rw [← Matrix.mul_assoc (creatOp K _ * creatOp K _)] at hij
      rw [hij]; refine Finset.sum_congr rfl fun p₁ _ ↦ ?_; congr 1; rw [antiSymCoeff]; ring
    rw [houter, Finset.sum_comm]
  have hprod : (Finset.univ : Finset ((Fin K × Fin K) × (Fin K × Fin K))).filter
      (fun q ↦ q.1.1 < q.1.2 ∧ q.2.1 < q.2.2) = P ×ˢ P := by ext q; simp [P]
  rw [h2, ← Finset.sum_product', ← hprod, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases h1 : q.1.1 < q.1.2 ∧ q.2.1 < q.2.2
  · by_cases h2 : antiSymCoeff v q.1.1 q.1.2 q.2.1 q.2.2 = 0 <;> simp [h1, h2]
  · have hnot : ¬ (q.1.1 < q.1.2 ∧ q.2.1 < q.2.2 ∧ antiSymCoeff v q.1.1 q.1.2 q.2.1 q.2.2 ≠ 0) :=
      fun h ↦ h1 ⟨h.1, h.2.1⟩
    simp [h1, hnot]

private lemma twoTerm_split_10 {K m : ℕ} (hm : m ≤ K) {i j k l : Fin K}
    (h1 : i.1 < m) (h2 : m ≤ j.1) (h3 : k.1 < m) (h4 : l.1 < m) :
    creatOp K i * creatOp K j * annihOp K k * annihOp K l =
      splitKron hm (creatL m i * parityOp m * annihL m k * annihL m l) (creatR K m j) := by
  rw [creatOp_split_lt hm h1, creatOp_split_ge hm h2, annihOp_split_lt hm h3,
    annihOp_split_lt hm h4, splitKron_mul, splitKron_mul, splitKron_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]

private lemma twoTerm_split_01 {K m : ℕ} (hm : m ≤ K) {i j k l : Fin K}
    (h1 : i.1 < m) (h2 : j.1 < m) (h3 : k.1 < m) (h4 : m ≤ l.1) :
    creatOp K i * creatOp K j * annihOp K k * annihOp K l =
      splitKron hm (creatL m i * creatL m j * annihL m k * parityOp m) (annihR K m l) := by
  rw [creatOp_split_lt hm h1, creatOp_split_lt hm h2, annihOp_split_lt hm h3,
    annihOp_split_ge hm h4, splitKron_mul, splitKron_mul, splitKron_mul,
    Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]

private lemma twoTerm_split_21 {K m : ℕ} (hm : m ≤ K) {i j k l : Fin K}
    (h1 : m ≤ i.1) (h2 : m ≤ j.1) (h3 : k.1 < m) (h4 : m ≤ l.1) :
    creatOp K i * creatOp K j * annihOp K k * annihOp K l =
      splitKron hm (annihL m k * parityOp m)
        (creatR K m i * creatR K m j * annihR K m l) := by
  rw [creatOp_split_ge hm h1, creatOp_split_ge hm h2, annihOp_split_lt hm h3,
    annihOp_split_ge hm h4, splitKron_mul, splitKron_mul, splitKron_mul,
    parityOp_mul_self, Matrix.one_mul, Matrix.mul_one]

private lemma twoTerm_split_12 {K m : ℕ} (hm : m ≤ K) {i j k l : Fin K}
    (h1 : i.1 < m) (h2 : m ≤ j.1) (h3 : m ≤ k.1) (h4 : m ≤ l.1) :
    creatOp K i * creatOp K j * annihOp K k * annihOp K l =
      splitKron hm (creatL m i * parityOp m)
        (creatR K m j * annihR K m k * annihR K m l) := by
  rw [creatOp_split_lt hm h1, creatOp_split_ge hm h2, annihOp_split_ge hm h3,
    annihOp_split_ge hm h4, splitKron_mul, splitKron_mul, splitKron_mul,
    Matrix.one_mul, Matrix.mul_assoc (creatL m i), parityOp_mul_self, Matrix.mul_one]

private lemma twoTerm_split_02 {K m : ℕ} (hm : m ≤ K) {i j k l : Fin K}
    (h1 : i.1 < m) (h2 : j.1 < m) (h3 : m ≤ k.1) (h4 : m ≤ l.1) :
    creatOp K i * creatOp K j * annihOp K k * annihOp K l =
      splitKron hm (creatL m i * creatL m j) (annihR K m k * annihR K m l) := by
  rw [creatOp_split_lt hm h1, creatOp_split_lt hm h2, annihOp_split_ge hm h3,
    annihOp_split_ge hm h4, splitKron_mul, splitKron_mul, splitKron_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, parityOp_mul_self, Matrix.mul_one]

private lemma twoTerm_split_20 {K m : ℕ} (hm : m ≤ K) {i j k l : Fin K}
    (h1 : m ≤ i.1) (h2 : m ≤ j.1) (h3 : k.1 < m) (h4 : l.1 < m) :
    creatOp K i * creatOp K j * annihOp K k * annihOp K l =
      splitKron hm (annihL m k * annihL m l) (creatR K m i * creatR K m j) := by
  rw [creatOp_split_ge hm h1, creatOp_split_ge hm h2, annihOp_split_lt hm h3,
    annihOp_split_lt hm h4, splitKron_mul, splitKron_mul, splitKron_mul,
    parityOp_mul_self, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]

private lemma twoTerm_split_11 {K m : ℕ} (hm : m ≤ K) {i j k l : Fin K}
    (h1 : i.1 < m) (h2 : m ≤ j.1) (h3 : k.1 < m) (h4 : m ≤ l.1) :
    creatOp K i * creatOp K j * annihOp K k * annihOp K l =
      splitKron hm (creatL m i * parityOp m * annihL m k * parityOp m)
        (creatR K m j * annihR K m l) := by
  rw [creatOp_split_lt hm h1, creatOp_split_ge hm h2, annihOp_split_lt hm h3,
    annihOp_split_ge hm h4, splitKron_mul, splitKron_mul, splitKron_mul,
    Matrix.one_mul, Matrix.mul_one]

private def pairRegion (m : ℕ) {K : ℕ} (p : Fin K × Fin K) : Fin 3 :=
  if p.2.1 < m then 0 else if p.1.1 < m then 1 else 2

private lemma mpoRankVec_twoParticle_unified_le {K : ℕ}
    (v : Fin K → Fin K → Fin K → Fin K → ℝ) (k : Fin (K - 1)) (rR rL pL qR : ℕ)
    (h10 : ∀ i j a b : Fin K, antiSymCoeff v i j a b ≠ 0 → i < j → a < b →
      i.1 < k.1 + 1 → k.1 + 1 ≤ j.1 → b.1 < k.1 + 1 → j.1 < k.1 + 1 + rR)
    (h01 : ∀ i j a b : Fin K, antiSymCoeff v i j a b ≠ 0 → i < j → a < b →
      j.1 < k.1 + 1 → a.1 < k.1 + 1 → k.1 + 1 ≤ b.1 → b.1 < k.1 + 1 + rR)
    (h21 : ∀ i j a b : Fin K, antiSymCoeff v i j a b ≠ 0 → i < j → a < b →
      k.1 + 1 ≤ i.1 → a.1 < k.1 + 1 → k.1 + 1 ≤ b.1 → k.1 + 1 ≤ a.1 + rL)
    (h12 : ∀ i j a b : Fin K, antiSymCoeff v i j a b ≠ 0 → i < j → a < b →
      i.1 < k.1 + 1 → k.1 + 1 ≤ j.1 → k.1 + 1 ≤ a.1 → k.1 + 1 ≤ i.1 + rL)
    (h02 : ∀ i j a b : Fin K, antiSymCoeff v i j a b ≠ 0 → i < j → a < b →
      j.1 < k.1 + 1 → k.1 + 1 ≤ a.1 → k.1 + 1 ≤ i.1 + pL ∨ b.1 < k.1 + 1 + qR)
    (h20 : ∀ i j a b : Fin K, antiSymCoeff v i j a b ≠ 0 → i < j → a < b →
      k.1 + 1 ≤ i.1 → b.1 < k.1 + 1 → k.1 + 1 ≤ a.1 + pL ∨ j.1 < k.1 + 1 + qR)
    (h11 : ∀ i j a b : Fin K, antiSymCoeff v i j a b ≠ 0 → i < j → a < b →
      i.1 < k.1 + 1 → k.1 + 1 ≤ j.1 → a.1 < k.1 + 1 → k.1 + 1 ≤ b.1 →
      (k.1 + 1 ≤ i.1 + pL ∧ k.1 + 1 ≤ a.1 + pL) ∨
        (j.1 < k.1 + 1 + qR ∧ b.1 < k.1 + 1 + qR)) :
    mpoRankVec (twoParticleOp v) k ≤
      2 + 2 * rR + 2 * rL + pL * (pL - 1) + qR * (qR - 1) + pL ^ 2 + qR ^ 2 := by
  have hm : k.1 + 1 ≤ K := by omega
  let m := k.1 + 1
  let S := (Finset.univ : Finset ((Fin K × Fin K) × (Fin K × Fin K))).filter
    (fun q ↦ q.1.1 < q.1.2 ∧ q.2.1 < q.2.2 ∧ antiSymCoeff v q.1.1 q.1.2 q.2.1 q.2.2 ≠ 0)
  let tag : ((Fin K × Fin K) × (Fin K × Fin K)) → Fin 3 × Fin 3 :=
    fun q ↦ (pairRegion m q.1, pairRegion m q.2)
  let op : ((Fin K × Fin K) × (Fin K × Fin K)) → Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ :=
    fun q ↦ creatOp K q.1.1 * creatOp K q.1.2 * annihOp K q.2.1 * annihOp K q.2.2
  let c : ((Fin K × Fin K) × (Fin K × Fin K)) → ℝ := fun q ↦ antiSymCoeff v q.1.1 q.1.2 q.2.1 q.2.2
  have hpart :
      twoParticleOp v = ∑ u : Fin 3 × Fin 3, ∑ q ∈ S.filter (fun q ↦ tag q = u), c q • op q := by
    rw [twoParticleOp_eq_sum_orderedPairs, ← Finset.sum_fiberwise_of_maps_to (g := tag)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  rw [hpart]; refine (mpoRankVec_sum_le Finset.univ _ k).trans ?_
  rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_three]
  have hreg : ∀ (p : Fin K × Fin K), (pairRegion m p = 0 → p.2.1 < m) ∧
      (pairRegion m p = 1 → p.1.1 < m ∧ m ≤ p.2.1) ∧ (pairRegion m p = 2 → m ≤ p.1.1) := fun p ↦ by
    by_cases h1 : p.2.1 < m <;> by_cases h2 : p.1.1 < m <;> simp [pairRegion, h1, h2] <;> omega
  have hmem : ∀ (u : Fin 3 × Fin 3) {q}, q ∈ S.filter (fun q ↦ tag q = u) →
      q.1.1 < q.1.2 ∧ q.2.1 < q.2.2 ∧ c q ≠ 0 ∧ pairRegion m q.1 = u.1 ∧ pairRegion m q.2 = u.2 :=
    fun u q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hqS, htag⟩
      rcases (Finset.mem_filter.mp hqS).2 with ⟨h12, h34, hne⟩
      rcases Prod.mk.inj htag with ⟨ht1, ht2⟩; exact ⟨h12, h34, hne, ht1, ht2⟩
  have hb00 : mpoRankVec (∑ q ∈ S.filter (fun q ↦ tag q = (0, 0)), c q • op q) k ≤ 1 := by
    refine (mpoRankVec_sum_rightKey_le k (S.filter (fun q ↦ tag q = (0, 0)))
      (fun _ ↦ ()) ({()} : Finset Unit) (fun _ _ ↦ Finset.mem_singleton_self _) c op
      (fun q ↦ creatL m q.1.1 * creatL m q.1.2 * annihL m q.2.1 * annihL m q.2.2) (fun _ ↦ 1)
      fun q hq ↦ ?_).trans_eq (by simp)
    rcases hmem (0, 0) hq with ⟨h12, h34, _, ht1, ht2⟩
    have h2m := (hreg q.1).1 ht1; have h4m := (hreg q.2).1 ht2; dsimp only [op]
    rw [creatOp_split_lt hm (lt_trans h12 h2m), creatOp_split_lt hm h2m,
      annihOp_split_lt hm (lt_trans h34 h4m), annihOp_split_lt hm h4m,
      splitKron_mul, splitKron_mul, splitKron_mul, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
  have hb22 : mpoRankVec (∑ q ∈ S.filter (fun q ↦ tag q = (2, 2)), c q • op q) k ≤ 1 := by
    refine (mpoRankVec_sum_leftKey_le k (S.filter (fun q ↦ tag q = (2, 2)))
      (fun _ ↦ ()) ({()} : Finset Unit) (fun _ _ ↦ Finset.mem_singleton_self _) c op (fun _ ↦ 1)
      (fun q ↦ creatR K m q.1.1 * creatR K m q.1.2 * annihR K m q.2.1 * annihR K m q.2.2)
      fun q hq ↦ ?_).trans_eq (by simp)
    rcases hmem (2, 2) hq with ⟨h12, h34, _, ht1, ht2⟩
    have hm1 := (hreg q.1).2.2 ht1; have hm3 := (hreg q.2).2.2 ht2; dsimp only [op]
    rw [creatOp_split_ge hm hm1, creatOp_split_ge hm (le_of_lt (lt_of_le_of_lt hm1 h12)),
      annihOp_split_ge hm hm3, annihOp_split_ge hm (le_of_lt (lt_of_le_of_lt hm3 h34)),
      splitKron_mul, splitKron_mul, splitKron_mul, parityOp_mul_self, Matrix.one_mul,
      parityOp_mul_self]
  let TR := (Finset.univ : Finset (Fin K)).filter fun j ↦ m ≤ j.1 ∧ j.1 < m + rR
  let TL := (Finset.univ : Finset (Fin K)).filter fun i ↦ i.1 < m ∧ m ≤ i.1 + rL
  have hTR : TR.card ≤ rR := card_interval_above_le m rR TR fun _ hx ↦ (Finset.mem_filter.mp hx).2
  have hTL : TL.card ≤ rL := card_interval_below_le m rL TL fun _ hx ↦ (Finset.mem_filter.mp hx).2
  have hb10 : mpoRankVec (∑ q ∈ S.filter (fun q ↦ tag q = (1, 0)), c q • op q) k ≤ rR := by
    refine (mpoRankVec_sum_rightKey_le k (S.filter (fun q ↦ tag q = (1, 0))) (fun q ↦ q.1.2) TR
      (fun q hq ↦ by
        rcases hmem (1, 0) hq with ⟨h12, h34, hne, ht1, ht2⟩
        rcases (hreg q.1).2.1 ht1 with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2,
          h10 q.1.1 q.1.2 q.2.1 q.2.2 hne h12 h34 h1 h2 ((hreg q.2).1 ht2)⟩)
      c op (fun q ↦ creatL m q.1.1 * parityOp m * annihL m q.2.1 * annihL m q.2.2) (creatR K m)
      fun q hq ↦ by
        rcases hmem (1, 0) hq with ⟨_, h34, _, ht1, ht2⟩
        rcases (hreg q.1).2.1 ht1 with ⟨h1, h2⟩; have h4 := (hreg q.2).1 ht2
        exact twoTerm_split_10 hm h1 h2 (lt_trans h34 h4) h4).trans hTR
  have hb01 : mpoRankVec (∑ q ∈ S.filter (fun q ↦ tag q = (0, 1)), c q • op q) k ≤ rR := by
    refine (mpoRankVec_sum_rightKey_le k (S.filter (fun q ↦ tag q = (0, 1))) (fun q ↦ q.2.2) TR
      (fun q hq ↦ by
        rcases hmem (0, 1) hq with ⟨h12, h34, hne, ht1, ht2⟩
        rcases (hreg q.2).2.1 ht2 with ⟨h3, h4⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4,
          h01 q.1.1 q.1.2 q.2.1 q.2.2 hne h12 h34 ((hreg q.1).1 ht1) h3 h4⟩)
      c op (fun q ↦ creatL m q.1.1 * creatL m q.1.2 * annihL m q.2.1 * parityOp m) (annihR K m)
      fun q hq ↦ by
        rcases hmem (0, 1) hq with ⟨h12, _, _, ht1, ht2⟩
        rcases (hreg q.2).2.1 ht2 with ⟨h3, h4⟩; have h2 := (hreg q.1).1 ht1
        exact twoTerm_split_01 hm (lt_trans h12 h2) h2 h3 h4).trans hTR
  have hb21 : mpoRankVec (∑ q ∈ S.filter (fun q ↦ tag q = (2, 1)), c q • op q) k ≤ rL := by
    refine (mpoRankVec_sum_leftKey_le k (S.filter (fun q ↦ tag q = (2, 1))) (fun q ↦ q.2.1) TL
      (fun q hq ↦ by
        rcases hmem (2, 1) hq with ⟨h12, h34, hne, ht1, ht2⟩
        rcases (hreg q.2).2.1 ht2 with ⟨h3, h4⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3,
          h21 q.1.1 q.1.2 q.2.1 q.2.2 hne h12 h34 ((hreg q.1).2.2 ht1) h3 h4⟩)
      c op (fun j ↦ annihL m j * parityOp m)
      (fun q ↦ creatR K m q.1.1 * creatR K m q.1.2 * annihR K m q.2.2) fun q hq ↦ by
        rcases hmem (2, 1) hq with ⟨h12, _, _, ht1, ht2⟩
        rcases (hreg q.2).2.1 ht2 with ⟨h3, h4⟩; have h1 := (hreg q.1).2.2 ht1
        exact twoTerm_split_21 hm h1 (le_of_lt (lt_of_le_of_lt h1 h12)) h3 h4).trans hTL
  have hb12 : mpoRankVec (∑ q ∈ S.filter (fun q ↦ tag q = (1, 2)), c q • op q) k ≤ rL := by
    refine (mpoRankVec_sum_leftKey_le k (S.filter (fun q ↦ tag q = (1, 2))) (fun q ↦ q.1.1) TL
      (fun q hq ↦ by
        rcases hmem (1, 2) hq with ⟨hij, h34, hne, ht1, ht2⟩
        rcases (hreg q.1).2.1 ht1 with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1,
          h12 q.1.1 q.1.2 q.2.1 q.2.2 hne hij h34 h1 h2 ((hreg q.2).2.2 ht2)⟩)
      c op (fun i ↦ creatL m i * parityOp m)
      (fun q ↦ creatR K m q.1.2 * annihR K m q.2.1 * annihR K m q.2.2) fun q hq ↦ by
        rcases hmem (1, 2) hq with ⟨_, h34, _, ht1, ht2⟩
        rcases (hreg q.1).2.1 ht1 with ⟨h1, h2⟩; have h3 := (hreg q.2).2.2 ht2
        exact twoTerm_split_12 hm h1 h2 h3 (le_of_lt (lt_of_le_of_lt h3 h34))).trans hTL
  let TordL := (Finset.univ : Finset (Fin K × Fin K)).filter
    fun p ↦ p.1 < p.2 ∧ p.2.1 < m ∧ m ≤ p.1.1 + pL
  let TordR := (Finset.univ : Finset (Fin K × Fin K)).filter
    fun p ↦ m ≤ p.1.1 ∧ p.1 < p.2 ∧ p.2.1 < m + qR
  have hTordL : TordL.card ≤ pL * (pL - 1) / 2 :=
    card_ordered_below_le m pL TordL fun _ hp ↦ (Finset.mem_filter.mp hp).2
  have hTordR : TordR.card ≤ qR * (qR - 1) / 2 :=
    card_ordered_above_le m qR TordR fun _ hp ↦ (Finset.mem_filter.mp hp).2
  have hb02 : mpoRankVec (∑ q ∈ S.filter (fun q ↦ tag q = (0, 2)), c q • op q) k ≤
      pL * (pL - 1) / 2 + qR * (qR - 1) / 2 := by
    let A := S.filter (fun q ↦ tag q = (0, 2))
    rw [← Finset.sum_filter_add_sum_filter_not A (fun q ↦ m ≤ q.1.1.1 + pL)]
    refine (mpoRankVec_add_le _ _ k).trans (Nat.add_le_add ?_ ?_)
    · refine (mpoRankVec_sum_leftKey_le k (A.filter fun q ↦ m ≤ q.1.1.1 + pL) Prod.fst TordL
        (fun q hq ↦ by
          rcases Finset.mem_filter.mp hq with ⟨hqA, hpL⟩
          rcases hmem (0, 2) hqA with ⟨h12, _, _, ht1, _⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12, (hreg q.1).1 ht1, hpL⟩)
        c op (fun p ↦ creatL m p.1 * creatL m p.2) (fun q ↦ annihR K m q.2.1 * annihR K m q.2.2)
        fun q hq ↦ by
          rcases hmem (0, 2) (Finset.mem_filter.mp hq).1 with ⟨h12, h34, _, ht1, ht2⟩
          have h2 := (hreg q.1).1 ht1; have h3 := (hreg q.2).2.2 ht2
          exact twoTerm_split_02 hm (lt_trans h12 h2) h2 h3
            (le_of_lt (lt_of_le_of_lt h3 h34))).trans hTordL
    · refine (mpoRankVec_sum_rightKey_le k (A.filter fun q ↦ ¬ (m ≤ q.1.1.1 + pL)) Prod.snd TordR
        (fun q hq ↦ by
          rcases Finset.mem_filter.mp hq with ⟨hqA, hnpL⟩
          rcases hmem (0, 2) hqA with ⟨h12, h34, hne, ht1, ht2⟩
          have h2 := (hreg q.1).1 ht1; have h3 := (hreg q.2).2.2 ht2
          have hqR := (h02 q.1.1 q.1.2 q.2.1 q.2.2 hne h12 h34 h2 h3).resolve_left hnpL
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3, h34, hqR⟩)
        c op (fun q ↦ creatL m q.1.1 * creatL m q.1.2) (fun p ↦ annihR K m p.1 * annihR K m p.2)
        fun q hq ↦ by
          rcases hmem (0, 2) (Finset.mem_filter.mp hq).1 with ⟨h12, h34, _, ht1, ht2⟩
          have h2 := (hreg q.1).1 ht1; have h3 := (hreg q.2).2.2 ht2
          exact twoTerm_split_02 hm (lt_trans h12 h2) h2 h3
            (le_of_lt (lt_of_le_of_lt h3 h34))).trans hTordR
  have hb20 : mpoRankVec (∑ q ∈ S.filter (fun q ↦ tag q = (2, 0)), c q • op q) k ≤
      pL * (pL - 1) / 2 + qR * (qR - 1) / 2 := by
    let A := S.filter (fun q ↦ tag q = (2, 0))
    rw [← Finset.sum_filter_add_sum_filter_not A (fun q ↦ m ≤ q.2.1.1 + pL)]
    refine (mpoRankVec_add_le _ _ k).trans (Nat.add_le_add ?_ ?_)
    · refine (mpoRankVec_sum_leftKey_le k (A.filter fun q ↦ m ≤ q.2.1.1 + pL) Prod.snd TordL
        (fun q hq ↦ by
          rcases Finset.mem_filter.mp hq with ⟨hqA, hpL⟩
          rcases hmem (2, 0) hqA with ⟨_, h34, _, _, ht2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h34, (hreg q.2).1 ht2, hpL⟩)
        c op (fun p ↦ annihL m p.1 * annihL m p.2) (fun q ↦ creatR K m q.1.1 * creatR K m q.1.2)
        fun q hq ↦ by
          rcases hmem (2, 0) (Finset.mem_filter.mp hq).1 with ⟨h12, h34, _, ht1, ht2⟩
          have h1 := (hreg q.1).2.2 ht1; have h4 := (hreg q.2).1 ht2
          exact twoTerm_split_20 hm h1 (le_of_lt (lt_of_le_of_lt h1 h12))
            (lt_trans h34 h4) h4).trans hTordL
    · refine (mpoRankVec_sum_rightKey_le k (A.filter fun q ↦ ¬ (m ≤ q.2.1.1 + pL)) Prod.fst TordR
        (fun q hq ↦ by
          rcases Finset.mem_filter.mp hq with ⟨hqA, hnpL⟩
          rcases hmem (2, 0) hqA with ⟨h12, h34, hne, ht1, ht2⟩
          have h1 := (hreg q.1).2.2 ht1; have h4 := (hreg q.2).1 ht2
          have hqR := (h20 q.1.1 q.1.2 q.2.1 q.2.2 hne h12 h34 h1 h4).resolve_left hnpL
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h12, hqR⟩)
        c op (fun q ↦ annihL m q.2.1 * annihL m q.2.2) (fun p ↦ creatR K m p.1 * creatR K m p.2)
        fun q hq ↦ by
          rcases hmem (2, 0) (Finset.mem_filter.mp hq).1 with ⟨h12, h34, _, ht1, ht2⟩
          have h1 := (hreg q.1).2.2 ht1; have h4 := (hreg q.2).1 ht2
          exact twoTerm_split_20 hm h1 (le_of_lt (lt_of_le_of_lt h1 h12))
            (lt_trans h34 h4) h4).trans hTordR
  have hb11 : mpoRankVec (∑ q ∈ S.filter (fun q ↦ tag q = (1, 1)), c q • op q) k ≤
      pL ^ 2 + qR ^ 2 := by
    let A := S.filter (fun q ↦ tag q = (1, 1))
    let TsqL := (Finset.univ : Finset (Fin K × Fin K)).filter
      fun p ↦ p.1.1 < m ∧ m ≤ p.1.1 + pL ∧ p.2.1 < m ∧ m ≤ p.2.1 + pL
    let TsqR := (Finset.univ : Finset (Fin K × Fin K)).filter
      fun p ↦ m ≤ p.1.1 ∧ p.1.1 < m + qR ∧ m ≤ p.2.1 ∧ p.2.1 < m + qR
    rw [← Finset.sum_filter_add_sum_filter_not A (fun q ↦ m ≤ q.1.1.1 + pL ∧ m ≤ q.2.1.1 + pL)]
    refine (mpoRankVec_add_le _ _ k).trans (Nat.add_le_add ?_ ?_)
    · refine (mpoRankVec_sum_leftKey_le k (A.filter fun q ↦ m ≤ q.1.1.1 + pL ∧ m ≤ q.2.1.1 + pL)
        (fun q ↦ (q.1.1, q.2.1)) TsqL
        (fun q hq ↦ by
          rcases Finset.mem_filter.mp hq with ⟨hqA, hpL1, hpL2⟩
          rcases hmem (1, 1) hqA with ⟨_, _, _, ht1, ht2⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ((hreg q.1).2.1 ht1).1, hpL1, ((hreg q.2).2.1 ht2).1, hpL2⟩)
        c op (fun p ↦ creatL m p.1 * parityOp m * annihL m p.2 * parityOp m)
        (fun q ↦ creatR K m q.1.2 * annihR K m q.2.2) fun q hq ↦ by
          rcases hmem (1, 1) (Finset.mem_filter.mp hq).1 with ⟨_, _, _, ht1, ht2⟩
          rcases (hreg q.1).2.1 ht1 with ⟨h1, h2⟩; rcases (hreg q.2).2.1 ht2 with ⟨h3, h4⟩
          exact twoTerm_split_11 hm h1 h2 h3 h4).trans
        (card_sq_below_le m pL TsqL fun _ hp ↦ (Finset.mem_filter.mp hp).2)
    · refine (mpoRankVec_sum_rightKey_le k
        (A.filter fun q ↦ ¬ (m ≤ q.1.1.1 + pL ∧ m ≤ q.2.1.1 + pL))
        (fun q ↦ (q.1.2, q.2.2)) TsqR
        (fun q hq ↦ by
          rcases Finset.mem_filter.mp hq with ⟨hqA, hnpL⟩
          rcases hmem (1, 1) hqA with ⟨h12, h34, hne, ht1, ht2⟩
          rcases (hreg q.1).2.1 ht1 with ⟨h1, h2⟩; rcases (hreg q.2).2.1 ht2 with ⟨h3, h4⟩
          rcases (h11 q.1.1 q.1.2 q.2.1 q.2.2 hne h12 h34 h1 h2 h3 h4).resolve_left hnpL with
            ⟨hqR1, hqR2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hqR1, h4, hqR2⟩)
        c op (fun q ↦ creatL m q.1.1 * parityOp m * annihL m q.2.1 * parityOp m)
        (fun p ↦ creatR K m p.1 * annihR K m p.2) fun q hq ↦ by
          rcases hmem (1, 1) (Finset.mem_filter.mp hq).1 with ⟨_, _, _, ht1, ht2⟩
          rcases (hreg q.1).2.1 ht1 with ⟨h1, h2⟩; rcases (hreg q.2).2.1 ht2 with ⟨h3, h4⟩
          exact twoTerm_split_11 hm h1 h2 h3 h4).trans
        (card_sq_above_le m qR TsqR fun _ hp ↦ (Finset.mem_filter.mp hp).2)
  have hdpL : 2 * (pL * (pL - 1) / 2) = pL * (pL - 1) := Nat.mul_div_cancel' (two_dvd_mul_pred pL)
  have hdqR : 2 * (qR * (qR - 1) / 2) = qR * (qR - 1) := Nat.mul_div_cancel' (two_dvd_mul_pred qR)
  omega

/-- General MPO rank bound for a two-particle operator (Theorem `thm:opranks`(i)):
`maxMpoRank (twoParticleOp v) ≤ (K ^ 2 + 3 * K) / 2 + 2`. -/
theorem maxMpoRank_twoParticleOp_le {K : ℕ} (v : Fin K → Fin K → Fin K → Fin K → ℝ) :
    maxMpoRank (twoParticleOp v) ≤ (K ^ 2 + 3 * K) / 2 + 2 := by
  rw [maxMpoRank_le_iff]; intro k; let m := k.1 + 1; let s := min m (K - m)
  have hmain : mpoRankVec (twoParticleOp v) k ≤ 2 + 2 * K + s * (s - 1) + s ^ 2 := by
    by_cases hle : m ≤ K - m
    · have hu := mpoRankVec_twoParticle_unified_le v k (K - m) m m 0
        (by intros; omega) (by intros; omega) (by intros; omega) (by intros; omega)
        (by intros; exact Or.inl (by omega)) (by intros; exact Or.inl (by omega))
        (by intros; exact Or.inl ⟨by omega, by omega⟩)
      have hs : s = m := min_eq_left hle
      rw [hs]; simp only [Nat.zero_mul, Nat.zero_pow (by decide : 0 < 2), add_zero] at hu; omega
    · have hu := mpoRankVec_twoParticle_unified_le v k (K - m) m 0 (K - m)
        (by intros; omega) (by intros; omega) (by intros; omega) (by intros; omega)
        (by intros; exact Or.inr (by omega)) (by intros; exact Or.inr (by omega))
        (by intros; exact Or.inr ⟨by omega, by omega⟩)
      have hs : s = K - m := min_eq_right (by omega)
      rw [hs]; simp only [Nat.zero_mul, Nat.zero_pow (by decide : 0 < 2), add_zero] at hu; omega
  have h2s : 2 * s ≤ K := by omega
  have hquad : 2 * (s * (s - 1) + s ^ 2 + 2 * K) ≤ K ^ 2 + 3 * K := by
    rcases Nat.eq_zero_or_pos s with hs0 | hspos
    · rw [hs0]; nlinarith
    · zify [show 1 ≤ s from hspos] at h2s ⊢; nlinarith
  omega

/-- Real-valued form of the general two-particle MPO rank bound (Theorem `thm:opranks`(i)):
`(maxMpoRank (twoParticleOp v) : ℝ) ≤ (K : ℝ) ^ 2 / 2 + 3 * (K : ℝ) / 2 + 2`. -/
theorem maxMpoRank_twoParticleOp_le_real {K : ℕ} (v : Fin K → Fin K → Fin K → Fin K → ℝ) :
    (maxMpoRank (twoParticleOp v) : ℝ) ≤ (K : ℝ) ^ 2 / 2 + 3 * (K : ℝ) / 2 + 2 := by
  have heven : 2 ∣ K ^ 2 + 3 * K := by
    rcases Nat.even_or_odd K with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨2 * r ^ 2 + 3 * r, by ring⟩
    · exact ⟨2 * r ^ 2 + 5 * r + 2, by ring⟩
  have h2R : (2 : ℝ) * (((K ^ 2 + 3 * K) / 2 : ℕ) : ℝ) = (K : ℝ) ^ 2 + 3 * (K : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' heven
  have hcast : (((K ^ 2 + 3 * K) / 2 + 2 : ℕ) : ℝ) = (K : ℝ) ^ 2 / 2 + 3 * (K : ℝ) / 2 + 2 := by
    push_cast; linarith
  exact (Nat.cast_le.mpr (maxMpoRank_twoParticleOp_le v)).trans_eq hcast

/-- Theorem `thm:opranks`(i) for two-particle operators: for `K ≥ 1`, `twoParticleOp v` admits an
MPO representation of rank at most `(K ^ 2 + 3 * K) / 2 + 2`. -/
theorem twoParticleOp_hasMpoRep {K : ℕ} (hK : 1 ≤ K) (v : Fin K → Fin K → Fin K → Fin K → ℝ) :
    HasMpoRep (twoParticleOp v) ((K ^ 2 + 3 * K) / 2 + 2) :=
  (hasMpoRep_iff_maxMpoRank_le hK _ _).mpr (maxMpoRank_twoParticleOp_le v)

end GeneralRankBounds

/-! ### 3. Banded One- and Two-Particle MPO Rank Bounds (Theorem `thm:opranks`(ii)) and Erratum 1 -/

section BandedRankBounds

private lemma banded_bounds_of_antiSymCoeff_ne_zero {K dtilde : ℕ}
    {v : Fin K → Fin K → Fin K → Fin K → ℝ}
    (hv : ∀ i j k l : Fin K,
      (dtilde : ℤ) < max |(i : ℤ) - j| (max |(i : ℤ) - k| (max |(i : ℤ) - l|
        (max |(j : ℤ) - k| (max |(j : ℤ) - l| |(k : ℤ) - l|)))) →
      v i j k l = 0)
    {i j a b : Fin K} (hne : antiSymCoeff v i j a b ≠ 0) :
    ((i : ℤ) - j ≤ dtilde ∧ (j : ℤ) - i ≤ dtilde) ∧
    ((i : ℤ) - a ≤ dtilde ∧ (a : ℤ) - i ≤ dtilde) ∧
    ((i : ℤ) - b ≤ dtilde ∧ (b : ℤ) - i ≤ dtilde) ∧
    ((j : ℤ) - a ≤ dtilde ∧ (a : ℤ) - j ≤ dtilde) ∧
    ((j : ℤ) - b ≤ dtilde ∧ (b : ℤ) - j ≤ dtilde) ∧
    ((a : ℤ) - b ≤ dtilde ∧ (b : ℤ) - a ≤ dtilde) := by
  have hbnd : ∀ x y z w : Fin K, v x y z w ≠ 0 →
      |(x : ℤ) - y| ≤ dtilde ∧ |(x : ℤ) - z| ≤ dtilde ∧ |(x : ℤ) - w| ≤ dtilde ∧
      |(y : ℤ) - z| ≤ dtilde ∧ |(y : ℤ) - w| ≤ dtilde ∧ |(z : ℤ) - w| ≤ dtilde := by
    intro x y z w hnz; by_contra hnot; apply hnz; apply hv
    simp only [not_and_or, not_le, lt_max_iff] at hnot ⊢; tauto
  have habs : |(i : ℤ) - j| ≤ dtilde ∧ |(i : ℤ) - a| ≤ dtilde ∧ |(i : ℤ) - b| ≤ dtilde ∧
      |(j : ℤ) - a| ≤ dtilde ∧ |(j : ℤ) - b| ≤ dtilde ∧ |(a : ℤ) - b| ≤ dtilde := by
    by_cases h1 : v i j a b ≠ 0
    · exact hbnd i j a b h1
    · by_cases h2 : v j i a b ≠ 0
      · have h := hbnd j i a b h2
        exact ⟨by rw [abs_sub_comm]; exact h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.1, h.2.2.1,
          h.2.2.2.2.2⟩
      · by_cases h3 : v i j b a ≠ 0
        · have h := hbnd i j b a h3
          exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.2.1, h.2.2.2.1,
            by rw [abs_sub_comm]; exact h.2.2.2.2.2⟩
        · by_cases h4 : v j i b a ≠ 0
          · have h := hbnd j i b a h4
            exact ⟨by rw [abs_sub_comm]; exact h.1, h.2.2.2.2.1, h.2.2.2.1, h.2.2.1, h.2.1,
              by rw [abs_sub_comm]; exact h.2.2.2.2.2⟩
          · exfalso; apply hne; push Not at h1 h2 h3 h4; rw [antiSymCoeff, h1, h2, h3, h4]; ring
  simp only [abs_sub_le_iff] at habs
  exact habs

/-- Banded MPO rank bound for a one-particle operator (Theorem `thm:opranks`(ii)): if `t i j = 0`
whenever `d < |(i : ℤ) - j|`, then `maxMpoRank (oneParticleOp t) ≤ 2 * d + 2`. -/
theorem maxMpoRank_oneParticleOp_banded_le {K d : ℕ} (t : Fin K → Fin K → ℝ)
    (ht : ∀ i j : Fin K, (d : ℤ) < |(i : ℤ) - j| → t i j = 0) :
    maxMpoRank (oneParticleOp t) ≤ 2 * d + 2 := by
  rw [maxMpoRank_le_iff]
  intro k
  let m := k.1 + 1
  have hm : m ≤ K := by omega
  have hbound : mpoRankVec (oneParticleOp t) k ≤ 2 + d + d := by
    refine mpoRankVec_oneParticleOp_split_le t k (fun S hS ↦ ?_) (fun S hS ↦ ?_)
    · let T := (Finset.univ : Finset (Fin K)).filter fun i ↦ i.1 < m ∧ m ≤ i.1 + d
      refine (mpoRankVec_sum_leftKey_le k S Prod.fst T (fun p hp ↦ ?_)
        (fun p ↦ t p.1 p.2) (fun p ↦ creatOp K p.1 * annihOp K p.2)
        (fun i ↦ creatL m i * parityOp m) (fun p ↦ annihR K m p.2)
        (fun p hp ↦ oneTerm_split_LR hm (hS p hp).2.1 (hS p hp).2.2)).trans
        (card_interval_below_le m d T fun _ hx ↦ (Finset.mem_filter.mp hx).2)
      rcases hS p hp with ⟨hne, hi, hj⟩
      have hle : |(p.1 : ℤ) - p.2| ≤ d := by
        by_contra hgt; push Not at hgt; exact hne (ht p.1 p.2 hgt)
      rw [abs_sub_le_iff] at hle
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, by omega⟩
    · let T := (Finset.univ : Finset (Fin K)).filter fun j ↦ j.1 < m ∧ m ≤ j.1 + d
      refine (mpoRankVec_sum_leftKey_le k S Prod.snd T (fun p hp ↦ ?_)
        (fun p ↦ t p.1 p.2) (fun p ↦ creatOp K p.1 * annihOp K p.2)
        (fun j ↦ parityOp m * annihL m j) (fun p ↦ creatR K m p.1)
        (fun p hp ↦ oneTerm_split_RL hm (hS p hp).2.1 (hS p hp).2.2)).trans
        (card_interval_below_le m d T fun _ hx ↦ (Finset.mem_filter.mp hx).2)
      rcases hS p hp with ⟨hne, hi, hj⟩
      have hle : |(p.1 : ℤ) - p.2| ≤ d := by
        by_contra hgt; push Not at hgt; exact hne (ht p.1 p.2 hgt)
      rw [abs_sub_le_iff] at hle
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, by omega⟩
  omega

/-- Theorem `thm:opranks`(ii) for banded one-particle operators: for `K ≥ 1`, if `t i j = 0`
whenever `d < |(i : ℤ) - j|`, then `oneParticleOp t` admits an MPO representation of rank at most
`2 * d + 2`. -/
theorem oneParticleOp_banded_hasMpoRep {K d : ℕ} (hK : 1 ≤ K) (t : Fin K → Fin K → ℝ)
    (ht : ∀ i j : Fin K, (d : ℤ) < |(i : ℤ) - j| → t i j = 0) :
    HasMpoRep (oneParticleOp t) (2 * d + 2) :=
  (hasMpoRep_iff_maxMpoRank_le hK _ _).mpr (maxMpoRank_oneParticleOp_banded_le t ht)

/-- Banded MPO rank bound for a two-particle operator (Theorem `thm:opranks`(ii)): for `dtilde ≥ 1`,
if `v i j k l = 0` whenever the maximum pairwise orbital index difference exceeds `dtilde`, then
`maxMpoRank (twoParticleOp v)` is at most `dtilde ^ 2 + 3 * dtilde - 1` (for `dtilde` odd) or
`dtilde ^ 2 + 3 * dtilde - 2` (for `dtilde` even). -/
theorem maxMpoRank_twoParticleOp_banded_le {K dtilde : ℕ} (hd : 1 ≤ dtilde)
    (v : Fin K → Fin K → Fin K → Fin K → ℝ)
    (hv : ∀ i j k l : Fin K,
      (dtilde : ℤ) < max |(i : ℤ) - j| (max |(i : ℤ) - k| (max |(i : ℤ) - l|
        (max |(j : ℤ) - k| (max |(j : ℤ) - l| |(k : ℤ) - l|)))) →
      v i j k l = 0) :
    maxMpoRank (twoParticleOp v) ≤
      if Odd dtilde then dtilde ^ 2 + 3 * dtilde - 1 else dtilde ^ 2 + 3 * dtilde - 2 := by
  rw [maxMpoRank_le_iff]
  intro k
  let p := dtilde / 2
  let q := dtilde - p
  have hpq : p + q = dtilde := Nat.add_sub_of_le (Nat.div_le_self dtilde 2)
  have hu := mpoRankVec_twoParticle_unified_le v k (dtilde - 1) (dtilde - 1) p q
    (fun i j a b hne _ hab hi hj hb ↦ by
      have hbd := banded_bounds_of_antiSymCoeff_ne_zero hv hne
      have hab' : a.1 < b.1 := hab; omega)
    (fun i j a b hne hij _ hj ha hb ↦ by
      have hbd := banded_bounds_of_antiSymCoeff_ne_zero hv hne
      have hij' : i.1 < j.1 := hij; omega)
    (fun i j a b hne hij _ hi ha hb ↦ by
      have hbd := banded_bounds_of_antiSymCoeff_ne_zero hv hne
      have hij' : i.1 < j.1 := hij; omega)
    (fun i j a b hne _ hab hi hj ha ↦ by
      have hbd := banded_bounds_of_antiSymCoeff_ne_zero hv hne
      have hab' : a.1 < b.1 := hab; omega)
    (fun i j a b hne _ _ hj ha ↦ by
      have hbd := banded_bounds_of_antiSymCoeff_ne_zero hv hne
      by_cases hp' : k.1 + 1 ≤ i.1 + p
      · exact Or.inl hp'
      · exact Or.inr (by omega))
    (fun i j a b hne _ _ hi hb ↦ by
      have hbd := banded_bounds_of_antiSymCoeff_ne_zero hv hne
      by_cases hp' : k.1 + 1 ≤ a.1 + p
      · exact Or.inl hp'
      · exact Or.inr (by omega))
    (fun i j a b hne _ _ hi hj ha hb ↦ by
      have hbd := banded_bounds_of_antiSymCoeff_ne_zero hv hne
      by_cases hia : k.1 + 1 ≤ i.1 + p ∧ k.1 + 1 ≤ a.1 + p
      · exact Or.inl hia
      · exact Or.inr (by omega))
  rcases Nat.even_or_odd dtilde with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hnot : ¬ Odd (r + r) := by rw [Nat.not_odd_iff_even]; exact ⟨r, rfl⟩
    rw [ite_eq_right hnot]
    have hp_val : p = r := by dsimp [p]; omega
    have hq_val : q = r := by dsimp [q]; omega
    rw [hp_val, hq_val] at hu
    have hr : 1 ≤ r := by omega
    have hsub : 2 ≤ (r + r) ^ 2 + 3 * (r + r) := by nlinarith
    zify [hr, hd, hsub] at hu ⊢; nlinarith
  · have hodd : Odd (2 * r + 1) := ⟨r, rfl⟩
    rw [ite_eq_left hodd]
    have hp_val : p = r := by dsimp [p]; omega
    have hq_val : q = r + 1 := by dsimp [q]; omega
    rw [hp_val, hq_val] at hu
    simp only [Nat.add_sub_cancel] at hu
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · norm_num at hu ⊢; exact hu
    · have hsub : 1 ≤ (2 * r + 1) ^ 2 + 3 * (2 * r + 1) := by omega
      zify [hr, hd, hsub] at hu ⊢; nlinarith

/-- Theorem `thm:opranks`(ii) for banded two-particle operators: for `K ≥ 1` and `dtilde ≥ 1`, if
`v i j k l = 0` whenever the maximum pairwise orbital index difference exceeds `dtilde`, then
`twoParticleOp v` admits an MPO representation of rank at most `dtilde ^ 2 + 3 * dtilde - 1`
(for `dtilde` odd) or `dtilde ^ 2 + 3 * dtilde - 2` (for `dtilde` even). -/
theorem twoParticleOp_banded_hasMpoRep {K dtilde : ℕ} (hK : 1 ≤ K) (hd : 1 ≤ dtilde)
    (v : Fin K → Fin K → Fin K → Fin K → ℝ)
    (hv : ∀ i j k l : Fin K,
      (dtilde : ℤ) < max |(i : ℤ) - j| (max |(i : ℤ) - k| (max |(i : ℤ) - l|
        (max |(j : ℤ) - k| (max |(j : ℤ) - l| |(k : ℤ) - l|)))) →
      v i j k l = 0) :
    HasMpoRep (twoParticleOp v)
      (if Odd dtilde then dtilde ^ 2 + 3 * dtilde - 1 else dtilde ^ 2 + 3 * dtilde - 2) :=
  (hasMpoRep_iff_maxMpoRank_le hK _ _).mpr (maxMpoRank_twoParticleOp_banded_le hd v hv)

/-- Erratum 1 (`dtilde = 0`): if `v i j k l = 0` whenever any pairwise index difference exceeds `0`
(i.e. whenever `i, j, k, l` are not all equal), then `twoParticleOp v = 0` by nilpotency
`creatOp K i * creatOp K i = 0`. -/
theorem twoParticleOp_eq_zero_of_band_zero {K : ℕ} (v : Fin K → Fin K → Fin K → Fin K → ℝ)
    (hv : ∀ i j k l : Fin K,
      (0 : ℤ) < max |(i : ℤ) - j| (max |(i : ℤ) - k| (max |(i : ℤ) - l|
        (max |(j : ℤ) - k| (max |(j : ℤ) - l| |(k : ℤ) - l|)))) →
      v i j k l = 0) :
    twoParticleOp v = 0 := by
  rw [twoParticleOp_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
    Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases heq : i = j ∧ j = k ∧ k = l
  · rcases heq with ⟨rfl, _, _⟩
    rw [creatOp_mul_self, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
  · have hpos : (0 : ℤ) < max |(i : ℤ) - j| (max |(i : ℤ) - k| (max |(i : ℤ) - l|
        (max |(j : ℤ) - k| (max |(j : ℤ) - l| |(k : ℤ) - l|)))) := by
      by_contra hle
      simp only [not_lt, max_le_iff, abs_nonpos_iff, sub_eq_zero] at hle
      exact heq ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
    rw [hv i j k l hpos, zero_smul]

/-- For `dtilde = 0`, any zero-bandwidth two-particle operator has exact maximum MPO rank `0`. -/
theorem maxMpoRank_twoParticleOp_band_zero {K : ℕ} (v : Fin K → Fin K → Fin K → Fin K → ℝ)
    (hv : ∀ i j k l : Fin K,
      (0 : ℤ) < max |(i : ℤ) - j| (max |(i : ℤ) - k| (max |(i : ℤ) - l|
        (max |(j : ℤ) - k| (max |(j : ℤ) - l| |(k : ℤ) - l|)))) →
      v i j k l = 0) :
    maxMpoRank (twoParticleOp v) = 0 := by
  rw [twoParticleOp_eq_zero_of_band_zero v hv, maxMpoRank_zero]

/-- Explicit counterexample witnessing Erratum 1 (`thm:opranks`(ii) at `dtilde = 0`): on `K = 2`
orbitals with the nonzero diagonal coefficient `v i j k l = if i = j ∧ j = k ∧ k = l then 1 else 0`,
`v` satisfies the `dtilde = 0` bandwidth condition and `maxMpoRank (twoParticleOp v) = 0`, whereas
the paper's even-`dtilde` formula `(dtilde : ℤ)^2 + 3 * dtilde - 2` evaluates to `-2 < 0`. -/
theorem erratum_thm_opranks_d_tilde_zero :
    let K := 2
    let dtilde : ℤ := 0
    let v : Fin K → Fin K → Fin K → Fin K → ℝ :=
      fun i j k l ↦ if i = j ∧ j = k ∧ k = l then 1 else 0
    (∀ i j k l : Fin K,
      dtilde < max |(i : ℤ) - j| (max |(i : ℤ) - k| (max |(i : ℤ) - l|
        (max |(j : ℤ) - k| (max |(j : ℤ) - l| |(k : ℤ) - l|)))) →
      v i j k l = 0) ∧
    Even dtilde ∧
    maxMpoRank (twoParticleOp v) = 0 ∧
    dtilde ^ 2 + 3 * dtilde - 2 < (maxMpoRank (twoParticleOp v) : ℤ) := by
  intro K dtilde v
  have hv : ∀ i j k l : Fin K,
      dtilde < max |(i : ℤ) - j| (max |(i : ℤ) - k| (max |(i : ℤ) - l|
        (max |(j : ℤ) - k| (max |(j : ℤ) - l| |(k : ℤ) - l|)))) →
      v i j k l = 0 := by
    intro i j k l hgt
    have hnot : ¬ (i = j ∧ j = k ∧ k = l) := by
      rintro ⟨rfl, rfl, rfl⟩
      simp [dtilde] at hgt
    exact ite_eq_right hnot
  have hrank : maxMpoRank (twoParticleOp v) = 0 := maxMpoRank_twoParticleOp_band_zero v hv
  refine ⟨hv, ⟨0, rfl⟩, hrank, ?_⟩
  rw [hrank]
  norm_num [dtilde]

end BandedRankBounds

end Papers.arxiv_2604_16118
