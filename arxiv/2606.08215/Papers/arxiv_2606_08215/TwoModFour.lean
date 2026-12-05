module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Korbelář, Jiří Tolar, "Structure
   of Clifford groups of composite finite quantum systems", arXiv:2606.08215 (v1),
   https://arxiv.org/abs/2606.08215. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08215.ExactSequences
public import Papers.arxiv_2606_08215.OddOrderSplitting
public import Papers.arxiv_2606_08215.QubitSplitting
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Splitting of Composite Clifford Exact Sequences for Dimension $N \equiv 2 \pmod{4}$

This module formalizes Theorem 6.2 (`\label{main_theorem_2}`) of Section 6 of
`arXiv:2606.08215v1`: whenever the total Hilbert-space dimension $N = \prod_{i=1}^k d_i$
satisfies $N \equiv 2 \pmod{4}$, both the linear Clifford exact sequence
$1 \to \mathcal{H}_d \to \mathcal{C}_d \to \mathrm{Sp}_d \to 1$ and the projective Clifford
exact sequence
$1 \to \overline{\mathcal{H}}_d \to \overline{\mathcal{C}}_d \to \mathrm{Sp}_d \to 1$
split on the right (standard Lean axioms only).

## Main declarations

* `Papers.«arxiv-2606.08215».consTwoMultiIdxEquiv`,
  `Papers.«arxiv-2606.08215».consTwoTensorUnit`: qubit-prepended tensor product on unitary
  operators over `MultiIdx (Fin.cons 2 m)`.
* `Papers.«arxiv-2606.08215».consTwoCliffordSplitting`: explicit right splitting of
  `cliffordExtension (Fin.cons 2 m)` when all tail dimensions $m_j$ are odd.
* `Papers.«arxiv-2606.08215».two_mod_four_exists_addEquiv_consTwo`: CRT factorization of the
  configuration space $\bigoplus_i \mathbb{Z}_{d_i}$ into $\mathbb{Z}_2 \oplus \bigoplus_j
  \mathbb{Z}_{m_j}$ with odd $m_j$ when $\prod_i d_i \equiv 2 \pmod{4}$.
* `Papers.«arxiv-2606.08215».two_mod_four_nonempty_cliffordSplitting`,
  `Papers.«arxiv-2606.08215».two_mod_four_nonempty_projCliffordSplitting`,
  `Papers.«arxiv-2606.08215».two_mod_four_nonempty_splittings`: Theorem 6.2
  (`\label{main_theorem_2}`).

## Source correspondence

* `arXiv:2606.08215v1`, Section 6 (lines 1072–1110): Theorem 6.2 (`\label{main_theorem_2}`).
-/

public section

namespace Papers.arxiv_2606_08215

open scoped Kronecker Matrix

/-! ### Qubit-prepended tensor product and Weyl factorization -/

/-- Canonical index bijection `MultiIdx ![2] × MultiIdx m ≃ MultiIdx (Fin.cons 2 m)`. -/
def consTwoMultiIdxEquiv {n : ℕ} (m : Fin n → ℕ) :
    MultiIdx ![2] × MultiIdx m ≃ MultiIdx (Fin.cons 2 m) where
  toFun p := Fin.cons (p.1 0) p.2
  invFun x := (fun i ↦ Fin.cast (by fin_cases i; rfl) (x 0), Fin.tail x)
  left_inv p := Prod.ext (funext fun i ↦ by fin_cases i; rfl) (funext fun _ ↦ rfl)
  right_inv x := funext fun j ↦ Fin.cases (Fin.ext rfl) (fun _ ↦ rfl) j

/-- Head evaluation of `consTwoMultiIdxEquiv`. -/
@[simp] theorem consTwoMultiIdxEquiv_apply_zero {n : ℕ} (m : Fin n → ℕ)
    (p : MultiIdx ![2] × MultiIdx m) : consTwoMultiIdxEquiv m p 0 = p.1 0 := by rfl

/-- Tail evaluation of `consTwoMultiIdxEquiv`. -/
@[simp] theorem consTwoMultiIdxEquiv_apply_succ {n : ℕ} (m : Fin n → ℕ)
    (p : MultiIdx ![2] × MultiIdx m) (j : Fin n) :
    consTwoMultiIdxEquiv m p j.succ = p.2 j := by rfl

/-- First-component evaluation of `(consTwoMultiIdxEquiv m).symm`. -/
@[simp] theorem consTwoMultiIdxEquiv_symm_fst_apply {n : ℕ} (m : Fin n → ℕ)
    (x : MultiIdx (Fin.cons 2 m)) (i : Fin 1) :
    ((consTwoMultiIdxEquiv m).symm x).1 i = Fin.cast (by fin_cases i; rfl) (x 0) := by rfl

/-- Second-component evaluation of `(consTwoMultiIdxEquiv m).symm`. -/
@[simp] theorem consTwoMultiIdxEquiv_symm_snd_apply {n : ℕ} (m : Fin n → ℕ)
    (x : MultiIdx (Fin.cons 2 m)) (j : Fin n) :
    ((consTwoMultiIdxEquiv m).symm x).2 j = x j.succ := by rfl

private lemma reindex_consTwo_mul {α β : Type*} [Fintype α] [Fintype β]
    (σ : α ≃ β) (A B : Matrix α α ℂ) :
    Matrix.reindex σ σ (A * B) = Matrix.reindex σ σ A * Matrix.reindex σ σ B := by
  ext y₁ y₂
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv σ.symm _ _ fun _ ↦ rfl).symm

private lemma reindex_consTwo_one {α β : Type*} [DecidableEq α] [DecidableEq β] (σ : α ≃ β) :
    Matrix.reindex σ σ (1 : Matrix α α ℂ) = 1 := by
  ext y₁ y₂
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply, σ.symm.apply_eq_iff_eq]

private lemma reindex_consTwo_conjTranspose {α β : Type*} (σ : α ≃ β) (A : Matrix α α ℂ) :
    (Matrix.reindex σ σ A)ᴴ = Matrix.reindex σ σ Aᴴ :=
  Matrix.conjTranspose_submatrix A σ.symm σ.symm

private lemma reindex_consTwo_smul {α β : Type*} (σ : α ≃ β) (c : ℂ) (A : Matrix α α ℂ) :
    Matrix.reindex σ σ (c • A) = c • Matrix.reindex σ σ A := by
  ext y₁ y₂; simp

/-- Tensor product of unitary operators on `MultiIdx ![2]` and `MultiIdx m` reindexed onto
`MultiIdx (Fin.cons 2 m)`. -/
def consTwoTensorUnit {n : ℕ} (m : Fin n → ℕ)
    (U₂ : Matrix.unitaryGroup (MultiIdx ![2]) ℂ)
    (U₁ : Matrix.unitaryGroup (MultiIdx m) ℂ) :
    Matrix.unitaryGroup (MultiIdx (Fin.cons 2 m)) ℂ :=
  ⟨Matrix.reindex (consTwoMultiIdxEquiv m) (consTwoMultiIdxEquiv m) (U₂.1 ⊗ₖ U₁.1), by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      reindex_consTwo_conjTranspose, ← reindex_consTwo_mul, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul]
    have h2 : U₂.1ᴴ * U₂.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U₂
    have h1 : U₁.1ᴴ * U₁.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U₁
    rw [h2, h1, Matrix.one_kronecker_one, reindex_consTwo_one]⟩

/-- Underlying matrix of `consTwoTensorUnit`. -/
theorem consTwoTensorUnit_val {n : ℕ} (m : Fin n → ℕ)
    (U₂ : Matrix.unitaryGroup (MultiIdx ![2]) ℂ)
    (U₁ : Matrix.unitaryGroup (MultiIdx m) ℂ) :
    (consTwoTensorUnit m U₂ U₁).1 =
      Matrix.reindex (consTwoMultiIdxEquiv m) (consTwoMultiIdxEquiv m) (U₂.1 ⊗ₖ U₁.1) := by
  rfl

/-- `consTwoTensorUnit` preserves identity elements. -/
@[simp] theorem consTwoTensorUnit_one {n : ℕ} (m : Fin n → ℕ) :
    consTwoTensorUnit m 1 1 = 1 :=
  Subtype.ext (by
    simp only [consTwoTensorUnit_val, Submonoid.coe_one, Matrix.one_kronecker_one,
      reindex_consTwo_one])

/-- `consTwoTensorUnit` preserves multiplication in each factor. -/
@[simp] theorem consTwoTensorUnit_mul {n : ℕ} (m : Fin n → ℕ)
    (U₂ V₂ : Matrix.unitaryGroup (MultiIdx ![2]) ℂ)
    (U₁ V₁ : Matrix.unitaryGroup (MultiIdx m) ℂ) :
    consTwoTensorUnit m (U₂ * V₂) (U₁ * V₁) =
      consTwoTensorUnit m U₂ U₁ * consTwoTensorUnit m V₂ V₁ :=
  Subtype.ext (by
    simp only [consTwoTensorUnit_val, Submonoid.coe_mul, Matrix.mul_kronecker_mul,
      reindex_consTwo_mul])

/-- `consTwoTensorUnit` commutes with inversion. -/
@[simp] theorem consTwoTensorUnit_inv {n : ℕ} (m : Fin n → ℕ)
    (U₂ : Matrix.unitaryGroup (MultiIdx ![2]) ℂ)
    (U₁ : Matrix.unitaryGroup (MultiIdx m) ℂ) :
    (consTwoTensorUnit m U₂ U₁)⁻¹ = consTwoTensorUnit m U₂⁻¹ U₁⁻¹ := by
  apply mul_left_cancel (a := consTwoTensorUnit m U₂ U₁)
  rw [mul_inv_cancel, ← consTwoTensorUnit_mul, mul_inv_cancel, mul_inv_cancel,
    consTwoTensorUnit_one]

/-- Scalar unitaries distribute across the left factor of `consTwoTensorUnit`. -/
theorem consTwoTensorUnit_scalar_left {n : ℕ} (m : Fin n → ℕ) (z : unitary ℂ)
    (U₂ : Matrix.unitaryGroup (MultiIdx ![2]) ℂ)
    (U₁ : Matrix.unitaryGroup (MultiIdx m) ℂ) :
    consTwoTensorUnit m (scalarUnit _ z * U₂) U₁ =
      scalarUnit (MultiIdx (Fin.cons 2 m)) z * consTwoTensorUnit m U₂ U₁ :=
  Subtype.ext (by
    simp only [consTwoTensorUnit_val, Submonoid.coe_mul, scalarUnit_val, smul_mul_assoc,
      one_mul, Matrix.smul_kronecker, reindex_consTwo_smul])

/-- Scalar unitaries distribute across the right factor of `consTwoTensorUnit`. -/
theorem consTwoTensorUnit_scalar_right {n : ℕ} (m : Fin n → ℕ) (z : unitary ℂ)
    (U₂ : Matrix.unitaryGroup (MultiIdx ![2]) ℂ)
    (U₁ : Matrix.unitaryGroup (MultiIdx m) ℂ) :
    consTwoTensorUnit m U₂ (scalarUnit _ z * U₁) =
      scalarUnit (MultiIdx (Fin.cons 2 m)) z * consTwoTensorUnit m U₂ U₁ :=
  Subtype.ext (by
    simp only [consTwoTensorUnit_val, Submonoid.coe_mul, scalarUnit_val, smul_mul_assoc,
      one_mul, Matrix.kronecker_smul, reindex_consTwo_smul])

/-- Weyl operators factor across `consTwoTensorUnit`. -/
theorem weylOp_consTwo {n : ℕ} (m : Fin n → ℕ) [∀ j, NeZero (m j)]
    (a₂ b₂ : Fin 1 → ℤ) (a₁ b₁ : Fin n → ℤ) :
    consTwoTensorUnit m (weylOp ![2] a₂ b₂) (weylOp m a₁ b₁) =
      weylOp (Fin.cons 2 m) (Fin.cons (a₂ 0) a₁) (Fin.cons (b₂ 0) b₁) := by
  apply Subtype.ext; ext x y
  rw [consTwoTensorUnit_val, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kronecker_apply, weylOp_def, weylOp_def, weylOp_def, kronUnit_val, kronUnit_val,
    kronUnit_val, kronProd_apply, kronProd_apply, kronProd_apply, Fin.prod_univ_one,
    Fin.prod_univ_succ]
  simp only [Matrix.vecCons, Fin.cons_zero, Fin.cons_succ]
  rfl

private lemma weylOp_eq_consTwoTensorUnit {n : ℕ} (m : Fin n → ℕ) [∀ j, NeZero (m j)]
    (a b : Fin (n + 1) → ℤ) :
    weylOp (Fin.cons 2 m) a b =
      consTwoTensorUnit m (weylOp ![2] ![a 0] ![b 0])
        (weylOp m (Fin.tail a) (Fin.tail b)) := by
  rw [weylOp_consTwo]
  congr 1 <;> exact (Fin.cons_self_tail _).symm

private lemma consTwoTensorUnit_mem_heisenbergGroup {n : ℕ} (m : Fin n → ℕ) [∀ j, NeZero (m j)]
    {U₂ : Matrix.unitaryGroup (MultiIdx ![2]) ℂ} {U₁ : Matrix.unitaryGroup (MultiIdx m) ℂ}
    (h₂ : U₂ ∈ heisenbergGroup ![2]) (h₁ : U₁ ∈ heisenbergGroup m) :
    consTwoTensorUnit m U₂ U₁ ∈ heisenbergGroup (Fin.cons 2 m) := by
  rcases (mem_heisenbergGroup_iff _ U₂).mp h₂ with ⟨z₂, a₂, b₂, rfl⟩
  rcases (mem_heisenbergGroup_iff _ U₁).mp h₁ with ⟨z₁, a₁, b₁, rfl⟩
  rw [consTwoTensorUnit_scalar_left, consTwoTensorUnit_scalar_right, weylOp_consTwo,
    ← mul_assoc, scalarUnit_mul]
  exact (heisenbergGroup _).mul_mem (scalarUnit_mem_heisenbergGroup _ _)
    (weylOp_mem_heisenbergGroup _ _ _)

private lemma consTwoTensorUnit_conj_mem_heisenberg {n : ℕ} (m : Fin n → ℕ) [∀ j, NeZero (m j)]
    {U₂ : Matrix.unitaryGroup (MultiIdx ![2]) ℂ} {U₁ : Matrix.unitaryGroup (MultiIdx m) ℂ}
    (h₂ : U₂ ∈ cliffordGroup ![2]) (h₁ : U₁ ∈ cliffordGroup m)
    {g : Matrix.unitaryGroup (MultiIdx (Fin.cons 2 m)) ℂ}
    (hg : g ∈ heisenbergGroup (Fin.cons 2 m)) :
    consTwoTensorUnit m U₂ U₁ * g * (consTwoTensorUnit m U₂ U₁)⁻¹ ∈
      heisenbergGroup (Fin.cons 2 m) := by
  rw [mem_cliffordGroup_iff] at h₂ h₁
  rcases (mem_heisenbergGroup_iff _ g).mp hg with ⟨z, a, b, rfl⟩
  rw [weylOp_eq_consTwoTensorUnit m a b, ← mul_assoc (consTwoTensorUnit m U₂ U₁),
    mul_assoc (consTwoTensorUnit m U₂ U₁) (scalarUnit _ z),
    ← mul_assoc (consTwoTensorUnit m U₂ U₁) (scalarUnit _ z),
    ← scalarUnit_comm _ z (consTwoTensorUnit m U₂ U₁),
    mul_assoc (scalarUnit _ z), mul_assoc (scalarUnit _ z),
    consTwoTensorUnit_inv, ← consTwoTensorUnit_mul, ← consTwoTensorUnit_mul]
  exact (heisenbergGroup _).mul_mem (scalarUnit_mem_heisenbergGroup _ z)
    (consTwoTensorUnit_mem_heisenbergGroup m
      ((h₂ _).mp (weylOp_mem_heisenbergGroup _ _ _))
      ((h₁ _).mp (weylOp_mem_heisenbergGroup _ _ _)))

/-- Tensor product of Clifford operators on `MultiIdx ![2]` and `MultiIdx m` lies in
`cliffordGroup (Fin.cons 2 m)`. -/
theorem consTwoTensorUnit_mem_cliffordGroup {n : ℕ} (m : Fin n → ℕ) [∀ j, NeZero (m j)]
    {U₂ : Matrix.unitaryGroup (MultiIdx ![2]) ℂ} {U₁ : Matrix.unitaryGroup (MultiIdx m) ℂ}
    (h₂ : U₂ ∈ cliffordGroup ![2]) (h₁ : U₁ ∈ cliffordGroup m) :
    consTwoTensorUnit m U₂ U₁ ∈ cliffordGroup (Fin.cons 2 m) := by
  rw [mem_cliffordGroup_iff]
  intro g
  refine ⟨consTwoTensorUnit_conj_mem_heisenberg m h₂ h₁, fun hg ↦ ?_⟩
  have hinv := consTwoTensorUnit_conj_mem_heisenberg m
    ((cliffordGroup _).inv_mem h₂) ((cliffordGroup _).inv_mem h₁) hg
  rw [← consTwoTensorUnit_inv, inv_inv] at hinv
  simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at hinv
  exact hinv

/-! ### Explicit right splitting for `[2, m₁, ..., mₙ]` with odd tail -/

private lemma smatPair_actFst {n : ℕ} (m : Fin n → ℕ)
    (A : SMat ![2]) (B : SMat m) (a b : Fin (n + 1) → ℤ) :
    (smatPair A B).actFst a b =
      Fin.cons (A.actFst ![a 0] ![b 0] 0) (B.actFst (Fin.tail a) (Fin.tail b)) := by
  ext i
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · rw [Fin.cons_zero, SMat.actFst_apply, SMat.actFst_apply, Fin.sum_univ_succ,
      Fin.sum_univ_one]
    have htail : (∑ j : Fin n, ((smatPair A B).toMatrix (0, 0) (j.succ, 0) * a j.succ +
        (smatPair A B).toMatrix (0, 0) (j.succ, 1) * b j.succ)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [SMat.toMatrix_apply]
    rw [htail, add_zero]
    simp [SMat.toMatrix_apply]
  · rw [Fin.cons_succ, SMat.actFst_apply, SMat.actFst_apply, Fin.sum_univ_succ]
    have hhead : (smatPair A B).toMatrix (i'.succ, 0) (0, 0) * a 0 +
        (smatPair A B).toMatrix (i'.succ, 0) (0, 1) * b 0 = 0 := by
      simp [SMat.toMatrix_apply]
    rw [hhead, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [SMat.toMatrix_apply, Fin.tail]

private lemma smatPair_actSnd {n : ℕ} (m : Fin n → ℕ)
    (A : SMat ![2]) (B : SMat m) (a b : Fin (n + 1) → ℤ) :
    (smatPair A B).actSnd a b =
      Fin.cons (A.actSnd ![a 0] ![b 0] 0) (B.actSnd (Fin.tail a) (Fin.tail b)) := by
  ext i
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · rw [Fin.cons_zero, SMat.actSnd_apply, SMat.actSnd_apply, Fin.sum_univ_succ,
      Fin.sum_univ_one]
    have htail : (∑ j : Fin n, ((smatPair A B).toMatrix (0, 1) (j.succ, 0) * a j.succ +
        (smatPair A B).toMatrix (0, 1) (j.succ, 1) * b j.succ)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [SMat.toMatrix_apply]
    rw [htail, add_zero]
    simp [SMat.toMatrix_apply]
  · rw [Fin.cons_succ, SMat.actSnd_apply, SMat.actSnd_apply, Fin.sum_univ_succ]
    have hhead : (smatPair A B).toMatrix (i'.succ, 1) (0, 0) * a 0 +
        (smatPair A B).toMatrix (i'.succ, 1) (0, 1) * b 0 = 0 := by
      simp [SMat.toMatrix_apply]
    rw [hhead, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [SMat.toMatrix_apply, Fin.tail]

private noncomputable def adCliffordToProj {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    cliffordGroup d →* projCliffordGroup d where
  toFun U := ⟨adUnit U.1, (mem_projCliffordGroup_iff d _).mpr ⟨U.1, U.2, rfl⟩⟩
  map_one' := Subtype.ext (map_one adUnit)
  map_mul' _ _ := Subtype.ext (map_mul adUnit _ _)

private noncomputable def adCliffordToSp {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    cliffordGroup d →* Sp d :=
  (projCliffordToSp d).comp (adCliffordToProj d)

private lemma adCliffordToSp_surjective {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    Function.Surjective (adCliffordToSp d) := by
  intro h
  obtain ⟨φ, hφ⟩ := projCliffordToSp_surjective d h
  rcases (mem_projCliffordGroup_iff d φ.1).mp φ.2 with ⟨U, hU, hU_eq⟩
  exact ⟨⟨U, hU⟩, by rw [adCliffordToSp, MonoidHom.comp_apply,
    show adCliffordToProj d ⟨U, hU⟩ = φ from Subtype.ext hU_eq, hφ]⟩

private lemma adCliffordToSp_ker_eq {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    (adCliffordToSp d).ker = (cliffordToSp d).ker := by
  ext U
  rw [MonoidHom.mem_ker, adCliffordToSp, MonoidHom.comp_apply, ← MonoidHom.mem_ker,
    mem_ker_projCliffordToSp_iff]
  exact (adUnit_mem_projHeisenbergGroup_iff d U.1).trans (mem_ker_cliffordToSp_iff d U).symm

private noncomputable def spKernelTwistEquiv {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    Sp d ≃* Sp d :=
  (QuotientGroup.quotientKerEquivOfSurjective (adCliffordToSp d)
    (adCliffordToSp_surjective d)).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq (adCliffordToSp_ker_eq d)).trans
      (QuotientGroup.quotientKerEquivOfSurjective (cliffordToSp d) (cliffordToSp_surjective d)))

private lemma spKernelTwistEquiv_adCliffordToSp {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (U : cliffordGroup d) :
    spKernelTwistEquiv d (adCliffordToSp d U) = cliffordToSp d U := by
  dsimp only [spKernelTwistEquiv]
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply]
  have h1 : (QuotientGroup.quotientKerEquivOfSurjective (adCliffordToSp d)
      (adCliffordToSp_surjective d)).symm (adCliffordToSp d U) = QuotientGroup.mk U := by
    rw [MulEquiv.symm_apply_eq]; exact (QuotientGroup.kerLift_mk (adCliffordToSp d) U).symm
  rw [h1]; exact QuotientGroup.kerLift_mk (cliffordToSp d) U

/-- Explicit right splitting of the linear Clifford exact sequence
$1 \to \mathcal{H}_d \to \mathcal{C}_d \to \mathrm{Sp}_d \to 1$ for
$d = [2, m_1, \dots, m_n]$ with all $m_j$ odd. -/
noncomputable def consTwoCliffordSplitting {n : ℕ} (m : Fin n → ℕ) [∀ j, NeZero (m j)]
    (hm : ∀ j, Odd (m j)) : (cliffordExtension (Fin.cons 2 m)).Splitting where
  toFun g :=
    let p := spConsTwoEquiv m hm ((spKernelTwistEquiv (Fin.cons 2 m)).symm g)
    let U₂ := qubitCliffordSplitting (spKernelTwistEquiv ![2] p.1)
    let U₁ := oddOrderCliffordSplitting m hm (spKernelTwistEquiv m p.2)
    ⟨consTwoTensorUnit m U₂.1 U₁.1, consTwoTensorUnit_mem_cliffordGroup m U₂.2 U₁.2⟩
  map_one' := Subtype.ext (by simp [map_one])
  map_mul' g₁ g₂ := Subtype.ext (by simp [map_mul])
  rightInverse_rightHom g := by
    rw [cliffordExtension_rightHom]
    set g' := (spKernelTwistEquiv (Fin.cons 2 m)).symm g
    set p := spConsTwoEquiv m hm g'
    set U₂ := qubitCliffordSplitting (spKernelTwistEquiv ![2] p.1)
    set U₁ := oddOrderCliffordSplitting m hm (spKernelTwistEquiv m p.2)
    set U : cliffordGroup (Fin.cons 2 m) :=
      ⟨consTwoTensorUnit m U₂.1 U₁.1, consTwoTensorUnit_mem_cliffordGroup m U₂.2 U₁.2⟩
    change cliffordToSp (Fin.cons 2 m) U = g
    have h2_sp : adCliffordToSp ![2] U₂ = p.1 := by
      apply (spKernelTwistEquiv ![2]).injective
      rw [spKernelTwistEquiv_adCliffordToSp, ← cliffordExtension_rightHom]
      exact qubitCliffordSplitting.rightHom_splitting (spKernelTwistEquiv ![2] p.1)
    have h1_sp : adCliffordToSp m U₁ = p.2 := by
      apply (spKernelTwistEquiv m).injective
      rw [spKernelTwistEquiv_adCliffordToSp, ← cliffordExtension_rightHom]
      exact (oddOrderCliffordSplitting m hm).rightHom_splitting (spKernelTwistEquiv m p.2)
    have h2_act : IsSympAction ![2] (adUnit U₂.1) p.1 :=
      (projCliffordToSp_eq_iff ![2] (adCliffordToProj ![2] U₂) p.1).mp h2_sp
    have h1_act : IsSympAction m (adUnit U₁.1) p.2 :=
      (projCliffordToSp_eq_iff m (adCliffordToProj m U₁) p.2).mp h1_sp
    rcases Sp.exists_rep p.1 with ⟨A, hA, hA_eq⟩
    rcases Sp.exists_rep p.2 with ⟨B, hB, hB_eq⟩
    have hg'_rep : Sp.mkOfSMat (smatPair A B) (smatPair_symp hA hB) = g' := by
      rw [← spConsTwoEquiv_symm_mkOfSMat m hm A B hA hB, ← hA_eq, ← hB_eq, Prod.mk.eta,
        MulEquiv.symm_apply_apply]
    have hact : IsSympAction (Fin.cons 2 m) (adUnit U.1) g' := by
      refine isSympAction_of_rep (Fin.cons 2 m) (H := smatPair A B)
        (by rw [← hg'_rep, Sp.mkOfSMat_val]) fun a b ↦ ?_
      obtain ⟨z₂, hz₂⟩ :=
        (isSympAction_def _ _ _).mp h2_act A (by rw [hA_eq, Sp.mkOfSMat_val]) ![a 0] ![b 0]
      obtain ⟨z₁, hz₁⟩ := (isSympAction_def _ _ _).mp h1_act B
        (by rw [hB_eq, Sp.mkOfSMat_val]) (Fin.tail a) (Fin.tail b)
      have hz₂' : U₂.1 * weylOp ![2] ![a 0] ![b 0] * (U₂.1)⁻¹ =
          scalarUnit (MultiIdx ![2]) z₂ *
            weylOp ![2] (A.actFst ![a 0] ![b 0]) (A.actSnd ![a 0] ![b 0]) :=
        Subtype.ext (by simpa [adUnit_apply, Submonoid.coe_mul] using hz₂)
      have hz₁' : U₁.1 * weylOp m (Fin.tail a) (Fin.tail b) * (U₁.1)⁻¹ =
          scalarUnit (MultiIdx m) z₁ *
            weylOp m (B.actFst (Fin.tail a) (Fin.tail b)) (B.actSnd (Fin.tail a) (Fin.tail b)) :=
        Subtype.ext (by simpa [adUnit_apply, Submonoid.coe_mul] using hz₁)
      have hconj : U.1 * weylOp (Fin.cons 2 m) a b * (U.1)⁻¹ =
          scalarUnit (MultiIdx (Fin.cons 2 m)) (z₂ * z₁) *
            weylOp (Fin.cons 2 m) ((smatPair A B).actFst a b) ((smatPair A B).actSnd a b) := by
        change consTwoTensorUnit m U₂.1 U₁.1 * weylOp (Fin.cons 2 m) a b *
            (consTwoTensorUnit m U₂.1 U₁.1)⁻¹ = _
        rw [weylOp_eq_consTwoTensorUnit m a b, consTwoTensorUnit_inv, ← consTwoTensorUnit_mul,
          ← consTwoTensorUnit_mul, hz₂', hz₁', consTwoTensorUnit_scalar_left,
          consTwoTensorUnit_scalar_right, ← mul_assoc, scalarUnit_mul, weylOp_consTwo,
          smatPair_actFst, smatPair_actSnd]
      exact ⟨z₂ * z₁, by simpa [adUnit_apply, Submonoid.coe_mul] using congrArg Subtype.val hconj⟩
    have had : adCliffordToSp (Fin.cons 2 m) U = g' :=
      (projCliffordToSp_eq_iff (Fin.cons 2 m) (adCliffordToProj (Fin.cons 2 m) U) g').mpr hact
    rw [← spKernelTwistEquiv_adCliffordToSp, had]
    exact (spKernelTwistEquiv (Fin.cons 2 m)).apply_symm_apply g

/-! ### CRT factorization for $N \equiv 2 \pmod{4}$ and Theorem 6.2 (`\label{main_theorem_2}`) -/

private def zmodCongr {a b : ℕ} (h : a = b) : ZMod a ≃+ ZMod b := by
  subst h; exact AddEquiv.refl (ZMod a)

private lemma zmodCongr_refl {a : ℕ} (h : a = a) (x : ZMod a) : zmodCongr h x = x := by
  have : h = rfl := rfl
  rw [this]
  rfl

private lemma zmodCongr_trans_eq {a b : ℕ} (h₁ : b = a) (h₂ : a = b) (x : ZMod a) :
    zmodCongr h₁ (zmodCongr h₂ x) = x := by
  subst h₂; exact zmodCongr_refl h₁ x

/-- CRT reduction for $N = \prod_i d_i \equiv 2 \pmod{4}$: there exists an odd-entry tuple $m$
such that $\bigoplus_i \mathbb{Z}_{d_i} \simeq^+ \mathbb{Z}_2 \oplus \bigoplus_j \mathbb{Z}_{m_j}$.
-/
theorem two_mod_four_exists_addEquiv_consTwo {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (hN : (∏ i, d i) % 4 = 2) :
    ∃ (m : Fin k → ℕ), (∀ j, NeZero (m j)) ∧ (∀ j, Odd (m j)) ∧
      Nonempty ((∀ i : Fin k, ZMod (d i)) ≃+
        (∀ j : Fin (k + 1), ZMod ((Fin.cons 2 m : Fin (k + 1) → ℕ) j))) := by
  have hex_even : ∃ i₀ : Fin k, Even (d i₀) := by
    by_contra hall
    push Not at hall
    have hodd : ∀ i : Fin k, Odd (d i) := hall
    have hprod_odd : Odd (∏ i : Fin k, d i) :=
      Finset.prod_induction d Odd (fun _ _ ha hb ↦ ha.mul hb) (by decide) fun i _ ↦ hodd i
    have hmod2 := Nat.odd_iff.mp hprod_odd
    omega
  obtain ⟨i₀, hi₀_even⟩ := hex_even
  obtain ⟨q, hdi₀⟩ : ∃ q : ℕ, d i₀ = 2 * q := by
    rcases hi₀_even with ⟨q, hq⟩
    exact ⟨q, by omega⟩
  set P : ℕ := ∏ i ∈ Finset.univ.erase i₀, d i
  have hprod_eq : ∏ i : Fin k, d i = 2 * (q * P) := by
    rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i₀), hdi₀, mul_assoc]
  have hqP_odd : Odd (q * P) := by
    rw [Nat.odd_iff]
    omega
  have hq_odd : Odd q := (Nat.odd_mul.mp hqP_odd).1
  have hP_odd : Odd P := (Nat.odd_mul.mp hqP_odd).2
  have hq_nz : NeZero q := ⟨Nat.ne_of_gt hq_odd.pos⟩
  let m : Fin k → ℕ := Function.update d i₀ q
  have hm_nz : ∀ j, NeZero (m j) := fun j ↦ by
    by_cases hj : j = i₀
    · subst hj; simpa [m] using hq_nz
    · simpa [m, hj] using ‹∀ i, NeZero (d i)› j
  have hm_odd : ∀ j, Odd (m j) := fun j ↦ by
    by_cases hj : j = i₀
    · subst hj; simpa [m] using hq_odd
    · have hdvd : d j ∣ P :=
        Finset.dvd_prod_of_mem d (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      rcases hdvd with ⟨r, hr⟩
      rw [hr] at hP_odd
      simpa [m, hj] using (Nat.odd_mul.mp hP_odd).1
  have hcop : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hq_odd
  let φ : ZMod (d i₀) ≃+ ZMod 2 × ZMod q :=
    (zmodCongr hdi₀).trans (ZMod.chineseRemainder hcop).toAddEquiv
  let e : (∀ i : Fin k, ZMod (d i)) ≃+
      (∀ j : Fin (k + 1), ZMod ((Fin.cons 2 m : Fin (k + 1) → ℕ) j)) :=
    { toFun := fun x ↦ Fin.cons (φ (x i₀)).1 fun j ↦
        if hj : j = i₀ then
          zmodCongr (by rw [hj]; exact (Function.update_self i₀ q d).symm) (φ (x i₀)).2
        else zmodCongr (Function.update_of_ne hj q d).symm (x j)
      invFun := fun y i ↦
        if hi : i = i₀ then
          zmodCongr (by rw [hi]) (φ.symm (y 0,
            zmodCongr (Function.update_self i₀ q d) (y i₀.succ)))
        else zmodCongr (Function.update_of_ne hi q d) (y i.succ)
      left_inv := fun x ↦ by
        ext i
        by_cases hi : i = i₀
        · subst hi
          change (if h : i = i then zmodCongr _ (φ.symm ((φ (x i)).1,
            zmodCongr (Function.update_self i q d) (if h' : i = i then
              zmodCongr _ (φ (x i)).2 else _))) else _) = x i
          simp only [↓reduceDIte, zmodCongr_refl]
          trans φ.symm ((φ (x i)).1, (φ (x i)).2)
          · congr 2; exact zmodCongr_trans_eq _ _ _
          · exact φ.symm_apply_apply (x i)
        · change (if h : i = i₀ then _ else zmodCongr (Function.update_of_ne h q d)
            (if h' : i = i₀ then _ else
              zmodCongr (Function.update_of_ne h' q d).symm (x i))) = x i
          simp only [hi, ↓reduceDIte]
          exact zmodCongr_trans_eq _ _ _
      right_inv := fun y ↦ by
        ext j
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · change (φ (if h : i₀ = i₀ then zmodCongr _ (φ.symm (y 0,
            zmodCongr (Function.update_self i₀ q d) (y i₀.succ))) else _)).1 = y 0
          simp only [↓reduceDIte, zmodCongr_refl, φ.apply_symm_apply]; rfl
        · by_cases hi : i = i₀
          · subst hi
            change (if hj : i = i then zmodCongr _ (φ (if h : i = i then
              zmodCongr _ (φ.symm (y 0, zmodCongr (Function.update_self i q d)
                (y i.succ))) else _)).2 else _) = y i.succ
            simp only [↓reduceDIte, zmodCongr_refl, φ.apply_symm_apply]
            exact zmodCongr_trans_eq _ _ _
          · change (if hj : i = i₀ then _ else zmodCongr (Function.update_of_ne hj q d).symm
              (if h : i = i₀ then _ else
                zmodCongr (Function.update_of_ne h q d) (y i.succ))) = y i.succ
            simp only [hi, ↓reduceDIte]
            exact zmodCongr_trans_eq _ _ _
      map_add' := fun x₁ x₂ ↦ by
        ext j
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · change (φ (x₁ i₀ + x₂ i₀)).1 = (φ (x₁ i₀)).1 + (φ (x₂ i₀)).1
          rw [map_add, Prod.fst_add]
        · by_cases hi : i = i₀
          · subst hi
            change (if hj : i = i then zmodCongr _ (φ (x₁ i + x₂ i)).2 else _) =
              (if hj : i = i then zmodCongr _ (φ (x₁ i)).2 else _) +
                (if hj : i = i then zmodCongr _ (φ (x₂ i)).2 else _)
            simp only [↓reduceDIte, map_add, Prod.snd_add]
          · change (if hj : i = i₀ then _ else zmodCongr _ (x₁ i + x₂ i)) =
              (if hj : i = i₀ then _ else zmodCongr _ (x₁ i)) +
                (if hj : i = i₀ then _ else zmodCongr _ (x₂ i))
            simp only [hi, ↓reduceDIte, map_add] }
  exact ⟨m, hm_nz, hm_odd, ⟨e⟩⟩

/-- Theorem 6.2 (`\label{main_theorem_2}`, linear Clifford splitting): if
$N = \prod_i d_i \equiv 2 \pmod{4}$, then the linear Clifford exact sequence
$1 \to \mathcal{H}_d \to \mathcal{C}_d \to \mathrm{Sp}_d \to 1$ splits on the right. -/
theorem two_mod_four_nonempty_cliffordSplitting {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (hN : (∏ i, d i) % 4 = 2) :
    Nonempty (cliffordExtension d).Splitting := by
  obtain ⟨m, hm_nz, hm_odd, ⟨e⟩⟩ := two_mod_four_exists_addEquiv_consTwo d hN
  have : ∀ j, NeZero (m j) := hm_nz
  exact (cliffordExtension_nonempty_splitting_iff_of_addEquiv d (Fin.cons 2 m) e).mpr
    ⟨consTwoCliffordSplitting m hm_odd⟩

/-- Theorem 6.2 (`\label{main_theorem_2}`, projective Clifford splitting): if
$N = \prod_i d_i \equiv 2 \pmod{4}$, then the projective Clifford exact sequence
$1 \to \overline{\mathcal{H}}_d \to \overline{\mathcal{C}}_d \to \mathrm{Sp}_d \to 1$ splits
on the right. -/
theorem two_mod_four_nonempty_projCliffordSplitting {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (hN : (∏ i, d i) % 4 = 2) :
    Nonempty (projCliffordExtension d).Splitting :=
  nonempty_projClifford_splitting_of_clifford_splitting d
    (two_mod_four_nonempty_cliffordSplitting d hN)

/-- Theorem 6.2 (`\label{main_theorem_2}`): if $N = \prod_i d_i \equiv 2 \pmod{4}$, then both
the linear and projective Clifford exact sequences split on the right. -/
theorem two_mod_four_nonempty_splittings {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (hN : (∏ i, d i) % 4 = 2) :
    Nonempty (cliffordExtension d).Splitting ∧ Nonempty (projCliffordExtension d).Splitting :=
  ⟨two_mod_four_nonempty_cliffordSplitting d hN,
    two_mod_four_nonempty_projCliffordSplitting d hN⟩

end Papers.arxiv_2606_08215
