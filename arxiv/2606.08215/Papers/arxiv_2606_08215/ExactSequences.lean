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

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2606_08215.CliffordQuotient
public import Papers.arxiv_2606_08215.SymplecticMaps
public import TauCeti.GroupTheory.GroupExtension.Splitting
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.Ring
import TauCeti.Data.ZMod.FinEquiv

/-!
# Exact Sequences, Isomorphisms, and Restriction of Splittings

This module formalizes Section 3 of `arXiv:2606.08215v1`:
* General extension isomorphisms `GroupExtensionIso` across possibly distinct kernels and
  quotients, together with the equivalence between right splitting and natural semidirect product
  structure (`nonempty_splitting_iff_exists_semidirectProductEquiv`);
* Proposition 3.1 (`\label{equivalent}`): an isomorphism of configuration spaces
  $\bigoplus_i \mathbb{Z}_{d_i} \simeq^+ \bigoplus_j \mathbb{Z}_{d'_j}$ induces a permutation
  matrix conjugating $\mathcal{H}_d$ onto $\mathcal{H}_{d'}$ and isomorphisms between the natural
  Clifford and projective Clifford exact sequences;
* Proposition 3.2 (`\label{linear_to_projective}`): every right splitting of the linear Clifford
  extension pushes forward to a right splitting of the projective Clifford extension;
* Lemma 3.3 (`\label{decomp}`): uniqueness up to nonzero scalar of invertible Kronecker factors;
* Lemma 3.4 (`\label{lemma_1.3}`) and Proposition 3.5 (`\label{short}`): tensor factorization of
  block-diagonal Clifford operators and downward restriction of projective Clifford splittings.

All results in this module are proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.08215».GroupExtensionIso`,
  `Papers.«arxiv-2606.08215».nonempty_splitting_iff_exists_semidirectProductEquiv`: isomorphism of
  short exact sequences and semidirect product splitting equivalence.
* `Papers.«arxiv-2606.08215».permConjUnit`,
  `Papers.«arxiv-2606.08215».cliffordExtensionIsoOfAddEquiv`,
  `Papers.«arxiv-2606.08215».projCliffordExtensionIsoOfAddEquiv`: Proposition 3.1.
* `Papers.«arxiv-2606.08215».cliffordExtension_splitting_to_projCliffordExtension`,
  `Papers.«arxiv-2606.08215».nonempty_projClifford_splitting_of_clifford_splitting`:
  Proposition 3.2.
* `Papers.«arxiv-2606.08215».eq_smul_and_inv_smul_of_kron_eq`,
  `Papers.«arxiv-2606.08215».unitary_eq_smul_and_inv_smul_of_kron_eq`: Lemma 3.3.
* `Papers.«arxiv-2606.08215».exists_tensorSplit_of_projCliffordToSp_eq_spBlockEmbed`: Lemma 3.4.
* `Papers.«arxiv-2606.08215».nonempty_projClifford_splitting_castLE`: Proposition 3.5.

## Source correspondence

* `arXiv:2606.08215v1`, Section 3 (lines 322–456): natural exact sequences, Proposition 3.1
  (`\label{equivalent}`), Proposition 3.2 (`\label{linear_to_projective}`), Lemma 3.3
  (`\label{decomp}`), Lemma 3.4 (`\label{lemma_1.3}`), and Proposition 3.5 (`\label{short}`).
-/

public section

namespace Papers.arxiv_2606_08215

open scoped Kronecker Matrix

/-! ### Group extension isomorphisms and semidirect product splittings -/

/-- Isomorphism between two group extensions $1 \to N \to E \to G \to 1$ and
$1 \to N' \to E' \to G' \to 1$ with possibly distinct kernel and quotient groups. -/
structure GroupExtensionIso {N E G N' E' G' : Type*} [Group N] [Group E] [Group G]
    [Group N'] [Group E'] [Group G']
    (S : GroupExtension N E G) (S' : GroupExtension N' E' G') where
  /-- Multiplicative isomorphism between the normal kernels. -/
  kerEquiv : N ≃* N'
  /-- Multiplicative isomorphism between the middle groups. -/
  midEquiv : E ≃* E'
  /-- Multiplicative isomorphism between the quotient groups. -/
  quotEquiv : G ≃* G'
  /-- Compatibility with the kernel inclusions. -/
  inl_comm : ∀ n : N, midEquiv (S.inl n) = S'.inl (kerEquiv n)
  /-- Compatibility with the quotient projections. -/
  rightHom_comm : ∀ e : E, S'.rightHom (midEquiv e) = quotEquiv (S.rightHom e)

namespace GroupExtensionIso

variable {N E G N' E' G' N'' E'' G'' : Type*} [Group N] [Group E] [Group G]
  [Group N'] [Group E'] [Group G'] [Group N''] [Group E''] [Group G'']

/-- Identity isomorphism on a group extension. -/
@[expose] def refl (S : GroupExtension N E G) : GroupExtensionIso S S where
  kerEquiv := MulEquiv.refl N
  midEquiv := MulEquiv.refl E
  quotEquiv := MulEquiv.refl G
  inl_comm _ := rfl
  rightHom_comm _ := rfl

/-- Symmetry of `GroupExtensionIso`. -/
@[expose] def symm {S : GroupExtension N E G} {S' : GroupExtension N' E' G'}
    (e : GroupExtensionIso S S') : GroupExtensionIso S' S where
  kerEquiv := e.kerEquiv.symm
  midEquiv := e.midEquiv.symm
  quotEquiv := e.quotEquiv.symm
  inl_comm n' := e.midEquiv.injective (by
    rw [e.midEquiv.apply_symm_apply, e.inl_comm, e.kerEquiv.apply_symm_apply])
  rightHom_comm e' := e.quotEquiv.injective (by
    rw [e.quotEquiv.apply_symm_apply, ← e.rightHom_comm, e.midEquiv.apply_symm_apply])

/-- Transitivity of `GroupExtensionIso`. -/
@[expose] def trans {S : GroupExtension N E G} {S' : GroupExtension N' E' G'}
    {S'' : GroupExtension N'' E'' G''}
    (e₁ : GroupExtensionIso S S') (e₂ : GroupExtensionIso S' S'') :
    GroupExtensionIso S S'' where
  kerEquiv := e₁.kerEquiv.trans e₂.kerEquiv
  midEquiv := e₁.midEquiv.trans e₂.midEquiv
  quotEquiv := e₁.quotEquiv.trans e₂.quotEquiv
  inl_comm n := by simp [e₁.inl_comm, e₂.inl_comm]
  rightHom_comm x := by simp [e₁.rightHom_comm, e₂.rightHom_comm]

/-- View a general `GroupExtensionIso S S'` as a Mathlib `GroupExtension.Equiv` after relabelling
the kernel and quotient of `S'`. -/
@[expose] def toGroupExtensionEquiv {S : GroupExtension N E G} {S' : GroupExtension N' E' G'}
    (e : GroupExtensionIso S S') :
    S.Equiv (S'.relabel e.kerEquiv e.quotEquiv.symm) where
  __ := e.midEquiv
  inl_comm := funext fun n ↦ by simp [GroupExtension.relabel_inl, e.inl_comm]
  rightHom_comm := funext fun x ↦ by simp [GroupExtension.relabel_rightHom, e.rightHom_comm]

/-- Bijection between right splittings induced by a `GroupExtensionIso`. -/
@[expose] def splittingEquiv {S : GroupExtension N E G} {S' : GroupExtension N' E' G'}
    (e : GroupExtensionIso S S') : S.Splitting ≃ S'.Splitting where
  toFun s :=
    { toMonoidHom := (e.midEquiv.toMonoidHom.comp s.toMonoidHom).comp e.quotEquiv.symm.toMonoidHom
      rightInverse_rightHom g' := by simp [e.rightHom_comm, s.rightHom_splitting] }
  invFun s' :=
    { toMonoidHom :=
        (e.midEquiv.symm.toMonoidHom.comp s'.toMonoidHom).comp e.quotEquiv.toMonoidHom
      rightInverse_rightHom g := by
        have h := e.rightHom_comm (e.midEquiv.symm (s' (e.quotEquiv g)))
        simp only [MulEquiv.apply_symm_apply, s'.rightHom_splitting] at h
        exact e.quotEquiv.injective h.symm }
  left_inv s := DFunLike.coe_injective (funext fun g ↦ by simp)
  right_inv s' := DFunLike.coe_injective (funext fun g' ↦ by simp)

/-- Forward evaluation of `GroupExtensionIso.splittingEquiv`. -/
@[simp]
theorem splittingEquiv_apply {S : GroupExtension N E G} {S' : GroupExtension N' E' G'}
    (e : GroupExtensionIso S S') (s : S.Splitting) (g' : G') :
    e.splittingEquiv s g' = e.midEquiv (s (e.quotEquiv.symm g')) := rfl

/-- Inverse evaluation of `GroupExtensionIso.splittingEquiv`. -/
@[simp]
theorem splittingEquiv_symm_apply {S : GroupExtension N E G} {S' : GroupExtension N' E' G'}
    (e : GroupExtensionIso S S') (s' : S'.Splitting) (g : G) :
    e.splittingEquiv.symm s' g = e.midEquiv.symm (s' (e.quotEquiv g)) := rfl

/-- Isomorphic group extensions split simultaneously. -/
theorem nonempty_splitting_iff {S : GroupExtension N E G} {S' : GroupExtension N' E' G'}
    (e : GroupExtensionIso S S') : Nonempty S.Splitting ↔ Nonempty S'.Splitting :=
  e.splittingEquiv.nonempty_congr

end GroupExtensionIso

/-- A group extension admits a right splitting if and only if it is equivalent to the natural
exact sequence of a semidirect product. -/
theorem nonempty_splitting_iff_exists_semidirectProductEquiv {N E G : Type*}
    [Group N] [Group E] [Group G] (S : GroupExtension N E G) :
    Nonempty S.Splitting ↔
      ∃ (φ : G →* MulAut N), Nonempty ((SemidirectProduct.toGroupExtension φ).Equiv S) := by
  constructor
  · rintro ⟨s⟩; exact ⟨s.conjAct, ⟨s.semidirectProductToGroupExtensionEquiv⟩⟩
  · rintro ⟨φ, ⟨e⟩⟩; exact e.nonempty_splitting_iff.mp ⟨SemidirectProduct.inr_splitting φ⟩

/-! ### Proposition 3.1: Permutation matrices and isomorphic configuration spaces -/

/-- Rectangular permutation matrix associated with a bijection $\sigma : \alpha \simeq \beta$. -/
@[expose] def permMat {α β : Type*} [DecidableEq β] (σ : α ≃ β) : Matrix β α ℂ :=
  Matrix.of fun y x ↦ if y = σ x then 1 else 0

/-- Constructor formula for `permMat`. -/
theorem permMat_def {α β : Type*} [DecidableEq β] (σ : α ≃ β) :
    permMat σ = Matrix.of fun y x ↦ if y = σ x then 1 else 0 := rfl

/-- Entrywise formula for `permMat`. -/
@[simp]
theorem permMat_apply {α β : Type*} [DecidableEq β] (σ : α ≃ β) (y : β) (x : α) :
    permMat σ y x = if y = σ x then 1 else 0 := rfl

/-- Conjugate transpose of `permMat σ` equals `permMat σ.symm`. -/
theorem permMat_conjTranspose {α β : Type*} [DecidableEq α] [DecidableEq β] (σ : α ≃ β) :
    (permMat σ)ᴴ = permMat σ.symm := by
  ext x y
  simp only [Matrix.conjTranspose_apply, permMat_apply]
  by_cases h : x = σ.symm y
  · have hy : y = σ x := (σ.eq_symm_apply.mp h).symm
    rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim, ite_eq_left_iff.mpr fun hc ↦ (hc hy).elim,
      star_one]
  · have hy : y ≠ σ x := fun hc ↦ h (σ.eq_symm_apply.mpr hc.symm)
    rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim, ite_eq_right_iff.mpr fun hc ↦ (hy hc).elim,
      star_zero]

/-- Right unitarity identity `permMat σ * (permMat σ)ᴴ = 1`. -/
theorem permMat_mul_conjTranspose {α β : Type*} [Fintype α] [DecidableEq β] (σ : α ≃ β) :
    permMat σ * (permMat σ)ᴴ = 1 := by
  classical
  ext y₁ y₂
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (σ.symm y₁)]
  · by_cases hy : y₁ = y₂
    · subst hy; simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, hy, ne_comm.mp hy]
  · intro x _ hx; simp [show y₁ ≠ σ x from fun h ↦ hx (σ.symm_apply_eq.mpr h).symm]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Left unitarity identity `(permMat σ)ᴴ * permMat σ = 1`. -/
theorem conjTranspose_mul_permMat {α β : Type*} [Fintype β] [DecidableEq α] [DecidableEq β]
    (σ : α ≃ β) : (permMat σ)ᴴ * permMat σ = 1 := by
  have h1 : permMat σ = (permMat σ.symm)ᴴ := by
    rw [permMat_conjTranspose, Equiv.symm_symm]
  rw [permMat_conjTranspose]
  conv_lhs => rhs; rw [h1]
  exact permMat_mul_conjTranspose σ.symm

/-- Conjugation by `permMat σ` acts as `Matrix.reindex σ σ`. -/
theorem permMat_mul_mul_conjTranspose {α β : Type*} [Fintype α] [DecidableEq β]
    (σ : α ≃ β) (X : Matrix α α ℂ) : permMat σ * X * (permMat σ)ᴴ = Matrix.reindex σ σ X := by
  ext y₁ y₂
  rw [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Finset.sum_eq_single (σ.symm y₂)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm y₁)]
    · simp [Matrix.conjTranspose_apply]
    · intro x _ hx; simp [show y₁ ≠ σ x from fun h ↦ hx (σ.symm_apply_eq.mpr h).symm]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro x _ hx
    simp [Matrix.conjTranspose_apply, show y₂ ≠ σ x from fun h ↦ hx (σ.symm_apply_eq.mpr h).symm]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma reindex_mul {α β : Type*} [Fintype α] [Fintype β]
    (σ : α ≃ β) (A B : Matrix α α ℂ) :
    Matrix.reindex σ σ (A * B) = Matrix.reindex σ σ A * Matrix.reindex σ σ B := by
  ext y₁ y₂
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv σ.symm _ _ fun _ ↦ rfl).symm

private lemma reindex_one {α β : Type*} [DecidableEq α] [DecidableEq β] (σ : α ≃ β) :
    Matrix.reindex σ σ (1 : Matrix α α ℂ) = 1 := by
  ext y₁ y₂
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply, σ.symm.apply_eq_iff_eq]

private lemma reindex_conjTranspose {α β : Type*} (σ : α ≃ β) (A : Matrix α α ℂ) :
    (Matrix.reindex σ σ A)ᴴ = Matrix.reindex σ σ Aᴴ :=
  Matrix.conjTranspose_submatrix A σ.symm σ.symm

private lemma reindex_smul {α β : Type*} (σ : α ≃ β) (c : ℂ) (A : Matrix α α ℂ) :
    Matrix.reindex σ σ (c • A) = c • Matrix.reindex σ σ A := by
  ext y₁ y₂; simp

/-- Unitary conjugation isomorphism $\mathrm{U}(\alpha) \simeq^* \mathrm{U}(\beta)$ induced by
the permutation matrix `permMat σ`. -/
@[expose] def permConjUnit {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (σ : α ≃ β) : Matrix.unitaryGroup α ℂ ≃* Matrix.unitaryGroup β ℂ where
  toFun U := ⟨permMat σ * U.1 * (permMat σ)ᴴ, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, permMat_mul_mul_conjTranspose,
      reindex_conjTranspose, ← reindex_mul]
    have hu : U.1ᴴ * U.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
    rw [hu, reindex_one]⟩
  invFun V := ⟨(permMat σ)ᴴ * V.1 * permMat σ, by
    have heq : (permMat σ)ᴴ * V.1 * permMat σ = permMat σ.symm * V.1 * (permMat σ.symm)ᴴ := by
      rw [permMat_conjTranspose, permMat_conjTranspose σ.symm, Equiv.symm_symm]
    rw [heq, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      permMat_mul_mul_conjTranspose, reindex_conjTranspose, ← reindex_mul]
    have hv : V.1ᴴ * V.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self V
    rw [hv, reindex_one]⟩
  left_inv U := Subtype.ext (by
    dsimp only
    rw [Matrix.mul_assoc (permMat σ)ᴴ _ (permMat σ),
      Matrix.mul_assoc (permMat σ * U.1) (permMat σ)ᴴ (permMat σ),
      ← Matrix.mul_assoc (permMat σ)ᴴ (permMat σ * U.1),
      ← Matrix.mul_assoc (permMat σ)ᴴ (permMat σ) U.1,
      conjTranspose_mul_permMat, Matrix.one_mul, Matrix.mul_one])
  right_inv V := Subtype.ext (by
    dsimp only
    rw [Matrix.mul_assoc (permMat σ) _ (permMat σ)ᴴ,
      Matrix.mul_assoc ((permMat σ)ᴴ * V.1) (permMat σ) (permMat σ)ᴴ,
      ← Matrix.mul_assoc (permMat σ) ((permMat σ)ᴴ * V.1),
      ← Matrix.mul_assoc (permMat σ) (permMat σ)ᴴ V.1,
      permMat_mul_conjTranspose, Matrix.one_mul, Matrix.mul_one])
  map_mul' _ _ := Subtype.ext (by
    simp only [Submonoid.coe_mul, permMat_mul_mul_conjTranspose, reindex_mul])

/-- Explicit conjugation formula for `permConjUnit σ`. -/
@[simp]
theorem permConjUnit_val {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (σ : α ≃ β) (U : Matrix.unitaryGroup α ℂ) :
    (permConjUnit σ U).1 = permMat σ * U.1 * (permMat σ)ᴴ := rfl

/-- Symmetry of `permConjUnit`. -/
@[simp]
theorem permConjUnit_symm {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (σ : α ≃ β) : (permConjUnit σ).symm = permConjUnit σ.symm := by
  ext V y₁ y₂
  change ((permMat σ)ᴴ * V.1 * permMat σ) y₁ y₂ =
    (permMat σ.symm * V.1 * (permMat σ.symm)ᴴ) y₁ y₂
  rw [permMat_conjTranspose, permMat_conjTranspose σ.symm, Equiv.symm_symm]

/-- Permutation conjugation preserves scalar unitaries. -/
@[simp]
theorem permConjUnit_scalarUnit {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (σ : α ≃ β) (z : unitary ℂ) :
    permConjUnit σ (scalarUnit α z) = scalarUnit β z :=
  Subtype.ext (by
    rw [permConjUnit_val, permMat_mul_mul_conjTranspose, scalarUnit_val, scalarUnit_val,
      reindex_smul, reindex_one])

/-- Canonical identification `MultiIdx d ≃ (∀ i, ZMod (d i))` when every $d_i \neq 0$. -/
@[expose] def multiIdxEquivZMod {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    MultiIdx d ≃ (∀ i : Fin k, ZMod (d i)) :=
  Equiv.piCongrRight fun i ↦ (ZMod.finEquiv (d i)).toEquiv

/-- Coordinate evaluation of `multiIdxEquivZMod`. -/
@[simp]
theorem multiIdxEquivZMod_apply {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (x : MultiIdx d) (i : Fin k) :
    multiIdxEquivZMod d x i = ZMod.finEquiv (d i) (x i) := rfl

/-- Bijection between `MultiIdx d` and `MultiIdx d'` induced by an additive equivalence of the
configuration spaces $\bigoplus_i \mathbb{Z}_{d_i} \simeq^+ \bigoplus_j \mathbb{Z}_{d'_j}$. -/
@[expose] def multiIdxEquivOfAddEquiv {k ℓ : ℕ} (d : Fin k → ℕ) (d' : Fin ℓ → ℕ)
    [∀ i, NeZero (d i)] [∀ j, NeZero (d' j)]
    (e : (∀ i : Fin k, ZMod (d i)) ≃+ (∀ j : Fin ℓ, ZMod (d' j))) :
    MultiIdx d ≃ MultiIdx d' :=
  (multiIdxEquivZMod d).trans (e.toEquiv.trans (multiIdxEquivZMod d').symm)

private lemma pauliPMat_pow_apply' (n : ℕ) [NeZero n] (m : ℕ) (u v : Fin n) :
    (pauliPMat n ^ m) u v =
      if ZMod.finEquiv n u = ZMod.finEquiv n v + (m : ZMod n) then 1 else 0 := by
  induction m generalizing u v with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Nat.cast_zero, add_zero,
      (ZMod.finEquiv n).injective.eq_iff]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single (v + 1)]
    · rw [ih, pauliPMat_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, mul_one,
        map_add, map_one, Nat.cast_add, Nat.cast_one, add_assoc, add_comm 1 (m : ZMod n)]
    · intro l _ hl; rw [pauliPMat_apply, ite_eq_right_iff.mpr fun h ↦ (hl h).elim, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma pauliQMat_pow_apply' (n : ℕ) (m : ℕ) (u v : Fin n) :
    (pauliQMat n ^ m) u v = if u = v then (omega n) ^ (m * u.val) else 0 := by
  induction m generalizing u v with
  | zero => simp [Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single u]
    · rw [ih, pauliQMat_apply]
      by_cases huv : u = v
      · subst huv; simp [Nat.succ_mul, pow_add]
      · simp [huv]
    · intro l _ hl; rw [ih, ite_eq_right_iff.mpr fun h ↦ (hl h.symm).elim, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma pauli_weyl_entry (n : ℕ) [NeZero n] (a b : ℤ) (u v : Fin n) :
    (pauliP n ^ a * pauliQ n ^ b).1 u v =
      if ZMod.finEquiv n u = ZMod.finEquiv n v + (a : ZMod n) then
        (omega n) ^ (b * v.val)
      else 0 := by
  rw [pauliP_zpow_natMod, pauliQ_zpow_natMod, Submonoid.coe_mul, SubmonoidClass.coe_pow,
    SubmonoidClass.coe_pow, pauliP_val, pauliQ_val, Matrix.mul_apply, Finset.sum_eq_single v]
  · rw [pauliPMat_pow_apply', pauliQMat_pow_apply', ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    have ha_mod : ((a.natMod n : ℕ) : ZMod n) = (a : ZMod n) := by
      have hnn : 0 ≤ a % (n : ℤ) := Int.emod_nonneg a (Nat.cast_ne_zero.mpr (NeZero.ne n))
      have hnat : ((a.natMod n : ℕ) : ℤ) = a % (n : ℤ) := Int.toNat_of_nonneg hnn
      rw [← Int.cast_natCast (R := ZMod n), hnat]
      refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mpr ⟨a / (n : ℤ), ?_⟩
      calc a - (a % (n : ℤ))
          = ((n : ℤ) * (a / (n : ℤ)) + a % (n : ℤ)) - a % (n : ℤ) := by
            rw [Int.mul_ediv_add_emod]
        _ = (n : ℤ) * (a / (n : ℤ)) := by ring
    have hb_mod : (omega n) ^ ((b.natMod n : ℕ) * v.val) = (omega n) ^ (b * v.val) := by
      rw [← zpow_natCast, ← div_eq_one_iff_eq (zpow_ne_zero _ (omega_ne_zero n)),
        ← zpow_sub₀ (omega_ne_zero n), omega_zpow_eq_one_iff]
      have hnn : 0 ≤ b % (n : ℤ) := Int.emod_nonneg b (Nat.cast_ne_zero.mpr (NeZero.ne n))
      have hnat : ((b.natMod n : ℕ) : ℤ) = b % (n : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv : (b % (n : ℤ)) - b = -(n : ℤ) * (b / n) := by
        linarith [Int.mul_ediv_add_emod b n]
      refine ⟨-(b / n) * v.val, ?_⟩
      push_cast; rw [hnat]
      calc (b % (n : ℤ)) * (v.val : ℤ) - b * (v.val : ℤ)
          = ((b % (n : ℤ)) - b) * (v.val : ℤ) := by ring
        _ = (n : ℤ) * (-(b / n) * (v.val : ℤ)) := by rw [hdiv]; ring
    rw [ha_mod, hb_mod]; split_ifs <;> simp
  · intro l _ hl; rw [pauliQMat_pow_apply', ite_eq_right_iff.mpr fun h ↦ (hl h).elim, mul_zero]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma weylOp_entry {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (a b : Fin k → ℤ) (u v : MultiIdx d) :
    (weylOp d a b).1 u v =
      if multiIdxEquivZMod d u = multiIdxEquivZMod d v + fun i ↦ (a i : ZMod (d i)) then
        ∏ i, (omega (d i)) ^ (b i * (v i).val)
      else 0 := by
  rw [weylOp_def, kronUnit_val, kronProd_apply]; simp_rw [pauli_weyl_entry]
  by_cases h : multiIdxEquivZMod d u = multiIdxEquivZMod d v + fun i ↦ (a i : ZMod (d i))
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi := congr_fun h i
    simp only [multiIdxEquivZMod_apply, Pi.add_apply] at hi
    rw [ite_eq_left_iff.mpr fun hc ↦ (hc hi).elim]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
    obtain ⟨i, hi⟩ : ∃ i, ZMod.finEquiv (d i) (u i) ≠
        ZMod.finEquiv (d i) (v i) + (a i : ZMod (d i)) := by
      by_contra hall; push Not at hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun hc ↦ (hi hc).elim)

private lemma permConjUnit_weylOp {k ℓ : ℕ} (d : Fin k → ℕ) (d' : Fin ℓ → ℕ)
    [∀ i, NeZero (d i)] [∀ j, NeZero (d' j)]
    (e : (∀ i : Fin k, ZMod (d i)) ≃+ (∀ j : Fin ℓ, ZMod (d' j)))
    (a b : Fin k → ℤ) :
    ∃ a' b' : Fin ℓ → ℤ,
      permConjUnit (multiIdxEquivOfAddEquiv d d' e) (weylOp d a b) = weylOp d' a' b' := by
  let σ := multiIdxEquivOfAddEquiv d d' e
  let a' : Fin ℓ → ℤ := fun j ↦ ((e (fun i ↦ (a i : ZMod (d i))) j).val : ℤ)
  have ha' : (fun j ↦ (a' j : ZMod (d' j))) = e (fun i ↦ (a i : ZMod (d i))) := by
    ext j; simp [a']
  let ψ : (∀ j : Fin ℓ, ZMod (d' j)) → ℂ := fun z ↦
    ∏ i : Fin k, (omega (d i)) ^ (b i * ((e.symm z i).val : ℤ))
  have hψ_add : ∀ z₁ z₂, ψ (z₁ + z₂) = ψ z₁ * ψ z₂ := fun z₁ z₂ ↦ by
    simp only [ψ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← zpow_add₀ (omega_ne_zero (d i)),
      ← div_eq_one_iff_eq (zpow_ne_zero _ (omega_ne_zero (d i))),
      ← zpow_sub₀ (omega_ne_zero (d i)), omega_zpow_eq_one_iff]
    have hmod : ((((e.symm (z₁ + z₂)) i).val : ℤ) : ZMod (d i)) =
        ((((e.symm z₁ i).val + (e.symm z₂ i).val : ℕ) : ℤ) : ZMod (d i)) := by simp [map_add]
    obtain ⟨r, hr⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (d i)).mp hmod.symm
    refine ⟨b i * r, ?_⟩; push_cast at hr ⊢; linear_combination b i * hr
  have hψ_zero : ψ 0 = 1 := by simp [ψ]
  have hψ_nsmul : ∀ (m : ℕ) (z : ∀ j : Fin ℓ, ZMod (d' j)), ψ (m • z) = (ψ z) ^ m := by
    intro m z
    induction m with | zero => simp [hψ_zero] | succ m ih => rw [succ_nsmul, hψ_add, ih, pow_succ]
  have hex_b' : ∀ j : Fin ℓ, ∃ r : ℤ, ψ (Pi.single j 1) = (omega (d' j)) ^ r := fun j ↦ by
    refine exists_zpow_omega_of_pow_eq_one (n := d' j) ?_
    rw [← hψ_nsmul]
    have h0 : d' j • (Pi.single j (1 : ZMod (d' j)) : ∀ r, ZMod (d' r)) = 0 := by
      ext r; by_cases hr : r = j
      · subst hr; simp
      · simp [hr]
    rw [h0, hψ_zero]
  choose b' hb' using hex_b'
  have hψ_eval : ∀ z : ∀ j : Fin ℓ, ZMod (d' j),
      ψ z = ∏ j : Fin ℓ, (omega (d' j)) ^ (b' j * (z j).val) := fun z ↦ by
    have hsum : ∀ s : Finset (Fin ℓ),
        ψ (∑ j ∈ s, (z j).val • Pi.single j (1 : ZMod (d' j))) =
          ∏ j ∈ s, (omega (d' j)) ^ (b' j * (z j).val) := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp [hψ_zero]
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, hψ_add, ih, Finset.prod_insert hj, hψ_nsmul, hb' j,
          ← zpow_natCast, ← zpow_mul]
    have hz : z = ∑ j : Fin ℓ, (z j).val • Pi.single j (1 : ZMod (d' j)) := by
      ext r; simp only [Finset.sum_apply]
      rw [Finset.sum_eq_single r]
      · simp [nsmul_eq_mul]
      · intro j _ hj; simp [hj.symm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    conv_lhs => rw [hz]; exact hsum Finset.univ
  refine ⟨a', b', Subtype.ext ?_⟩
  rw [permConjUnit_val, permMat_mul_mul_conjTranspose]
  ext y₁ y₂
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, weylOp_entry, weylOp_entry]
  have hσ_symm : ∀ y : MultiIdx d',
      multiIdxEquivZMod d (σ.symm y) = e.symm (multiIdxEquivZMod d' y) :=
    fun y ↦ by simp [σ, multiIdxEquivOfAddEquiv]
  have hcond : (multiIdxEquivZMod d (σ.symm y₁) =
      multiIdxEquivZMod d (σ.symm y₂) + fun i ↦ (a i : ZMod (d i))) ↔
      (multiIdxEquivZMod d' y₁ =
        multiIdxEquivZMod d' y₂ + fun j ↦ (a' j : ZMod (d' j))) := by
    rw [hσ_symm, hσ_symm, ha']
    exact ⟨fun h ↦ by simpa [map_add] using congrArg e h,
      fun h ↦ by simpa [map_add] using congrArg e.symm h⟩
  have hval : (∏ i : Fin k, (omega (d i)) ^ (b i * ((σ.symm y₂ i).val : ℤ))) =
      ∏ j : Fin ℓ, (omega (d' j)) ^ (b' j * ((y₂ j).val : ℤ)) := by
    have hfin_val : ∀ {n : ℕ} [NeZero n] (x : Fin n), (ZMod.finEquiv n x).val = x.val :=
      fun {n} _ x ↦ by rw [ZMod.finEquiv_apply, ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt]
    have h1 : (∏ i : Fin k, (omega (d i)) ^ (b i * ((σ.symm y₂ i).val : ℤ))) =
        ψ (multiIdxEquivZMod d' y₂) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hcomp := congr_fun (hσ_symm y₂) i
      rw [multiIdxEquivZMod_apply] at hcomp; rw [← hfin_val (σ.symm y₂ i), hcomp]
    rw [h1, hψ_eval]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [multiIdxEquivZMod_apply, hfin_val]
  by_cases hc : multiIdxEquivZMod d' y₁ =
      multiIdxEquivZMod d' y₂ + fun j ↦ (a' j : ZMod (d' j))
  · have hc' := hcond.mpr hc
    rw [ite_eq_left_iff.mpr fun h ↦ (h hc').elim, ite_eq_left_iff.mpr fun h ↦ (h hc).elim]
    exact hval
  · have hc' : ¬ (multiIdxEquivZMod d (σ.symm y₁) =
        multiIdxEquivZMod d (σ.symm y₂) + fun i ↦ (a i : ZMod (d i))) := fun h ↦ hc (hcond.mp h)
    rw [ite_eq_right_iff.mpr fun h ↦ (hc' h).elim, ite_eq_right_iff.mpr fun h ↦ (hc h).elim]

/-- Under `permConjUnit (multiIdxEquivOfAddEquiv d d' e)`, the composite Heisenberg group
$\mathcal{H}_d$ maps onto $\mathcal{H}_{d'}$. -/
theorem map_heisenbergGroup_of_addEquiv {k ℓ : ℕ} (d : Fin k → ℕ) (d' : Fin ℓ → ℕ)
    [∀ i, NeZero (d i)] [∀ j, NeZero (d' j)]
    (e : (∀ i : Fin k, ZMod (d i)) ≃+ (∀ j : Fin ℓ, ZMod (d' j))) :
    (heisenbergGroup d).map (permConjUnit (multiIdxEquivOfAddEquiv d d' e)).toMonoidHom =
      heisenbergGroup d' := by
  let σ := multiIdxEquivOfAddEquiv d d' e
  have hle : ∀ {k₁ k₂ : ℕ} (d₁ : Fin k₁ → ℕ) (d₂ : Fin k₂ → ℕ)
      [∀ i, NeZero (d₁ i)] [∀ j, NeZero (d₂ j)]
      (f : (∀ i : Fin k₁, ZMod (d₁ i)) ≃+ (∀ j : Fin k₂, ZMod (d₂ j))),
      (heisenbergGroup d₁).map (permConjUnit (multiIdxEquivOfAddEquiv d₁ d₂ f)).toMonoidHom ≤
        heisenbergGroup d₂ := by
    intro k₁ k₂ d₁ d₂ _ _ f U hU
    rcases Subgroup.mem_map.mp hU with ⟨V, hV, rfl⟩
    rcases (mem_heisenbergGroup_iff d₁ V).mp hV with ⟨z, a, b, rfl⟩
    obtain ⟨a', b', hw⟩ := permConjUnit_weylOp d₁ d₂ f a b
    simp only [MulEquiv.coe_toMonoidHom, map_mul, permConjUnit_scalarUnit, hw]
    exact (heisenbergGroup d₂).mul_mem (scalarUnit_mem_heisenbergGroup d₂ z)
      (weylOp_mem_heisenbergGroup d₂ a' b')
  refine le_antisymm (hle d d' e) fun V hV ↦ ?_
  have hsymm : σ.symm = multiIdxEquivOfAddEquiv d' d e.symm := rfl
  have hpre := hle d' d e.symm (Subgroup.mem_map.mpr ⟨V, hV, rfl⟩)
  refine Subgroup.mem_map.mpr ⟨permConjUnit σ.symm V, ?_, ?_⟩
  · simpa [hsymm] using hpre
  · simp [σ, ← permConjUnit_symm]

private lemma map_normalizer_of_map_eq {A B : Type*} [Group A] [Group B] (φ : A ≃* B)
    {H : Subgroup A} {K : Subgroup B} (hHK : H.map φ.toMonoidHom = K) :
    (Subgroup.normalizer H).map φ.toMonoidHom = Subgroup.normalizer K := by
  have hiff : ∀ g : A, g ∈ H ↔ φ g ∈ K := fun g ↦ by
    rw [← hHK, Subgroup.mem_map]
    exact ⟨fun h ↦ ⟨g, h, rfl⟩, fun ⟨x, hx, hxq⟩ ↦ by rwa [φ.injective hxq] at hx⟩
  ext y
  simp only [Subgroup.mem_map, Subgroup.mem_normalizer_iff, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨x, hx, rfl⟩ g'
    have h0 := hiff (φ.symm g')
    rw [MulEquiv.apply_symm_apply] at h0
    have h1 := hiff (x * φ.symm g' * x⁻¹)
    simp only [map_mul, map_inv, MulEquiv.apply_symm_apply] at h1
    rw [← h0, ← h1]; exact hx (φ.symm g')
  · intro hy
    refine ⟨φ.symm y, fun g ↦ ?_, by simp⟩
    have h1 := hiff (φ.symm y * g * (φ.symm y)⁻¹)
    simp only [map_mul, map_inv, MulEquiv.apply_symm_apply] at h1
    rw [hiff g, h1]; exact hy (φ g)

/-- Under `permConjUnit (multiIdxEquivOfAddEquiv d d' e)`, the composite Clifford group
$\mathcal{C}_d$ maps onto $\mathcal{C}_{d'}$. -/
theorem map_cliffordGroup_of_addEquiv {k ℓ : ℕ} (d : Fin k → ℕ) (d' : Fin ℓ → ℕ)
    [∀ i, NeZero (d i)] [∀ j, NeZero (d' j)]
    (e : (∀ i : Fin k, ZMod (d i)) ≃+ (∀ j : Fin ℓ, ZMod (d' j))) :
    (cliffordGroup d).map (permConjUnit (multiIdxEquivOfAddEquiv d d' e)).toMonoidHom =
      cliffordGroup d' := by
  rw [cliffordGroup_def, cliffordGroup_def]
  exact map_normalizer_of_map_eq _ (map_heisenbergGroup_of_addEquiv d d' e)

private noncomputable def subgroupMapEquiv {A B : Type*} [Group A] [Group B] (φ : A ≃* B)
    {H : Subgroup A} {K : Subgroup B} (hHK : H.map φ.toMonoidHom = K) : H ≃* K :=
  (MulEquiv.subgroupMap φ H).trans (MulEquiv.subgroupCongr hHK)

private lemma subgroupOfMapEq {A B : Type*} [Group A] [Group B] (φ : A ≃* B)
    {N H : Subgroup A} {M K : Subgroup B}
    (hNM : N.map φ.toMonoidHom = M) (hHK : H.map φ.toMonoidHom = K) :
    (N.subgroupOf H).map (subgroupMapEquiv φ hHK : H →* K) = M.subgroupOf K := by
  ext ⟨y, hy⟩
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MonoidHom.coe_ofClass]
  constructor
  · rintro ⟨⟨x, hx⟩, hxN, hxy⟩
    have hy_eq : y = φ x := (congrArg Subtype.val hxy).symm
    rw [hy_eq, ← hNM]; exact Subgroup.mem_map.mpr ⟨x, hxN, rfl⟩
  · intro hyM
    refine ⟨(subgroupMapEquiv φ hHK).symm ⟨y, hy⟩, ?_, by simp⟩
    have hpre : y ∈ N.map φ.toMonoidHom := hNM.symm ▸ hyM
    rcases Subgroup.mem_map.mp hpre with ⟨x, hxN, hxy⟩
    change φ.symm y ∈ N
    rw [← hxy]; simpa using hxN

private noncomputable def quotKerEquivOfHom {E G : Type*} [Group E] [Group G] {N : Subgroup E}
    [N.Normal] (p : E →* G) (hp : Function.Surjective p) (hker : p.ker = N) : E ⧸ N ≃* G :=
  (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective p hp)

private lemma quotKerEquivOfHom_mk {E G : Type*} [Group E] [Group G] {N : Subgroup E}
    [N.Normal] (p : E →* G) (hp : Function.Surjective p) (hker : p.ker = N) (x : E) :
    quotKerEquivOfHom p hp hker (QuotientGroup.mk x) = p x := by
  dsimp only [quotKerEquivOfHom, MulEquiv.trans_apply]
  rw [QuotientGroup.quotientMulEquivOfEq_mk]; exact QuotientGroup.kerLift_mk p x

private noncomputable def spEquivViaExtension {E₁ G₁ E₂ G₂ : Type*}
    [Group E₁] [Group G₁] [Group E₂] [Group G₂]
    {N₁ : Subgroup E₁} [N₁.Normal] {N₂ : Subgroup E₂} [N₂.Normal]
    (p₁ : E₁ →* G₁) (hp₁ : Function.Surjective p₁) (hker₁ : p₁.ker = N₁)
    (p₂ : E₂ →* G₂) (hp₂ : Function.Surjective p₂) (hker₂ : p₂.ker = N₂)
    (midEq : E₁ ≃* E₂) (hsub : N₁.map (midEq : E₁ →* E₂) = N₂) : G₁ ≃* G₂ :=
  ((quotKerEquivOfHom p₁ hp₁ hker₁).symm.trans
    (QuotientGroup.congr N₁ N₂ midEq hsub)).trans (quotKerEquivOfHom p₂ hp₂ hker₂)

private lemma spEquivViaExtension_apply {E₁ G₁ E₂ G₂ : Type*}
    [Group E₁] [Group G₁] [Group E₂] [Group G₂]
    {N₁ : Subgroup E₁} [N₁.Normal] {N₂ : Subgroup E₂} [N₂.Normal]
    (p₁ : E₁ →* G₁) (hp₁ : Function.Surjective p₁) (hker₁ : p₁.ker = N₁)
    (p₂ : E₂ →* G₂) (hp₂ : Function.Surjective p₂) (hker₂ : p₂.ker = N₂)
    (midEq : E₁ ≃* E₂) (hsub : N₁.map (midEq : E₁ →* E₂) = N₂) (x : E₁) :
    spEquivViaExtension p₁ hp₁ hker₁ p₂ hp₂ hker₂ midEq hsub (p₁ x) = p₂ (midEq x) := by
  dsimp only [spEquivViaExtension, MulEquiv.trans_apply]
  have hsymm : (quotKerEquivOfHom p₁ hp₁ hker₁).symm (p₁ x) = QuotientGroup.mk x :=
    (quotKerEquivOfHom p₁ hp₁ hker₁).injective
      (by rw [MulEquiv.apply_symm_apply, quotKerEquivOfHom_mk])
  rw [hsymm, QuotientGroup.congr_mk, quotKerEquivOfHom_mk]

/-- Proposition 3.1 (part 1, `\label{equivalent}`): isomorphic configuration spaces induce an
isomorphism between the natural Clifford group exact sequences via the permutation matrix
`permMat (multiIdxEquivOfAddEquiv d d' e)`. -/
noncomputable def cliffordExtensionIsoOfAddEquiv {k ℓ : ℕ} (d : Fin k → ℕ) (d' : Fin ℓ → ℕ)
    [∀ i, NeZero (d i)] [∀ j, NeZero (d' j)]
    (e : (∀ i : Fin k, ZMod (d i)) ≃+ (∀ j : Fin ℓ, ZMod (d' j))) :
    GroupExtensionIso (cliffordExtension d) (cliffordExtension d') :=
  let φ := permConjUnit (multiIdxEquivOfAddEquiv d d' e)
  let hH := map_heisenbergGroup_of_addEquiv d d' e
  let hC := map_cliffordGroup_of_addEquiv d d' e
  let midEq := subgroupMapEquiv φ hC
  let hker₁ : (cliffordToSp d).ker = (heisenbergGroup d).subgroupOf (cliffordGroup d) := by
    ext U; exact mem_ker_cliffordToSp_iff d U
  let hker₂ : (cliffordToSp d').ker = (heisenbergGroup d').subgroupOf (cliffordGroup d') := by
    ext U; exact mem_ker_cliffordToSp_iff d' U
  let hsub := subgroupOfMapEq φ hH hC
  { kerEquiv := subgroupMapEquiv φ hH
    midEquiv := midEq
    quotEquiv := spEquivViaExtension (cliffordToSp d) (cliffordToSp_surjective d) hker₁
      (cliffordToSp d') (cliffordToSp_surjective d') hker₂ midEq hsub
    inl_comm := fun U ↦ by
      apply Subtype.ext
      change φ ((cliffordExtension d).inl U : Matrix.unitaryGroup (MultiIdx d) ℂ) =
        ((cliffordExtension d').inl _ : Matrix.unitaryGroup (MultiIdx d') ℂ)
      rw [cliffordExtension_inl_apply, cliffordExtension_inl_apply]; rfl
    rightHom_comm := fun U ↦ by
      simp only [cliffordExtension_rightHom]
      exact (spEquivViaExtension_apply (cliffordToSp d) (cliffordToSp_surjective d) hker₁
        (cliffordToSp d') (cliffordToSp_surjective d') hker₂ midEq hsub U).symm }

/-- Explicit permutation-conjugation formula for `cliffordExtensionIsoOfAddEquiv.midEquiv`. -/
@[simp]
theorem cliffordExtensionIsoOfAddEquiv_midEquiv_val {k ℓ : ℕ} (d : Fin k → ℕ) (d' : Fin ℓ → ℕ)
    [∀ i, NeZero (d i)] [∀ j, NeZero (d' j)]
    (e : (∀ i : Fin k, ZMod (d i)) ≃+ (∀ j : Fin ℓ, ZMod (d' j))) (U : cliffordGroup d) :
    ((cliffordExtensionIsoOfAddEquiv d d' e).midEquiv U).1 =
      permConjUnit (multiIdxEquivOfAddEquiv d d' e) U.1 := by rfl

private noncomputable def permConjMulAut {α β : Type*} [Fintype α] [Fintype β]
    (σ : α ≃ β) :
    MulAut (Matrix α α ℂ) ≃* MulAut (Matrix β β ℂ) where
  toFun φ :=
    (Matrix.reindexRingEquiv ℂ σ).symm.toMulEquiv.trans
      (φ.trans (Matrix.reindexRingEquiv ℂ σ).toMulEquiv)
  invFun ψ :=
    (Matrix.reindexRingEquiv ℂ σ).toMulEquiv.trans
      (ψ.trans (Matrix.reindexRingEquiv ℂ σ).symm.toMulEquiv)
  left_inv φ := by
    ext X : 1
    simp only [MulEquiv.trans_apply, RingEquiv.toMulEquiv_eq_coe,
      RingEquiv.coe_toMulEquiv, Matrix.symm_reindexRingEquiv,
      Matrix.coe_reindexRingEquiv]
    change Matrix.reindex σ.symm σ.symm (Matrix.reindex σ σ (φ (Matrix.reindex σ.symm σ.symm
      (Matrix.reindex σ σ X)))) = φ X
    have hid₁ : Matrix.reindex σ.symm σ.symm (Matrix.reindex σ σ X) = X := by
      ext a₁ a₂; simp
    rw [hid₁]
    ext a₁ a₂; simp
  right_inv ψ := by
    ext Y : 1
    simp only [MulEquiv.trans_apply, RingEquiv.toMulEquiv_eq_coe,
      RingEquiv.coe_toMulEquiv, Matrix.symm_reindexRingEquiv,
      Matrix.coe_reindexRingEquiv]
    change Matrix.reindex σ σ (Matrix.reindex σ.symm σ.symm (ψ (Matrix.reindex σ σ
      (Matrix.reindex σ.symm σ.symm Y)))) = ψ Y
    have hid₁ : Matrix.reindex σ σ (Matrix.reindex σ.symm σ.symm Y) = Y := by
      ext b₁ b₂; simp
    rw [hid₁]
    ext b₁ b₂; simp
  map_mul' φ₁ φ₂ := by
    ext Y : 1
    simp only [MulEquiv.trans_apply,
      RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv, Matrix.symm_reindexRingEquiv,
      Matrix.coe_reindexRingEquiv, MulAut.mul_apply]
    have hid : ∀ Z : Matrix α α ℂ,
        Matrix.reindex σ.symm σ.symm (Matrix.reindex σ σ Z) = Z := fun Z ↦ by ext a₁ a₂; simp
    rw [hid]

private lemma permConjMulAut_adUnit {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (σ : α ≃ β) (U : Matrix.unitaryGroup α ℂ) :
    permConjMulAut σ (adUnit U) = adUnit (permConjUnit σ U) := by
  ext Y : 1
  have hinv : ((permConjUnit σ U)⁻¹).1 = Matrix.reindex σ σ (U⁻¹).1 := by
    rw [← map_inv (permConjUnit σ) U, permConjUnit_val, permMat_mul_mul_conjTranspose]
  simp only [permConjMulAut, MulEquiv.coe_mk, Equiv.coe_fn_mk, MulEquiv.trans_apply,
    RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv, Matrix.symm_reindexRingEquiv,
    Matrix.coe_reindexRingEquiv, adUnit_apply, permConjUnit_val, permMat_mul_mul_conjTranspose,
    hinv]
  have hid : Matrix.reindex σ σ (Matrix.reindex σ.symm σ.symm Y) = Y := by ext b₁ b₂; simp
  rw [reindex_mul, reindex_mul, hid]

private lemma map_adUnit_subgroup {k ℓ : ℕ} (d : Fin k → ℕ) (d' : Fin ℓ → ℕ)
    (σ : MultiIdx d ≃ MultiIdx d')
    {H : Subgroup (Matrix.unitaryGroup (MultiIdx d) ℂ)}
    {H' : Subgroup (Matrix.unitaryGroup (MultiIdx d') ℂ)}
    (hH : H.map (permConjUnit σ).toMonoidHom = H') :
    (H.map adUnit).map (permConjMulAut σ).toMonoidHom = H'.map adUnit := by
  have hcomp : (permConjMulAut σ).toMonoidHom.comp adUnit =
      adUnit.comp (permConjUnit σ).toMonoidHom := by
    ext U : 1; exact permConjMulAut_adUnit σ U
  rw [Subgroup.map_map, hcomp, ← Subgroup.map_map, hH]

/-- Proposition 3.1 (part 2, `\label{equivalent}`): isomorphic configuration spaces induce an
isomorphism between the natural projective Clifford group exact sequences. -/
noncomputable def projCliffordExtensionIsoOfAddEquiv {k ℓ : ℕ} (d : Fin k → ℕ) (d' : Fin ℓ → ℕ)
    [∀ i, NeZero (d i)] [∀ j, NeZero (d' j)]
    (e : (∀ i : Fin k, ZMod (d i)) ≃+ (∀ j : Fin ℓ, ZMod (d' j))) :
    GroupExtensionIso (projCliffordExtension d) (projCliffordExtension d') :=
  let σ := multiIdxEquivOfAddEquiv d d' e
  let hheis : (projHeisenbergGroup d).map (permConjMulAut σ).toMonoidHom =
      projHeisenbergGroup d' := by
    rw [projHeisenbergGroup_def, projHeisenbergGroup_def]
    exact map_adUnit_subgroup d d' σ (map_heisenbergGroup_of_addEquiv d d' e)
  let hclif : (projCliffordGroup d).map (permConjMulAut σ).toMonoidHom =
      projCliffordGroup d' := by
    rw [projCliffordGroup_def, projCliffordGroup_def]
    exact map_adUnit_subgroup d d' σ (map_cliffordGroup_of_addEquiv d d' e)
  let midEq := subgroupMapEquiv (permConjMulAut σ) hclif
  let hker₁ : (projCliffordToSp d).ker = (projHeisenbergGroup d).subgroupOf (projCliffordGroup d) :=
    by ext φ; exact mem_ker_projCliffordToSp_iff d φ
  let hker₂ : (projCliffordToSp d').ker =
      (projHeisenbergGroup d').subgroupOf (projCliffordGroup d') := by
    ext φ; exact mem_ker_projCliffordToSp_iff d' φ
  let hsub := subgroupOfMapEq (permConjMulAut σ) hheis hclif
  { kerEquiv := subgroupMapEquiv (permConjMulAut σ) hheis
    midEquiv := midEq
    quotEquiv := spEquivViaExtension (projCliffordToSp d) (projCliffordToSp_surjective d) hker₁
      (projCliffordToSp d') (projCliffordToSp_surjective d') hker₂ midEq hsub
    inl_comm := fun φ ↦ by
      apply Subtype.ext
      change permConjMulAut σ ((projCliffordExtension d).inl φ : MulAut _) =
        ((projCliffordExtension d').inl _ : MulAut _)
      rw [projCliffordExtension_inl_apply, projCliffordExtension_inl_apply]; rfl
    rightHom_comm := fun φ ↦ by
      simp only [projCliffordExtension_rightHom]
      exact (spEquivViaExtension_apply (projCliffordToSp d) (projCliffordToSp_surjective d) hker₁
        (projCliffordToSp d') (projCliffordToSp_surjective d') hker₂ midEq hsub φ).symm }

/-- Proposition 3.1 (splitting equivalence for linear Clifford groups, `\label{equivalent}`):
isomorphic configuration spaces yield simultaneously splitting linear Clifford extensions. -/
theorem cliffordExtension_nonempty_splitting_iff_of_addEquiv {k ℓ : ℕ}
    (d : Fin k → ℕ) (d' : Fin ℓ → ℕ) [∀ i, NeZero (d i)] [∀ j, NeZero (d' j)]
    (e : (∀ i : Fin k, ZMod (d i)) ≃+ (∀ j : Fin ℓ, ZMod (d' j))) :
    Nonempty (cliffordExtension d).Splitting ↔ Nonempty (cliffordExtension d').Splitting :=
  (cliffordExtensionIsoOfAddEquiv d d' e).nonempty_splitting_iff

/-- Proposition 3.1 (splitting equivalence for projective Clifford groups, `\label{equivalent}`):
isomorphic configuration spaces yield simultaneously splitting projective Clifford extensions. -/
theorem projCliffordExtension_nonempty_splitting_iff_of_addEquiv {k ℓ : ℕ}
    (d : Fin k → ℕ) (d' : Fin ℓ → ℕ) [∀ i, NeZero (d i)] [∀ j, NeZero (d' j)]
    (e : (∀ i : Fin k, ZMod (d i)) ≃+ (∀ j : Fin ℓ, ZMod (d' j))) :
    Nonempty (projCliffordExtension d).Splitting ↔
      Nonempty (projCliffordExtension d').Splitting :=
  (projCliffordExtensionIsoOfAddEquiv d d' e).nonempty_splitting_iff

/-! ### Proposition 3.2: Linear splitting implies projective splitting -/

/-- Proposition 3.2 (`\label{linear_to_projective}`): pushforward of a right splitting from the
linear Clifford exact sequence to the projective Clifford exact sequence via $U \mapsto
\mathrm{Ad}_U$. -/
noncomputable def cliffordExtension_splitting_to_projCliffordExtension {k : ℕ}
    (d : Fin k → ℕ) [∀ i, NeZero (d i)] (s : (cliffordExtension d).Splitting) :
    (projCliffordExtension d).Splitting where
  toMonoidHom := (cliffordToProjClifford d).comp s.toMonoidHom
  rightInverse_rightHom g := by
    rw [projCliffordExtension_rightHom]
    change projCliffordToSp d (cliffordToProjClifford d (s g)) = g
    rw [← cliffordToSp_apply, ← cliffordExtension_rightHom]
    exact s.rightHom_splitting g

/-- Proposition 3.2 (`\label{linear_to_projective}`): if the linear Clifford extension splits,
then the projective Clifford extension splits as well. -/
theorem nonempty_projClifford_splitting_of_clifford_splitting {k : ℕ}
    (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    Nonempty (cliffordExtension d).Splitting → Nonempty (projCliffordExtension d).Splitting :=
  fun ⟨s⟩ ↦ ⟨cliffordExtension_splitting_to_projCliffordExtension d s⟩

/-! ### Lemma 3.3: Uniqueness of invertible Kronecker factors up to scalar -/

/-- Lemma 3.3 (`\label{decomp}`): if $A \otimes B = A' \otimes B'$ for invertible complex
matrices $A, B$, then there exists $\lambda \in \mathbb{C} \setminus \{0\}$ with
$A' = \lambda A$ and $B' = \lambda^{-1} B$. -/
theorem eq_smul_and_inv_smul_of_kron_eq {α β : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β]
    {A A' : Matrix α α ℂ} {B B' : Matrix β β ℂ} (hA : IsUnit A) (hB : IsUnit B)
    (hkron : A ⊗ₖ B = A' ⊗ₖ B') :
    ∃ c : ℂ, c ≠ 0 ∧ A' = c • A ∧ B' = c⁻¹ • B := by
  obtain ⟨a₀⟩ := ‹Nonempty α›; obtain ⟨b₀⟩ := ‹Nonempty β›
  let uA := hA.unit; let uB := hB.unit
  let X : Matrix α α ℂ := A' * (↑uA⁻¹ : Matrix α α ℂ)
  let Y : Matrix β β ℂ := B' * (↑uB⁻¹ : Matrix β β ℂ)
  have hXY : X ⊗ₖ Y = (1 : Matrix (α × β) (α × β) ℂ) := by
    calc X ⊗ₖ Y = (A' ⊗ₖ B') * ((↑uA⁻¹ : Matrix α α ℂ) ⊗ₖ (↑uB⁻¹ : Matrix β β ℂ)) := by
          rw [← Matrix.mul_kronecker_mul]
      _ = (A * (↑uA⁻¹ : Matrix α α ℂ)) ⊗ₖ (B * (↑uB⁻¹ : Matrix β β ℂ)) := by
          rw [← hkron, Matrix.mul_kronecker_mul]
      _ = (1 : Matrix α α ℂ) ⊗ₖ (1 : Matrix β β ℂ) := by
          rw [show A * (↑uA⁻¹ : Matrix α α ℂ) = 1 from by simpa [uA] using Units.mul_inv uA,
            show B * (↑uB⁻¹ : Matrix β β ℂ) = 1 from by simpa [uB] using Units.mul_inv uB]
      _ = 1 := Matrix.one_kronecker_one
  have h00 : X a₀ a₀ * Y b₀ b₀ = 1 := by
    simpa [Matrix.kronecker_apply] using congr_fun (congr_fun hXY (a₀, b₀)) (a₀, b₀)
  let c : ℂ := X a₀ a₀
  have hc_ne : c ≠ 0 := left_ne_zero_of_mul_eq_one h00
  have hY00 : Y b₀ b₀ = c⁻¹ := eq_inv_of_mul_eq_one_right h00
  have hX_eq : X = c • (1 : Matrix α α ℂ) := by
    ext a₁ a₂
    have h := congr_fun (congr_fun hXY (a₁, b₀)) (a₂, b₀)
    simp only [Matrix.kronecker_apply, Matrix.one_apply, Prod.mk.injEq, and_true, hY00] at h
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases ha : a₁ = a₂
    · subst ha; simp only [↓reduceIte, mul_one] at h ⊢; exact eq_of_mul_inv_eq_one h
    · simp only [ha, ↓reduceIte, mul_zero] at h ⊢
      exact (mul_eq_zero.mp h).resolve_right (inv_ne_zero hc_ne)
  have hY_eq : Y = c⁻¹ • (1 : Matrix β β ℂ) := by
    ext b₁ b₂
    have h := congr_fun (congr_fun hXY (a₀, b₁)) (a₀, b₂)
    simp only [Matrix.kronecker_apply, Matrix.one_apply, Prod.mk.injEq, true_and] at h
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hb : b₁ = b₂
    · subst hb; simp only [↓reduceIte, mul_one] at h ⊢; exact eq_inv_of_mul_eq_one_right h
    · simp only [hb, ↓reduceIte, mul_zero] at h ⊢
      exact (mul_eq_zero.mp h).resolve_left hc_ne
  refine ⟨c, hc_ne, ?_, ?_⟩
  · have hA' : A' = X * A := by
      have hu : (↑uA⁻¹ : Matrix α α ℂ) * A = 1 := by simpa [uA] using Units.inv_mul uA
      rw [mul_assoc, hu, mul_one]
    rw [hA', hX_eq, smul_mul_assoc, one_mul]
  · have hB' : B' = Y * B := by
      have hu : (↑uB⁻¹ : Matrix β β ℂ) * B = 1 := by simpa [uB] using Units.inv_mul uB
      rw [mul_assoc, hu, mul_one]
    rw [hB', hY_eq, smul_mul_assoc, one_mul]

private lemma unitaryGroup_isUnit {γ : Type*} [Fintype γ] [DecidableEq γ]
    (W : Matrix.unitaryGroup γ ℂ) : IsUnit W.1 :=
  ⟨⟨W.1, (W⁻¹).1, by rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one],
    by rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]⟩, rfl⟩

/-- Unitary specialization of Lemma 3.3 (`\label{decomp}`): if $U \otimes V = U' \otimes V'$ for
unitary matrices, then $U' = z U$ and $V' = z^{-1} V$ for some $z \in \mathrm{U}(1)$. -/
theorem unitary_eq_smul_and_inv_smul_of_kron_eq {α β : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β]
    {U U' : Matrix.unitaryGroup α ℂ} {V V' : Matrix.unitaryGroup β ℂ}
    (hkron : U.1 ⊗ₖ V.1 = U'.1 ⊗ₖ V'.1) :
    ∃ z : unitary ℂ, U' = scalarUnit α z * U ∧ V' = scalarUnit β z⁻¹ * V := by
  obtain ⟨c, _, hcU, hcV⟩ :=
    eq_smul_and_inv_smul_of_kron_eq (unitaryGroup_isUnit U) (unitaryGroup_isUnit V) hkron
  have hc_mem : c ∈ unitary ℂ := by
    obtain ⟨a₀⟩ := ‹Nonempty α›
    have h1 : (U'.1ᴴ * U'.1) a₀ a₀ = 1 := by
      have hu : U'.1ᴴ * U'.1 = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U'
      simp [hu]
    rw [hcU, Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul] at h1
    have hu : U.1ᴴ * U.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
    rw [hu, Matrix.smul_apply, Matrix.one_apply, ite_eq_left_iff.mpr fun hc ↦ (hc rfl).elim,
      smul_eq_mul, mul_one, RCLike.star_def] at h1
    exact Unitary.mem_iff_star_mul_self.mpr h1
  let z : unitary ℂ := ⟨c, hc_mem⟩
  refine ⟨z, Subtype.ext ?_, Subtype.ext ?_⟩
  · simp [z, hcU, Submonoid.coe_mul, scalarUnit_val]
  · have hinv : (z⁻¹).1 = c⁻¹ := by
      have hu : z.1 * (z⁻¹).1 = 1 := by
        rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
      exact eq_inv_of_mul_eq_one_right hu
    simp [hinv, hcV, Submonoid.coe_mul, scalarUnit_val]

/-! ### Lemma 3.4 & Proposition 3.5: Tensor splitting and restriction of projective splittings -/

/-- Reindexing map embedding the tail coordinates `Fin (k - ℓ)` into `Fin k` starting at `ℓ`. -/
@[expose] def tailIdx {k ℓ : ℕ} (h : ℓ ≤ k) (j : Fin (k - ℓ)) : Fin k :=
  ⟨ℓ + j.1, by omega⟩

/-- Value of `tailIdx h j`. -/
@[simp]
theorem tailIdx_val {k ℓ : ℕ} (h : ℓ ≤ k) (j : Fin (k - ℓ)) :
    (tailIdx h j).1 = ℓ + j.1 := rfl

/-- Splitting equivalence `MultiIdx (d ∘ Fin.castLE h) × MultiIdx (d ∘ tailIdx h) ≃ MultiIdx d`. -/
@[expose] def splitMultiIdx {k ℓ : ℕ} (d : Fin k → ℕ) (h : ℓ ≤ k) :
    MultiIdx (d ∘ Fin.castLE h) × MultiIdx (d ∘ tailIdx h) ≃ MultiIdx d where
  toFun p i :=
    if hi : i.1 < ℓ then p.1 ⟨i.1, hi⟩
    else
      have hidx : tailIdx h ⟨i.1 - ℓ, by omega⟩ = i := Fin.ext (by dsimp [tailIdx]; omega)
      Fin.cast (congrArg d hidx) (p.2 ⟨i.1 - ℓ, by omega⟩)
  invFun x := (fun i ↦ x (Fin.castLE h i), fun j ↦ x (tailIdx h j))
  left_inv p := by
    ext i
    · simp
    · have hval : ∀ j' : Fin (k - ℓ), j' = i → (p.2 j').1 = (p.2 i).1 := by rintro j' rfl; rfl
      have hnot : ¬ (tailIdx h i).1 < ℓ := by dsimp [tailIdx]; omega
      dsimp only
      simp only [hnot, ↓reduceDIte, Fin.val_cast]
      exact hval _ (Fin.ext (by dsimp [tailIdx]; omega))
  right_inv x := by
    ext i
    by_cases hi : i.1 < ℓ
    · simp [hi]
    · simp only [hi, ↓reduceDIte, Fin.val_cast]
      have hidx : tailIdx h ⟨i.1 - ℓ, by omega⟩ = i := Fin.ext (by dsimp [tailIdx]; omega)
      have hval : ∀ j : Fin k, j = i → (x j).1 = (x i).1 := by rintro j rfl; rfl
      exact hval _ hidx

/-- Forward first-component evaluation of `(splitMultiIdx d h).symm`. -/
@[simp]
theorem splitMultiIdx_symm_fst {k ℓ : ℕ} (d : Fin k → ℕ) (h : ℓ ≤ k)
    (x : MultiIdx d) (i : Fin ℓ) : ((splitMultiIdx d h).symm x).1 i = x (Fin.castLE h i) := by rfl

/-- Forward second-component evaluation of `(splitMultiIdx d h).symm`. -/
@[simp]
theorem splitMultiIdx_symm_snd {k ℓ : ℕ} (d : Fin k → ℕ) (h : ℓ ≤ k)
    (x : MultiIdx d) (j : Fin (k - ℓ)) :
    ((splitMultiIdx d h).symm x).2 j = x (tailIdx h j) := by rfl

/-- Tensor product of matrices over `MultiIdx (d ∘ Fin.castLE h)` and `MultiIdx (d ∘ tailIdx h)`
reindexed onto `MultiIdx d`. -/
@[expose] def tensorSplitMat {k ℓ : ℕ} (d : Fin k → ℕ) (h : ℓ ≤ k)
    (A : Matrix (MultiIdx (d ∘ Fin.castLE h)) (MultiIdx (d ∘ Fin.castLE h)) ℂ)
    (B : Matrix (MultiIdx (d ∘ tailIdx h)) (MultiIdx (d ∘ tailIdx h)) ℂ) :
    Matrix (MultiIdx d) (MultiIdx d) ℂ :=
  Matrix.reindex (splitMultiIdx d h) (splitMultiIdx d h) (A ⊗ₖ B)

/-- Entrywise formula for `tensorSplitMat`. -/
@[simp]
theorem tensorSplitMat_apply {k ℓ : ℕ} (d : Fin k → ℕ) (h : ℓ ≤ k)
    (A : Matrix (MultiIdx (d ∘ Fin.castLE h)) (MultiIdx (d ∘ Fin.castLE h)) ℂ)
    (B : Matrix (MultiIdx (d ∘ tailIdx h)) (MultiIdx (d ∘ tailIdx h)) ℂ)
    (x y : MultiIdx d) :
    tensorSplitMat d h A B x y =
      A (fun i ↦ x (Fin.castLE h i)) (fun i ↦ y (Fin.castLE h i)) *
        B (fun j ↦ x (tailIdx h j)) (fun j ↦ y (tailIdx h j)) := by rfl

/-- Tensor product of unitary operators across the split `ℓ ≤ k`. -/
@[expose] def tensorSplitUnit {k ℓ : ℕ} (d : Fin k → ℕ) (h : ℓ ≤ k)
    (U₁ : Matrix.unitaryGroup (MultiIdx (d ∘ Fin.castLE h)) ℂ)
    (U₂ : Matrix.unitaryGroup (MultiIdx (d ∘ tailIdx h)) ℂ) :
    Matrix.unitaryGroup (MultiIdx d) ℂ :=
  ⟨tensorSplitMat d h U₁.1 U₂.1, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, tensorSplitMat,
      reindex_conjTranspose, ← reindex_mul, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul]
    have h1 : U₁.1ᴴ * U₁.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U₁
    have h2 : U₂.1ᴴ * U₂.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U₂
    rw [h1, h2, Matrix.one_kronecker_one, reindex_one]⟩

/-- Underlying matrix of `tensorSplitUnit`. -/
@[simp]
theorem tensorSplitUnit_val {k ℓ : ℕ} (d : Fin k → ℕ) (h : ℓ ≤ k)
    (U₁ : Matrix.unitaryGroup (MultiIdx (d ∘ Fin.castLE h)) ℂ)
    (U₂ : Matrix.unitaryGroup (MultiIdx (d ∘ tailIdx h)) ℂ) :
    (tensorSplitUnit d h U₁ U₂).1 = tensorSplitMat d h U₁.1 U₂.1 := rfl

/-- `tensorSplitUnit` preserves identity elements. -/
@[simp]
theorem tensorSplitUnit_one {k ℓ : ℕ} (d : Fin k → ℕ) (h : ℓ ≤ k) :
    tensorSplitUnit d h 1 1 = 1 :=
  Subtype.ext (by simp [tensorSplitMat])

/-- `tensorSplitUnit` preserves multiplication in each factor. -/
@[simp]
theorem tensorSplitUnit_mul {k ℓ : ℕ} (d : Fin k → ℕ) (h : ℓ ≤ k)
    (U₁ V₁ : Matrix.unitaryGroup (MultiIdx (d ∘ Fin.castLE h)) ℂ)
    (U₂ V₂ : Matrix.unitaryGroup (MultiIdx (d ∘ tailIdx h)) ℂ) :
    tensorSplitUnit d h (U₁ * V₁) (U₂ * V₂) =
      tensorSplitUnit d h U₁ U₂ * tensorSplitUnit d h V₁ V₂ :=
  Subtype.ext (by
    simp only [tensorSplitUnit_val, Submonoid.coe_mul, tensorSplitMat,
      Matrix.mul_kronecker_mul, reindex_mul])

/-- `tensorSplitUnit` commutes with inversion. -/
@[simp]
theorem tensorSplitUnit_inv {k ℓ : ℕ} (d : Fin k → ℕ) (h : ℓ ≤ k)
    (U₁ : Matrix.unitaryGroup (MultiIdx (d ∘ Fin.castLE h)) ℂ)
    (U₂ : Matrix.unitaryGroup (MultiIdx (d ∘ tailIdx h)) ℂ) :
    (tensorSplitUnit d h U₁ U₂)⁻¹ = tensorSplitUnit d h U₁⁻¹ U₂⁻¹ := by
  apply mul_left_cancel (a := tensorSplitUnit d h U₁ U₂)
  rw [mul_inv_cancel, ← tensorSplitUnit_mul, mul_inv_cancel, mul_inv_cancel, tensorSplitUnit_one]

/-- Scalar unitaries distribute across the left factor of `tensorSplitUnit`. -/
theorem tensorSplitUnit_scalar_left {k ℓ : ℕ} (d : Fin k → ℕ) (h : ℓ ≤ k) (z : unitary ℂ)
    (U₁ : Matrix.unitaryGroup (MultiIdx (d ∘ Fin.castLE h)) ℂ)
    (U₂ : Matrix.unitaryGroup (MultiIdx (d ∘ tailIdx h)) ℂ) :
    tensorSplitUnit d h (scalarUnit _ z * U₁) U₂ =
      scalarUnit (MultiIdx d) z * tensorSplitUnit d h U₁ U₂ :=
  Subtype.ext (by
    simp only [tensorSplitUnit_val, Submonoid.coe_mul, scalarUnit_val, smul_mul_assoc, one_mul,
      tensorSplitMat, Matrix.smul_kronecker, reindex_smul])

/-- Scalar unitaries distribute across the right factor of `tensorSplitUnit`. -/
theorem tensorSplitUnit_scalar_right {k ℓ : ℕ} (d : Fin k → ℕ) (h : ℓ ≤ k) (z : unitary ℂ)
    (U₁ : Matrix.unitaryGroup (MultiIdx (d ∘ Fin.castLE h)) ℂ)
    (U₂ : Matrix.unitaryGroup (MultiIdx (d ∘ tailIdx h)) ℂ) :
    tensorSplitUnit d h U₁ (scalarUnit _ z * U₂) =
      scalarUnit (MultiIdx d) z * tensorSplitUnit d h U₁ U₂ :=
  Subtype.ext (by
    simp only [tensorSplitUnit_val, Submonoid.coe_mul, scalarUnit_val, smul_mul_assoc, one_mul,
      tensorSplitMat, Matrix.kronecker_smul, reindex_smul])

/-- Uniqueness up to scalar unitary for `tensorSplitUnit`. -/
theorem tensorSplitUnit_eq_iff {k ℓ : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] (h : ℓ ≤ k)
    (U₁ U₁' : Matrix.unitaryGroup (MultiIdx (d ∘ Fin.castLE h)) ℂ)
    (U₂ U₂' : Matrix.unitaryGroup (MultiIdx (d ∘ tailIdx h)) ℂ) :
    tensorSplitUnit d h U₁ U₂ = tensorSplitUnit d h U₁' U₂' ↔
      ∃ z : unitary ℂ, U₁' = scalarUnit _ z * U₁ ∧ U₂' = scalarUnit _ z⁻¹ * U₂ := by
  have : Nonempty (MultiIdx (d ∘ Fin.castLE h)) := ⟨fun _ ↦ 0⟩
  have : Nonempty (MultiIdx (d ∘ tailIdx h)) := ⟨fun _ ↦ 0⟩
  constructor
  · intro heq
    have hkron : U₁.1 ⊗ₖ U₂.1 = U₁'.1 ⊗ₖ U₂'.1 :=
      (Matrix.reindex (splitMultiIdx d h) (splitMultiIdx d h)).injective (congrArg Subtype.val heq)
    exact unitary_eq_smul_and_inv_smul_of_kron_eq hkron
  · rintro ⟨z, rfl, rfl⟩
    rw [tensorSplitUnit_scalar_left, tensorSplitUnit_scalar_right, ← mul_assoc, scalarUnit_mul,
      mul_inv_cancel, scalarUnit_one, one_mul]

/-- Join prefix exponents `Fin ℓ → ℤ` and tail exponents `Fin (k - ℓ) → ℤ` into `Fin k → ℤ`. -/
@[expose] def joinExps {k ℓ : ℕ} (h : ℓ ≤ k) (a₁ : Fin ℓ → ℤ) (a₂ : Fin (k - ℓ) → ℤ) :
    Fin k → ℤ :=
  fun i ↦ if hi : i.1 < ℓ then a₁ ⟨i.1, hi⟩ else a₂ ⟨i.1 - ℓ, by omega⟩

@[simp]
private lemma joinExps_castLE {k ℓ : ℕ} (h : ℓ ≤ k) (a₁ : Fin ℓ → ℤ) (a₂ : Fin (k - ℓ) → ℤ)
    (i : Fin ℓ) : joinExps h a₁ a₂ (Fin.castLE h i) = a₁ i := by simp [joinExps]

@[simp]
private lemma joinExps_tailIdx {k ℓ : ℕ} (h : ℓ ≤ k) (a₁ : Fin ℓ → ℤ) (a₂ : Fin (k - ℓ) → ℤ)
    (j : Fin (k - ℓ)) : joinExps h a₁ a₂ (tailIdx h j) = a₂ j := by
  simp [joinExps, tailIdx_val, not_lt.mpr (Nat.le_add_right ℓ _)]

@[simp]
private lemma joinExps_comp {k ℓ : ℕ} (h : ℓ ≤ k) (a : Fin k → ℤ) :
    joinExps h (a ∘ Fin.castLE h) (a ∘ tailIdx h) = a := by
  ext i; by_cases hi : i.1 < ℓ
  · simp [joinExps, hi]
  · simp only [joinExps, hi, ↓reduceDIte, Function.comp_apply]
    exact congrArg a (Fin.ext (by dsimp [tailIdx]; omega))

private lemma prod_fin_split {k ℓ : ℕ} (h : ℓ ≤ k) (f : Fin k → ℂ) :
    (∏ i : Fin k, f i) =
      (∏ i : Fin ℓ, f (Fin.castLE h i)) * (∏ j : Fin (k - ℓ), f (tailIdx h j)) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin k ↦ i.1 < ℓ)]
  congr 1 <;> symm
  · exact Finset.prod_bij (fun (i : Fin ℓ) _ ↦ Fin.castLE h i)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ hEq ↦ Fin.castLE_injective h hEq)
      (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  · exact Finset.prod_bij (fun (j : Fin (k - ℓ)) _ ↦ tailIdx h j)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [tailIdx]; omega⟩)
      (fun _ _ _ _ hEq ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val hEq)))
      (fun i hi ↦ by
        have hge : ¬ i.1 < ℓ := (Finset.mem_filter.mp hi).2
        exact ⟨⟨i.1 - ℓ, by omega⟩, Finset.mem_univ _,
          Fin.ext (by dsimp [tailIdx]; omega)⟩)
      (fun _ _ ↦ rfl)

/-- Tensor splitting commutes with `weylOp`. -/
theorem tensorSplitUnit_weylOp {k ℓ : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] (h : ℓ ≤ k)
    (a₁ b₁ : Fin ℓ → ℤ) (a₂ b₂ : Fin (k - ℓ) → ℤ) :
    tensorSplitUnit d h (weylOp (d ∘ Fin.castLE h) a₁ b₁) (weylOp (d ∘ tailIdx h) a₂ b₂) =
      weylOp d (joinExps h a₁ a₂) (joinExps h b₁ b₂) := by
  apply Subtype.ext; ext x y
  rw [tensorSplitUnit_val, tensorSplitMat_apply, weylOp_def, weylOp_def, weylOp_def,
    kronUnit_val, kronUnit_val, kronUnit_val, kronProd_apply, kronProd_apply, kronProd_apply,
    prod_fin_split h]
  simp only [joinExps_castLE, joinExps_tailIdx, Function.comp_apply]

/-- Every Weyl operator `weylOp d a b` factors via `tensorSplitUnit`. -/
theorem weylOp_eq_tensorSplitUnit {k ℓ : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] (h : ℓ ≤ k)
    (a b : Fin k → ℤ) :
    weylOp d a b = tensorSplitUnit d h
      (weylOp (d ∘ Fin.castLE h) (a ∘ Fin.castLE h) (b ∘ Fin.castLE h))
      (weylOp (d ∘ tailIdx h) (a ∘ tailIdx h) (b ∘ tailIdx h)) := by
  rw [tensorSplitUnit_weylOp, joinExps_comp, joinExps_comp]

private lemma tensorSplitUnit_mem_heisenbergGroup {k ℓ : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (h : ℓ ≤ k) {U₁ : Matrix.unitaryGroup (MultiIdx (d ∘ Fin.castLE h)) ℂ}
    {U₂ : Matrix.unitaryGroup (MultiIdx (d ∘ tailIdx h)) ℂ}
    (h₁ : U₁ ∈ heisenbergGroup (d ∘ Fin.castLE h))
    (h₂ : U₂ ∈ heisenbergGroup (d ∘ tailIdx h)) :
    tensorSplitUnit d h U₁ U₂ ∈ heisenbergGroup d := by
  rcases (mem_heisenbergGroup_iff _ U₁).mp h₁ with ⟨z₁, a₁, b₁, rfl⟩
  rcases (mem_heisenbergGroup_iff _ U₂).mp h₂ with ⟨z₂, a₂, b₂, rfl⟩
  rw [tensorSplitUnit_scalar_left, tensorSplitUnit_scalar_right, tensorSplitUnit_weylOp,
    ← mul_assoc, scalarUnit_mul]
  exact (heisenbergGroup d).mul_mem (scalarUnit_mem_heisenbergGroup d _)
    (weylOp_mem_heisenbergGroup d _ _)

private lemma tensorSplitUnit_conj_mem_heisenberg {k ℓ : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (h : ℓ ≤ k) {U₁ : Matrix.unitaryGroup (MultiIdx (d ∘ Fin.castLE h)) ℂ}
    {U₂ : Matrix.unitaryGroup (MultiIdx (d ∘ tailIdx h)) ℂ}
    (h₁ : U₁ ∈ cliffordGroup (d ∘ Fin.castLE h))
    (h₂ : U₂ ∈ cliffordGroup (d ∘ tailIdx h)) {g : Matrix.unitaryGroup (MultiIdx d) ℂ}
    (hg : g ∈ heisenbergGroup d) :
    tensorSplitUnit d h U₁ U₂ * g * (tensorSplitUnit d h U₁ U₂)⁻¹ ∈ heisenbergGroup d := by
  rw [mem_cliffordGroup_iff] at h₁ h₂
  rcases (mem_heisenbergGroup_iff d g).mp hg with ⟨z, a, b, rfl⟩
  rw [weylOp_eq_tensorSplitUnit d h a b, ← mul_assoc (tensorSplitUnit d h U₁ U₂),
    mul_assoc (tensorSplitUnit d h U₁ U₂) (scalarUnit _ z),
    ← mul_assoc (tensorSplitUnit d h U₁ U₂) (scalarUnit _ z),
    ← scalarUnit_comm (MultiIdx d) z (tensorSplitUnit d h U₁ U₂),
    mul_assoc (scalarUnit _ z), mul_assoc (scalarUnit _ z),
    tensorSplitUnit_inv, ← tensorSplitUnit_mul, ← tensorSplitUnit_mul]
  exact (heisenbergGroup d).mul_mem (scalarUnit_mem_heisenbergGroup d z)
    (tensorSplitUnit_mem_heisenbergGroup d h
      ((h₁ _).mp (weylOp_mem_heisenbergGroup _ _ _))
      ((h₂ _).mp (weylOp_mem_heisenbergGroup _ _ _)))

/-- Tensor product of Clifford operators on prefix and tail subsystems lies in `cliffordGroup d`. -/
theorem tensorSplitUnit_mem_cliffordGroup {k ℓ : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (h : ℓ ≤ k) {U₁ : Matrix.unitaryGroup (MultiIdx (d ∘ Fin.castLE h)) ℂ}
    {U₂ : Matrix.unitaryGroup (MultiIdx (d ∘ tailIdx h)) ℂ}
    (h₁ : U₁ ∈ cliffordGroup (d ∘ Fin.castLE h))
    (h₂ : U₂ ∈ cliffordGroup (d ∘ tailIdx h)) :
    tensorSplitUnit d h U₁ U₂ ∈ cliffordGroup d := by
  rw [mem_cliffordGroup_iff]
  intro g
  refine ⟨tensorSplitUnit_conj_mem_heisenberg d h h₁ h₂, fun hg ↦ ?_⟩
  have hinv := tensorSplitUnit_conj_mem_heisenberg d h
    ((cliffordGroup _).inv_mem h₁) ((cliffordGroup _).inv_mem h₂) hg
  rw [← tensorSplitUnit_inv, inv_inv] at hinv
  simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at hinv
  exact hinv

private lemma smatBlockEmbed_actFst_snd {k ℓ : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (h : ℓ ≤ k) (A : SMat (d ∘ Fin.castLE h)) (a b : Fin k → ℤ) :
    (smatBlockEmbed d h A).actFst a b =
      joinExps h (A.actFst (a ∘ Fin.castLE h) (b ∘ Fin.castLE h)) (a ∘ tailIdx h) ∧
    (smatBlockEmbed d h A).actSnd a b =
      joinExps h (A.actSnd (a ∘ Fin.castLE h) (b ∘ Fin.castLE h)) (b ∘ tailIdx h) := by
  have hsum : ∀ (i : Fin k) (α : Fin 2),
      (∑ j : Fin k, ((smatBlockEmbed d h A).toMatrix (i, α) (j, 0) * a j +
          (smatBlockEmbed d h A).toMatrix (i, α) (j, 1) * b j)) =
        if hi : i.1 < ℓ then
          ∑ j : Fin ℓ, (A.toMatrix (⟨i.1, hi⟩, α) (j, 0) * a (Fin.castLE h j) +
            A.toMatrix (⟨i.1, hi⟩, α) (j, 1) * b (Fin.castLE h j))
        else if α = 0 then a i else b i := by
    intro i α
    by_cases hi : i.1 < ℓ
    · simp only [hi, ↓reduceDIte]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k ↦ j.1 < ℓ)]
      have hzero : (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ ¬ j.1 < ℓ),
          ((smatBlockEmbed d h A).toMatrix (i, α) (j, 0) * a j +
            (smatBlockEmbed d h A).toMatrix (i, α) (j, 1) * b j)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          simp [SMat.toMatrix_apply,
            smatBlockEmbed_blk_lt_ge d h A hi (Finset.mem_filter.mp hj).2]
      rw [hzero, add_zero]; symm
      refine Finset.sum_bij (fun (j : Fin ℓ) _ ↦ Fin.castLE h j)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
        (fun _ _ _ _ hEq ↦ Fin.castLE_injective h hEq)
        (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        fun j _ ↦ ?_
      have hj : (Fin.castLE h j).1 < ℓ := j.2
      simp [SMat.toMatrix_apply, smatBlockEmbed_blk_lt d h A hi hj, Function.comp_apply]
    · simp only [hi, ↓reduceDIte]
      rw [Finset.sum_eq_single i]
      · simp only [SMat.toMatrix_apply, smatBlockEmbed_blk_ge d h A hi, ↓reduceIte, Nat.gcd_self,
          Matrix.one_apply]
        rw [Nat.div_self (NeZero.pos (d i))]
        fin_cases α <;> simp
      · intro j _ hji; simp [SMat.toMatrix_apply, smatBlockEmbed_blk_ge d h A hi, hji.symm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  constructor <;> ext i
  · rw [SMat.actFst_apply, hsum i 0]
    by_cases hi : i.1 < ℓ
    · simp [hi, joinExps, SMat.actFst_apply]
    · simp only [hi, ↓reduceDIte, ↓reduceIte, joinExps, Function.comp_apply]
      exact congrArg a (Fin.ext (by dsimp [tailIdx]; omega))
  · rw [SMat.actSnd_apply, hsum i 1]
    by_cases hi : i.1 < ℓ
    · simp [hi, joinExps, SMat.actSnd_apply]
    · simp only [hi, ↓reduceDIte, Fin.one_eq_zero_iff, joinExps, Function.comp_apply]
      exact congrArg b (Fin.ext (by dsimp [tailIdx]; omega))

/-- Projective symplectic projection of `adUnit (tensorSplitUnit d h U₁.1 1)` equals
`spBlockEmbed d h (projCliffordToSp _ ⟨adUnit U₁.1, ...⟩)`. -/
theorem projCliffordToSp_adUnit_tensorSplitUnit_one {k ℓ : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (h : ℓ ≤ k) (U₁ : cliffordGroup (d ∘ Fin.castLE h)) :
    projCliffordToSp d
        ⟨adUnit (tensorSplitUnit d h U₁.1 1),
          (adUnit_mem_projCliffordGroup_iff d _).mpr
            (tensorSplitUnit_mem_cliffordGroup d h U₁.2 (cliffordGroup _).one_mem)⟩ =
      spBlockEmbed d h
        (projCliffordToSp (d ∘ Fin.castLE h)
          ⟨adUnit U₁.1, (adUnit_mem_projCliffordGroup_iff _ _).mpr U₁.2⟩) := by
  set φ₁ : projCliffordGroup (d ∘ Fin.castLE h) :=
    ⟨adUnit U₁.1, (adUnit_mem_projCliffordGroup_iff _ _).mpr U₁.2⟩
  rcases Sp.exists_rep (projCliffordToSp (d ∘ Fin.castLE h) φ₁) with ⟨A, hA, hA_eq⟩
  have hspec := projCliffordToSp_spec (d ∘ Fin.castLE h) φ₁
  rw [hA_eq, isSympAction_def] at hspec
  rw [projCliffordToSp_eq_iff, hA_eq, spBlockEmbed_mkOfSMat]
  refine isSympAction_of_rep d (Sp.mkOfSMat_val _ _).symm fun a b ↦ ?_
  obtain ⟨z, hz⟩ := hspec A (Sp.mkOfSMat_val A hA).symm (a ∘ Fin.castLE h) (b ∘ Fin.castLE h)
  have hz_unit : U₁.1 * weylOp _ (a ∘ Fin.castLE h) (b ∘ Fin.castLE h) * U₁.1⁻¹ =
      scalarUnit _ z * weylOp _ (A.actFst (a ∘ Fin.castLE h) (b ∘ Fin.castLE h))
        (A.actSnd (a ∘ Fin.castLE h) (b ∘ Fin.castLE h)) :=
    Subtype.ext (by simpa [φ₁, adUnit_apply, Submonoid.coe_mul] using hz)
  refine ⟨z, ?_⟩
  have hact := smatBlockEmbed_actFst_snd d h A a b
  have hconj : tensorSplitUnit d h U₁.1 1 * weylOp d a b * (tensorSplitUnit d h U₁.1 1)⁻¹ =
      scalarUnit (MultiIdx d) z *
        weylOp d ((smatBlockEmbed d h A).actFst a b) ((smatBlockEmbed d h A).actSnd a b) := by
    rw [weylOp_eq_tensorSplitUnit d h a b, tensorSplitUnit_inv, inv_one,
      ← tensorSplitUnit_mul, ← tensorSplitUnit_mul, mul_one, one_mul, hz_unit,
      tensorSplitUnit_scalar_left, tensorSplitUnit_weylOp, hact.1, hact.2]
  simpa [adUnit_apply, Submonoid.coe_mul] using congrArg Subtype.val hconj

/-- Lemma 3.4 (`\label{lemma_1.3}`): every unitary operator $U$ with
$\mathrm{Ad}_U \in \overline{\mathcal{C}}_d$ and
$\overline{\pi}(\mathrm{Ad}_U) = \mathrm{diag}(s, I)$ factors as $U = U_1 \otimes U_2$ with
$\mathrm{Ad}_{U_1} \in \overline{\mathcal{C}}_{(d_1,\dots,d_\ell)}$ and
$\overline{\pi'}(\mathrm{Ad}_{U_1}) = s$, uniquely up to a scalar phase. -/
theorem exists_tensorSplit_of_projCliffordToSp_eq_spBlockEmbed {k ℓ : ℕ}
    (d : Fin k → ℕ) [∀ i, NeZero (d i)] (h : ℓ ≤ k)
    (s : Sp (d ∘ Fin.castLE h)) (U : Matrix.unitaryGroup (MultiIdx d) ℂ)
    (hU_clif : adUnit U ∈ projCliffordGroup d)
    (hU_sp : projCliffordToSp d ⟨adUnit U, hU_clif⟩ = spBlockEmbed d h s) :
    ∃ (U₁ : Matrix.unitaryGroup (MultiIdx (d ∘ Fin.castLE h)) ℂ)
      (U₂ : Matrix.unitaryGroup (MultiIdx (d ∘ tailIdx h)) ℂ)
      (hU₁ : adUnit U₁ ∈ projCliffordGroup (d ∘ Fin.castLE h)),
      U = tensorSplitUnit d h U₁ U₂ ∧
      projCliffordToSp (d ∘ Fin.castLE h) ⟨adUnit U₁, hU₁⟩ = s ∧
      ∀ (U₁' : Matrix.unitaryGroup (MultiIdx (d ∘ Fin.castLE h)) ℂ)
        (U₂' : Matrix.unitaryGroup (MultiIdx (d ∘ tailIdx h)) ℂ),
        U = tensorSplitUnit d h U₁' U₂' →
        ∃ z : unitary ℂ, U₁' = scalarUnit _ z * U₁ ∧ U₂' = scalarUnit _ z⁻¹ * U₂ := by
  obtain ⟨φ₁, hφ₁⟩ := projCliffordToSp_surjective (d ∘ Fin.castLE h) s
  rcases (mem_projCliffordGroup_iff _ φ₁.1).mp φ₁.2 with ⟨V₁, hV₁_mem, hV₁_ad⟩
  have hV₁_sp : projCliffordToSp (d ∘ Fin.castLE h)
      ⟨adUnit V₁, (adUnit_mem_projCliffordGroup_iff _ _).mpr hV₁_mem⟩ = s := by
    have hEq : (⟨adUnit V₁, (adUnit_mem_projCliffordGroup_iff _ _).mpr hV₁_mem⟩ :
        projCliffordGroup (d ∘ Fin.castLE h)) = φ₁ := Subtype.ext hV₁_ad
    rwa [hEq]
  let Vext_mem : tensorSplitUnit d h V₁ 1 ∈ cliffordGroup d :=
    tensorSplitUnit_mem_cliffordGroup d h hV₁_mem (cliffordGroup _).one_mem
  let φext : projCliffordGroup d :=
    ⟨adUnit (tensorSplitUnit d h V₁ 1), (adUnit_mem_projCliffordGroup_iff d _).mpr Vext_mem⟩
  have hφext_sp : projCliffordToSp d φext = spBlockEmbed d h s := by
    rw [← hV₁_sp]; exact projCliffordToSp_adUnit_tensorSplitUnit_one d h ⟨V₁, hV₁_mem⟩
  have hker_proj : φext⁻¹ * ⟨adUnit U, hU_clif⟩ ∈ (projCliffordToSp d).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hφext_sp, hU_sp, inv_mul_cancel]
  rw [mem_ker_projCliffordToSp_iff] at hker_proj
  have had_ker : adUnit ((tensorSplitUnit d h V₁ 1)⁻¹ * U) ∈ projHeisenbergGroup d := by
    rw [map_mul, map_inv]; exact hker_proj
  rw [adUnit_mem_projHeisenbergGroup_iff] at had_ker
  rcases (mem_heisenbergGroup_iff d _).mp had_ker with ⟨z, a, b, hzab⟩
  have hU_eq : U = tensorSplitUnit d h V₁ 1 * (scalarUnit (MultiIdx d) z * weylOp d a b) := by
    rw [← hzab, ← mul_assoc, mul_inv_cancel, one_mul]
  let U₁ : Matrix.unitaryGroup (MultiIdx (d ∘ Fin.castLE h)) ℂ :=
    V₁ * weylOp (d ∘ Fin.castLE h) (a ∘ Fin.castLE h) (b ∘ Fin.castLE h)
  let U₂ : Matrix.unitaryGroup (MultiIdx (d ∘ tailIdx h)) ℂ :=
    scalarUnit (MultiIdx (d ∘ tailIdx h)) z *
      weylOp (d ∘ tailIdx h) (a ∘ tailIdx h) (b ∘ tailIdx h)
  have hU₁_mem : U₁ ∈ cliffordGroup (d ∘ Fin.castLE h) :=
    (cliffordGroup _).mul_mem hV₁_mem
      (heisenbergGroup_le_cliffordGroup _ (weylOp_mem_heisenbergGroup _ _ _))
  have hU₁_clif : adUnit U₁ ∈ projCliffordGroup (d ∘ Fin.castLE h) :=
    (adUnit_mem_projCliffordGroup_iff _ _).mpr hU₁_mem
  have hU_split : U = tensorSplitUnit d h U₁ U₂ := by
    rw [hU_eq, weylOp_eq_tensorSplitUnit d h a b, ← tensorSplitUnit_scalar_right,
      ← tensorSplitUnit_mul, one_mul]
  have hU₁_sp : projCliffordToSp (d ∘ Fin.castLE h) ⟨adUnit U₁, hU₁_clif⟩ = s := by
    let φW : projCliffordGroup (d ∘ Fin.castLE h) :=
      ⟨adUnit (weylOp (d ∘ Fin.castLE h) (a ∘ Fin.castLE h) (b ∘ Fin.castLE h)),
        (adUnit_mem_projCliffordGroup_iff _ _).mpr
          (heisenbergGroup_le_cliffordGroup _ (weylOp_mem_heisenbergGroup _ _ _))⟩
    have hφW_ker : φW ∈ (projCliffordToSp (d ∘ Fin.castLE h)).ker := by
      rw [mem_ker_projCliffordToSp_iff, mem_projHeisenbergGroup_iff]
      exact ⟨_, weylOp_mem_heisenbergGroup _ _ _, rfl⟩
    have hmul : (⟨adUnit U₁, hU₁_clif⟩ : projCliffordGroup (d ∘ Fin.castLE h)) =
        ⟨adUnit V₁, (adUnit_mem_projCliffordGroup_iff _ _).mpr hV₁_mem⟩ * φW :=
      Subtype.ext (map_mul adUnit _ _)
    rw [hmul, map_mul, MonoidHom.mem_ker.mp hφW_ker, mul_one, hV₁_sp]
  refine ⟨U₁, U₂, hU₁_clif, hU_split, hU₁_sp, fun U₁' U₂' hU' ↦ ?_⟩
  exact (tensorSplitUnit_eq_iff d h U₁ U₁' U₂ U₂').mp (hU_split.symm.trans hU')

private lemma splitting_spBlockEmbed_split {k ℓ : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (h : ℓ ≤ k) (s : (projCliffordExtension d).Splitting) (g : Sp (d ∘ Fin.castLE h)) :
    ∃ (U : Matrix.unitaryGroup (MultiIdx d) ℂ)
      (U₁ : Matrix.unitaryGroup (MultiIdx (d ∘ Fin.castLE h)) ℂ)
      (U₂ : Matrix.unitaryGroup (MultiIdx (d ∘ tailIdx h)) ℂ)
      (hU₁ : adUnit U₁ ∈ projCliffordGroup (d ∘ Fin.castLE h)),
      adUnit U = (s (spBlockEmbed d h g)).1 ∧ U = tensorSplitUnit d h U₁ U₂ ∧
      projCliffordToSp (d ∘ Fin.castLE h) ⟨adUnit U₁, hU₁⟩ = g := by
  rcases (mem_projCliffordGroup_iff d (s (spBlockEmbed d h g)).1).mp
      (s (spBlockEmbed d h g)).2 with ⟨U, hU, hU_eq⟩
  have hU_clif : adUnit U ∈ projCliffordGroup d := (adUnit_mem_projCliffordGroup_iff d U).mpr hU
  have hU_sp : projCliffordToSp d ⟨adUnit U, hU_clif⟩ = spBlockEmbed d h g := by
    have hsr : (⟨adUnit U, hU_clif⟩ : projCliffordGroup d) = s (spBlockEmbed d h g) :=
      Subtype.ext hU_eq
    rw [hsr, ← projCliffordExtension_rightHom]
    exact s.rightHom_splitting (spBlockEmbed d h g)
  obtain ⟨U₁, U₂, hU₁, hsplit, hU₁_sp, _⟩ :=
    exists_tensorSplit_of_projCliffordToSp_eq_spBlockEmbed d h g U hU_clif hU_sp
  exact ⟨U, U₁, U₂, hU₁, hU_eq, hsplit, hU₁_sp⟩

/-- Proposition 3.5 (`\label{short}`, explicit splitting): a right splitting of the projective
Clifford exact sequence restricts to a right splitting on any prefix subsystem
`d ∘ Fin.castLE h`. -/
noncomputable def projCliffordExtension_splitting_castLE {k ℓ : ℕ}
    (d : Fin k → ℕ) [∀ i, NeZero (d i)] (h : ℓ ≤ k)
    (s : (projCliffordExtension d).Splitting) :
    (projCliffordExtension (d ∘ Fin.castLE h)).Splitting := by
  let Rel : Sp (d ∘ Fin.castLE h) → projCliffordGroup (d ∘ Fin.castLE h) → Prop :=
    fun g φ₁ ↦
      ∃ (U : Matrix.unitaryGroup (MultiIdx d) ℂ)
        (U₁ : Matrix.unitaryGroup (MultiIdx (d ∘ Fin.castLE h)) ℂ)
        (U₂ : Matrix.unitaryGroup (MultiIdx (d ∘ tailIdx h)) ℂ),
        adUnit U = (s (spBlockEmbed d h g)).1 ∧ U = tensorSplitUnit d h U₁ U₂ ∧ φ₁.1 = adUnit U₁
  have hex_uniq : ∀ g : Sp (d ∘ Fin.castLE h),
      ∃! φ₁ : projCliffordGroup (d ∘ Fin.castLE h), Rel g φ₁ := fun g ↦ by
    obtain ⟨U, U₁, U₂, hU₁, hU_eq, hsplit, _⟩ := splitting_spBlockEmbed_split d h s g
    refine ⟨⟨adUnit U₁, hU₁⟩, ⟨U, U₁, U₂, hU_eq, hsplit, rfl⟩, ?_⟩
    rintro φ₁' ⟨U', U₁', U₂', hU'_eq, hsplit', hφ₁'_eq⟩
    obtain ⟨z, hz⟩ := (adUnit_eq_iff U' U).mp (hU'_eq.trans hU_eq.symm)
    have hcomb : tensorSplitUnit d h (scalarUnit _ z * U₁) U₂ =
        tensorSplitUnit d h U₁' U₂' := by
      rw [tensorSplitUnit_scalar_left, ← hsplit, ← hz, hsplit']
    obtain ⟨w, hw, _⟩ := (tensorSplitUnit_eq_iff d h _ U₁' U₂ U₂').mp hcomb
    apply Subtype.ext
    rw [hφ₁'_eq, hw, ← mul_assoc, scalarUnit_mul, map_mul, adUnit_scalarUnit, one_mul]
  have hrel_one : Rel 1 1 :=
    ⟨1, 1, 1, by simp [map_one], (tensorSplitUnit_one d h).symm, by simp [map_one]⟩
  have hrel_mul : ∀ {g₁ g₂ φ₁ φ₂}, Rel g₁ φ₁ → Rel g₂ φ₂ → Rel (g₁ * g₂) (φ₁ * φ₂) := by
    rintro g₁ g₂ φ₁ φ₂ ⟨U, U₁, U₂, hU, hspU, hφ₁⟩ ⟨V, V₁, V₂, hV, hspV, hφ₂⟩
    refine ⟨U * V, U₁ * V₁, U₂ * V₂, ?_, ?_, ?_⟩
    · rw [map_mul, hU, hV, ← Submonoid.coe_mul, ← map_mul, ← map_mul]
    · rw [hspU, hspV, tensorSplitUnit_mul]
    · rw [Submonoid.coe_mul, hφ₁, hφ₂, ← map_mul]
  have hrel_proj : ∀ g, projCliffordToSp (d ∘ Fin.castLE h) (hex_uniq g).choose = g := fun g ↦ by
    obtain ⟨U, U₁, U₂, hU₁, hU_eq, hsplit, hU₁_sp⟩ := splitting_spBlockEmbed_split d h s g
    have huniq := ((hex_uniq g).choose_spec.2 ⟨adUnit U₁, hU₁⟩
      ⟨U, U₁, U₂, hU_eq, hsplit, rfl⟩).symm
    rwa [huniq]
  exact
    { toFun := fun g ↦ (hex_uniq g).choose
      map_one' := ((hex_uniq 1).choose_spec.2 1 hrel_one).symm
      map_mul' := fun g₁ g₂ ↦ ((hex_uniq (g₁ * g₂)).choose_spec.2 _
        (hrel_mul (hex_uniq g₁).choose_spec.1 (hex_uniq g₂).choose_spec.1)).symm
      rightInverse_rightHom := fun g ↦ by
        rw [projCliffordExtension_rightHom]; exact hrel_proj g }

/-- Proposition 3.5 (`\label{short}`): if the projective Clifford exact sequence of a composite
system splits, then so does the projective Clifford exact sequence of any prefix subsystem. -/
theorem nonempty_projClifford_splitting_castLE {k ℓ : ℕ}
    (d : Fin k → ℕ) [∀ i, NeZero (d i)] (h : ℓ ≤ k) :
    Nonempty (projCliffordExtension d).Splitting →
      Nonempty (projCliffordExtension (d ∘ Fin.castLE h)).Splitting :=
  fun ⟨s⟩ ↦ ⟨projCliffordExtension_splitting_castLE d h s⟩

end Papers.arxiv_2606_08215
