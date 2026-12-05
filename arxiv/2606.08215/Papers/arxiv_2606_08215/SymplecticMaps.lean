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

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_2606_08215.SymplecticGroup
import Mathlib.Tactic.FinCases

/-!
# Structural Homomorphisms of $\mathrm{Sp}_{[n_1,\dots,n_k]}$

This module formalizes the structural homomorphisms of the multipartite symplectic group:
the block-diagonal embedding `spBlockEmbed`, the single-qubit identification
`spSingletonTwoEquiv : Sp ![2] ≃* SL(2, ZMod 2)`, and the odd-tail coprime splitting
`spConsTwoEquiv : Sp (Fin.cons 2 m) ≃* Sp ![2] × Sp m`.

All results in this module are proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.08215».spBlockEmbed`: injective block-diagonal embedding
  $\mathrm{Sp}_{[d_1,\dots,d_\ell]} \to^* \mathrm{Sp}_{[d_1,\dots,d_k]}$ for $\ell \le k$.
* `Papers.«arxiv-2606.08215».spSingletonTwoEquiv`: group isomorphism
  $\mathrm{Sp}_{[2]} \simeq^* \mathrm{SL}(2, \mathbb{Z}_2)$.
* `Papers.«arxiv-2606.08215».spConsTwoEquiv`: group isomorphism
  $\mathrm{Sp}_{[2, m_1, \dots, m_n]} \simeq^* \mathrm{Sp}_{[2]} \times
  \mathrm{Sp}_{[m_1, \dots, m_n]}$ when all $m_j$ are odd.

## Source correspondence

* `arXiv:2606.08215v1`, Section 3 (`\label{lemma_1.3}`, `\label{short}`): block-diagonal
  monomorphism `spBlockEmbed`.
* `arXiv:2606.08215v1`, Section 6 (`\label{two}`, `\label{main_theorem_2}`): qubit symplectic
  identification `spSingletonTwoEquiv` and coprime decomposition `spConsTwoEquiv`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_08215

open Matrix

/-- Nonzero dimension instance for reindexed subsystem tuples `d ∘ f`. -/
scoped instance instNeZeroComp {k ℓ : ℕ} (d : Fin k → ℕ) [h : ∀ i, NeZero (d i)]
    (f : Fin ℓ → Fin k) (i : Fin ℓ) : NeZero ((d ∘ f) i) :=
  h (f i)

/-- Nonzero dimension instance for the singleton qubit tuple `![2]`. -/
scoped instance instNeZeroSingletonTwo (i : Fin 1) : NeZero ((![2] : Fin 1 → ℕ) i) := by
  fin_cases i
  exact ⟨two_ne_zero⟩

/-- Nonzero dimension instance for a qubit-prepended dimension tuple `Fin.cons 2 m`. -/
scoped instance instNeZeroConsTwo {n : ℕ} (m : Fin n → ℕ) [h : ∀ j, NeZero (m j)]
    (i : Fin (n + 1)) : NeZero ((Fin.cons 2 m : Fin (n + 1) → ℕ) i) :=
  Fin.cases ⟨two_ne_zero⟩ (fun j ↦ h j) i

/-! ### Block-diagonal embedding
$\mathrm{Sp}_{[d_1,\dots,d_\ell]} \to^* \mathrm{Sp}_{[d_1,\dots,d_k]}$ -/

/-- Block-diagonal extension $\mathbb{H} \mapsto \mathrm{diag}(\mathbb{H}, I)$ on `SMat` for
$\ell \le k$. -/
def smatBlockEmbed {k ℓ : ℕ} (d : Fin k → ℕ) (h : ℓ ≤ k)
    (A : SMat (d ∘ Fin.castLE h)) : SMat d where
  blk i j :=
    if hi : i.1 < ℓ then
      if hj : j.1 < ℓ then
        A.blk ⟨i.1, hi⟩ ⟨j.1, hj⟩
      else 0
    else
      if i = j then 1 else 0

/-- Top-left $\ell \times \ell$ blocks of `smatBlockEmbed d h A`. -/
theorem smatBlockEmbed_blk_lt {k ℓ : ℕ} (d : Fin k → ℕ) (h : ℓ ≤ k)
    (A : SMat (d ∘ Fin.castLE h)) {i j : Fin k} (hi : i.1 < ℓ) (hj : j.1 < ℓ) :
    (smatBlockEmbed d h A).blk i j = A.blk ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
  simp [smatBlockEmbed, hi, hj]

/-- Top-right off-diagonal blocks of `smatBlockEmbed d h A` vanish. -/
theorem smatBlockEmbed_blk_lt_ge {k ℓ : ℕ} (d : Fin k → ℕ) (h : ℓ ≤ k)
    (A : SMat (d ∘ Fin.castLE h)) {i j : Fin k} (hi : i.1 < ℓ) (hj : ¬j.1 < ℓ) :
    (smatBlockEmbed d h A).blk i j = 0 := by
  simp [smatBlockEmbed, hi, hj]

/-- Complementary rows `i ≥ ℓ` of `smatBlockEmbed d h A` match the identity matrix. -/
theorem smatBlockEmbed_blk_ge {k ℓ : ℕ} (d : Fin k → ℕ) (h : ℓ ≤ k)
    (A : SMat (d ∘ Fin.castLE h)) {i j : Fin k} (hi : ¬i.1 < ℓ) :
    (smatBlockEmbed d h A).blk i j = if i = j then 1 else 0 := by
  simp [smatBlockEmbed, hi]

/-- `smatBlockEmbed` preserves `1`. -/
@[simp]
theorem smatBlockEmbed_one {k ℓ : ℕ} (d : Fin k → ℕ) (h : ℓ ≤ k) :
    smatBlockEmbed d h 1 = 1 :=
  SMat.ext fun i j ↦ by
    by_cases hi : i.1 < ℓ <;> by_cases hj : j.1 < ℓ
    · rw [smatBlockEmbed_blk_lt d h _ hi hj]
      simp [SMat.one_blk, Fin.ext_iff]
    · rw [smatBlockEmbed_blk_lt_ge d h _ hi hj]
      simp [SMat.one_blk, show i ≠ j by intro h'; subst h'; exact hj hi]
    · rw [smatBlockEmbed_blk_ge d h _ hi]
      simp [SMat.one_blk]
    · rw [smatBlockEmbed_blk_ge d h _ hi]
      simp [SMat.one_blk]

private lemma sum_fin_lt_eq {k ℓ : ℕ} (h : ℓ ≤ k) (f : Fin k → Matrix (Fin 2) (Fin 2) ℤ)
    (hzero : ∀ j : Fin k, ¬j.1 < ℓ → f j = 0) :
    (∑ j : Fin k, f j) = ∑ j : Fin ℓ, f (Fin.castLE h j) := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun j : Fin k ↦ j.1 < ℓ)]
  have hzero_sum : (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ ¬j.1 < ℓ), f j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ hzero j (Finset.mem_filter.mp hj).2
  rw [hzero_sum, add_zero]
  symm
  refine Finset.sum_bij (fun (j : Fin ℓ) _ ↦ Fin.castLE h j)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩) ?_ ?_ ?_
  · intro j₁ _ j₂ _ hEq
    exact Fin.castLE_injective h hEq
  · intro j hj
    exact ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro _ _
    rfl

/-- `smatBlockEmbed` preserves block multiplication. -/
theorem smatBlockEmbed_mul {k ℓ : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] (h : ℓ ≤ k)
    (A B : SMat (d ∘ Fin.castLE h)) :
    smatBlockEmbed d h (A * B) = smatBlockEmbed d h A * smatBlockEmbed d h B :=
  SMat.ext fun i l ↦ by
    by_cases hi : i.1 < ℓ <;> by_cases hl : l.1 < ℓ
    · rw [smatBlockEmbed_blk_lt d h _ hi hl, SMat.mul_blk, SMat.mul_blk]
      rw [sum_fin_lt_eq h _ (fun j hj ↦ by
        rw [smatBlockEmbed_blk_lt_ge d h _ hi hj, zero_mul, smul_zero])]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smatBlockEmbed_blk_lt d h _ hi j.2, smatBlockEmbed_blk_lt d h _ j.2 hl]
      simp [smatMulCoeff_def, Function.comp_apply]
    · rw [smatBlockEmbed_blk_lt_ge d h _ hi hl, SMat.mul_blk]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j.1 < ℓ
      · rw [smatBlockEmbed_blk_lt_ge d h _ hj hl, mul_zero, smul_zero]
      · rw [smatBlockEmbed_blk_lt_ge d h _ hi hj, zero_mul, smul_zero]
    · have hil : i ≠ l := fun heq ↦ hi (heq ▸ hl)
      rw [smatBlockEmbed_blk_ge d h _ hi, ite_eq_right_iff.mpr fun hc ↦ (hil hc).elim,
        SMat.mul_blk]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j.1 < ℓ
      · have hij : i ≠ j := fun heq ↦ hi (heq ▸ hj)
        rw [smatBlockEmbed_blk_ge d h _ hi, ite_eq_right_iff.mpr fun hc ↦ (hij hc).elim,
          zero_mul, smul_zero]
      · have hjl : j ≠ l := fun heq ↦ hj (heq ▸ hl)
        rw [smatBlockEmbed_blk_ge d h _ hj, ite_eq_right_iff.mpr fun hc ↦ (hjl hc).elim,
          mul_zero, smul_zero]
    · rw [smatBlockEmbed_blk_ge d h _ hi, SMat.mul_blk]
      symm
      have hsum : (∑ j : Fin k, ((smatMulCoeff d i j l : ℕ) : ℤ) •
          ((smatBlockEmbed d h A).blk i j * (smatBlockEmbed d h B).blk j l)) =
        ∑ j : Fin k, if j = i then if j = l then 1 else 0 else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j.1 < ℓ
        · have hij : i ≠ j := fun heq ↦ hi (heq ▸ hj)
          rw [smatBlockEmbed_blk_ge d h _ hi, ite_eq_right_iff.mpr fun hc ↦ (hij hc).elim,
            ite_eq_right_iff.mpr fun hc ↦ (hij hc.symm).elim, zero_mul, smul_zero]
        · rw [smatBlockEmbed_blk_ge d h _ hi, smatBlockEmbed_blk_ge d h _ hj]
          by_cases hij : i = j
          · subst hij
            by_cases hil : i = l <;> simp [hil]
          · have hji : j ≠ i := Ne.symm hij
            simp [hij, hji]
      rw [hsum, Finset.sum_ite_eq']
      simp

/-- `smatBlockEmbed` commutes with `SMat.adjoint`. -/
theorem smatBlockEmbed_adjoint {k ℓ : ℕ} (d : Fin k → ℕ) (h : ℓ ≤ k)
    (A : SMat (d ∘ Fin.castLE h)) :
    (smatBlockEmbed d h A).adjoint = smatBlockEmbed d h A.adjoint :=
  SMat.ext fun i j ↦ by
    simp only [SMat.adjoint_blk]
    by_cases hi : i.1 < ℓ <;> by_cases hj : j.1 < ℓ
    · rw [smatBlockEmbed_blk_lt d h _ hj hi, smatBlockEmbed_blk_lt d h _ hi hj,
        SMat.adjoint_blk]
    · have hji : j ≠ i := fun heq ↦ hj (heq ▸ hi)
      rw [smatBlockEmbed_blk_ge d h _ hj, ite_eq_right_iff.mpr fun hc ↦ (hji hc).elim,
        smatBlockEmbed_blk_lt_ge d h _ hi hj, Matrix.transpose_zero]
    · have hij : i ≠ j := fun heq ↦ hi (heq ▸ hj)
      rw [smatBlockEmbed_blk_lt_ge d h _ hj hi, Matrix.transpose_zero,
        smatBlockEmbed_blk_ge d h _ hi, ite_eq_right_iff.mpr fun hc ↦ (hij hc).elim]
    · rw [smatBlockEmbed_blk_ge d h _ hj, smatBlockEmbed_blk_ge d h _ hi]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]

/-- `smatBlockEmbed` reflects and preserves `SMat.Congruent`. -/
theorem smatBlockEmbed_congruent_iff {k ℓ : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] (h : ℓ ≤ k)
    (A B : SMat (d ∘ Fin.castLE h)) :
    (smatBlockEmbed d h A).Congruent (smatBlockEmbed d h B) ↔ A.Congruent B := by
  rw [SMat.congruent_iff_gcd, SMat.congruent_iff_gcd]
  refine ⟨fun hEmb i j α β ↦ ?_, fun hAB i j α β ↦ ?_⟩
  · have h1 := hEmb (Fin.castLE h i) (Fin.castLE h j) α β
    rw [smatBlockEmbed_blk_lt d h A i.2 j.2, smatBlockEmbed_blk_lt d h B i.2 j.2] at h1
    exact h1
  · by_cases hi : i.1 < ℓ <;> by_cases hj : j.1 < ℓ
    · rw [smatBlockEmbed_blk_lt d h A hi hj, smatBlockEmbed_blk_lt d h B hi hj]
      exact hAB ⟨i.1, hi⟩ ⟨j.1, hj⟩ α β
    · rw [smatBlockEmbed_blk_lt_ge d h A hi hj, smatBlockEmbed_blk_lt_ge d h B hi hj, sub_self]
      exact dvd_zero _
    · rw [smatBlockEmbed_blk_ge d h A hi, smatBlockEmbed_blk_ge d h B hi, sub_self]
      exact dvd_zero _
    · rw [smatBlockEmbed_blk_ge d h A hi, smatBlockEmbed_blk_ge d h B hi, sub_self]
      exact dvd_zero _

/-- `smatBlockEmbed` preserves the symplectic congruence condition. -/
theorem smatBlockEmbed_symp {k ℓ : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] (h : ℓ ≤ k)
    (A : SMat (d ∘ Fin.castLE h))
    (hA : (A.adjoint * SMat.J (d ∘ Fin.castLE h) * A).Congruent (SMat.J (d ∘ Fin.castLE h))) :
    ((smatBlockEmbed d h A).adjoint * SMat.J d * smatBlockEmbed d h A).Congruent (SMat.J d) := by
  rw [SMat.congruent_iff_gcd] at hA ⊢
  intro i l α β
  rw [SMat.mul_J_mul_blk]
  by_cases hi : i.1 < ℓ <;> by_cases hl : l.1 < ℓ
  · have hblk :
        (∑ j : Fin k, ((smatMulCoeff d i j l : ℕ) : ℤ) •
          ((smatBlockEmbed d h A).adjoint.blk i j * J2 * (smatBlockEmbed d h A).blk j l)) =
        (A.adjoint * SMat.J (d ∘ Fin.castLE h) * A).blk ⟨i.1, hi⟩ ⟨l.1, hl⟩ := by
      rw [SMat.mul_J_mul_blk, sum_fin_lt_eq h _ (fun j hj ↦ by
        have hjl : j ≠ l := fun heq ↦ hj (heq ▸ hl)
        rw [smatBlockEmbed_blk_ge d h _ hj, ite_eq_right_iff.mpr fun hc ↦ (hjl hc).elim,
          mul_zero, smul_zero])]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smatBlockEmbed_adjoint, smatBlockEmbed_blk_lt d h _ hi j.2,
        smatBlockEmbed_blk_lt d h _ j.2 hl]
      simp [smatMulCoeff_def, Function.comp_apply]
    rw [hblk]
    have hJ : (SMat.J d).blk i l = (SMat.J (d ∘ Fin.castLE h)).blk ⟨i.1, hi⟩ ⟨l.1, hl⟩ := by
      simp [SMat.J_blk, Fin.ext_iff]
    rw [hJ]
    exact hA ⟨i.1, hi⟩ ⟨l.1, hl⟩ α β
  · have hzero :
        (∑ j : Fin k, ((smatMulCoeff d i j l : ℕ) : ℤ) •
          ((smatBlockEmbed d h A).adjoint.blk i j * J2 * (smatBlockEmbed d h A).blk j l)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j.1 < ℓ
      · rw [smatBlockEmbed_blk_lt_ge d h _ hj hl, mul_zero, smul_zero]
      · rw [smatBlockEmbed_adjoint, smatBlockEmbed_blk_lt_ge d h _ hi hj, zero_mul, zero_mul,
          smul_zero]
    rw [hzero]
    simp [SMat.J_blk, show i ≠ l by intro heq; subst heq; exact hl hi]
  · have hzero :
        (∑ j : Fin k, ((smatMulCoeff d i j l : ℕ) : ℤ) •
          ((smatBlockEmbed d h A).adjoint.blk i j * J2 * (smatBlockEmbed d h A).blk j l)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j.1 < ℓ
      · have hij : i ≠ j := fun heq ↦ hi (heq ▸ hj)
        rw [smatBlockEmbed_adjoint, smatBlockEmbed_blk_ge d h _ hi,
          ite_eq_right_iff.mpr fun hc ↦ (hij hc).elim, zero_mul, zero_mul, smul_zero]
      · have hjl : j ≠ l := fun heq ↦ hj (heq ▸ hl)
        rw [smatBlockEmbed_blk_ge d h _ hj,
          ite_eq_right_iff.mpr fun hc ↦ (hjl hc).elim, mul_zero, smul_zero]
    rw [hzero]
    simp [SMat.J_blk, show i ≠ l by intro heq; subst heq; exact hi hl]
  · have hdiag :
        (∑ j : Fin k, ((smatMulCoeff d i j l : ℕ) : ℤ) •
          ((smatBlockEmbed d h A).adjoint.blk i j * J2 * (smatBlockEmbed d h A).blk j l)) =
        if i = l then J2 else 0 := by
      have hsum :
          (∑ j : Fin k, ((smatMulCoeff d i j l : ℕ) : ℤ) •
            ((smatBlockEmbed d h A).adjoint.blk i j * J2 * (smatBlockEmbed d h A).blk j l)) =
          ∑ j : Fin k, if j = i then if j = l then J2 else 0 else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j.1 < ℓ
        · have hij : i ≠ j := fun heq ↦ hi (heq ▸ hj)
          rw [smatBlockEmbed_adjoint, smatBlockEmbed_blk_ge d h _ hi,
            ite_eq_right_iff.mpr fun hc ↦ (hij hc).elim,
            ite_eq_right_iff.mpr fun hc ↦ (hij hc.symm).elim, zero_mul, zero_mul, smul_zero]
        · rw [smatBlockEmbed_adjoint, smatBlockEmbed_blk_ge d h _ hi,
            smatBlockEmbed_blk_ge d h _ hj]
          by_cases hij : i = j
          · subst hij
            by_cases hil : i = l <;> simp [hil]
          · have hji : j ≠ i := Ne.symm hij
            simp [hij, hji]
      rw [hsum, Finset.sum_ite_eq']
      simp
    rw [hdiag]
    simp [SMat.J_blk]

private def squotBlockEmbed {k ℓ : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] (h : ℓ ≤ k) :
    SQuot (d ∘ Fin.castLE h) → SQuot d :=
  Quotient.lift (fun A ↦ SQuot.mk d (smatBlockEmbed d h A)) fun _ _ hAB ↦
    SQuot.sound ((smatBlockEmbed_congruent_iff d h _ _).mpr hAB)

@[simp]
private theorem squotBlockEmbed_mk {k ℓ : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] (h : ℓ ≤ k)
    (A : SMat (d ∘ Fin.castLE h)) :
    squotBlockEmbed d h (SQuot.mk (d ∘ Fin.castLE h) A) = SQuot.mk d (smatBlockEmbed d h A) :=
  rfl

/-- Block-diagonal group monomorphism $\mathrm{Sp}_{[d_1,\dots,d_\ell]} \to^*
\mathrm{Sp}_{[d_1,\dots,d_k]}$ for $\ell \le k$. -/
def spBlockEmbed {k ℓ : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] (h : ℓ ≤ k) :
    Sp (d ∘ Fin.castLE h) →* Sp d where
  toFun x := ⟨squotBlockEmbed d h x.val, by
    rcases Sp.exists_rep x with ⟨A, hA, rfl⟩
    simp only [Sp.mkOfSMat_val, squotBlockEmbed_mk, SQuot.adjoint_mk, SQuot.mk_mul]
    exact SQuot.sound (smatBlockEmbed_symp d h A hA)⟩
  map_one' := Sp.ext (by
    change squotBlockEmbed d h (1 : Sp (d ∘ Fin.castLE h)).val = (1 : Sp d).val
    rw [Sp.one_val, Sp.one_val, ← SQuot.mk_one, squotBlockEmbed_mk, smatBlockEmbed_one,
      SQuot.mk_one])
  map_mul' x y := Sp.ext (by
    rcases Sp.exists_rep x with ⟨A, hA, rfl⟩
    rcases Sp.exists_rep y with ⟨B, hB, rfl⟩
    change squotBlockEmbed d h (Sp.mkOfSMat A hA * Sp.mkOfSMat B hB).val =
      (⟨squotBlockEmbed d h (Sp.mkOfSMat A hA).val, _⟩ *
        ⟨squotBlockEmbed d h (Sp.mkOfSMat B hB).val, _⟩ : Sp d).val
    simp only [Sp.mul_val, Sp.mkOfSMat_val, squotBlockEmbed_mk, smatBlockEmbed_mul, SQuot.mk_mul])

/-- Action of `spBlockEmbed` on `Sp.mkOfSMat` representatives. -/
@[simp]
theorem spBlockEmbed_mkOfSMat {k ℓ : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] (h : ℓ ≤ k)
    (A : SMat (d ∘ Fin.castLE h))
    (hA : (A.adjoint * SMat.J (d ∘ Fin.castLE h) * A).Congruent (SMat.J (d ∘ Fin.castLE h))) :
    spBlockEmbed d h (Sp.mkOfSMat A hA) =
      Sp.mkOfSMat (smatBlockEmbed d h A) (smatBlockEmbed_symp d h A hA) := by
  apply Sp.ext
  change squotBlockEmbed d h (Sp.mkOfSMat A hA).val = (Sp.mkOfSMat (smatBlockEmbed d h A) _).val
  rw [Sp.mkOfSMat_val, Sp.mkOfSMat_val, squotBlockEmbed_mk]

/-- Injectivity of `spBlockEmbed`. -/
theorem spBlockEmbed_injective {k ℓ : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] (h : ℓ ≤ k) :
    Function.Injective (spBlockEmbed d h) := by
  intro x y hxy
  rcases Sp.exists_rep x with ⟨A, hA, rfl⟩
  rcases Sp.exists_rep y with ⟨B, hB, rfl⟩
  simp only [spBlockEmbed_mkOfSMat, Sp.mkOfSMat_eq_iff, smatBlockEmbed_congruent_iff] at hxy
  exact (Sp.mkOfSMat_eq_iff A B hA hB).mpr hxy

/-! ### Singleton identification $\mathrm{Sp}_{[2]} \simeq^* \mathrm{SL}(2, \mathbb{Z}_2)$ -/

private def J2ZMod2 : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of ![![0, 1], ![-1, 0]]

private theorem sl2_iff_symplectic_zmod2 (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    M.det = 1 ↔ Mᵀ * J2ZMod2 * M = J2ZMod2 := by
  revert M
  decide

private def squotTwoToMat : SQuot ![2] → Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Quotient.lift (fun A ↦ Matrix.of fun α β ↦ (A.blk 0 0 α β : ZMod 2)) fun A B hAB ↦ by
    ext α β
    simp only [Matrix.of_apply]
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hAB' : A.Congruent B := hAB
    rw [SMat.congruent_def] at hAB'
    simpa [SMat.toMatrix_apply] using hAB' 0 0 α β

private theorem squotTwoToMat_mk (A : SMat ![2]) :
    squotTwoToMat (SQuot.mk ![2] A) = Matrix.of fun α β ↦ (A.blk 0 0 α β : ZMod 2) := rfl

private theorem squotTwoToMat_injective : Function.Injective squotTwoToMat := by
  intro x y h
  obtain ⟨A, rfl⟩ := SQuot.exists_rep x
  obtain ⟨B, rfl⟩ := SQuot.exists_rep y
  apply SQuot.sound
  rw [SMat.congruent_def]
  intro i j α β
  fin_cases i; fin_cases j
  have h1 := congr_fun (congr_fun h α) β
  simp only [squotTwoToMat_mk, Matrix.of_apply] at h1
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  simpa [SMat.toMatrix_apply] using h1

private theorem squotTwoToMat_mul (x y : SQuot ![2]) :
    squotTwoToMat (x * y) = squotTwoToMat x * squotTwoToMat y := by
  obtain ⟨A, rfl⟩ := SQuot.exists_rep x
  obtain ⟨B, rfl⟩ := SQuot.exists_rep y
  rw [SQuot.mk_mul]
  ext α β
  simp [squotTwoToMat_mk, Matrix.mul_apply, Fin.sum_univ_two, smatMulCoeff_def]

private theorem squotTwoToMat_adjoint (x : SQuot ![2]) :
    squotTwoToMat x.adjoint = (squotTwoToMat x)ᵀ := by
  obtain ⟨A, rfl⟩ := SQuot.exists_rep x
  rw [SQuot.adjoint_mk]
  ext α β
  simp [squotTwoToMat_mk]

private theorem squotTwoToMat_J :
    squotTwoToMat (SQuot.mk ![2] (SMat.J ![2])) = J2ZMod2 := by
  ext α β
  simp only [squotTwoToMat_mk, Matrix.of_apply, SMat.J_blk, ↓reduceIte]
  fin_cases α <;> fin_cases β <;> simp [J2ZMod2]

/-- Singleton group isomorphism $\mathrm{Sp}_{[2]} \simeq^* \mathrm{SL}(2, \mathbb{Z}_2)$. -/
def spSingletonTwoEquiv : Sp ![2] ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) where
  toFun x := ⟨squotTwoToMat x.val, by
    rw [sl2_iff_symplectic_zmod2]
    have h := congr_arg squotTwoToMat x.property
    simpa [squotTwoToMat_mul, squotTwoToMat_adjoint, squotTwoToMat_J] using h⟩
  invFun g := by
    let A : SMat ![2] := ⟨fun _ _ ↦ Matrix.of fun α β ↦ ((g.1 α β).val : ℤ)⟩
    have hA : squotTwoToMat (SQuot.mk ![2] A) = g.1 := by
      ext α β
      simp [squotTwoToMat_mk, A]
    refine ⟨SQuot.mk ![2] A, squotTwoToMat_injective ?_⟩
    simp only [squotTwoToMat_mul, squotTwoToMat_adjoint, squotTwoToMat_J, hA]
    exact (sl2_iff_symplectic_zmod2 g.1).mp g.2
  left_inv x := Sp.ext (squotTwoToMat_injective (by
    ext α β
    simp [squotTwoToMat_mk]))
  right_inv g := Subtype.ext (by
    ext α β
    simp [squotTwoToMat_mk])
  map_mul' x y := by
    apply Subtype.ext
    change squotTwoToMat (x.val * y.val) = squotTwoToMat x.val * squotTwoToMat y.val
    exact squotTwoToMat_mul x.val y.val

/-- Matrix entries of `spSingletonTwoEquiv` on an `Sp.mkOfSMat` representative. -/
@[simp]
theorem spSingletonTwoEquiv_mkOfSMat_apply (A : SMat ![2])
    (hA : (A.adjoint * SMat.J ![2] * A).Congruent (SMat.J ![2])) (α β : Fin 2) :
    (spSingletonTwoEquiv (Sp.mkOfSMat A hA)).1 α β = (A.blk 0 0 α β : ZMod 2) := by
  change squotTwoToMat (Sp.mkOfSMat A hA).val α β = _
  rw [Sp.mkOfSMat_val, squotTwoToMat_mk]
  rfl

/-! ### Odd-tail coprime splitting $\mathrm{Sp}_{[2, m_1, \dots, m_n]} \simeq^*
\mathrm{Sp}_{[2]} \times \mathrm{Sp}_{[m_1, \dots, m_n]}$ -/

/-- Head projection $\mathcal{S}_{[2, m_1, \dots, m_n]} \to \mathcal{S}_{[2]}$. -/
def smatHead {n : ℕ} {m : Fin n → ℕ} (A : SMat (Fin.cons 2 m)) : SMat ![2] where
  blk _ _ := A.blk 0 0

/-- Block formula for `smatHead`. -/
@[simp]
theorem smatHead_blk {n : ℕ} {m : Fin n → ℕ} (A : SMat (Fin.cons 2 m)) (i j : Fin 1) :
    (smatHead A).blk i j = A.blk 0 0 := by rfl

/-- Tail projection $\mathcal{S}_{[2, m_1, \dots, m_n]} \to \mathcal{S}_{[m_1, \dots, m_n]}$. -/
def smatTail {n : ℕ} {m : Fin n → ℕ} (A : SMat (Fin.cons 2 m)) : SMat m where
  blk i j := A.blk i.succ j.succ

/-- Block formula for `smatTail`. -/
@[simp]
theorem smatTail_blk {n : ℕ} {m : Fin n → ℕ} (A : SMat (Fin.cons 2 m)) (i j : Fin n) :
    (smatTail A).blk i j = A.blk i.succ j.succ := by rfl

/-- Block-diagonal pairing $\mathcal{S}_{[2]} \times \mathcal{S}_{[m_1, \dots, m_n]} \to
\mathcal{S}_{[2, m_1, \dots, m_n]}$. -/
def smatPair {n : ℕ} {m : Fin n → ℕ} (A : SMat ![2]) (B : SMat m) : SMat (Fin.cons 2 m) where
  blk := Fin.cases
    (Fin.cases (A.blk 0 0) (fun _ ↦ 0))
    (fun i ↦ Fin.cases 0 (fun j ↦ B.blk i j))

/-- Top-left block `(0, 0)` of `smatPair A B`. -/
@[simp]
theorem smatPair_blk_zero_zero {n : ℕ} {m : Fin n → ℕ} (A : SMat ![2]) (B : SMat m) :
    (smatPair A B).blk 0 0 = A.blk 0 0 := by rfl

/-- Top-right off-diagonal blocks `(0, j + 1)` of `smatPair A B` vanish. -/
@[simp]
theorem smatPair_blk_zero_succ {n : ℕ} {m : Fin n → ℕ} (A : SMat ![2]) (B : SMat m) (j : Fin n) :
    (smatPair A B).blk 0 j.succ = 0 := by rfl

/-- Bottom-left off-diagonal blocks `(i + 1, 0)` of `smatPair A B` vanish. -/
@[simp]
theorem smatPair_blk_succ_zero {n : ℕ} {m : Fin n → ℕ} (A : SMat ![2]) (B : SMat m) (i : Fin n) :
    (smatPair A B).blk i.succ 0 = 0 := by rfl

/-- Bottom-right blocks `(i + 1, j + 1)` of `smatPair A B`. -/
@[simp]
theorem smatPair_blk_succ_succ {n : ℕ} {m : Fin n → ℕ} (A : SMat ![2]) (B : SMat m)
    (i j : Fin n) :
    (smatPair A B).blk i.succ j.succ = B.blk i j := by rfl

/-- `smatPair` preserves identity elements. -/
@[simp]
theorem smatPair_one {n : ℕ} (m : Fin n → ℕ) :
    smatPair (1 : SMat ![2]) (1 : SMat m) = 1 :=
  SMat.ext fun i j ↦ Fin.cases
    (Fin.cases (by simp) (fun _ ↦ by simp [(Fin.succ_ne_zero _).symm]) j)
    (fun _ ↦ Fin.cases (by simp [Fin.succ_ne_zero]) (fun _ ↦ by simp) j) i

/-- `smatPair` preserves block multiplication. -/
theorem smatPair_mul {n : ℕ} {m : Fin n → ℕ} [∀ j, NeZero (m j)]
    (A₁ A₂ : SMat ![2]) (B₁ B₂ : SMat m) :
    smatPair (A₁ * A₂) (B₁ * B₂) = smatPair A₁ B₁ * smatPair A₂ B₂ :=
  SMat.ext fun i l ↦ Fin.cases
    (Fin.cases
      (by simp [SMat.mul_blk, Fin.sum_univ_succ, smatMulCoeff_def])
      (fun _ ↦ by simp [SMat.mul_blk, Fin.sum_univ_succ]) l)
    (fun _ ↦ Fin.cases
      (by simp [SMat.mul_blk, Fin.sum_univ_succ])
      (fun _ ↦ by simp [SMat.mul_blk, Fin.sum_univ_succ, smatMulCoeff_def]) l) i

/-- `smatPair` commutes with `SMat.adjoint`. -/
theorem smatPair_adjoint {n : ℕ} {m : Fin n → ℕ} (A : SMat ![2]) (B : SMat m) :
    (smatPair A B).adjoint = smatPair A.adjoint B.adjoint :=
  SMat.ext fun i j ↦ Fin.cases
    (Fin.cases (by simp) (fun _ ↦ by simp) j)
    (fun _ ↦ Fin.cases (by simp) (fun _ ↦ by simp) j) i

/-- `smatPair` combines the symplectic forms `SMat.J ![2]` and `SMat.J m`. -/
theorem smatPair_J {n : ℕ} (m : Fin n → ℕ) :
    smatPair (SMat.J ![2]) (SMat.J m) = SMat.J (Fin.cons 2 m) :=
  SMat.ext fun i j ↦ Fin.cases
    (Fin.cases (by simp) (fun _ ↦ by simp [(Fin.succ_ne_zero _).symm]) j)
    (fun _ ↦ Fin.cases (by simp [Fin.succ_ne_zero]) (fun _ ↦ by simp) j) i

/-- `smatPair` preserves and reflects `SMat.Congruent`. -/
theorem smatPair_congruent_iff {n : ℕ} {m : Fin n → ℕ} [∀ j, NeZero (m j)]
    (A₁ A₂ : SMat ![2]) (B₁ B₂ : SMat m) :
    (smatPair A₁ B₁).Congruent (smatPair A₂ B₂) ↔ A₁.Congruent A₂ ∧ B₁.Congruent B₂ := by
  rw [SMat.congruent_iff_gcd, SMat.congruent_iff_gcd, SMat.congruent_iff_gcd]
  refine ⟨fun h ↦ ⟨fun i j α β ↦ ?_, fun i j α β ↦ ?_⟩, fun ⟨hA, hB⟩ i j α β ↦ ?_⟩
  · fin_cases i; fin_cases j
    simpa using h 0 0 α β
  · simpa using h i.succ j.succ α β
  · refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simpa using hA 0 0 α β
    · simp
    · simp
    · simpa using hB i' j' α β

/-- `smatPair` preserves the symplectic congruence condition. -/
theorem smatPair_symp {n : ℕ} {m : Fin n → ℕ} [∀ j, NeZero (m j)]
    {A : SMat ![2]} {B : SMat m}
    (hA : (A.adjoint * SMat.J ![2] * A).Congruent (SMat.J ![2]))
    (hB : (B.adjoint * SMat.J m * B).Congruent (SMat.J m)) :
    ((smatPair A B).adjoint * SMat.J (Fin.cons 2 m) * smatPair A B).Congruent
      (SMat.J (Fin.cons 2 m)) := by
  rw [← smatPair_J m, smatPair_adjoint, ← smatPair_mul, ← smatPair_mul, smatPair_congruent_iff]
  exact ⟨hA, hB⟩

/-- When every $m_j$ is odd, every matrix in $\mathcal{S}_{[2, m_1, \dots, m_n]}$ is congruent to
its block-diagonal projection `smatPair (smatHead A) (smatTail A)`. -/
theorem smatPair_head_tail_congruent {n : ℕ} {m : Fin n → ℕ} [∀ j, NeZero (m j)]
    (hm : ∀ j, Odd (m j)) (A : SMat (Fin.cons 2 m)) :
    (smatPair (smatHead A) (smatTail A)).Congruent A := by
  rw [SMat.congruent_iff_gcd]
  intro i j α β
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp
  · have hcop : Nat.gcd 2 (m j') = 1 := Nat.coprime_two_left.mpr (hm j')
    simp [hcop]
  · have hcop : Nat.gcd (m i') 2 = 1 := Nat.coprime_two_right.mpr (hm i')
    simp [hcop]
  · simp

private theorem smatHead_Tail_symp {n : ℕ} {m : Fin n → ℕ} [∀ j, NeZero (m j)]
    (hm : ∀ j, Odd (m j)) {C : SMat (Fin.cons 2 m)}
    (hC : (C.adjoint * SMat.J (Fin.cons 2 m) * C).Congruent (SMat.J (Fin.cons 2 m))) :
    ((smatHead C).adjoint * SMat.J ![2] * smatHead C).Congruent (SMat.J ![2]) ∧
      ((smatTail C).adjoint * SMat.J m * smatTail C).Congruent (SMat.J m) := by
  have hht := smatPair_head_tail_congruent hm C
  have hsymp : ((smatPair (smatHead C) (smatTail C)).adjoint * SMat.J (Fin.cons 2 m) *
      smatPair (smatHead C) (smatTail C)).Congruent (SMat.J (Fin.cons 2 m)) :=
    SMat.congruent_trans
      (SMat.mul_congruent
        (SMat.mul_congruent (SMat.adjoint_congruent hht) (SMat.congruent_refl _)) hht) hC
  rwa [← smatPair_J m, smatPair_adjoint, ← smatPair_mul, ← smatPair_mul,
    smatPair_congruent_iff] at hsymp

private theorem smatHead_Tail_congruent {n : ℕ} {m : Fin n → ℕ} [∀ j, NeZero (m j)]
    (hm : ∀ j, Odd (m j)) {A B : SMat (Fin.cons 2 m)} (hAB : A.Congruent B) :
    (smatHead A).Congruent (smatHead B) ∧ (smatTail A).Congruent (smatTail B) :=
  (smatPair_congruent_iff _ _ _ _).mp <|
    SMat.congruent_trans (smatPair_head_tail_congruent hm A) <|
      SMat.congruent_trans hAB (SMat.congruent_symm (smatPair_head_tail_congruent hm B))

private def squotHead {n : ℕ} (m : Fin n → ℕ) [∀ j, NeZero (m j)] (hm : ∀ j, Odd (m j)) :
    SQuot (Fin.cons 2 m) → SQuot ![2] :=
  Quotient.lift (fun C ↦ SQuot.mk ![2] (smatHead C)) fun _ _ hAB ↦
    SQuot.sound (smatHead_Tail_congruent hm hAB).1

@[simp]
private theorem squotHead_mk {n : ℕ} (m : Fin n → ℕ) [∀ j, NeZero (m j)] (hm : ∀ j, Odd (m j))
    (C : SMat (Fin.cons 2 m)) :
    squotHead m hm (SQuot.mk (Fin.cons 2 m) C) = SQuot.mk ![2] (smatHead C) := rfl

private def squotTail {n : ℕ} (m : Fin n → ℕ) [∀ j, NeZero (m j)] (hm : ∀ j, Odd (m j)) :
    SQuot (Fin.cons 2 m) → SQuot m :=
  Quotient.lift (fun C ↦ SQuot.mk m (smatTail C)) fun _ _ hAB ↦
    SQuot.sound (smatHead_Tail_congruent hm hAB).2

@[simp]
private theorem squotTail_mk {n : ℕ} (m : Fin n → ℕ) [∀ j, NeZero (m j)] (hm : ∀ j, Odd (m j))
    (C : SMat (Fin.cons 2 m)) :
    squotTail m hm (SQuot.mk (Fin.cons 2 m) C) = SQuot.mk m (smatTail C) := rfl

private def squotPair {n : ℕ} (m : Fin n → ℕ) [∀ j, NeZero (m j)] :
    SQuot ![2] → SQuot m → SQuot (Fin.cons 2 m) :=
  Quotient.lift₂ (fun A B ↦ SQuot.mk (Fin.cons 2 m) (smatPair A B)) fun _ _ _ _ hA hB ↦
    SQuot.sound ((smatPair_congruent_iff _ _ _ _).mpr ⟨hA, hB⟩)

@[simp]
private theorem squotPair_mk {n : ℕ} (m : Fin n → ℕ) [∀ j, NeZero (m j)]
    (A : SMat ![2]) (B : SMat m) :
    squotPair m (SQuot.mk ![2] A) (SQuot.mk m B) = SQuot.mk (Fin.cons 2 m) (smatPair A B) := rfl

/-- Coprime splitting $\mathrm{Sp}_{[2, m_1, \dots, m_n]} \simeq^*
\mathrm{Sp}_{[2]} \times \mathrm{Sp}_{[m_1, \dots, m_n]}$ when every $m_j$ is odd. -/
def spConsTwoEquiv {n : ℕ} (m : Fin n → ℕ) [∀ j, NeZero (m j)] (hm : ∀ j, Odd (m j)) :
    Sp (Fin.cons 2 m) ≃* Sp ![2] × Sp m where
  toFun x :=
    (⟨squotHead m hm x.val, by
      rcases Sp.exists_rep x with ⟨C, hC, rfl⟩
      simp only [Sp.mkOfSMat_val, squotHead_mk, SQuot.adjoint_mk, SQuot.mk_mul]
      exact SQuot.sound (smatHead_Tail_symp hm hC).1⟩,
     ⟨squotTail m hm x.val, by
      rcases Sp.exists_rep x with ⟨C, hC, rfl⟩
      simp only [Sp.mkOfSMat_val, squotTail_mk, SQuot.adjoint_mk, SQuot.mk_mul]
      exact SQuot.sound (smatHead_Tail_symp hm hC).2⟩)
  invFun p :=
    ⟨squotPair m p.1.val p.2.val, by
      rcases Sp.exists_rep p.1 with ⟨A, hA, h1⟩
      rcases Sp.exists_rep p.2 with ⟨B, hB, h2⟩
      rw [h1, h2]
      simp only [Sp.mkOfSMat_val, squotPair_mk, SQuot.adjoint_mk, SQuot.mk_mul]
      exact SQuot.sound (smatPair_symp hA hB)⟩
  left_inv x := by
    rcases Sp.exists_rep x with ⟨C, hC, rfl⟩
    apply Sp.ext
    change squotPair m (squotHead m hm (Sp.mkOfSMat C hC).val)
        (squotTail m hm (Sp.mkOfSMat C hC).val) = (Sp.mkOfSMat C hC).val
    simp only [Sp.mkOfSMat_val, squotHead_mk, squotTail_mk, squotPair_mk]
    exact SQuot.sound (smatPair_head_tail_congruent hm C)
  right_inv := fun ⟨x, y⟩ ↦ by
    rcases Sp.exists_rep x with ⟨A, hA, rfl⟩
    rcases Sp.exists_rep y with ⟨B, hB, rfl⟩
    have hhead : smatHead (smatPair A B) = A :=
      SMat.ext fun i j ↦ by fin_cases i; fin_cases j; rfl
    have htail : smatTail (smatPair A B) = B :=
      SMat.ext fun _ _ ↦ rfl
    refine Prod.ext (Sp.ext ?_) (Sp.ext ?_)
    · change squotHead m hm (squotPair m (Sp.mkOfSMat A hA).val (Sp.mkOfSMat B hB).val) =
        (Sp.mkOfSMat A hA).val
      simp only [Sp.mkOfSMat_val, squotPair_mk, squotHead_mk, hhead]
    · change squotTail m hm (squotPair m (Sp.mkOfSMat A hA).val (Sp.mkOfSMat B hB).val) =
        (Sp.mkOfSMat B hB).val
      simp only [Sp.mkOfSMat_val, squotPair_mk, squotTail_mk, htail]
  map_mul' x y := by
    rcases Sp.exists_rep x with ⟨C₁, hC₁, rfl⟩
    rcases Sp.exists_rep y with ⟨C₂, hC₂, rfl⟩
    have hmul : (C₁ * C₂).Congruent
        (smatPair (smatHead C₁ * smatHead C₂) (smatTail C₁ * smatTail C₂)) := by
      rw [smatPair_mul]
      exact SMat.mul_congruent (SMat.congruent_symm (smatPair_head_tail_congruent hm C₁))
        (SMat.congruent_symm (smatPair_head_tail_congruent hm C₂))
    have hht := smatHead_Tail_congruent hm hmul
    have hhead : smatHead (smatPair (smatHead C₁ * smatHead C₂) (smatTail C₁ * smatTail C₂)) =
        smatHead C₁ * smatHead C₂ :=
      SMat.ext fun i j ↦ by fin_cases i; fin_cases j; rfl
    have htail : smatTail (smatPair (smatHead C₁ * smatHead C₂) (smatTail C₁ * smatTail C₂)) =
        smatTail C₁ * smatTail C₂ :=
      SMat.ext fun _ _ ↦ rfl
    refine Prod.ext (Sp.ext ?_) (Sp.ext ?_)
    · change squotHead m hm (Sp.mkOfSMat C₁ hC₁ * Sp.mkOfSMat C₂ hC₂).val =
        squotHead m hm (Sp.mkOfSMat C₁ hC₁).val * squotHead m hm (Sp.mkOfSMat C₂ hC₂).val
      simp only [Sp.mkOfSMat_mul, Sp.mkOfSMat_val, squotHead_mk, SQuot.mk_mul, SQuot.mk_eq_iff]
      rw [← hhead]
      exact hht.1
    · change squotTail m hm (Sp.mkOfSMat C₁ hC₁ * Sp.mkOfSMat C₂ hC₂).val =
        squotTail m hm (Sp.mkOfSMat C₁ hC₁).val * squotTail m hm (Sp.mkOfSMat C₂ hC₂).val
      simp only [Sp.mkOfSMat_mul, Sp.mkOfSMat_val, squotTail_mk, SQuot.mk_mul, SQuot.mk_eq_iff]
      rw [← htail]
      exact hht.2

/-- Inverse of `spConsTwoEquiv` on `Sp.mkOfSMat` representatives. -/
@[simp]
theorem spConsTwoEquiv_symm_mkOfSMat {n : ℕ} (m : Fin n → ℕ) [∀ j, NeZero (m j)]
    (hm : ∀ j, Odd (m j)) (A : SMat ![2]) (B : SMat m)
    (hA : (A.adjoint * SMat.J ![2] * A).Congruent (SMat.J ![2]))
    (hB : (B.adjoint * SMat.J m * B).Congruent (SMat.J m)) :
    (spConsTwoEquiv m hm).symm (Sp.mkOfSMat A hA, Sp.mkOfSMat B hB) =
      Sp.mkOfSMat (smatPair A B) (smatPair_symp hA hB) := by
  apply Sp.ext
  change squotPair m (Sp.mkOfSMat A hA).val (Sp.mkOfSMat B hB).val =
    (Sp.mkOfSMat (smatPair A B) _).val
  simp only [Sp.mkOfSMat_val, squotPair_mk]

end Papers.arxiv_2606_08215
