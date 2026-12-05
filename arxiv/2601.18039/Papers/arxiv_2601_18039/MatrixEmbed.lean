module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Koshevoy, Vadim Schechtman, Alexander
   Varchenko, "Quaternities, correspondences, and tetrahedron equations (Summa tetralogiae)",
   arXiv:2601.18039, https://arxiv.org/abs/2601.18039. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection

/-!
# Matrix Block Embeddings, Evolutions, and Elementary Transvections

This module formalizes the adjacent $2 \times 2$ block embedding $\phi_i : M_2(R) \to^* M_n(R)$
used throughout the paper, its lift to $GL_n(R)$, far-apart commutativity
$\phi_i(A)\phi_j(B) = \phi_j(B)\phi_i(A)$ for $|i - j| \ge 2$, matrix evolutions along reduced
decompositions, and the elementary $SL_n$ / $GL_n$ transvection commutator identities.

## Main declarations

* `Papers.arxiv_2601_18039.phiEmbed`: block embedding $\phi_i(A) \in M_n(R)$ acting on rows
  and columns $i, i + 1$.
* `Papers.arxiv_2601_18039.phiEmbedHom` and `Papers.arxiv_2601_18039.phiEmbedGL`: monoid and
  `GL`-group homomorphisms induced by $\phi_i$.
* `Papers.arxiv_2601_18039.phiEmbed_mulVec_single`: action on standard basis vectors.
* `Papers.arxiv_2601_18039.phiEmbed_comm`: commutativity for $|i - j| \ge 2$.
* `Papers.arxiv_2601_18039.matrixEvolution`: partial product
  $B_k = \phi_{i_1}(A_1) \cdots \phi_{i_k}(A_k)$ along a reduced word.
* `Papers.arxiv_2601_18039.transvectionUnit_inv_param`,
  `Papers.arxiv_2601_18039.commutator_transvectionUnit`, and
  `Papers.arxiv_2601_18039.commutator_transvectionUnit_three`: inverse and Chevalley commutator
  identities for elementary transvections.

## Source correspondence

* Section 1.6 (`bz-wronskians6.tex:420-446`): `phiEmbed`, `phiEmbedGL`, `phiEmbed_mulVec_single`,
  `matrixEvolution`.
* Section 4.1 (`bz-wronskians6.tex:744-757`): `transvectionUnit_inv_param`,
  `commutator_transvectionUnit`, `commutator_transvectionUnit_three`.

## Formalization Notes

* Section 1.7 (`bz-wronskians6.tex:456-457`) claims that if $A_i \in B^c_2$ then every
  intermediate matrix $B_i$ lies in $B^c_n$; this fails for $n \ge 3$ and $1 \le i < c(n)$ (see
  `ErrataCounterexamples.lean`), and only $B_{c(n)} \in B^c_n$ holds unconditionally (proved in
  `LongProducts.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2601_18039

open Matrix TauCeti

open scoped commutatorElement

/-! ### 1. Matrix Embeddings and Evolutions (§1.6) -/

section MatrixEmbed

variable {R : Type*}

private def embedIdx0 (n : ℕ) (i : Fin (n - 1)) : Fin n :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩

private def embedIdx1 (n : ℕ) (i : Fin (n - 1)) : Fin n :=
  ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩

private lemma embedIdx0_ne_embedIdx1 (n : ℕ) (i : Fin (n - 1)) :
    embedIdx0 n i ≠ embedIdx1 n i :=
  Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self i.val))

private lemma embedIdx1_ne_embedIdx0 (n : ℕ) (i : Fin (n - 1)) :
    embedIdx1 n i ≠ embedIdx0 n i :=
  (embedIdx0_ne_embedIdx1 n i).symm

/-- Block embedding $\phi_i(A)$ of a $2 \times 2$ matrix $A$ into $M_n(R)$ acting in rows and
columns $i$ and $i + 1$ and as the identity elsewhere. -/
def phiEmbed [Zero R] [One R] (n : ℕ) (i : Fin (n - 1))
    (A : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin n) (Fin n) R :=
  let s0 : Fin n := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
  let s1 : Fin n := ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
  Matrix.of fun r c ↦
    if r = s0 then
      if c = s0 then A 0 0 else if c = s1 then A 0 1 else 0
    else if r = s1 then
      if c = s0 then A 1 0 else if c = s1 then A 1 1 else 0
    else
      if r = c then 1 else 0

/-- Definitional formula for `phiEmbed`. -/
theorem phiEmbed_def [Zero R] [One R] (n : ℕ) (i : Fin (n - 1))
    (A : Matrix (Fin 2) (Fin 2) R) :
    phiEmbed n i A =
      Matrix.of fun r c ↦
        if r = ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ then
          if c = ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ then A 0 0
          else if c = ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ then A 0 1 else 0
        else if r = ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ then
          if c = ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ then A 1 0
          else if c = ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ then A 1 1 else 0
        else
          if r = c then 1 else 0 :=
  rfl

@[simp]
theorem phiEmbed_apply_fst_fst [Zero R] [One R] (n : ℕ) (i : Fin (n - 1))
    (A : Matrix (Fin 2) (Fin 2) R) :
    phiEmbed n i A ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
      ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ = A 0 0 := by
  simp [phiEmbed_def]

@[simp]
theorem phiEmbed_apply_fst_snd [Zero R] [One R] (n : ℕ) (i : Fin (n - 1))
    (A : Matrix (Fin 2) (Fin 2) R) :
    phiEmbed n i A ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
      ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ = A 0 1 := by
  have hne : (⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : Fin n) ≠
      ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ :=
    embedIdx1_ne_embedIdx0 n i
  simp [phiEmbed_def, hne]

@[simp]
theorem phiEmbed_apply_snd_fst [Zero R] [One R] (n : ℕ) (i : Fin (n - 1))
    (A : Matrix (Fin 2) (Fin 2) R) :
    phiEmbed n i A ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
      ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ = A 1 0 := by
  have hne : (⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : Fin n) ≠
      ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ :=
    embedIdx1_ne_embedIdx0 n i
  simp [phiEmbed_def, hne]

@[simp]
theorem phiEmbed_apply_snd_snd [Zero R] [One R] (n : ℕ) (i : Fin (n - 1))
    (A : Matrix (Fin 2) (Fin 2) R) :
    phiEmbed n i A ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
      ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ = A 1 1 := by
  have hne : (⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : Fin n) ≠
      ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ :=
    embedIdx1_ne_embedIdx0 n i
  simp [phiEmbed_def, hne]

private lemma phiEmbed_apply_of_row_ne [Zero R] [One R] (n : ℕ) (i : Fin (n - 1))
    (A : Matrix (Fin 2) (Fin 2) R) {r c : Fin n}
    (h0 : r ≠ embedIdx0 n i) (h1 : r ≠ embedIdx1 n i) :
    phiEmbed n i A r c = if r = c then 1 else 0 := by
  dsimp only [embedIdx0, embedIdx1] at h0 h1
  simp [phiEmbed_def, h0, h1]

private lemma phiEmbed_apply_of_col_ne [Zero R] [One R] (n : ℕ) (i : Fin (n - 1))
    (A : Matrix (Fin 2) (Fin 2) R) {r c : Fin n}
    (h0 : c ≠ embedIdx0 n i) (h1 : c ≠ embedIdx1 n i) :
    phiEmbed n i A r c = if r = c then 1 else 0 := by
  dsimp only [embedIdx0, embedIdx1] at h0 h1
  rw [phiEmbed_def, Matrix.of_apply]
  by_cases hr0 : r = ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
  · subst hr0
    simp [h0, h1, h0.symm]
  · by_cases hr1 : r = ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
    · subst hr1
      simp [hr0, h0, h1, h1.symm]
    · simp [hr0, hr1]

private lemma phiEmbed_apply_row_mem_col_ne [Zero R] [One R] (n : ℕ) (i : Fin (n - 1))
    (A : Matrix (Fin 2) (Fin 2) R) {r c : Fin n}
    (hr : r = embedIdx0 n i ∨ r = embedIdx1 n i)
    (hc0 : c ≠ embedIdx0 n i) (hc1 : c ≠ embedIdx1 n i) :
    phiEmbed n i A r c = 0 := by
  rw [phiEmbed_apply_of_col_ne n i A hc0 hc1]
  have hrc : r ≠ c := by
    rintro rfl
    rcases hr with rfl | rfl
    · exact hc0 rfl
    · exact hc1 rfl
  simp [hrc]

private lemma phiEmbed_mul_of_row_ne [Semiring R] (n : ℕ) (i : Fin (n - 1))
    (A : Matrix (Fin 2) (Fin 2) R) (M : Matrix (Fin n) (Fin n) R) {r c : Fin n}
    (h0 : r ≠ embedIdx0 n i) (h1 : r ≠ embedIdx1 n i) :
    (phiEmbed n i A * M) r c = M r c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single r]
  · simp [phiEmbed_apply_of_row_ne n i A h0 h1]
  · intro k _ hkr
    simp [phiEmbed_apply_of_row_ne n i A h0 h1, hkr.symm]
  · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma mul_phiEmbed_of_col_ne [Semiring R] (n : ℕ) (i : Fin (n - 1))
    (M : Matrix (Fin n) (Fin n) R) (A : Matrix (Fin 2) (Fin 2) R) {r c : Fin n}
    (h0 : c ≠ embedIdx0 n i) (h1 : c ≠ embedIdx1 n i) :
    (M * phiEmbed n i A) r c = M r c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single c]
  · simp [phiEmbed_apply_of_col_ne n i A h0 h1]
  · intro k _ hkc
    simp [phiEmbed_apply_of_col_ne n i A h0 h1, hkc]
  · intro hc; exact absurd (Finset.mem_univ c) hc

@[simp]
theorem phiEmbed_one [Semiring R] (n : ℕ) (i : Fin (n - 1)) :
    phiEmbed n i (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext r c
  rw [Matrix.one_apply]
  by_cases hr0 : r = embedIdx0 n i
  · subst hr0
    by_cases hc0 : c = embedIdx0 n i
    · subst hc0; simp [embedIdx0]
    · by_cases hc1 : c = embedIdx1 n i
      · subst hc1
        simp [embedIdx0, embedIdx1, Fin.ext_iff]
      · simp [phiEmbed_apply_of_col_ne n i _ hc0 hc1]
  · by_cases hr1 : r = embedIdx1 n i
    · subst hr1
      by_cases hc0 : c = embedIdx0 n i
      · subst hc0
        simp [embedIdx0, embedIdx1, Fin.ext_iff, Nat.ne_of_gt (Nat.lt_succ_self _)]
      · by_cases hc1 : c = embedIdx1 n i
        · subst hc1; simp [embedIdx1]
        · simp [phiEmbed_apply_of_col_ne n i _ hc0 hc1]
    · exact phiEmbed_apply_of_row_ne n i _ hr0 hr1

@[simp]
theorem phiEmbed_mul [CommRing R] (n : ℕ) (i : Fin (n - 1))
    (A B : Matrix (Fin 2) (Fin 2) R) :
    phiEmbed n i (A * B) = phiEmbed n i A * phiEmbed n i B := by
  ext r c
  by_cases hr : r = embedIdx0 n i ∨ r = embedIdx1 n i
  · by_cases hc : c = embedIdx0 n i ∨ c = embedIdx1 n i
    · have hsum : (phiEmbed n i A * phiEmbed n i B) r c =
          phiEmbed n i A r (embedIdx0 n i) * phiEmbed n i B (embedIdx0 n i) c +
            phiEmbed n i A r (embedIdx1 n i) * phiEmbed n i B (embedIdx1 n i) c := by
        rw [Matrix.mul_apply]
        have h1 : embedIdx1 n i ∈ Finset.univ.erase (embedIdx0 n i) :=
          Finset.mem_erase.mpr ⟨embedIdx1_ne_embedIdx0 n i, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (embedIdx0 n i)),
          ← Finset.add_sum_erase (Finset.univ.erase (embedIdx0 n i)) _ h1]
        have hzero : ∑ k ∈ (Finset.univ.erase (embedIdx0 n i)).erase (embedIdx1 n i),
            phiEmbed n i A r k * phiEmbed n i B k c = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hk0 : k ≠ embedIdx0 n i :=
            fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 h
          have hk1 : k ≠ embedIdx1 n i := fun h ↦ (Finset.mem_erase.mp hk).1 h
          rw [phiEmbed_apply_row_mem_col_ne n i A hr hk0 hk1, zero_mul]
        rw [hzero, add_zero]
      rw [hsum]
      rcases hr with rfl | rfl <;> rcases hc with rfl | rfl <;>
        simp [embedIdx0, embedIdx1, Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [not_or] at hc
      rw [phiEmbed_apply_row_mem_col_ne n i (A * B) hr hc.1 hc.2,
        mul_phiEmbed_of_col_ne n i _ B hc.1 hc.2,
        phiEmbed_apply_row_mem_col_ne n i A hr hc.1 hc.2]
  · simp only [not_or] at hr
    rw [phiEmbed_apply_of_row_ne n i (A * B) hr.1 hr.2,
      phiEmbed_mul_of_row_ne n i A _ hr.1 hr.2,
      phiEmbed_apply_of_row_ne n i B hr.1 hr.2]

/-- `phiEmbed` as a monoid homomorphism
`Matrix (Fin 2) (Fin 2) R →* Matrix (Fin n) (Fin n) R`. -/
def phiEmbedHom [CommRing R] (n : ℕ) (i : Fin (n - 1)) :
    Matrix (Fin 2) (Fin 2) R →* Matrix (Fin n) (Fin n) R where
  toFun := phiEmbed n i
  map_one' := phiEmbed_one n i
  map_mul' := phiEmbed_mul n i

@[simp]
theorem phiEmbedHom_apply [CommRing R] (n : ℕ) (i : Fin (n - 1))
    (A : Matrix (Fin 2) (Fin 2) R) :
    phiEmbedHom n i A = phiEmbed n i A :=
  rfl

/-- Lift of `phiEmbed` to a group homomorphism `GL (Fin 2) R →* GL (Fin n) R`. -/
def phiEmbedGL [CommRing R] (n : ℕ) (i : Fin (n - 1)) :
    GL (Fin 2) R →* GL (Fin n) R :=
  Units.map (phiEmbedHom (R := R) n i)

@[simp]
theorem coe_phiEmbedGL [CommRing R] (n : ℕ) (i : Fin (n - 1)) (A : GL (Fin 2) R) :
    (phiEmbedGL n i A : Matrix (Fin n) (Fin n) R) = phiEmbed n i A :=
  rfl

/-- Left multiplication by `phiEmbed n i A` acts on standard basis column vectors `Pi.single k 1`
(`M *ᵥ e_k`); relative to `bz-wronskians6.tex:433-436`, entries appear transposed (`A 0 0, A 1 0` on
`e_i` and `A 0 1, A 1 1` on `e_{i+1}`) matching the standard linear-operator matrix convention. -/
theorem phiEmbed_mulVec_single [CommRing R] (n : ℕ) (i : Fin (n - 1))
    (A : Matrix (Fin 2) (Fin 2) R) (k : Fin n) :
    phiEmbed n i A *ᵥ Pi.single k (1 : R) =
      if k = ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ then
        A 0 0 • Pi.single ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ 1 +
          A 1 0 • Pi.single ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ 1
      else if k = ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ then
        A 0 1 • Pi.single ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ 1 +
          A 1 1 • Pi.single ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ 1
      else
        Pi.single k 1 := by
  ext r
  simp only [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_smul, smul_eq_mul, one_mul,
    Matrix.col_apply]
  split_ifs with hk0 hk1
  · subst hk0
    by_cases hr0 : r = embedIdx0 n i
    · subst hr0; simp [embedIdx0, Fin.ext_iff]
    · by_cases hr1 : r = embedIdx1 n i
      · subst hr1; simp [embedIdx1, Fin.ext_iff, Nat.ne_of_gt (Nat.lt_succ_self _)]
      · dsimp only [embedIdx0, embedIdx1] at hr0 hr1
        simp [phiEmbed_apply_of_row_ne n i A hr0 hr1, hr0, hr1]
  · subst hk1
    by_cases hr0 : r = embedIdx0 n i
    · subst hr0; simp [embedIdx0, Fin.ext_iff]
    · by_cases hr1 : r = embedIdx1 n i
      · subst hr1; simp [embedIdx1, Fin.ext_iff, Nat.ne_of_gt (Nat.lt_succ_self _)]
      · dsimp only [embedIdx0, embedIdx1] at hr0 hr1
        simp [phiEmbed_apply_of_row_ne n i A hr0 hr1, hr0, hr1]
  · rw [phiEmbed_apply_of_col_ne n i A hk0 hk1, Pi.single_apply, eq_comm]

/-- Far-apart block embeddings commute: if `|i - j| ≥ 2`, `phiEmbed n i A` commutes with
`phiEmbed n j B`. -/
theorem phiEmbed_comm [CommRing R] (n : ℕ) {i j : Fin (n - 1)}
    (hij : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) (A B : Matrix (Fin 2) (Fin 2) R) :
    phiEmbed n i A * phiEmbed n j B = phiEmbed n j B * phiEmbed n i A := by
  have disj_ij : ∀ s : Fin n, (s = embedIdx0 n i ∨ s = embedIdx1 n i) →
      s ≠ embedIdx0 n j ∧ s ≠ embedIdx1 n j := by
    intro s hs
    rcases hs with rfl | rfl <;>
      exact ⟨Fin.ne_of_val_ne (by dsimp [embedIdx0, embedIdx1]; omega),
        Fin.ne_of_val_ne (by dsimp [embedIdx0, embedIdx1]; omega)⟩
  have disj_ji : ∀ s : Fin n, (s = embedIdx0 n j ∨ s = embedIdx1 n j) →
      s ≠ embedIdx0 n i ∧ s ≠ embedIdx1 n i := by
    intro s hs
    rcases hs with rfl | rfl <;>
      exact ⟨Fin.ne_of_val_ne (by dsimp [embedIdx0, embedIdx1]; omega),
        Fin.ne_of_val_ne (by dsimp [embedIdx0, embedIdx1]; omega)⟩
  ext r c
  by_cases hri : r = embedIdx0 n i ∨ r = embedIdx1 n i
  · have hrj := disj_ij r hri
    by_cases hcj : c = embedIdx0 n j ∨ c = embedIdx1 n j
    · have hci := disj_ji c hcj
      rw [phiEmbed_mul_of_row_ne n j B _ hrj.1 hrj.2,
        phiEmbed_apply_row_mem_col_ne n i A hri hci.1 hci.2, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : k = embedIdx0 n i ∨ k = embedIdx1 n i
      · have hkj := disj_ij k hki
        have hkc : k ≠ c := by rcases hcj with rfl | rfl <;> [exact hkj.1; exact hkj.2]
        simp [phiEmbed_apply_of_row_ne n j B hkj.1 hkj.2, hkc]
      · simp only [not_or] at hki
        rw [phiEmbed_apply_row_mem_col_ne n i A hri hki.1 hki.2, zero_mul]
    · simp only [not_or] at hcj
      rw [mul_phiEmbed_of_col_ne n j _ B hcj.1 hcj.2,
        phiEmbed_mul_of_row_ne n j B _ hrj.1 hrj.2]
  · simp only [not_or] at hri
    by_cases hci : c = embedIdx0 n i ∨ c = embedIdx1 n i
    · by_cases hrj : r = embedIdx0 n j ∨ r = embedIdx1 n j
      · have hcj := disj_ij c hci
        rw [phiEmbed_mul_of_row_ne n i A _ hri.1 hri.2,
          phiEmbed_apply_row_mem_col_ne n j B hrj hcj.1 hcj.2, Matrix.mul_apply]
        refine Eq.symm (Finset.sum_eq_zero fun k _ ↦ ?_)
        by_cases hkj : k = embedIdx0 n j ∨ k = embedIdx1 n j
        · have hki := disj_ji k hkj
          have hkc : k ≠ c := by rcases hci with rfl | rfl <;> [exact hki.1; exact hki.2]
          simp [phiEmbed_apply_of_row_ne n i A hki.1 hki.2, hkc]
        · simp only [not_or] at hkj
          rw [phiEmbed_apply_row_mem_col_ne n j B hrj hkj.1 hkj.2, zero_mul]
      · simp only [not_or] at hrj
        rw [phiEmbed_mul_of_row_ne n i A _ hri.1 hri.2,
          phiEmbed_mul_of_row_ne n j B _ hrj.1 hrj.2,
          phiEmbed_apply_of_row_ne n j B hrj.1 hrj.2,
          phiEmbed_apply_of_row_ne n i A hri.1 hri.2]
    · simp only [not_or] at hci
      rw [phiEmbed_mul_of_row_ne n i A _ hri.1 hri.2,
        mul_phiEmbed_of_col_ne n i _ A hci.1 hci.2]

/-- Matrix evolution $B_k = \phi_{i_1}(A_1) \cdots \phi_{i_k}(A_k)$ along a sequence of indices
`word` and $2 \times 2$ matrices `mats` (§1.6). -/
def matrixEvolution [CommRing R] (n : ℕ) (word : List (Fin (n - 1)))
    (mats : List (Matrix (Fin 2) (Fin 2) R)) (k : ℕ) : Matrix (Fin n) (Fin n) R :=
  ((List.zipWith (phiEmbed n) word mats).take k).prod

/-- Definitional formula for `matrixEvolution`. -/
theorem matrixEvolution_def [CommRing R] (n : ℕ) (word : List (Fin (n - 1)))
    (mats : List (Matrix (Fin 2) (Fin 2) R)) (k : ℕ) :
    matrixEvolution n word mats k = ((List.zipWith (phiEmbed n) word mats).take k).prod :=
  rfl

end MatrixEmbed

/-! ### 2. Transvections in SL_n / GL_n (§4.1) -/

section Transvections

variable {R : Type*} [CommRing R]

/-- Inverse of an elementary transvection $e_{ij}^a$ is $e_{ij}^{-a}$ (L747). -/
theorem transvectionUnit_inv_param {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a : R) :
    (transvectionUnit (A := R) hij a)⁻¹ = transvectionUnit hij (-a) :=
  TauCeti.transvectionUnit_inv hij a

/-- Chevalley commutator $[e_{ij}^a, e_{jk}^b] = e_{ik}^{ab}$ for distinct $i, j, k$ (L751). -/
theorem commutator_transvectionUnit {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : R) :
    ⁅transvectionUnit (A := R) hij a, transvectionUnit hjk b⁆ = transvectionUnit hik (a * b) :=
  TauCeti.commutatorElement_transvectionUnit hij hjk hik a b

/-- Explicit $3 \times 3$ case $[e_{12}^a, e_{23}^b] = e_{13}^{ab}$ (L756). -/
theorem commutator_transvectionUnit_three (a b : R) :
    ⁅transvectionUnit (n := Fin 3) (A := R) (i := 0) (j := 1) (by decide) a,
      transvectionUnit (n := Fin 3) (A := R) (i := 1) (j := 2) (by decide) b⁆ =
      transvectionUnit (n := Fin 3) (A := R) (i := 0) (j := 2) (by decide) (a * b) :=
  commutator_transvectionUnit (R := R) (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide) a b

end Transvections

end Papers.arxiv_2601_18039
