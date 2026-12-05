module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliana Coelho, "Type of homomorphisms of
   complex tori", arXiv:2608.28655, https://arxiv.org/abs/2608.28655. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DeterminantalDivisor
public import Mathlib.LinearAlgebra.Matrix.Rank

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence

/-!
# Determinantal Divisors, Invariant Factors, and Matrix Type

Formalization of Section 2 ("Determinantal divisors of integral matrices") of Juliana Coelho's
preprint *"Type of homomorphisms of complex tori"* (`arXiv:2608.28655`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_28655.detDivisor`: the $k$-th determinantal divisor $\delta_k(A)$ of an
  integral matrix $A \in M(n \times m, \mathbb{Z})$ (with $\delta_0(A) = 1$, matching
  `Matrix.detDivisor`).
* `Papers.arxiv_2608_28655.lemma_determinantal_divisors_a_zero`,
  `Papers.arxiv_2608_28655.lemma_determinantal_divisors_a`,
  `Papers.arxiv_2608_28655.lemma_determinantal_divisors_a_gl`,
  `Papers.arxiv_2608_28655.lemma_determinantal_divisors_b_zero`,
  `Papers.arxiv_2608_28655.lemma_determinantal_divisors_b`,
  `Papers.arxiv_2608_28655.lemma_determinantal_divisors_c`: divisibility chain, $\mathrm{GL}$
  determinantal divisors equal to $1$, Cauchy–Binet divisibility, and two-sided
  $\mathrm{GL}$-invariance.
* `Papers.arxiv_2608_28655.nonmultiplicativity_example`: the concrete $2 \times 2$ witness
  showing $\delta_1(A) = \delta_1(B) = 1$ while $\delta_1(AB) = 2$.
* `Papers.arxiv_2608_28655.AreEquivalent`: equivalence of $n \times m$ integral matrices under
  $\mathrm{GL}_n(\mathbb{Z}) \times \mathrm{GL}_m(\mathbb{Z})$.
* `Papers.arxiv_2608_28655.matrixRank`, `Papers.arxiv_2608_28655.invariantFactor`,
  `Papers.arxiv_2608_28655.matrixType`: the rank $r$, invariant factors $d_k(A)$, and type
  $(d_1(A), \ldots, d_r(A))$ of an integral matrix $A$, together with the Smith normal form
  existence and uniqueness theorem (`Papers.arxiv_2608_28655.smithNormalForm_exists_unique`) and
  the $\delta_k(A) = \prod_{i=1}^k d_i(A)$ identity.
* `Papers.arxiv_2608_28655.areEquivalent_iff_detDivisor_eq_and_type_eq`: characterization of
  $\mathrm{GL}$-equivalence by equality of determinantal divisors and equality of matrix type.

## Source correspondence

* Section 2 (, definitions of $\delta_k(A)$, $\delta_1(A)$,
  $\delta_n(A)$): `detDivisor`, `detDivisor_one`, `detDivisor_square_self`.
* Lemma 1:
  `lemma_determinantal_divisors_a_zero`, `lemma_determinantal_divisors_a`,
  `lemma_determinantal_divisors_a_gl`, `lemma_determinantal_divisors_b_zero`,
  `lemma_determinantal_divisors_b`, `lemma_determinantal_divisors_c`.
* Non-multiplicativity remark (`A = \mathrm{diag}(1, 2)`, `B = \mathrm{diag}(2, 1)`):
  `nonmultiplicativity_example`.
* Lemma 2:
  `smithNormalForm_exists_unique`, `matrixRank`, `invariantFactor`, `matrixType`,
  `detDivisor_eq_prod_invariantFactors`.
* Corollary 3: `areEquivalent_iff_detDivisor_eq_and_type_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_28655

open Matrix

section DeterminantalDivisors

/-- The $k$-th determinantal divisor $\delta_k(A)$ of an integral matrix
$A \in M(n \times m, \mathbb{Z})$, defined as the nonnegative greatest common divisor of all
$k \times k$ minors of $A$ (with $\delta_0(A) = 1$, and $\delta_k(A) = 0$ if all $k \times k$
minors vanish or $k > \min(n, m)$). -/
noncomputable abbrev detDivisor {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (k : ℕ) : ℤ :=
  Matrix.detDivisor A k

/-- The first determinantal divisor $\delta_1(A)$ equals the nonnegative greatest common divisor
of the entries of $A$. -/
theorem detDivisor_one {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    detDivisor A 1 = Finset.univ.gcd fun p : Fin n × Fin m ↦ A p.1 p.2 :=
  Matrix.detDivisor_one_eq_gcd_entries A

/-- For a square integral matrix $A \in M(n \times n, \mathbb{Z})$, $\delta_n(A) = |\det A|$. -/
theorem detDivisor_square_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    detDivisor A n = |A.det| :=
  Matrix.detDivisor_self_eq_abs_det A

/-- Zero propagation of determinantal divisors: if $\delta_k(A) = 0$, then
$\delta_{k+1}(A) = 0$. -/
theorem lemma_determinantal_divisors_a_zero {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (k : ℕ)
    (hk : detDivisor A k = 0) : detDivisor A (k + 1) = 0 :=
  Matrix.detDivisor_succ_eq_zero_of_eq_zero hk

/-- Divisibility chain of determinantal divisors: $\delta_k(A) \mid \delta_{k+1}(A)$ for every
integral matrix $A$ and $k \in \mathbb{N}$. -/
theorem lemma_determinantal_divisors_a {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (k : ℕ) :
    detDivisor A k ∣ detDivisor A (k + 1) :=
  Matrix.detDivisor_dvd_detDivisor_succ A k

/-- Specialization to invertible integral matrices: if $A \in \mathrm{GL}_n(\mathbb{Z})$ and
$k \le n$, then $\delta_k(A) = 1$. -/
theorem lemma_determinantal_divisors_a_gl {n : ℕ} (A : GL (Fin n) ℤ) {k : ℕ} (hk_le : k ≤ n) :
    detDivisor (A : Matrix (Fin n) (Fin n) ℤ) k = 1 :=
  Matrix.detDivisor_gl_eq_one A hk_le

/-- Zero-divisor propagation under matrix multiplication: if $\delta_k(A) = 0$ or
$\delta_k(B) = 0$, then $\delta_k(AB) = 0$. -/
theorem lemma_determinantal_divisors_b_zero {n m p : ℕ}
    (A : Matrix (Fin n) (Fin m) ℤ) (B : Matrix (Fin m) (Fin p) ℤ) (k : ℕ)
    (h : detDivisor A k = 0 ∨ detDivisor B k = 0) :
    detDivisor (A * B) k = 0 := by
  rcases h with hA | hB
  · exact Matrix.detDivisor_mul_eq_zero_of_left B hA
  · exact Matrix.detDivisor_mul_eq_zero_of_right A hB

/-- Multiplicative divisibility of determinantal divisors: for $A \in M(n \times m, \mathbb{Z})$
and $B \in M(m \times p, \mathbb{Z})$, $\delta_k(A) \cdot \delta_k(B) \mid \delta_k(AB)$. -/
theorem lemma_determinantal_divisors_b {n m p : ℕ}
    (A : Matrix (Fin n) (Fin m) ℤ) (B : Matrix (Fin m) (Fin p) ℤ) (k : ℕ) :
    detDivisor A k * detDivisor B k ∣ detDivisor (A * B) k :=
  Matrix.detDivisor_mul_dvd_detDivisor_mul A B k

/-- Two-sided $\mathrm{GL}$-invariance of determinantal divisors: if
$B \in \mathrm{GL}_n(\mathbb{Z})$ and $B' \in \mathrm{GL}_m(\mathbb{Z})$, then
$\delta_k(A) = \delta_k(B \cdot A \cdot B')$. -/
theorem lemma_determinantal_divisors_c {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℤ) (B : GL (Fin n) ℤ) (B' : GL (Fin m) ℤ) (k : ℕ) :
    detDivisor A k =
      detDivisor ((B : Matrix (Fin n) (Fin n) ℤ) * A * (B' : Matrix (Fin m) (Fin m) ℤ)) k :=
  (Matrix.detDivisor_unit_mul_unit B A B' k).symm

/-- Non-multiplicativity of determinantal divisors: for $A = \mathrm{diag}(1, 2)$ and
$B = \mathrm{diag}(2, 1)$, $\delta_1(A) = \delta_1(B) = 1$ whereas $\delta_1(AB) = 2$. -/
theorem nonmultiplicativity_example :
    let A : Matrix (Fin 2) (Fin 2) ℤ := diagonal ![1, 2]
    let B : Matrix (Fin 2) (Fin 2) ℤ := diagonal ![2, 1]
    detDivisor A 1 = 1 ∧ detDivisor B 1 = 1 ∧ detDivisor (A * B) 1 = 2 :=
  Matrix.detDivisor_nonmultiplicative_witness

/-- Equivalence of integral matrices $A_1, A_2 \in M(n \times m, \mathbb{Z})$ under two-sided
multiplication by $\mathrm{GL}_n(\mathbb{Z})$ and $\mathrm{GL}_m(\mathbb{Z})$. -/
def AreEquivalent {n m : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin m) ℤ) : Prop :=
  ∃ (B : GL (Fin n) ℤ) (B' : GL (Fin m) ℤ),
    A₂ = (B : Matrix (Fin n) (Fin n) ℤ) * A₁ * (B' : Matrix (Fin m) (Fin m) ℤ)

theorem areEquivalent_def {n m : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin m) ℤ) :
    AreEquivalent A₁ A₂ =
      (∃ (B : GL (Fin n) ℤ) (B' : GL (Fin m) ℤ),
        A₂ = (B : Matrix (Fin n) (Fin n) ℤ) * A₁ * (B' : Matrix (Fin m) (Fin m) ℤ)) := by
  rfl

@[simp, grind =]
theorem areEquivalent_iff {n m : ℕ} {A₁ A₂ : Matrix (Fin n) (Fin m) ℤ} :
    AreEquivalent A₁ A₂ ↔
      ∃ (B : GL (Fin n) ℤ) (B' : GL (Fin m) ℤ),
        A₂ = (B : Matrix (Fin n) (Fin n) ℤ) * A₁ * (B' : Matrix (Fin m) (Fin m) ℤ) := by
  rfl

/-- Reflexivity of $\mathrm{GL}$-equivalence of integral matrices. -/
theorem AreEquivalent.refl {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) : AreEquivalent A A :=
  ⟨1, 1, by simp⟩

/-- Symmetry of $\mathrm{GL}$-equivalence of integral matrices. -/
theorem AreEquivalent.symm {n m : ℕ} {A₁ A₂ : Matrix (Fin n) (Fin m) ℤ}
    (h : AreEquivalent A₁ A₂) : AreEquivalent A₂ A₁ := by
  obtain ⟨B, B', rfl⟩ := h
  refine ⟨B⁻¹, B'⁻¹, ?_⟩
  simp [Matrix.mul_assoc]

/-- Transitivity of $\mathrm{GL}$-equivalence of integral matrices. -/
theorem AreEquivalent.trans {n m : ℕ} {A₁ A₂ A₃ : Matrix (Fin n) (Fin m) ℤ}
    (h₁₂ : AreEquivalent A₁ A₂) (h₂₃ : AreEquivalent A₂ A₃) : AreEquivalent A₁ A₃ := by
  obtain ⟨B₁, B₁', rfl⟩ := h₁₂
  obtain ⟨B₂, B₂', rfl⟩ := h₂₃
  refine ⟨B₂ * B₁, B₁' * B₂', ?_⟩
  simp [Matrix.mul_assoc]

end DeterminantalDivisors

section SmithNormalFormAndType

/-- The Smith normal form block matrix of order $n \times m$ with upper-left diagonal block
$\mathrm{diag}(d_0, \ldots, d_{r-1})$ matches `Matrix.rectDiagonal n m d`. -/
abbrev smithBlock {n m r : ℕ} (d : Fin r → ℤ) : Matrix (Fin n) (Fin m) ℤ :=
  Matrix.rectDiagonal n m d

/-- Existence and uniqueness of the **Smith normal form** of an integral matrix
$A \in M(n \times m, \mathbb{Z})$: there exist a unique rank $r \le \min(n, m)$ and unique
positive integers $d_1 \mid d_2 \mid \cdots \mid d_r$ such that $A$ is $\mathrm{GL}$-equivalent to
the block diagonal matrix $\mathrm{diag}(d_1, \ldots, d_r) \oplus 0$. Moreover, $r$ agrees with
the rational rank of $A$ over $\mathbb{Q}$. -/
theorem smithNormalForm_exists_unique {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    ∃ (r : ℕ) (_ : r ≤ n) (_ : r ≤ m) (d : Fin r → ℤ),
      r = (A.map (Int.castRingHom ℚ)).rank ∧
      (∀ i : Fin r, 0 < d i) ∧
      (∀ i j : Fin r, i ≤ j → d i ∣ d j) ∧
      AreEquivalent A (smithBlock d) ∧
      ∀ (r' : ℕ) (_ : r' ≤ n) (_ : r' ≤ m) (d' : Fin r' → ℤ),
        (∀ i : Fin r', 0 < d' i) → (∀ i j : Fin r', i ≤ j → d' i ∣ d' j) →
        AreEquivalent A (smithBlock d') →
          r = r' ∧ ∀ (k : ℕ) (hk : k < r) (hk' : k < r'), d ⟨k, hk⟩ = d' ⟨k, hk'⟩ := by
  obtain ⟨r, hrn, hrm, U, V, d, hd_pos, hd_dvd, hSNF⟩ := Matrix.exists_rect_smith_normal_form A
  have heqv : AreEquivalent A (smithBlock d) := ⟨U, V, hSNF.symm⟩
  have hrank : r = (A.map (Int.castRingHom ℚ)).rank := by
    let fQ : ℤ →+* ℚ := Int.castRingHom ℚ
    let UQ : Matrix (Fin n) (Fin n) ℚ := (U : Matrix (Fin n) (Fin n) ℤ).map fQ
    let VQ : Matrix (Fin m) (Fin m) ℚ := (V : Matrix (Fin m) (Fin m) ℤ).map fQ
    have hUdet : IsUnit UQ.det := by
      have h1 : IsUnit (U : Matrix (Fin n) (Fin n) ℤ).det := ⟨U.det, rfl⟩
      have hdet : UQ.det = fQ (U : Matrix (Fin n) (Fin n) ℤ).det := by
        simpa [UQ] using (RingHom.map_det fQ (U : Matrix (Fin n) (Fin n) ℤ)).symm
      rw [hdet]
      exact h1.map fQ
    have hVdet : IsUnit VQ.det := by
      have h1 : IsUnit (V : Matrix (Fin m) (Fin m) ℤ).det := ⟨V.det, rfl⟩
      have hdet : VQ.det = fQ (V : Matrix (Fin m) (Fin m) ℤ).det := by
        simpa [VQ] using (RingHom.map_det fQ (V : Matrix (Fin m) (Fin m) ℤ)).symm
      rw [hdet]
      exact h1.map fQ
    have hSNFQ :
        UQ * A.map fQ * VQ = (Matrix.rectDiagonal n m d).map fQ := by
      simpa [UQ, VQ, ← RingHom.map_matrix_mul] using congrArg (Matrix.map · fQ) hSNF
    have hrank_eq :
        (A.map fQ).rank = ((Matrix.rectDiagonal n m d).map fQ).rank := by
      rw [← hSNFQ, Matrix.rank_mul_eq_left_of_isUnit_det VQ (UQ * A.map fQ) hVdet,
        Matrix.rank_mul_eq_right_of_isUnit_det UQ (A.map fQ) hUdet]
    rw [hrank_eq]
    have hmap_rect : (Matrix.rectDiagonal n m d).map fQ =
        Matrix.rectDiagonal n m (fun i : Fin r ↦ (d i : ℚ)) := by
      ext i j
      rw [Matrix.map_apply]
      by_cases hi : (i : ℕ) < r
      · by_cases hij : (i : ℕ) = (j : ℕ)
        · rw [Matrix.rectDiagonal_apply_same _ _ _ _ _ hij hi,
            Matrix.rectDiagonal_apply_same _ _ _ _ _ hij hi]
          simp [fQ]
        · rw [Matrix.rectDiagonal_apply_ne _ _ _ hij,
            Matrix.rectDiagonal_apply_ne _ _ _ hij]
          simp [fQ]
      · have hge : r ≤ (i : ℕ) := Nat.le_of_not_lt hi
        rw [Matrix.rectDiagonal_apply_of_ge _ _ _ hge,
          Matrix.rectDiagonal_apply_of_ge _ _ _ hge]
        simp [fQ]
    rw [hmap_rect]
    let M : Matrix (Fin n) (Fin m) ℚ := Matrix.rectDiagonal n m (fun i : Fin r ↦ (d i : ℚ))
    let v : Fin r → Fin m → ℚ := fun k ↦ Pi.single (Fin.castLE hrm k) (1 : ℚ)
    have hrow : ∀ i : Fin n,
        M.row i = if hi : (i : ℕ) < r then (d ⟨i, hi⟩ : ℚ) • v ⟨i, hi⟩ else 0 := by
      intro i
      ext j
      split_ifs with hi
      · by_cases hij : (i : ℕ) = (j : ℕ)
        · have hj : j = Fin.castLE hrm ⟨i, hi⟩ := Fin.ext hij.symm
          subst hj
          rw [Matrix.row_apply]
          change Matrix.rectDiagonal n m (fun k : Fin r ↦ (d k : ℚ)) i (Fin.castLE hrm ⟨i, hi⟩) = _
          rw [Matrix.rectDiagonal_apply_same _ _ _ _ _ hij hi]
          simp [v]
        · have hj : j ≠ Fin.castLE hrm ⟨i, hi⟩ := fun h ↦ hij (congrArg Fin.val h).symm
          simp only [M, v, Matrix.row_apply, Matrix.rectDiagonal_apply_ne _ _ _ hij, Pi.smul_apply,
            Pi.single_apply, smul_eq_mul, hj, ↓reduceIte, mul_zero]
      · simp [M, Matrix.rectDiagonal_apply_of_ge _ _ _ (Nat.le_of_not_lt hi)]
    have hspan_eq : Submodule.span ℚ (Set.range M.row) = Submodule.span ℚ (Set.range v) := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨i, rfl⟩
        rw [hrow i]
        split_ifs with hi
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
        · exact Submodule.zero_mem _
      · rintro _ ⟨k, rfl⟩
        have hdne : (d k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hd_pos k).ne'
        have hk_row := hrow (Fin.castLE hrn k)
        have hlt : ((Fin.castLE hrn k : Fin n) : ℕ) < r := k.isLt
        simp only [hlt, ↓reduceDIte] at hk_row
        have hk_row' : M.row (Fin.castLE hrn k) = (d k : ℚ) • v k := hk_row
        have hmem : M.row (Fin.castLE hrn k) ∈ Submodule.span ℚ (Set.range M.row) :=
          Submodule.subset_span ⟨Fin.castLE hrn k, rfl⟩
        have hsmul := Submodule.smul_mem (Submodule.span ℚ (Set.range M.row)) (d k : ℚ)⁻¹ hmem
        rw [hk_row', smul_smul, inv_mul_cancel₀ hdne, one_smul] at hsmul
        exact hsmul
    have hli : LinearIndependent ℚ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      have h0 := congrFun hc (Fin.castLE hrm k)
      have hinj : ∀ x : Fin r, (Fin.castLE hrm x = Fin.castLE hrm k ↔ x = k) := fun x ↦ by
        simp [Fin.ext_iff]
      simpa [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hinj] using h0
    rw [Matrix.rank_eq_finrank_span_row, hspan_eq, ← Set.finrank,
      ← linearIndependent_iff_card_eq_finrank_span.mp hli, Fintype.card_fin]
  refine ⟨r, hrn, hrm, d, hrank, hd_pos, hd_dvd, heqv,
    fun r' hr'n hr'm d' hd'_pos hd'_dvd heqv' ↦ ?_⟩
  obtain ⟨U', V', hSNF'⟩ := heqv'
  exact Matrix.rect_smith_normal_form_unique hrn hrm hr'n hr'm A U U' V V'
    hd_pos hd'_pos hd_dvd hd'_dvd hSNF hSNF'.symm

/-- The rank $r$ of an integral matrix $A \in M(n \times m, \mathbb{Z})$, matching both its
rational matrix rank and its Smith normal form rank. -/
noncomputable def matrixRank {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) : ℕ :=
  (A.map (Int.castRingHom ℚ)).rank

theorem matrixRank_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    matrixRank A = (A.map (Int.castRingHom ℚ)).rank := by
  rfl

/-- The rank of an $n \times m$ integral matrix is at most $n$. -/
theorem matrixRank_le_left {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    matrixRank A ≤ n := by
  simpa [matrixRank] using (A.map (Int.castRingHom ℚ)).rank_le_height

/-- The rank of an $n \times m$ integral matrix is at most $m$. -/
theorem matrixRank_le_right {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    matrixRank A ≤ m := by
  simpa [matrixRank] using (A.map (Int.castRingHom ℚ)).rank_le_width

/-- The canonical invariant-factor tuple $d(A) : \mathrm{Fin}(\mathrm{rank}(A)) \to \mathbb{Z}$
associated to $A \in M(n \times m, \mathbb{Z})$ by Smith normal form. -/
noncomputable def smithInvariantFactors {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    Fin (matrixRank A) → ℤ :=
  let h := smithNormalForm_exists_unique A
  let d := h.choose_spec.choose_spec.choose_spec.choose
  let hr : h.choose = matrixRank A :=
    h.choose_spec.choose_spec.choose_spec.choose_spec.1
  d ∘ Fin.cast hr.symm

/-- The $k$-th **invariant factor** $d_k(A)$ (1-indexed for $1 \le k \le r$:
$d_k(A) = \delta_k(A) / \delta_{k-1}(A)$ for $1 \le k \le r$ and $d_k(A) = 0$ for $k > r$ or
$k = 0$). -/
noncomputable def invariantFactor {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (k : ℕ) : ℤ :=
  if k = 0 ∨ matrixRank A < k then 0 else detDivisor A k / detDivisor A (k - 1)

theorem invariantFactor_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (k : ℕ) :
    invariantFactor A k =
      if k = 0 ∨ matrixRank A < k then 0 else detDivisor A k / detDivisor A (k - 1) := by
  rfl

@[simp]
theorem invariantFactor_zero {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    invariantFactor A 0 = 0 := by
  simp [invariantFactor]

theorem invariantFactor_eq_zero_of_rank_lt {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) {k : ℕ}
    (hk : matrixRank A < k) : invariantFactor A k = 0 := by
  simp [invariantFactor, hk]

theorem invariantFactor_eq_ediv {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkr : k ≤ matrixRank A) :
    invariantFactor A k = detDivisor A k / detDivisor A (k - 1) := by
  have hneg : ¬ (k = 0 ∨ matrixRank A < k) := by omega
  simp [invariantFactor, hneg]

/-- The **type** of an integral matrix $A$, defined as the finite list
$[d_1(A), \ldots, d_r(A)]$ of its $r = \mathrm{rank}(A)$ positive invariant factors. -/
noncomputable def matrixType {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) : List ℤ :=
  List.ofFn fun i : Fin (matrixRank A) ↦ invariantFactor A (i.1 + 1)

theorem matrixType_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    matrixType A = List.ofFn fun i : Fin (matrixRank A) ↦ invariantFactor A (i.1 + 1) := by
  rfl

@[simp]
theorem matrixType_length {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    (matrixType A).length = matrixRank A := by
  simp [matrixType]

@[simp]
theorem matrixType_getElem {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (k : ℕ)
    (hk : k < (matrixType A).length) :
    (matrixType A)[k] = invariantFactor A (k + 1) := by
  simp [matrixType]

/-- Positivity of the Smith normal form invariant factors of an integral matrix. -/
theorem smithInvariantFactors_pos {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (i : Fin (matrixRank A)) : 0 < smithInvariantFactors A i := by
  exact (smithNormalForm_exists_unique A).choose_spec.choose_spec.choose_spec.choose_spec.2.1 _

/-- Divisibility chain of the Smith normal form invariant factors of an integral matrix. -/
theorem smithInvariantFactors_dvd {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    ∀ i j : Fin (matrixRank A), i ≤ j →
      smithInvariantFactors A i ∣ smithInvariantFactors A j := by
  intro _ _ hij
  exact (smithNormalForm_exists_unique A).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
    _ _ hij

/-- Every integral matrix $A$ is $\mathrm{GL}$-equivalent to the Smith normal form block matrix
built from `smithInvariantFactors A`. -/
theorem smithNormalForm_equiv_smithInvariantFactors {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℤ) :
    AreEquivalent A (smithBlock (n := n) (m := m) (smithInvariantFactors A)) := by
  let h := smithNormalForm_exists_unique A
  have hspec := h.choose_spec.choose_spec.choose_spec.choose_spec
  have heq : h.choose = matrixRank A := hspec.1
  have hblock :
      smithBlock (n := n) (m := m) h.choose_spec.choose_spec.choose_spec.choose =
      smithBlock (n := n) (m := m) (smithInvariantFactors A) := by
    ext i j
    by_cases hi : (i : ℕ) < matrixRank A
    · have hi' : (i : ℕ) < h.choose := heq ▸ hi
      by_cases hij : (i : ℕ) = (j : ℕ)
      · rw [smithBlock, smithBlock, Matrix.rectDiagonal_apply_same _ _ _ _ _ hij hi',
          Matrix.rectDiagonal_apply_same _ _ _ _ _ hij hi]
        rfl
      · rw [smithBlock, smithBlock, Matrix.rectDiagonal_apply_ne _ _ _ hij,
          Matrix.rectDiagonal_apply_ne _ _ _ hij]
    · have hi' : ¬ (i : ℕ) < h.choose := fun hc ↦ hi (heq ▸ hc)
      rw [smithBlock, smithBlock,
        Matrix.rectDiagonal_apply_of_ge _ _ _ (Nat.le_of_not_lt hi'),
        Matrix.rectDiagonal_apply_of_ge _ _ _ (Nat.le_of_not_lt hi)]
  rw [← hblock]
  exact hspec.2.2.2.1

/-- The $k$-th determinantal divisor of $A$ equals the product of its first $k$ Smith invariant
factors for $k \le r$. -/
theorem detDivisor_eq_prod_smithInvariantFactors {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    {k : ℕ} (hk : k ≤ matrixRank A) :
    detDivisor A k =
      ∏ i : Fin k, smithInvariantFactors A ⟨i, lt_of_lt_of_le i.isLt hk⟩ := by
  obtain ⟨B, B', hB⟩ := smithNormalForm_equiv_smithInvariantFactors A
  have hdiv : detDivisor A k =
      detDivisor (smithBlock (n := n) (m := m) (smithInvariantFactors A)) k := by
    rw [hB]
    exact (Matrix.detDivisor_unit_mul_unit B A B' k).symm
  rw [hdiv]
  exact Matrix.detDivisor_rectDiagonal_of_le (matrixRank_le_left A) (matrixRank_le_right A)
    (smithInvariantFactors_pos A) (smithInvariantFactors_dvd A) hk

/-- For $k > \mathrm{rank}(A)$, the $k$-th determinantal divisor $\delta_k(A)$ vanishes. -/
theorem detDivisor_eq_zero_of_rank_lt {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    {k : ℕ} (hk : matrixRank A < k) :
    detDivisor A k = 0 := by
  obtain ⟨B, B', hB⟩ := smithNormalForm_equiv_smithInvariantFactors A
  have hdiv : detDivisor A k =
      detDivisor (smithBlock (n := n) (m := m) (smithInvariantFactors A)) k := by
    rw [hB]
    exact (Matrix.detDivisor_unit_mul_unit B A B' k).symm
  rw [hdiv]
  exact Matrix.detDivisor_rectDiagonal_of_lt hk (smithInvariantFactors A)

/-- For $1 \le k \le r$, `invariantFactor A k` agrees with `smithInvariantFactors A ⟨k - 1, _⟩`. -/
theorem invariantFactor_eq_smith {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ matrixRank A) :
    invariantFactor A k = smithInvariantFactors A ⟨k - 1, by omega⟩ := by
  rw [invariantFactor_eq_ediv A hk1 hkr]
  have hk' : k - 1 + 1 = k := by omega
  have h1 := detDivisor_eq_prod_smithInvariantFactors A hkr
  have h0 := detDivisor_eq_prod_smithInvariantFactors A (by omega : k - 1 ≤ matrixRank A)
  rw [h1, h0]
  have hprod : (∏ i : Fin k, smithInvariantFactors A ⟨i, lt_of_lt_of_le i.isLt hkr⟩) =
      (∏ i : Fin (k - 1), smithInvariantFactors A ⟨i, lt_of_lt_of_le i.isLt (by omega)⟩) *
        smithInvariantFactors A ⟨k - 1, by omega⟩ := by
    let e : Fin k ≃ Fin (k - 1 + 1) := finCongr hk'.symm
    rw [← Equiv.prod_comp e.symm, Fin.prod_univ_castSucc]
    congr 1
  have hpos : (∏ i : Fin (k - 1),
      smithInvariantFactors A ⟨i, lt_of_lt_of_le i.isLt (by omega)⟩) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (smithInvariantFactors_pos A _).ne'
  rw [hprod, Int.mul_ediv_cancel_left _ hpos]

/-- For every $k \in \mathbb{N}$ (both $k \le r$ and $k > r$, since $d_k(A) = 0$ for $k > r$),
$\delta_k(A) = \prod_{i=1}^k d_i(A)$. -/
theorem detDivisor_eq_prod_invariantFactors {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (k : ℕ) :
    detDivisor A k = ∏ i : Fin k, invariantFactor A (i.1 + 1) := by
  by_cases hk : k ≤ matrixRank A
  · rw [detDivisor_eq_prod_smithInvariantFactors A hk]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : i.1 < k := i.isLt
    have heq := (invariantFactor_eq_smith A (k := i.1 + 1) (by omega) (by omega)).symm
    simpa using heq
  · have hlt : matrixRank A < k := Nat.lt_of_not_le hk
    rw [detDivisor_eq_zero_of_rank_lt A hlt]
    symm
    refine Finset.prod_eq_zero (i := ⟨matrixRank A, hlt⟩) (Finset.mem_univ _) ?_
    exact invariantFactor_eq_zero_of_rank_lt A (Nat.lt_succ_self _)

/-- Positivity of the invariant factors $d_k(A)$ for $1 \le k \le \mathrm{rank}(A)$. -/
theorem invariantFactor_pos {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ matrixRank A) :
    0 < invariantFactor A k := by
  rw [invariantFactor_eq_smith A hk1 hkr]
  exact smithInvariantFactors_pos A _

/-- Consecutive divisibility $d_k(A) \mid d_{k+1}(A)$ for $1 \le k$ and
$k + 1 \le \mathrm{rank}(A)$. -/
theorem invariantFactor_dvd_succ {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 1 ≤ matrixRank A) :
    invariantFactor A k ∣ invariantFactor A (k + 1) := by
  rw [invariantFactor_eq_smith A hk1 (by omega), invariantFactor_eq_smith A (by omega) hkr]
  exact smithInvariantFactors_dvd A _ _ (by rw [Fin.le_def]; dsimp; omega)

/-- Divisibility $d_i(A) \mid d_j(A)$ for $1 \le i \le j \le \mathrm{rank}(A)$. -/
theorem invariantFactor_dvd_of_le {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hjr : j ≤ matrixRank A) :
    invariantFactor A i ∣ invariantFactor A j := by
  rw [invariantFactor_eq_smith A hi1 (hij.trans hjr),
    invariantFactor_eq_smith A (hi1.trans hij) hjr]
  exact smithInvariantFactors_dvd A _ _ (by rw [Fin.le_def]; dsimp; omega)

/-- Characterization of the rank $r = \mathrm{rank}(A)$ as the smallest $k \in \mathbb{N}$ such
that $\delta_{k+1}(A) = 0$. -/
theorem matrixRank_eq_rank_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (r : ℕ) :
    matrixRank A = r ↔
      (r = 0 ∨ detDivisor A r ≠ 0) ∧ detDivisor A (r + 1) = 0 := by
  constructor
  · rintro rfl
    refine ⟨?_, detDivisor_eq_zero_of_rank_lt A (Nat.lt_succ_self _)⟩
    rcases Nat.eq_zero_or_pos (matrixRank A) with h0 | hpos
    · exact .inl h0
    · right
      rw [detDivisor_eq_prod_smithInvariantFactors A le_rfl]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (smithInvariantFactors_pos A _).ne'
  · rintro ⟨h1, h2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 : detDivisor A r = 0 := detDivisor_eq_zero_of_rank_lt A hlt
      rcases h1 with rfl | hne0
      · omega
      · exact hne0 h0
    · have hpos : detDivisor A (r + 1) ≠ 0 := by
        rw [detDivisor_eq_prod_smithInvariantFactors A hgt]
        exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (smithInvariantFactors_pos A _).ne'
      exact hpos h2

/-- Two integral matrices $A_1, A_2 \in M(n \times m, \mathbb{Z})$ of the same order are
$\mathrm{GL}$-equivalent if and only if they have the same determinantal divisors, if and only if
they have the same type. -/
theorem areEquivalent_iff_detDivisor_eq_and_type_eq {n m : ℕ}
    (A₁ A₂ : Matrix (Fin n) (Fin m) ℤ) :
    List.TFAE
      [ AreEquivalent A₁ A₂,
        ∀ k : ℕ, detDivisor A₁ k = detDivisor A₂ k,
        matrixType A₁ = matrixType A₂ ] := by
  tfae_have 1 → 2 := fun ⟨B, B', hB⟩ k ↦ by
    rw [hB]
    exact (Matrix.detDivisor_unit_mul_unit B A₁ B' k).symm
  tfae_have 2 → 1 := fun hdiv ↦ by
    obtain ⟨B, B', hB⟩ := (Matrix.exists_gl_mul_mul_eq_iff_detDivisor_eq A₁ A₂).mpr hdiv
    exact ⟨B, B', hB.symm⟩
  tfae_have 2 → 3 := fun hdiv ↦ by
    have hr : matrixRank A₁ = matrixRank A₂ := by
      have h1 := (matrixRank_eq_rank_iff A₁ (matrixRank A₁)).mp rfl
      rw [hdiv (matrixRank A₁ + 1)] at h1
      by_cases h0 : matrixRank A₁ = 0
      · symm
        exact (matrixRank_eq_rank_iff A₂ (matrixRank A₁)).mpr ⟨.inl h0, h1.2⟩
      · have hne : detDivisor A₁ (matrixRank A₁) ≠ 0 := h1.1.resolve_left h0
        rw [hdiv] at hne
        exact ((matrixRank_eq_rank_iff A₂ (matrixRank A₁)).mpr ⟨.inr hne, h1.2⟩).symm
    refine List.ext_getElem (by simp [hr]) fun k hk₁ hk₂ ↦ ?_
    simp only [matrixType_getElem]
    have hlt1 : k + 1 ≤ matrixRank A₁ := by simp only [matrixType_length] at hk₁; omega
    have hlt2 : k + 1 ≤ matrixRank A₂ := hr ▸ hlt1
    rw [invariantFactor_eq_ediv A₁ (by omega) hlt1, invariantFactor_eq_ediv A₂ (by omega) hlt2,
      hdiv (k + 1), hdiv (k + 1 - 1)]
  tfae_have 3 → 2 := fun htype ↦ by
    have hr : matrixRank A₁ = matrixRank A₂ := by
      simpa [matrixType_length] using congrArg List.length htype
    intro k
    by_cases hk : k ≤ matrixRank A₁
    · rw [detDivisor_eq_prod_invariantFactors A₁ k, detDivisor_eq_prod_invariantFactors A₂ k]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have h1 := congrArg (·[(i : ℕ)]?) htype
      simp only [matrixType, List.getElem?_ofFn] at h1
      have hlt1 : (i : ℕ) < matrixRank A₁ := by have := i.isLt; omega
      have hlt2 : (i : ℕ) < matrixRank A₂ := hr ▸ hlt1
      simp only [hlt1, hlt2, ↓reduceDIte] at h1
      exact Option.some.inj h1
    · have hgt1 : matrixRank A₁ < k := Nat.lt_of_not_le hk
      have hgt2 : matrixRank A₂ < k := hr ▸ hgt1
      rw [detDivisor_eq_zero_of_rank_lt A₁ hgt1, detDivisor_eq_zero_of_rank_lt A₂ hgt2]
  tfae_finish

end SmithNormalFormAndType

end Papers.arxiv_2608_28655
