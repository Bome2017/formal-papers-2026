module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shida Cao, Bin Zhou, Guang-Ren Duan,
   "Determination of the output injection of invertible linear systems for guaranteeing a
   regular relative degree", arXiv:2609.20018, https://arxiv.org/abs/2609.20018. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockHankelRref
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2609_20018.BlockSlice

/-!
# Output-Injection Transformation Operators and Matrix Polynomials

This module formalizes the output-injection transformation matrix `Ω_o^{[i]}(L)`, the matrix
polynomials `R`, `S_j(L)`, `S(L)`, and the recursive auxiliary blocks `H_i` together with the
nonsingularity of the stacked matrix `[H_1; ...; H_k]`, as well as the output-injection power
expansion and block skew-lower Hankel factorization from Cao, Zhou, and Duan
(*Determination of the output injection of invertible linear systems for guaranteeing a regular
relative degree*, `arXiv:2609.20018`).

## Source correspondence

- `\label{thm: CA^iB=?}` (Lemma 11): `Papers.arxiv_2609_20018.mul_pow_mul_eq_add_mul_pow`.
- `\label{thm: Qi(A,B,C)=Pio(A,C,L)*Qi(A+LC,B,C)}` (Lemma 12):
  `Papers.arxiv_2609_20018.skewLowerBlockHankel_markov_eq`.

All declarations live in `namespace Papers.arxiv_2609_20018` and rely only on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2609_20018

open scoped Matrix BigOperators

@[expose] public section

/-! ### 1. Output-Injection Transformation Matrix `Ω_o^{[i]}(L)` -/

/-- Output-injection transformation matrix `Ω_o^{[i]}(L) ∈ K^{mi × mi}`:
block `(p, q)` is `I_m` if `p = q`, `- C A^{p - q - 1} L` if `q < p`, and `0` if `p < q`. -/
def omegaObs {n m : ℕ} {K : Type*} [Semiring K] [Neg K]
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin n) (Fin m) K) (i : ℕ) :
    Matrix (Fin i × Fin m) (Fin i × Fin m) K :=
  Matrix.of fun p q =>
    if p.1 = q.1 then (1 : Matrix (Fin m) (Fin m) K) p.2 q.2
    else if q.1 < p.1 then -(C * A ^ (p.1.1 - q.1.1 - 1) * L) p.2 q.2
    else 0

theorem omegaObs_def {n m : ℕ} {K : Type*} [Semiring K] [Neg K]
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin n) (Fin m) K) (i : ℕ) :
    omegaObs A C L i =
      Matrix.of fun p q =>
        if p.1 = q.1 then (1 : Matrix (Fin m) (Fin m) K) p.2 q.2
        else if q.1 < p.1 then -(C * A ^ (p.1.1 - q.1.1 - 1) * L) p.2 q.2
        else 0 :=
  rfl

@[simp]
theorem omegaObs_apply {n m : ℕ} {K : Type*} [Semiring K] [Neg K]
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin n) (Fin m) K) (i : ℕ) (p q : Fin i × Fin m) :
    omegaObs A C L i p q =
      if p.1 = q.1 then (1 : Matrix (Fin m) (Fin m) K) p.2 q.2
      else if q.1 < p.1 then -(C * A ^ (p.1.1 - q.1.1 - 1) * L) p.2 q.2
      else 0 :=
  rfl

theorem omegaObs_apply_diag {n m : ℕ} {K : Type*} [Semiring K] [Neg K]
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin n) (Fin m) K) (i : ℕ) (r : Fin i) (a b : Fin m) :
    omegaObs A C L i (r, a) (r, b) = (1 : Matrix (Fin m) (Fin m) K) a b := by
  simp

theorem omegaObs_apply_of_lt {n m : ℕ} {K : Type*} [Semiring K] [Neg K]
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin n) (Fin m) K) (i : ℕ) {p q : Fin i × Fin m} (hpq : p.1 < q.1) :
    omegaObs A C L i p q = 0 := by
  have hne : p.1 ≠ q.1 := ne_of_lt hpq
  have hnotgt : ¬ q.1 < p.1 := not_lt_of_gt hpq
  simp [hne, hnotgt]

theorem omegaObs_apply_of_gt {n m : ℕ} {K : Type*} [Semiring K] [Neg K]
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin n) (Fin m) K) (i : ℕ) {p q : Fin i × Fin m} (hqp : q.1 < p.1) :
    omegaObs A C L i p q = -(C * A ^ (p.1.1 - q.1.1 - 1) * L) p.2 q.2 := by
  have hne : p.1 ≠ q.1 := ne_of_gt hqp
  simp [hne, hqp]

theorem omegaObs_blockTriangular {n m : ℕ} {K : Type*} [Semiring K] [Neg K]
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin n) (Fin m) K) (i : ℕ) :
    (omegaObs A C L i).BlockTriangular (OrderDual.toDual ∘ Prod.fst) := by
  intro p q hpq
  exact omegaObs_apply_of_lt A C L i hpq

theorem omegaObs_det {n m : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin n) (Fin m) K) (i : ℕ) :
    (omegaObs A C L i).det = 1 := by
  rw [(omegaObs_blockTriangular A C L i).det_fintype]
  apply Finset.prod_eq_one
  intro r _
  let e : { a : Fin i × Fin m // (OrderDual.toDual ∘ Prod.fst) a = r } ≃ Fin m :=
    { toFun := fun a => a.1.2
      invFun := fun b => ⟨(OrderDual.ofDual r, b), rfl⟩
      left_inv := fun ⟨⟨p1, p2⟩, hp⟩ => by
        have hp' : p1 = OrderDual.ofDual r := hp
        subst hp'
        rfl
      right_inv := fun _ => rfl }
  have hblock :
      (omegaObs A C L i).toSquareBlock (OrderDual.toDual ∘ Prod.fst) r =
        (1 : Matrix (Fin m) (Fin m) K).reindex e.symm e.symm := by
    ext ⟨⟨p1, p2⟩, hp⟩ ⟨⟨q1, q2⟩, hq⟩
    have hp' : p1 = OrderDual.ofDual r := hp
    have hq' : q1 = OrderDual.ofDual r := hq
    subst hp' hq'
    change omegaObs A C L i (q1, p2) (q1, q2) = (1 : Matrix (Fin m) (Fin m) K) p2 q2
    simp
  rw [hblock, Matrix.det_reindex_self, Matrix.det_one]

theorem isUnit_omegaObs_det {n m : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin n) (Fin m) K) (i : ℕ) :
    IsUnit (omegaObs A C L i).det := by
  rw [omegaObs_det]
  exact isUnit_one

/-! ### 2. Matrix Polynomials `R`, `S_j(L)`, and `S(L)` -/

/-- Horizontal concatenation `R = [R_{n_i^*} ... R_2 R_1] ∈ K^{m × m n_i^*}`. -/
def rFull {m : ℕ} {K : Type*} (RBlocks : ℕ → Matrix (Fin m) (Fin m) K) (nSharp : ℕ) :
    Matrix (Fin m) (Fin nSharp × Fin m) K :=
  Matrix.of fun r p => RBlocks (nSharp - p.1.1) r p.2

theorem rFull_def {m : ℕ} {K : Type*} (RBlocks : ℕ → Matrix (Fin m) (Fin m) K) (nSharp : ℕ) :
    rFull RBlocks nSharp = Matrix.of fun r p => RBlocks (nSharp - p.1.1) r p.2 :=
  rfl

@[simp]
theorem rFull_apply {m : ℕ} {K : Type*} (RBlocks : ℕ → Matrix (Fin m) (Fin m) K) (nSharp : ℕ)
    (r : Fin m) (p : Fin nSharp × Fin m) :
    rFull RBlocks nSharp r p = RBlocks (nSharp - p.1.1) r p.2 :=
  rfl

/-- `j`-th matrix block `S_j(L) = (R_j - ∑_{k=1}^{j-1} R_{j-k} C A^{k-1} L) R_1⁻¹`. -/
noncomputable def sMatBlock {n m : ℕ} {K : Type*} [CommRing K]
    (RBlocks : ℕ → Matrix (Fin m) (Fin m) K) (R₁ : Matrix (Fin m) (Fin m) K)
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin n) (Fin m) K) (j : ℕ) :
    Matrix (Fin m) (Fin m) K :=
  (RBlocks j -
    ∑ k ∈ Finset.Icc 1 (j - 1), RBlocks (j - k) * C * A ^ (k - 1) * L) * R₁⁻¹

theorem sMatBlock_def {n m : ℕ} {K : Type*} [CommRing K]
    (RBlocks : ℕ → Matrix (Fin m) (Fin m) K) (R₁ : Matrix (Fin m) (Fin m) K)
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin n) (Fin m) K) (j : ℕ) :
    sMatBlock RBlocks R₁ A C L j =
      (RBlocks j -
        ∑ k ∈ Finset.Icc 1 (j - 1), RBlocks (j - k) * C * A ^ (k - 1) * L) * R₁⁻¹ :=
  rfl

theorem sMatBlock_one {n m : ℕ} {K : Type*} [CommRing K]
    {RBlocks : ℕ → Matrix (Fin m) (Fin m) K} {R₁ : Matrix (Fin m) (Fin m) K}
    (hR₁ : RBlocks 1 = R₁) (hinv : IsUnit R₁.det)
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin n) (Fin m) K) :
    sMatBlock RBlocks R₁ A C L 1 = 1 := by
  simp [sMatBlock_def, hR₁, Matrix.mul_nonsing_inv R₁ hinv]

/-- Full matrix polynomial `S(L) = R Ω_o^{[n_i^*]}(L) (I_{n_i^*} ⊗ R_1⁻¹) ∈ K^{m × m n_i^*}`. -/
noncomputable def sMatFull {n m : ℕ} {K : Type*} [CommRing K]
    (RBlocks : ℕ → Matrix (Fin m) (Fin m) K) (R₁ : Matrix (Fin m) (Fin m) K)
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin n) (Fin m) K) (nSharp : ℕ) :
    Matrix (Fin m) (Fin nSharp × Fin m) K :=
  rFull RBlocks nSharp * omegaObs A C L nSharp *
    Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin nSharp) (Fin nSharp) K) R₁⁻¹

theorem sMatFull_def {n m : ℕ} {K : Type*} [CommRing K]
    (RBlocks : ℕ → Matrix (Fin m) (Fin m) K) (R₁ : Matrix (Fin m) (Fin m) K)
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin n) (Fin m) K) (nSharp : ℕ) :
    sMatFull RBlocks R₁ A C L nSharp =
      rFull RBlocks nSharp * omegaObs A C L nSharp *
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin nSharp) (Fin nSharp) K) R₁⁻¹ :=
  rfl

theorem sMatFull_block {n m : ℕ} {K : Type*} [CommRing K]
    (RBlocks : ℕ → Matrix (Fin m) (Fin m) K) (R₁ : Matrix (Fin m) (Fin m) K)
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin n) (Fin m) K) (nSharp : ℕ) (q : Fin nSharp) (a b : Fin m) :
    sMatFull RBlocks R₁ A C L nSharp a (q, b) =
      sMatBlock RBlocks R₁ A C L (nSharp - q.1) a b := by
  rw [sMatFull_def, Matrix.mul_apply]
  have hkron : ∀ x : Fin nSharp × Fin m,
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin nSharp) (Fin nSharp) K) R₁⁻¹ x (q, b) =
        if x.1 = q then R₁⁻¹ x.2 b else 0 := by
    intro ⟨x1, x2⟩
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp_rw [hkron, mul_ite, mul_zero]
  rw [Fintype.sum_prod_type]
  have hcol : ∀ x2 : Fin m,
      (∑ x1 : Fin nSharp,
        if x1 = q then (rFull RBlocks nSharp * omegaObs A C L nSharp) a (x1, x2) * R₁⁻¹ x2 b
        else 0) =
      (rFull RBlocks nSharp * omegaObs A C L nSharp) a (q, x2) * R₁⁻¹ x2 b := by
    intro x2
    rw [Finset.sum_eq_single q]
    · simp
    · intro x1 _ hx1; simp [hx1]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ q))
  rw [Finset.sum_comm, Finset.sum_congr rfl fun x2 _ => hcol x2]
  rw [sMatBlock_def, Matrix.mul_apply]
  congr 1
  ext x2
  congr 1
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Fin nSharp) (α₂ := Fin m), Matrix.sub_apply]
  have hsplit :
      (∑ p1 : Fin nSharp, ∑ p2 : Fin m,
        rFull RBlocks nSharp a (p1, p2) * omegaObs A C L nSharp (p1, p2) (q, x2)) =
      (∑ p2 : Fin m, rFull RBlocks nSharp a (q, p2) * omegaObs A C L nSharp (q, p2) (q, x2)) +
        ∑ p1 ∈ Finset.univ.filter (fun p1 : Fin nSharp => q < p1),
          ∑ p2 : Fin m,
            rFull RBlocks nSharp a (p1, p2) * omegaObs A C L nSharp (p1, p2) (q, x2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
    congr 1
    have herase : Finset.univ.erase q = Finset.univ.filter (fun p1 : Fin nSharp => p1 ≠ q) := by
      ext p1
      simp
    rw [herase, Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p1 _
    by_cases hpq : p1 = q
    · subst hpq
      simp
    · by_cases hgt : q < p1
      · simp [hpq, hgt]
      · have hlt : p1 < q := lt_of_le_of_ne (not_lt.mp hgt) hpq
        simp only [hpq, hgt, ↓reduceIte, ne_eq, not_false_eq_true]
        apply Finset.sum_eq_zero
        intro p2 _
        rw [omegaObs_apply_of_lt A C L nSharp (p := (p1, p2)) (q := (q, x2)) hlt, mul_zero]
  rw [hsplit, sub_eq_add_neg]
  congr 1
  · rw [Finset.sum_eq_single x2]
    · simp
    · intro p2 _ hp2; simp [hp2]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ x2))
  · rw [Matrix.sum_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun (p1 : Fin nSharp) (_ : p1 ∈ Finset.univ.filter (fun p1 : Fin nSharp => q < p1)) =>
        p1.1 - q.1)
      ?_ ?_ ?_ ?_
    · intro p1 hp1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hp1
      simp only [Finset.mem_Icc]
      have hq2 := p1.2
      omega
    · intro p1 hp1 p1' hp1' heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hp1 hp1'
      ext
      omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have hlt : q.1 + k < nSharp := by omega
      refine ⟨⟨q.1 + k, hlt⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        omega
      · simp
    · intro p1 hp1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1
      have hsub : nSharp - p1.1 = (nSharp - q.1) - (p1.1 - q.1) := by
        have hp1_lt : p1.1 < nSharp := p1.2
        have hq_lt : q.1 < p1.1 := hp1
        omega
      simp_rw [omegaObs_apply_of_gt A C L nSharp (p := (p1, _)) (q := (q, x2)) hp1, mul_neg,
        Finset.sum_neg_distrib, rFull_apply, hsub]
      rw [← Matrix.mul_apply]
      simp only [Matrix.mul_assoc]

theorem sMatFull_last_block {n m : ℕ} {K : Type*} [CommRing K]
    {RBlocks : ℕ → Matrix (Fin m) (Fin m) K} {R₁ : Matrix (Fin m) (Fin m) K}
    (hR₁ : RBlocks 1 = R₁) (hinv : IsUnit R₁.det)
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin n) (Fin m) K) {nSharp : ℕ} (hn : 0 < nSharp) (a b : Fin m) :
    sMatFull RBlocks R₁ A C L nSharp a (⟨nSharp - 1, Nat.sub_lt hn Nat.zero_lt_one⟩, b) =
      (1 : Matrix (Fin m) (Fin m) K) a b := by
  rw [sMatFull_block]
  have hsub : nSharp - (nSharp - 1) = 1 := by omega
  rw [hsub, sMatBlock_one hR₁ hinv]

/-! ### 3. Recursive Auxiliary Matrix Blocks `H_i` and Nonsingularity of Stacked `H` -/

/-- Auxiliary well-founded recursion helper for `hBlock`. -/
def hBlockAux {k m : ℕ} {K : Type*} [Ring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m)
    (S : ℕ → Matrix (Fin m) (Fin m) K)
    (F : (i : Fin k) → Matrix (Fin (ψ i)) (Fin m) K) :
    (i : ℕ) → (hi : i < k) → Matrix (Fin (ψ ⟨i, hi⟩)) (Fin m) K
  | 0, hi => F ⟨0, hi⟩
  | i + 1, hi =>
    F ⟨i + 1, hi⟩ -
      ∑ j ∈ Finset.Icc 2 (i + 2),
        if hj : 2 ≤ j ∧ i + 2 - j < k then
          (phiSingleExtract K ψ hψ ⟨i + 1, hi⟩ * S j *
            psiExtract K ψ hψ ⟨i + 2 - j, hj.2⟩) *
            hBlockAux ψ hψ S F (i + 2 - j) hj.2
        else 0
termination_by i => i
decreasing_by
  simp_wf
  omega

/-- Recursive auxiliary matrix blocks `H_i = F_i - ∑_{j=2}^i S_j|_i^{i+1-j} H_{i+1-j}`,
indexed by `i : Fin k` (corresponding to `1 .. n_i^*`). -/
def hBlock {k m : ℕ} {K : Type*} [Ring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m)
    (S : ℕ → Matrix (Fin m) (Fin m) K)
    (F : (i : Fin k) → Matrix (Fin (ψ i)) (Fin m) K)
    (i : Fin k) :
    Matrix (Fin (ψ i)) (Fin m) K :=
  hBlockAux ψ hψ S F i.1 i.2

theorem hBlock_def {k m : ℕ} {K : Type*} [Ring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m)
    (S : ℕ → Matrix (Fin m) (Fin m) K)
    (F : (i : Fin k) → Matrix (Fin (ψ i)) (Fin m) K)
    (i : Fin k) :
    hBlock ψ hψ S F i = hBlockAux ψ hψ S F i.1 i.2 :=
  rfl

theorem hBlock_zero {k m : ℕ} {K : Type*} [Ring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m)
    (S : ℕ → Matrix (Fin m) (Fin m) K)
    (F : (i : Fin k) → Matrix (Fin (ψ i)) (Fin m) K)
    (h0 : 0 < k) :
    hBlock ψ hψ S F ⟨0, h0⟩ = F ⟨0, h0⟩ := by
  simp [hBlock_def, hBlockAux]

theorem hBlock_eq {k m : ℕ} {K : Type*} [Ring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m)
    (S : ℕ → Matrix (Fin m) (Fin m) K)
    (F : (i : Fin k) → Matrix (Fin (ψ i)) (Fin m) K)
    (i : Fin k) :
    hBlock ψ hψ S F i =
      F i -
        ∑ j ∈ Finset.Icc 2 (i.1 + 1),
          if hj : i.1 + 1 - j < k then
            (phiSingleExtract K ψ hψ i * S j * psiExtract K ψ hψ ⟨i.1 + 1 - j, hj⟩) *
              hBlock ψ hψ S F ⟨i.1 + 1 - j, hj⟩
          else 0 := by
  rcases i with ⟨_ | i', hi⟩
  · simp [hBlock_zero]
  · simp only [hBlock_def, hBlockAux]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_Icc] at hj
    by_cases hlt : i' + 1 + 1 - j < k
    · have hj2 : 2 ≤ j ∧ i' + 2 - j < k := ⟨hj.1, by omega⟩
      simp [hj2]
    · simp [hlt]

/-- Equivalent index-reversed recurrence `H_i = F_i - ∑_{r < i} S_{i + 1 - r}|_i^r H_r`. -/
theorem hBlock_eq_version2 {k m : ℕ} {K : Type*} [Ring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m)
    (S : ℕ → Matrix (Fin m) (Fin m) K)
    (F : (i : Fin k) → Matrix (Fin (ψ i)) (Fin m) K)
    (i : Fin k) :
    hBlock ψ hψ S F i =
      F i -
        ∑ r ∈ Finset.univ.filter (fun r : Fin k => r < i),
          (phiSingleExtract K ψ hψ i * S (i.1 + 1 - r.1) * psiExtract K ψ hψ r) *
            hBlock ψ hψ S F r := by
  rw [hBlock_eq]
  congr 1
  refine Finset.sum_bij
    (fun (j : ℕ) (hj : j ∈ Finset.Icc 2 (i.1 + 1)) =>
      (⟨i.1 + 1 - j, by
        simp only [Finset.mem_Icc] at hj
        have hi := i.2
        omega⟩ : Fin k))
    ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    simp only [Finset.mem_Icc] at hj₁ hj₂
    have hval := congrArg Fin.val heq
    dsimp at hval
    omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hr
    refine ⟨i.1 + 1 - r.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    ext
    dsimp
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    have hj_lt : i.1 + 1 - j < k := by
      have hi := i.2
      omega
    split_ifs
    have hj_eq : i.1 + 1 - (i.1 + 1 - j) = j := by omega
    rw [hj_eq]

/-- Vertical stacking `[B_0; ...; B_{k-1}] ∈ K^{m × m}` of block rows `B_r ∈ K^{ψ_r × m}`. -/
def stackBlocks {k m : ℕ} {K : Type*} [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m)
    (B : (r : Fin k) → Matrix (Fin (ψ r)) (Fin m) K) :
    Matrix (Fin m) (Fin m) K :=
  ∑ r : Fin k, psiExtract K ψ hψ r * B r

theorem stackBlocks_def {k m : ℕ} {K : Type*} [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m)
    (B : (r : Fin k) → Matrix (Fin (ψ r)) (Fin m) K) :
    stackBlocks ψ hψ B = ∑ r : Fin k, psiExtract K ψ hψ r * B r :=
  rfl

@[simp]
theorem phiSingleExtract_mul_stackBlocks {k m : ℕ} {K : Type*} [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m)
    (B : (r : Fin k) → Matrix (Fin (ψ r)) (Fin m) K) (p : Fin k) :
    phiSingleExtract K ψ hψ p * stackBlocks ψ hψ B = B p := by
  rw [stackBlocks_def, Matrix.mul_sum, Finset.sum_eq_single p]
  · rw [← Matrix.mul_assoc, phiSingleExtract_mul_psiExtract_self, Matrix.one_mul]
  · intro r _ hr
    rw [← Matrix.mul_assoc, phiSingleExtract_mul_psiExtract_of_ne K ψ hψ hr.symm, Matrix.zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ p))

theorem stackBlocks_eq_iff {k m : ℕ} {K : Type*} [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m)
    (B₁ B₂ : (r : Fin k) → Matrix (Fin (ψ r)) (Fin m) K) :
    stackBlocks ψ hψ B₁ = stackBlocks ψ hψ B₂ ↔ ∀ p : Fin k, B₁ p = B₂ p := by
  constructor
  · intro h p
    rw [← phiSingleExtract_mul_stackBlocks ψ hψ B₁ p, h, phiSingleExtract_mul_stackBlocks]
  · intro h
    simp only [stackBlocks_def, h]

/-- Unit lower-triangular transition matrix `M` satisfying
`M * [H_1; ...; H_k] = [F_1; ...; F_k]`. -/
def hTransitionInv {k m : ℕ} {K : Type*} [Ring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m)
    (S : ℕ → Matrix (Fin m) (Fin m) K) :
    Matrix (Fin m) (Fin m) K :=
  1 + ∑ i : Fin k, ∑ r ∈ Finset.univ.filter (fun r : Fin k => r < i),
    psiExtract K ψ hψ i *
      (phiSingleExtract K ψ hψ i * S (i.1 + 1 - r.1) * psiExtract K ψ hψ r) *
      phiSingleExtract K ψ hψ r

theorem hTransitionInv_entry_eq_zero_of_le {k m : ℕ} {K : Type*} [Ring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m)
    (S : ℕ → Matrix (Fin m) (Fin m) K) {a b : Fin m} (hab : a ≤ b) :
    (hTransitionInv ψ hψ S - 1) a b = 0 := by
  simp only [hTransitionInv, add_sub_cancel_left, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro r hr
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hr
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro v _
  rw [Matrix.mul_apply, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro u _
  simp only [psiExtract_apply, phiSingleExtract_apply]
  split_ifs with ha hb
  · have hmono : psiPrefixSum ψ (r.1 + 1) ≤ psiPrefixSum ψ i.1 :=
      psiPrefixSum_mono ψ (by omega)
    rw [psiPrefixSum_succ] at hmono
    have hv := v.2
    have hab' : a.1 ≤ b.1 := hab
    omega
  · simp
  · simp
  · simp

theorem hTransitionInv_isLowerTriangular {k m : ℕ} {K : Type*} [Ring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m)
    (S : ℕ → Matrix (Fin m) (Fin m) K) :
    (hTransitionInv ψ hψ S).IsLowerTriangular := by
  intro a b hab
  have hab' : a < b := hab
  have h0 := hTransitionInv_entry_eq_zero_of_le ψ hψ S (le_of_lt hab')
  rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_lt hab'), sub_zero] at h0
  exact h0

theorem hTransitionInv_diag {k m : ℕ} {K : Type*} [Ring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m)
    (S : ℕ → Matrix (Fin m) (Fin m) K) (a : Fin m) :
    hTransitionInv ψ hψ S a a = 1 := by
  have h0 := hTransitionInv_entry_eq_zero_of_le ψ hψ S (le_refl a)
  rw [Matrix.sub_apply, Matrix.one_apply_eq, sub_eq_zero] at h0
  exact h0

theorem hTransitionInv_det {k m : ℕ} {K : Type*} [CommRing K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m)
    (S : ℕ → Matrix (Fin m) (Fin m) K) :
    (hTransitionInv ψ hψ S).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (hTransitionInv_isLowerTriangular ψ hψ S)]
  apply Finset.prod_eq_one
  intro a _
  exact hTransitionInv_diag ψ hψ S a

theorem isUnit_hTransitionInv_det {k m : ℕ} {K : Type*} [CommRing K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m)
    (S : ℕ → Matrix (Fin m) (Fin m) K) :
    IsUnit (hTransitionInv ψ hψ S).det := by
  rw [hTransitionInv_det]
  exact isUnit_one

theorem hTransitionInv_mul_stackBlocks {k m : ℕ} {K : Type*} [Ring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m)
    (S : ℕ → Matrix (Fin m) (Fin m) K)
    (F : (i : Fin k) → Matrix (Fin (ψ i)) (Fin m) K) :
    hTransitionInv ψ hψ S * stackBlocks ψ hψ (hBlock ψ hψ S F) = stackBlocks ψ hψ F := by
  have hrow : ∀ p : Fin k,
      phiSingleExtract K ψ hψ p *
        (hTransitionInv ψ hψ S * stackBlocks ψ hψ (hBlock ψ hψ S F)) = F p := by
    intro p
    rw [← Matrix.mul_assoc, hTransitionInv, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      phiSingleExtract_mul_stackBlocks, Matrix.mul_sum, Matrix.sum_mul]
    have hterm :
        (∑ i : Fin k,
          (phiSingleExtract K ψ hψ p *
            ∑ r ∈ Finset.univ.filter (fun r : Fin k => r < i),
              psiExtract K ψ hψ i *
                (phiSingleExtract K ψ hψ i * S (i.1 + 1 - r.1) * psiExtract K ψ hψ r) *
                phiSingleExtract K ψ hψ r) *
            stackBlocks ψ hψ (hBlock ψ hψ S F)) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin k => r < p),
          (phiSingleExtract K ψ hψ p * S (p.1 + 1 - r.1) * psiExtract K ψ hψ r) *
            hBlock ψ hψ S F r := by
      rw [Finset.sum_eq_single p]
      · simp only [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          phiSingleExtract_mul_psiExtract_self, Matrix.one_mul, Matrix.mul_assoc,
          phiSingleExtract_mul_stackBlocks]
      · intro i _ hip
        simp only [Matrix.mul_sum, Matrix.sum_mul]
        apply Finset.sum_eq_zero
        intro r _
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          phiSingleExtract_mul_psiExtract_of_ne K ψ hψ hip.symm, Matrix.zero_mul,
          Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ p))
    rw [hterm, hBlock_eq_version2]
    exact sub_add_cancel _ _
  calc
    hTransitionInv ψ hψ S * stackBlocks ψ hψ (hBlock ψ hψ S F)
        = (1 : Matrix (Fin m) (Fin m) K) *
            (hTransitionInv ψ hψ S * stackBlocks ψ hψ (hBlock ψ hψ S F)) := by
          rw [Matrix.one_mul]
    _ = (∑ p : Fin k, psiExtract K ψ hψ p * phiSingleExtract K ψ hψ p) *
          (hTransitionInv ψ hψ S * stackBlocks ψ hψ (hBlock ψ hψ S F)) := by
          rw [sum_psiExtract_mul_phiSingleExtract]
    _ = ∑ p : Fin k, psiExtract K ψ hψ p *
          (phiSingleExtract K ψ hψ p *
            (hTransitionInv ψ hψ S * stackBlocks ψ hψ (hBlock ψ hψ S F))) := by
          simp only [Matrix.sum_mul, Matrix.mul_assoc]
    _ = stackBlocks ψ hψ F := by
          simp only [stackBlocks_def]
          refine Finset.sum_congr rfl fun p _ => ?_
          have hrowp := hrow p
          simp only [stackBlocks_def] at hrowp
          rw [hrowp]

/-- Equivalence of nonsingularity between `[H_1; ...; H_k]` and `[F_1; ...; F_k]`. -/
theorem det_stackBlocks_hBlock {k m : ℕ} {K : Type*} [CommRing K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m)
    (S : ℕ → Matrix (Fin m) (Fin m) K)
    (F : (i : Fin k) → Matrix (Fin (ψ i)) (Fin m) K) :
    (stackBlocks ψ hψ (hBlock ψ hψ S F)).det = (stackBlocks ψ hψ F).det := by
  have hmul := congrArg Matrix.det (hTransitionInv_mul_stackBlocks ψ hψ S F)
  rw [Matrix.det_mul, hTransitionInv_det, one_mul] at hmul
  exact hmul

theorem isUnit_det_stackBlocks_hBlock_iff {k m : ℕ} {K : Type*} [CommRing K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m)
    (S : ℕ → Matrix (Fin m) (Fin m) K)
    (F : (i : Fin k) → Matrix (Fin (ψ i)) (Fin m) K) :
    IsUnit (stackBlocks ψ hψ (hBlock ψ hψ S F)).det ↔ IsUnit (stackBlocks ψ hψ F).det := by
  rw [det_stackBlocks_hBlock]

theorem isUnit_stackBlocks_hBlock_iff {k m : ℕ} {K : Type*} [CommRing K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m)
    (S : ℕ → Matrix (Fin m) (Fin m) K)
    (F : (i : Fin k) → Matrix (Fin (ψ i)) (Fin m) K) :
    IsUnit (stackBlocks ψ hψ (hBlock ψ hψ S F)) ↔ IsUnit (stackBlocks ψ hψ F) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, det_stackBlocks_hBlock]

/-! ### 4. Output-Injection Power Expansion of `(A + L C)^i` and `C A^i B` -/

/-- Power expansion `(A + L C)^i = A^i + ∑_{j=0}^{i-1} A^{i-1-j} L C (A + L C)^j`. -/
theorem add_mul_pow_eq {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin n) (Fin m) K) (i : ℕ) :
    (A + L * C) ^ i =
      A ^ i + ∑ j ∈ Finset.range i, A ^ (i - 1 - j) * L * C * (A + L * C) ^ j := by
  induction i with
  | zero =>
    simp
  | succ i ih =>
    conv_lhs =>
      rw [pow_succ', add_mul]
      arg 1
      rw [ih]
    rw [mul_add, Finset.mul_sum, Finset.sum_range_succ, Nat.add_sub_cancel]
    have hpow : A * A ^ i = A ^ (i + 1) := (pow_succ' A i).symm
    have hterm :
        (∑ j ∈ Finset.range i, A * (A ^ (i - 1 - j) * L * C * (A + L * C) ^ j)) =
          ∑ j ∈ Finset.range i, A ^ (i - j) * L * C * (A + L * C) ^ j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hidx : i - 1 - j + 1 = i - j := by omega
      calc
        A * (A ^ (i - 1 - j) * L * C * (A + L * C) ^ j)
            = (A * A ^ (i - 1 - j)) * L * C * (A + L * C) ^ j := by
              simp only [Matrix.mul_assoc]
        _ = A ^ (i - 1 - j + 1) * L * C * (A + L * C) ^ j := by
              rw [← pow_succ']
        _ = A ^ (i - j) * L * C * (A + L * C) ^ j := by
              rw [hidx]
    rw [hpow, hterm, Nat.sub_self, pow_zero, Matrix.one_mul, add_assoc]

/-- Output-injection Markov power expansion identity:
`C A^i B = C (A + L C)^i B + ∑_{j=0}^{i-1} (- C A^{i-1-j} L) C (A + L C)^j B`. -/
theorem mul_pow_mul_eq_add_mul_pow {n m p : ℕ} {K : Type*} [Ring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin p) K)
    (C : Matrix (Fin m) (Fin n) K) (L : Matrix (Fin n) (Fin m) K) (i : ℕ) :
    C * A ^ i * B =
      C * (A + L * C) ^ i * B +
        ∑ j ∈ Finset.range i, (- C * A ^ (i - 1 - j) * L) * C * (A + L * C) ^ j * B := by
  have hexp :
      C * (A + L * C) ^ i * B =
        C * A ^ i * B +
          ∑ j ∈ Finset.range i, C * A ^ (i - 1 - j) * L * C * (A + L * C) ^ j * B := by
    calc
      C * (A + L * C) ^ i * B
          = C * (A ^ i + ∑ j ∈ Finset.range i, A ^ (i - 1 - j) * L * C * (A + L * C) ^ j) * B := by
            rw [add_mul_pow_eq]
      _ = C * A ^ i * B +
            ∑ j ∈ Finset.range i, C * A ^ (i - 1 - j) * L * C * (A + L * C) ^ j * B := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul,
              Matrix.mul_assoc]
  rw [hexp, add_assoc, ← Finset.sum_add_distrib]
  have hzero :
      (∑ j ∈ Finset.range i,
        (C * A ^ (i - 1 - j) * L * C * (A + L * C) ^ j * B +
          (- C * A ^ (i - 1 - j) * L) * C * (A + L * C) ^ j * B)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    simp
  rw [hzero, add_zero]

/-! ### 5. Block Skew-Lower Hankel Output-Injection Factorization -/

/-- Block skew-lower Hankel factorization under output injection:
`Q_i^{[i]}(A, B, C) = Ω_o^{[i]}(L) Q_i^{[i]}(A + L C, B, C)` for every order `i`. -/
theorem skewLowerBlockHankel_markov_eq {n m : ℕ} {K : Type*} [Ring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (L : Matrix (Fin n) (Fin m) K) (i : ℕ) :
    Matrix.skewLowerBlockHankel (fun k => C * A ^ k * B) i =
      omegaObs A C L i *
        Matrix.skewLowerBlockHankel (fun k => C * (A + L * C) ^ k * B) i := by
  ext ⟨p, a⟩ ⟨q, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hsplit :
      (∑ r : Fin i, ∑ c : Fin m,
        omegaObs A C L i (p, a) (r, c) *
          Matrix.skewLowerBlockHankel (fun k => C * (A + L * C) ^ k * B) i (r, c) (q, b)) =
      (∑ c : Fin m,
        omegaObs A C L i (p, a) (p, c) *
          Matrix.skewLowerBlockHankel (fun k => C * (A + L * C) ^ k * B) i (p, c) (q, b)) +
        ∑ r ∈ Finset.univ.filter (fun r : Fin i => r < p), ∑ c : Fin m,
          omegaObs A C L i (p, a) (r, c) *
            Matrix.skewLowerBlockHankel (fun k => C * (A + L * C) ^ k * B) i (r, c) (q, b) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    congr 1
    have herase : Finset.univ.erase p = Finset.univ.filter (fun r : Fin i => r ≠ p) := by
      ext r
      simp
    rw [herase, Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hrp : r = p
    · subst hrp
      simp
    · by_cases hlt : r < p
      · simp [hrp, hlt]
      · have hgt : p < r := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hrp)
        simp only [hrp, hlt, ↓reduceIte, ne_eq, not_false_eq_true]
        apply Finset.sum_eq_zero
        intro c _
        rw [omegaObs_apply_of_lt A C L i (p := (p, a)) (q := (r, c)) hgt, zero_mul]
  rw [hsplit]
  have hdiag :
      (∑ c : Fin m,
        omegaObs A C L i (p, a) (p, c) *
          Matrix.skewLowerBlockHankel (fun k => C * (A + L * C) ^ k * B) i (p, c) (q, b)) =
      Matrix.skewLowerBlockHankel (fun k => C * (A + L * C) ^ k * B) i (p, a) (q, b) := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hca
      simp [hca.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ a))
  rw [hdiag]
  by_cases hlt : p.1 + q.1 < i - 1
  · simp only [Matrix.skewLowerBlockHankel_apply, hlt, ↓reduceIte, zero_add]
    symm
    apply Finset.sum_eq_zero
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hr
    apply Finset.sum_eq_zero
    intro c _
    have hlt' : r.1 + q.1 < i - 1 := by omega
    simp [hlt']
  · simp only [Matrix.skewLowerBlockHankel_apply, hlt, ↓reduceIte]
    by_cases heq_anti : p.1 + q.1 = i - 1
    · have hzero_idx : p.1 + q.1 + 1 - i = 0 := by omega
      rw [hzero_idx, pow_zero, pow_zero]
      have hsub_zero :
          (∑ r ∈ Finset.univ.filter (fun r : Fin i => r < p), ∑ c : Fin m,
            omegaObs A C L i (p, a) (r, c) *
              (if r.1 + q.1 < i - 1 then 0
               else (C * (A + L * C) ^ (r.1 + q.1 + 1 - i) * B) c b)) = 0 := by
        apply Finset.sum_eq_zero
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hr
        apply Finset.sum_eq_zero
        intro c _
        have hlt' : r.1 + q.1 < i - 1 := by omega
        simp [hlt']
      rw [hsub_zero, add_zero]
    · set N : ℕ := p.1 + q.1 + 1 - i
      have hsum_eq :
          (∑ r ∈ Finset.univ.filter (fun r : Fin i => r < p), ∑ c : Fin m,
            omegaObs A C L i (p, a) (r, c) *
              (if r.1 + q.1 < i - 1 then 0
               else (C * (A + L * C) ^ (r.1 + q.1 + 1 - i) * B) c b)) =
          ∑ j ∈ Finset.range N,
            ((- C * A ^ (N - 1 - j) * L) * C * (A + L * C) ^ j * B) a b := by
        have hfilter_eq :
            (∑ r ∈ Finset.univ.filter (fun r : Fin i => r < p), ∑ c : Fin m,
              omegaObs A C L i (p, a) (r, c) *
                (if r.1 + q.1 < i - 1 then 0
                 else (C * (A + L * C) ^ (r.1 + q.1 + 1 - i) * B) c b)) =
            ∑ r ∈ Finset.univ.filter (fun r : Fin i => r.1 < p.1 ∧ i - 1 ≤ r.1 + q.1),
              ∑ c : Fin m,
                (- C * A ^ (p.1 - r.1 - 1) * L) a c *
                  (C * (A + L * C) ^ (r.1 + q.1 + 1 - i) * B) c b := by
          rw [Finset.sum_filter, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro r _
          by_cases hrp : r < p
          · have hrp' : r.1 < p.1 := hrp
            have hne : p ≠ r := ne_of_gt hrp
            by_cases hge : i - 1 ≤ r.1 + q.1
            · have hnotlt : ¬ r.1 + q.1 < i - 1 := not_lt.mpr hge
              simp [hrp, hrp', hne, hge, hnotlt, neg_mul]
            · have hlt' : r.1 + q.1 < i - 1 := lt_of_not_ge hge
              simp [hrp, hrp', hge, hlt']
          · have hrp' : ¬ r.1 < p.1 := hrp
            simp [hrp, hrp']
        rw [hfilter_eq]
        refine Finset.sum_bij
          (fun (r : Fin i)
            (_ : r ∈ Finset.univ.filter (fun r : Fin i => r.1 < p.1 ∧ i - 1 ≤ r.1 + q.1)) =>
            r.1 + q.1 + 1 - i)
          ?_ ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          simp only [Finset.mem_range]
          omega
        · intro r₁ hr₁ r₂ hr₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
          ext
          omega
        · intro j hj
          simp only [Finset.mem_range] at hj
          have hq_lt : q.1 < i := q.2
          have hp_lt : p.1 < i := p.2
          refine ⟨⟨j + i - 1 - q.1, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          · dsimp
            omega
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          have hidx : N - 1 - (r.1 + q.1 + 1 - i) = p.1 - r.1 - 1 := by omega
          rw [hidx, ← Matrix.mul_apply]
          simp only [Matrix.mul_assoc]
      rw [hsum_eq, ← Matrix.sum_apply, ← Matrix.add_apply, ← mul_pow_mul_eq_add_mul_pow]

end

end Papers.arxiv_2609_20018
