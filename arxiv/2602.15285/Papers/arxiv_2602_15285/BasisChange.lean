module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill Khoruzhii, Patrick Gelß, Sebastian
   Pokutta, "Tensor Decomposition for Non-Clifford Gate Minimization", arXiv:2602.15285,
   https://arxiv.org/abs/2602.15285. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15285.SubspaceSymmetry
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Basis Change Optimization, `GL(n, 2)`, Algebraic Thickness, and Separation Example

Formalization of Sec. 4 of *Tensor Decomposition for Non-Clifford Gate Minimization*
(`arXiv:2602.15285`).

## Main definitions

* `Papers.arxiv_2602_15285.actGL`: action of a binary basis change `E ∈ Mat_{n × n}(𝔽₂)`
  on an order-3 tensor.
* `Papers.arxiv_2602_15285.monomialCount`, `Papers.arxiv_2602_15285.algebraicThickness`:
  number of strictly cubic monomials `|f₃|` and algebraic thickness over `GL(n, 2)`.
* `Papers.arxiv_2602_15285.pfaff4`: the 4-index Pfaffian obstruction for rank-2
  alternating matrices over `𝔽₂`.
* `Papers.arxiv_2602_15285.separationExample`: the minimal 6-variable cubic polynomial
  `x₁ x₃ x₅ + x₁ x₃ x₆ + x₁ x₄ x₆ + x₂ x₃ x₆ + x₂ x₄ x₅` (`main.tex` §4).

## Main results

* `Papers.arxiv_2602_15285.gl_zmod2_generated_by_transvections`: every `E ∈ GL(n, 2)` is a
  product of elementary CNOT transvections `x_i ← x_i ⊕ x_j` (`main.tex` §4).
* `Papers.arxiv_2602_15285.card_gl_zmod2`, `Papers.arxiv_2602_15285.card_gl_zmod2_eight_gt`,
  `Papers.arxiv_2602_15285.card_elementary_substitutions`: exact cardinality
  `|GL(n, 2)| = ∏_{k=0}^{n-1} (2^n - 2^k)`, `|GL(8, 2)| > 10^{12}`, and `n(n - 1)` elementary
  steps (`main.tex` §4).
* `Papers.arxiv_2602_15285.cpRank_le_algebraicThickness`: CP rank is bounded above by
  algebraic thickness (`main.tex` §4).
* `Papers.arxiv_2602_15285.separationExample_cpRank_eq_three`,
  `Papers.arxiv_2602_15285.separationExample_algebraicThickness_eq_five`,
  `Papers.arxiv_2602_15285.cpRank_lt_algebraicThickness_separationExample`: strict gap
  `r_cp = 3 < 5 = algebraicThickness` (`main.tex` §4).
-/

public section

namespace Papers.arxiv_2602_15285

open Cslib Matrix Module

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hlt := ZMod.val_lt x
  have hval : x.val = 0 ∨ x.val = 1 := by omega
  rcases hval with h | h
  · left; rw [← ZMod.natCast_zmod_val x, h]; rfl
  · right; rw [← ZMod.natCast_zmod_val x, h]; rfl

/-! ### `GL(n, 2)` Generation by Elementary CNOTs and Group Order (`main.tex` §4) -/

/-- Every invertible binary matrix `E ∈ GL(n, 2)` is a product of elementary CNOT transvections
`x_i ← x_i ⊕ x_j` (`i ≠ j`) (`main.tex` §4). -/
theorem gl_zmod2_generated_by_transvections {n : ℕ}
    (E : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
    ∃ L : List (Matrix.TransvectionStruct (Fin n) (ZMod 2)),
      E.val = (L.map Matrix.TransvectionStruct.toMatrix).prod := by
  obtain ⟨L, L', D, hE⟩ :=
    Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec E.val
  have hdetE : E.val.det ≠ 0 := (Matrix.isUnit_det_of_invertible E.val).ne_zero
  have hdetD : (Matrix.diagonal D).det ≠ 0 := by
    rw [hE, Matrix.det_mul, Matrix.det_mul,
      Matrix.TransvectionStruct.det_toMatrix_prod,
      Matrix.TransvectionStruct.det_toMatrix_prod, one_mul, mul_one] at hdetE
    exact hdetE
  have hD1 : D = fun _ ↦ 1 := by
    rw [Matrix.det_diagonal] at hdetD
    funext i
    have hi : D i ≠ 0 := fun h0 ↦ hdetD (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    generalize hd : D i = d at hi ⊢
    fin_cases d
    · exact absurd rfl hi
    · rfl
  refine ⟨L ++ L', ?_⟩
  rw [hE, hD1, Matrix.diagonal_one, Matrix.mul_one, List.map_append, List.prod_append]

/-- Exact order of `GL(n, 2)`: `|GL(n, 2)| = ∏_{k=0}^{n-1} (2^n - 2^k)` (`main.tex` §4). -/
theorem card_gl_zmod2 (n : ℕ) :
    Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) =
      ∏ k : Fin n, (2 ^ n - 2 ^ k.val) := by
  simpa [ZMod.card] using (Matrix.card_GL_field (n := n) (𝔽 := ZMod 2))

/-- For `n = 8`, `|GL(8, 2)| > 10^{12}` (`main.tex` §4). -/
theorem card_gl_zmod2_eight_gt :
    10 ^ 12 < Nat.card (Matrix.GeneralLinearGroup (Fin 8) (ZMod 2)) := by
  rw [card_gl_zmod2]
  decide

/-- Each greedy BCO step considers `n (n - 1)` elementary substitutions `x_i ← x_i ⊕ x_j`
(`i ≠ j`) (`main.tex` §4). -/
theorem card_elementary_substitutions (n : ℕ) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).card = n * (n - 1) := by
  have hsplit : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).card +
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2).card =
      Fintype.card (Fin n × Fin n) := by
    have hdisj : Disjoint (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2)
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2) := by
      rw [Finset.disjoint_filter]
      intro _ _ h1 h2; exact h1 h2
    have hunion : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2) ∪
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2) = Finset.univ := by
      ext ⟨a, b⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (em (a = b)).symm
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hdiag : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2).card = n := by
    have hbi : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2) =
        Finset.univ.image fun i : Fin n ↦ (i, i) := by
      ext ⟨a, b⟩
      simp [eq_comm]
    rw [hbi, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_univ,
      Fintype.card_fin]
  have htot : Fintype.card (Fin n × Fin n) = n * n := by simp
  rw [hdiag, htot] at hsplit
  cases n with
  | zero => simp at hsplit ⊢
  | succ m =>
    have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    simp only [Nat.add_sub_cancel]
    omega

/-! ### Basis Change Action and Algebraic Thickness (`main.tex` §4) -/

/-- Action of a linear basis change `E ∈ Mat_{n × n}(𝔽₂)` on a 3-tensor `S`:
`(E · S)_{abc} = ∑_{i,j,k} E_{ia} E_{jb} E_{kc} S_{ijk}`. -/
def actGL {n : ℕ} (E : Matrix (Fin n) (Fin n) (ZMod 2))
    (S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) :
    Tensor (ZMod 2) (Fin n) (Fin n) (Fin n) :=
  fun a b c ↦ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, E i a * E j b * E k c * S i j k

theorem actGL_apply {n : ℕ} (E : Matrix (Fin n) (Fin n) (ZMod 2))
    (S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) (a b c : Fin n) :
    actGL E S a b c = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, E i a * E j b * E k c * S i j k := by
  rfl

private lemma sum_symm_zero_diag_zmod2 {n : ℕ} (f : Fin n → Fin n → ZMod 2)
    (hsym : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    ∑ i : Fin n, ∑ j : Fin n, f i j = 0 := by
  have hsplit : ∀ i j : Fin n,
      f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, not_lt.mpr (le_of_lt hij)]
    · simp [hdiag i]
    · simp [hji, not_lt.mpr (le_of_lt hji)]
  trans (∑ i : Fin n, ∑ j : Fin n,
      ((if i < j then f i j else 0) + (if j < i then f i j else 0)))
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j
  simp only [Finset.sum_add_distrib]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · exact hsym j i
    · rfl
  rw [hswap, zmod2_add_self]

theorem actGL_isAltTensor {n : ℕ} (E : Matrix (Fin n) (Fin n) (ZMod 2))
    {S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)} (hS : IsAltTensor S) :
    IsAltTensor (actGL E S) where
  swap12 a b c := by
    simp only [actGL_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hS.swap12 i j k]
    ring
  swap23 a b c := by
    simp only [actGL_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hS.swap23 i j k]
    ring
  diag12 a c := by
    simp only [actGL_apply]
    apply sum_symm_zero_diag_zmod2 (fun i j ↦ ∑ k : Fin n, E i a * E j a * E k c * S i j k)
    · intro i j
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hS.swap12 i j k]
      ring
    · intro i
      exact Finset.sum_eq_zero fun k _ ↦ by rw [hS.diag12 i k, mul_zero]

theorem actGL_one {n : ℕ} (S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) :
    actGL (1 : Matrix (Fin n) (Fin n) (ZMod 2)) S = S := by
  funext a b c
  rw [actGL_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro k _ hk; simp [hk]
      · intro hm; exact absurd (Finset.mem_univ c) hm
    · intro j _ hj; exact Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.one_apply, hj]
    · intro hm; exact absurd (Finset.mem_univ b) hm
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.one_apply, hi]
  · intro hm; exact absurd (Finset.mem_univ a) hm

theorem actGL_mul {n : ℕ} (E₁ E₂ : Matrix (Fin n) (Fin n) (ZMod 2))
    (S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) :
    actGL E₂ (actGL E₁ S) = actGL (E₁ * E₂) S := by
  funext a b c
  simp only [actGL_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  have h1 : ∀ p q r : Fin n,
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          E₂ p a * E₂ q b * E₂ r c * (E₁ i p * E₁ j q * E₁ k r * S i j k)) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          E₁ i p * E₂ p a * (E₁ j q * E₂ q b) * (E₁ k r * E₂ r c) * S i j k := fun p q r ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [h1]
  have swap_pqr : ∀ (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ZMod 2),
      (∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        f p q r i j k) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n,
        f p q r i j k := by
    intro f
    have pull1 : ∀ (g : Fin n → Fin n → Fin n → Fin n → ZMod 2),
        (∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, ∑ i : Fin n, g p q r i) =
        ∑ i : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, g p q r i := by
      intro g
      have h1' : ∀ p q, (∑ r, ∑ i, g p q r i) = ∑ i, ∑ r, g p q r i := fun _ _ ↦ Finset.sum_comm
      simp_rw [h1']
      have h2' : ∀ p, (∑ q, ∑ i, ∑ r, g p q r i) = ∑ i, ∑ q, ∑ r, g p q r i :=
        fun _ ↦ Finset.sum_comm
      simp_rw [h2']
      exact Finset.sum_comm
    rw [pull1 (fun p q r i ↦ ∑ j, ∑ k, f p q r i j k)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pull1 (fun p q r j ↦ ∑ k, f p q r i j k)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact pull1 (fun p q r k ↦ f p q r i j k)
  rw [swap_pqr]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  symm
  rw [Finset.sum_comm]
  have hsw : ∀ q : Fin n,
      (∑ r : Fin n, ∑ p : Fin n,
        E₁ i p * E₂ p a * (E₁ j q * E₂ q b) * (E₁ k r * E₂ r c) * S i j k) =
      ∑ p : Fin n, ∑ r : Fin n,
        E₁ i p * E₂ p a * (E₁ j q * E₂ q b) * (E₁ k r * E₂ r c) * S i j k :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hsw]
  exact Finset.sum_comm

theorem actGL_add {n : ℕ} (E : Matrix (Fin n) (Fin n) (ZMod 2))
    (S₁ S₂ : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) :
    actGL E (S₁ + S₂) = actGL E S₁ + actGL E S₂ := by
  funext a b c
  simp only [actGL_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem actGL_tripleWedge {n : ℕ} (E : Matrix (Fin n) (Fin n) (ZMod 2))
    (u v w : Fin n → ZMod 2) :
    actGL E (tripleWedge u v w) = tripleWedge (Eᵀ *ᵥ u) (Eᵀ *ᵥ v) (Eᵀ *ᵥ w) := by
  funext a b c
  rw [actGL_apply, tripleWedge_apply]
  have h1 : ∀ (x y z : Fin n → ZMod 2),
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, E i a * E j b * E k c * (x i * y j * z k)) =
        (Eᵀ *ᵥ x) a * (Eᵀ *ᵥ y) b * (Eᵀ *ᵥ z) c := by
    intro x y z
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    symm
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    have hinner : (∑ k : Fin n, (E i a * x i * ∑ j : Fin n, E j b * y j) * (E k c * z k)) =
        ∑ k : Fin n, ∑ j : Fin n, E i a * E j b * E k c * (x i * y j * z k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hinner]
    exact Finset.sum_comm
  have hterm : ∀ i j k : Fin n,
      E i a * E j b * E k c * tripleWedge u v w i j k =
        E i a * E j b * E k c * (u i * v j * w k) +
        E i a * E j b * E k c * (u i * v k * w j) +
        E i a * E j b * E k c * (u j * v k * w i) +
        E i a * E j b * E k c * (u j * v i * w k) +
        E i a * E j b * E k c * (u k * v i * w j) +
        E i a * E j b * E k c * (u k * v j * w i) := fun i j k ↦ by
    rw [tripleWedge_apply]; ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have p1 := h1 u v w
  have p2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, E i a * E j b * E k c * (u i * v k * w j)) =
      (Eᵀ *ᵥ u) a * (Eᵀ *ᵥ v) c * (Eᵀ *ᵥ w) b := by
    have := h1 u w v
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have p3 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, E i a * E j b * E k c * (u j * v k * w i)) =
      (Eᵀ *ᵥ u) b * (Eᵀ *ᵥ v) c * (Eᵀ *ᵥ w) a := by
    have := h1 w u v
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have p4 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, E i a * E j b * E k c * (u j * v i * w k)) =
      (Eᵀ *ᵥ u) b * (Eᵀ *ᵥ v) a * (Eᵀ *ᵥ w) c := by
    have := h1 v u w
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have p5 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, E i a * E j b * E k c * (u k * v i * w j)) =
      (Eᵀ *ᵥ u) c * (Eᵀ *ᵥ v) a * (Eᵀ *ᵥ w) b := by
    have := h1 v w u
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have p6 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, E i a * E j b * E k c * (u k * v j * w i)) =
      (Eᵀ *ᵥ u) c * (Eᵀ *ᵥ v) b * (Eᵀ *ᵥ w) a := by
    have := h1 w v u
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  rw [p1, p2, p3, p4, p5, p6]

/-- The set of strictly ordered triples `(i, j, k)` with `i < j < k` and `S i j k = 1`. -/
def cubicSupport {n : ℕ} (S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) :
    Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun t ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ S t.1 t.2.1 t.2.2 = 1

/-- Number of cubic monomials `|f₃|` of an alternating 3-tensor `S` (`main.tex` §4). -/
def monomialCount {n : ℕ} (S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) : ℕ :=
  (cubicSupport S).card

/-- Algebraic thickness of an alternating 3-tensor `S`: the minimum cubic monomial count
`|E · S|` over all invertible linear basis changes `E ∈ GL(n, 2)` (`main.tex` §4). -/
noncomputable def algebraicThickness {n : ℕ} (S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) : ℕ :=
  sInf { m : ℕ | ∃ E : Matrix.GeneralLinearGroup (Fin n) (ZMod 2),
    monomialCount (actGL E.val S) = m }

/-- Any alternating 3-tensor equals the sum of standard basis triple wedges over its
`cubicSupport`. -/
theorem altTensor_eq_sum_cubicSupport {n : ℕ}
    {S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)} (hS : IsAltTensor S) :
    S = ∑ t ∈ cubicSupport S,
      tripleWedge (Pi.single t.1 1) (Pi.single t.2.1 1) (Pi.single t.2.2 1) := by
  funext i j k
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
  have htw_single : ∀ (a b c : Fin n), a < b → b < c →
      tripleWedge (Pi.single a (1 : ZMod 2)) (Pi.single b 1) (Pi.single c 1) i j k =
        if ({i, j, k} : Finset (Fin n)) = {a, b, c} then 1 else 0 := by
    intro a b c hab hbc
    have hac : a < c := lt_trans hab hbc
    rw [tripleWedge_apply]
    simp only [Pi.single_apply]
    by_cases hset : ({i, j, k} : Finset (Fin n)) = {a, b, c}
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hset h]
      have hcard_abc : ({a, b, c} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [ne_of_lt hab, ne_of_lt hac]),
          Finset.card_insert_of_notMem (by simp [ne_of_lt hbc]), Finset.card_singleton]
      have hij : i ≠ j := by
        rintro rfl
        have hle : ({i, i, k} : Finset (Fin n)).card ≤ 2 := by
          have : ({i, i, k} : Finset (Fin n)) = {i, k} := by ext x; simp
          rw [this]; exact Finset.card_le_two
        rw [hset, hcard_abc] at hle; omega
      have hik : i ≠ k := by
        rintro rfl
        have hle : ({i, j, i} : Finset (Fin n)).card ≤ 2 := by
          have : ({i, j, i} : Finset (Fin n)) = {i, j} := by ext x; simp [or_comm]
          rw [this]; exact Finset.card_le_two
        rw [hset, hcard_abc] at hle; omega
      have hjk : j ≠ k := by
        rintro rfl
        have hle : ({i, j, j} : Finset (Fin n)).card ≤ 2 := by
          have : ({i, j, j} : Finset (Fin n)) = {i, j} := by ext x; simp
          rw [this]; exact Finset.card_le_two
        rw [hset, hcard_abc] at hle; omega
      have hi : i ∈ ({a, b, c} : Finset (Fin n)) := by rw [← hset]; simp
      have hj : j ∈ ({a, b, c} : Finset (Fin n)) := by rw [← hset]; simp
      have hk : k ∈ ({a, b, c} : Finset (Fin n)) := by rw [← hset]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj hk
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
        rcases hk with rfl | rfl | rfl
      all_goals try exact absurd rfl hij
      all_goals try exact absurd rfl hik
      all_goals try exact absurd rfl hjk
      all_goals
        simp [ne_of_lt hab, ne_of_lt hbc, ne_of_lt hac, ne_of_gt hab, ne_of_gt hbc, ne_of_gt hac]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hset]
      have hkill : ∀ x y z : Fin n, ({x, y, z} : Finset (Fin n)) = {i, j, k} →
          (if x = a then (1 : ZMod 2) else 0) * (if y = b then 1 else 0) *
            (if z = c then 1 else 0) = 0 := by
        intro x y z hxyz
        split_ifs with h1 h2 h3
        · exfalso
          apply hset
          rw [← hxyz, h1, h2, h3]
        all_goals simp
      have s1 := hkill i j k rfl
      have s2 := hkill i k j (by ext q; simp [or_comm])
      have s3 := hkill j k i (by ext q; simp [or_comm, or_left_comm])
      have s4 := hkill j i k (by ext q; simp [or_left_comm])
      have s5 := hkill k i j (by ext q; simp [or_comm, or_left_comm])
      have s6 := hkill k j i (by ext q; simp [or_comm, or_left_comm])
      rw [s1, s2, s3, s4, s5, s6]
      simp
  have hsum : (∑ t ∈ cubicSupport S,
      tripleWedge (Pi.single t.1 1) (Pi.single t.2.1 1) (Pi.single t.2.2 1) i j k) =
      ∑ t ∈ cubicSupport S, if ({i, j, k} : Finset (Fin n)) = {t.1, t.2.1, t.2.2} then 1 else 0 :=
    Finset.sum_congr rfl fun t ht ↦ by
      have ht' := (Finset.mem_filter.mp ht).2
      exact htw_single t.1 t.2.1 t.2.2 ht'.1 ht'.2.1
  rw [hsum]
  by_cases hij : i = j
  · subst hij
    rw [hS.diag12]
    symm
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have ht' := (Finset.mem_filter.mp ht).2
    have hne : ({i, i, k} : Finset (Fin n)) ≠ {t.1, t.2.1, t.2.2} := by
      intro h
      have hcard1 : ({i, i, k} : Finset (Fin n)).card ≤ 2 := by
        have : ({i, i, k} : Finset (Fin n)) = {i, k} := by ext x; simp
        rw [this]; exact Finset.card_le_two
      have hcard2 : ({t.1, t.2.1, t.2.2} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem
              (by simp [ne_of_lt ht'.1, ne_of_lt (lt_trans ht'.1 ht'.2.1)]),
          Finset.card_insert_of_notMem (by simp [ne_of_lt ht'.2.1]), Finset.card_singleton]
      rw [h, hcard2] at hcard1
      omega
    split_ifs with h
    · exact absurd h hne
    · rfl
  · by_cases hik : i = k
    · subst hik
      rw [hS.diag13]
      symm
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have ht' := (Finset.mem_filter.mp ht).2
      have hne : ({i, j, i} : Finset (Fin n)) ≠ {t.1, t.2.1, t.2.2} := by
        intro h
        have hcard1 : ({i, j, i} : Finset (Fin n)).card ≤ 2 := by
          have : ({i, j, i} : Finset (Fin n)) = {i, j} := by ext x; simp [or_comm]
          rw [this]; exact Finset.card_le_two
        have hcard2 : ({t.1, t.2.1, t.2.2} : Finset (Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem
                (by simp [ne_of_lt ht'.1, ne_of_lt (lt_trans ht'.1 ht'.2.1)]),
            Finset.card_insert_of_notMem (by simp [ne_of_lt ht'.2.1]), Finset.card_singleton]
        rw [h, hcard2] at hcard1
        omega
      split_ifs with h
      · exact absurd h hne
      · rfl
    · by_cases hjk : j = k
      · subst hjk
        rw [hS.diag23]
        symm
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        have ht' := (Finset.mem_filter.mp ht).2
        have hne : ({i, j, j} : Finset (Fin n)) ≠ {t.1, t.2.1, t.2.2} := by
          intro h
          have hcard1 : ({i, j, j} : Finset (Fin n)).card ≤ 2 := by
            have : ({i, j, j} : Finset (Fin n)) = {i, j} := by ext x; simp
            rw [this]; exact Finset.card_le_two
          have hcard2 : ({t.1, t.2.1, t.2.2} : Finset (Fin n)).card = 3 := by
            rw [Finset.card_insert_of_notMem
                  (by simp [ne_of_lt ht'.1, ne_of_lt (lt_trans ht'.1 ht'.2.1)]),
              Finset.card_insert_of_notMem (by simp [ne_of_lt ht'.2.1]), Finset.card_singleton]
          rw [h, hcard2] at hcard1
          omega
        split_ifs with h
        · exact absurd h hne
        · rfl
      · -- `i, j, k` are pairwise distinct; let `(a, b, c)` be their sorted order.
        have hcard3 : ({i, j, k} : Finset (Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hij, hik]),
            Finset.card_insert_of_notMem (by simp [hjk]), Finset.card_singleton]
        let s : Set.powersetCard (Fin n) 3 := ⟨{i, j, k}, by simpa [Set.powersetCard] using hcard3⟩
        let a := Set.powersetCard.ofFinEmbEquiv.symm s 0
        let b := Set.powersetCard.ofFinEmbEquiv.symm s 1
        let c := Set.powersetCard.ofFinEmbEquiv.symm s 2
        have hab : a < b := (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono (by decide)
        have hbc : b < c := (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono (by decide)
        have hset_abc : ({i, j, k} : Finset (Fin n)) = {a, b, c} := by
          ext x
          have hmem : x ∈ Set.range (Set.powersetCard.ofFinEmbEquiv.symm s) ↔ x ∈ s.1 :=
            Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s x
          change x ∈ s.1 ↔ _
          rw [← hmem, Set.mem_range]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨idx, rfl⟩
            fin_cases idx
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · rintro (rfl | rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
        have hSabc : S i j k = S a b c :=
          altTensor_eq_of_triple_set_eq hS hcard3 hset_abc
        have huniq : ∀ t ∈ cubicSupport S,
            ({i, j, k} : Finset (Fin n)) = {t.1, t.2.1, t.2.2} → t = (a, b, c) := by
          intro t ht hteq
          have ht' := (Finset.mem_filter.mp ht).2
          rw [hset_abc] at hteq
          have h1 : t.1 ∈ ({a, b, c} : Finset (Fin n)) := by rw [hteq]; simp
          have h2 : t.2.1 ∈ ({a, b, c} : Finset (Fin n)) := by rw [hteq]; simp
          have h3 : t.2.2 ∈ ({a, b, c} : Finset (Fin n)) := by rw [hteq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
          have ht12 := ht'.1
          have ht23 := ht'.2.1
          rcases h1 with e1 | e1 | e1 <;> rcases h2 with e2 | e2 | e2 <;>
            rcases h3 with e3 | e3 | e3
          · rw [e1, e2] at ht12; exact absurd ht12 (lt_irrefl _)
          · rw [e1, e2] at ht12; exact absurd ht12 (lt_irrefl _)
          · rw [e1, e2] at ht12; exact absurd ht12 (lt_irrefl _)
          · rw [e2, e3] at ht23; exact absurd (lt_trans hab ht23) (lt_irrefl _)
          · rw [e2, e3] at ht23; exact absurd ht23 (lt_irrefl _)
          · exact Prod.ext e1 (Prod.ext e2 e3)
          · rw [e2, e3] at ht23; exact absurd (lt_trans (lt_trans hab hbc) ht23) (lt_irrefl _)
          · rw [e2, e3] at ht23; exact absurd (lt_trans hbc ht23) (lt_irrefl _)
          · rw [e2, e3] at ht23; exact absurd ht23 (lt_irrefl _)
          all_goals (rw [e1, e2] at ht12; exfalso; omega)
        rw [hSabc]
        by_cases hval : S a b c = 1
        · have hmem : (a, b, c) ∈ cubicSupport S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hbc, hval⟩
          rw [hval, Finset.sum_eq_single (a, b, c)]
          · simp [hset_abc]
          · intro t ht htne
            split_ifs with hteq
            · exact absurd (huniq t ht hteq) htne
            · rfl
          · intro hm; exact absurd hmem hm
        · have hval0 : S a b c = 0 := by
            rcases zmod2_eq_zero_or_one (S a b c) with h0 | h1
            · exact h0
            · exact absurd h1 hval
          rw [hval0]
          symm
          refine Finset.sum_eq_zero fun t ht ↦ ?_
          split_ifs with hteq
          · have hteq' := huniq t ht hteq
            subst hteq'
            have := (Finset.mem_filter.mp ht).2.2.2
            rw [hval0] at this
            exact absurd this zero_ne_one
          · rfl

/-- Every alternating 3-tensor admits a CP decomposition of rank at most `monomialCount S`. -/
theorem hasCPRank_monomialCount {n : ℕ} {S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)}
    (hS : IsAltTensor S) : HasCPRank (monomialCount S) S := by
  rw [hasCPRank_iff]
  let l := (cubicSupport S).toList
  refine ⟨⟨l.map fun t ↦ ⟨Pi.single t.1 1, Pi.single t.2.1 1, Pi.single t.2.2 1⟩, ?_⟩, by
    simp [l, monomialCount]⟩
  rw [List.map_map]
  have hsum : (l.map (CPTerm.toTripleWedge ∘ fun t : Fin n × Fin n × Fin n ↦
      ⟨Pi.single t.1 1, Pi.single t.2.1 1, Pi.single t.2.2 1⟩)).sum =
      ∑ t ∈ cubicSupport S,
        tripleWedge (Pi.single t.1 1) (Pi.single t.2.1 1) (Pi.single t.2.2 1) := by
    dsimp only [l]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    simp only [Function.comp_def, CPTerm.toTripleWedge_eq]
    rfl
  rw [hsum, ← altTensor_eq_sum_cubicSupport hS]

/-- Basis change invariance of `HasCPRank`: `HasCPRank r (actGL E S) → HasCPRank r S` for
`E ∈ GL(n, 2)`. -/
theorem hasCPRank_of_actGL {n r : ℕ} (E : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    {S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)} (h : HasCPRank r (actGL E.val S)) :
    HasCPRank r S := by
  rw [hasCPRank_iff] at h ⊢
  rcases h with ⟨⟨terms, hsum⟩, hlen⟩
  let Einv := (E⁻¹).val
  refine ⟨⟨terms.map fun t ↦ ⟨Einvᵀ *ᵥ t.u, Einvᵀ *ᵥ t.v, Einvᵀ *ᵥ t.w⟩, ?_⟩, by simpa using hlen⟩
  have hmap : ∀ l : List (CPTerm n),
      ((l.map fun t ↦ ⟨Einvᵀ *ᵥ t.u, Einvᵀ *ᵥ t.v, Einvᵀ *ᵥ t.w⟩).map CPTerm.toTripleWedge).sum =
        actGL Einv (l.map CPTerm.toTripleWedge).sum := by
    intro l
    induction l with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      funext a b c; simp [actGL_apply]
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, ih, actGL_add, CPTerm.toTripleWedge_eq,
        actGL_tripleWedge]
  have hmul : E.val * Einv = 1 := by
    simp [Einv]
  rw [hmap, hsum, actGL_mul, hmul, actGL_one]

/-- Algebraic thickness is an upper bound on skew-symmetric CP rank (`main.tex` §4):
`r_cp(S) ≤ algebraicThickness(S)`. -/
theorem cpRank_le_algebraicThickness {n : ℕ}
    {S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)} (hS : IsAltTensor S) :
    cpRank S ≤ algebraicThickness S := by
  have hne : Set.Nonempty { m : ℕ | ∃ E : Matrix.GeneralLinearGroup (Fin n) (ZMod 2),
      monomialCount (actGL E.val S) = m } :=
    ⟨monomialCount S, 1, by simp [actGL_one]⟩
  obtain ⟨E, hE⟩ := Nat.sInf_mem hne
  have hcpE : HasCPRank (monomialCount (actGL E.val S)) (actGL E.val S) :=
    hasCPRank_monomialCount (actGL_isAltTensor E.val hS)
  have hcpS : HasCPRank (algebraicThickness S) S := by
    change HasCPRank (sInf { m : ℕ | ∃ E : Matrix.GeneralLinearGroup (Fin n) (ZMod 2),
      monomialCount (actGL E.val S) = m }) S
    rw [← hE]
    exact hasCPRank_of_actGL E hcpE
  exact cpRank_le_of_hasCPRank hcpS

/-! ### 4-Pfaffian Invariant and Strict Separation Example (`main.tex` §4) -/

/-- The 4-index Pfaffian expression `M_{ij} M_{kl} + M_{ik} M_{jl} + M_{il} M_{jk}` over `𝔽₂`.
It vanishes identically whenever `M = p ∧ q` has alternating rank at most 2. -/
def pfaff4 {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (i j k l : Fin n) : ZMod 2 :=
  M i j * M k l + M i k * M j l + M i l * M j k

theorem pfaff4_wedge2 {n : ℕ} (p q : Fin n → ZMod 2) (i j k l : Fin n) :
    pfaff4 (wedge2 p q) i j k l = 0 := by
  simp only [pfaff4, wedge2_apply]
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination
    (p i * p j * q k * q l + p i * p k * q j * q l + p i * p l * q j * q k +
      p j * p k * q i * q l + p j * p l * q i * q k + p k * p l * q i * q j) * h2

theorem contract1_actGL {n : ℕ} (E : Matrix (Fin n) (Fin n) (ZMod 2))
    (S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) (v : Fin n → ZMod 2) :
    contract1 v (actGL E S) = Eᵀ * contract1 (E *ᵥ v) S * E := by
  ext b c
  simp only [contract1_apply, actGL_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct]
  calc
    ∑ a : Fin n, v a * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        E i a * E j b * E k c * S i j k
        = ∑ a : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            v a * (E i a * E j b * E k c * S i j k) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp only [Finset.mul_sum]
    _ = ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n, ∑ a : Fin n,
          E j b * (E i a * v a * S i j k) * E k c := by
          have h1 : ∀ a : Fin n,
              (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, v a * (E i a * E j b * E k c * S i j k)) =
              ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n, E j b * (E i a * v a * S i j k) * E k c := by
            intro a
            rw [Finset.sum_comm]
            have hinner : ∀ j : Fin n,
                (∑ i : Fin n, ∑ k : Fin n, v a * (E i a * E j b * E k c * S i j k)) =
                ∑ k : Fin n, ∑ i : Fin n, E j b * (E i a * v a * S i j k) * E k c := by
              intro j
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
            simp_rw [hinner]
            exact Finset.sum_comm
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = ∑ k : Fin n, (∑ j : Fin n, E j b * ∑ i : Fin n, (∑ a : Fin n, E i a * v a) * S i j k) *
          E k c := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]

theorem congruence_wedge2 {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (p q : Fin n → ZMod 2) :
    Mᵀ * wedge2 p q * M = wedge2 (Mᵀ *ᵥ p) (Mᵀ *ᵥ q) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, wedge2_apply, Matrix.mulVec, dotProduct]
  have h1 : ∀ x y : Fin n → ZMod 2,
      (∑ k : Fin n, (∑ j : Fin n, M j a * (x j * y k)) * M k b) =
        (∑ j : Fin n, M j a * x j) * (∑ k : Fin n, M k b * y k) := by
    intro x y
    symm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hsplit : ∀ k : Fin n,
      (∑ j : Fin n, M j a * (p j * q k + p k * q j)) * M k b =
        (∑ j : Fin n, M j a * (p j * q k)) * M k b +
        (∑ j : Fin n, M j a * (q j * p k)) * M k b := by
    intro k
    rw [← add_mul, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  trans (∑ k : Fin n,
      ((∑ j : Fin n, M j a * (p j * q k)) * M k b +
       (∑ j : Fin n, M j a * (q j * p k)) * M k b))
  · exact Finset.sum_congr rfl fun k _ ↦ hsplit k
  rw [Finset.sum_add_distrib, h1 p q, h1 q p]
  ring

/-- Contraction of a rank-1 triple wedge along any vector `v` is always a single rank-`≤ 2`
wedge `p ∧ q`. -/
theorem exists_wedge2_contract1_tripleWedge {n : ℕ} (v u w z : Fin n → ZMod 2) :
    ∃ p q : Fin n → ZMod 2, contract1 v (tripleWedge u w z) = wedge2 p q := by
  rw [contract1_tripleWedge]
  rcases zmod2_eq_zero_or_one (v ⬝ᵥ u) with ha | ha <;>
    rcases zmod2_eq_zero_or_one (v ⬝ᵥ w) with hb | hb <;>
    rcases zmod2_eq_zero_or_one (v ⬝ᵥ z) with hc | hc <;>
    rw [ha, hb, hc]
  · exact ⟨0, 0, by ext i j; simp [wedge2_apply]⟩
  · exact ⟨u, w, by simp⟩
  · exact ⟨z, u, by simp⟩
  · exact ⟨u, w + z, by
      simp only [zero_smul, one_smul, zero_add, wedge2_add_right, wedge2_comm z u, add_comm]⟩
  · exact ⟨w, z, by simp⟩
  · exact ⟨w, z + u, by
      simp only [zero_smul, one_smul, add_zero, wedge2_add_right, wedge2_comm u w]⟩
  · exact ⟨z, w + u, by
      simp only [zero_smul, one_smul, add_zero, wedge2_add_right, wedge2_comm w z]⟩
  · refine ⟨u + w, u + z, ?_⟩
    simp only [one_smul, wedge2_add_left, wedge2_add_right, wedge2_self, zero_add,
      wedge2_comm w u, wedge2_comm z u]
    ext i j
    simp only [Matrix.add_apply, wedge2_apply]
    ring

/-- Every rank-`≤ 2` alternating 3-tensor on `𝔽₂⁶` admits a nonzero vector whose contraction is
a single rank-`≤ 2` wedge `p ∧ q`. -/
theorem exists_rank2_contraction_of_hasCPRank_two
    {S : Tensor (ZMod 2) (Fin 6) (Fin 6) (Fin 6)} (h : HasCPRank 2 S) :
    ∃ v : Fin 6 → ZMod 2, v ≠ 0 ∧ ∃ p q : Fin 6 → ZMod 2, contract1 v S = wedge2 p q := by
  rw [hasCPRank_iff] at h
  rcases h with ⟨⟨terms, hsum⟩, hlen⟩
  match terms, hsum, hlen with
  | [], hsum, _ =>
    refine ⟨Pi.single 0 1, ?_, 0, 0, ?_⟩
    · intro h0; exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h0 0)
    · rw [← hsum, List.map_nil, List.sum_nil, contract1_zero]
      ext i j; simp [wedge2_apply]
  | [t₁], hsum, _ =>
    have hv : (Pi.single 0 1 : Fin 6 → ZMod 2) ≠ 0 := fun h0 ↦
      (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h0 0)
    rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      CPTerm.toTripleWedge_eq] at hsum
    rw [← hsum]
    obtain ⟨p, q, hpq⟩ := exists_wedge2_contract1_tripleWedge (Pi.single 0 1) t₁.u t₁.v t₁.w
    exact ⟨Pi.single 0 1, hv, p, q, hpq⟩
  | [t₁, t₂], hsum, _ =>
    let L : (Fin 6 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
      { toFun v := ![v ⬝ᵥ t₁.u, v ⬝ᵥ t₁.v, v ⬝ᵥ t₁.w]
        map_add' x y := by ext i; fin_cases i <;> simp [add_dotProduct]
        map_smul' r x := by ext i; fin_cases i <;> simp [smul_dotProduct] }
    have hker_ne : LinearMap.ker L ≠ ⊥ := by
      intro hbot
      have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      simp at hle
    obtain ⟨v, hvker, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hv1 : v ⬝ᵥ t₁.u = 0 := by
      simpa [L] using congrFun (LinearMap.mem_ker.mp hvker) 0
    have hv2 : v ⬝ᵥ t₁.v = 0 := by
      simpa [L] using congrFun (LinearMap.mem_ker.mp hvker) 1
    have hv3 : v ⬝ᵥ t₁.w = 0 := by
      simpa [L] using congrFun (LinearMap.mem_ker.mp hvker) 2
    have hcon1 : contract1 v t₁.toTripleWedge = 0 := by
      rw [CPTerm.toTripleWedge_eq, contract1_tripleWedge, hv1, hv2, hv3]
      simp
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
    obtain ⟨p, q, hpq⟩ := exists_wedge2_contract1_tripleWedge v t₂.u t₂.v t₂.w
    refine ⟨v, hv0, p, q, ?_⟩
    rw [← hsum, contract1_add, hcon1, zero_add, CPTerm.toTripleWedge_eq, hpq]
  | _ :: _ :: _ :: _, _, hlen => simp at hlen

/-- Every alternating 3-tensor on `𝔽₂⁶` with at most 4 cubic monomials admits a nonzero vector
whose contraction is a single rank-`≤ 2` wedge `p ∧ q`. -/
theorem exists_rank2_contraction_of_monomialCount_le_four
    {S : Tensor (ZMod 2) (Fin 6) (Fin 6) (Fin 6)} (hS : IsAltTensor S)
    (hcard : monomialCount S ≤ 4) :
    ∃ v : Fin 6 → ZMod 2, v ≠ 0 ∧ ∃ p q : Fin 6 → ZMod 2, contract1 v S = wedge2 p q := by
  classical
  -- Express `contract1 (e_a) S` directly via the edges of `cubicSupport S` containing `a`.
  let E := cubicSupport S
  have hS_sum : S = ∑ t ∈ E,
      tripleWedge (Pi.single t.1 1) (Pi.single t.2.1 1) (Pi.single t.2.2 1) :=
    altTensor_eq_sum_cubicSupport hS
  have hcon_sum : ∀ v : Fin 6 → ZMod 2,
      contract1 v S = ∑ t ∈ E,
        contract1 v (tripleWedge (Pi.single t.1 1) (Pi.single t.2.1 1) (Pi.single t.2.2 1)) := by
    intro v
    rw [hS_sum, contract1_sum]
  have hcon_basis : ∀ (a : Fin 6) (t : Fin 6 × Fin 6 × Fin 6), t ∈ E →
      contract1 (Pi.single a 1)
        (tripleWedge (Pi.single t.1 1) (Pi.single t.2.1 1) (Pi.single t.2.2 1)) =
        if a = t.1 then wedge2 (Pi.single t.2.1 1) (Pi.single t.2.2 1)
        else if a = t.2.1 then wedge2 (Pi.single t.1 1) (Pi.single t.2.2 1)
        else if a = t.2.2 then wedge2 (Pi.single t.1 1) (Pi.single t.2.1 1)
        else 0 := by
    intro a t ht
    have ht' := (Finset.mem_filter.mp ht).2
    have h12 : t.1 ≠ t.2.1 := ne_of_lt ht'.1
    have h23 : t.2.1 ≠ t.2.2 := ne_of_lt ht'.2.1
    have h13 : t.1 ≠ t.2.2 := ne_of_lt (lt_trans ht'.1 ht'.2.1)
    rw [contract1_tripleWedge]
    have hdot : ∀ x : Fin 6, (Pi.single a (1 : ZMod 2) : Fin 6 → ZMod 2) ⬝ᵥ Pi.single x 1 =
        if a = x then 1 else 0 := fun x ↦ by
      simp only [dotProduct]
      rw [Finset.sum_eq_single a]
      · simp [Pi.single_apply]
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro hm; exact absurd (Finset.mem_univ a) hm
    rw [hdot t.1, hdot t.2.1, hdot t.2.2]
    by_cases ha1 : a = t.1
    · subst ha1; simp [h12, h13]
    · by_cases ha2 : a = t.2.1
      · subst ha2; simp [ha1, h23, wedge2_comm]
      · by_cases ha3 : a = t.2.2
        · subst ha3; simp [ha1, ha2]
        · simp [ha1, ha2, ha3]
  -- Define incidence set `inc a` of edges containing `a`, and its cardinality `deg a`.
  let inc : Fin 6 → Finset (Fin 6 × Fin 6 × Fin 6) :=
    fun a ↦ E.filter fun t ↦ a = t.1 ∨ a = t.2.1 ∨ a = t.2.2
  have hcon_inc : ∀ a : Fin 6,
      contract1 (Pi.single a 1) S =
        ∑ t ∈ inc a,
          if a = t.1 then wedge2 (Pi.single t.2.1 1) (Pi.single t.2.2 1)
          else if a = t.2.1 then wedge2 (Pi.single t.1 1) (Pi.single t.2.2 1)
          else wedge2 (Pi.single t.1 1) (Pi.single t.2.1 1) := by
    intro a
    rw [hcon_sum,
      ← Finset.sum_subset (Finset.filter_subset (fun t ↦ a = t.1 ∨ a = t.2.1 ∨ a = t.2.2) E)]
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hmemE : t ∈ E := (Finset.mem_filter.mp ht).1
      have hmem : a = t.1 ∨ a = t.2.1 ∨ a = t.2.2 := (Finset.mem_filter.mp ht).2
      rw [hcon_basis a t hmemE]
      rcases hmem with rfl | rfl | rfl <;> simp
    · intro t htE htnot
      rw [hcon_basis a t htE]
      have hnot : ¬ (a = t.1 ∨ a = t.2.1 ∨ a = t.2.2) := fun h ↦
        htnot (Finset.mem_filter.mpr ⟨htE, h⟩)
      push Not at hnot
      simp [hnot.1, hnot.2.1, hnot.2.2]
  -- Helper: given an edge `t ∈ inc a`, extract the two other vertices `(p, q)`.
  let otherPair (a : Fin 6) (t : Fin 6 × Fin 6 × Fin 6) : Fin 6 × Fin 6 :=
    if a = t.1 then (t.2.1, t.2.2)
    else if a = t.2.1 then (t.1, t.2.2)
    else (t.1, t.2.1)
  have hcon_other : ∀ a : Fin 6,
      contract1 (Pi.single a 1) S =
        ∑ t ∈ inc a, wedge2 (Pi.single (otherPair a t).1 1) (Pi.single (otherPair a t).2 1) := by
    intro a
    rw [hcon_inc a]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [otherPair]
    split_ifs <;> rfl
  have hsingle_ne : ∀ a : Fin 6, (Pi.single a 1 : Fin 6 → ZMod 2) ≠ 0 := fun a h0 ↦
    (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h0 a)
  -- Case 1: Some vertex has degree ≤ 1.
  by_cases hdeg1 : ∃ a : Fin 6, (inc a).card ≤ 1
  · rcases hdeg1 with ⟨a, ha⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with h0 | h1
    · refine ⟨Pi.single a 1, hsingle_ne a, 0, 0, ?_⟩
      rw [hcon_other a, Finset.card_eq_zero.mp h0, Finset.sum_empty]
      ext i j; simp [wedge2_apply]
    · obtain ⟨t, ht⟩ := Finset.card_eq_one.mp h1
      refine ⟨Pi.single a 1, hsingle_ne a,
        Pi.single (otherPair a t).1 1, Pi.single (otherPair a t).2 1, ?_⟩
      rw [hcon_other a, ht, Finset.sum_singleton]
  push Not at hdeg1
  -- Case 2: Some vertex has degree 2 and its two incident edges share a second vertex.
  by_cases hshare : ∃ (a : Fin 6) (t₁ t₂ : Fin 6 × Fin 6 × Fin 6),
      inc a = {t₁, t₂} ∧ t₁ ≠ t₂ ∧
      ((otherPair a t₁).1 = (otherPair a t₂).1 ∨ (otherPair a t₁).1 = (otherPair a t₂).2 ∨
       (otherPair a t₁).2 = (otherPair a t₂).1 ∨ (otherPair a t₁).2 = (otherPair a t₂).2)
  · rcases hshare with ⟨a, t₁, t₂, hinc, hne, hsh⟩
    have hsum2 : contract1 (Pi.single a 1) S =
        wedge2 (Pi.single (otherPair a t₁).1 1) (Pi.single (otherPair a t₁).2 1) +
        wedge2 (Pi.single (otherPair a t₂).1 1) (Pi.single (otherPair a t₂).2 1) := by
      rw [hcon_other a, hinc, Finset.sum_pair hne]
    rcases hsh with h | h | h | h
    · refine ⟨Pi.single a 1, hsingle_ne a, Pi.single (otherPair a t₁).1 1,
        Pi.single (otherPair a t₁).2 1 + Pi.single (otherPair a t₂).2 1, ?_⟩
      rw [hsum2, ← h, wedge2_add_right]
    · refine ⟨Pi.single a 1, hsingle_ne a, Pi.single (otherPair a t₁).1 1,
        Pi.single (otherPair a t₁).2 1 + Pi.single (otherPair a t₂).1 1, ?_⟩
      rw [hsum2, ← h, wedge2_add_right, wedge2_comm (Pi.single (otherPair a t₂).1 1)]
    · refine ⟨Pi.single a 1, hsingle_ne a, Pi.single (otherPair a t₁).2 1,
        Pi.single (otherPair a t₁).1 1 + Pi.single (otherPair a t₂).2 1, ?_⟩
      rw [hsum2, ← h, wedge2_add_right, wedge2_comm (Pi.single (otherPair a t₁).1 1)]
    · refine ⟨Pi.single a 1, hsingle_ne a, Pi.single (otherPair a t₁).2 1,
        Pi.single (otherPair a t₁).1 1 + Pi.single (otherPair a t₂).1 1, ?_⟩
      rw [hsum2, ← h, wedge2_add_right, wedge2_comm (Pi.single (otherPair a t₁).1 1),
        wedge2_comm (Pi.single (otherPair a t₂).1 1)]
  -- Case 3: Every vertex has degree ≥ 2, and sum of degrees = 3 * |E| ≤ 12,
  -- so |E| = 4 and every vertex has degree exactly 2, with disjoint opposite pairs!
  have hdeg_sum : (∑ a : Fin 6, (inc a).card) = 3 * E.card := by
    have hcount : ∀ t ∈ E,
        (Finset.univ.filter fun a : Fin 6 ↦ a = t.1 ∨ a = t.2.1 ∨ a = t.2.2).card = 3 := by
      intro t ht
      have ht' := (Finset.mem_filter.mp ht).2
      have hset : (Finset.univ.filter fun a : Fin 6 ↦ a = t.1 ∨ a = t.2.1 ∨ a = t.2.2) =
          {t.1, t.2.1, t.2.2} := by ext a; simp
      rw [hset,
        Finset.card_insert_of_notMem (by simp [ne_of_lt ht'.1, ne_of_lt (lt_trans ht'.1 ht'.2.1)]),
        Finset.card_insert_of_notMem (by simp [ne_of_lt ht'.2.1]), Finset.card_singleton]
    calc
      ∑ a : Fin 6, (inc a).card
          = ∑ a : Fin 6, ∑ t ∈ E, if a = t.1 ∨ a = t.2.1 ∨ a = t.2.2 then 1 else 0 := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            dsimp only [inc]
            rw [Finset.card_filter]
      _ = ∑ t ∈ E, ∑ a : Fin 6, if a = t.1 ∨ a = t.2.1 ∨ a = t.2.2 then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ t ∈ E, 3 := Finset.sum_congr rfl fun t ht ↦ by
            rw [← Finset.card_filter]
            exact hcount t ht
      _ = 3 * E.card := by simp [mul_comm]
  have hall2 : ∀ a : Fin 6, (inc a).card = 2 := by
    have hge2 : ∀ a : Fin 6, 2 ≤ (inc a).card := fun a ↦ hdeg1 a
    have hle12 : (∑ a : Fin 6, (inc a).card) ≤ 12 := by
      have : E.card ≤ 4 := hcard
      omega
    intro a
    by_contra hne2
    have hge3 : 3 ≤ (inc a).card := by have := hge2 a; omega
    have hsum_ge : 13 ≤ ∑ x : Fin 6, (inc x).card := by
      have hother : 10 ≤ ∑ x ∈ Finset.univ.erase a, (inc x).card := by
        calc
          10 = ∑ _ ∈ Finset.univ.erase a, 2 := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ a)]
          _ ≤ ∑ x ∈ Finset.univ.erase a, (inc x).card :=
            Finset.sum_le_sum fun x _ ↦ hge2 x
      rw [← Finset.add_sum_erase Finset.univ (fun x ↦ (inc x).card) (Finset.mem_univ a)]
      omega
    omega
  -- Pick `a = 0`; its 2 edges `t₁, t₂` cover `0` and 4 distinct other vertices `b, c, d, e`.
  obtain ⟨t₁, t₂, ht12, hinc0⟩ := Finset.card_eq_two.mp (hall2 0)
  have hdisj0 : ¬ ((otherPair 0 t₁).1 = (otherPair 0 t₂).1 ∨
      (otherPair 0 t₁).1 = (otherPair 0 t₂).2 ∨
      (otherPair 0 t₁).2 = (otherPair 0 t₂).1 ∨
      (otherPair 0 t₁).2 = (otherPair 0 t₂).2) := fun h ↦
    hshare ⟨0, t₁, t₂, hinc0, ht12, h⟩
  have hother_props : ∀ (x : Fin 6) (t : Fin 6 × Fin 6 × Fin 6), t ∈ inc x →
      ({x, (otherPair x t).1, (otherPair x t).2} : Finset (Fin 6)) = {t.1, t.2.1, t.2.2} ∧
      x ≠ (otherPair x t).1 ∧ x ≠ (otherPair x t).2 ∧ (otherPair x t).1 ≠ (otherPair x t).2 := by
    intro x t ht
    have htE := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
    have hmem := (Finset.mem_filter.mp ht).2
    have h12 := ne_of_lt htE.1
    have h23 := ne_of_lt htE.2.1
    have h13 := ne_of_lt (lt_trans htE.1 htE.2.1)
    rcases hmem with rfl | rfl | rfl
    · simp only [otherPair, ite_true]
      exact ⟨trivial, h12, h13, h23⟩
    · simp only [otherPair, h12.symm, ite_false, ite_true]
      refine ⟨?_, h12.symm, h23, h13⟩
      ext q; simp [or_left_comm]
    · simp only [otherPair, h13.symm, h23.symm, ite_false]
      refine ⟨?_, h13.symm, h23.symm, h12⟩
      ext q; simp [or_comm, or_left_comm]
  have ht1_inc0 : t₁ ∈ inc 0 := by rw [hinc0]; simp
  have ht2_inc0 : t₂ ∈ inc 0 := by rw [hinc0]; simp
  obtain ⟨ht1_set, h0b, h0c, hbc⟩ := hother_props 0 t₁ ht1_inc0
  obtain ⟨ht2_set, h0d, h0e, hde⟩ := hother_props 0 t₂ ht2_inc0
  push Not at hdisj0
  obtain ⟨hbd, hbe, hcd, hce⟩ := hdisj0
  set b := (otherPair 0 t₁).1
  set c := (otherPair 0 t₁).2
  set d := (otherPair 0 t₂).1
  set e := (otherPair 0 t₂).2
  -- There is a unique 6th vertex `f ∉ {0, b, c, d, e}`.
  have hcard5 : ({(0 : Fin 6), b, c, d, e} : Finset (Fin 6)).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [h0b, h0c, h0d, h0e]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]),
      Finset.card_insert_of_notMem (by simp [hcd, hce]),
      Finset.card_insert_of_notMem (by simp [hde]), Finset.card_singleton]
  have hf_ex : (Finset.univ \ {(0 : Fin 6), b, c, d, e}).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard5]
    omega
  obtain ⟨f, hf⟩ := hf_ex
  have hf_not : f ∉ ({(0 : Fin 6), b, c, d, e} : Finset (Fin 6)) := (Finset.mem_sdiff.mp hf).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hf_not
  obtain ⟨hf0, hfb, hfc, hfd, hfe⟩ : f ≠ 0 ∧ f ≠ b ∧ f ≠ c ∧ f ≠ d ∧ f ≠ e := hf_not
  -- Every vertex is one of `{0, b, c, d, e, f}`.
  have hall6 : ∀ x : Fin 6, x = 0 ∨ x = b ∨ x = c ∨ x = d ∨ x = e ∨ x = f := by
    have h6 : ({(0 : Fin 6), b, c, d, e, f} : Finset (Fin 6)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem (by simp [h0b, h0c, h0d, h0e, hf0.symm]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe, hfb.symm]),
        Finset.card_insert_of_notMem (by simp [hcd, hce, hfc.symm]),
        Finset.card_insert_of_notMem (by simp [hde, hfd.symm]),
        Finset.card_insert_of_notMem (by simp [hfe.symm]), Finset.card_singleton]
      decide
    intro x
    have hx : x ∈ ({(0 : Fin 6), b, c, d, e, f} : Finset (Fin 6)) := by rw [h6]; simp
    simpa [Finset.mem_insert, Finset.mem_singleton] using hx
  -- Look at the 2 edges `t₃, t₄` incident to `f`.
  obtain ⟨t₃, t₄, ht34, hincf⟩ := Finset.card_eq_two.mp (hall2 f)
  have ht3_incf : t₃ ∈ inc f := by rw [hincf]; simp
  have ht4_incf : t₄ ∈ inc f := by rw [hincf]; simp
  obtain ⟨ht3_set, hfp1, hfp2, hp12⟩ := hother_props f t₃ ht3_incf
  obtain ⟨ht4_set, hfq1, hfq2, hq12⟩ := hother_props f t₄ ht4_incf
  have hdisjf : ¬ ((otherPair f t₃).1 = (otherPair f t₄).1 ∨
      (otherPair f t₃).1 = (otherPair f t₄).2 ∨
      (otherPair f t₃).2 = (otherPair f t₄).1 ∨
      (otherPair f t₃).2 = (otherPair f t₄).2) := fun h ↦
    hshare ⟨f, t₃, t₄, hincf, ht34, h⟩
  push Not at hdisjf
  -- Neither `t₃` nor `t₄` can contain `0`, because `inc 0 = {t₁, t₂}` and `f ∉ t₁, t₂`.
  have hnot0 : ∀ t ∈ inc f, (otherPair f t).1 ≠ 0 ∧ (otherPair f t).2 ≠ 0 := by
    intro t ht
    obtain ⟨htset, _, _, _⟩ := hother_props f t ht
    have htE : t ∈ E := (Finset.mem_filter.mp ht).1
    have h0_not : (0 : Fin 6) ∉ ({t.1, t.2.1, t.2.2} : Finset (Fin 6)) := by
      intro h0t
      have ht_in0 : t ∈ inc 0 := Finset.mem_filter.mpr ⟨htE, by simpa using h0t⟩
      rw [hinc0] at ht_in0
      have hft : f ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin 6)) := by rw [← htset]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht_in0
      rcases ht_in0 with rfl | rfl
      · rw [← ht1_set] at hft; simp [hf0, hfb, hfc] at hft
      · rw [← ht2_set] at hft; simp [hf0, hfd, hfe] at hft
    rw [← htset] at h0_not
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h0_not
    exact ⟨Ne.symm h0_not.2.1, Ne.symm h0_not.2.2⟩
  -- Neither `t₃` nor `t₄` can have `{otherPair f t}` equal to `{b, c}` or `{d, e}`,
  -- since `b` would otherwise share vertex `c` between `t₁` and `t`.
  have hnot_bc_de : ∀ t ∈ inc f,
      ({(otherPair f t).1, (otherPair f t).2} : Finset (Fin 6)) ≠ {b, c} ∧
      ({(otherPair f t).1, (otherPair f t).2} : Finset (Fin 6)) ≠ {d, e} := by
    intro t ht
    obtain ⟨htset, hfx1, hfx2, _⟩ := hother_props f t ht
    have htE : t ∈ E := (Finset.mem_filter.mp ht).1
    have ht_ne1 : t ≠ t₁ := by
      rintro rfl
      have : f ∈ ({0, b, c} : Finset (Fin 6)) := by rw [ht1_set, ← htset]; simp
      simp [hf0, hfb, hfc] at this
    have ht_ne2 : t ≠ t₂ := by
      rintro rfl
      have : f ∈ ({0, d, e} : Finset (Fin 6)) := by rw [ht2_set, ← htset]; simp
      simp [hf0, hfd, hfe] at this
    constructor
    · intro heq
      have hbt : b ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin 6)) := by
        rw [← htset]; have : b ∈ ({(otherPair f t).1, (otherPair f t).2} : Finset _) := by
          rw [heq]; simp
        simpa using Or.inr this
      have hct : c ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin 6)) := by
        rw [← htset]; have : c ∈ ({(otherPair f t).1, (otherPair f t).2} : Finset _) := by
          rw [heq]; simp
        simpa using Or.inr this
      have hbt1 : t₁ ∈ inc b := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht1_inc0).1, by
        have : b ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Finset _) := by rw [← ht1_set]; simp
        simpa using this⟩
      have hbt2 : t ∈ inc b := Finset.mem_filter.mpr ⟨htE, by simpa using hbt⟩
      have hincb : inc b = {t₁, t} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [hall2 b, Finset.card_pair ht_ne1.symm]
      obtain ⟨hb1_set, _, _, _⟩ := hother_props b t₁ hbt1
      obtain ⟨hb2_set, _, _, _⟩ := hother_props b t hbt2
      have hc1 : c ∈ ({(otherPair b t₁).1, (otherPair b t₁).2} : Finset (Fin 6)) := by
        have : c ∈ ({b, (otherPair b t₁).1, (otherPair b t₁).2} : Finset _) := by
          rw [hb1_set, ← ht1_set]; simp
        simpa [hbc.symm] using this
      have hc2 : c ∈ ({(otherPair b t).1, (otherPair b t).2} : Finset (Fin 6)) := by
        have : c ∈ ({b, (otherPair b t).1, (otherPair b t).2} : Finset _) := by
          rw [hb2_set]; exact hct
        simpa [hbc.symm] using this
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc1 hc2
      apply hshare
      refine ⟨b, t₁, t, hincb, ht_ne1.symm, ?_⟩
      rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2 <;> simp [← h1, ← h2]
    · intro heq
      have hdt : d ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin 6)) := by
        rw [← htset]; have : d ∈ ({(otherPair f t).1, (otherPair f t).2} : Finset _) := by
          rw [heq]; simp
        simpa using Or.inr this
      have het : e ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin 6)) := by
        rw [← htset]; have : e ∈ ({(otherPair f t).1, (otherPair f t).2} : Finset _) := by
          rw [heq]; simp
        simpa using Or.inr this
      have hdt1 : t₂ ∈ inc d := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht2_inc0).1, by
        have : d ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Finset _) := by rw [← ht2_set]; simp
        simpa using this⟩
      have hdt2 : t ∈ inc d := Finset.mem_filter.mpr ⟨htE, by simpa using hdt⟩
      have hincd : inc d = {t₂, t} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [hall2 d, Finset.card_pair ht_ne2.symm]
      obtain ⟨hd1_set, _, _, _⟩ := hother_props d t₂ hdt1
      obtain ⟨hd2_set, _, _, _⟩ := hother_props d t hdt2
      have he1 : e ∈ ({(otherPair d t₂).1, (otherPair d t₂).2} : Finset (Fin 6)) := by
        have : e ∈ ({d, (otherPair d t₂).1, (otherPair d t₂).2} : Finset _) := by
          rw [hd1_set, ← ht2_set]; simp
        simpa [hde.symm] using this
      have he2 : e ∈ ({(otherPair d t).1, (otherPair d t).2} : Finset (Fin 6)) := by
        have : e ∈ ({d, (otherPair d t).1, (otherPair d t).2} : Finset _) := by
          rw [hd2_set]; exact het
        simpa [hde.symm] using this
      simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
      apply hshare
      refine ⟨d, t₂, t, hincd, ht_ne2.symm, ?_⟩
      rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2 <;> simp [← h1, ← h2]
  -- Now `p₁, p₂, q₁, q₂` are 4 distinct elements of `{b, c, d, e}` with `{p₁,p₂} ∉ {{b,c},{d,e}}`.
  set p₁ := (otherPair f t₃).1
  set p₂ := (otherPair f t₃).2
  set q₁ := (otherPair f t₄).1
  set q₂ := (otherPair f t₄).2
  have hcon_0f : contract1 (Pi.single 0 1 + Pi.single f 1) S =
      wedge2 (Pi.single b 1) (Pi.single c 1) + wedge2 (Pi.single d 1) (Pi.single e 1) +
      wedge2 (Pi.single p₁ 1) (Pi.single p₂ 1) + wedge2 (Pi.single q₁ 1) (Pi.single q₂ 1) := by
    have hadd : contract1 (Pi.single 0 1 + Pi.single f 1) S =
        contract1 (Pi.single 0 1) S + contract1 (Pi.single f 1) S :=
      contract1_add_left _ _ _
    rw [hadd, hcon_other 0, hinc0, Finset.sum_pair ht12, hcon_other f, hincf,
      Finset.sum_pair ht34, ← add_assoc]
  have hv0f : (Pi.single (0 : Fin 6) 1 + Pi.single f 1 : Fin 6 → ZMod 2) ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [Pi.single_eq_of_ne hf0.symm] at this
  have hp1_in : p₁ = b ∨ p₁ = c ∨ p₁ = d ∨ p₁ = e := by
    rcases hall6 p₁ with h | h | h | h | h | h
    · exact absurd h (hnot0 t₃ ht3_incf).1
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd h.symm hfp1
  have hp2_in : p₂ = b ∨ p₂ = c ∨ p₂ = d ∨ p₂ = e := by
    rcases hall6 p₂ with h | h | h | h | h | h
    · exact absurd h (hnot0 t₃ ht3_incf).2
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd h.symm hfp2
  have hq1_in : q₁ = b ∨ q₁ = c ∨ q₁ = d ∨ q₁ = e := by
    rcases hall6 q₁ with h | h | h | h | h | h
    · exact absurd h (hnot0 t₄ ht4_incf).1
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd h.symm hfq1
  have hq2_in : q₂ = b ∨ q₂ = c ∨ q₂ = d ∨ q₂ = e := by
    rcases hall6 q₂ with h | h | h | h | h | h
    · exact absurd h (hnot0 t₄ ht4_incf).2
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd h.symm hfq2
  have hnb3 := hnot_bc_de t₃ ht3_incf
  have hnb4 := hnot_bc_de t₄ ht4_incf
  -- Either `({p₁,p₂}, {q₁,q₂})` pairs `(b,d)/(c,e)` or `(b,e)/(c,d)`!
  have hpair_cases :
      (wedge2 (Pi.single p₁ 1) (Pi.single p₂ 1) + wedge2 (Pi.single q₁ 1) (Pi.single q₂ 1) =
        wedge2 (Pi.single b 1) (Pi.single d 1) + wedge2 (Pi.single c 1) (Pi.single e 1)) ∨
      (wedge2 (Pi.single p₁ 1) (Pi.single p₂ 1) + wedge2 (Pi.single q₁ 1) (Pi.single q₂ 1) =
        wedge2 (Pi.single b 1) (Pi.single e 1) + wedge2 (Pi.single c 1) (Pi.single d 1)) := by
    have haux_b : ∀ (x₂ y₁ y₂ : Fin 6),
        b ≠ x₂ → y₁ ≠ y₂ → b ≠ y₁ → b ≠ y₂ → x₂ ≠ y₁ → x₂ ≠ y₂ →
        (x₂ = b ∨ x₂ = c ∨ x₂ = d ∨ x₂ = e) →
        (y₁ = b ∨ y₁ = c ∨ y₁ = d ∨ y₁ = e) →
        (y₂ = b ∨ y₂ = c ∨ y₂ = d ∨ y₂ = e) →
        ({b, x₂} : Finset (Fin 6)) ≠ {b, c} →
        (wedge2 (Pi.single b 1) (Pi.single x₂ 1) + wedge2 (Pi.single y₁ 1) (Pi.single y₂ 1) =
          wedge2 (Pi.single b 1) (Pi.single d 1) + wedge2 (Pi.single c 1) (Pi.single e 1)) ∨
        (wedge2 (Pi.single b 1) (Pi.single x₂ 1) + wedge2 (Pi.single y₁ 1) (Pi.single y₂ 1) =
          wedge2 (Pi.single b 1) (Pi.single e 1) + wedge2 (Pi.single c 1) (Pi.single d 1)) := by
      intro x₂ y₁ y₂ hbx hy hby1 hby2 hx2y1 hx2y2 hx2 hy1 hy2 hbc1
      rcases hx2 with rfl | rfl | rfl | rfl
      · exact absurd rfl hbx
      · exact absurd rfl hbc1
      · rcases hy1 with rfl | rfl | rfl | rfl
        · exact absurd rfl hby1
        · rcases hy2 with rfl | rfl | rfl | rfl
          · exact absurd rfl hby2
          · exact absurd rfl hy
          · exact absurd rfl hx2y2
          · exact Or.inl rfl
        · exact absurd rfl hx2y1
        · rcases hy2 with rfl | rfl | rfl | rfl
          · exact absurd rfl hby2
          · exact Or.inl (by rw [wedge2_comm (Pi.single e 1)])
          · exact absurd rfl hx2y2
          · exact absurd rfl hy
      · rcases hy1 with rfl | rfl | rfl | rfl
        · exact absurd rfl hby1
        · rcases hy2 with rfl | rfl | rfl | rfl
          · exact absurd rfl hby2
          · exact absurd rfl hy
          · exact Or.inr rfl
          · exact absurd rfl hx2y2
        · rcases hy2 with rfl | rfl | rfl | rfl
          · exact absurd rfl hby2
          · exact Or.inr (by rw [wedge2_comm (Pi.single d 1)])
          · exact absurd rfl hy
          · exact absurd rfl hx2y2
        · exact absurd rfl hx2y1
    have haux : ∀ (x₁ x₂ y₁ y₂ : Fin 6),
        x₁ ≠ x₂ → y₁ ≠ y₂ → x₁ ≠ y₁ → x₁ ≠ y₂ → x₂ ≠ y₁ → x₂ ≠ y₂ →
        (x₁ = b ∨ x₁ = c ∨ x₁ = d ∨ x₁ = e) →
        (x₂ = b ∨ x₂ = c ∨ x₂ = d ∨ x₂ = e) →
        (y₁ = b ∨ y₁ = c ∨ y₁ = d ∨ y₁ = e) →
        (y₂ = b ∨ y₂ = c ∨ y₂ = d ∨ y₂ = e) →
        ({x₁, x₂} : Finset (Fin 6)) ≠ {b, c} → ({y₁, y₂} : Finset (Fin 6)) ≠ {b, c} →
        (wedge2 (Pi.single x₁ 1) (Pi.single x₂ 1) + wedge2 (Pi.single y₁ 1) (Pi.single y₂ 1) =
          wedge2 (Pi.single b 1) (Pi.single d 1) + wedge2 (Pi.single c 1) (Pi.single e 1)) ∨
        (wedge2 (Pi.single x₁ 1) (Pi.single x₂ 1) + wedge2 (Pi.single y₁ 1) (Pi.single y₂ 1) =
          wedge2 (Pi.single b 1) (Pi.single e 1) + wedge2 (Pi.single c 1) (Pi.single d 1)) := by
      intro x₁ x₂ y₁ y₂ hx hy h11 h12 h21 h22 hx1 hx2 hy1 hy2 hbc1 hbc2
      have hpair : ∀ u v : Fin 6, ({u, v} : Finset (Fin 6)) = {v, u} := fun u v ↦ by
        ext z; simp [or_comm]
      by_cases h1 : x₁ = b
      · subst h1; exact haux_b x₂ y₁ y₂ hx hy h11 h12 h21 h22 hx2 hy1 hy2 hbc1
      · by_cases h2 : x₂ = b
        · subst h2
          rw [wedge2_comm (Pi.single x₁ 1)]
          exact haux_b x₁ y₁ y₂ hx.symm hy h21 h22 h11 h12 hx1 hy1 hy2
            (by rwa [hpair])
        · by_cases h3 : y₁ = b
          · subst h3
            rw [add_comm]
            exact haux_b y₂ x₁ x₂ hy hx h11.symm h21.symm h12.symm h22.symm hy2 hx1 hx2 hbc2
          · by_cases h4 : y₂ = b
            · subst h4
              rw [add_comm, wedge2_comm (Pi.single y₁ 1)]
              exact haux_b y₁ x₁ x₂ hy.symm hx h12.symm h22.symm h11.symm h21.symm hy1 hx1 hx2
                (by rwa [hpair])
            · -- Impossible: 4 distinct elements inside `{c, d, e}` of size 3!
              have hcard4 : ({x₁, x₂, y₁, y₂} : Finset (Fin 6)).card = 4 := by
                rw [Finset.card_insert_of_notMem (by simp [hx, h11, h12]),
                  Finset.card_insert_of_notMem (by simp [h21, h22]),
                  Finset.card_insert_of_notMem (by simp [hy]), Finset.card_singleton]
              have hsub : ({x₁, x₂, y₁, y₂} : Finset (Fin 6)) ⊆ {c, d, e} := by
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                rcases hz with rfl | rfl | rfl | rfl
                · exact hx1.resolve_left h1
                · exact hx2.resolve_left h2
                · exact hy1.resolve_left h3
                · exact hy2.resolve_left h4
              have hle := Finset.card_le_card hsub
              have hc3 : ({c, d, e} : Finset (Fin 6)).card ≤ 3 :=
                (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
                  ((Finset.card_insert_le _ _).trans (by simp)))
              omega
    obtain ⟨hpq1, hpq2, hpq3, hpq4⟩ := hdisjf
    exact haux p₁ p₂ q₁ q₂ hp12 hq12 hpq1 hpq2 hpq3 hpq4 hp1_in hp2_in hq1_in hq2_in
      hnb3.1 hnb4.1
  refine ⟨Pi.single 0 1 + Pi.single f 1, hv0f, ?_⟩
  rcases hpair_cases with hbd_ce | hbe_cd
  · refine ⟨Pi.single b 1 + Pi.single e 1, Pi.single c 1 + Pi.single d 1, ?_⟩
    rw [hcon_0f, add_assoc (wedge2 (Pi.single b 1) (Pi.single c 1) +
        wedge2 (Pi.single d 1) (Pi.single e 1)), hbd_ce]
    simp only [wedge2_add_left, wedge2_add_right]
    ext i j
    simp only [Matrix.add_apply, wedge2_apply]
    ring
  · refine ⟨Pi.single b 1 + Pi.single d 1, Pi.single c 1 + Pi.single e 1, ?_⟩
    rw [hcon_0f, add_assoc (wedge2 (Pi.single b 1) (Pi.single c 1) +
        wedge2 (Pi.single d 1) (Pi.single e 1)), hbe_cd]
    simp only [wedge2_add_left, wedge2_add_right]
    ext i j
    simp only [Matrix.add_apply, wedge2_apply]
    ring

/-- The minimal 6-variable cubic polynomial separating algebraic thickness from CP rank
(`main.tex` §4):
`f₃ = x₁ x₃ x₅ + x₁ x₃ x₆ + x₁ x₄ x₆ + x₂ x₃ x₆ + x₂ x₄ x₅` (0-indexed on `Fin 6`). -/
def separationExample : Tensor (ZMod 2) (Fin 6) (Fin 6) (Fin 6) :=
  tripleWedge (Pi.single 0 1) (Pi.single 2 1) (Pi.single 4 1) +
  tripleWedge (Pi.single 0 1) (Pi.single 2 1) (Pi.single 5 1) +
  tripleWedge (Pi.single 0 1) (Pi.single 3 1) (Pi.single 5 1) +
  tripleWedge (Pi.single 1 1) (Pi.single 2 1) (Pi.single 5 1) +
  tripleWedge (Pi.single 1 1) (Pi.single 3 1) (Pi.single 4 1)

theorem separationExample_isAltTensor : IsAltTensor separationExample :=
  ((((tripleWedge_isAltTensor _ _ _).add (tripleWedge_isAltTensor _ _ _)).add
    (tripleWedge_isAltTensor _ _ _)).add (tripleWedge_isAltTensor _ _ _)).add
    (tripleWedge_isAltTensor _ _ _)

/-- Explicit rank-3 CP decomposition of `separationExample` (`main.tex` §4):
`f₃ = x₁ x₃ x₅ + (x₁ + x₂)(x₃ + x₄) x₆ + x₂ x₄ (x₅ + x₆)`. -/
theorem separationExample_cpDecomp_three :
    separationExample =
      tripleWedge (Pi.single 0 1) (Pi.single 2 1) (Pi.single 4 1) +
      tripleWedge (Pi.single 0 1 + Pi.single 1 1) (Pi.single 2 1 + Pi.single 3 1) (Pi.single 5 1) +
      tripleWedge (Pi.single 1 1) (Pi.single 3 1) (Pi.single 4 1 + Pi.single 5 1) := by
  simp only [separationExample, tripleWedge_add_left, tripleWedge_add_mid, tripleWedge_add_right]
  funext i j k
  simp only [Pi.add_apply]
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination
    -(tripleWedge (Pi.single 1 1) (Pi.single 3 1) (Pi.single 5 1) i j k) * h2

private def twSingle6 (a b c i j k : Fin 6) : ZMod 2 :=
  (if i = a ∧ j = b ∧ k = c then 1 else 0) +
  (if i = a ∧ k = b ∧ j = c then 1 else 0) +
  (if j = a ∧ k = b ∧ i = c then 1 else 0) +
  (if j = a ∧ i = b ∧ k = c then 1 else 0) +
  (if k = a ∧ i = b ∧ j = c then 1 else 0) +
  (if k = a ∧ j = b ∧ i = c then 1 else 0)

private lemma tripleWedge_single6 (a b c i j k : Fin 6) :
    tripleWedge (Pi.single a 1) (Pi.single b 1) (Pi.single c 1) i j k =
      twSingle6 a b c i j k := by
  have hprod : ∀ x y z : Fin 6,
      (Pi.single a (1 : ZMod 2) : Fin 6 → ZMod 2) x *
        (Pi.single b (1 : ZMod 2) : Fin 6 → ZMod 2) y *
        (Pi.single c (1 : ZMod 2) : Fin 6 → ZMod 2) z =
        if x = a ∧ y = b ∧ z = c then 1 else 0 := fun x y z ↦ by
    simp only [Pi.single_apply]
    split_ifs <;> simp_all
  rw [tripleWedge_apply, twSingle6, hprod, hprod, hprod, hprod, hprod, hprod]

private def sepEntry (i j k : Fin 6) : ZMod 2 :=
  twSingle6 0 2 4 i j k + twSingle6 0 2 5 i j k + twSingle6 0 3 5 i j k +
    twSingle6 1 2 5 i j k + twSingle6 1 3 4 i j k

private lemma separationExample_eq_sepEntry (i j k : Fin 6) :
    separationExample i j k = sepEntry i j k := by
  simp only [separationExample, Pi.add_apply, tripleWedge_single6, sepEntry]

private def bitVec6 (m : Fin 64) (i : Fin 6) : ZMod 2 :=
  ((m.val >>> i.val) % 2 : ℕ)

private lemma exists_bitVec6_eq (v : Fin 6 → ZMod 2) :
    ∃ m : Fin 64, bitVec6 m = v := by
  have h0 := ZMod.val_lt (v 0)
  have h1 := ZMod.val_lt (v 1)
  have h2 := ZMod.val_lt (v 2)
  have h3 := ZMod.val_lt (v 3)
  have h4 := ZMod.val_lt (v 4)
  have h5 := ZMod.val_lt (v 5)
  let k : ℕ :=
    (v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val + 16 * (v 4).val + 32 * (v 5).val
  have hk : k < 64 := by omega
  refine ⟨⟨k, hk⟩, ?_⟩
  funext i
  fin_cases i
  · simp only [bitVec6, Nat.shiftRight_eq_div_pow]
    have hdiv : k / 2 ^ 0 % 2 = (v 0).val := by omega
    rw [hdiv, ZMod.natCast_zmod_val]; rfl
  · simp only [bitVec6, Nat.shiftRight_eq_div_pow]
    have hdiv : k / 2 ^ 1 % 2 = (v 1).val := by omega
    rw [hdiv, ZMod.natCast_zmod_val]; rfl
  · simp only [bitVec6, Nat.shiftRight_eq_div_pow]
    have hdiv : k / 2 ^ 2 % 2 = (v 2).val := by omega
    rw [hdiv, ZMod.natCast_zmod_val]; rfl
  · simp only [bitVec6, Nat.shiftRight_eq_div_pow]
    have hdiv : k / 2 ^ 3 % 2 = (v 3).val := by omega
    rw [hdiv, ZMod.natCast_zmod_val]; rfl
  · simp only [bitVec6, Nat.shiftRight_eq_div_pow]
    have hdiv : k / 2 ^ 4 % 2 = (v 4).val := by omega
    rw [hdiv, ZMod.natCast_zmod_val]; rfl
  · simp only [bitVec6, Nat.shiftRight_eq_div_pow]
    have hdiv : k / 2 ^ 5 % 2 = (v 5).val := by omega
    rw [hdiv, ZMod.natCast_zmod_val]; rfl

/-- Every nonzero contraction of `separationExample` has a nonvanishing 4-Pfaffian (rank 4 > 2). -/
theorem separationExample_pfaff4_ne_zero :
    ∀ v : Fin 6 → ZMod 2, v ≠ 0 →
      ∃ i j k l : Fin 6, pfaff4 (contract1 v separationExample) i j k l ≠ 0 := by
  have hdec : ∀ m : Fin 64, m ≠ 0 →
      ∃ i j k l : Fin 6,
        (let M : Fin 6 → Fin 6 → ZMod 2 := fun a b ↦
          ∑ r : Fin 6, bitVec6 m r * sepEntry r a b
         M i j * M k l + M i k * M j l + M i l * M j k) ≠ 0 := by
    decide
  intro v hv
  obtain ⟨m, rfl⟩ := exists_bitVec6_eq v
  have hm0 : m ≠ 0 := by
    rintro rfl
    apply hv
    funext i; fin_cases i <;> decide
  obtain ⟨i, j, k, l, hne⟩ := hdec m hm0
  refine ⟨i, j, k, l, ?_⟩
  simpa only [pfaff4, contract1_apply, separationExample_eq_sepEntry] using hne

/-- `separationExample` cannot have any nonzero contraction of alternating rank `≤ 2`. -/
theorem separationExample_no_rank2_contraction :
    ¬ ∃ v : Fin 6 → ZMod 2, v ≠ 0 ∧
      ∃ p q : Fin 6 → ZMod 2, contract1 v separationExample = wedge2 p q := by
  rintro ⟨v, hv, p, q, hcon⟩
  obtain ⟨i, j, k, l, hne⟩ := separationExample_pfaff4_ne_zero v hv
  rw [hcon, pfaff4_wedge2] at hne
  exact hne rfl

/-- Exact CP rank of `separationExample` is 3 (`main.tex` §4). -/
theorem separationExample_cpRank_eq_three : cpRank separationExample = 3 := by
  have hle : HasCPRank 3 separationExample := by
    rw [hasCPRank_iff]
    refine ⟨⟨[⟨Pi.single 0 1, Pi.single 2 1, Pi.single 4 1⟩,
              ⟨Pi.single 0 1 + Pi.single 1 1, Pi.single 2 1 + Pi.single 3 1, Pi.single 5 1⟩,
              ⟨Pi.single 1 1, Pi.single 3 1, Pi.single 4 1 + Pi.single 5 1⟩], ?_⟩, le_rfl⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      CPTerm.toTripleWedge_eq]
    rw [separationExample_cpDecomp_three, add_assoc]
  apply le_antisymm (cpRank_le_of_hasCPRank hle)
  apply le_cpRank_of_forall_not_hasCPRank ⟨3, hle⟩
  intro m hm hrank
  have h2 : HasCPRank 2 separationExample := hrank.mono (by omega)
  exact separationExample_no_rank2_contraction (exists_rank2_contraction_of_hasCPRank_two h2)

/-- `separationExample` has 5 cubic monomials in the standard basis (`main.tex` §4). -/
theorem separationExample_monomialCount : monomialCount separationExample = 5 := by
  have hfilt : cubicSupport separationExample =
      Finset.univ.filter fun t : Fin 6 × Fin 6 × Fin 6 ↦
        t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ sepEntry t.1 t.2.1 t.2.2 = 1 := by
    ext t
    simp only [cubicSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      separationExample_eq_sepEntry]
  rw [monomialCount, hfilt]
  decide

/-- Exact algebraic thickness of `separationExample` is 5: no `GL(6, 2)` basis change reduces
its cubic monomial count below 5 (`main.tex` §4). -/
theorem separationExample_algebraicThickness_eq_five :
    algebraicThickness separationExample = 5 := by
  have hmem5 : 5 ∈ { m : ℕ | ∃ E : Matrix.GeneralLinearGroup (Fin 6) (ZMod 2),
      monomialCount (actGL E.val separationExample) = m } :=
    ⟨1, by rw [Units.val_one, actGL_one, separationExample_monomialCount]⟩
  apply le_antisymm (Nat.sInf_le hmem5)
  apply le_csInf ⟨5, hmem5⟩
  rintro m ⟨E, rfl⟩
  by_contra hlt
  have hle4 : monomialCount (actGL E.val separationExample) ≤ 4 := by omega
  obtain ⟨v, hv, p, q, hcon⟩ :=
    exists_rank2_contraction_of_monomialCount_le_four
      (actGL_isAltTensor E.val separationExample_isAltTensor) hle4
  -- Pull back `contract1 v (actGL E S) = wedge2 p q` along `E⁻¹`.
  have hEv_ne : E.val *ᵥ v ≠ 0 := by
    intro h0
    apply hv
    have := congrArg ((E⁻¹).val *ᵥ ·) h0
    simpa [Matrix.mulVec_mulVec] using this
  have hpull : contract1 (E.val *ᵥ v) separationExample =
      wedge2 (((E⁻¹).val)ᵀ *ᵥ p) (((E⁻¹).val)ᵀ *ᵥ q) := by
    rw [← congruence_wedge2, ← hcon, contract1_actGL]
    have hR : E.val * (E⁻¹).val = 1 := by simp
    have hL : ((E⁻¹).val)ᵀ * E.valᵀ = 1 := by
      rw [← Matrix.transpose_mul, hR, Matrix.transpose_one]
    symm
    calc
      ((E⁻¹).val)ᵀ * (E.valᵀ * contract1 (E.val *ᵥ v) separationExample * E.val) * (E⁻¹).val
          = (((E⁻¹).val)ᵀ * E.valᵀ) * contract1 (E.val *ᵥ v) separationExample *
              (E.val * (E⁻¹).val) := by simp only [Matrix.mul_assoc]
      _ = contract1 (E.val *ᵥ v) separationExample := by rw [hL, hR, Matrix.one_mul, Matrix.mul_one]
  exact separationExample_no_rank2_contraction ⟨E.val *ᵥ v, hEv_ne, _, _, hpull⟩

/-- Strict separation between CP rank and algebraic thickness (`main.tex` §4):
`r_cp(f₃) = 3 < 5 = algebraicThickness(f₃)`. -/
theorem cpRank_lt_algebraicThickness_separationExample :
    cpRank separationExample < algebraicThickness separationExample := by
  rw [separationExample_cpRank_eq_three, separationExample_algebraicThickness_eq_five]
  omega

end Papers.arxiv_2602_15285
