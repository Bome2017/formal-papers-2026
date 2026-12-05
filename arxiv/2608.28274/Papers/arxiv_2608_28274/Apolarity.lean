module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Li, Li Tie, Peng Wang, Zihan Liu, "An
   algebraic proof of Colombo's difference-power determinant conjecture", arXiv:2608.28274 (v1),
   https://arxiv.org/abs/2608.28274. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_28274.Defs

import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Apolar Identities, Vandermonde Independence, and Examples

Formalization of Section 2 of `arXiv:2608.28274v1`: the normalized apolar pairing on pure powers
`\langle L_u^d, L_v^d \rangle_d = (v - u)^d`, the evaluation identity
`\langle L_t^d, F \rangle_d = F(-t, 1)`, Vandermonde linear independence of `d`-th powers of
distinct affine and projective real linear forms (`m \le d + 1`), and the worked examples for
`\tau(F)` and real Waring length `L_{\mathbb{R}}(F)`.

## Main declarations

- `Papers.«arxiv-2608.28274».apolarPairing_affineLinearForm_pow`: pure-power pairing
  `\langle L_u^d, L_v^d \rangle_d = (v - u)^d`.
- `Papers.«arxiv-2608.28274».eval_neg_one_eq_dehomogenizeY`: `F(-t, 1) = F(x, 1)(-t)`.
- `Papers.«arxiv-2608.28274».apolarPairing_affineLinearForm_pow_left`: evaluation identity
  `\langle L_t^d, F \rangle_d = F(-t, 1)`.
- `Papers.«arxiv-2608.28274».linearIndependent_affineLinearForm_pow`: linear independence of
  `L_{t_1}^d, \dots, L_{t_m}^d` for pairwise distinct `t_j` and `m \le d + 1`.
- `Papers.«arxiv-2608.28274».binNormCoeff_linearForm_pow`: normalized coordinates of
  `(\alpha X + \beta Y)^d`.
- `Papers.«arxiv-2608.28274».linearIndependent_linearForm_pow`: projective linear independence of
  `(\alpha_j X + \beta_j Y)^d` for pairwise nonproportional nonzero linear forms (`m \le d + 1`).
- `Papers.«arxiv-2608.28274».example_X_sq_sub_Y_sq`: `\tau(X^2 - Y^2) = 2` and
  `L_{\mathbb{R}}(X^2 - Y^2) = 2`.
- `Papers.«arxiv-2608.28274».example_X_sq_add_Y_sq`: `\tau(X^2 + Y^2) = 0` and
  `L_{\mathbb{R}}(X^2 + Y^2) = 2`.
- `Papers.«arxiv-2608.28274».example_homogenize_x_sq_sub_one`: `\tau((x^2 - 1)^{[3]}) = 3` and
  `L_{\mathbb{R}}((x^2 - 1)^{[3]}) = 3`.
- `Papers.«arxiv-2608.28274».remark_multiplicity_example`: `\tau((X - Y)^2 (X + Y)) = 3`.

## Source correspondence

`main.tex` (`arXiv:2608.28274v1`, Section 2):
- Example `\label{ex:tau-length}` and equation `\eqref{eq:homogenization}`:
  `example_X_sq_sub_Y_sq`, `example_X_sq_add_Y_sq`, `example_homogenize_x_sq_sub_one`.
- Lemma `\label{lem:apolar-identities}` (`\eqref{eq:pure-power-pairing}`, `\eqref{eq:evaluation}`):
  `apolarPairing_affineLinearForm_pow`, `apolarPairing_affineLinearForm_pow_left`.
- Lemma `\label{lem:pure-power-independence}`: `linearIndependent_affineLinearForm_pow`,
  `linearIndependent_linearForm_pow`.
- Remark `\label{rem:multiplicity}`: `remark_multiplicity_example`.
-/

public section

namespace Papers.arxiv_2608_28274

open MvPolynomial

/-! ### 1. Pure-Power Pairing and Evaluation Identity -/

/-- Pure-power apolar pairing `\langle L_u^d, L_v^d \rangle_d = (v - u)^d`. -/
theorem apolarPairing_affineLinearForm_pow (d : ℕ) (u v : ℝ) :
    apolarPairing d (affineLinearForm u ^ d) (affineLinearForm v ^ d) = (v - u) ^ d := by
  rw [apolarPairing_def]
  have hsum :
      ∑ a ∈ Finset.range (d + 1),
        (-1 : ℝ) ^ a * (Nat.choose d a : ℝ) * binNormCoeff d a (affineLinearForm u ^ d) *
          binNormCoeff d (d - a) (affineLinearForm v ^ d) =
      ∑ a ∈ Finset.range (d + 1),
        (-u) ^ a * v ^ (d - a) * (Nat.choose d a : ℝ) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have had : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [binNormCoeff_affineLinearForm_pow u had,
      binNormCoeff_affineLinearForm_pow v (Nat.sub_le d a), neg_pow]
    ring
  rw [hsum, ← add_pow (-u) v d, neg_add_eq_sub]

/-- Evaluation `F(-t, 1)` matches evaluating the dehomogenization `F(x, 1)` at `-t`. -/
theorem eval_neg_one_eq_dehomogenizeY (F : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    eval ![-t, 1] F = (dehomogenizeY F).eval (-t) := by
  rw [eval_dehomogenizeY]
  refine congrArg (fun g ↦ eval g F) ?_
  ext i
  fin_cases i <;> rfl

/-- Evaluation identity `\langle L_t^d, F \rangle_d = F(-t, 1)` for `F` homogeneous of degree
`d`. -/
theorem apolarPairing_affineLinearForm_pow_left {d : ℕ} (t : ℝ) {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) :
    apolarPairing d (affineLinearForm t ^ d) F = eval ![-t, 1] F := by
  rw [apolarPairing_def]
  have hsum :
      ∑ a ∈ Finset.range (d + 1),
        (-1 : ℝ) ^ a * (Nat.choose d a : ℝ) * binNormCoeff d a (affineLinearForm t ^ d) *
          binNormCoeff d (d - a) F =
      ∑ b ∈ Finset.range (d + 1),
        (Nat.choose d b : ℝ) * binNormCoeff d b F * (-t) ^ (d - b) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hbd : b ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    simp only [Nat.add_sub_cancel]
    rw [Nat.sub_sub_self hbd, Nat.choose_symm hbd,
      binNormCoeff_affineLinearForm_pow t (Nat.sub_le d b), neg_pow]
    ring
  rw [hsum]
  conv_rhs => rw [eq_sum_binNormCoeff hF]
  simp only [map_sum, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_pow, mul_one]

/-! ### 2. Vandermonde Linear Independence of Pure Powers -/

/-- For `m ≤ d + 1` and pairwise distinct real numbers `t_1, \dots, t_m`, the `d`-th powers
`L_{t_1}^d, \dots, L_{t_m}^d` are linearly independent over `\mathbb{R}`. -/
theorem linearIndependent_affineLinearForm_pow {m d : ℕ} (hm : m ≤ d + 1) {t : Fin m → ℝ}
    (ht : Function.Injective t) :
    LinearIndependent ℝ (fun j : Fin m ↦ affineLinearForm (t j) ^ d) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hmul : (Matrix.vandermonde t).transpose.mulVec g = 0 := by
    ext a
    have had : a.1 ≤ d := by omega
    have hcoeff := congrArg (binNormCoeff d a.1) hg
    rw [binNormCoeff_zero] at hcoeff
    have hsum : binNormCoeff d a.1 (∑ j : Fin m, g j • (affineLinearForm (t j) ^ d)) =
        ∑ j : Fin m, g j * binNormCoeff d a.1 (affineLinearForm (t j) ^ d) := by
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simp
      | insert j s hj ih => simp [Finset.sum_insert hj, ih]
    rw [hsum] at hcoeff
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply]
    convert hcoeff using 2 with j
    rw [binNormCoeff_affineLinearForm_pow (t j) had, mul_comm]
  have hdet : (Matrix.vandermonde t).transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr ht
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul)

/-- In the binomially normalized monomial basis, the `a`-th coordinate of
`(\alpha X + \beta Y)^d` is `\alpha^{d - a} \beta^a` for `a ≤ d`. -/
theorem binNormCoeff_linearForm_pow (v : Fin 2 → ℝ) {d a : ℕ} (had : a ≤ d) :
    binNormCoeff d a (linearForm v ^ d) = v 0 ^ (d - a) * v 1 ^ a := by
  have hlin : linearForm v = C (v 0) * X 0 + C (v 1) * X 1 := by
    simp [linearForm_def, Fin.sum_univ_two]
  rw [binNormCoeff_def, hlin, add_comm, add_pow]
  simp only [coeff_sum, mul_pow, ← C_pow]
  have hchoose : (Nat.choose d a : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos had).ne'
  rw [Finset.sum_eq_single a]
  · have hre : C (v 1 ^ a) * X (1 : Fin 2) ^ a * (C (v 0 ^ (d - a)) * X 0 ^ (d - a)) *
        (Nat.choose d a : MvPolynomial (Fin 2) ℝ) =
        C (v 0 ^ (d - a) * v 1 ^ a * (Nat.choose d a : ℝ)) * (X 0 ^ (d - a) * X 1 ^ a) := by
      rw [map_mul, map_mul, map_natCast]
      ring
    rw [hre, coeff_C_mul, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
      ← binaryMonom_def, coeff_monomial]
    simp [mul_div_cancel_right₀ _ hchoose]
  · intro b _ hne
    have hre : C (v 1 ^ b) * X (1 : Fin 2) ^ b * (C (v 0 ^ (d - b)) * X 0 ^ (d - b)) *
        (Nat.choose d b : MvPolynomial (Fin 2) ℝ) =
        C (v 0 ^ (d - b) * v 1 ^ b * (Nat.choose d b : ℝ)) * (X 0 ^ (d - b) * X 1 ^ b) := by
      rw [map_mul, map_mul, map_natCast]
      ring
    rw [hre, coeff_C_mul, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
      ← binaryMonom_def, coeff_monomial]
    have hne' : binaryMonom d b ≠ binaryMonom d a := by
      intro heq
      exact hne (by simpa using congrArg (fun m : Fin 2 →₀ ℕ ↦ m 1) heq)
    simp [hne']
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le had)) hnot

/-- Projective Vandermonde independence: for `m ≤ d + 1` and pairwise nonproportional nonzero
vectors `v_1, \dots, v_m \in \mathbb{R}^2 \setminus \{0\}`, the `d`-th powers
`(\alpha_j X + \beta_j Y)^d` are linearly independent over `\mathbb{R}`. -/
theorem linearIndependent_linearForm_pow {m d : ℕ} (hm : m ≤ d + 1)
    {v : Fin m → (Fin 2 → ℝ)} (hv : ∀ j, v j ≠ 0)
    (hpair : ∀ i j, i ≠ j → v i 0 * v j 1 ≠ v j 0 * v i 1) :
    LinearIndependent ℝ (fun j : Fin m ↦ linearForm (v j) ^ d) := by
  let bad : Finset ℝ := Finset.univ.image fun j : Fin m ↦ -(v j 0 / v j 1)
  obtain ⟨c, _, hc⟩ := (Set.infinite_univ (α := ℝ)).exists_notMem_finset bad
  have hw0 : ∀ j : Fin m, v j 0 + c * v j 1 ≠ 0 := by
    intro j hzero
    by_cases hv1 : v j 1 = 0
    · apply hv j
      ext i
      fin_cases i
      · simpa [hv1] using hzero
      · exact hv1
    · apply hc
      refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
      field_simp [hv1]
      linarith
  let w : Fin m → (Fin 2 → ℝ) := fun j ↦ ![v j 0 + c * v j 1, v j 1]
  let t : Fin m → ℝ := fun j ↦ w j 1 / w j 0
  have ht : Function.Injective t := by
    intro i j hij
    by_contra hne
    have hwi : w i 0 ≠ 0 := hw0 i
    have hwj : w j 0 ≠ 0 := hw0 j
    have hcross : w i 1 * w j 0 = w j 1 * w i 0 := (div_eq_div_iff hwi hwj).mp hij
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one] at hcross
    exact hpair i j hne (by linarith)
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let φ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
    aeval ![X 0, C c * X 0 + X 1]
  have hφ_lin : ∀ j : Fin m, φ (linearForm (v j)) = C (w j 0) * affineLinearForm (t j) := by
    intro j
    have hwi : w j 0 ≠ 0 := hw0 j
    simp only [φ, linearForm_def, Fin.sum_univ_two, map_add, map_mul, aeval_C,
      MvPolynomial.algebraMap_eq, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      affineLinearForm_eq, t]
    have hdiv : C (w j 0) * (C (w j 1 / w j 0) * (X 1 : MvPolynomial (Fin 2) ℝ)) =
        C (v j 1) * X 1 := by
      rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hwi]
      rfl
    have hleft : C (v j 0) * (X 0 : MvPolynomial (Fin 2) ℝ) + C (v j 1) * (C c * X 0 + X 1) =
        C (w j 0) * X 0 + C (v j 1) * X 1 := by
      simp only [w, Matrix.cons_val_zero, map_add, map_mul]
      ring
    rw [hleft, ← hdiv, mul_add]
  have hφ_sum : ∑ j : Fin m, (g j * w j 0 ^ d) • (affineLinearForm (t j) ^ d) = 0 := by
    have h0 := congrArg φ hg
    rw [map_zero, map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      (g j * w j 0 ^ d) • (affineLinearForm (t j) ^ d) =
          C (g j * w j 0 ^ d) * (affineLinearForm (t j) ^ d) := by
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
      _ = C (g j) * (C (w j 0) * affineLinearForm (t j)) ^ d := by
        rw [map_mul, map_pow, mul_pow, mul_assoc]
      _ = φ (g j • linearForm (v j) ^ d) := by
        rw [← hφ_lin j, Algebra.smul_def, map_mul, map_pow, AlgHom.commutes,
          MvPolynomial.algebraMap_eq]
  have hlin := (Fintype.linearIndependent_iff.mp (linearIndependent_affineLinearForm_pow hm ht))
    (fun j ↦ g j * w j 0 ^ d) hφ_sum
  intro j
  exact (mul_eq_zero.mp (hlin j)).resolve_right (pow_ne_zero d (hw0 j))

/-! ### 3. Worked Examples and Multiplicity Remark -/

private lemma roots_X_sq_sub_one_card :
    (Polynomial.X ^ 2 - 1 : Polynomial ℝ).roots.card = 2 := by
  have hfac : (Polynomial.X ^ 2 - 1 : Polynomial ℝ) =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (-1)) := by
    simp only [map_one, map_neg]
    ring
  have hne : (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (-1) : Polynomial ℝ) ≠
      0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) (Polynomial.X_sub_C_ne_zero (-1))
  rw [hfac, Polynomial.roots_mul hne, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp

private lemma natDegree_X_sq_sub_one :
    (Polynomial.X ^ 2 - 1 : Polynomial ℝ).natDegree = 2 := by
  rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]

/-- Worked example for `F = X^2 - Y^2`: `\tau(F) = 2` and `L_{\mathbb{R}}(F) = 2`. -/
theorem example_X_sq_sub_Y_sq :
    let F : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 - X 1 ^ 2
    realFactorCount F = 2 ∧ realWaringLength F 2 = 2 := by
  intro F
  have hF_hom : F.IsHomogeneous 2 :=
    (isHomogeneous_X_pow (0 : Fin 2) 2).sub (isHomogeneous_X_pow (1 : Fin 2) 2)
  have hF_ne : F ≠ 0 := by
    intro h0
    have hev := congrArg (eval ![1, 0]) h0
    simp [F] at hev
  have hdeh : dehomogenizeY F = Polynomial.X ^ 2 - 1 := by
    rw [dehomogenizeY_def]
    simp [F]
  refine ⟨?_, ?_⟩
  · rw [realFactorCount_eq_of_isHomogeneous hF_hom hF_ne, hdeh, natDegree_X_sq_sub_one,
      roots_X_sq_sub_one_card]
  · rw [realWaringLength_def]
    refine le_antisymm ?_ ((le_waringRank_iff hF_hom).mpr fun r ⟨α, v, _, heq⟩ ↦ ?_)
    · rw [← realWaringLength_def]
      refine realWaringLength_le_of_sum ![1, -1] ![![1, 0], ![0, 1]]
        (fun i ↦ by
          fin_cases i
          · intro h; exact one_ne_zero (congrFun h 0)
          · intro h; exact one_ne_zero (congrFun h 1)) ?_
      simp [F, Fin.sum_univ_two, linearForm_def, sub_eq_add_neg]
    · by_contra hlt
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
      · simp only [Finset.univ_eq_empty, Finset.sum_empty] at heq
        exact hF_ne heq
      · simp only [Fin.sum_univ_one, linearForm_def, Fin.sum_univ_two] at heq
        have h10 := congrArg (eval ![1, 0]) heq
        have h11 := congrArg (eval ![1, 1]) heq
        have h1m1 := congrArg (eval ![1, -1]) heq
        simp only [F, map_sub, map_mul, map_pow, map_add, eval_C, eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero] at h10 h11 h1m1
        have ha : α 0 ≠ 0 := fun ha0 ↦ by simp [ha0] at h10
        have hv11 : v 0 0 + v 0 1 = 0 :=
          eq_zero_of_pow_eq_zero
            ((mul_eq_zero.mp (by linarith : α 0 * (v 0 0 + v 0 1) ^ 2 = 0)).resolve_left ha)
        have hv1m1 : v 0 0 + v 0 1 * -1 = 0 :=
          eq_zero_of_pow_eq_zero
            ((mul_eq_zero.mp (by linarith : α 0 * (v 0 0 + v 0 1 * -1) ^ 2 = 0)).resolve_left ha)
        have hv0 : v 0 0 = 0 := by linarith
        simp [hv0] at h10

/-- Worked example for `G = X^2 + Y^2`: `\tau(G) = 0` and `L_{\mathbb{R}}(G) = 2`. -/
theorem example_X_sq_add_Y_sq :
    let G : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 + X 1 ^ 2
    realFactorCount G = 0 ∧ realWaringLength G 2 = 2 := by
  intro G
  have hG_hom : G.IsHomogeneous 2 :=
    (isHomogeneous_X_pow (0 : Fin 2) 2).add (isHomogeneous_X_pow (1 : Fin 2) 2)
  have hG_ne : G ≠ 0 := by
    intro h0
    have hev := congrArg (eval ![1, 0]) h0
    simp [G] at hev
  have hdeh : dehomogenizeY G = Polynomial.X ^ 2 + 1 := by
    simp [G]
  have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial ℝ).natDegree = 2 := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_add_C]
  have hroots : (Polynomial.X ^ 2 + 1 : Polynomial ℝ).roots = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    have hev := (Polynomial.mem_roots_iff_aeval_eq_zero (by
      intro h0
      have h0' := congrArg (fun p : Polynomial ℝ ↦ p.eval 0) h0
      simp at h0')).mp hr
    simp only [map_add, map_pow, Polynomial.aeval_X, map_one] at hev
    nlinarith [sq_nonneg r]
  refine ⟨?_, ?_⟩
  · rw [realFactorCount_eq_of_isHomogeneous hG_hom hG_ne, hdeh, hdeg, hroots,
      Nat.sub_self, zero_add, Multiset.card_zero]
  · rw [realWaringLength_def]
    refine le_antisymm ?_ ((le_waringRank_iff hG_hom).mpr fun r ⟨α, v, _, heq⟩ ↦ ?_)
    · rw [← realWaringLength_def]
      refine realWaringLength_le_of_sum ![1, 1] ![![1, 0], ![0, 1]]
        (fun i ↦ by
          fin_cases i
          · intro h; exact one_ne_zero (congrFun h 0)
          · intro h; exact one_ne_zero (congrFun h 1)) ?_
      simp [G, Fin.sum_univ_two, linearForm_def]
    · by_contra hlt
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
      · simp only [Finset.univ_eq_empty, Finset.sum_empty] at heq
        exact hG_ne heq
      · simp only [Fin.sum_univ_one, linearForm_def, Fin.sum_univ_two] at heq
        have h10 := congrArg (eval ![1, 0]) heq
        have horth := congrArg (eval ![-v 0 1, v 0 0]) heq
        simp only [G, map_add, map_mul, map_pow, eval_C, eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero] at h10 horth
        have hsq : (-v 0 1) ^ 2 + v 0 0 ^ 2 = 0 := by
          have hlin0 : v 0 0 * -v 0 1 + v 0 1 * v 0 0 = 0 := by ring
          rw [hlin0] at horth
          simpa using horth
        have hv0 : v 0 0 = 0 := by nlinarith [sq_nonneg (v 0 0), sq_nonneg (v 0 1)]
        simp [hv0] at h10

private lemma real_cube_injective {a b : ℝ} (h : a ^ 3 = b ^ 3) : a = b := by
  have hfac : (a - b) * ((a + b / 2) ^ 2 + 3 / 4 * b ^ 2) = 0 := by linarith [h]
  rcases mul_eq_zero.mp hfac with hab | hquad
  · exact sub_eq_zero.mp hab
  · have hb : b = 0 := by nlinarith [sq_nonneg (a + b / 2), sq_nonneg b]
    have ha : a = 0 := by nlinarith [sq_nonneg (a + b / 2), hb]
    rw [ha, hb]

/-- Worked example for `p(x) = x^2 - 1` homogenized in degree `3`: `\tau(p^{[3]}) = 3` and
`L_{\mathbb{R}}(p^{[3]}) = 3`. -/
theorem example_homogenize_x_sq_sub_one :
    let F := (Polynomial.X ^ 2 - 1 : Polynomial ℝ).homogenize 3
    realFactorCount F = 3 ∧ realWaringLength F 3 = 3 := by
  intro F
  have hF_hom : F.IsHomogeneous 3 := Polynomial.isHomogeneous_homogenize _
  have hdeh : dehomogenizeY F = Polynomial.X ^ 2 - 1 := by
    rw [dehomogenizeY_def]
    exact Polynomial.aeval_homogenize_X_one _ (by rw [natDegree_X_sq_sub_one]; norm_num)
  have hF_ne : F ≠ 0 := by
    intro h0
    have h1 := congrArg dehomogenizeY h0
    rw [hdeh, dehomogenizeY_zero] at h1
    have h2 := congrArg (fun p : Polynomial ℝ ↦ p.eval 0) h1
    simp at h2
  have hF_eq : F = X 0 ^ 2 * X 1 - X 1 ^ 3 := by
    dsimp [F]
    rw [Polynomial.homogenize_sub, Polynomial.homogenize_X_pow (by decide : 2 ≤ 3),
      Polynomial.homogenize_one]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [realFactorCount_eq_of_isHomogeneous hF_hom hF_ne, hdeh, natDegree_X_sq_sub_one,
      roots_X_sq_sub_one_card]
  · rw [realWaringLength_def]
    refine le_antisymm ?_ ((le_waringRank_iff hF_hom).mpr fun r ⟨α, v, hv, heq⟩ ↦ ?_)
    · rw [← realWaringLength_def]
      refine realWaringLength_le_of_sum ![1 / 6, -(1 / 6), -(4 / 3)]
        ![![1, 1], ![1, -1], ![0, 1]]
        (fun i ↦ by
          fin_cases i
          · intro h; exact one_ne_zero (congrFun h 0)
          · intro h; exact one_ne_zero (congrFun h 0)
          · intro h; exact one_ne_zero (congrFun h 1)) ?_
      rw [hF_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons,
        linearForm_def, Fin.sum_univ_two, map_neg, map_one, one_mul, neg_mul, map_zero, zero_mul,
        zero_add]
      have hdiff : ((X 0 + X 1 : MvPolynomial (Fin 2) ℝ) ^ 3 - (X 0 + -X 1) ^ 3) =
          C 6 * (X 0 ^ 2 * X 1) + C 2 * X 1 ^ 3 := by
        rw [map_ofNat, map_ofNat]
        ring
      calc
        (X 0 ^ 2 * X 1 - X 1 ^ 3 : MvPolynomial (Fin 2) ℝ) =
            C (1 / 6 * 6 : ℝ) * (X 0 ^ 2 * X 1) + C (1 / 6 * 2 - 4 / 3 : ℝ) * X 1 ^ 3 := by
          norm_num
          rw [sub_eq_add_neg]
        _ = C (1 / 6 : ℝ) * (C 6 * (X 0 ^ 2 * X 1) + C 2 * X 1 ^ 3) +
              -(C (4 / 3 : ℝ) * X 1 ^ 3) := by
          rw [map_sub, map_mul, map_mul]
          ring
        _ = C (1 / 6 : ℝ) * (X 0 + X 1) ^ 3 + -(C (1 / 6 : ℝ) * (X 0 + -X 1) ^ 3) +
              -(C (4 / 3 : ℝ) * X 1 ^ 3) := by
          rw [← hdiff]
          ring
    · by_contra hlt
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
      · simp only [Finset.univ_eq_empty, Finset.sum_empty] at heq
        exact hF_ne heq
      · simp only [Fin.sum_univ_one, linearForm_def, Fin.sum_univ_two] at heq
        have h01 := congrArg (eval ![0, 1]) heq
        have h10 := congrArg (eval ![1, 0]) heq
        have h11 := congrArg (eval ![1, 1]) heq
        simp only [hF_eq, map_sub, map_mul, map_pow, map_add, eval_C, eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero,
          zero_add] at h01 h10 h11
        norm_num at h01 h10 h11
        have ha : α 0 ≠ 0 := fun ha0 ↦ by simp [ha0] at h01
        have hv0 : v 0 0 = 0 := h10.resolve_left ha
        rw [hv0, zero_add] at h11
        have hv1 : v 0 1 = 0 := h11.resolve_left ha
        simp [hv1] at h01
      · simp only [Fin.sum_univ_two, linearForm_def] at heq
        have h01 := congrArg (eval ![0, 1]) heq
        have h10 := congrArg (eval ![1, 0]) heq
        have h11 := congrArg (eval ![1, 1]) heq
        simp only [hF_eq, map_sub, map_mul, map_pow, map_add, eval_C, eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero,
          zero_add] at h01 h10 h11
        norm_num at h01 h10 h11
        have h1 : α 0 * v 0 0 ^ 3 = -α 1 * v 1 0 ^ 3 := by linear_combination -h10
        have h11' : α 0 * (v 0 0 + v 0 1) ^ 3 = -α 1 * (v 1 0 + v 1 1) ^ 3 := by
          linear_combination -h11
        have ha0 : α 0 ≠ 0 := by
          intro ha0
          rw [ha0, zero_mul, zero_add] at h01 h10 h11
          norm_num at h10 h11
          have ha1 : α 1 ≠ 0 := fun ha1 ↦ by simp [ha1] at h01
          have hv10 : v 1 0 = 0 := h10.resolve_left ha1
          rw [hv10, zero_add] at h11
          have hv11 : v 1 1 = 0 := h11.resolve_left ha1
          simp [hv11] at h01
        have hdet : v 0 0 * v 1 1 - v 0 1 * v 1 0 ≠ 0 := by
          intro hdet0
          have hprop : v 0 0 * v 1 1 = v 0 1 * v 1 0 := sub_eq_zero.mp hdet0
          have hcub : (α 0 * v 0 0 ^ 3 + α 1 * v 1 0 ^ 3) * v 1 1 ^ 3 =
              (α 0 * v 0 1 ^ 3 + α 1 * v 1 1 ^ 3) * v 1 0 ^ 3 := by
            calc
              (α 0 * v 0 0 ^ 3 + α 1 * v 1 0 ^ 3) * v 1 1 ^ 3 =
                  α 0 * (v 0 0 * v 1 1) ^ 3 + α 1 * v 1 0 ^ 3 * v 1 1 ^ 3 := by ring
              _ = α 0 * (v 0 1 * v 1 0) ^ 3 + α 1 * v 1 0 ^ 3 * v 1 1 ^ 3 := by rw [hprop]
              _ = (α 0 * v 0 1 ^ 3 + α 1 * v 1 1 ^ 3) * v 1 0 ^ 3 := by ring
          rw [← h10, ← h01] at hcub
          simp only [zero_mul, neg_mul, one_mul, zero_eq_neg] at hcub
          have hv10 : v 1 0 = 0 := eq_zero_of_pow_eq_zero hcub
          have hv11 : v 1 1 ≠ 0 := by
            intro hv11
            apply hv 1
            ext i
            fin_cases i <;> simp [hv10, hv11]
          have hv00 : v 0 0 = 0 := by
            have hmul0 : v 0 0 * v 1 1 = 0 := by simp [hprop, hv10]
            exact (mul_eq_zero.mp hmul0).resolve_right hv11
          rw [hv00, hv10, zero_add, zero_add, ← h01] at h11
          norm_num at h11
        have heq1 : ((v 0 0 + v 0 1) * v 1 0) ^ 3 = (v 0 0 * (v 1 0 + v 1 1)) ^ 3 := by
          apply mul_left_cancel₀ ha0
          calc
            α 0 * ((v 0 0 + v 0 1) * v 1 0) ^ 3 =
                (α 0 * (v 0 0 + v 0 1) ^ 3) * v 1 0 ^ 3 := by ring
            _ = (-α 1 * (v 1 0 + v 1 1) ^ 3) * v 1 0 ^ 3 := by rw [h11']
            _ = (-α 1 * v 1 0 ^ 3) * (v 1 0 + v 1 1) ^ 3 := by ring
            _ = (α 0 * v 0 0 ^ 3) * (v 1 0 + v 1 1) ^ 3 := by rw [h1]
            _ = α 0 * (v 0 0 * (v 1 0 + v 1 1)) ^ 3 := by ring
        have hrel1 := real_cube_injective heq1
        exact hdet (by linear_combination -hrel1)

/-- Multiplicity example: `(X - Y)^2 (X + Y)` has only two distinct projective directions yet
`\tau((X - Y)^2 (X + Y)) = 3`. -/
theorem remark_multiplicity_example :
    let F : MvPolynomial (Fin 2) ℝ := (X 0 - X 1) ^ 2 * (X 0 + X 1)
    realFactorCount F = 3 := by
  intro F
  let L₁ : MvPolynomial (Fin 2) ℝ := linearForm ![1, -1]
  let L₂ : MvPolynomial (Fin 2) ℝ := linearForm ![1, 1]
  have hL₁_eq : L₁ = X 0 - X 1 := by
    simp [L₁, linearForm_def, Fin.sum_univ_two, sub_eq_add_neg]
  have hL₂_eq : L₂ = X 0 + X 1 := by
    simp [L₂, linearForm_def, Fin.sum_univ_two]
  have hL₁_ne : L₁ ≠ 0 := by
    rw [ne_eq, linearForm_eq_zero_iff]
    intro h
    exact one_ne_zero (congrFun h 0)
  have hL₂_ne : L₂ ≠ 0 := by
    rw [ne_eq, linearForm_eq_zero_iff]
    intro h
    exact one_ne_zero (congrFun h 0)
  have hF_eq : F = L₁ * (L₁ * L₂) := by
    dsimp [F]
    rw [← hL₁_eq, ← hL₂_eq]
    ring
  rw [hF_eq, realFactorCount_mul (isHomogeneous_linearForm _)
      ((isHomogeneous_linearForm _).mul (isHomogeneous_linearForm _)) hL₁_ne
      (mul_ne_zero hL₁_ne hL₂_ne),
    realFactorCount_mul (isHomogeneous_linearForm _) (isHomogeneous_linearForm _) hL₁_ne hL₂_ne,
    realFactorCount_linearForm (by intro h; exact one_ne_zero (congrFun h 0)),
    realFactorCount_linearForm (by intro h; exact one_ne_zero (congrFun h 0))]

end Papers.arxiv_2608_28274
