module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stuart Hadfield, "No Free Compression in
   Quantum Relaxations for Optimization", arXiv:2608.25151, https://arxiv.org/abs/2608.25151.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25151.SkewNormalForm
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Majorana Operator Systems, Jordan–Wigner Realization, and Gaussian Unitaries

This module defines $2n$-generator Majorana operator systems (`MajoranaSystem`), constructs
the concrete $n$-qubit Jordan–Wigner realization (`jordanWignerMajorana`), defines orthogonal
Majorana basis transformations, and proves that every $O \in SO(2n)$ is implemented by a
fermionic Gaussian unitary $U \in U(\iota)$ (Supplemental Material §SI of Stuart Hadfield,
*"No Free Compression in Quantum Relaxations for Optimization"*, `arXiv:2608.25151`).

## Main definitions

* `MajoranaSystem`: Hermitian operators satisfying $\{\gamma_a, \gamma_b\} = 2\delta_{ab} I$.
* `jordanWignerMajorana`: concrete $n$-qubit Jordan–Wigner realization on `Fin n → Bool`.
* `MajoranaSystem.transform`: orthogonal basis rotation $\tilde\gamma_a = \sum_b O_{ab} \gamma_b$.
* `MajoranaSystem.IsGaussianUnitary`: unitary implementing an $O(2n)$ Majorana rotation.

## Main results

* `exists_gaussianUnitary_of_mem_specialOrthogonalGroup`: every $O \in SO(2n)$ is implemented
  by a fermionic Gaussian unitary.
-/

public section

namespace Papers.arxiv_2608_25151

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

/-! ### Majorana operator systems and basic CAR identities -/

/-- A system of $2n$ Hermitian Majorana operators $\gamma_0, \dots, \gamma_{2n-1}$ on
$\mathbb{C}^\iota$ satisfying the canonical anticommutation relations
$\{\gamma_a, \gamma_b\} = 2\delta_{ab} I$. -/
@[ext]
structure MajoranaSystem (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The $2n$ Majorana operators. -/
  op : Fin (2 * n) → Matrix ι ι ℂ
  /-- Each Majorana operator is Hermitian. -/
  isHermitian : ∀ a, (op a).IsHermitian
  /-- Canonical anticommutation relations $\{\gamma_a, \gamma_b\} = 2 \delta_{ab} I$. -/
  anticomm : ∀ a b, op a * op b + op b * op a = if a = b then (2 : ℂ) • (1 : Matrix ι ι ℂ) else 0

namespace MajoranaSystem

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every Majorana operator squares to the identity: $\gamma_a^2 = I$. -/
theorem mul_self (γ : MajoranaSystem n ι) (a : Fin (2 * n)) : γ.op a * γ.op a = 1 := by
  have h := γ.anticomm a a
  simp only [↓reduceIte] at h
  have h2 : (2 : ℂ) • (γ.op a * γ.op a) = (2 : ℂ) • (1 : Matrix ι ι ℂ) := by
    rw [two_smul]; exact h
  exact smul_right_injective (Matrix ι ι ℂ) (by norm_num : (2 : ℂ) ≠ 0) h2

/-- Distinct Majorana operators anticommute: $\gamma_a \gamma_b = -\gamma_b \gamma_a$. -/
theorem mul_anticomm (γ : MajoranaSystem n ι) {a b : Fin (2 * n)} (hab : a ≠ b) :
    γ.op a * γ.op b = -(γ.op b * γ.op a) := by
  have h := γ.anticomm a b
  simp only [hab, ↓reduceIte] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The quadratic Majorana observable $A_{ab} = i \gamma_a \gamma_b$. -/
@[expose] def quadOp (γ : MajoranaSystem n ι) (a b : Fin (2 * n)) : Matrix ι ι ℂ :=
  Complex.I • (γ.op a * γ.op b)

/-- For $a \ne b$, $A_{ab} = i \gamma_a \gamma_b$ is Hermitian. -/
theorem quadOp_isHermitian (γ : MajoranaSystem n ι) {a b : Fin (2 * n)} (hab : a ≠ b) :
    (γ.quadOp a b).IsHermitian := by
  rw [Matrix.IsHermitian, quadOp, conjTranspose_smul, Complex.star_def, Complex.conj_I,
    conjTranspose_mul, (γ.isHermitian a).eq, (γ.isHermitian b).eq, γ.mul_anticomm hab.symm,
    smul_neg, neg_smul, neg_neg]

/-- For $a \ne b$, $A_{ab}^2 = I$. -/
theorem quadOp_mul_self (γ : MajoranaSystem n ι) {a b : Fin (2 * n)} (hab : a ≠ b) :
    γ.quadOp a b * γ.quadOp a b = 1 := by
  calc
    γ.quadOp a b * γ.quadOp a b
      = (Complex.I * Complex.I) • (γ.op a * (γ.op b * γ.op a) * γ.op b) := by
          simp only [quadOp, smul_mul_smul_comm, Matrix.mul_assoc]
    _ = (-1 : ℂ) • (γ.op a * (-(γ.op a * γ.op b)) * γ.op b) := by
          rw [Complex.I_mul_I, γ.mul_anticomm hab.symm]
    _ = (γ.op a * γ.op a) * (γ.op b * γ.op b) := by
          simp only [mul_neg, neg_mul, smul_neg, neg_smul, one_smul, neg_neg, Matrix.mul_assoc]
    _ = 1 := by rw [γ.mul_self a, γ.mul_self b, Matrix.one_mul]

/-- Antisymmetry of quadratic operators: $A_{ba} = -A_{ab}$ for $a \ne b$. -/
theorem quadOp_swap (γ : MajoranaSystem n ι) {a b : Fin (2 * n)} (hab : a ≠ b) :
    γ.quadOp b a = -γ.quadOp a b := by
  simp only [quadOp, γ.mul_anticomm hab.symm, smul_neg]

/-- Disjoint quadratic Majorana observables commute. -/
theorem quadOp_comm_of_disjoint (γ : MajoranaSystem n ι) {a b c d : Fin (2 * n)}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    γ.quadOp a b * γ.quadOp c d = γ.quadOp c d * γ.quadOp a b := by
  simp only [quadOp, smul_mul_smul_comm]
  congr 1
  calc
    γ.op a * γ.op b * (γ.op c * γ.op d)
      = γ.op a * ((γ.op b * γ.op c) * γ.op d) := by simp only [Matrix.mul_assoc]
    _ = γ.op a * (-(γ.op c * γ.op b) * γ.op d) := by rw [γ.mul_anticomm hbc]
    _ = -(γ.op a * γ.op c * (γ.op b * γ.op d)) := by
          simp only [neg_mul, mul_neg, Matrix.mul_assoc]
    _ = -(-(γ.op c * γ.op a) * -(γ.op d * γ.op b)) := by
          rw [γ.mul_anticomm hac, γ.mul_anticomm hbd]
    _ = -(γ.op c * (γ.op a * γ.op d) * γ.op b) := by
          simp only [neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]
    _ = -(γ.op c * (-(γ.op d * γ.op a)) * γ.op b) := by rw [γ.mul_anticomm had]
    _ = γ.op c * γ.op d * (γ.op a * γ.op b) := by
          simp only [mul_neg, neg_mul, neg_neg, Matrix.mul_assoc]

/-- $\gamma_a$ anticommutes with $A_{ab}$ for $a \ne b$. -/
theorem op_mul_quadOp_anticomm_left (γ : MajoranaSystem n ι) {a b : Fin (2 * n)} (hab : a ≠ b) :
    γ.op a * γ.quadOp a b = -(γ.quadOp a b * γ.op a) := by
  simp only [quadOp, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg]
  congr 1
  calc
    γ.op a * (γ.op a * γ.op b) = (γ.op a * γ.op a) * γ.op b := by rw [Matrix.mul_assoc]
    _ = γ.op b := by rw [γ.mul_self a, Matrix.one_mul]
    _ = -(γ.op a * (-(γ.op a * γ.op b))) := by
          rw [mul_neg, ← Matrix.mul_assoc, γ.mul_self a, Matrix.one_mul, neg_neg]
    _ = -(γ.op a * (γ.op b * γ.op a)) := by rw [γ.mul_anticomm hab.symm]
    _ = -(γ.op a * γ.op b * γ.op a) := by rw [Matrix.mul_assoc]

/-- $\gamma_b$ anticommutes with $A_{ab}$ for $a \ne b$. -/
theorem op_mul_quadOp_anticomm_right (γ : MajoranaSystem n ι) {a b : Fin (2 * n)} (hab : a ≠ b) :
    γ.op b * γ.quadOp a b = -(γ.quadOp a b * γ.op b) := by
  rw [← neg_neg (γ.quadOp a b), ← γ.quadOp_swap hab]
  simp only [mul_neg, neg_mul, γ.op_mul_quadOp_anticomm_left hab.symm]

/-- $\gamma_c$ commutes with $A_{ab}$ when $c \notin \{a, b\}$. -/
theorem op_mul_quadOp_comm (γ : MajoranaSystem n ι) {a b c : Fin (2 * n)}
    (hca : c ≠ a) (hcb : c ≠ b) :
    γ.op c * γ.quadOp a b = γ.quadOp a b * γ.op c := by
  simp only [quadOp, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc
    γ.op c * (γ.op a * γ.op b) = (γ.op c * γ.op a) * γ.op b := by rw [Matrix.mul_assoc]
    _ = -(γ.op a * γ.op c) * γ.op b := by rw [γ.mul_anticomm hca]
    _ = -(γ.op a * (γ.op c * γ.op b)) := by simp only [neg_mul, Matrix.mul_assoc]
    _ = -(γ.op a * -(γ.op b * γ.op c)) := by rw [γ.mul_anticomm hcb]
    _ = γ.op a * γ.op b * γ.op c := by simp only [mul_neg, neg_neg, Matrix.mul_assoc]

/-- Orthogonal rotation of a Majorana system: $\tilde\gamma_a = \sum_b O_{ab} \gamma_b$. -/
@[expose] def transform (γ : MajoranaSystem n ι) {O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ) : MajoranaSystem n ι where
  op a := ∑ b : Fin (2 * n), (O a b : ℂ) • γ.op b
  isHermitian a := by
    rw [Matrix.IsHermitian, conjTranspose_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (γ.isHermitian b).eq]
  anticomm a b := by
    have hOOt : O * Oᵀ = 1 := by simpa [Matrix.mem_orthogonalGroup_iff] using hO
    calc
      (∑ c, (O a c : ℂ) • γ.op c) * (∑ d, (O b d : ℂ) • γ.op d) +
          (∑ d, (O b d : ℂ) • γ.op d) * (∑ c, (O a c : ℂ) • γ.op c)
        = ∑ c, ∑ d, ((O a c : ℂ) * (O b d : ℂ)) • (γ.op c * γ.op d + γ.op d * γ.op c) := by
            have h1 : (∑ c, (O a c : ℂ) • γ.op c) * (∑ d, (O b d : ℂ) • γ.op d) =
                ∑ c, ∑ d, ((O a c : ℂ) * (O b d : ℂ)) • (γ.op c * γ.op d) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun d _ => smul_mul_smul_comm ..
            have h2 : (∑ d, (O b d : ℂ) • γ.op d) * (∑ c, (O a c : ℂ) • γ.op c) =
                ∑ c, ∑ d, ((O a c : ℂ) * (O b d : ℂ)) • (γ.op d * γ.op c) := by
              rw [Finset.sum_mul]
              trans ∑ d, ∑ c, ((O a c : ℂ) * (O b d : ℂ)) • (γ.op d * γ.op c)
              · refine Finset.sum_congr rfl fun d _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun c _ => by
                  rw [smul_mul_smul_comm, mul_comm (O b d : ℂ) (O a c : ℂ)]
              · exact Finset.sum_comm
            rw [h1, h2, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun c _ => by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun d _ => (smul_add ..).symm
      _ = ∑ c, ((O a c : ℂ) * (O b c : ℂ)) • ((2 : ℂ) • (1 : Matrix ι ι ℂ)) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_eq_single c]
            · simp [γ.anticomm c c]
            · intro d _ hdc
              have hcd : c ≠ d := hdc.symm
              simp [γ.anticomm c d, hcd]
            · intro h; exact absurd (mem_univ _) h
      _ = ((∑ c, O a c * O b c : ℝ) : ℂ) • ((2 : ℂ) • (1 : Matrix ι ι ℂ)) := by
            rw [← Finset.sum_smul]
            push_cast
            rfl
      _ = if a = b then (2 : ℂ) • (1 : Matrix ι ι ℂ) else 0 := by
            have hdot : ∑ c, O a c * O b c = (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) a b := by
              have h := congrFun (congrFun hOOt a) b
              simpa [Matrix.mul_apply, transpose_apply] using h
            rw [hdot, Matrix.one_apply]
            by_cases hab : a = b <;> simp [hab]

theorem quadOp_eq (γ : MajoranaSystem n ι) (a b : Fin (2 * n)) :
    γ.quadOp a b = Complex.I • (γ.op a * γ.op b) := rfl

theorem transform_op (γ : MajoranaSystem n ι) {O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ) (a : Fin (2 * n)) :
    (γ.transform hO).op a = ∑ b : Fin (2 * n), (O a b : ℂ) • γ.op b := rfl

theorem quadOp_transform (γ : MajoranaSystem n ι) {O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ) (a b : Fin (2 * n)) :
    (γ.transform hO).quadOp a b =
      ∑ c : Fin (2 * n), ∑ d : Fin (2 * n), ((O a c * O b d : ℝ) : ℂ) • γ.quadOp c d := by
  simp only [MajoranaSystem.quadOp, MajoranaSystem.transform]
  rw [Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [smul_mul_smul_comm, smul_smul, smul_smul]
  congr 1; push_cast; ring

end MajoranaSystem

/-! ### Concrete $n$-qubit Jordan–Wigner Majorana realization -/

private def jwFlipBit {n : ℕ} (k : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x k (!x k)

private theorem jwFlipBit_involutive {n : ℕ} (k : Fin n) (x : Fin n → Bool) :
    jwFlipBit k (jwFlipBit k x) = x := by
  ext j
  by_cases hjk : j = k
  · subst hjk; simp [jwFlipBit]
  · simp [jwFlipBit, hjk]

private theorem jwFlipBit_eq_iff {n : ℕ} (k : Fin n) (x y : Fin n → Bool) :
    y = jwFlipBit k x ↔ x = jwFlipBit k y := by
  constructor <;> intro h <;> rw [h, jwFlipBit_involutive]

private theorem jwFlipBit_comm {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (x : Fin n → Bool) :
    jwFlipBit j (jwFlipBit k x) = jwFlipBit k (jwFlipBit j x) := by
  ext r
  by_cases hrj : r = j
  · subst hrj; simp [jwFlipBit, hjk]
  · by_cases hrk : r = k
    · subst hrk; simp [jwFlipBit, hjk.symm]
    · simp [jwFlipBit, hrj, hrk]

private def jwZSign {n : ℕ} (k : Fin n) (x : Fin n → Bool) : ℂ :=
  ∏ j : Fin n, if j < k then (if x j then -1 else 1) else 1

private theorem star_jwZSign {n : ℕ} (k : Fin n) (x : Fin n → Bool) :
    star (jwZSign k x) = jwZSign k x := by
  rw [jwZSign, Complex.star_def, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hjk : j < k
  · by_cases hxj : x j <;> simp [hjk, hxj]
  · simp [hjk]

private theorem jwZSign_sq {n : ℕ} (k : Fin n) (x : Fin n → Bool) :
    jwZSign k x * jwZSign k x = 1 := by
  rw [jwZSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  by_cases hjk : j < k
  · by_cases hxj : x j <;> simp [hjk, hxj]
  · simp [hjk]

private theorem jwZSign_flipBit_of_ge {n : ℕ} {k m : Fin n} (hkm : k ≤ m) (x : Fin n → Bool) :
    jwZSign k (jwFlipBit m x) = jwZSign k x := by
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hjk : j < k
  · have hjm : j ≠ m := ne_of_lt (lt_of_lt_of_le hjk hkm)
    simp [hjk, jwFlipBit, hjm]
  · simp [hjk]

private theorem jwZSign_flipBit_of_lt {n : ℕ} {k m : Fin n} (hmk : m < k) (x : Fin n → Bool) :
    jwZSign k (jwFlipBit m x) = -jwZSign k x := by
  rw [jwZSign, jwZSign, ← Finset.mul_prod_erase _ _ (Finset.mem_univ m),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ m)]
  have hrest :
      ∏ j ∈ Finset.univ.erase m, (if j < k then (if jwFlipBit m x j then (-1 : ℂ) else 1) else 1) =
        ∏ j ∈ Finset.univ.erase m, (if j < k then (if x j then (-1 : ℂ) else 1) else 1) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjm : j ≠ m := Finset.ne_of_mem_erase hj
    simp [jwFlipBit, hjm]
  rw [hrest, ← neg_mul]
  congr 1
  by_cases hxm : x m <;> simp [hmk, jwFlipBit, hxm]

private def jwCoeff {n : ℕ} (a : Fin (2 * n)) (x : Fin n → Bool) : ℂ :=
  let k : Fin n := ⟨a.val / 2, by omega⟩
  if a.val % 2 = 0 then jwZSign k x
  else (if x k then Complex.I else -Complex.I) * jwZSign k x

private def jwOp {n : ℕ} (a : Fin (2 * n)) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  let k : Fin n := ⟨a.val / 2, by omega⟩
  Matrix.of fun x y => if y = jwFlipBit k x then jwCoeff a x else 0

private theorem jwOp_mul_apply {n : ℕ} (a b : Fin (2 * n)) (x z : Fin n → Bool) :
    (jwOp a * jwOp b) x z =
      if z = jwFlipBit ⟨b.val / 2, by omega⟩ (jwFlipBit ⟨a.val / 2, by omega⟩ x) then
        jwCoeff a x * jwCoeff b (jwFlipBit ⟨a.val / 2, by omega⟩ x)
      else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (jwFlipBit ⟨a.val / 2, by omega⟩ x)]
  · simp only [jwOp, of_apply, ↓reduceIte]
    split_ifs <;> simp
  · intro y _ hy
    simp only [jwOp, of_apply]
    simp [hy]
  · intro h; exact absurd (mem_univ _) h

/-- The concrete $n$-qubit Jordan–Wigner realization of $2n$ Majorana operators on
$\mathbb{C}^{\{0,1\}^n}$ ($\dim = 2^n$). -/
def jordanWignerMajorana (n : ℕ) : MajoranaSystem n (Fin n → Bool) where
  op := jwOp
  isHermitian a := by
    rw [Matrix.IsHermitian]
    ext x y
    simp only [conjTranspose_apply, jwOp, of_apply]
    by_cases hxy : y = jwFlipBit ⟨a.val / 2, by omega⟩ x
    · subst hxy
      simp only [jwFlipBit_involutive, ↓reduceIte, jwCoeff, jwZSign_flipBit_of_ge le_rfl]
      by_cases hev : a.val % 2 = 0
      · simp only [hev, ↓reduceIte, star_jwZSign]
      · simp only [hev, ↓reduceIte, star_mul', star_jwZSign]
        congr 1
        cases hxk : x ⟨a.val / 2, by omega⟩ <;> simp [jwFlipBit, hxk]
    · have hyx : x ≠ jwFlipBit ⟨a.val / 2, by omega⟩ y :=
        fun h => hxy ((jwFlipBit_eq_iff ⟨a.val / 2, by omega⟩ x y).mpr h)
      simp only [hxy, hyx, ↓reduceIte, star_zero]
  anticomm a b := by
    ext x z
    simp only [Matrix.add_apply, jwOp_mul_apply]
    let ka : Fin n := ⟨a.val / 2, by omega⟩
    let kb : Fin n := ⟨b.val / 2, by omega⟩
    by_cases hkab : ka = kb
    · have hfl : jwFlipBit kb (jwFlipBit ka x) = x := by rw [hkab, jwFlipBit_involutive]
      have hfl' : jwFlipBit ka (jwFlipBit kb x) = x := by rw [hkab, jwFlipBit_involutive]
      change (if z = jwFlipBit kb (jwFlipBit ka x) then
          jwCoeff a x * jwCoeff b (jwFlipBit ka x) else 0) +
        (if z = jwFlipBit ka (jwFlipBit kb x) then
          jwCoeff b x * jwCoeff a (jwFlipBit kb x) else 0) = _
      rw [hfl, hfl']
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases hzx : z = x
        · subst hzx
          simp only [↓reduceIte, mul_one]
          have hsq : jwCoeff a z * jwCoeff a (jwFlipBit ka z) = 1 := by
            simp only [jwCoeff]
            change (if a.val % 2 = 0 then jwZSign ka z
                else (if z ka then Complex.I else -Complex.I) * jwZSign ka z) *
              (if a.val % 2 = 0 then jwZSign ka (jwFlipBit ka z)
                else (if jwFlipBit ka z ka then Complex.I else -Complex.I) *
                  jwZSign ka (jwFlipBit ka z)) = 1
            rw [jwZSign_flipBit_of_ge le_rfl]
            by_cases hev : a.val % 2 = 0
            · simp only [hev, ↓reduceIte, jwZSign_sq]
            · simp only [hev, ↓reduceIte]
              have hmul :
                  ((if z ka then Complex.I else -Complex.I) * jwZSign ka z) *
                    ((if jwFlipBit ka z ka then Complex.I else -Complex.I) * jwZSign ka z) =
                  ((if z ka then Complex.I else -Complex.I) *
                    (if jwFlipBit ka z ka then Complex.I else -Complex.I)) *
                    (jwZSign ka z * jwZSign ka z) := by ring
              rw [hmul, jwZSign_sq, mul_one]
              by_cases hzk : z ka <;> simp [jwFlipBit, hzk, Complex.I_mul_I]
          rw [hsq]; norm_num
        · simp [hzx, Ne.symm hzx]
      · simp only [hab, ↓reduceIte, Matrix.zero_apply]
        by_cases hzx : z = x
        · subst hzx
          simp only [↓reduceIte]
          have hpar : a.val % 2 ≠ b.val % 2 := by
            intro heq; apply hab; ext
            have hkval : a.val / 2 = b.val / 2 := congrArg Fin.val hkab
            omega
          simp only [jwCoeff]
          change (if a.val % 2 = 0 then jwZSign ka z
              else (if z ka then Complex.I else -Complex.I) * jwZSign ka z) *
            (if b.val % 2 = 0 then jwZSign kb (jwFlipBit ka z)
              else (if jwFlipBit ka z kb then Complex.I else -Complex.I) *
                jwZSign kb (jwFlipBit ka z)) +
            (if b.val % 2 = 0 then jwZSign kb z
              else (if z kb then Complex.I else -Complex.I) * jwZSign kb z) *
            (if a.val % 2 = 0 then jwZSign ka (jwFlipBit kb z)
              else (if jwFlipBit kb z ka then Complex.I else -Complex.I) *
                jwZSign ka (jwFlipBit kb z)) = 0
          rw [← hkab, jwZSign_flipBit_of_ge le_rfl]
          by_cases ha0 : a.val % 2 = 0
          · have hb0 : b.val % 2 ≠ 0 := by omega
            simp only [ha0, hb0, ↓reduceIte]
            by_cases hzk : z ka <;> simp [jwFlipBit, hzk] <;> ring
          · have hb0 : b.val % 2 = 0 := by omega
            simp only [ha0, hb0, ↓reduceIte]
            by_cases hzk : z ka <;> simp [jwFlipBit, hzk] <;> ring
        · simp [hzx]
    · have hab : a ≠ b := fun h => hkab (by subst h; rfl)
      simp only [hab, ↓reduceIte, Matrix.zero_apply]
      change (if z = jwFlipBit kb (jwFlipBit ka x) then
          jwCoeff a x * jwCoeff b (jwFlipBit ka x) else 0) +
        (if z = jwFlipBit ka (jwFlipBit kb x) then
          jwCoeff b x * jwCoeff a (jwFlipBit kb x) else 0) = 0
      rw [jwFlipBit_comm hkab]
      by_cases hz : z = jwFlipBit kb (jwFlipBit ka x)
      · simp only [hz, ↓reduceIte]
        have hanti : jwCoeff a x * jwCoeff b (jwFlipBit ka x) =
            -(jwCoeff b x * jwCoeff a (jwFlipBit kb x)) := by
          have hbit1 : jwFlipBit ka x kb = x kb := by simp [jwFlipBit, Ne.symm hkab]
          have hbit2 : jwFlipBit kb x ka = x ka := by simp [jwFlipBit, hkab]
          rcases lt_or_gt_of_ne hkab with hlt | hgt
          · have hs1 := jwZSign_flipBit_of_lt hlt x
            have hs2 := jwZSign_flipBit_of_ge hlt.le x
            simp only [jwCoeff]
            change (if a.val % 2 = 0 then jwZSign ka x
                else (if x ka then Complex.I else -Complex.I) * jwZSign ka x) *
              (if b.val % 2 = 0 then jwZSign kb (jwFlipBit ka x)
                else (if jwFlipBit ka x kb then Complex.I else -Complex.I) *
                  jwZSign kb (jwFlipBit ka x)) =
              -((if b.val % 2 = 0 then jwZSign kb x
                  else (if x kb then Complex.I else -Complex.I) * jwZSign kb x) *
                (if a.val % 2 = 0 then jwZSign ka (jwFlipBit kb x)
                  else (if jwFlipBit kb x ka then Complex.I else -Complex.I) *
                    jwZSign ka (jwFlipBit kb x)))
            rw [hbit1, hbit2, hs1, hs2]
            by_cases ha0 : a.val % 2 = 0 <;> by_cases hb0 : b.val % 2 = 0 <;>
              cases x ka <;> cases x kb <;> simp [ha0, hb0] <;> ring
          · have hs1 := jwZSign_flipBit_of_ge hgt.le x
            have hs2 := jwZSign_flipBit_of_lt hgt x
            simp only [jwCoeff]
            change (if a.val % 2 = 0 then jwZSign ka x
                else (if x ka then Complex.I else -Complex.I) * jwZSign ka x) *
              (if b.val % 2 = 0 then jwZSign kb (jwFlipBit ka x)
                else (if jwFlipBit ka x kb then Complex.I else -Complex.I) *
                  jwZSign kb (jwFlipBit ka x)) =
              -((if b.val % 2 = 0 then jwZSign kb x
                  else (if x kb then Complex.I else -Complex.I) * jwZSign kb x) *
                (if a.val % 2 = 0 then jwZSign ka (jwFlipBit kb x)
                  else (if jwFlipBit kb x ka then Complex.I else -Complex.I) *
                    jwZSign ka (jwFlipBit kb x)))
            rw [hbit1, hbit2, hs1, hs2]
            by_cases ha0 : a.val % 2 = 0 <;> by_cases hb0 : b.val % 2 = 0 <;>
              cases x ka <;> cases x kb <;> simp [ha0, hb0] <;> ring
        rw [hanti, neg_add_cancel]
      · simp [hz]

/-! ### Fermionic Gaussian unitaries implementing $SO(2n)$ -/

private def householder {d : ℕ} (v : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - (2 : ℝ) • Matrix.vecMulVec v v

private theorem householder_transpose {d : ℕ} (v : Fin d → ℝ) :
    (householder v)ᵀ = householder v := by
  ext i j
  simp [householder, vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm]

private theorem householder_mul_self {d : ℕ} {v : Fin d → ℝ} (hv : v ⬝ᵥ v = 1) :
    householder v * householder v = 1 := by
  ext i j
  simp only [householder, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hvv : (Matrix.vecMulVec v v * Matrix.vecMulVec v v) i j = (Matrix.vecMulVec v v) i j := by
    simp only [Matrix.mul_apply, vecMulVec_apply]
    calc
      ∑ k : Fin d, v i * v k * (v k * v j)
        = (v i * v j) * ∑ k : Fin d, v k * v k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = v i * v j := by change (v i * v j) * (v ⬝ᵥ v) = v i * v j; rw [hv, mul_one]
  rw [hvv]
  ring

private theorem householder_mem_orthogonalGroup {d : ℕ} {v : Fin d → ℝ} (hv : v ⬝ᵥ v = 1) :
    householder v ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, householder_transpose]
  exact householder_mul_self hv

private theorem householder_mulVec {d : ℕ} (v w : Fin d → ℝ) :
    householder v *ᵥ w = w - (2 * (v ⬝ᵥ w)) • v := by
  ext i
  simp only [householder, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, vecMulVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [sub_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq Finset.univ i]
  simp only [Finset.mem_univ, ↓reduceIte]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

private theorem householder_det {d : ℕ} {v : Fin d → ℝ} (hv : v ⬝ᵥ v = 1) :
    (householder v).det = -1 := by
  cases d with
  | zero =>
    exfalso
    simp [dotProduct] at hv
  | succ m =>
    let vE : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 v
    have hvE_norm : ‖vE‖ = 1 := by
      have hsq : ‖vE‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        simpa [vE, dotProduct, sq] using hv
      nlinarith [norm_nonneg vE]
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))) := Submodule.span ℝ ({vE} : Set _)
    have hW_dim : Module.finrank ℝ W = 1 := by
      have hne : vE ≠ 0 := by intro h; rw [h, norm_zero] at hvE_norm; norm_num at hvE_norm
      exact finrank_span_singleton hne
    have hWp_dim : Module.finrank ℝ (Wᗮ : Submodule ℝ _) = m := by
      have hadd := Submodule.finrank_add_finrank_orthogonal W
      have htot : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 := by simp
      omega
    let b' : OrthonormalBasis (Fin m) ℝ (Wᗮ : Submodule ℝ _) :=
      (stdOrthonormalBasis ℝ (Wᗮ : Submodule ℝ _)).reindex (finCongr hWp_dim)
    let u : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) :=
      Fin.cases vE (fun i => (b' i : EuclideanSpace ℝ (Fin (m + 1))))
    have hu_orth : Orthonormal ℝ u := by
      rw [orthonormal_iff_ite]
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp [u, hvE_norm]
        · have hne : (0 : Fin (m + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
          simp only [u, Fin.cases_zero, Fin.cases_succ, hne, ↓reduceIte]
          exact (b' j').2 vE (Submodule.subset_span rfl)
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [u, Fin.cases_zero, Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte]
          rw [real_inner_comm]
          exact (b' i').2 vE (Submodule.subset_span rfl)
        · simp only [u, Fin.cases_succ, Fin.succ_inj]
          exact (orthonormal_iff_ite.mp b'.orthonormal) i' j'
    let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j => (u i).ofLp j
    have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hdot : ∑ k, Q i k * Qᵀ k j = inner ℝ (u j) (u i) := by
        simp only [Q, transpose_apply, of_apply, EuclideanSpace.inner_eq_star_dotProduct,
          star_trivial, dotProduct]
      rw [hdot, (orthonormal_iff_ite.mp hu_orth) j i]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    have hdiag : Q * householder v * Qᵀ =
        Matrix.diagonal (fun i : Fin (m + 1) => if i = 0 then (-1 : ℝ) else 1) := by
      ext i j
      have hmul : (Q * householder v * Qᵀ) i j =
          (u i).ofLp ⬝ᵥ (householder v *ᵥ (u j).ofLp) := by
        rw [Matrix.mul_apply]
        simp only [Matrix.mul_apply, transpose_apply, Matrix.mulVec, dotProduct,
          Finset.sum_mul, Finset.mul_sum, Q, of_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring
      rw [hmul, householder_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hdot_u : ∀ a b : Fin (m + 1), (u a).ofLp ⬝ᵥ (u b).ofLp = if a = b then 1 else 0 := by
        intro a b
        have h := (orthonormal_iff_ite.mp hu_orth) a b
        simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h
      have hv_eq : v = (u 0).ofLp := rfl
      rw [hv_eq, hdot_u i j, hdot_u 0 j, hdot_u i 0]
      simp only [Matrix.diagonal_apply]
      by_cases hi : i = 0
      · subst hi
        by_cases hj : j = 0
        · subst hj; norm_num
        · have hj' : (0 : Fin (m + 1)) ≠ j := Ne.symm hj
          simp [hj']
      · by_cases hj : j = 0
        · subst hj; simp [hi]
        · have hj' : (0 : Fin (m + 1)) ≠ j := Ne.symm hj
          by_cases hij : i = j <;> simp [hi, hj, hj', hij]
    have hdet_Q : Q.det * Qᵀ.det = 1 := by
      have hQQt : Q * Qᵀ = 1 := by simpa [Matrix.mem_orthogonalGroup_iff] using hQ_orth
      rw [← Matrix.det_mul, hQQt, Matrix.det_one]
    have hdet_diag : (Q * householder v * Qᵀ).det = -1 := by
      rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_succ]
      simp
    rw [Matrix.det_mul, Matrix.det_mul] at hdet_diag
    nlinarith

private theorem exists_list_householder_of_mem_orthogonalGroup :
    ∀ {d : ℕ} (O : Matrix (Fin d) (Fin d) ℝ),
      O ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∃ L : List (Fin d → ℝ),
        (∀ v ∈ L, v ⬝ᵥ v = 1) ∧ O = (L.map householder).prod
  | 0, O, _ => by
    refine ⟨[], by simp, ?_⟩
    ext i; exact Fin.elim0 i
  | d + 1, O, hO => by
    let e0 : Fin (d + 1) → ℝ := Pi.single 0 1
    let w : Fin (d + 1) → ℝ := O *ᵥ e0
    have hw_norm : w ⬝ᵥ w = 1 := by
      have hOtO : Oᵀ * O = 1 := by simpa [Matrix.mem_orthogonalGroup_iff'] using hO
      calc
        w ⬝ᵥ w = (O *ᵥ e0) ⬝ᵥ (O *ᵥ e0) := rfl
        _ = ((O *ᵥ e0) ᵥ* O) ⬝ᵥ e0 := Matrix.dotProduct_mulVec (O *ᵥ e0) O e0
        _ = (Oᵀ *ᵥ (O *ᵥ e0)) ⬝ᵥ e0 := by
              have hvm : (O *ᵥ e0) ᵥ* O = Oᵀ *ᵥ (O *ᵥ e0) := by
                simpa using Matrix.vecMul_transpose Oᵀ (O *ᵥ e0)
              rw [hvm]
        _ = e0 ⬝ᵥ e0 := by rw [Matrix.mulVec_mulVec, hOtO, Matrix.one_mulVec]
        _ = 1 := by simp [e0, dotProduct, Pi.single_apply]
    -- Reduction: given `Q ∈ O(d + 1)` fixing `e0`, lift from `O(d)`.
    have hfix : ∀ (Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ),
        Q ∈ Matrix.orthogonalGroup (Fin (d + 1)) ℝ → Q *ᵥ e0 = e0 →
        ∃ L : List (Fin (d + 1) → ℝ),
          (∀ v ∈ L, v ⬝ᵥ v = 1) ∧ Q = (L.map householder).prod := by
      intro Q hQ hQe0
      have hQ0 : ∀ i : Fin (d + 1), Q i 0 = if i = 0 then 1 else 0 := by
        intro i
        have := congrFun hQe0 i
        simpa [e0, Matrix.mulVec_single, Pi.single_apply] using this
      have hQ0_row : ∀ j : Fin (d + 1), Q 0 j = if j = 0 then 1 else 0 := by
        intro j
        have hQtQ : Q * Qᵀ = 1 := by simpa [Matrix.mem_orthogonalGroup_iff] using hQ
        have h00 := congrFun (congrFun hQtQ 0) 0
        simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply_eq, Fin.sum_univ_succ,
          hQ0 0, ↓reduceIte, mul_one] at h00
        by_cases hj : j = 0
        · subst hj; simpa using hQ0 0
        · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
          simp only [Fin.succ_ne_zero, ↓reduceIte]
          have hsum0 : ∑ k : Fin d, Q 0 k.succ * Q 0 k.succ = 0 := by linarith
          have hterm := Finset.sum_eq_zero_iff_of_nonneg
            (fun k _ => mul_self_nonneg (Q 0 k.succ)) |>.mp hsum0 j' (Finset.mem_univ j')
          exact mul_self_eq_zero.mp hterm
      let Q' : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => Q i.succ j.succ
      have hQ'_orth : Q' ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
        rw [Matrix.mem_orthogonalGroup_iff]
        ext i j
        have hQQt : Q * Qᵀ = 1 := by simpa [Matrix.mem_orthogonalGroup_iff] using hQ
        have h := congrFun (congrFun hQQt i.succ) j.succ
        simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply, Fin.sum_univ_succ,
          hQ0 i.succ, hQ0 j.succ, Fin.succ_ne_zero, ↓reduceIte, mul_zero, zero_add,
          Fin.succ_inj] at h
        simpa [Q', Matrix.mul_apply, transpose_apply, Matrix.one_apply] using h
      obtain ⟨L', hL'_norm, hL'_eq⟩ := exists_list_householder_of_mem_orthogonalGroup Q' hQ'_orth
      let lift (v : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.cons 0 v
      refine ⟨L'.map lift, ?_, ?_⟩
      · intro v hv
        rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
        simp only [lift, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
          mul_zero, zero_add]
        exact hL'_norm u hu
      · have hblock : ∀ (M : List (Fin d → ℝ)),
            let P := ((M.map lift).map householder).prod
            (∀ j, P 0 j = if j = 0 then 1 else 0) ∧
            (∀ i, P i 0 = if i = 0 then 1 else 0) ∧
            (∀ i j : Fin d, P i.succ j.succ = (M.map householder).prod i j) := by
          intro M
          induction M with
          | nil =>
            refine ⟨fun j => by simp [Matrix.one_apply, eq_comm],
              fun i => by simp [Matrix.one_apply],
              fun i j => by simp [Matrix.one_apply, Fin.succ_inj]⟩
          | cons u rest ih =>
            rcases ih with ⟨ih0, ih1, ih2⟩
            have hH0 : ∀ j, householder (lift u) 0 j = if j = 0 then 1 else 0 := by
              intro j; simp [householder, lift, vecMulVec_apply, Matrix.one_apply, eq_comm]
            have hH1 : ∀ i, householder (lift u) i 0 = if i = 0 then 1 else 0 := by
              intro i; simp [householder, lift, vecMulVec_apply, Matrix.one_apply]
            have hH2 : ∀ i j : Fin d,
                householder (lift u) i.succ j.succ = householder u i j := by
              intro i j
              simp [householder, lift, vecMulVec_apply, Matrix.one_apply, Fin.succ_inj]
            refine ⟨?_, ?_, ?_⟩
            · intro j
              simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, Fin.sum_univ_succ,
                hH0, ↓reduceIte, Fin.succ_ne_zero, zero_mul, Finset.sum_const_zero, add_zero,
                one_mul, ih0]
            · intro i
              simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, Fin.sum_univ_succ,
                ih1, ↓reduceIte, Fin.succ_ne_zero, mul_zero, Finset.sum_const_zero, add_zero,
                mul_one, hH1]
            · intro i j
              simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, Fin.sum_univ_succ,
                hH1 i.succ, Fin.succ_ne_zero, ↓reduceIte, zero_mul, zero_add]
              refine Finset.sum_congr rfl fun k _ => by rw [hH2 i k, ih2 k j]
        rcases hblock L' with ⟨hb0, hb1, hb2⟩
        ext i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · rw [hQ0_row j, hb0 j]
        · refine Fin.cases ?_ (fun j' => ?_) j
          · rw [hQ0 i'.succ, hb1 i'.succ]
          · rw [hb2 i' j', ← hL'_eq]; rfl
    by_cases hwe : w = e0
    · exact hfix O hO hwe
    · let u : Fin (d + 1) → ℝ := w - e0
      have hu_ne : u ⬝ᵥ u ≠ 0 := by
        intro h0
        apply hwe
        ext i
        have hsum : ∑ k : Fin (d + 1), (u k) ^ 2 = 0 := by
          simpa [dotProduct, sq] using h0
        have hi : (u i) ^ 2 = 0 :=
          Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (u k)) |>.mp hsum i (mem_univ i)
        have hui : u i = 0 := sq_eq_zero_iff.mp hi
        exact sub_eq_zero.mp hui
      have hu_pos : 0 < u ⬝ᵥ u := lt_of_le_of_ne
        (Finset.sum_nonneg fun k _ => mul_self_nonneg (u k)) (Ne.symm hu_ne)
      let r : ℝ := Real.sqrt (u ⬝ᵥ u)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hu_pos
      let v : Fin (d + 1) → ℝ := r⁻¹ • u
      have hv_norm : v ⬝ᵥ v = 1 := by
        simp only [v, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have hr2 : r ^ 2 = u ⬝ᵥ u := Real.sq_sqrt hu_pos.le
        rw [← hr2]
        field_simp [hr_pos.ne']
      have hHv_w : householder v *ᵥ w = e0 := by
        rw [householder_mulVec]
        have hdot_uw : 2 * (u ⬝ᵥ w) = u ⬝ᵥ u := by
          have he0_norm : e0 ⬝ᵥ e0 = 1 := by simp [e0, dotProduct, Pi.single_apply]
          have h1 : u ⬝ᵥ u = w ⬝ᵥ w - 2 * (e0 ⬝ᵥ w) + e0 ⬝ᵥ e0 := by
            simp only [u, sub_dotProduct, dotProduct_sub, dotProduct_comm w e0]; ring
          have h2 : u ⬝ᵥ w = w ⬝ᵥ w - e0 ⬝ᵥ w := by simp only [u, sub_dotProduct]
          linarith
        have hcoef : (2 * (v ⬝ᵥ w)) • v = u := by
          simp only [v, smul_dotProduct, smul_eq_mul, smul_smul]
          have hsc : 2 * (r⁻¹ * (u ⬝ᵥ w)) * r⁻¹ = 1 := by
            have hr2 : r ^ 2 = u ⬝ᵥ u := Real.sq_sqrt hu_pos.le
            have h1 : 2 * (u ⬝ᵥ w) = r ^ 2 := by linarith
            field_simp [hr_pos.ne']
            linarith
          rw [hsc, one_smul]
        rw [hcoef]
        simp [u]
      let Q := householder v * O
      have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin (d + 1)) ℝ :=
        Submonoid.mul_mem _ (householder_mem_orthogonalGroup hv_norm) hO
      have hQe0 : Q *ᵥ e0 = e0 := by
        rw [← Matrix.mulVec_mulVec]; exact hHv_w
      obtain ⟨L, hL_norm, hL_eq⟩ := hfix Q hQ_orth hQe0
      refine ⟨v :: L, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hv_norm
        · exact hL_norm x hx'
      · simp only [List.map_cons, List.prod_cons, ← hL_eq, Q, ← Matrix.mul_assoc,
          householder_mul_self hv_norm, Matrix.one_mul]

/-- A real linear combination of Majorana operators along a vector `v : Fin (2 * n) → ℝ`. -/
@[expose] def MajoranaSystem.cliffordVec {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (v : Fin (2 * n) → ℝ) : Matrix ι ι ℂ :=
  ∑ b : Fin (2 * n), (v b : ℂ) • γ.op b

theorem MajoranaSystem.cliffordVec_isHermitian {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (v : Fin (2 * n) → ℝ) :
    (γ.cliffordVec v).IsHermitian := by
  rw [Matrix.IsHermitian, MajoranaSystem.cliffordVec, conjTranspose_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (γ.isHermitian b).eq]

theorem MajoranaSystem.cliffordVec_anticomm {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (x y : Fin (2 * n) → ℝ) :
    γ.cliffordVec x * γ.cliffordVec y + γ.cliffordVec y * γ.cliffordVec x =
      ((2 * (x ⬝ᵥ y) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
  calc
    γ.cliffordVec x * γ.cliffordVec y + γ.cliffordVec y * γ.cliffordVec x
      = ∑ a, ∑ b, ((x a : ℂ) * (y b : ℂ)) • (γ.op a * γ.op b + γ.op b * γ.op a) := by
          simp only [MajoranaSystem.cliffordVec, smul_add, Finset.sum_add_distrib]
          have hmul_ab : ∀ u v : Fin (2 * n) → ℝ,
              (∑ a : Fin (2 * n), (u a : ℂ) • γ.op a) *
              (∑ b : Fin (2 * n), (v b : ℂ) • γ.op b) =
              ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
                ((u a : ℂ) * (v b : ℂ)) • (γ.op a * γ.op b) := by
            intro u v
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => smul_mul_smul_comm _ _ _ _
          rw [hmul_ab x y, hmul_ab y x]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [mul_comm (y b : ℂ) (x a : ℂ)]
    _ = ∑ a, ((x a : ℂ) * (y a : ℂ)) • ((2 : ℂ) • (1 : Matrix ι ι ℂ)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single a]
          · simp [γ.anticomm a a]
          · intro b _ hba; simp [γ.anticomm a b, hba.symm]
          · intro h; exact absurd (mem_univ _) h
    _ = ((2 * (x ⬝ᵥ y) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
          simp only [smul_smul, ← Finset.sum_smul, dotProduct, Complex.ofReal_mul,
            Complex.ofReal_sum, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun a _ => by push_cast; ring

theorem MajoranaSystem.I_smul_cliffordVec_mul {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (x y : Fin (2 * n) → ℝ) :
    Complex.I • (γ.cliffordVec x * γ.cliffordVec y) =
      ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), ((x a * y b : ℝ) : ℂ) • γ.quadOp a b := by
  rw [MajoranaSystem.cliffordVec, MajoranaSystem.cliffordVec, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_mul_smul_comm, MajoranaSystem.quadOp, smul_smul, smul_smul]
  congr 1
  push_cast
  ring

private theorem cliffordVec_mul_self {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) {v : Fin (2 * n) → ℝ} (hv : v ⬝ᵥ v = 1) :
    γ.cliffordVec v * γ.cliffordVec v = 1 := by
  have h2 := γ.cliffordVec_anticomm v v
  rw [hv, mul_one, ← two_smul ℂ (γ.cliffordVec v * γ.cliffordVec v)] at h2
  exact smul_right_injective (Matrix ι ι ℂ) (by norm_num : (2 : ℂ) ≠ 0) (by simpa using h2)

private theorem cliffordVec_conj_op {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) {v : Fin (2 * n) → ℝ} (hv : v ⬝ᵥ v = 1) (a : Fin (2 * n)) :
    γ.cliffordVec v * γ.op a * (γ.cliffordVec v)ᴴ =
      -∑ b : Fin (2 * n), (householder v a b : ℂ) • γ.op b := by
  rw [(γ.cliffordVec_isHermitian v).eq]
  have hanti : γ.cliffordVec v * γ.op a + γ.op a * γ.cliffordVec v =
      ((2 * v a : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
    simp only [MajoranaSystem.cliffordVec, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul,
      Matrix.mul_smul, ← Finset.sum_add_distrib, ← smul_add]
    rw [Finset.sum_eq_single a]
    · simp only [γ.anticomm a a, ↓reduceIte, smul_smul]; push_cast; ring_nf
    · intro b _ hba; simp [γ.anticomm b a, hba]
    · intro h; exact absurd (mem_univ _) h
  have hswap : γ.cliffordVec v * γ.op a =
      ((2 * v a : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - γ.op a * γ.cliffordVec v :=
    eq_sub_of_add_eq hanti
  rw [hswap, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc,
    cliffordVec_mul_self γ hv, Matrix.mul_one]
  simp only [MajoranaSystem.cliffordVec, householder, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Finset.smul_sum, smul_smul,
    ← Finset.sum_neg_distrib]
  have hop : γ.op a = ∑ b : Fin (2 * n), ((if a = b then (1 : ℝ) else 0 : ℝ) : ℂ) • γ.op b := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba.symm]
    · intro h; exact absurd (mem_univ _) h
  conv_lhs => rw [hop]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← sub_smul, ← neg_smul]
  congr 1
  by_cases hab : a = b <;> simp [hab] <;> ring

/-- A unitary $U \in U(\iota)$ is a **fermionic Gaussian unitary** for $\gamma$ if it implements
a special-orthogonal rotation $O \in SO(2n)$ on the Majorana generators:
$U \gamma_a U^\dagger = \sum_b O_{ab} \gamma_b$. -/
def MajoranaSystem.IsGaussianUnitary {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (U : Matrix ι ι ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup ι ℂ ∧
    ∃ O ∈ Matrix.specialOrthogonalGroup (Fin (2 * n)) ℝ,
      ∀ a, U * γ.op a * Uᴴ = ∑ b, (O a b : ℂ) • γ.op b

/-- Characterization of `MajoranaSystem.IsGaussianUnitary`. -/
theorem MajoranaSystem.isGaussianUnitary_iff {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (U : Matrix ι ι ℂ) :
    γ.IsGaussianUnitary U ↔ U ∈ Matrix.unitaryGroup ι ℂ ∧
      ∃ O ∈ Matrix.specialOrthogonalGroup (Fin (2 * n)) ℝ,
        ∀ a, U * γ.op a * Uᴴ = ∑ b, (O a b : ℂ) • γ.op b := Iff.rfl

/-- Every special-orthogonal matrix $O \in SO(2n)$ is implemented by a fermionic Gaussian
unitary $U \in U(\iota)$ satisfying $U \gamma_a U^\dagger = \sum_b O_{ab} \gamma_b$
(Supplemental Material §SI). -/
theorem exists_gaussianUnitary_of_mem_specialOrthogonalGroup
    {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) {O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hO : O ∈ Matrix.specialOrthogonalGroup (Fin (2 * n)) ℝ) :
    ∃ U ∈ Matrix.unitaryGroup ι ℂ, ∀ a, U * γ.op a * Uᴴ = ∑ b, (O a b : ℂ) • γ.op b := by
  have hO_orth : O ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hO).1
  have hO_det : O.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hO).2
  obtain ⟨L, hL_norm, hL_eq⟩ := exists_list_householder_of_mem_orthogonalGroup O hO_orth
  have hdet_L : ∀ (M : List (Fin (2 * n) → ℝ)),
      (∀ v ∈ M, v ⬝ᵥ v = 1) → ((M.map householder).prod).det = (-1 : ℝ) ^ M.length := by
    intro M hM
    induction M with
    | nil => simp
    | cons v rest ih =>
      simp only [List.map_cons, List.prod_cons, Matrix.det_mul, List.length_cons, pow_succ]
      rw [householder_det (hM v (List.mem_cons_self ..)),
        ih (fun u hu => hM u (List.mem_cons_of_mem v hu))]
      ring
  have hlen_even : Even L.length := by
    have hpow : (-1 : ℝ) ^ L.length = 1 := by
      rw [← hdet_L L hL_norm, ← hL_eq, hO_det]
    rcases Nat.even_or_odd L.length with he | ho
    · exact he
    · exfalso; rw [ho.neg_one_pow] at hpow; norm_num at hpow
  -- Build `U` for any even-length list of unit vectors by induction on `k` (`M.length = 2 * k`).
  have hbuild : ∀ (k : ℕ) (M : List (Fin (2 * n) → ℝ)),
      M.length = 2 * k → (∀ v ∈ M, v ⬝ᵥ v = 1) →
      ∃ U ∈ Matrix.unitaryGroup ι ℂ,
        ∀ a, U * γ.op a * Uᴴ = ∑ b, ((M.map householder).prod a b : ℂ) • γ.op b := by
    intro k
    induction k with
    | zero =>
      intro M hlen _
      have hnil : M = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      refine ⟨1, Submonoid.one_mem _, fun a => ?_⟩
      simp only [List.map_nil, List.prod_nil, Matrix.one_mul, conjTranspose_one, Matrix.mul_one,
        Matrix.one_apply]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [hba.symm]
      · intro h; exact absurd (mem_univ _) h
    | succ k ih =>
      intro M hlen hMnorm
      match M with
      | [] | [_] => simp only [List.length_nil, List.length_cons] at hlen; omega
      | v1 :: v2 :: rest =>
        have hrest_len : rest.length = 2 * k := by simp only [List.length_cons] at hlen; omega
        have hv1 : v1 ⬝ᵥ v1 = 1 := hMnorm v1 (by simp)
        have hv2 : v2 ⬝ᵥ v2 = 1 := hMnorm v2 (by simp)
        obtain ⟨U0, hU0_mem, hU0⟩ := ih rest hrest_len (fun u hu => hMnorm u (by simp [hu]))
        let V1 := γ.cliffordVec v1
        let V2 := γ.cliffordVec v2
        have hV1_mem : V1 ∈ Matrix.unitaryGroup ι ℂ := by
          rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, (γ.cliffordVec_isHermitian v1).eq]
          exact cliffordVec_mul_self γ hv1
        have hV2_mem : V2 ∈ Matrix.unitaryGroup ι ℂ := by
          rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, (γ.cliffordVec_isHermitian v2).eq]
          exact cliffordVec_mul_self γ hv2
        let U := U0 * (V2 * V1)
        have hU_mem : U ∈ Matrix.unitaryGroup ι ℂ :=
          Submonoid.mul_mem _ hU0_mem (Submonoid.mul_mem _ hV2_mem hV1_mem)
        refine ⟨U, hU_mem, fun a => ?_⟩
        have hstep1 : V1 * γ.op a * V1ᴴ = -∑ c, (householder v1 a c : ℂ) • γ.op c :=
          cliffordVec_conj_op γ hv1 a
        have hstep2 : V2 * (V1 * γ.op a * V1ᴴ) * V2ᴴ =
            ∑ d, ((householder v1 * householder v2) a d : ℂ) • γ.op d := by
          rw [hstep1, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
          simp only [Matrix.mul_smul, Matrix.smul_mul]
          dsimp only [V2]
          simp only [cliffordVec_conj_op γ hv2, smul_neg, Finset.sum_neg_distrib, neg_neg,
            Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← Finset.sum_smul]
          congr 1
          simp [Matrix.mul_apply]
        calc
          U * γ.op a * Uᴴ
            = U0 * (V2 * (V1 * γ.op a * V1ᴴ) * V2ᴴ) * U0ᴴ := by
                simp only [U, conjTranspose_mul, Matrix.mul_assoc]
          _ = U0 * (∑ d, ((householder v1 * householder v2) a d : ℂ) • γ.op d) * U0ᴴ := by
                rw [hstep2]
          _ = ∑ d, ((householder v1 * householder v2) a d : ℂ) • (U0 * γ.op d * U0ᴴ) := by
                simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
          _ = ∑ d, ((householder v1 * householder v2) a d : ℂ) •
                (∑ b, ((rest.map householder).prod d b : ℂ) • γ.op b) := by
                simp_rw [hU0]
          _ = ∑ b, (((v1 :: v2 :: rest).map householder).prod a b : ℂ) • γ.op b := by
                simp only [Finset.smul_sum, smul_smul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [← Finset.sum_smul]
                congr 1
                simp only [List.map_cons, List.prod_cons]
                rw [← Matrix.mul_assoc]
                simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  rcases hlen_even with ⟨k, hk⟩
  simpa [← hL_eq] using hbuild k L (by omega) hL_norm


end Papers.arxiv_2608_25151
