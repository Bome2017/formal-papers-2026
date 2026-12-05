module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Vybiral, "An explicit counterexample to
   the Hinrichs--Vybiral conjecture", arXiv:2609.21733, https://arxiv.org/abs/2609.21733.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.Analysis.PositiveDefinite.AddGroup

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Basic.Complex.Basic

/-!
# Definitions for the Counterexample to the Hinrichs--Vybíral Conjecture

Core definitions and foundational equivalences for Jan Vybíral's explicit counterexample to
Conjecture 2 of Hinrichs and Vybíral (`arXiv:2609.21733`).

## Main declarations

- `Papers.arxiv_2609_21733.kernelMatrix` and `realKernelMatrix`: difference-kernel matrices
  $[f(x_j - x_k)]_{j,k=1}^n$.
- `Papers.arxiv_2609_21733.allOnesMatrix`: the $n \times n$ all-ones matrix
  $J_n = \mathbf{1}\mathbf{1}^T$.
- `Papers.arxiv_2609_21733.IsRealPositiveDefinite`: positive definiteness of a real-valued
  function on an additive commutative group, together with quadratic-form and Loewner-order
  characterizations.
- `Papers.arxiv_2609_21733.HinrichsVybiralConjecture`: formal statement of Conjecture 2 of
  Hinrichs and Vybíral.
- `Papers.arxiv_2609_21733.elemSymm`, `counterexamplePoly`, `counterexampleFun`,
  `counterexamplePoints`, and `counterexampleWeights`: the seven-dimensional multiaffine
  polynomial $P$, trigonometric polynomial $f$, eight test points $x_0, \dots, x_7$, and
  sign weights $c_0, \dots, c_7$.

## Source correspondence

- `HV_Conjecure.tex`, Section 1 and Section 2.

## Formalization Notes

None.
-/

public section

open scoped ComplexOrder MatrixOrder

namespace Papers.arxiv_2609_21733

open Complex Real Matrix
open scoped BigOperators ComplexConjugate

section KernelAndAllOnes

/-- The complex difference-kernel matrix $K_f(X) = [f(x_j - x_k)]_{j,k=1}^n$ associated to a
function $f : G \to \mathbb{C}$ and a tuple of points $x_1, \dots, x_n \in G$. -/
def kernelMatrix {G : Type*} [AddGroup G] (f : G → ℂ) {n : ℕ} (x : Fin n → G) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k => f (x j - x k)

@[simp]
theorem kernelMatrix_apply {G : Type*} [AddGroup G] (f : G → ℂ) {n : ℕ} (x : Fin n → G)
    (j k : Fin n) : kernelMatrix f x j k = f (x j - x k) := by
  simp [kernelMatrix]

/-- The real difference-kernel matrix $[f(x_j - x_k)]_{j,k=1}^n$ associated to a real-valued
function $f : G \to \mathbb{R}$ and a tuple of points $x_1, \dots, x_n \in G$. -/
def realKernelMatrix {G : Type*} [AddGroup G] (f : G → ℝ) {n : ℕ} (x : Fin n → G) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k => f (x j - x k)

@[simp]
theorem realKernelMatrix_apply {G : Type*} [AddGroup G] (f : G → ℝ) {n : ℕ} (x : Fin n → G)
    (j k : Fin n) : realKernelMatrix f x j k = f (x j - x k) := by
  simp [realKernelMatrix]

/-- Embedding the real kernel matrix into $\mathbb{C}^{n \times n}$ agrees with `kernelMatrix`
of the complexified function. -/
theorem kernelMatrix_ofReal_eq_map {G : Type*} [AddGroup G] (f : G → ℝ) {n : ℕ} (x : Fin n → G) :
    kernelMatrix (fun y => (f y : ℂ)) x = (realKernelMatrix f x).map Complex.ofReal := by
  ext j k
  simp

/-- The $n \times n$ all-ones matrix $J_n = \mathbf{1}\mathbf{1}^T$. -/
def allOnesMatrix (n : ℕ) (R : Type*) [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun _ _ => 1

@[simp]
theorem allOnesMatrix_apply (n : ℕ) (R : Type*) [One R] (j k : Fin n) :
    allOnesMatrix n R j k = 1 := by
  simp [allOnesMatrix]

/-- The real all-ones matrix $J_n$ is positive semidefinite. -/
theorem allOnesMatrix_posSemidef_real (n : ℕ) : (allOnesMatrix n ℝ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext j k
    simp
  · intro c
    have hsum :
        star c ⬝ᵥ (allOnesMatrix n ℝ *ᵥ c) = (∑ j : Fin n, c j) ^ 2 := by
      simp only [dotProduct, mulVec, allOnesMatrix_apply, Pi.star_apply, star_trivial, one_mul,
        sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hsum]
    exact sq_nonneg _

/-- The complex all-ones matrix $J_n$ is positive semidefinite. -/
theorem allOnesMatrix_posSemidef_complex (n : ℕ) : (allOnesMatrix n ℂ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext j k
    simp
  · intro c
    have hsum :
        star c ⬝ᵥ (allOnesMatrix n ℂ *ᵥ c) =
          (((Complex.normSq (∑ j : Fin n, c j)) : ℝ) : ℂ) := by
      simp only [dotProduct, mulVec, allOnesMatrix_apply, Pi.star_apply, one_mul,
        Finset.sum_mul, Finset.mul_sum, Complex.normSq_eq_conj_mul_self, map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Complex.star_def]
    rw [hsum]
    exact_mod_cast Complex.normSq_nonneg (∑ j : Fin n, c j)

end KernelAndAllOnes

section PositiveDefiniteness

/-- A real-valued function $f : G \to \mathbb{R}$ on an additive commutative group is positive
definite when its complexification $x \mapsto (f(x) : \mathbb{C})$ is positive definite in the
sense of `TauCeti.IsPositiveDefiniteSub`. -/
def IsRealPositiveDefinite {G : Type*} [AddCommGroup G] (f : G → ℝ) : Prop :=
  TauCeti.IsPositiveDefiniteSub (fun x => (f x : ℂ))

/-- Unfolding lemma for `IsRealPositiveDefinite`. -/
theorem isRealPositiveDefinite_def {G : Type*} [AddCommGroup G] (f : G → ℝ) :
    IsRealPositiveDefinite f ↔ TauCeti.IsPositiveDefiniteSub (fun x => (f x : ℂ)) :=
  Iff.rfl

/-- Characterization of `IsRealPositiveDefinite` by nonnegativity of Hermitian quadratic forms
$\sum_{j,k=1}^n \overline{c_j} c_k f(x_j - x_k) \ge 0$ (`\eqref{eq:pd}`). -/
theorem isRealPositiveDefinite_iff_complex_sum_nonneg {G : Type*} [AddCommGroup G] (f : G → ℝ) :
    IsRealPositiveDefinite f ↔
      ∀ (n : ℕ) (c : Fin n → ℂ) (x : Fin n → G),
        0 ≤ ∑ j, ∑ k, star (c j) * c k * (f (x j - x k) : ℂ) := by
  rw [isRealPositiveDefinite_def, TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  simp only [Complex.star_def]
  constructor
  · intro h n c x
    simpa [starRingEnd_self_apply, mul_comm, mul_left_comm, mul_assoc] using
      h n (fun j => starRingEnd ℂ (c j)) x
  · intro h n c x
    simpa [starRingEnd_self_apply, mul_comm, mul_left_comm, mul_assoc] using
      h n (fun j => starRingEnd ℂ (c j)) x

/-- For an even real-valued function ($f(-x) = f(x)$), positive definiteness is equivalent to
nonnegativity of all real quadratic forms $\sum_{j,k=1}^n c_j c_k f(x_j - x_k) \ge 0$. -/
theorem isRealPositiveDefinite_iff_real_sum_nonneg {G : Type*} [AddCommGroup G] {f : G → ℝ}
    (heven : ∀ x : G, f (-x) = f x) :
    IsRealPositiveDefinite f ↔
      ∀ (n : ℕ) (c : Fin n → ℝ) (x : Fin n → G),
        0 ≤ ∑ j, ∑ k, c j * c k * f (x j - x k) := by
  rw [isRealPositiveDefinite_iff_complex_sum_nonneg]
  constructor
  · intro h n c x
    have hc := h n (fun j => (c j : ℂ)) x
    have heq :
        (∑ j : Fin n, ∑ k : Fin n,
            star ((c j : ℂ)) * (c k : ℂ) * (f (x j - x k) : ℂ)) =
          ((∑ j : Fin n, ∑ k : Fin n, c j * c k * f (x j - x k) : ℝ) : ℂ) := by
      simp only [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [heq] at hc
    exact_mod_cast hc
  · intro h n c x
    let a : Fin n → ℝ := fun j => (c j).re
    let b : Fin n → ℝ := fun j => (c j).im
    have ha : 0 ≤ ∑ j, ∑ k, a j * a k * f (x j - x k) := h n a x
    have hb : 0 ≤ ∑ j, ∑ k, b j * b k * f (x j - x k) := h n b x
    have hskew :
        ∑ j : Fin n, ∑ k : Fin n, (a j * b k - b j * a k) * f (x j - x k) = 0 := by
      have hswap :
          ∑ j : Fin n, ∑ k : Fin n, b j * a k * f (x j - x k) =
            ∑ j : Fin n, ∑ k : Fin n, a j * b k * f (x j - x k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        have hsym : f (x k - x j) = f (x j - x k) := by
          rw [← neg_sub, heven]
        rw [hsym]
        ring
      calc
        ∑ j : Fin n, ∑ k : Fin n, (a j * b k - b j * a k) * f (x j - x k)
            = (∑ j : Fin n, ∑ k : Fin n, a j * b k * f (x j - x k)) -
                ∑ j : Fin n, ∑ k : Fin n, b j * a k * f (x j - x k) := by
              simp only [sub_mul, Finset.sum_sub_distrib]
        _ = 0 := sub_eq_zero.mpr hswap.symm
    have hquad_eq :
        (∑ j : Fin n, ∑ k : Fin n, star (c j) * c k * (f (x j - x k) : ℂ)) =
          (((∑ j, ∑ k, a j * a k * f (x j - x k) +
              ∑ j, ∑ k, b j * b k * f (x j - x k)) : ℝ) : ℂ) +
            Complex.I *
              ((∑ j, ∑ k, (a j * b k - b j * a k) * f (x j - x k) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_add, Complex.ofReal_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      apply Complex.ext
      · simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.I_re,
          Complex.I_im, a, b]
        ring
      · simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.I_re,
          Complex.I_im, a, b]
        ring
    rw [hquad_eq, hskew, Complex.ofReal_zero, mul_zero, add_zero]
    exact_mod_cast add_nonneg ha hb

/-- Every additive character $x \mapsto e^{i L(x)}$ for $L : G \to+ \mathbb{R}$ is positive
definite (`\eqref{eq:pd}`). -/
theorem isPositiveDefiniteSub_exp_i_addMonoidHom {G : Type*} [AddCommGroup G] (L : G →+ ℝ) :
    TauCeti.IsPositiveDefiniteSub (fun x => Complex.exp (Complex.I * (L x : ℂ))) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro n c v
  have hfactor : ∀ j k : Fin n,
      c j * starRingEnd ℂ (c k) * Complex.exp (Complex.I * (L (v j - v k) : ℂ)) =
        (c j * Complex.exp (Complex.I * (L (v j) : ℂ))) *
          star (c k * Complex.exp (Complex.I * (L (v k) : ℂ))) := by
    intro j k
    have hL : (L (v j - v k) : ℂ) = (L (v j) : ℂ) - (L (v k) : ℂ) := by
      simp [map_sub]
    have hconj :
        star (Complex.exp (Complex.I * (L (v k) : ℂ))) =
          Complex.exp (-(Complex.I * (L (v k) : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp [Complex.conj_ofReal]
    rw [hL, mul_sub, sub_eq_add_neg, Complex.exp_add, star_mul, hconj, ← Complex.star_def]
    ring
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => hfactor j k]
  have hsq :
      ∑ j : Fin n, ∑ k : Fin n,
          (c j * Complex.exp (Complex.I * (L (v j) : ℂ))) *
            star (c k * Complex.exp (Complex.I * (L (v k) : ℂ))) =
        (((Complex.normSq
          (∑ j : Fin n, c j * Complex.exp (Complex.I * (L (v j) : ℂ)))) : ℝ) : ℂ) := by
    simp only [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [Complex.star_def]
    ring
  rw [hsq]
  exact_mod_cast Complex.normSq_nonneg _

/-- Every cosine character $x \mapsto \cos(L(x))$ for $L : G \to+ \mathbb{R}$ is real positive
definite. -/
theorem isRealPositiveDefinite_cos_addMonoidHom {G : Type*} [AddCommGroup G] (L : G →+ ℝ) :
    IsRealPositiveDefinite (fun x => Real.cos (L x)) := by
  rw [isRealPositiveDefinite_def]
  have hcos :
      (fun x : G => (Real.cos (L x) : ℂ)) =
        fun x =>
          ((1 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (L x : ℂ)) +
            ((1 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((-L) x : ℂ)) := by
    ext x
    rw [Complex.ofReal_cos, Complex.cos]
    simp only [AddMonoidHom.neg_apply, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat, mul_comm Complex.I]
    ring
  rw [hcos]
  have hhalf : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := by
    exact_mod_cast (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  exact (isPositiveDefiniteSub_exp_i_addMonoidHom L).const_mul hhalf |>.add
    ((isPositiveDefiniteSub_exp_i_addMonoidHom (-L)).const_mul hhalf)

end PositiveDefiniteness

section ConjectureStatement

/-- Equivalence between the Loewner inequality $K_f(X) \succeq \frac{1}{n} J_n$
(`\eqref{eq:conjecture}`) and the real quadratic form inequality
$\sum_{j,k=1}^n c_j c_k f(x_j - x_k) \ge \frac{1}{n}(\sum_{j=1}^n c_j)^2$ (`\eqref{eq:quadratic}`)
for even real-valued functions $f$. -/
theorem realKernelMatrix_ge_inv_card_allOnes_iff {G : Type*} [AddGroup G] {f : G → ℝ}
    (heven : ∀ x : G, f (-x) = f x) {n : ℕ} (x : Fin n → G) :
    ((n : ℝ)⁻¹ • allOnesMatrix n ℝ) ≤ realKernelMatrix f x ↔
      ∀ c : Fin n → ℝ,
        (n : ℝ)⁻¹ * (∑ j : Fin n, c j) ^ 2 ≤
          ∑ j : Fin n, ∑ k : Fin n, c j * c k * f (x j - x k) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hherm : (realKernelMatrix f x - (n : ℝ)⁻¹ • allOnesMatrix n ℝ).IsHermitian := by
    ext j k
    have hsym : f (x k - x j) = f (x j - x k) := by
      rw [← neg_sub, heven]
    simp [conjTranspose_apply, hsym]
  have hexp : ∀ c : Fin n → ℝ,
      star c ⬝ᵥ ((realKernelMatrix f x - (n : ℝ)⁻¹ • allOnesMatrix n ℝ) *ᵥ c) =
        (∑ j : Fin n, ∑ k : Fin n, c j * c k * f (x j - x k)) -
          (n : ℝ)⁻¹ * (∑ j : Fin n, c j) ^ 2 := by
    intro c
    simp only [dotProduct, mulVec, Matrix.sub_apply, realKernelMatrix_apply, Matrix.smul_apply,
      allOnesMatrix_apply, smul_eq_mul, Pi.star_apply, star_trivial, mul_one, Finset.mul_sum,
      sq, Finset.sum_mul, mul_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
  refine ⟨fun ⟨_, hquad⟩ c => ?_, fun hquad => ⟨hherm, fun c => ?_⟩⟩
  · linarith [hquad c, hexp c]
  · linarith [hquad c, hexp c]

/-- Conjecture 2 of Hinrichs and Vybíral (`\eqref{eq:conjecture}`): every bounded, continuous,
nonnegative, positive definite function $f : \mathbb{R}^d \to \mathbb{R}$ with $f(0) = 1$
satisfies $[f(x_j - x_k)]_{j,k=1}^n \succeq \frac{1}{n} J_n$ for every $n \ge 1$ and every
choice of points $x_1, \dots, x_n \in \mathbb{R}^d$. -/
def HinrichsVybiralConjecture : Prop :=
  ∀ (d : ℕ) (f : (Fin d → ℝ) → ℝ),
    Bornology.IsBounded (Set.range f) →
    Continuous f →
    (∀ x, 0 ≤ f x) →
    IsRealPositiveDefinite f →
    f 0 = 1 →
    ∀ (n : ℕ), 0 < n → ∀ (x : Fin n → (Fin d → ℝ)),
      ((n : ℝ)⁻¹ • allOnesMatrix n ℝ) ≤ realKernelMatrix f x

/-- Unfolding lemma for `HinrichsVybiralConjecture`. -/
theorem hinrichsVybiralConjecture_def :
    HinrichsVybiralConjecture ↔
      ∀ (d : ℕ) (f : (Fin d → ℝ) → ℝ),
        Bornology.IsBounded (Set.range f) →
        Continuous f →
        (∀ x, 0 ≤ f x) →
        IsRealPositiveDefinite f →
        f 0 = 1 →
        ∀ (n : ℕ), 0 < n → ∀ (x : Fin n → (Fin d → ℝ)),
          ((n : ℝ)⁻¹ • allOnesMatrix n ℝ) ≤ realKernelMatrix f x :=
  Iff.rfl

end ConjectureStatement

section CounterexampleObjects

/-- The $r$-th elementary symmetric polynomial $E_r(y_1, \dots, y_d)$ evaluated at
$y \in \mathbb{R}^d$. -/
noncomputable def elemSymm {d : ℕ} (r : ℕ) (y : Fin d → ℝ) : ℝ :=
  MvPolynomial.eval y (MvPolynomial.esymm (Fin d) ℝ r)

/-- Explicit expansion of $E_r(y)$ as the sum over $r$-element subsets of $\{1, \dots, d\}$. -/
theorem elemSymm_eq_sum_powersetCard {d : ℕ} (r : ℕ) (y : Fin d → ℝ) :
    elemSymm r y = ∑ s ∈ Finset.univ.powersetCard r, ∏ j ∈ s, y j := by
  simp [elemSymm, MvPolynomial.esymm, map_sum, map_prod]

@[simp]
theorem elemSymm_zero {d : ℕ} (y : Fin d → ℝ) : elemSymm 0 y = 1 := by
  simp [elemSymm]

/-- The seven-variable multiaffine polynomial (`\eqref{eq:P}`)
$P(y) = \frac{21 + 4 E_2(y) + 4 E_3(y) + E_4(y)}{280}$. -/
noncomputable def counterexamplePoly (y : Fin 7 → ℝ) : ℝ :=
  (21 + 4 * elemSymm 2 y + 4 * elemSymm 3 y + elemSymm 4 y) / 280

/-- Unfolding lemma for `counterexamplePoly`. -/
theorem counterexamplePoly_def (y : Fin 7 → ℝ) :
    counterexamplePoly y =
      (21 + 4 * elemSymm 2 y + 4 * elemSymm 3 y + elemSymm 4 y) / 280 := by
  simp [counterexamplePoly]

/-- The counterexample function $f(x) = P(\cos x_1, \dots, \cos x_7)$ on $\mathbb{R}^7$
(`\eqref{eq:P}`). -/
noncomputable def counterexampleFun (x : Fin 7 → ℝ) : ℝ :=
  counterexamplePoly (fun j => Real.cos (x j))

/-- Unfolding lemma for `counterexampleFun`. -/
theorem counterexampleFun_def (x : Fin 7 → ℝ) :
    counterexampleFun x = counterexamplePoly (fun j => Real.cos (x j)) := by
  simp [counterexampleFun]

/-- The eight points $x_0 = 0$ and $x_j = \pi \mathbf{e}_j$ ($1 \le j \le 7$) in $\mathbb{R}^7$
(`\eqref{eq:points}`). -/
noncomputable def counterexamplePoints : Fin 8 → (Fin 7 → ℝ) :=
  Fin.cases 0 (fun j => Pi.single j Real.pi)

@[simp]
theorem counterexamplePoints_zero : counterexamplePoints 0 = 0 := by
  simp [counterexamplePoints]

@[simp]
theorem counterexamplePoints_succ (j : Fin 7) :
    counterexamplePoints j.succ = Pi.single j Real.pi := by
  simp [counterexamplePoints]

/-- The eight coefficients $c_0 = -1$ and $c_1 = \dots = c_7 = 1$ used to violate
`\eqref{eq:quadratic}`. -/
def counterexampleWeights : Fin 8 → ℝ :=
  Fin.cases (-1) (fun _ => 1)

@[simp]
theorem counterexampleWeights_zero : counterexampleWeights 0 = -1 := by
  simp [counterexampleWeights]

@[simp]
theorem counterexampleWeights_succ (j : Fin 7) : counterexampleWeights j.succ = 1 := by
  simp [counterexampleWeights]

end CounterexampleObjects

end Papers.arxiv_2609_21733
