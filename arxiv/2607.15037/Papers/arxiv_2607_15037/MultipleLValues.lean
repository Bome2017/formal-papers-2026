module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Iju, Takashi Nakamura, "Double
   $L$-values of Negative Weight Admitting Series Representations", arXiv:2607.15037,
   https://arxiv.org/abs/2607.15037. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.Basic
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Finite Fourier Expansion and Arakawa–Kaneko Multiple $L$-Values

This module formalizes the foundational definitions and convergence results from Section 1 of
Daiki Iju and Takashi Nakamura, *"Double $L$-values of Negative Weight Admitting Series
Representations"* (`arXiv:2607.15037`), under standard Lean axioms:

* the canonical primitive $m$-th root of unity $\xi_m = \exp(2\pi i / m)$, its relation to the
  standard additive character on $\mathbb{Z}/m\mathbb{Z}$, the character family
  $\varphi_a(x) = \xi_m^{ax}$, the discrete Fourier coefficients $\hat{f}(a)$, the finite Fourier
  inversion identity $f(x) = \sum_{a \in \mathbb{Z}/m\mathbb{Z}} \hat{f}(a)\varphi_a(x)$, and the
  $\mathbb{C}$-linear basis $\{\varphi_a\}_{a \in \mathbb{Z}/m\mathbb{Z}}$ of
  $(\mathbb{Z}/m\mathbb{Z}) \to \mathbb{C}$;
* the Arakawa–Kaneko multiple $L$-values $L_\ast(k_1, \dots, k_n; f_1, \dots, f_n)$ and
  $L_{\shuffle}(k_1, \dots, k_n; f_1, \dots, f_n)$ for arbitrary depth $n$ and integer weights
  $k : \mathrm{Fin}\,n \to \mathbb{Z}$, defined via the limit as $R \to \infty$ of finite partial
  sums over $R \ge m_1 > \cdots > m_n > 0$, together with explicit depth-$1$ and depth-$2$
  nested sum formulas and absolute convergence when $k_1 \ge 2$ and $k_i \ge 1$;
* validity of the Arakawa–Kaneko $k_1 = 1$ convergence criterion in depth $1$
  ($L_\ast(1; f_1)$ and $L_{\shuffle}(1; f_1)$ converge if and only if
  $\sum_{y \in \mathbb{Z}/m\mathbb{Z}} f_1(y) = 0$), unconditional proof of the
  Ageji–Iju–Nakamura existence theorem for convergent double $L$-values $L_\ast(j, k; 1, f_2)$ on
  $\mathbb{Z}/2\mathbb{Z}$ for every integer $j \le 1$, and the resulting depth-$2$
  counterexample refuting the necessity direction of the $k_1 = 1$ criterion for both $L_\ast$
  and $L_{\shuffle}$.

## Main declarations

- `Papers.arxiv_2607_15037.primitiveRootExp`,
  `Papers.arxiv_2607_15037.fourierBasisFun`,
  `Papers.arxiv_2607_15037.fourierCoeff`,
  `Papers.arxiv_2607_15037.fourier_expansion`,
  `Papers.arxiv_2607_15037.fourierBasis`: primitive root $\xi_m = \exp(2\pi i / m)$, finite
  Fourier expansion, and basis of $\mathcal{F}(\mathbb{Z}/m\mathbb{Z}; \mathbb{C})$
- `Papers.arxiv_2607_15037.multipleLStarTerm`,
  `Papers.arxiv_2607_15037.multipleLShuffleTerm`,
  `Papers.arxiv_2607_15037.multipleLStarPartialSum`,
  `Papers.arxiv_2607_15037.multipleLShufflePartialSum`,
  `Papers.arxiv_2607_15037.MultipleLStarConverges`,
  `Papers.arxiv_2607_15037.MultipleLShuffleConverges`,
  `Papers.arxiv_2607_15037.multipleLStar`,
  `Papers.arxiv_2607_15037.multipleLShuffle`: Arakawa–Kaneko multiple $L$-value terms, bounded
  partial sums, convergence predicates, and limit values
- `Papers.arxiv_2607_15037.multipleLStarPartialSum_singleton`,
  `Papers.arxiv_2607_15037.multipleLShufflePartialSum_singleton`,
  `Papers.arxiv_2607_15037.multipleLStarPartialSum_pair`,
  `Papers.arxiv_2607_15037.multipleLShufflePartialSum_pair`: explicit depth-$1$ and depth-$2$
  finite partial sum formulas
- `Papers.arxiv_2607_15037.summable_norm_multipleLStarTerm`,
  `Papers.arxiv_2607_15037.summable_norm_multipleLShuffleTerm`,
  `Papers.arxiv_2607_15037.multipleLStar_eq_tsum_of_ge_two`,
  `Papers.arxiv_2607_15037.multipleLShuffle_eq_tsum_of_ge_two`: absolute convergence and
  unconditional series representations when $k_1 \ge 2$ and $k_i \ge 1$
- `Papers.arxiv_2607_15037.multipleLStarConverges_singleton_one_iff`,
  `Papers.arxiv_2607_15037.ainSecondSeq`,
  `Papers.arxiv_2607_15037.exists_convergent_double_L_star_of_le_one`,
  `Papers.arxiv_2607_15037.arakawa_kaneko_prop_A_counterexample`: depth-$1$ convergence
  equivalence, the Ageji–Iju–Nakamura construction for $j \le 1$, and the depth-$2$
  counterexample at $(k_1, k_2) = (1, 2)$

## Source correspondence

Corresponds to Section 1 (`IN_paper.tex`, lines 84–134) of `arXiv:2607.15037`:
- Equation `\label{f1}` and basis remark (lines 87–97):
  `Papers.arxiv_2607_15037.primitiveRootExp`,
  `Papers.arxiv_2607_15037.isPrimitiveRoot_primitiveRootExp`,
  `Papers.arxiv_2607_15037.fourierBasisFun`,
  `Papers.arxiv_2607_15037.fourierCoeff`,
  `Papers.arxiv_2607_15037.fourier_expansion`,
  `Papers.arxiv_2607_15037.fourierBasis`
- Definitions of $L_{\shuffle}$ and $L_\ast$ and absolute convergence for $k_1 \ge 2$
  (lines 98–123):
  `Papers.arxiv_2607_15037.multipleLShuffle`,
  `Papers.arxiv_2607_15037.multipleLStar`,
  `Papers.arxiv_2607_15037.summable_norm_multipleLShuffleTerm`,
  `Papers.arxiv_2607_15037.summable_norm_multipleLStarTerm`,
  `Papers.arxiv_2607_15037.multipleLShuffle_eq_tsum_of_ge_two`,
  `Papers.arxiv_2607_15037.multipleLStar_eq_tsum_of_ge_two`
- Proposition A (`\label{prop1}`, lines 125–128) and Theorem B (`\label{th}`, lines 130–134):
  `Papers.arxiv_2607_15037.multipleLStarConverges_singleton_one_iff`,
  `Papers.arxiv_2607_15037.multipleLShuffleConverges_singleton_one_iff`,
  `Papers.arxiv_2607_15037.exists_convergent_double_L_star_of_le_one`,
  `Papers.arxiv_2607_15037.arakawa_kaneko_prop_A_counterexample`,
  `Papers.arxiv_2607_15037.not_forall_double_L_converges_iff_sum_eq_zero`

## Formalization Notes

In equation (1.1) (`\label{f1}`, line 96 of `IN_paper.tex`), the Fourier coefficient formula is
printed as $\hat{f}(a) = \frac{1}{m}\sum_{y \in \mathfrak{R}} f(y)\xi^{-ax}$ with exponent
$-ax$ instead of $-ay$ in the summation variable $y$; `fourierCoeff` uses the intended factor
$\xi^{-ay}$, under which the finite Fourier expansion `fourier_expansion` holds for all $f$.
(Proposition A in `IN_paper.tex` is explicitly cited from Arakawa–Kaneko to record its refutation
by Theorem B.)
-/

public section

namespace Papers.arxiv_2607_15037

open scoped Topology

/-! ### Primitive Roots and Finite Fourier Expansion on `ZMod m` -/

section FiniteFourier

/-- The canonical complex $m$-th root of unity $\xi_m = \exp(2\pi i / m)$. -/
noncomputable def primitiveRootExp (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))

/-- Unfolding identity for `primitiveRootExp`. -/
theorem primitiveRootExp_def (m : ℕ) :
    primitiveRootExp m = Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) := by
  rfl

/-- For every nonzero natural number $m$, $\xi_m = \exp(2\pi i / m)$ is a primitive $m$-th root
of unity in $\mathbb{C}$. -/
theorem isPrimitiveRoot_primitiveRootExp {m : ℕ} [NeZero m] :
    IsPrimitiveRoot (primitiveRootExp m) m := by
  exact Complex.isPrimitiveRoot_exp m (NeZero.ne m)

/-- Evaluating `ZMod.stdAddChar` at an integer cast $(k : \mathrm{ZMod}\,m)$ agrees with the
integer power $(\xi_m)^k$ of $\xi_m = \exp(2\pi i / m)$. -/
theorem stdAddChar_intCast_eq_primitiveRootExp_zpow {m : ℕ} [NeZero m] (k : ℤ) :
    ZMod.stdAddChar (k : ZMod m) = (primitiveRootExp m) ^ k := by
  rw [ZMod.stdAddChar_coe, primitiveRootExp_def, ← Complex.exp_int_mul]
  congr 1
  ring

/-- Evaluating `ZMod.stdAddChar` at a natural number cast $(k : \mathrm{ZMod}\,m)$ agrees with the
natural power $(\xi_m)^k$ of $\xi_m = \exp(2\pi i / m)$. -/
theorem stdAddChar_natCast_eq_primitiveRootExp_pow {m : ℕ} [NeZero m] (k : ℕ) :
    ZMod.stdAddChar (k : ZMod m) = (primitiveRootExp m) ^ k := by
  simpa only [Int.cast_natCast, zpow_natCast] using
    stdAddChar_intCast_eq_primitiveRootExp_zpow (m := m) (k : ℤ)

/-- The $a$-th finite Fourier basis function $\varphi_a : \mathrm{ZMod}\,m \to \mathbb{C}$ given
by $\varphi_a(x) = \xi_m^{ax}$. -/
noncomputable def fourierBasisFun {m : ℕ} [NeZero m] (a : ZMod m) : ZMod m → ℂ :=
  fun x ↦ ZMod.stdAddChar (a * x)

/-- Function-level unfolding identity for `fourierBasisFun`. -/
theorem fourierBasisFun_def {m : ℕ} [NeZero m] (a : ZMod m) :
    fourierBasisFun a = fun x ↦ ZMod.stdAddChar (a * x) := by
  rfl

/-- Pointwise evaluation of `fourierBasisFun` via `ZMod.stdAddChar`. -/
@[simp, grind =]
theorem fourierBasisFun_apply {m : ℕ} [NeZero m] (a x : ZMod m) :
    fourierBasisFun a x = ZMod.stdAddChar (a * x) := by
  rfl

/-- On integer representatives, $\varphi_a(x) = \xi_m^{ax}$. -/
theorem fourierBasisFun_intCast {m : ℕ} [NeZero m] (a x : ℤ) :
    fourierBasisFun (a : ZMod m) (x : ZMod m) = (primitiveRootExp m) ^ (a * x) := by
  rw [fourierBasisFun_apply, ← Int.cast_mul, stdAddChar_intCast_eq_primitiveRootExp_zpow]

/-- On natural number representatives, $\varphi_a(x) = \xi_m^{ax}$. -/
theorem fourierBasisFun_natCast {m : ℕ} [NeZero m] (a x : ℕ) :
    fourierBasisFun (a : ZMod m) (x : ZMod m) = (primitiveRootExp m) ^ (a * x) := by
  rw [fourierBasisFun_apply, ← Nat.cast_mul, stdAddChar_natCast_eq_primitiveRootExp_pow]

/-- The normalized discrete Fourier coefficient
$\hat{f}(a) = \frac{1}{m} \sum_{y \in \mathrm{ZMod}\,m} f(y) \xi_m^{-ay}$ of a function
$f : \mathrm{ZMod}\,m \to \mathbb{C}$. -/
noncomputable def fourierCoeff {m : ℕ} [NeZero m] (f : ZMod m → ℂ) (a : ZMod m) : ℂ :=
  (m : ℂ)⁻¹ * ∑ y : ZMod m, f y * ZMod.stdAddChar (-(a * y))

/-- Unfolding identity for `fourierCoeff`. -/
theorem fourierCoeff_def {m : ℕ} [NeZero m] (f : ZMod m → ℂ) (a : ZMod m) :
    fourierCoeff f a = (m : ℂ)⁻¹ * ∑ y : ZMod m, f y * ZMod.stdAddChar (-(a * y)) := by
  rfl

/-- The normalized Fourier coefficient `fourierCoeff f a` equals $m^{-1}$ times the discrete
Fourier transform `ZMod.dft f a`. -/
theorem fourierCoeff_eq_inv_mul_dft {m : ℕ} [NeZero m] (f : ZMod m → ℂ) (a : ZMod m) :
    fourierCoeff f a = (m : ℂ)⁻¹ * ZMod.dft f a := by
  rw [fourierCoeff_def, ZMod.dft_apply]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [smul_eq_mul, mul_comm (f y), mul_comm a y]

/-- Finite Fourier expansion on $\mathrm{ZMod}\,m$: every $f : \mathrm{ZMod}\,m \to \mathbb{C}$
satisfies $f(x) = \sum_{a \in \mathrm{ZMod}\,m} \hat{f}(a) \varphi_a(x)$. -/
theorem fourier_expansion {m : ℕ} [NeZero m] (f : ZMod m → ℂ) (x : ZMod m) :
    f x = ∑ a : ZMod m, fourierCoeff f a * fourierBasisFun a x := by
  have hinv : (ZMod.dft (N := m) (E := ℂ)).symm (ZMod.dft f) x = f x :=
    congr_fun ((ZMod.dft (N := m) (E := ℂ)).symm_apply_apply f) x
  rw [← hinv, ZMod.invDFT_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [fourierCoeff_eq_inv_mul_dft, fourierBasisFun_apply, smul_eq_mul]
  ring

private lemma fourierCoeff_sum_mul_fourierBasisFun {m : ℕ} [NeZero m] (c : ZMod m → ℂ)
    (b : ZMod m) :
    fourierCoeff (fun x ↦ ∑ a : ZMod m, c a * fourierBasisFun a x) b = c b := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hfun : (fun x ↦ ∑ a : ZMod m, c a * fourierBasisFun a x) =
      (m : ℂ) • (ZMod.dft (N := m) (E := ℂ)).symm c := by
    ext x
    rw [Pi.smul_apply, ZMod.invDFT_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hm, one_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [fourierBasisFun_apply, smul_eq_mul, mul_comm]
  rw [hfun, fourierCoeff_eq_inv_mul_dft, LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hm, one_mul, LinearEquiv.apply_symm_apply]

private noncomputable def fourierLinearEquiv (m : ℕ) [NeZero m] :
    (ZMod m → ℂ) ≃ₗ[ℂ] (ZMod m → ℂ) where
  toFun := fourierCoeff
  map_add' f g := by
    ext a
    simp only [fourierCoeff_eq_inv_mul_dft, Pi.add_apply, map_add, mul_add]
  map_smul' c f := by
    ext a
    simp only [fourierCoeff_eq_inv_mul_dft, LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring
  invFun c x := ∑ a : ZMod m, c a * fourierBasisFun a x
  left_inv f := by
    ext x
    exact (fourier_expansion f x).symm
  right_inv c := by
    ext b
    exact fourierCoeff_sum_mul_fourierBasisFun c b

/-- The family $\{\varphi_a\}_{a \in \mathrm{ZMod}\,m}$ of additive characters forms a
$\mathbb{C}$-linear basis of the function space $\mathrm{ZMod}\,m \to \mathbb{C}$, with
coordinates given by `fourierCoeff`. -/
noncomputable def fourierBasis (m : ℕ) [NeZero m] :
    Module.Basis (ZMod m) ℂ (ZMod m → ℂ) :=
  Module.Basis.ofEquivFun (fourierLinearEquiv m)

/-- The $a$-th vector of `fourierBasis m` is `fourierBasisFun a`. -/
@[simp, grind =]
theorem fourierBasis_apply {m : ℕ} [NeZero m] (a : ZMod m) :
    fourierBasis m a = fourierBasisFun a := by
  classical
  rw [fourierBasis, Module.Basis.coe_ofEquivFun]
  ext x
  dsimp only [fourierLinearEquiv, LinearEquiv.coe_symm_mk]
  rw [Finset.sum_eq_single a]
  · simp only [Pi.single_eq_same, one_mul]
  · intro b _ hba
    simp only [Pi.single_eq_of_ne hba, zero_mul]
  · intro ha
    exact (ha (Finset.mem_univ a)).elim

/-- The $a$-th coordinate of $f$ with respect to `fourierBasis m` is the Fourier coefficient
`fourierCoeff f a`. -/
@[simp, grind =]
theorem fourierBasis_repr_apply {m : ℕ} [NeZero m] (f : ZMod m → ℂ) (a : ZMod m) :
    (fourierBasis m).repr f a = fourierCoeff f a := by
  rfl

end FiniteFourier

/-! ### Arakawa–Kaneko Multiple $L$-Values $L_\ast$ and $L_{\shuffle}$ -/

section MultipleLValues

/-- Canonical embedding of bounded strictly decreasing tuples $x : \mathrm{Fin}\,n \to
\mathrm{Fin}\,R$ (representing $R \ge m_1 > \cdots > m_n > 0$ via $m_{i+1} = x_i + 1$) into
unbounded strictly decreasing tuples $x : \mathrm{Fin}\,n \to \mathbb{N}$. -/
def strictAntiFinEmb (n R : ℕ) :
    {x : Fin n → Fin R // StrictAnti x} ↪ {x : Fin n → ℕ // StrictAnti x} where
  toFun x := ⟨fun i ↦ (x.1 i : ℕ), fun _ _ hij ↦ Fin.lt_def.mp (x.2 hij)⟩
  inj' x y h := by
    ext i
    exact congr_fun (congr_arg Subtype.val h) i

/-- Evaluating `strictAntiFinEmb n R x` at index $i$ returns $(x_i : \mathbb{N})$. -/
@[simp, grind =]
theorem strictAntiFinEmb_apply_coe (n R : ℕ) (x : {x : Fin n → Fin R // StrictAnti x})
    (i : Fin n) :
    (strictAntiFinEmb n R x).1 i = (x.1 i : ℕ) := by
  rfl

/-- Summand of the stuffle-type multiple $L$-value $L_\ast(k_1, \dots, k_n; f_1, \dots, f_n)$ at a
strictly decreasing tuple $m_1 > \cdots > m_n > 0$ parameterized by $m_{i+1} = x(i) + 1$:
$\prod_{i=0}^{n-1} \frac{f_i(x_i + 1)}{(x_i + 1)^{k_i}}$. -/
noncomputable def multipleLStarTerm {m n : ℕ} (k : Fin n → ℤ) (f : Fin n → ZMod m → ℂ)
    (x : {x : Fin n → ℕ // StrictAnti x}) : ℂ :=
  ∏ i : Fin n, f i (x.1 i + 1 : ℕ) / ((x.1 i + 1 : ℂ) ^ (k i))

/-- Unfolding identity for `multipleLStarTerm`. -/
theorem multipleLStarTerm_def {m n : ℕ} (k : Fin n → ℤ) (f : Fin n → ZMod m → ℂ)
    (x : {x : Fin n → ℕ // StrictAnti x}) :
    multipleLStarTerm k f x =
      ∏ i : Fin n, f i (x.1 i + 1 : ℕ) / ((x.1 i + 1 : ℂ) ^ (k i)) := by
  rfl

/-- Summand of the shuffle-type multiple $L$-value
$L_{\shuffle}(k_1, \dots, k_n; f_1, \dots, f_n)$ at a strictly decreasing tuple
$m_1 > \cdots > m_n > 0$ parameterized by $m_{i+1} = x(i) + 1$:
$\frac{f_1(m_1 - m_2)\cdots f_{n-1}(m_{n-1} - m_n) f_n(m_n)}{m_1^{k_1}\cdots m_n^{k_n}}$. -/
noncomputable def multipleLShuffleTerm {m n : ℕ} (k : Fin n → ℤ) (f : Fin n → ZMod m → ℂ)
    (x : {x : Fin n → ℕ // StrictAnti x}) : ℂ :=
  ∏ i : Fin n,
    (let cur : ℕ := x.1 i + 1
     let nxt : ℕ := if h : i.1 + 1 < n then x.1 ⟨i.1 + 1, h⟩ + 1 else 0
     f i ((cur : ℤ) - (nxt : ℤ)) / ((cur : ℂ) ^ (k i)))

/-- Unfolding identity for `multipleLShuffleTerm`. -/
theorem multipleLShuffleTerm_def {m n : ℕ} (k : Fin n → ℤ) (f : Fin n → ZMod m → ℂ)
    (x : {x : Fin n → ℕ // StrictAnti x}) :
    multipleLShuffleTerm k f x =
      ∏ i : Fin n,
        (let cur : ℕ := x.1 i + 1
         let nxt : ℕ := if h : i.1 + 1 < n then x.1 ⟨i.1 + 1, h⟩ + 1 else 0
         f i ((cur : ℤ) - (nxt : ℤ)) / ((cur : ℂ) ^ (k i))) := by
  rfl

/-- Finite partial sum of $L_\ast(k_1, \dots, k_n; f_1, \dots, f_n)$ over strictly decreasing
tuples $R \ge m_1 > \cdots > m_n > 0$. -/
noncomputable def multipleLStarPartialSum {m n : ℕ} (R : ℕ) (k : Fin n → ℤ)
    (f : Fin n → ZMod m → ℂ) : ℂ :=
  ∑ x : {x : Fin n → Fin R // StrictAnti x}, multipleLStarTerm k f (strictAntiFinEmb n R x)

/-- Unfolding identity for `multipleLStarPartialSum`. -/
theorem multipleLStarPartialSum_def {m n : ℕ} (R : ℕ) (k : Fin n → ℤ)
    (f : Fin n → ZMod m → ℂ) :
    multipleLStarPartialSum R k f =
      ∑ x : {x : Fin n → Fin R // StrictAnti x},
        multipleLStarTerm k f (strictAntiFinEmb n R x) := by
  rfl

/-- Finite partial sum of $L_{\shuffle}(k_1, \dots, k_n; f_1, \dots, f_n)$ over strictly
decreasing tuples $R \ge m_1 > \cdots > m_n > 0$. -/
noncomputable def multipleLShufflePartialSum {m n : ℕ} (R : ℕ) (k : Fin n → ℤ)
    (f : Fin n → ZMod m → ℂ) : ℂ :=
  ∑ x : {x : Fin n → Fin R // StrictAnti x}, multipleLShuffleTerm k f (strictAntiFinEmb n R x)

/-- Unfolding identity for `multipleLShufflePartialSum`. -/
theorem multipleLShufflePartialSum_def {m n : ℕ} (R : ℕ) (k : Fin n → ℤ)
    (f : Fin n → ZMod m → ℂ) :
    multipleLShufflePartialSum R k f =
      ∑ x : {x : Fin n → Fin R // StrictAnti x},
        multipleLShuffleTerm k f (strictAntiFinEmb n R x) := by
  rfl

/-- Convergence predicate for the Arakawa–Kaneko multiple $L$-value
$L_\ast(k_1, \dots, k_n; f_1, \dots, f_n)$, asserting that the bounded partial sums over
$R \ge m_1 > \cdots > m_n > 0$ converge in $\mathbb{C}$ as $R \to \infty$. -/
def MultipleLStarConverges {m n : ℕ} (k : Fin n → ℤ) (f : Fin n → ZMod m → ℂ) : Prop :=
  ∃ L : ℂ, Filter.Tendsto (fun R : ℕ ↦ multipleLStarPartialSum R k f) Filter.atTop (nhds L)

/-- Unfolding equivalence for `MultipleLStarConverges`. -/
theorem multipleLStarConverges_def {m n : ℕ} (k : Fin n → ℤ) (f : Fin n → ZMod m → ℂ) :
    MultipleLStarConverges k f ↔
      ∃ L : ℂ,
        Filter.Tendsto (fun R : ℕ ↦ multipleLStarPartialSum R k f) Filter.atTop (nhds L) := by
  rfl

/-- Convergence predicate for the Arakawa–Kaneko multiple $L$-value
$L_{\shuffle}(k_1, \dots, k_n; f_1, \dots, f_n)$, asserting that the bounded partial sums over
$R \ge m_1 > \cdots > m_n > 0$ converge in $\mathbb{C}$ as $R \to \infty$. -/
def MultipleLShuffleConverges {m n : ℕ} (k : Fin n → ℤ) (f : Fin n → ZMod m → ℂ) : Prop :=
  ∃ L : ℂ, Filter.Tendsto (fun R : ℕ ↦ multipleLShufflePartialSum R k f) Filter.atTop (nhds L)

/-- Unfolding equivalence for `MultipleLShuffleConverges`. -/
theorem multipleLShuffleConverges_def {m n : ℕ} (k : Fin n → ℤ) (f : Fin n → ZMod m → ℂ) :
    MultipleLShuffleConverges k f ↔
      ∃ L : ℂ,
        Filter.Tendsto (fun R : ℕ ↦ multipleLShufflePartialSum R k f) Filter.atTop (nhds L) := by
  rfl

/-- The Arakawa–Kaneko stuffle multiple $L$-value
$L_\ast(k_1, \dots, k_n; f_1, \dots, f_n) =
\lim_{R \to \infty} \sum_{R \ge m_1 > \cdots > m_n > 0} \prod_{i=1}^n f_i(m_i)/m_i^{k_i}$. -/
noncomputable def multipleLStar {m n : ℕ} (k : Fin n → ℤ) (f : Fin n → ZMod m → ℂ) : ℂ :=
  Filter.limUnder Filter.atTop (fun R : ℕ ↦ multipleLStarPartialSum R k f)

/-- Unfolding identity for `multipleLStar`. -/
theorem multipleLStar_def {m n : ℕ} (k : Fin n → ℤ) (f : Fin n → ZMod m → ℂ) :
    multipleLStar k f =
      Filter.limUnder Filter.atTop (fun R : ℕ ↦ multipleLStarPartialSum R k f) := by
  rfl

/-- The Arakawa–Kaneko shuffle multiple $L$-value
$L_{\shuffle}(k_1, \dots, k_n; f_1, \dots, f_n)$ defined as the limit as $R \to \infty$ of
`multipleLShufflePartialSum R k f`. -/
noncomputable def multipleLShuffle {m n : ℕ} (k : Fin n → ℤ) (f : Fin n → ZMod m → ℂ) : ℂ :=
  Filter.limUnder Filter.atTop (fun R : ℕ ↦ multipleLShufflePartialSum R k f)

/-- Unfolding identity for `multipleLShuffle`. -/
theorem multipleLShuffle_def {m n : ℕ} (k : Fin n → ℤ) (f : Fin n → ZMod m → ℂ) :
    multipleLShuffle k f =
      Filter.limUnder Filter.atTop (fun R : ℕ ↦ multipleLShufflePartialSum R k f) := by
  rfl

/-- Whenever `MultipleLStarConverges k f` holds, the finite partial sums
`multipleLStarPartialSum R k f` converge to `multipleLStar k f` as $R \to \infty$. -/
theorem tendsto_multipleLStarPartialSum_of_converges {m n : ℕ} {k : Fin n → ℤ}
    {f : Fin n → ZMod m → ℂ} (h : MultipleLStarConverges k f) :
    Filter.Tendsto (fun R : ℕ ↦ multipleLStarPartialSum R k f) Filter.atTop
      (nhds (multipleLStar k f)) := by
  rw [multipleLStar_def]
  exact tendsto_nhds_limUnder h

/-- If `multipleLStarPartialSum R k f` tends to $L$ as $R \to \infty$, then
`multipleLStar k f = L`. -/
theorem multipleLStar_eq_of_tendsto {m n : ℕ} {k : Fin n → ℤ} {f : Fin n → ZMod m → ℂ} {L : ℂ}
    (h : Filter.Tendsto (fun R : ℕ ↦ multipleLStarPartialSum R k f) Filter.atTop (nhds L)) :
    multipleLStar k f = L := by
  rw [multipleLStar_def]
  exact h.limUnder_eq

/-- Whenever `MultipleLShuffleConverges k f` holds, the finite partial sums
`multipleLShufflePartialSum R k f` converge to `multipleLShuffle k f` as $R \to \infty$. -/
theorem tendsto_multipleLShufflePartialSum_of_converges {m n : ℕ} {k : Fin n → ℤ}
    {f : Fin n → ZMod m → ℂ} (h : MultipleLShuffleConverges k f) :
    Filter.Tendsto (fun R : ℕ ↦ multipleLShufflePartialSum R k f) Filter.atTop
      (nhds (multipleLShuffle k f)) := by
  rw [multipleLShuffle_def]
  exact tendsto_nhds_limUnder h

/-- If `multipleLShufflePartialSum R k f` tends to $L$ as $R \to \infty$, then
`multipleLShuffle k f = L`. -/
theorem multipleLShuffle_eq_of_tendsto {m n : ℕ} {k : Fin n → ℤ} {f : Fin n → ZMod m → ℂ} {L : ℂ}
    (h : Filter.Tendsto (fun R : ℕ ↦ multipleLShufflePartialSum R k f) Filter.atTop (nhds L)) :
    multipleLShuffle k f = L := by
  rw [multipleLShuffle_def]
  exact h.limUnder_eq

/-! #### Depth-One and Depth-Two Finite Partial Sum Formulas -/

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (R : ℕ) (g : ℕ → M) :
    ∑ m₁ ∈ Finset.Icc 1 R, g m₁ = ∑ j ∈ Finset.range R, g (j + 1) := by
  have hmap : Finset.Icc 1 R = (Finset.range R).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_range]
    constructor
    · rintro ⟨hx1, hxR⟩
      exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨a, haR, rfl⟩
      omega
  rw [hmap, Finset.sum_map]
  rfl

private def strictAntiFinOneFinEquiv (R : ℕ) :
    {x : Fin 1 → Fin R // StrictAnti x} ≃ Fin R where
  toFun x := x.1 0
  invFun j := ⟨fun _ ↦ j, fun a b hab ↦ absurd (Subsingleton.elim a b) hab.ne⟩
  left_inv x := Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i])
  right_inv _ := rfl

@[simp]
private lemma strictAntiFinOneFinEquiv_symm_apply (R : ℕ) (j : Fin R) (a : Fin 1) :
    ((strictAntiFinOneFinEquiv R).symm j).1 a = j :=
  rfl

private def strictAntiFinTwoSigmaEquiv (R : ℕ) :
    {x : Fin 2 → Fin R // StrictAnti x} ≃ Σ j : Fin R, Fin j.val where
  toFun x := ⟨x.1 0, ⟨(x.1 1).val, x.2 Fin.zero_lt_one⟩⟩
  invFun p :=
    ⟨![p.1, ⟨p.2.val, p.2.isLt.trans p.1.isLt⟩], fun a b hab ↦ by
      fin_cases a <;> fin_cases b
      · exact (lt_irrefl _ hab).elim
      · exact p.2.isLt
      · exact (not_lt_of_ge (Fin.zero_le 1) hab).elim
      · exact (lt_irrefl _ hab).elim⟩
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv p := by
    ext
    · rfl
    · exact heq_of_eq rfl

@[simp]
private lemma strictAntiFinTwoSigmaEquiv_symm_apply_zero (R : ℕ)
    (p : Σ j : Fin R, Fin j.val) :
    ((strictAntiFinTwoSigmaEquiv R).symm p).1 0 = p.1 :=
  rfl

@[simp]
private lemma strictAntiFinTwoSigmaEquiv_symm_apply_one (R : ℕ)
    (p : Σ j : Fin R, Fin j.val) :
    (((strictAntiFinTwoSigmaEquiv R).symm p).1 1 : ℕ) = p.2.val :=
  rfl

/-- Explicit finite-sum formula for `multipleLStarPartialSum` in depth $1$:
$\sum_{m_1 = 1}^R f_1(m_1) / m_1^{k_1}$. -/
theorem multipleLStarPartialSum_singleton {m : ℕ} (R : ℕ) (k₁ : ℤ) (f₁ : ZMod m → ℂ) :
    multipleLStarPartialSum R ![k₁] ![f₁] =
      ∑ m₁ ∈ Finset.Icc 1 R, f₁ m₁ / ((m₁ : ℂ) ^ k₁) := by
  rw [multipleLStarPartialSum_def, ← (strictAntiFinOneFinEquiv R).symm.sum_comp,
    sum_Icc_one_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [multipleLStarTerm_def, Fin.prod_univ_one]
  simp only [Fin.isValue, strictAntiFinEmb_apply_coe, strictAntiFinOneFinEquiv_symm_apply,
    Matrix.cons_val_zero, Nat.cast_add, Nat.cast_one]

/-- Explicit finite-sum formula for `multipleLShufflePartialSum` in depth $1$:
$\sum_{m_1 = 1}^R f_1(m_1) / m_1^{k_1}$. -/
theorem multipleLShufflePartialSum_singleton {m : ℕ} (R : ℕ) (k₁ : ℤ) (f₁ : ZMod m → ℂ) :
    multipleLShufflePartialSum R ![k₁] ![f₁] =
      ∑ m₁ ∈ Finset.Icc 1 R, f₁ m₁ / ((m₁ : ℂ) ^ k₁) := by
  rw [multipleLShufflePartialSum_def, ← (strictAntiFinOneFinEquiv R).symm.sum_comp,
    sum_Icc_one_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [multipleLShuffleTerm_def, Fin.prod_univ_one]
  simp only [Fin.isValue, Fin.val_zero, zero_add, lt_self_iff_false, ↓reduceDIte,
    strictAntiFinEmb_apply_coe, strictAntiFinOneFinEquiv_symm_apply, Matrix.cons_val_zero,
    Nat.cast_zero, Int.cast_zero, sub_zero, Int.cast_natCast]

/-- In depth $1$, the shuffle and stuffle finite partial sums coincide identically. -/
theorem multipleLShufflePartialSum_singleton_eq_multipleLStarPartialSum_singleton {m : ℕ}
    (R : ℕ) (k₁ : ℤ) (f₁ : ZMod m → ℂ) :
    multipleLShufflePartialSum R ![k₁] ![f₁] = multipleLStarPartialSum R ![k₁] ![f₁] := by
  rw [multipleLShufflePartialSum_singleton, multipleLStarPartialSum_singleton]

/-- In depth $1$, $L_{\shuffle}(k_1; f_1)$ converges if and only if $L_\ast(k_1; f_1)$
converges. -/
theorem multipleLShuffleConverges_singleton_iff_multipleLStarConverges_singleton {m : ℕ}
    (k₁ : ℤ) (f₁ : ZMod m → ℂ) :
    MultipleLShuffleConverges ![k₁] ![f₁] ↔ MultipleLStarConverges ![k₁] ![f₁] := by
  simp only [multipleLShuffleConverges_def, multipleLStarConverges_def,
    multipleLShufflePartialSum_singleton_eq_multipleLStarPartialSum_singleton]

/-- In depth $1$, $L_{\shuffle}(k_1; f_1) = L_\ast(k_1; f_1)$. -/
theorem multipleLShuffle_singleton_eq_multipleLStar_singleton {m : ℕ} (k₁ : ℤ)
    (f₁ : ZMod m → ℂ) :
    multipleLShuffle ![k₁] ![f₁] = multipleLStar ![k₁] ![f₁] := by
  rw [multipleLShuffle_def, multipleLStar_def]
  congr 1
  ext R
  exact multipleLShufflePartialSum_singleton_eq_multipleLStarPartialSum_singleton R k₁ f₁

/-- Explicit nested finite-sum formula for `multipleLStarPartialSum` in depth $2$:
$\sum_{m_1 = 1}^R \frac{f_1(m_1)}{m_1^{k_1}}
\sum_{m_2 = 1}^{m_1 - 1} \frac{f_2(m_2)}{m_2^{k_2}}$. -/
theorem multipleLStarPartialSum_pair {m : ℕ} (R : ℕ) (k₁ k₂ : ℤ) (f₁ f₂ : ZMod m → ℂ) :
    multipleLStarPartialSum R ![k₁, k₂] ![f₁, f₂] =
      ∑ m₁ ∈ Finset.Icc 1 R,
        (f₁ m₁ / ((m₁ : ℂ) ^ k₁)) *
          ∑ m₂ ∈ Finset.Icc 1 (m₁ - 1), f₂ m₂ / ((m₂ : ℂ) ^ k₂) := by
  rw [multipleLStarPartialSum_def, ← (strictAntiFinTwoSigmaEquiv R).symm.sum_comp,
    Fintype.sum_sigma, sum_Icc_one_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.add_sub_cancel, sum_Icc_one_eq_sum_range, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [multipleLStarTerm_def, Fin.prod_univ_two]
  simp only [Fin.isValue, strictAntiFinEmb_apply_coe, strictAntiFinTwoSigmaEquiv_symm_apply_zero,
    strictAntiFinTwoSigmaEquiv_symm_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.cast_add, Nat.cast_one]

/-- Explicit nested finite-sum formula for `multipleLShufflePartialSum` in depth $2$:
$\sum_{m_1 = 1}^R \sum_{m_2 = 1}^{m_1 - 1}
\frac{f_1(m_1 - m_2)}{m_1^{k_1}} \frac{f_2(m_2)}{m_2^{k_2}}$. -/
theorem multipleLShufflePartialSum_pair {m : ℕ} (R : ℕ) (k₁ k₂ : ℤ) (f₁ f₂ : ZMod m → ℂ) :
    multipleLShufflePartialSum R ![k₁, k₂] ![f₁, f₂] =
      ∑ m₁ ∈ Finset.Icc 1 R,
        ∑ m₂ ∈ Finset.Icc 1 (m₁ - 1),
          (f₁ ((m₁ : ℤ) - (m₂ : ℤ)) / ((m₁ : ℂ) ^ k₁)) * (f₂ m₂ / ((m₂ : ℂ) ^ k₂)) := by
  rw [multipleLShufflePartialSum_def, ← (strictAntiFinTwoSigmaEquiv R).symm.sum_comp,
    Fintype.sum_sigma, sum_Icc_one_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.add_sub_cancel, sum_Icc_one_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [multipleLShuffleTerm_def, Fin.prod_univ_two]
  have h0 : (0 : Fin 2).1 + 1 < 2 := by decide
  have h0_eq : (⟨(0 : Fin 2).1 + 1, h0⟩ : Fin 2) = 1 := rfl
  have h1 : ¬ ((1 : Fin 2).1 + 1 < 2) := by decide
  simp only [Fin.isValue, h0, ↓reduceDIte, h0_eq, h1, strictAntiFinEmb_apply_coe,
    strictAntiFinTwoSigmaEquiv_symm_apply_zero, strictAntiFinTwoSigmaEquiv_symm_apply_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, Int.cast_zero, sub_zero,
    Int.cast_natCast]

/-- In depth $2$, whenever $f_1$ is constant on $\mathrm{ZMod}\,m$, the shuffle and stuffle
partial sums `multipleLShufflePartialSum` and `multipleLStarPartialSum` agree for every $R$. -/
theorem multipleLShufflePartialSum_pair_eq_of_const_left {m : ℕ} (R : ℕ) (k₁ k₂ : ℤ)
    {f₁ : ZMod m → ℂ} (c : ℂ) (hf₁ : ∀ y, f₁ y = c) (f₂ : ZMod m → ℂ) :
    multipleLShufflePartialSum R ![k₁, k₂] ![f₁, f₂] =
      multipleLStarPartialSum R ![k₁, k₂] ![f₁, f₂] := by
  rw [multipleLShufflePartialSum_pair, multipleLStarPartialSum_pair]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
  rw [hf₁, hf₁]

/-! #### Absolute Convergence for $k_1 \ge 2$ and $k_i \ge 1$ -/

private lemma tendsto_strictAntiFinEmb_finset_atTop (n : ℕ) :
    Filter.Tendsto
      (fun R : ℕ ↦
        (Finset.univ : Finset {x : Fin n → Fin R // StrictAnti x}).map (strictAntiFinEmb n R))
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro s
  let R₀ : ℕ := s.sup fun y ↦ Finset.univ.sup fun i : Fin n ↦ y.1 i + 1
  refine Filter.eventually_atTop.mpr ⟨R₀, fun R hR y hy ↦ ?_⟩
  have hy_lt : ∀ i : Fin n, y.1 i < R := by
    intro i
    have h₁ : y.1 i + 1 ≤ Finset.univ.sup fun j : Fin n ↦ y.1 j + 1 :=
      Finset.le_sup (f := fun j : Fin n ↦ y.1 j + 1) (Finset.mem_univ i)
    have h₂ : (Finset.univ.sup fun j : Fin n ↦ y.1 j + 1) ≤ R₀ :=
      Finset.le_sup (f := fun z : {x : Fin n → ℕ // StrictAnti x} ↦
        Finset.univ.sup fun j : Fin n ↦ z.1 j + 1) hy
    exact Nat.lt_of_succ_le ((h₁.trans h₂).trans hR)
  refine Finset.mem_map.mpr ⟨⟨fun i ↦ ⟨y.1 i, hy_lt i⟩, fun _ _ hij ↦ y.2 hij⟩,
    Finset.mem_univ _, ?_⟩
  ext i
  rfl

private lemma tendsto_sum_strictAntiFinEmb_of_summable {n : ℕ}
    {g : {x : Fin n → ℕ // StrictAnti x} → ℂ} (hg : Summable g) :
    Filter.Tendsto
      (fun R : ℕ ↦ ∑ x : {x : Fin n → Fin R // StrictAnti x}, g (strictAntiFinEmb n R x))
      Filter.atTop (nhds (∑' x, g x)) := by
  have hcomp := hg.hasSum.comp (tendsto_strictAntiFinEmb_finset_atTop n)
  refine hcomp.congr fun R ↦ ?_
  exact Finset.sum_map Finset.univ (strictAntiFinEmb n R) g

private lemma summable_strictAnti_two_one (r : ℕ) :
    Summable (fun x : {x : Fin (r + 1) → ℕ // StrictAnti x} ↦
      (1 / ((x.1 0 + 1 : ℝ) ^ 2)) * ∏ j : Fin r, (1 / (x.1 j.succ + 1 : ℝ))) := by
  let g : {x : Fin (r + 1) → ℕ // Antitone x} → ℝ := fun x ↦
    (1 / ((x.1 0 + 1 : ℝ) ^ 2)) * ∏ j : Fin r, (1 / (x.1 j.succ + 1 : ℝ))
  have hg : Summable g := by
    rw [← (MultipleZeta.antitoneSuccEquiv r).symm.summable_iff]
    refine (summable_sigma_of_nonneg (fun z ↦ by
        dsimp only [Function.comp_apply, g]
        positivity)).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    have hsum : (fun n₀ : ℕ ↦ ∑' y : MultipleZeta.BoundedAntitone r n₀,
        (g ∘ (MultipleZeta.antitoneSuccEquiv r).symm) ⟨n₀, y⟩) =
        fun n₀ : ℕ ↦ MultipleZeta.boundedAntitoneSum n₀ r / ((n₀ + 1 : ℝ) ^ 1) := by
      ext n₀
      rw [tsum_fintype, pow_one, MultipleZeta.boundedAntitoneSum_def]
      simp only [Function.comp_apply, g, MultipleZeta.antitoneSuccEquiv_symm_apply_zero,
        MultipleZeta.antitoneSuccEquiv_symm_apply_succ]
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [sq, ← div_div, div_mul_eq_mul_div]
    rw [hsum]
    exact MultipleZeta.summable_boundedAntitoneSum_div_pow le_rfl r
  let emb : {x : Fin (r + 1) → ℕ // StrictAnti x} → {x : Fin (r + 1) → ℕ // Antitone x} :=
    fun x ↦ ⟨x.1, x.2.antitone⟩
  have hinj : Function.Injective emb := by
    intro x y h
    have hv : (emb x).1 = (emb y).1 := congr_arg Subtype.val h
    exact Subtype.ext hv
  exact (hg.comp_injective hinj).congr fun _ ↦ rfl

private lemma norm_div_cpow_int_le {a : ℕ} {s : ℤ} {p : ℕ} (hs : (p : ℤ) ≤ s) :
    1 / ‖((a + 1 : ℂ) ^ s)‖ ≤ 1 / ((a + 1 : ℝ) ^ p) := by
  have ha1 : (1 : ℝ) ≤ a + 1 := by linarith [Nat.cast_nonneg (α := ℝ) a]
  have hapos : (0 : ℝ) < (a + 1 : ℝ) ^ p := by positivity
  have hn : ‖((a + 1 : ℂ) ^ s)‖ = (a + 1 : ℝ) ^ s := by
    rw [norm_zpow]
    have hc : ((a : ℂ) + 1) = (((a : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hn]
  refine one_div_le_one_div_of_le hapos ?_
  rw [← zpow_natCast]
  exact zpow_le_zpow_right₀ ha1 hs

private lemma summable_prod_div_zpow_of_bounded {m n : ℕ} [NeZero m] (hn : 0 < n)
    {k : Fin n → ℤ} (hk₀ : 2 ≤ k ⟨0, hn⟩) (hk : ∀ i : Fin n, 1 ≤ k i)
    (f : Fin n → ZMod m → ℂ) (idx : {x : Fin n → ℕ // StrictAnti x} → Fin n → ZMod m) :
    Summable (fun x : {x : Fin n → ℕ // StrictAnti x} ↦
      ∏ i : Fin n, ‖f i (idx x i) / ((x.1 i + 1 : ℂ) ^ (k i))‖) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let M : Fin (r + 1) → ℝ := fun i ↦
    Finset.univ.sup' Finset.univ_nonempty (fun y : ZMod m ↦ ‖f i y‖)
  have hM_nonneg : ∀ i, 0 ≤ M i := fun i ↦
    le_trans (norm_nonneg _) (Finset.le_sup' (fun y : ZMod m ↦ ‖f i y‖) (Finset.mem_univ 0))
  have hmaj : Summable (fun x : {x : Fin (r + 1) → ℕ // StrictAnti x} ↦
      (∏ i : Fin (r + 1), M i) *
        ((1 / ((x.1 0 + 1 : ℝ) ^ 2)) * ∏ j : Fin r, (1 / (x.1 j.succ + 1 : ℝ)))) :=
    (summable_strictAnti_two_one r).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    (fun x ↦ ?_) hmaj
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, mul_assoc]
  have hterm : ∀ (i : Fin (r + 1)) (p : ℕ), (p : ℤ) ≤ k i →
      ‖f i (idx x i) / ((x.1 i + 1 : ℂ) ^ (k i))‖ ≤ M i * (1 / ((x.1 i + 1 : ℝ) ^ p)) := by
    intro i p hip
    rw [norm_div, div_eq_mul_one_div]
    refine mul_le_mul (Finset.le_sup' (fun y : ZMod m ↦ ‖f i y‖) (Finset.mem_univ _))
      (norm_div_cpow_int_le hip) (by positivity) (hM_nonneg i)
  have h0 : ‖f 0 (idx x 0) / ((x.1 0 + 1 : ℂ) ^ (k 0))‖ ≤ M 0 * (1 / ((x.1 0 + 1 : ℝ) ^ 2)) :=
    hterm 0 2 hk₀
  have htail : (∏ j : Fin r, ‖f j.succ (idx x j.succ) / ((x.1 j.succ + 1 : ℂ) ^ (k j.succ))‖) ≤
      (∏ j : Fin r, M j.succ) * ∏ j : Fin r, (1 / (x.1 j.succ + 1 : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
    simpa only [pow_one] using hterm j.succ 1 (hk j.succ)
  calc
    ‖f 0 (idx x 0) / ((x.1 0 + 1 : ℂ) ^ (k 0))‖ *
        (∏ j : Fin r, ‖f j.succ (idx x j.succ) / ((x.1 j.succ + 1 : ℂ) ^ (k j.succ))‖) ≤
      (M 0 * (1 / ((x.1 0 + 1 : ℝ) ^ 2))) *
        ((∏ j : Fin r, M j.succ) * ∏ j : Fin r, (1 / (x.1 j.succ + 1 : ℝ))) :=
      mul_le_mul h0 htail (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        (mul_nonneg (hM_nonneg 0) (by positivity))
    _ = M 0 * ((∏ j : Fin r, M j.succ) *
        (1 / ((x.1 0 + 1 : ℝ) ^ 2) * ∏ j : Fin r, (1 / (x.1 j.succ + 1 : ℝ)))) := by ring

/-- When $n > 0$, $k_1 \ge 2$, and $k_i \ge 1$ for all $i$, the series of norms
$\sum_{m_1 > \cdots > m_n > 0} \|f_1(m_1)\cdots f_n(m_n)/(m_1^{k_1}\cdots m_n^{k_n})\|$
defining $L_\ast$ is summable. -/
theorem summable_norm_multipleLStarTerm {m n : ℕ} [NeZero m] (hn : 0 < n) {k : Fin n → ℤ}
    (hk₀ : 2 ≤ k ⟨0, hn⟩) (hk : ∀ i : Fin n, 1 ≤ k i) (f : Fin n → ZMod m → ℂ) :
    Summable (fun x ↦ ‖multipleLStarTerm k f x‖) := by
  have h := summable_prod_div_zpow_of_bounded hn hk₀ hk f (fun x i ↦ (x.1 i + 1 : ℕ))
  refine h.congr fun x ↦ ?_
  rw [multipleLStarTerm_def, norm_prod]

/-- When $n > 0$, $k_1 \ge 2$, and $k_i \ge 1$ for all $i$, the series of norms defining
$L_{\shuffle}$ is summable. -/
theorem summable_norm_multipleLShuffleTerm {m n : ℕ} [NeZero m] (hn : 0 < n) {k : Fin n → ℤ}
    (hk₀ : 2 ≤ k ⟨0, hn⟩) (hk : ∀ i : Fin n, 1 ≤ k i) (f : Fin n → ZMod m → ℂ) :
    Summable (fun x ↦ ‖multipleLShuffleTerm k f x‖) := by
  have h := summable_prod_div_zpow_of_bounded hn hk₀ hk f (fun x i ↦
    let cur : ℕ := x.1 i + 1
    let nxt : ℕ := if hlt : i.1 + 1 < n then x.1 ⟨i.1 + 1, hlt⟩ + 1 else 0
    ((cur : ℤ) - (nxt : ℤ) : ZMod m))
  refine h.congr fun x ↦ ?_
  rw [multipleLShuffleTerm_def, norm_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only
  push_cast
  rfl

/-- When $n > 0$, $k_1 \ge 2$, and $k_i \ge 1$ for all $i$, `multipleLStarTerm k f` is
unconditionally summable. -/
theorem summable_multipleLStarTerm {m n : ℕ} [NeZero m] (hn : 0 < n) {k : Fin n → ℤ}
    (hk₀ : 2 ≤ k ⟨0, hn⟩) (hk : ∀ i : Fin n, 1 ≤ k i) (f : Fin n → ZMod m → ℂ) :
    Summable (multipleLStarTerm k f) :=
  (summable_norm_multipleLStarTerm hn hk₀ hk f).of_norm

/-- When $n > 0$, $k_1 \ge 2$, and $k_i \ge 1$ for all $i$, `multipleLShuffleTerm k f` is
unconditionally summable. -/
theorem summable_multipleLShuffleTerm {m n : ℕ} [NeZero m] (hn : 0 < n) {k : Fin n → ℤ}
    (hk₀ : 2 ≤ k ⟨0, hn⟩) (hk : ∀ i : Fin n, 1 ≤ k i) (f : Fin n → ZMod m → ℂ) :
    Summable (multipleLShuffleTerm k f) :=
  (summable_norm_multipleLShuffleTerm hn hk₀ hk f).of_norm

/-- When $n > 0$, $k_1 \ge 2$, and $k_i \ge 1$ for all $i$, the bounded partial sums
`multipleLStarPartialSum R k f` converge to the unconditional series
$\sum_{x} \mathrm{multipleLStarTerm}\,k\,f\,x$ as $R \to \infty$. -/
theorem tendsto_multipleLStarPartialSum_of_ge_two {m n : ℕ} [NeZero m] (hn : 0 < n)
    {k : Fin n → ℤ} (hk₀ : 2 ≤ k ⟨0, hn⟩) (hk : ∀ i : Fin n, 1 ≤ k i)
    (f : Fin n → ZMod m → ℂ) :
    Filter.Tendsto (fun R : ℕ ↦ multipleLStarPartialSum R k f) Filter.atTop
      (nhds (∑' x, multipleLStarTerm k f x)) :=
  tendsto_sum_strictAntiFinEmb_of_summable (summable_multipleLStarTerm hn hk₀ hk f)

/-- When $n > 0$, $k_1 \ge 2$, and $k_i \ge 1$ for all $i$, the bounded partial sums
`multipleLShufflePartialSum R k f` converge to the unconditional series
$\sum_{x} \mathrm{multipleLShuffleTerm}\,k\,f\,x$ as $R \to \infty$. -/
theorem tendsto_multipleLShufflePartialSum_of_ge_two {m n : ℕ} [NeZero m] (hn : 0 < n)
    {k : Fin n → ℤ} (hk₀ : 2 ≤ k ⟨0, hn⟩) (hk : ∀ i : Fin n, 1 ≤ k i)
    (f : Fin n → ZMod m → ℂ) :
    Filter.Tendsto (fun R : ℕ ↦ multipleLShufflePartialSum R k f) Filter.atTop
      (nhds (∑' x, multipleLShuffleTerm k f x)) :=
  tendsto_sum_strictAntiFinEmb_of_summable (summable_multipleLShuffleTerm hn hk₀ hk f)

/-- When $n > 0$, $k_1 \ge 2$, and $k_i \ge 1$ for all $i$, `MultipleLStarConverges k f` holds. -/
theorem multipleLStarConverges_of_ge_two {m n : ℕ} [NeZero m] (hn : 0 < n) {k : Fin n → ℤ}
    (hk₀ : 2 ≤ k ⟨0, hn⟩) (hk : ∀ i : Fin n, 1 ≤ k i) (f : Fin n → ZMod m → ℂ) :
    MultipleLStarConverges k f :=
  ⟨_, tendsto_multipleLStarPartialSum_of_ge_two hn hk₀ hk f⟩

/-- When $n > 0$, $k_1 \ge 2$, and $k_i \ge 1$ for all $i$, `MultipleLShuffleConverges k f`
holds. -/
theorem multipleLShuffleConverges_of_ge_two {m n : ℕ} [NeZero m] (hn : 0 < n) {k : Fin n → ℤ}
    (hk₀ : 2 ≤ k ⟨0, hn⟩) (hk : ∀ i : Fin n, 1 ≤ k i) (f : Fin n → ZMod m → ℂ) :
    MultipleLShuffleConverges k f :=
  ⟨_, tendsto_multipleLShufflePartialSum_of_ge_two hn hk₀ hk f⟩

/-- When $n > 0$, $k_1 \ge 2$, and $k_i \ge 1$ for all $i$, `multipleLStar k f` equals the
unconditionally convergent series $\sum_x \mathrm{multipleLStarTerm}\,k\,f\,x$. -/
theorem multipleLStar_eq_tsum_of_ge_two {m n : ℕ} [NeZero m] (hn : 0 < n) {k : Fin n → ℤ}
    (hk₀ : 2 ≤ k ⟨0, hn⟩) (hk : ∀ i : Fin n, 1 ≤ k i) (f : Fin n → ZMod m → ℂ) :
    multipleLStar k f = ∑' x, multipleLStarTerm k f x :=
  multipleLStar_eq_of_tendsto (tendsto_multipleLStarPartialSum_of_ge_two hn hk₀ hk f)

/-- When $n > 0$, $k_1 \ge 2$, and $k_i \ge 1$ for all $i$, `multipleLShuffle k f` equals the
unconditionally convergent series $\sum_x \mathrm{multipleLShuffleTerm}\,k\,f\,x$. -/
theorem multipleLShuffle_eq_tsum_of_ge_two {m n : ℕ} [NeZero m] (hn : 0 < n) {k : Fin n → ℤ}
    (hk₀ : 2 ≤ k ⟨0, hn⟩) (hk : ∀ i : Fin n, 1 ≤ k i) (f : Fin n → ZMod m → ℂ) :
    multipleLShuffle k f = ∑' x, multipleLShuffleTerm k f x :=
  multipleLShuffle_eq_of_tendsto (tendsto_multipleLShufflePartialSum_of_ge_two hn hk₀ hk f)

end MultipleLValues

/-! ### Depth-One Criterion, Ageji–Iju–Nakamura Construction, and Counterexample -/

section ConvergenceAndTheoremB

private lemma sum_range_mul_eq {M : Type*} [AddCommMonoid M] (N m : ℕ) (g : ℕ → M) :
    ∑ j ∈ Finset.range (N * m), g j =
      ∑ q ∈ Finset.range N, ∑ r ∈ Finset.range m, g (q * m + r) := by
  induction N with
  | zero => simp only [Nat.zero_mul, Finset.range_zero, Finset.sum_empty]
  | succ N ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma sum_range_zmod_shift {m : ℕ} [NeZero m] (f₁ : ZMod m → ℂ) (q : ℕ) :
    (∑ r ∈ Finset.range m, f₁ (q * m + r + 1 : ℕ)) = ∑ y : ZMod m, f₁ y := by
  have hcast : ∀ r : ℕ, ((q * m + r + 1 : ℕ) : ZMod m) = (r : ZMod m) + 1 := by
    intro r
    push_cast
    rw [ZMod.natCast_self, mul_zero, zero_add]
  simp_rw [hcast]
  rw [← Fin.sum_univ_eq_sum_range]
  let e : ZMod m ≃ Fin m :=
    { toFun := fun y ↦ ⟨(y - 1).val, ZMod.val_lt (y - 1)⟩
      invFun := fun r ↦ (r.val : ZMod m) + 1
      left_inv := fun y ↦ by
        dsimp only
        rw [ZMod.natCast_zmod_val, sub_add_cancel]
      right_inv := fun r ↦ by
        ext
        dsimp only
        rw [add_sub_cancel_right, ZMod.val_natCast, Nat.mod_eq_of_lt r.isLt] }
  exact e.symm.sum_comp f₁

private lemma summable_inv_add_one_sq :
    Summable (fun q : ℕ ↦ ((q + 1 : ℝ) ^ 2)⁻¹) := by
  have h := ((Real.summable_nat_pow_inv (p := 2)).mpr (by omega)).comp_injective
    (add_left_injective 1)
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using h

private lemma one_le_two_pow_add_two_sub_one (e : ℕ) : (1 : ℝ) ≤ 2 ^ (e + 2) - 1 := by
  have h4 : (4 : ℝ) ≤ 2 ^ (e + 2) := by
    calc
      (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (e + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

private lemma summable_block_harmonic_diff {m : ℕ} [NeZero m] (f₁ : ZMod m → ℂ) :
    Summable (fun q : ℕ ↦
      (∑ r ∈ Finset.range m, f₁ (q * m + r + 1 : ℕ) / ((q * m + r + 1 : ℕ) : ℂ)) -
        ((∑ y : ZMod m, f₁ y) / (m : ℂ)) * (1 / (q + 1 : ℂ))) := by
  have hm_pos : 0 < m := NeZero.pos m
  let M : ℝ := ∑ r ∈ Finset.range m, ‖f₁ (r + 1 : ℕ)‖
  have hmaj : Summable (fun q : ℕ ↦ (M * (m : ℝ)) * (((q + 1 : ℝ) ^ 2)⁻¹)) :=
    summable_inv_add_one_sq.mul_left _
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hmaj)
  have hrewrite :
      (∑ r ∈ Finset.range m, f₁ (q * m + r + 1 : ℕ) / ((q * m + r + 1 : ℕ) : ℂ)) -
          ((∑ y : ZMod m, f₁ y) / (m : ℂ)) * (1 / (q + 1 : ℂ)) =
        ∑ r ∈ Finset.range m,
          f₁ (r + 1 : ℕ) *
            (1 / ((q * m + r + 1 : ℕ) : ℂ) - 1 / (((q + 1) * m : ℕ) : ℂ)) := by
    rw [← sum_range_zmod_shift f₁ q, div_mul_div_comm, mul_one, Finset.sum_div,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcast : ((q * m + r + 1 : ℕ) : ZMod m) = ((r + 1 : ℕ) : ZMod m) := by
      push_cast
      rw [ZMod.natCast_self, mul_zero, zero_add]
    rw [hcast]
    push_cast
    ring
  rw [hrewrite]
  calc
    ‖∑ r ∈ Finset.range m,
        f₁ (r + 1 : ℕ) * (1 / ((q * m + r + 1 : ℕ) : ℂ) - 1 / (((q + 1) * m : ℕ) : ℂ))‖ ≤
      ∑ r ∈ Finset.range m,
        ‖f₁ (r + 1 : ℕ) * (1 / ((q * m + r + 1 : ℕ) : ℂ) - 1 / (((q + 1) * m : ℕ) : ℂ))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ r ∈ Finset.range m, ‖f₁ (r + 1 : ℕ)‖ * ((m : ℝ) / ((q + 1 : ℝ) ^ 2)) := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hr_lt : r < m := Finset.mem_range.mp hr
      have hqm : (q + 1) * m = q * m + m := Nat.succ_mul q m
      have hqm_ge : q ≤ q * m := Nat.le_mul_of_pos_right q hm_pos
      have ha_ge : q + 1 ≤ q * m + r + 1 := by omega
      have hb_ge : q + 1 ≤ (q + 1) * m := Nat.le_mul_of_pos_right (q + 1) hm_pos
      have hab_le : q * m + r + 1 ≤ (q + 1) * m := by omega
      have ha_pos : (0 : ℝ) < (q * m + r + 1 : ℕ) := by positivity
      have hb_pos : (0 : ℝ) < ((q + 1) * m : ℕ) := by positivity
      have hc : (1 / ((q * m + r + 1 : ℕ) : ℂ) - 1 / (((q + 1) * m : ℕ) : ℂ)) =
          (((1 / ((q * m + r + 1 : ℕ) : ℝ) - 1 / (((q + 1) * m : ℕ) : ℝ)) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hc, Complex.norm_real, one_div, one_div, inv_sub_inv ha_pos.ne' hb_pos.ne',
        Real.norm_of_nonneg
          (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hab_le)) (by positivity)),
        ← Nat.cast_sub hab_le]
      have hden : (q + 1 : ℝ) ^ 2 ≤
          ((q * m + r + 1 : ℕ) : ℝ) * (((q + 1) * m : ℕ) : ℝ) := by
        rw [sq]
        exact mul_le_mul (by exact_mod_cast ha_ge) (by exact_mod_cast hb_ge)
          (by positivity) (by positivity)
      exact div_le_div₀ (Nat.cast_nonneg m) (Nat.cast_le.mpr (by omega)) (by positivity) hden
    _ = (M * (m : ℝ)) * (((q + 1 : ℝ) ^ 2)⁻¹) := by
      rw [← Finset.sum_mul, div_eq_mul_inv, mul_assoc]

private lemma tendsto_mod_harmonic_rem_zero {m : ℕ} [NeZero m] (f₁ : ZMod m → ℂ) :
    Filter.Tendsto
      (fun R : ℕ ↦ ∑ r ∈ Finset.range (R % m),
        f₁ ((R / m) * m + r + 1 : ℕ) / (((R / m) * m + r + 1 : ℕ) : ℂ))
      Filter.atTop (nhds 0) := by
  have hm_pos : 0 < m := NeZero.pos m
  have hm_ne : m ≠ 0 := NeZero.ne m
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun y : ZMod m ↦ ‖f₁ y‖)
  have hC_nonneg : 0 ≤ C :=
    le_trans (norm_nonneg _) (Finset.le_sup' (fun y : ZMod m ↦ ‖f₁ y‖) (Finset.mem_univ 0))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Filter.Tendsto (fun n : ℕ ↦ ((m : ℝ) * C) * ((n : ℝ) + 1)⁻¹)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := (m : ℝ) * C)).mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hub : Filter.Tendsto (fun R : ℕ ↦ ((m : ℝ) * C) / ((R / m : ℕ) + 1 : ℝ))
      Filter.atTop (nhds 0) :=
    (h1.congr fun _ ↦ (div_eq_mul_inv _ _).symm).comp (Nat.tendsto_div_const_atTop hm_ne)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun R ↦ ?_) hub
  calc
    ‖∑ r ∈ Finset.range (R % m),
        f₁ ((R / m) * m + r + 1 : ℕ) / (((R / m) * m + r + 1 : ℕ) : ℂ)‖ ≤
      ∑ r ∈ Finset.range (R % m),
        ‖f₁ ((R / m) * m + r + 1 : ℕ) / (((R / m) * m + r + 1 : ℕ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ Finset.range (R % m), C / ((R / m : ℕ) + 1 : ℝ) := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [norm_div, Complex.norm_natCast]
      have hmul_le : R / m ≤ (R / m) * m := Nat.le_mul_of_pos_right (R / m) hm_pos
      have hden : ((R / m : ℕ) + 1 : ℝ) ≤ (((R / m) * m + r + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : R / m + 1 ≤ (R / m) * m + r + 1)
      exact div_le_div₀ hC_nonneg
        (Finset.le_sup' (fun y : ZMod m ↦ ‖f₁ y‖) (Finset.mem_univ _)) (by positivity) hden
    _ = ((R % m : ℕ) : ℝ) * (C / ((R / m : ℕ) + 1 : ℝ)) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((m : ℝ) * C) / ((R / m : ℕ) + 1 : ℝ) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_lt R hm_pos).le) hC_nonneg)
        (by positivity)

/-- Validity of Arakawa–Kaneko's $k_1 = 1$ convergence criterion in depth $1$: for every nonzero
modulus $m$ and $f_1 : \mathrm{ZMod}\,m \to \mathbb{C}$, $L_\ast(1; f_1)$ converges if and only if
$\sum_{y \in \mathrm{ZMod}\,m} f_1(y) = 0$. -/
theorem multipleLStarConverges_singleton_one_iff {m : ℕ} [NeZero m] (f₁ : ZMod m → ℂ) :
    MultipleLStarConverges ![1] ![f₁] ↔ ∑ y : ZMod m, f₁ y = 0 := by
  have hm_pos : 0 < m := NeZero.pos m
  have hm_ne : m ≠ 0 := NeZero.ne m
  let B : ℕ → ℂ := fun q ↦
    ∑ r ∈ Finset.range m, f₁ (q * m + r + 1 : ℕ) / ((q * m + r + 1 : ℕ) : ℂ)
  let S : ℂ := ∑ y : ZMod m, f₁ y
  let D : ℕ → ℂ := fun q ↦ B q - (S / (m : ℂ)) * (1 / (q + 1 : ℂ))
  have hD : Summable D := summable_block_harmonic_diff f₁
  have hpart : ∀ R : ℕ, multipleLStarPartialSum R ![1] ![f₁] =
      ∑ j ∈ Finset.range R, f₁ (j + 1 : ℕ) / ((j + 1 : ℕ) : ℂ) := by
    intro R
    rw [multipleLStarPartialSum_singleton, sum_Icc_one_eq_sum_range]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [zpow_one]
  constructor
  · rintro ⟨L, hL⟩
    have hmul : Filter.Tendsto (fun N : ℕ ↦ N * m) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop]
      exact fun b ↦ Filter.eventually_atTop.mpr
        ⟨b, fun N hN ↦ le_trans hN (Nat.le_mul_of_pos_right N hm_pos)⟩
    have hsubseq : Filter.Tendsto (fun N : ℕ ↦ ∑ q ∈ Finset.range N, B q)
        Filter.atTop (nhds L) :=
      (hL.comp hmul).congr fun N ↦ by rw [Function.comp_apply, hpart (N * m), sum_range_mul_eq]
    have hdiff := hsubseq.sub hD.hasSum.tendsto_sum_nat
    have hdiff_eq : (fun N : ℕ ↦ (∑ q ∈ Finset.range N, B q) - ∑ q ∈ Finset.range N, D q) =
        fun N : ℕ ↦ (S / (m : ℂ)) * ∑ q ∈ Finset.range N, (1 / (q + 1 : ℂ)) := by
      ext N
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [D, sub_sub_cancel]
    rw [hdiff_eq] at hdiff
    by_contra hS
    have hSm_ne : S / (m : ℂ) ≠ 0 := div_ne_zero hS (Nat.cast_ne_zero.mpr hm_ne)
    have hharm_c : Filter.Tendsto (fun N : ℕ ↦ ∑ q ∈ Finset.range N, (1 / (q + 1 : ℂ)))
        Filter.atTop (nhds ((S / (m : ℂ))⁻¹ * (L - ∑' q, D q))) :=
      (hdiff.const_mul (S / (m : ℂ))⁻¹).congr fun _ ↦ by
        rw [← mul_assoc, inv_mul_cancel₀ hSm_ne, one_mul]
    have hharm_r : Filter.Tendsto (fun N : ℕ ↦ ∑ q ∈ Finset.range N, (1 / (q + 1 : ℝ)))
        Filter.atTop (nhds (((S / (m : ℂ))⁻¹ * (L - ∑' q, D q)).re)) := by
      refine ((Complex.continuous_re.tendsto _).comp hharm_c).congr fun N ↦ ?_
      simp only [Function.comp_apply]
      have hc : (∑ q ∈ Finset.range N, (1 / (q + 1 : ℂ))) =
          (((∑ q ∈ Finset.range N, (1 / (q + 1 : ℝ))) : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, Complex.ofReal_re]
    set L' : ℝ := ((S / (m : ℂ))⁻¹ * (L - ∑' q, D q)).re
    obtain ⟨_, hN₁, hN₂⟩ :=
      ((hharm_r.eventually (gt_mem_nhds (lt_add_one L'))).and
        (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_ge_atTop (L' + 1))).exists
    linarith
  · intro hS
    have hBD : B = D := funext fun q ↦ by simp only [D, S, hS, zero_div, zero_mul, sub_zero]
    have hB : Summable B := hBD ▸ hD
    refine ⟨∑' q, B q, ?_⟩
    have hsplit : ∀ R : ℕ, multipleLStarPartialSum R ![1] ![f₁] =
        (∑ q ∈ Finset.range (R / m), B q) +
          ∑ r ∈ Finset.range (R % m),
            f₁ ((R / m) * m + r + 1 : ℕ) / (((R / m) * m + r + 1 : ℕ) : ℂ) := by
      intro R
      rw [hpart R]
      have hdiv : (R / m) * m + R % m = R := by rw [mul_comm, Nat.div_add_mod]
      conv_lhs => rw [← hdiv]
      rw [Finset.sum_range_add, sum_range_mul_eq]
    have hmain : Filter.Tendsto (fun R : ℕ ↦ ∑ q ∈ Finset.range (R / m), B q)
        Filter.atTop (nhds (∑' q, B q)) :=
      hB.hasSum.tendsto_sum_nat.comp (Nat.tendsto_div_const_atTop hm_ne)
    simpa only [add_zero, ← hsplit] using hmain.add (tendsto_mod_harmonic_rem_zero f₁)

/-- Validity of Arakawa–Kaneko's $k_1 = 1$ convergence criterion for $L_{\shuffle}$ in depth $1$:
$L_{\shuffle}(1; f_1)$ converges if and only if $\sum_{y \in \mathrm{ZMod}\,m} f_1(y) = 0$. -/
theorem multipleLShuffleConverges_singleton_one_iff {m : ℕ} [NeZero m] (f₁ : ZMod m → ℂ) :
    MultipleLShuffleConverges ![1] ![f₁] ↔ ∑ y : ZMod m, f₁ y = 0 := by
  rw [multipleLShuffleConverges_singleton_iff_multipleLStarConverges_singleton,
    multipleLStarConverges_singleton_one_iff]

/-- The Ageji–Iju–Nakamura rational periodic sequence on $\mathbb{Z}/2\mathbb{Z}$ for exponent
$k \in \mathbb{N}$: $f_2(0) = -(2^k - 1)$ and $f_2(1) = 1$, constructed so that the depth-$1$
Dirichlet series $\sum_{m=1}^\infty f_2(m)/m^k$ vanishes identically for $k \ge 2$. -/
def ainSecondSeq (k : ℕ) : ZMod 2 → ℚ :=
  fun x ↦ if x = 0 then -(2 ^ k - 1 : ℚ) else 1

/-- Unfolding identity for `ainSecondSeq`. -/
theorem ainSecondSeq_def (k : ℕ) (x : ZMod 2) :
    ainSecondSeq k x = if x = 0 then -(2 ^ k - 1 : ℚ) else 1 := by
  rfl

/-- At $0 \in \mathrm{ZMod}\,2$, `ainSecondSeq k 0` evaluates to $-(2^k - 1)$. -/
@[simp, grind =]
theorem ainSecondSeq_zero (k : ℕ) : ainSecondSeq k 0 = -(2 ^ k - 1 : ℚ) := by
  rfl

/-- At $1 \in \mathrm{ZMod}\,2$, `ainSecondSeq k 1` evaluates to $1$. -/
@[simp, grind =]
theorem ainSecondSeq_one (k : ℕ) : ainSecondSeq k 1 = 1 := by
  rw [ainSecondSeq_def]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [h10, ↓reduceIte]

/-- For every $k \in \mathbb{N}$, `ainSecondSeq k` is not the zero function on
$\mathbb{Z}/2\mathbb{Z}$. -/
theorem ainSecondSeq_ne_zero (k : ℕ) : ainSecondSeq k ≠ 0 := by
  intro h
  have h1 : ainSecondSeq k 1 = 0 := congr_fun h 1
  rw [ainSecondSeq_one] at h1
  exact one_ne_zero h1

private lemma sum_one_zmod_two_ne_zero : ∑ y : ZMod 2, (1 : ZMod 2 → ℂ) y ≠ 0 := by
  simp only [Pi.one_apply, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
    Nat.cast_ofNat]
  norm_num

private lemma hasSum_ainSecondSeq_div_pow_zero {k : ℕ} (hk : 2 ≤ k) :
    HasSum (fun n : ℕ ↦ (ainSecondSeq k (n + 1 : ℕ) : ℝ) / ((n + 1 : ℝ) ^ k)) 0 := by
  let p : ℕ → ℝ := fun n ↦ 1 / ((n + 1 : ℝ) ^ k)
  let g : ℕ → ℝ := fun n ↦ (ainSecondSeq k (n + 1 : ℕ) : ℝ) / ((n + 1 : ℝ) ^ k)
  have hp_sum : Summable p := by
    have h := ((Real.summable_nat_pow_inv (p := k)).mpr (by omega)).comp_injective
      (add_left_injective 1)
    simpa only [p, Function.comp_def, one_div, Nat.cast_add, Nat.cast_one] using h
  set S : ℝ := ∑' n, p n
  have heven_sum : Summable (fun q : ℕ ↦ p (2 * q)) :=
    hp_sum.comp_injective (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0))
  have hodd : HasSum (fun q : ℕ ↦ p (2 * q + 1)) ((2 ^ k : ℝ)⁻¹ * S) := by
    have hfn : (fun q : ℕ ↦ p (2 * q + 1)) = fun q : ℕ ↦ (2 ^ k : ℝ)⁻¹ * p q := by
      ext q
      dsimp only [p]
      have h2 : ((2 * q + 1 : ℕ) : ℝ) + 1 = 2 * ((q : ℝ) + 1) := by push_cast; ring
      rw [h2, mul_pow]
      ring
    rw [hfn]
    exact hp_sum.hasSum.mul_left (2 ^ k : ℝ)⁻¹
  have hS_eq : (∑' q, p (2 * q)) + (2 ^ k : ℝ)⁻¹ * S = S :=
    (heven_sum.hasSum.even_add_odd hodd).unique hp_sum.hasSum
  have h20 : ((2 : ℕ) : ZMod 2) = 0 := ZMod.natCast_self 2
  have heven : HasSum (fun q : ℕ ↦ g (2 * q)) (S - (2 ^ k : ℝ)⁻¹ * S) := by
    have hval : (∑' q, p (2 * q)) = S - (2 ^ k : ℝ)⁻¹ * S := by linarith
    have hfn : (fun q : ℕ ↦ g (2 * q)) = fun q : ℕ ↦ p (2 * q) := by
      ext q
      dsimp only [g, p]
      have hz : ((2 * q + 1 : ℕ) : ZMod 2) = 1 := by
        rw [Nat.cast_add, Nat.cast_mul, h20, zero_mul, zero_add, Nat.cast_one]
      rw [hz, ainSecondSeq_one, Rat.cast_one]
    rw [hfn, ← hval]
    exact heven_sum.hasSum
  have hodd_g : HasSum (fun q : ℕ ↦ g (2 * q + 1))
      (-(2 ^ k - 1 : ℝ) * ((2 ^ k : ℝ)⁻¹ * S)) := by
    have hfn : (fun q : ℕ ↦ g (2 * q + 1)) =
        fun q : ℕ ↦ -(2 ^ k - 1 : ℝ) * p (2 * q + 1) := by
      ext q
      dsimp only [g, p]
      have hz : ((2 * q + 1 + 1 : ℕ) : ZMod 2) = 0 := by
        have h2q : 2 * q + 1 + 1 = 2 * (q + 1) := by ring
        rw [h2q, Nat.cast_mul, h20, zero_mul]
      rw [hz, ainSecondSeq_zero]
      simp only [Rat.cast_neg, Rat.cast_sub, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one]
      ring
    rw [hfn]
    exact hodd.mul_left (-(2 ^ k - 1 : ℝ))
  have htotal : HasSum g
      ((S - (2 ^ k : ℝ)⁻¹ * S) + -(2 ^ k - 1 : ℝ) * ((2 ^ k : ℝ)⁻¹ * S)) :=
    HasSum.even_add_odd (f := g) heven hodd_g
  have hzero : (S - (2 ^ k : ℝ)⁻¹ * S) + -(2 ^ k - 1 : ℝ) * ((2 ^ k : ℝ)⁻¹ * S) = 0 := by
    have h2ne : (2 ^ k : ℝ) ≠ 0 := by positivity
    field_simp [h2ne]
    ring
  rwa [hzero] at htotal

private lemma one_div_add_one_pow_succ_succ_le {x : ℝ} (hx : 0 < x) (e : ℕ) :
    1 / ((x + 1) ^ (e + 2)) ≤ 1 / (x ^ (e + 1)) - 1 / ((x + 1) ^ (e + 1)) := by
  have hx1 : 0 < x + 1 := by linarith
  have hpow : x ^ e ≤ (x + 1) ^ e := pow_le_pow_left₀ hx.le (by linarith) e
  have hdiff : x ^ e ≤ (x + 1) ^ (e + 1) - x ^ (e + 1) := by
    have hmul : (x + 1) * x ^ e ≤ (x + 1) * (x + 1) ^ e :=
      mul_le_mul_of_nonneg_left hpow hx1.le
    calc
      x ^ e = (x + 1) * x ^ e - x ^ (e + 1) := by ring
      _ ≤ (x + 1) * (x + 1) ^ e - x ^ (e + 1) := sub_le_sub_right hmul _
      _ = (x + 1) ^ (e + 1) - x ^ (e + 1) := by ring
  have hnum : x ^ (e + 1) ≤ (x + 1) * ((x + 1) ^ (e + 1) - x ^ (e + 1)) := by
    calc
      x ^ (e + 1) = x * x ^ e := by ring
      _ ≤ (x + 1) * x ^ e := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (x + 1) * ((x + 1) ^ (e + 1) - x ^ (e + 1)) :=
        mul_le_mul_of_nonneg_left hdiff hx1.le
  rw [one_div (x ^ (e + 1)), one_div ((x + 1) ^ (e + 1)),
    inv_sub_inv (pow_ne_zero _ hx.ne') (pow_ne_zero _ hx1.ne')]
  have hden_pos : 0 < x ^ (e + 1) * (x + 1) ^ (e + 2) := by positivity
  calc
    1 / (x + 1) ^ (e + 2) = x ^ (e + 1) / (x ^ (e + 1) * (x + 1) ^ (e + 2)) := by
      rw [div_mul_cancel_left₀ (pow_ne_zero _ hx.ne'), one_div]
    _ ≤ ((x + 1) * ((x + 1) ^ (e + 1) - x ^ (e + 1))) / (x ^ (e + 1) * (x + 1) ^ (e + 2)) :=
      div_le_div_of_nonneg_right hnum hden_pos.le
    _ = ((x + 1) ^ (e + 1) - x ^ (e + 1)) / (x ^ (e + 1) * (x + 1) ^ (e + 1)) := by
      have hexp : x ^ (e + 1) * (x + 1) ^ (e + 2) =
          (x + 1) * (x ^ (e + 1) * (x + 1) ^ (e + 1)) := by ring
      rw [hexp, mul_div_mul_left _ _ hx1.ne']

private lemma tsum_tail_inv_pow_le (e : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (∑' r : ℕ, 1 / ((r + N + 1 : ℝ) ^ (e + 2))) ≤ 1 / ((N : ℝ) ^ (e + 1)) := by
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun M ↦ ?_
  calc
    (∑ r ∈ Finset.range M, 1 / ((r + N + 1 : ℝ) ^ (e + 2))) ≤
        ∑ r ∈ Finset.range M,
          (1 / (((r + N : ℕ) : ℝ) ^ (e + 1)) - 1 / (((r + 1 + N : ℕ) : ℝ) ^ (e + 1))) := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have hx : (0 : ℝ) < ((r + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r + N)
      have h1 : ((r + N : ℕ) : ℝ) + 1 = (r + N + 1 : ℝ) := by push_cast; ring
      have h2 : ((r + 1 + N : ℕ) : ℝ) = ((r + N : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [h2, ← h1]
      exact one_div_add_one_pow_succ_succ_le hx e
    _ = 1 / (((0 + N : ℕ) : ℝ) ^ (e + 1)) - 1 / (((M + N : ℕ) : ℝ) ^ (e + 1)) :=
      Finset.sum_range_sub' (fun r : ℕ ↦ 1 / (((r + N : ℕ) : ℝ) ^ (e + 1))) M
    _ ≤ 1 / ((N : ℝ) ^ (e + 1)) := by
      rw [Nat.zero_add]
      exact sub_le_self _ (by positivity)

private lemma norm_sum_ainSecondSeq_le (e : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ‖∑ m₂ ∈ Finset.Icc 1 N, (ainSecondSeq (e + 2) m₂ : ℝ) / ((m₂ : ℝ) ^ (e + 2))‖ ≤
      (2 ^ (e + 2) - 1 : ℝ) / ((N : ℝ) ^ (e + 1)) := by
  let g : ℕ → ℝ := fun n ↦ (ainSecondSeq (e + 2) (n + 1 : ℕ) : ℝ) / ((n + 1 : ℝ) ^ (e + 2))
  have hg_zero : HasSum g 0 := hasSum_ainSecondSeq_div_pow_zero (by omega)
  have hg_sum : Summable g := hg_zero.summable
  have hrange : (∑ m₂ ∈ Finset.Icc 1 N, (ainSecondSeq (e + 2) m₂ : ℝ) / ((m₂ : ℝ) ^ (e + 2))) =
      ∑ n ∈ Finset.range N, g n := by
    rw [sum_Icc_one_eq_sum_range]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [g, Nat.cast_add, Nat.cast_one]
  have htail_eq : (∑ n ∈ Finset.range N, g n) = - ∑' r : ℕ, g (r + N) := by
    have hsplit := hg_sum.sum_add_tsum_nat_add N
    rw [hg_zero.tsum_eq] at hsplit
    linarith
  rw [hrange, htail_eq, norm_neg]
  have hC1 : (1 : ℝ) ≤ 2 ^ (e + 2) - 1 := one_le_two_pow_add_two_sub_one e
  have hnorm_g : ∀ n : ℕ, ‖g n‖ ≤ (2 ^ (e + 2) - 1 : ℝ) * (1 / ((n + 1 : ℝ) ^ (e + 2))) := by
    intro n
    dsimp only [g]
    rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ (n + 1 : ℝ) ^ (e + 2)),
      div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [ainSecondSeq_def]
    split_ifs
    · simp only [Rat.cast_neg, Rat.cast_sub, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one, norm_neg]
      exact le_of_eq (Real.norm_of_nonneg (by linarith))
    · simp only [Rat.cast_one, norm_one]
      exact hC1
  have hmaj : Summable (fun r : ℕ ↦
      (2 ^ (e + 2) - 1 : ℝ) * (1 / ((r + N + 1 : ℝ) ^ (e + 2)))) := by
    refine Summable.mul_left _ ?_
    have h := ((Real.summable_nat_pow_inv (p := e + 2)).mpr (by omega)).comp_injective
      (add_left_injective (N + 1))
    simpa only [Function.comp_def, one_div, Nat.cast_add, Nat.cast_one, add_assoc] using h
  have hnorm_sum : Summable (fun r : ℕ ↦ ‖g (r + N)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun r ↦ by simpa only [Nat.cast_add, add_assoc] using hnorm_g (r + N)) hmaj
  calc
    ‖∑' r : ℕ, g (r + N)‖ ≤ ∑' r : ℕ, ‖g (r + N)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' r : ℕ, (2 ^ (e + 2) - 1 : ℝ) * (1 / ((r + N + 1 : ℝ) ^ (e + 2))) :=
      hnorm_sum.tsum_le_tsum
        (fun r ↦ by simpa only [Nat.cast_add, add_assoc] using hnorm_g (r + N)) hmaj
    _ = (2 ^ (e + 2) - 1 : ℝ) * ∑' r : ℕ, 1 / ((r + N + 1 : ℝ) ^ (e + 2)) := tsum_mul_left
    _ ≤ (2 ^ (e + 2) - 1 : ℝ) * (1 / ((N : ℝ) ^ (e + 1))) :=
      mul_le_mul_of_nonneg_left (tsum_tail_inv_pow_le e hN) (by linarith)
    _ = (2 ^ (e + 2) - 1 : ℝ) / ((N : ℝ) ^ (e + 1)) := mul_one_div _ _

/-- For every integer $j$ and natural number $k \ge 2$ satisfying $j + k \ge 3$, the double
$L$-value $L_\ast(j, k; 1, \mathrm{ainSecondSeq}\,k)$ on $\mathbb{Z}/2\mathbb{Z}$ converges. -/
theorem multipleLStarConverges_ainSecondSeq {j : ℤ} {k : ℕ} (hk : 2 ≤ k)
    (hjk : 3 ≤ j + (k : ℤ)) :
    MultipleLStarConverges ![j, (k : ℤ)] ![1, fun x ↦ (ainSecondSeq k x : ℂ)] := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let outer : ℕ → ℂ := fun n ↦
    (1 / ((n + 1 : ℂ) ^ j)) *
      ∑ m₂ ∈ Finset.Icc 1 n, (ainSecondSeq (e + 2) m₂ : ℂ) / ((m₂ : ℂ) ^ ((e + 2 : ℕ) : ℤ))
  have hpart : ∀ R : ℕ,
      multipleLStarPartialSum R ![j, ((e + 2 : ℕ) : ℤ)]
          ![1, fun x ↦ (ainSecondSeq (e + 2) x : ℂ)] =
        ∑ n ∈ Finset.range R, outer n := by
    intro R
    rw [multipleLStarPartialSum_pair, sum_Icc_one_eq_sum_range]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [outer, Pi.one_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have houter_sum : Summable outer := by
    rw [← summable_nat_add_iff 1]
    let C : ℝ := (2 : ℝ) ^ e * (2 ^ (e + 2) - 1 : ℝ)
    have hC1 : (1 : ℝ) ≤ 2 ^ (e + 2) - 1 := one_le_two_pow_add_two_sub_one e
    have hmaj : Summable (fun m : ℕ ↦ C * (((m + 1 : ℝ) ^ 2)⁻¹)) :=
      summable_inv_add_one_sq.mul_left _
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hmaj)
    dsimp only [outer]
    rw [norm_mul, norm_div, norm_one]
    have hm2_ge1 : (1 : ℝ) ≤ (m + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hm2_pos : (0 : ℝ) < (m + 2 : ℝ) := by positivity
    have hnorm_m2 : ‖((m + 1 : ℕ) + 1 : ℂ) ^ j‖ = (m + 2 : ℝ) ^ j := by
      rw [norm_zpow]
      have hc : (((m + 1 : ℕ) + 1 : ℂ)) = (((m + 2 : ℕ) : ℝ) : ℂ) := by push_cast; ring
      rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      push_cast
      ring_nf
    have hhead : 1 / ‖((m + 1 : ℕ) + 1 : ℂ) ^ j‖ ≤ ((m + 2 : ℝ) ^ e) / (m + 1 : ℝ) := by
      rw [hnorm_m2, one_div, ← zpow_neg]
      calc
        (m + 2 : ℝ) ^ (-j) ≤ (m + 2 : ℝ) ^ ((e : ℤ) - 1) :=
          zpow_le_zpow_right₀ hm2_ge1 (by omega)
        _ = ((m + 2 : ℝ) ^ e) / (m + 2 : ℝ) := by
          rw [zpow_sub₀ hm2_pos.ne', zpow_natCast, zpow_one]
        _ ≤ ((m + 2 : ℝ) ^ e) / (m + 1 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hm1_pos (by linarith)
    have hinner :
        ‖∑ m₂ ∈ Finset.Icc 1 (m + 1),
            (ainSecondSeq (e + 2) m₂ : ℂ) / ((m₂ : ℂ) ^ ((e + 2 : ℕ) : ℤ))‖ ≤
          (2 ^ (e + 2) - 1 : ℝ) / ((m + 1 : ℝ) ^ (e + 1)) := by
      have hc : (∑ m₂ ∈ Finset.Icc 1 (m + 1),
          (ainSecondSeq (e + 2) m₂ : ℂ) / ((m₂ : ℂ) ^ ((e + 2 : ℕ) : ℤ))) =
          (((∑ m₂ ∈ Finset.Icc 1 (m + 1),
            (ainSecondSeq (e + 2) m₂ : ℝ) / ((m₂ : ℝ) ^ (e + 2))) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
        rw [zpow_natCast]
        push_cast
        rfl
      rw [hc, Complex.norm_real]
      simpa only [Nat.cast_add, Nat.cast_one] using
        norm_sum_ainSecondSeq_le e (N := m + 1) (by omega)
    have hpow2 : (m + 2 : ℝ) ^ e ≤ (2 : ℝ) ^ e * (m + 1 : ℝ) ^ e := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hm2_pos.le (by linarith) e
    calc
      (1 / ‖((m + 1 : ℕ) + 1 : ℂ) ^ j‖) *
          ‖∑ m₂ ∈ Finset.Icc 1 (m + 1),
              (ainSecondSeq (e + 2) m₂ : ℂ) / ((m₂ : ℂ) ^ ((e + 2 : ℕ) : ℤ))‖ ≤
        (((m + 2 : ℝ) ^ e) / (m + 1 : ℝ)) *
          ((2 ^ (e + 2) - 1 : ℝ) / ((m + 1 : ℝ) ^ (e + 1))) :=
        mul_le_mul hhead hinner (norm_nonneg _) (by positivity)
      _ ≤ (((2 : ℝ) ^ e * (m + 1 : ℝ) ^ e) / (m + 1 : ℝ)) *
          ((2 ^ (e + 2) - 1 : ℝ) / ((m + 1 : ℝ) ^ (e + 1))) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow2 hm1_pos.le)
          (div_nonneg (by linarith) (by positivity))
      _ = C * (((m + 1 : ℝ) ^ 2)⁻¹) := by
        dsimp only [C]
        have hm1_ne : (m + 1 : ℝ) ≠ 0 := hm1_pos.ne'
        have hm1_pow_ne : (m + 1 : ℝ) ^ e ≠ 0 := pow_ne_zero e hm1_ne
        rw [pow_succ (m + 1 : ℝ) e]
        field_simp [hm1_ne, hm1_pow_ne]
  refine ⟨∑' n, outer n, ?_⟩
  exact houter_sum.hasSum.tendsto_sum_nat.congr fun R ↦ (hpart R).symm

/-- Since the first sequence $f_1 = 1$ is constant, the shuffle double $L$-value
$L_{\shuffle}(j, k; 1, \mathrm{ainSecondSeq}\,k)$ on $\mathbb{Z}/2\mathbb{Z}$ also converges
whenever $k \ge 2$ and $j + k \ge 3$. -/
theorem multipleLShuffleConverges_ainSecondSeq {j : ℤ} {k : ℕ} (hk : 2 ≤ k)
    (hjk : 3 ≤ j + (k : ℤ)) :
    MultipleLShuffleConverges ![j, (k : ℤ)] ![1, fun x ↦ (ainSecondSeq k x : ℂ)] := by
  obtain ⟨L, hL⟩ := multipleLStarConverges_ainSecondSeq hk hjk
  refine ⟨L, hL.congr fun R ↦ ?_⟩
  exact (multipleLShufflePartialSum_pair_eq_of_const_left R j (k : ℤ) 1 (fun _ ↦ rfl) _).symm

/-- Ageji–Iju–Nakamura existence theorem for convergent double $L$-values: for every integer
$j \le 1$, the constant function $f_1 = 1$ on $\mathbb{Z}/2\mathbb{Z}$ satisfies
$\sum_{y \in \mathrm{ZMod}\,2} f_1(y) \ne 0$, and there exist $k \in \mathbb{N}$ with $k \ge 2$
and a nonzero rational-valued function $f_2 : \mathrm{ZMod}\,2 \to \mathbb{Q}$ such that
$j + k \ge 3$ and $L_\ast(j, k; f_1, f_2)$ converges. -/
theorem exists_convergent_double_L_star_of_le_one {j : ℤ} (hj : j ≤ 1) :
    (∑ y : ZMod 2, (1 : ZMod 2 → ℂ) y ≠ 0) ∧
      ∃ (k : ℕ) (f₂ : ZMod 2 → ℚ),
        2 ≤ k ∧ f₂ ≠ 0 ∧ 3 ≤ j + (k : ℤ) ∧
          MultipleLStarConverges ![j, (k : ℤ)] ![1, fun x ↦ (f₂ x : ℂ)] := by
  refine ⟨sum_one_zmod_two_ne_zero, (3 - j).toNat, ainSecondSeq (3 - j).toNat, ?_,
    ainSecondSeq_ne_zero _, ?_, multipleLStarConverges_ainSecondSeq ?_ ?_⟩ <;> omega

/-- Explicit depth-$2$ counterexample at $(k_1, k_2) = (1, 2)$ on $\mathbb{Z}/2\mathbb{Z}$
refuting the necessity direction of Arakawa–Kaneko's $k_1 = 1$ convergence criterion: both
$L_\ast(1, 2; 1, f_2)$ and $L_{\shuffle}(1, 2; 1, f_2)$ converge for
$f_2 = \mathrm{ainSecondSeq}\,2$, whereas $\sum_{y \in \mathrm{ZMod}\,2} 1 \ne 0$. -/
theorem arakawa_kaneko_prop_A_counterexample :
    MultipleLStarConverges ![1, 2] ![1, fun x ↦ (ainSecondSeq 2 x : ℂ)] ∧
      MultipleLShuffleConverges ![1, 2] ![1, fun x ↦ (ainSecondSeq 2 x : ℂ)] ∧
      ∑ y : ZMod 2, (1 : ZMod 2 → ℂ) y ≠ 0 := by
  exact ⟨multipleLStarConverges_ainSecondSeq (j := 1) (k := 2) (by omega) (by omega),
    multipleLShuffleConverges_ainSecondSeq (j := 1) (k := 2) (by omega) (by omega),
    sum_one_zmod_two_ne_zero⟩

/-- In depth $2$, it is false that convergence of $L_\ast(1, 2; f_1, f_2)$ and
$L_{\shuffle}(1, 2; f_1, f_2)$ on $\mathbb{Z}/2\mathbb{Z}$ is equivalent to
$\sum_{y \in \mathrm{ZMod}\,2} f_1(y) = 0$. -/
theorem not_forall_double_L_converges_iff_sum_eq_zero :
    ¬ ∀ (f₁ f₂ : ZMod 2 → ℂ),
        ((MultipleLStarConverges ![1, 2] ![f₁, f₂] ∧
            MultipleLShuffleConverges ![1, 2] ![f₁, f₂]) ↔
          ∑ y : ZMod 2, f₁ y = 0) := by
  intro hall
  obtain ⟨hstar, hshuf, hsum_ne⟩ := arakawa_kaneko_prop_A_counterexample
  exact hsum_ne ((hall 1 (fun x ↦ (ainSecondSeq 2 x : ℂ))).mp ⟨hstar, hshuf⟩)

end ConvergenceAndTheoremB

end Papers.arxiv_2607_15037
