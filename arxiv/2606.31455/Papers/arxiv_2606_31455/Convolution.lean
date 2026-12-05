module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Leonidas Kordalis and Samis Trevezas, "Discrete time-multidimensional renewal theory and
applications", arXiv:2606.31455v1 (staged 2026-06-30), https://arxiv.org/abs/2606.31455v1. Original
paper copyright (c) 2026 Leonidas Kordalis and Samis Trevezas, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2606.31455/README.md. -/

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Trunc
public import TauCeti.RingTheory.MvPowerSeries.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.RingTheory.MvPowerSeries.Convolution
import TauCeti.RingTheory.MvPowerSeries.Inverse

/-!
# Multi-Index Convolution Algebra and Series Inversion (`arXiv:2606.31455`)

Formalizes Section 2, Section 6.1, and Appendix C (`\label{app:newton-proof}`) of Leonidas
Kordalis and Samis Trevezas, *"Discrete time-multidimensional renewal theory and applications"*
(`arXiv:2606.31455`, `main.tex`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2606.31455»`.

- `MultiSeq`: multi-index real sequences $\mathbb{N}^d \to \mathbb{R}$ equipped with `CommRing`
  structure (`instCommRingMultiSeq`, pointwise addition and multi-index Cauchy convolution) and
  ring isomorphism `toMvPowerSeriesEquiv` with `MvPowerSeries (Fin d) ℝ`.
- `conv`: multi-index convolution product `[a * b](k) = \sum_{\ell \le_d k} a(\ell) b(k - \ell)`.
- `convUnit`, `convConstOne`, `convDiff`: the convolutional identity $e_0$, the constant-one
  summation kernel $s_d$, and the inclusion–exclusion difference kernel $\delta_d = s_d^{(-1)}$.
- `convInv`: constructive convolutional inverse $a^{(-1)}$ via the truncated geometric sum
  $\frac{1}{a(0_d)} \sum_{n=0}^{|k|_1} (e_0 - \widetilde{a})^{(n)}(k)$, together with the
  hockey-stick binomial expansion and componentwise lower-order recursion.
- `newtonUpdate`, `newtonIter`: truncated multivariate formal power series Newton reciprocal
  iteration modulo $\mathfrak{m}^{2^N}$ (`\eqref{eq:newton-multi}`, Appendix
  `\label{app:newton-proof}`), with `newtonIter_zero`, `newtonIter_succ`, `newtonIter_spec`,
  `newtonIter_error_mem_ideal_pow`, and `coeff_newtonIter_eq_convInv`.
- `sum_neg_one_pow_choose_mul_prod_multichoose_eq`: the $d$-dimensional binomial--multiset
  identity of Section `\label{subsec:comb-identity}`.

## Source correspondence

- `\label{def:conv}`, `\eqref{eq:conv}`: `conv`, `conv_def`, `conv_apply`.
- `\label{prop:ring}`, `\eqref{eq:fps}`: `MultiSeq`, `instCommRingMultiSeq`, `convUnit`,
  `toMvPowerSeriesEquiv`, `toMvPowerSeriesEquiv_apply_coeff`.
- `\eqref{eq:nfold}`, `\eqref{eq:binomial-e0}`: `pow_apply_sum_pi`, `convUnit_sub_pow`.
- `\label{lem:vanishing-powers}`: `pow_eq_zero_of_sum_lt`.
- `\label{thm:inverse-exists}`, `\eqref{eq:normalize-a}`, `\eqref{eq:inverse-geometric}`,
  `\eqref{eq:inverse-binomial}`: `isUnit_iff_apply_zero_ne_zero`, `convInv`,
  `convInv_eq_binomial_sum`, `mul_convInv`, `convInv_mul`.
- `\label{ex:summation-difference}`, `\eqref{eq:multi-sum}`, `\eqref{eq:multi-diff}`:
  `convConstOne`, `convConstOne_mul_apply`, `convDiff`, `convConstOne_mul_convDiff`,
  `convDiff_mul_apply`, `convDiff_mul_apply_two`.
- `\label{ex:binomial-multiset}`, `\label{prop:sd-nfold}`, `\label{rem:sd-nfold-comb}`:
  `b1_pow_apply`, `s1_pow_apply`, `convConstOne_pow_apply`, `convConstOne_pow_eq_card_arrays`,
  `multiset_interleaving_example`.
- `\label{prop:inv-recursion}`, `\label{rem:inv-rec-cost}`: `convInv_zero`,
  `convInv_eq_neg_div_sum_lt`, `l1Norm_lt_of_lt`.
- `\eqref{eq:newton-multi}`, Appendix `\label{app:newton-proof}`, `\label{rem:newton-meaning}`:
  `newtonUpdate`, `newton_step_spec`, `coeff_newtonUpdate_eq_invOfUnit`,
  `newton_error_mem_ideal_pow`, `coeff_newtonUpdate_eq_convInv`, `newtonIter`,
  `newtonIter_zero`, `newtonIter_succ`, `newtonIter_spec`, `newtonIter_error_mem_ideal_pow`,
  `coeff_newtonIter_eq_convInv`.
- Section `\label{subsec:comb-identity}` (`\eqref{eq:delta-d-explicit}`–
  `\eqref{eq:inverse-check-residual}`): `sum_neg_one_pow_choose_mul_prod_multichoose_eq`,
  `convConstOne_mul_convInv_sub_convUnit_eq_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2606_31455

open Finset
open scoped BigOperators

section MultiIndexHelpers

/-- Equivalence between `Fin d → ℕ` and `Fin d →₀ ℕ` (for finitely many coordinates `Fin d`). -/
noncomputable def piEquivFinsupp (d : ℕ) : (Fin d → ℕ) ≃+ (Fin d →₀ ℕ) :=
  Finsupp.addEquivFunOnFinite.symm

/-- Definitional formula for `piEquivFinsupp`. -/
theorem piEquivFinsupp_def (d : ℕ) :
    piEquivFinsupp d = Finsupp.addEquivFunOnFinite.symm := rfl

@[simp, grind =]
theorem piEquivFinsupp_apply (d : ℕ) (k : Fin d → ℕ) (u : Fin d) :
    piEquivFinsupp d k u = k u := rfl

@[simp, grind =]
theorem piEquivFinsupp_symm_apply (d : ℕ) (m : Fin d →₀ ℕ) (u : Fin d) :
    (piEquivFinsupp d).symm m u = m u := rfl

@[simp]
theorem piEquivFinsupp_degree (d : ℕ) (k : Fin d → ℕ) :
    (piEquivFinsupp d k).degree = ∑ u : Fin d, k u := by
  simp [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype]

/-- Finset of multi-indices `ℓ : Fin d → ℕ` satisfying componentwise `ℓ ≤ k`. -/
def boxIic {d : ℕ} (k : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun u ↦ Finset.Iic (k u)

/-- Definitional formula for `boxIic`. -/
theorem boxIic_def {d : ℕ} (k : Fin d → ℕ) :
    boxIic k = Fintype.piFinset fun u ↦ Finset.Iic (k u) := rfl

@[simp, grind =]
theorem mem_boxIic {d : ℕ} {k ℓ : Fin d → ℕ} : ℓ ∈ boxIic k ↔ ℓ ≤ k := by
  simp [boxIic_def, Pi.le_def]

@[simp]
theorem boxIic_zero (d : ℕ) : boxIic (0 : Fin d → ℕ) = {0} := by
  ext k
  simp [mem_boxIic]

theorem card_boxIic {d : ℕ} (k : Fin d → ℕ) :
    (boxIic k).card = ∏ u : Fin d, (k u + 1) := by
  simp [boxIic_def]

/-- Total $\ell^1$-level $|k|_1 = \sum_{u=1}^d k_u$ of a multi-index $k \in \mathbb{N}^d$. -/
def l1Norm {d : ℕ} (k : Fin d → ℕ) : ℕ := ∑ u : Fin d, k u

/-- Definitional formula for `l1Norm`. -/
theorem l1Norm_def {d : ℕ} (k : Fin d → ℕ) :
    l1Norm k = ∑ u : Fin d, k u := rfl

@[simp]
theorem l1Norm_zero (d : ℕ) : l1Norm (0 : Fin d → ℕ) = 0 := by
  simp [l1Norm_def]

@[simp]
theorem l1Norm_add {d : ℕ} (k m : Fin d → ℕ) : l1Norm (k + m) = l1Norm k + l1Norm m := by
  simp [l1Norm_def, Finset.sum_add_distrib]

theorem l1Norm_eq_zero_iff {d : ℕ} {k : Fin d → ℕ} : l1Norm k = 0 ↔ k = 0 := by
  simp [l1Norm_def, funext_iff]

/-- Strict coordinatewise domination implies strict inequality on $\ell^1$ norms
(`\label{rem:inv-rec-cost}`). -/
theorem l1Norm_lt_of_lt {d : ℕ} {ℓ k : Fin d → ℕ} (h : ℓ < k) : l1Norm ℓ < l1Norm k := by
  rw [Pi.lt_def] at h
  obtain ⟨hle, u₀, hu₀⟩ := h
  exact Finset.sum_lt_sum (fun u _ ↦ hle u) ⟨u₀, Finset.mem_univ u₀, hu₀⟩

/-- Auxiliary helper: antidiagonal over `Fin d → ℕ` decomposes via `boxIic`. -/
lemma sum_antidiagonal_piEquivFinsupp {d : ℕ} {M : Type*} [AddCommMonoid M]
    (k : Fin d → ℕ) (g : (Fin d → ℕ) → (Fin d → ℕ) → M) :
    (∑ pq ∈ Finset.antidiagonal (piEquivFinsupp d k),
        g ((piEquivFinsupp d).symm pq.1) ((piEquivFinsupp d).symm pq.2)) =
      ∑ ℓ ∈ boxIic k, g ℓ (k - ℓ) := by
  refine Finset.sum_bij'
    (fun pq _ ↦ (piEquivFinsupp d).symm pq.1)
    (fun ℓ _ ↦ (piEquivFinsupp d ℓ, piEquivFinsupp d (k - ℓ))) ?_ ?_ ?_ ?_ ?_
  · intro pq hpq
    rw [Finset.mem_antidiagonal] at hpq
    rw [mem_boxIic]
    intro u
    have h := congrArg (fun m : Fin d →₀ ℕ ↦ m u) hpq
    simp only [Finsupp.coe_add, Pi.add_apply, piEquivFinsupp_apply] at h
    simp only [piEquivFinsupp_symm_apply]
    omega
  · intro ℓ hℓ
    rw [mem_boxIic] at hℓ
    rw [Finset.mem_antidiagonal]
    ext u
    simp [Nat.add_sub_of_le (hℓ u)]
  · intro pq hpq
    rw [Finset.mem_antidiagonal] at hpq
    ext u
    · simp
    · have h := congrArg (fun m : Fin d →₀ ℕ ↦ m u) hpq
      simp only [Finsupp.coe_add, Pi.add_apply, piEquivFinsupp_apply] at h
      simp only [piEquivFinsupp_apply, Pi.sub_apply, piEquivFinsupp_symm_apply]
      omega
  · intro ℓ _
    ext u
    simp
  · intro pq hpq
    rw [Finset.mem_antidiagonal] at hpq
    congr 1
    ext u
    have h := congrArg (fun m : Fin d →₀ ℕ ↦ m u) hpq
    simp only [Finsupp.coe_add, Pi.add_apply, piEquivFinsupp_apply] at h
    simp only [Pi.sub_apply, piEquivFinsupp_symm_apply]
    omega

end MultiIndexHelpers

section SequenceRing

/-- A real multi-index sequence on $\mathbb{N}^d$ (`Fin d → ℕ → ℝ`) wrapped to carry the
multi-index Cauchy convolution `CommRing` structure
(isomorphic to $\mathbb{R}[[x_1,\ldots,x_d]]$). -/
@[ext]
structure MultiSeq (d : ℕ) where
  /-- Pointwise sequence evaluation at $k \in \mathbb{N}^d$. -/
  toFun : (Fin d → ℕ) → ℝ

instance (d : ℕ) : CoeFun (MultiSeq d) (fun _ ↦ (Fin d → ℕ) → ℝ) :=
  ⟨MultiSeq.toFun⟩

/-- Map from `MultiSeq d` to formal power series `MvPowerSeries (Fin d) ℝ`. -/
noncomputable def multiSeqToSeries (d : ℕ) (a : MultiSeq d) : MvPowerSeries (Fin d) ℝ :=
  fun m ↦ a ((piEquivFinsupp d).symm m)

/-- Map from `MvPowerSeries (Fin d) ℝ` back to `MultiSeq d`. -/
noncomputable def seriesToMultiSeq (d : ℕ) (p : MvPowerSeries (Fin d) ℝ) : MultiSeq d where
  toFun k := MvPowerSeries.coeff (piEquivFinsupp d k) p

@[simp]
theorem coeff_multiSeqToSeries {d : ℕ} (a : MultiSeq d) (m : Fin d →₀ ℕ) :
    MvPowerSeries.coeff m (multiSeqToSeries d a) = a ((piEquivFinsupp d).symm m) := rfl

@[simp]
theorem seriesToMultiSeq_apply {d : ℕ} (p : MvPowerSeries (Fin d) ℝ) (k : Fin d → ℕ) :
    seriesToMultiSeq d p k = MvPowerSeries.coeff (piEquivFinsupp d k) p := rfl

@[simp]
theorem seriesToMultiSeq_multiSeqToSeries {d : ℕ} (a : MultiSeq d) :
    seriesToMultiSeq d (multiSeqToSeries d a) = a := by
  ext k
  simp

@[simp]
theorem multiSeqToSeries_seriesToMultiSeq {d : ℕ} (p : MvPowerSeries (Fin d) ℝ) :
    multiSeqToSeries d (seriesToMultiSeq d p) = p := by
  ext m
  simp

/-- Multi-time convolution product `[a * b](k) = ∑_{ℓ ≤_d k} a(ℓ) b(k - ℓ)` (`\label{def:conv}`,
`\eqref{eq:conv}`). -/
def conv {d : ℕ} (a b : MultiSeq d) : MultiSeq d where
  toFun k := ∑ ℓ ∈ boxIic k, a ℓ * b (k - ℓ)

/-- Definitional formula for `conv`. -/
theorem conv_def {d : ℕ} (a b : MultiSeq d) :
    conv a b = ⟨fun k ↦ ∑ ℓ ∈ boxIic k, a ℓ * b (k - ℓ)⟩ := rfl

/-- Pointwise formula for `conv`. -/
theorem conv_apply {d : ℕ} (a b : MultiSeq d) (k : Fin d → ℕ) :
    conv a b k = ∑ ℓ ∈ boxIic k, a ℓ * b (k - ℓ) := rfl

/-- The convolutional identity element $e_0$ (`e_0(0_d) = 1`, `0` otherwise). -/
def convUnit (d : ℕ) : MultiSeq d where
  toFun k := if k = 0 then 1 else 0

/-- Definitional formula for `convUnit`. -/
theorem convUnit_def (d : ℕ) :
    convUnit d = ⟨fun k ↦ if k = 0 then 1 else 0⟩ := rfl

@[simp, grind =]
theorem convUnit_apply {d : ℕ} (k : Fin d → ℕ) :
    convUnit d k = if k = 0 then 1 else 0 := rfl

theorem convUnit_zero (d : ℕ) : convUnit d 0 = 1 := by simp

theorem multiSeqToSeries_convUnit (d : ℕ) :
    multiSeqToSeries d (convUnit d) = 1 := by
  ext m
  rw [coeff_multiSeqToSeries, MvPowerSeries.coeff_one, convUnit_apply]
  have h : (piEquivFinsupp d).symm m = 0 ↔ m = 0 := by
    rw [← (piEquivFinsupp d).symm.map_zero, (piEquivFinsupp d).symm.apply_eq_iff_eq]
  rw [if_congr h rfl rfl]

theorem multiSeqToSeries_conv {d : ℕ} (a b : MultiSeq d) :
    multiSeqToSeries d (conv a b) = multiSeqToSeries d a * multiSeqToSeries d b := by
  ext m
  rw [coeff_multiSeqToSeries, MvPowerSeries.coeff_mul, conv_apply]
  let k := (piEquivFinsupp d).symm m
  have hm : m = piEquivFinsupp d k := by simp [k]
  rw [hm]
  change ∑ ℓ ∈ boxIic k, a ℓ * b (k - ℓ) =
    ∑ pq ∈ Finset.antidiagonal (piEquivFinsupp d k),
      multiSeqToSeries d a pq.1 * multiSeqToSeries d b pq.2
  rw [← sum_antidiagonal_piEquivFinsupp k (fun x y ↦ a x * b y)]
  rfl

instance (d : ℕ) : Zero (MultiSeq d) where
  zero := ⟨0⟩

@[simp]
theorem zero_apply {d : ℕ} (k : Fin d → ℕ) : (0 : MultiSeq d) k = 0 := rfl

instance (d : ℕ) : One (MultiSeq d) where
  one := convUnit d

@[simp]
theorem one_eq_convUnit (d : ℕ) : (1 : MultiSeq d) = convUnit d := rfl

instance (d : ℕ) : Add (MultiSeq d) where
  add a b := ⟨a + b⟩

@[simp]
theorem add_apply {d : ℕ} (a b : MultiSeq d) (k : Fin d → ℕ) :
    (a + b) k = a k + b k := rfl

instance (d : ℕ) : Neg (MultiSeq d) where
  neg a := ⟨-a⟩

@[simp]
theorem neg_apply {d : ℕ} (a : MultiSeq d) (k : Fin d → ℕ) :
    (-a) k = -a k := rfl

instance (d : ℕ) : Sub (MultiSeq d) where
  sub a b := ⟨a - b⟩

@[simp]
theorem sub_apply {d : ℕ} (a b : MultiSeq d) (k : Fin d → ℕ) :
    (a - b) k = a k - b k := rfl

instance (d : ℕ) : Mul (MultiSeq d) where
  mul := conv

theorem mul_eq_conv {d : ℕ} (a b : MultiSeq d) : a * b = conv a b := rfl

@[simp]
theorem mul_apply {d : ℕ} (a b : MultiSeq d) (k : Fin d → ℕ) :
    (a * b) k = ∑ ℓ ∈ boxIic k, a ℓ * b (k - ℓ) := rfl

instance (d : ℕ) : SMul ℝ (MultiSeq d) where
  smul r a := ⟨fun k ↦ r * a k⟩

@[simp]
theorem smul_apply {d : ℕ} (r : ℝ) (a : MultiSeq d) (k : Fin d → ℕ) :
    (r • a) k = r * a k := rfl

instance (d : ℕ) : SMul ℕ (MultiSeq d) where
  smul n a := ⟨fun k ↦ (n : ℝ) * a k⟩

instance (d : ℕ) : SMul ℤ (MultiSeq d) where
  smul z a := ⟨fun k ↦ (z : ℝ) * a k⟩

lemma multiSeqToSeries_injective (d : ℕ) :
    Function.Injective (multiSeqToSeries d) := by
  intro a b h
  have := congrArg (seriesToMultiSeq d) h
  simpa using this

/-- Commutative ring structure on `MultiSeq d` (`\label{prop:ring}`) induced via the bijection
with `MvPowerSeries (Fin d) ℝ`. -/
noncomputable instance instCommRingMultiSeq (d : ℕ) : CommRing (MultiSeq d) where
  add := (· + ·)
  add_assoc a b c := by ext k; exact add_assoc _ _ _
  zero := 0
  zero_add a := by ext k; exact zero_add _
  add_zero a := by ext k; exact add_zero _
  nsmul n a := n • a
  nsmul_zero a := by ext k; simp [HSMul.hSMul, SMul.smul]
  nsmul_succ n a := by ext k; simp [HSMul.hSMul, SMul.smul]; ring
  neg a := -a
  sub a b := a - b
  sub_eq_add_neg a b := by ext k; exact sub_eq_add_neg _ _
  zsmul z a := z • a
  zsmul_zero' a := by ext k; simp [HSMul.hSMul, SMul.smul]
  zsmul_succ' n a := by ext k; simp [HSMul.hSMul, SMul.smul]; ring
  zsmul_neg' n a := by ext k; simp [HSMul.hSMul, SMul.smul]; ring
  neg_add_cancel a := by ext k; exact neg_add_cancel _
  add_comm a b := by ext k; exact add_comm _ _
  mul := (· * ·)
  mul_assoc a b c := multiSeqToSeries_injective d <| by
    simp only [mul_eq_conv, multiSeqToSeries_conv, mul_assoc]
  one := 1
  one_mul a := multiSeqToSeries_injective d <| by
    simp only [mul_eq_conv, multiSeqToSeries_conv, one_eq_convUnit, multiSeqToSeries_convUnit,
      one_mul]
  mul_one a := multiSeqToSeries_injective d <| by
    simp only [mul_eq_conv, multiSeqToSeries_conv, one_eq_convUnit, multiSeqToSeries_convUnit,
      mul_one]
  zero_mul a := multiSeqToSeries_injective d <| by
    have h0 : multiSeqToSeries d (0 : MultiSeq d) = 0 := by ext m; simp
    simp only [mul_eq_conv, multiSeqToSeries_conv, h0, zero_mul]
  mul_zero a := multiSeqToSeries_injective d <| by
    have h0 : multiSeqToSeries d (0 : MultiSeq d) = 0 := by ext m; simp
    simp only [mul_eq_conv, multiSeqToSeries_conv, h0, mul_zero]
  left_distrib a b c := multiSeqToSeries_injective d <| by
    have hadd : ∀ x y : MultiSeq d,
        multiSeqToSeries d (x + y) = multiSeqToSeries d x + multiSeqToSeries d y := by
      intro x y; ext m; simp
    simp only [mul_eq_conv, multiSeqToSeries_conv, hadd, left_distrib]
  right_distrib a b c := multiSeqToSeries_injective d <| by
    have hadd : ∀ x y : MultiSeq d,
        multiSeqToSeries d (x + y) = multiSeqToSeries d x + multiSeqToSeries d y := by
      intro x y; ext m; simp
    simp only [mul_eq_conv, multiSeqToSeries_conv, hadd, right_distrib]
  mul_comm a b := multiSeqToSeries_injective d <| by
    simp only [mul_eq_conv, multiSeqToSeries_conv, mul_comm]

/-- Ring isomorphism $\Phi : \mathcal{R} \xrightarrow{\sim} \mathbb{R}[[x_1,\ldots,x_d]]$
(`\label{prop:ring}`). -/
noncomputable def toMvPowerSeriesEquiv (d : ℕ) :
    MultiSeq d ≃+* MvPowerSeries (Fin d) ℝ where
  toFun := multiSeqToSeries d
  invFun := seriesToMultiSeq d
  left_inv := seriesToMultiSeq_multiSeqToSeries
  right_inv := multiSeqToSeries_seriesToMultiSeq
  map_mul' a b := multiSeqToSeries_conv a b
  map_add' a b := by ext m; simp

@[simp]
theorem toMvPowerSeriesEquiv_apply_coeff {d : ℕ} (a : MultiSeq d) (k : Fin d → ℕ) :
    MvPowerSeries.coeff (piEquivFinsupp d k) (toMvPowerSeriesEquiv d a) = a k := by
  simp [toMvPowerSeriesEquiv]

@[simp]
theorem toMvPowerSeriesEquiv_symm_apply {d : ℕ} (p : MvPowerSeries (Fin d) ℝ)
    (k : Fin d → ℕ) :
    (toMvPowerSeriesEquiv d).symm p k = MvPowerSeries.coeff (piEquivFinsupp d k) p := rfl

theorem toMvPowerSeriesEquiv_one (d : ℕ) :
    toMvPowerSeriesEquiv d (1 : MultiSeq d) = 1 :=
  (toMvPowerSeriesEquiv d).map_one

/-- `ℝ`-module structure on `MultiSeq d`. -/
noncomputable instance instModuleRealMultiSeq (d : ℕ) : Module ℝ (MultiSeq d) where
  one_smul a := by ext k; simp
  mul_smul r s a := by ext k; simp [mul_assoc]
  smul_zero r := by ext k; simp
  smul_add r a b := by ext k; simp [mul_add]
  add_smul r s a := by ext k; simp [add_mul]
  zero_smul a := by ext k; simp

/-- Algebra structure over `ℝ` on `MultiSeq d`. -/
noncomputable instance (d : ℕ) : Algebra ℝ (MultiSeq d) :=
  Algebra.ofModule (fun r a b ↦ by ext k; simp [mul_apply, Finset.mul_sum, mul_assoc])
    (fun r a b ↦ by
      ext k
      simp only [smul_apply, mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      ring)

@[simp]
theorem algebraMap_apply {d : ℕ} (r : ℝ) (k : Fin d → ℕ) :
    algebraMap ℝ (MultiSeq d) r k = if k = 0 then r else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_eq_convUnit, convUnit_apply]
  split_ifs <;> ring

private lemma natCast_eq_smul_one {d : ℕ} (n : ℕ) :
    (n : MultiSeq d) = (n : ℝ) • (1 : MultiSeq d) := by
  rw [Algebra.smul_def, map_natCast, mul_one]

private lemma neg_one_pow_eq_smul_one {d : ℕ} (j : ℕ) :
    ((-1 : MultiSeq d) ^ j) = ((-1 : ℝ) ^ j) • (1 : MultiSeq d) := by
  rw [Algebra.smul_def, map_pow, map_neg, map_one, mul_one]

/-- Binomial formula for `(1 - a) ^ n` (`\eqref{eq:binomial-e0}`). -/
theorem convUnit_sub_pow {d : ℕ} (a : MultiSeq d) (n : ℕ) :
    (1 - a) ^ n = ∑ j ∈ Finset.range (n + 1), ((-1 : ℝ) ^ j * (n.choose j : ℝ)) • a ^ j := by
  have h : (1 - a) ^ n = ((-a) + (1 : MultiSeq d)) ^ n := by rw [sub_eq_add_neg, add_comm]
  rw [h, add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_pow, mul_one, neg_pow, natCast_eq_smul_one, neg_one_pow_eq_smul_one,
    smul_mul_assoc, mul_smul_comm, smul_mul_assoc, one_mul, mul_one, smul_smul,
    mul_comm ((-1 : ℝ) ^ j)]

private lemma finset_sum_apply_multiSeq {d : ℕ} (f : ℕ → MultiSeq d) (s : Finset ℕ)
    (m : Fin d → ℕ) :
    (∑ j ∈ s, f j) m = ∑ j ∈ s, (f j) m := by
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, add_apply, ih]

/-- Finite-tuple expansion of $a^{(n)}(k)$ for $n \ge 1$ (`\eqref{eq:nfold}`). -/
theorem pow_apply_sum_pi {d : ℕ} (a : MultiSeq d) :
    ∀ (n : ℕ) (k : Fin d → ℕ), 1 ≤ n →
      (a ^ n) k = ∑ ℓ ∈ (Fintype.piFinset fun _ : Fin n ↦ boxIic k).filter
        (fun ℓ ↦ ∑ i : Fin n, ℓ i = k), ∏ i : Fin n, a (ℓ i)
  | 0, _, h => by omega
  | 1, k, _ => by
    rw [pow_one, ← Fin.prod_univ_one (fun _ : Fin 1 ↦ a k)]
    symm
    refine Finset.sum_eq_single (fun _ : Fin 1 ↦ k) ?_ ?_
    · intro ℓ hℓ hne
      simp only [Finset.mem_filter, Fintype.mem_piFinset, mem_boxIic, Fin.sum_univ_one] at hℓ
      exact absurd (funext fun i ↦ by fin_cases i; exact hℓ.2) hne
    · intro hmem
      simp only [Finset.mem_filter, Fintype.mem_piFinset, mem_boxIic, Fin.sum_univ_one,
        le_refl, implies_true, and_self, not_true_eq_false] at hmem
  | n + 2, k, _ => by
    rw [pow_succ', mul_apply]
    have ih := fun m ↦ pow_apply_sum_pi a (n + 1) m (by omega)
    simp_rw [ih]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma' (s := boxIic k)]
    refine Finset.sum_bij'
      (fun ⟨ℓ₀, ℓ'⟩ _ ↦ Fin.cons ℓ₀ ℓ')
      (fun ℓ _ ↦ ⟨ℓ 0, Fin.tail ℓ⟩) ?_ ?_ ?_ ?_ ?_
    · intro ⟨ℓ₀, ℓ'⟩ hp
      simp only [Finset.mem_sigma, mem_boxIic, Finset.mem_filter, Fintype.mem_piFinset] at hp ⊢
      refine ⟨fun i ↦ ?_, ?_⟩
      · refine Fin.cases (hp.1) (fun j ↦ (hp.2.1 j).trans fun u ↦ Nat.sub_le _ _) i
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hp.2.2]
        ext u
        simp only [Pi.add_apply, Pi.sub_apply]
        exact Nat.add_sub_of_le (hp.1 u)
    · intro ℓ hℓ
      simp only [Finset.mem_sigma, mem_boxIic, Finset.mem_filter, Fintype.mem_piFinset] at hℓ ⊢
      have h0 : ℓ 0 ≤ k := by
        intro u
        have hk := congrArg (fun f : Fin d → ℕ ↦ f u) hℓ.2
        rw [Finset.sum_apply] at hk
        rw [← hk]
        exact Finset.single_le_sum (fun i _ ↦ Nat.zero_le (ℓ i u)) (Finset.mem_univ 0)
      have htail_sum : ∑ i : Fin (n + 1), Fin.tail ℓ i = k - ℓ 0 := by
        ext u
        have hk := congrArg (fun f : Fin d → ℕ ↦ f u) hℓ.2
        rw [Fin.sum_univ_succ] at hk
        simp only [Pi.add_apply, Finset.sum_apply] at hk ⊢
        change ∑ c : Fin (n + 1), ℓ c.succ u = k u - ℓ 0 u
        have hk0 : ℓ 0 u + ∑ c : Fin (n + 1), ℓ c.succ u = k u := hk
        omega
      refine ⟨h0, fun j u ↦ ?_, htail_sum⟩
      have hj : Fin.tail ℓ j u ≤ (∑ i : Fin (n + 1), Fin.tail ℓ i) u := by
        simpa [Finset.sum_apply] using
          Finset.single_le_sum (fun i _ ↦ Nat.zero_le (Fin.tail ℓ i u)) (Finset.mem_univ j)
      have hsub := congrArg (fun f : Fin d → ℕ ↦ f u) htail_sum
      exact hj.trans (by rw [hsub])
    · intro ⟨ℓ₀, ℓ'⟩ _
      ext <;> simp
    · intro ℓ _
      exact Fin.cons_self_tail ℓ
    · intro ⟨ℓ₀, ℓ'⟩ _
      have h := Fin.prod_univ_succ
        (fun i : Fin (n + 2) ↦ a (Fin.cons (α := fun _ ↦ (Fin d → ℕ)) ℓ₀ ℓ' i))
      simp only [Fin.cons_zero, Fin.cons_succ] at h
      exact h.symm

end SequenceRing

section VanishingAndInverse

/-- Lemma `\label{lem:vanishing-powers}`: if `c 0 = 0`, then `(c ^ n) k = 0` for all `n > |k|_1`. -/
theorem pow_eq_zero_of_sum_lt {d : ℕ} {c : MultiSeq d} (hc : c 0 = 0)
    {n : ℕ} {k : Fin d → ℕ} (hn : l1Norm k < n) : (c ^ n) k = 0 := by
  have hn1 : 1 ≤ n := lt_of_le_of_lt (Nat.zero_le _) hn
  rw [pow_apply_sum_pi c n k hn1]
  refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
  rw [Finset.mem_filter] at hℓ
  by_cases h0 : ∃ i : Fin n, ℓ i = 0
  · obtain ⟨i, hi⟩ := h0
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hc])
  · push Not at h0
    have hge : ∀ i : Fin n, 1 ≤ l1Norm (ℓ i) := fun i ↦ by
      have := h0 i
      by_contra! hlt
      have hz : l1Norm (ℓ i) = 0 := by omega
      exact this (l1Norm_eq_zero_iff.mp hz)
    have hsum_norm : l1Norm k = ∑ i : Fin n, l1Norm (ℓ i) := by
      rw [← hℓ.2, l1Norm_def]
      simp_rw [Finset.sum_apply]
      rw [Finset.sum_comm]
      rfl
    have hle : n ≤ l1Norm k := by
      rw [hsum_norm]
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hge i
    omega

/-- Normalized sequence $\widetilde{a}(k) = a(k) / a(0_d)$ (`\eqref{eq:normalize-a}`). -/
noncomputable def normalize {d : ℕ} (a : MultiSeq d) : MultiSeq d :=
  ⟨fun k ↦ a k / a 0⟩

@[simp]
theorem normalize_apply {d : ℕ} (a : MultiSeq d) (k : Fin d → ℕ) :
    normalize a k = a k / a 0 := rfl

theorem normalize_zero {d : ℕ} {a : MultiSeq d} (ha : a 0 ≠ 0) : normalize a 0 = 1 :=
  div_self ha

/-- Constructive convolutional inverse $a^{(-1)}(k)$ via the finite truncated geometric series
(`\eqref{eq:inverse-geometric}`). Totalized to `0` when `a 0 = 0`. -/
noncomputable def convInv {d : ℕ} (a : MultiSeq d) : MultiSeq d where
  toFun k := (a 0)⁻¹ * ∑ n ∈ Finset.range (l1Norm k + 1), ((1 - normalize a) ^ n) k

/-- Definitional formula for `convInv`. -/
theorem convInv_def {d : ℕ} (a : MultiSeq d) :
    convInv a = ⟨fun k ↦ (a 0)⁻¹ * ∑ n ∈ Finset.range (l1Norm k + 1),
      ((1 - normalize a) ^ n) k⟩ := rfl

theorem convInv_apply {d : ℕ} (a : MultiSeq d) (k : Fin d → ℕ) :
    convInv a k = (a 0)⁻¹ * ∑ n ∈ Finset.range (l1Norm k + 1), ((1 - normalize a) ^ n) k := rfl

private lemma convInv_eq_inv_mul_sum_of_gt {d : ℕ} {a : MultiSeq d} (ha : a 0 ≠ 0)
    {k : Fin d → ℕ} {M : ℕ} (hM : l1Norm k < M) :
    convInv a k = (a 0)⁻¹ * ∑ n ∈ Finset.range (M + 1), ((1 - normalize a) ^ n) k := by
  have hc0 : (1 - normalize a) 0 = 0 := by simp [ha]
  rw [convInv_apply]
  congr 1
  have hsub : l1Norm k + 1 ≤ M + 1 := Nat.succ_le_succ (Nat.le_of_lt hM)
  rw [← Finset.sum_subset (Finset.range_mono hsub)]
  intro n hn hnot
  rw [Finset.mem_range, not_lt] at hnot
  exact pow_eq_zero_of_sum_lt hc0 hnot

/-- Left-multiplication by `a` on `convInv a` equals `1 = convUnit d` when `a 0 ≠ 0`
(`\label{thm:inverse-exists}`). -/
@[simp]
theorem mul_convInv {d : ℕ} {a : MultiSeq d} (ha : a 0 ≠ 0) : a * convInv a = 1 := by
  ext k
  have hc0 : (1 - normalize a) 0 = 0 := by simp [ha]
  let c : MultiSeq d := 1 - normalize a
  let M : ℕ := l1Norm k + 1
  have hb : ∀ ℓ ∈ boxIic k,
      convInv a (k - ℓ) = (a 0)⁻¹ * ∑ n ∈ Finset.range (M + 1), (c ^ n) (k - ℓ) := by
    intro ℓ hℓ
    rw [mem_boxIic] at hℓ
    have hnorm : l1Norm (k - ℓ) ≤ l1Norm k := Finset.sum_le_sum fun u _ ↦ Nat.sub_le _ _
    exact convInv_eq_inv_mul_sum_of_gt ha (lt_of_le_of_lt hnorm (Nat.lt_succ_self _))
  have hm : (a * convInv a) k =
      (normalize a * ⟨fun m ↦ ∑ n ∈ Finset.range (M + 1), (c ^ n) m⟩) k := by
    rw [mul_apply, mul_apply]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [hb ℓ hℓ, normalize_apply, div_eq_mul_inv]
    ring
  rw [hm]
  have hnorm_eq : normalize a = 1 - c := by simp [c]
  rw [hnorm_eq]
  have hid : (1 - c) * ∑ n ∈ Finset.range (M + 1), c ^ n = 1 - c ^ (M + 1) := by
    have hgeom : (c - 1) * ∑ i ∈ Finset.range (M + 1), c ^ i = c ^ (M + 1) - 1 :=
      mul_geom_sum c (M + 1)
    calc (1 - c) * ∑ n ∈ Finset.range (M + 1), c ^ n
        = -((c - 1) * ∑ n ∈ Finset.range (M + 1), c ^ n) := by ring
      _ = -(c ^ (M + 1) - 1) := by rw [hgeom]
      _ = 1 - c ^ (M + 1) := by ring
  have hseq_eq : (⟨fun m ↦ ∑ n ∈ Finset.range (M + 1), (c ^ n) m⟩ : MultiSeq d) =
      ∑ n ∈ Finset.range (M + 1), c ^ n := by
    ext m
    exact (finset_sum_apply_multiSeq (fun n ↦ c ^ n) (Finset.range (M + 1)) m).symm
  rw [hseq_eq, hid, sub_apply]
  have hcpow : (c ^ (M + 1)) k = 0 := pow_eq_zero_of_sum_lt hc0 (by omega)
  simp [hcpow]

@[simp]
theorem convInv_mul {d : ℕ} {a : MultiSeq d} (ha : a 0 ≠ 0) : convInv a * a = 1 := by
  rw [mul_comm, mul_convInv ha]

/-- Uniqueness of convolutional inverse: any sequence `b` satisfying `a * b = 1`
equals `convInv a`. -/
theorem eq_convInv_of_mul_eq_one {d : ℕ} {a b : MultiSeq d} (hab : a * b = 1) :
    b = convInv a := by
  have ha0 : a 0 ≠ 0 := by
    have h0 : a 0 * b 0 = 1 := by
      have h := congrArg (fun f : MultiSeq d ↦ f 0) hab
      rw [mul_apply, boxIic_zero, Finset.sum_singleton] at h
      have hsub : (0 : Fin d → ℕ) - 0 = 0 := funext fun _ ↦ Nat.sub_zero 0
      simpa [hsub] using h
    exact left_ne_zero_of_mul_eq_one h0
  calc b = 1 * b := (one_mul b).symm
    _ = (convInv a * a) * b := by rw [convInv_mul ha0]
    _ = convInv a * (a * b) := mul_assoc _ _ _
    _ = convInv a := by rw [hab, mul_one]

/-- Existence characterization for convolutional invertibility (`\label{thm:inverse-exists}`):
`a` is a unit in `MultiSeq d` iff `a 0 ≠ 0`. -/
theorem isUnit_iff_apply_zero_ne_zero {d : ℕ} (a : MultiSeq d) :
    IsUnit a ↔ a 0 ≠ 0 := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ha ↦ ⟨⟨a, convInv a, mul_convInv ha, convInv_mul ha⟩, rfl⟩⟩
  have h0 : (u : MultiSeq d) 0 * (u.inv : MultiSeq d) 0 = 1 := by
    have hmul := congrArg (fun f : MultiSeq d ↦ f 0) u.val_inv
    have hsub : (0 : Fin d → ℕ) - 0 = 0 := funext fun _ ↦ Nat.sub_zero 0
    rw [mul_apply, boxIic_zero, Finset.sum_singleton, hsub, one_eq_convUnit,
      convUnit_zero] at hmul
    exact hmul
  rw [hu] at h0
  exact left_ne_zero_of_mul_eq_one h0

/-- Binomial expansion formula for the convolutional inverse (`\eqref{eq:inverse-binomial}`). -/
theorem convInv_eq_binomial_sum {d : ℕ} {a : MultiSeq d} (k : Fin d → ℕ) :
    convInv a k = (a 0)⁻¹ * ∑ n ∈ Finset.range (l1Norm k + 1),
      (-1 : ℝ) ^ n * ((l1Norm k + 1).choose (n + 1) : ℝ) * (normalize a ^ n) k := by
  rw [convInv_apply]
  congr 1
  simp_rw [convUnit_sub_pow]
  have hstep : ∑ m ∈ Finset.range (l1Norm k + 1),
      ((∑ j ∈ Finset.range (m + 1), ((-1 : ℝ) ^ j * (m.choose j : ℝ)) • normalize a ^ j)) k =
      ∑ m ∈ Finset.range (l1Norm k + 1), ∑ j ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ j * (m.choose j : ℝ)) * (normalize a ^ j) k := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    exact finset_sum_apply_multiSeq (fun j ↦ ((-1 : ℝ) ^ j * (m.choose j : ℝ)) • normalize a ^ j)
      (Finset.range (m + 1)) k
  rw [hstep]
  let r := l1Norm k
  have hswap : (∑ m ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (m + 1),
      ((-1 : ℝ) ^ j * (m.choose j : ℝ)) * (normalize a ^ j) k) =
      ∑ j ∈ Finset.range (r + 1), ∑ m ∈ Finset.Ico j (r + 1),
        ((-1 : ℝ) ^ j * (m.choose j : ℝ)) * (normalize a ^ j) k := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun p _ ↦ ⟨p.2, p.1⟩) (fun p _ ↦ ⟨p.2, p.1⟩)
      (fun ⟨m, j⟩ hp ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢; omega)
      (fun ⟨j, m⟩ hp ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢; omega)
      (fun ⟨m, j⟩ _ ↦ rfl) (fun ⟨j, m⟩ _ ↦ rfl) (fun ⟨m, j⟩ _ ↦ rfl)
  rw [hswap]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hhockey : ∑ m ∈ Finset.Ico j (r + 1), m.choose j = (r + 1).choose (j + 1) := by
    have hIcc : Finset.Ico j (r + 1) = Finset.Icc j r := by
      ext m; simp [Finset.mem_Ico, Finset.mem_Icc]
    rw [hIcc, Nat.sum_Icc_choose r j]
  have hcast : (∑ m ∈ Finset.Ico j (r + 1), (m.choose j : ℝ)) = ((r + 1).choose (j + 1) : ℝ) := by
    exact_mod_cast hhockey
  rw [hcast]

/-- Value of `convInv a` at `0` (`\label{prop:inv-recursion}`). -/
@[simp]
theorem convInv_zero {d : ℕ} (a : MultiSeq d) : convInv a 0 = (a 0)⁻¹ := by
  simp [convInv_apply]

/-- Recursive formula for the convolutional inverse (`\label{prop:inv-recursion}`):
$b(k) = -\frac{1}{a(0_d)} \sum_{0_d \le_d \ell <_d k} b(\ell) a(k - \ell)$ for $k \neq 0_d$. -/
theorem convInv_eq_neg_div_sum_lt {d : ℕ} {a : MultiSeq d} (ha : a 0 ≠ 0) {k : Fin d → ℕ}
    (hk : k ≠ 0) :
    convInv a k = -(a 0)⁻¹ * ∑ ℓ ∈ (boxIic k).erase k, convInv a ℓ * a (k - ℓ) := by
  have h0 : (convInv a * a) k = 0 := by
    rw [convInv_mul ha, one_eq_convUnit, convUnit_apply, ite_eq_right hk]
  rw [mul_apply, ← Finset.add_sum_erase _ _ (mem_boxIic.mpr le_rfl)] at h0
  have hsub : k - k = 0 := funext fun u ↦ Nat.sub_self (k u)
  rw [hsub] at h0
  have hsolve : convInv a k * a 0 = -∑ ℓ ∈ (boxIic k).erase k, convInv a ℓ * a (k - ℓ) :=
    eq_neg_of_add_eq_zero_left h0
  calc convInv a k = (convInv a k * a 0) * (a 0)⁻¹ := by field_simp [ha]
    _ = (-∑ ℓ ∈ (boxIic k).erase k, convInv a ℓ * a (k - ℓ)) * (a 0)⁻¹ := by rw [hsolve]
    _ = -(a 0)⁻¹ * ∑ ℓ ∈ (boxIic k).erase k, convInv a ℓ * a (k - ℓ) := by ring

end VanishingAndInverse

section ExamplesAndMultiset

/-- Constant-one summation sequence $s_d(k) = 1$ on $\mathbb{N}^d$
(`\label{ex:summation-difference}`). -/
def convConstOne (d : ℕ) : MultiSeq d where
  toFun _ := 1

/-- Definitional formula for `convConstOne`. -/
theorem convConstOne_def (d : ℕ) : convConstOne d = ⟨fun _ ↦ 1⟩ := rfl

@[simp, grind =]
theorem convConstOne_apply {d : ℕ} (k : Fin d → ℕ) : convConstOne d k = 1 := rfl

/-- Summation identity `(s_d * a) k = ∑_{ℓ ≤_d k} a(ℓ)` (`\eqref{eq:multi-sum}`). -/
theorem convConstOne_mul_apply {d : ℕ} (a : MultiSeq d) (k : Fin d → ℕ) :
    (convConstOne d * a) k = ∑ ℓ ∈ boxIic k, a ℓ := by
  rw [mul_comm, mul_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp

/-- Inclusion–exclusion finite-difference kernel $\delta_d(k) = (-1)^{|k|_1}$ for $k \in \{0,1\}^d$,
and `0` otherwise (`\label{ex:summation-difference}`). -/
def convDiff (d : ℕ) : MultiSeq d where
  toFun k := if ∀ u : Fin d, k u ≤ 1 then (-1 : ℝ) ^ l1Norm k else 0

/-- Definitional formula for `convDiff`. -/
theorem convDiff_def (d : ℕ) :
    convDiff d = ⟨fun k ↦ if ∀ u : Fin d, k u ≤ 1 then (-1 : ℝ) ^ l1Norm k else 0⟩ := rfl

@[simp, grind =]
theorem convDiff_apply {d : ℕ} (k : Fin d → ℕ) :
    convDiff d k = if ∀ u : Fin d, k u ≤ 1 then (-1 : ℝ) ^ l1Norm k else 0 := rfl

private theorem mul_one_sub_X_coeff {d : ℕ} (φ : MvPowerSeries (Fin d) ℝ) (a : Fin d)
    (m : Fin d →₀ ℕ) :
    MvPowerSeries.coeff m (φ * (1 - MvPowerSeries.X a)) =
      MvPowerSeries.coeff m φ -
        if 1 ≤ m a then MvPowerSeries.coeff (m - Finsupp.single a 1) φ else 0 := by
  rw [mul_sub, mul_one, map_sub, MvPowerSeries.X_def,
    MvPowerSeries.coeff_mul_monomial]
  simp only [mul_one, Finsupp.single_le_iff]

private theorem coeff_toMvPowerSeries_convConstOne (d : ℕ) :
    toMvPowerSeriesEquiv d (convConstOne d) * ∏ u : Fin d, (1 - MvPowerSeries.X u) = 1 := by
  have hind : ∀ (s : Finset (Fin d)) (m : Fin d →₀ ℕ),
      MvPowerSeries.coeff m (toMvPowerSeriesEquiv d (convConstOne d) *
        ∏ u ∈ s, (1 - MvPowerSeries.X u)) =
      if ∀ u ∈ s, m u = 0 then 1 else 0 := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro m
      simp [toMvPowerSeriesEquiv]
    | @insert a s has ih =>
      intro m
      rw [Finset.prod_insert has, mul_comm (1 - MvPowerSeries.X a), ← mul_assoc,
        mul_one_sub_X_coeff, ih m]
      by_cases hma : m a = 0
      · have hnot : ¬ (1 ≤ m a) := by omega
        rw [ite_eq_right hnot, sub_zero]
        simp [hma]
      · have hle : 1 ≤ m a := Nat.pos_of_ne_zero hma
        rw [ite_eq_left hle, ih (m - Finsupp.single a 1)]
        have ha_mem : ¬ (∀ u ∈ insert a s, m u = 0) :=
          fun h ↦ hma (h a (Finset.mem_insert_self a s))
        rw [ite_eq_right ha_mem]
        have heq_iff : (∀ u ∈ s, m u = 0) ↔
            (∀ u ∈ s, (m - Finsupp.single a 1 : Fin d →₀ ℕ) u = 0) := by
          refine forall₂_congr fun u hu ↦ ?_
          have hua : u ≠ a := fun h ↦ has (h ▸ hu)
          simp [Finsupp.coe_tsub, Pi.sub_apply, hua.symm]
        rw [if_congr heq_iff rfl rfl]
        simp
  ext m
  rw [hind Finset.univ m, MvPowerSeries.coeff_one]
  have hiff : (∀ u ∈ (Finset.univ : Finset (Fin d)), m u = 0) ↔ m = 0 := by
    simp [Finsupp.ext_iff]
  rw [if_congr hiff rfl rfl]

private theorem toMvPowerSeries_convDiff (d : ℕ) :
    toMvPowerSeriesEquiv d (convDiff d) = ∏ u : Fin d, (1 - MvPowerSeries.X u) := by
  have hind : ∀ (s : Finset (Fin d)) (m : Fin d →₀ ℕ),
      MvPowerSeries.coeff m (∏ u ∈ s, (1 - MvPowerSeries.X u : MvPowerSeries (Fin d) ℝ)) =
        if (∀ u ∈ s, m u ≤ 1) ∧ (∀ u, u ∉ s → m u = 0) then
          (-1 : ℝ) ^ (∑ u ∈ s, m u)
        else 0 := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro m
      rw [Finset.prod_empty, MvPowerSeries.coeff_one]
      simp [Finsupp.ext_iff]
    | @insert a s has ih =>
      intro m
      rw [Finset.prod_insert has, mul_comm, mul_one_sub_X_coeff]
      by_cases hma : 1 ≤ m a
      · rw [ite_eq_left hma, ih m, ih (m - Finsupp.single a 1)]
        have hma0 : m a ≠ 0 := Nat.one_le_iff_ne_zero.mp hma
        have hcond1 : ¬ ((∀ u ∈ s, m u ≤ 1) ∧ ∀ u, u ∉ s → m u = 0) := by
          rintro ⟨_, hnot⟩
          exact hma0 (hnot a has)
        rw [ite_eq_right hcond1, zero_sub]
        have hcond2 : ((∀ u ∈ s, (m - Finsupp.single a 1 : Fin d →₀ ℕ) u ≤ 1) ∧
            ∀ u, u ∉ s → (m - Finsupp.single a 1 : Fin d →₀ ℕ) u = 0) ↔
            ((∀ u ∈ insert a s, m u ≤ 1) ∧ ∀ u, u ∉ insert a s → m u = 0) := by
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
            · rcases Finset.mem_insert.mp hu with rfl | hus
              · have hzero := h2 u has
                simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply, ite_true] at hzero
                omega
              · have := h1 u hus
                have hua : u ≠ a := fun h ↦ has (h ▸ hus)
                simpa [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply, hua.symm] using this
            · have hus : u ∉ s := fun h ↦ hu (Finset.mem_insert_of_mem h)
              have hua : u ≠ a := fun h ↦ hu (h ▸ Finset.mem_insert_self a s)
              simpa [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply, hua.symm] using h2 u hus
          · rintro ⟨h1, h2⟩
            refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
            · have hua : u ≠ a := fun h ↦ has (h ▸ hu)
              simpa [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply, hua.symm] using
                h1 u (Finset.mem_insert_of_mem hu)
            · by_cases hua : u = a
              · subst hua
                have ha1 := h1 u (Finset.mem_insert_self u s)
                simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply, ite_true]
                omega
              · simpa [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply, hua] using
                  h2 u (by simp [hua, hu])
        rw [if_congr hcond2 rfl rfl]
        split_ifs with hgood
        · have hsum_s : ∑ u ∈ s, (m - Finsupp.single a 1 : Fin d →₀ ℕ) u = ∑ u ∈ s, m u := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            have hua : u ≠ a := fun h ↦ has (h ▸ hu)
            simp [Finsupp.coe_tsub, Pi.sub_apply, hua.symm]
          have hma1 : m a = 1 := by
            have := hgood.1 a (Finset.mem_insert_self a s)
            omega
          rw [hsum_s, Finset.sum_insert has, hma1, pow_add, pow_one]
          ring
        · simp
      · have hma0 : m a = 0 := by omega
        rw [ite_eq_right hma, sub_zero, ih m]
        have hcond : ((∀ u ∈ s, m u ≤ 1) ∧ ∀ u, u ∉ s → m u = 0) ↔
            ((∀ u ∈ insert a s, m u ≤ 1) ∧ ∀ u, u ∉ insert a s → m u = 0) := by
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨fun u hu ↦ ?_, fun u hu ↦ h2 u fun h ↦ hu (Finset.mem_insert_of_mem h)⟩
            rcases Finset.mem_insert.mp hu with rfl | hus
            · omega
            · exact h1 u hus
          · rintro ⟨h1, h2⟩
            refine ⟨fun u hu ↦ h1 u (Finset.mem_insert_of_mem hu), fun u hu ↦ ?_⟩
            by_cases hua : u = a
            · exact hua ▸ hma0
            · exact h2 u (by simp [hua, hu])
        rw [if_congr hcond rfl rfl]
        split_ifs with hgood
        · rw [Finset.sum_insert has, hma0, zero_add]
        · rfl
  ext m
  rw [hind Finset.univ m]
  simp only [toMvPowerSeriesEquiv, RingEquiv.coe_mk, Equiv.coe_fn_mk, coeff_multiSeqToSeries,
    Finset.mem_univ, forall_true_left, not_true_eq_false, IsEmpty.forall_iff, convDiff_apply,
    l1Norm_def, piEquivFinsupp_symm_apply]
  have h1 : ((∀ u : Fin d, m u ≤ 1) ∧ ∀ _ : Fin d, True) ↔ ∀ u : Fin d, m u ≤ 1 := by simp
  rw [if_congr h1 rfl rfl]
  rfl

/-- Inverse identity `s_d * δ_d = e_0` (`\label{ex:summation-difference}`). -/
@[simp]
theorem convConstOne_mul_convDiff (d : ℕ) : convConstOne d * convDiff d = 1 := by
  apply (toMvPowerSeriesEquiv d).injective
  rw [(toMvPowerSeriesEquiv d).map_mul, (toMvPowerSeriesEquiv d).map_one]
  change toMvPowerSeriesEquiv d (convConstOne d) * toMvPowerSeriesEquiv d (convDiff d) = 1
  rw [toMvPowerSeries_convDiff]
  exact coeff_toMvPowerSeries_convConstOne d

/-- Therefore `convInv (convConstOne d) = convDiff d` (`\label{ex:summation-difference}`). -/
@[simp]
theorem convInv_convConstOne (d : ℕ) : convInv (convConstOne d) = convDiff d :=
  (eq_convInv_of_mul_eq_one (convConstOne_mul_convDiff d)).symm

/-- Finite-difference formula `(\delta_d * a)(k) = ∑_{ℓ ≤_d 1_d, ℓ ≤_d k} (-1)^{|ℓ|_1} a(k - ℓ)`
(`\eqref{eq:multi-diff}`). -/
theorem convDiff_mul_apply {d : ℕ} (a : MultiSeq d) (k : Fin d → ℕ) :
    (convDiff d * a) k =
      ∑ ℓ ∈ boxIic (fun _ ↦ 1) ∩ boxIic k, (-1 : ℝ) ^ l1Norm ℓ * a (k - ℓ) := by
  rw [mul_apply]
  have hsub : boxIic (fun _ : Fin d ↦ 1) ∩ boxIic k ⊆ boxIic k := Finset.inter_subset_right
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [Finset.mem_inter, mem_boxIic] at hℓ
    have h1 : ∀ u : Fin d, ℓ u ≤ 1 := hℓ.1
    rw [convDiff_apply, ite_eq_left h1]
  · intro ℓ hℓ hnot
    have hnot1 : ¬ (∀ u : Fin d, ℓ u ≤ 1) := fun h1 ↦
      hnot (Finset.mem_inter.mpr ⟨mem_boxIic.mpr h1, hℓ⟩)
    simp [convDiff_apply, hnot1]

/-- Explicit 2D inclusion–exclusion finite-difference identity (`\label{ex:summation-difference}`):
for $k_1, k_2 \ge 1$,
$(\delta_2 * a)(k_1, k_2) =
a(k_1, k_2) - a(k_1 - 1, k_2) - a(k_1, k_2 - 1) + a(k_1 - 1, k_2 - 1)$. -/
theorem convDiff_mul_apply_two (a : MultiSeq 2) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    (convDiff 2 * a) ![k₁, k₂] =
      a ![k₁, k₂] - a ![k₁ - 1, k₂] - a ![k₁, k₂ - 1] + a ![k₁ - 1, k₂ - 1] := by
  rw [convDiff_mul_apply]
  have hle : (fun _ : Fin 2 ↦ (1 : ℕ)) ≤ ![k₁, k₂] := fun i ↦ by fin_cases i <;> assumption
  have hinter : boxIic (fun _ : Fin 2 ↦ 1) ∩ boxIic ![k₁, k₂] = boxIic (fun _ : Fin 2 ↦ 1) :=
    Finset.inter_eq_left.mpr fun ℓ hℓ ↦ mem_boxIic.mpr ((mem_boxIic.mp hℓ).trans hle)
  rw [hinter]
  have hbox : boxIic (fun _ : Fin 2 ↦ (1 : ℕ)) =
      {![0, 0], ![1, 0], ![0, 1], ![1, 1]} := by
    ext ℓ
    simp only [mem_boxIic, Pi.le_def, Fin.forall_fin_two, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h0, h1⟩
      have h0' : ℓ 0 = 0 ∨ ℓ 0 = 1 := by omega
      have h1' : ℓ 1 = 0 ∨ ℓ 1 = 1 := by omega
      rcases h0' with h0' | h0' <;> rcases h1' with h1' | h1'
      · left; ext i; fin_cases i <;> simp [h0', h1']
      · right; right; left; ext i; fin_cases i <;> simp [h0', h1']
      · right; left; ext i; fin_cases i <;> simp [h0', h1']
      · right; right; right; ext i; fin_cases i <;> simp [h0', h1']
    · rintro (rfl | rfl | rfl | rfl) <;> constructor <;> decide
  rw [hbox]
  have h01 : ![0, 0] ≠ (![1, 0] : Fin 2 → ℕ) := by decide
  have h02 : ![0, 0] ≠ (![0, 1] : Fin 2 → ℕ) := by decide
  have h03 : ![0, 0] ≠ (![1, 1] : Fin 2 → ℕ) := by decide
  have h12 : ![1, 0] ≠ (![0, 1] : Fin 2 → ℕ) := by decide
  have h13 : ![1, 0] ≠ (![1, 1] : Fin 2 → ℕ) := by decide
  have h23 : ![0, 1] ≠ (![1, 1] : Fin 2 → ℕ) := by decide
  rw [Finset.sum_insert (by simp [h01, h02, h03]),
    Finset.sum_insert (by simp [h12, h13]),
    Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
  have hn00 : l1Norm (![0, 0] : Fin 2 → ℕ) = 0 := by simp [l1Norm_def]
  have hn10 : l1Norm (![1, 0] : Fin 2 → ℕ) = 1 := by simp [l1Norm_def]
  have hn01 : l1Norm (![0, 1] : Fin 2 → ℕ) = 1 := by simp [l1Norm_def]
  have hn11 : l1Norm (![1, 1] : Fin 2 → ℕ) = 2 := by simp [l1Norm_def]
  have hs00 : ![k₁, k₂] - ![0, 0] = ![k₁, k₂] := by ext i; fin_cases i <;> simp
  have hs10 : ![k₁, k₂] - ![1, 0] = ![k₁ - 1, k₂] := by ext i; fin_cases i <;> simp
  have hs01 : ![k₁, k₂] - ![0, 1] = ![k₁, k₂ - 1] := by ext i; fin_cases i <;> simp
  have hs11 : ![k₁, k₂] - ![1, 1] = ![k₁ - 1, k₂ - 1] := by ext i; fin_cases i <;> simp
  rw [hn00, hn10, hn01, hn11, hs00, hs10, hs01, hs11]
  ring

/-- The 1D binomial kernel $b_1 = (1, 1, 0, 0, \dots)$ (`\label{ex:binomial-multiset}`). -/
def b1Seq : MultiSeq 1 where
  toFun k := if k 0 ≤ 1 then 1 else 0

@[simp, grind =]
theorem b1Seq_apply (k : Fin 1 → ℕ) : b1Seq k = if k 0 ≤ 1 then 1 else 0 := rfl

private lemma toMvPowerSeries_b1Seq :
    toMvPowerSeriesEquiv 1 b1Seq = 1 + MvPowerSeries.X (0 : Fin 1) := by
  ext m
  rw [map_add, MvPowerSeries.coeff_one, MvPowerSeries.coeff_X]
  simp only [toMvPowerSeriesEquiv, RingEquiv.coe_mk, Equiv.coe_fn_mk, coeff_multiSeqToSeries,
    b1Seq_apply, piEquivFinsupp_symm_apply]
  by_cases hm0 : m = 0
  · subst hm0
    have hne : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := by
      intro h
      have := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h
      simp at this
    simp [hne]
  · by_cases hm1 : m = Finsupp.single (0 : Fin 1) 1
    · subst hm1
      have hne0 : Finsupp.single (0 : Fin 1) 1 ≠ 0 := by simp
      simp [hne0]
    · have hgt : ¬ (m 0 ≤ 1) := by
        intro hle
        have h0or1 : m 0 = 0 ∨ m 0 = 1 := by omega
        rcases h0or1 with h0 | h1
        · exact hm0 (Finsupp.ext fun i ↦ by fin_cases i; exact h0)
        · exact hm1 (Finsupp.ext fun i ↦ by fin_cases i; simp [h1])
      simp [hm0, hm1, hgt]

/-- Example `\label{ex:binomial-multiset}` (part 1): $b_1^{(n)}(k) = \binom{n}{k_0}$. -/
theorem b1_pow_apply (n : ℕ) (k : Fin 1 → ℕ) :
    (b1Seq ^ n) k = (n.choose (k 0) : ℝ) := by
  rw [← toMvPowerSeriesEquiv_apply_coeff, map_pow, toMvPowerSeries_b1Seq, add_comm,
    add_pow, map_sum]
  have hsingle : ∀ j ∈ Finset.range (n + 1),
      MvPowerSeries.coeff (piEquivFinsupp 1 k)
        (MvPowerSeries.X (0 : Fin 1) ^ j * (1 : MvPowerSeries (Fin 1) ℝ) ^ (n - j) *
          (n.choose j : MvPowerSeries (Fin 1) ℝ)) =
      if j = k 0 then (n.choose j : ℝ) else 0 := by
    intro j _
    rw [one_pow, mul_one, ← map_natCast (MvPowerSeries.C : ℝ →+* MvPowerSeries (Fin 1) ℝ),
      mul_comm, MvPowerSeries.coeff_C_mul, MvPowerSeries.X_def, MvPowerSeries.monomial_pow,
      one_pow, Finsupp.smul_single, smul_eq_mul, mul_one, MvPowerSeries.coeff_monomial]
    have heq : piEquivFinsupp 1 k = Finsupp.single (0 : Fin 1) j ↔ j = k 0 := by
      rw [Finsupp.ext_iff]
      simp only [Finsupp.single_apply, piEquivFinsupp_apply]
      constructor
      · intro h; simpa using (h 0).symm
      · intro h i; fin_cases i; simp [h]
    rw [if_congr heq rfl rfl]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hsingle]
  by_cases hle : k 0 ≤ n
  · rw [Finset.sum_ite_eq']
    simp [Nat.lt_succ_iff.mpr hle]
  · rw [Finset.sum_eq_zero]
    · exact (Nat.cast_eq_zero.mpr (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hle))).symm
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [ite_eq_right (by omega)]

/-- Convolution power of the 1D constant-one sequence:
$s_1^{(n)}(k) = \binom{n + k_0 - 1}{k_0} = \mathrm{multichoose}\, n\, (k_0)$ for $n \ge 1$
(`\label{ex:binomial-multiset}`). -/
theorem s1_pow_apply {n : ℕ} (hn : 1 ≤ n) (k : Fin 1 → ℕ) :
    (convConstOne 1 ^ n) k = (n.multichoose (k 0) : ℝ) := by
  induction n, hn using Nat.le_induction generalizing k with
  | base => simp
  | succ m hm ih =>
    rw [pow_succ, mul_apply]
    have hbox : boxIic k = Finset.image (fun j ↦ fun _ : Fin 1 ↦ j) (Finset.Iic (k 0)) := by
      ext ℓ
      simp only [mem_boxIic, Pi.le_def, Fin.forall_fin_one, Finset.mem_image, Finset.mem_Iic]
      exact ⟨fun h ↦ ⟨ℓ 0, h, funext fun i ↦ by fin_cases i; rfl⟩,
        fun ⟨j, hj, heq⟩ ↦ heq ▸ hj⟩
    rw [hbox, Finset.sum_image (fun a _ b _ h ↦ congrArg (fun f ↦ f 0) h)]
    have hterm : ∀ j ∈ Finset.Iic (k 0),
        (convConstOne 1 ^ m) (fun _ ↦ j) * convConstOne 1 (k - fun _ ↦ j) =
          (m.multichoose j : ℝ) := by
      intro j _
      rw [ih (fun _ ↦ j), convConstOne_apply, mul_one]
    rw [Finset.sum_congr rfl hterm]
    have hIic : Finset.Iic (k 0) = Finset.range (k 0 + 1) := by
      ext j; simp [Finset.mem_Iic, Finset.mem_range]
    rw [hIic]
    norm_cast
    rw [Nat.sum_range_multichoose (k 0) m, Nat.multichoose_eq]
    have hsum : m + 1 + k 0 - 1 = k 0 + m := by omega
    rw [hsum, Nat.choose_symm_add]

/-- Explicit $n$-fold convolution power of $s_d$ (`\label{prop:sd-nfold}`):
for $n \ge 1$ and $k \in \mathbb{N}^d$,
$s_d^{(n)}(k) = \prod_{u=1}^d \binom{n + k_u - 1}{k_u}$. -/
theorem convConstOne_pow_apply {d n : ℕ} (hn : 1 ≤ n) (k : Fin d → ℕ) :
    (convConstOne d ^ n) k = ∏ u : Fin d, (n.multichoose (k u) : ℝ) := by
  induction n, hn using Nat.le_induction generalizing k with
  | base =>
    simp
  | succ m hm ih =>
    rw [pow_succ, mul_apply]
    have hprod_sum : (∑ ℓ ∈ boxIic k, (convConstOne d ^ m) ℓ * convConstOne d (k - ℓ)) =
        ∑ ℓ ∈ boxIic k, ∏ u : Fin d, (m.multichoose (ℓ u) : ℝ) := by
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [ih ℓ, convConstOne_apply, mul_one]
    rw [hprod_sum, boxIic_def, ← Finset.prod_univ_sum (fun u ↦ Finset.Iic (k u))
      (fun _ j ↦ (m.multichoose j : ℝ))]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    have hIic : Finset.Iic (k u) = Finset.range (k u + 1) := by
      ext j; simp [Finset.mem_Iic, Finset.mem_range]
    rw [hIic]
    norm_cast
    rw [Nat.sum_range_multichoose (k u) m, Nat.multichoose_eq]
    have hsum : m + 1 + k u - 1 = k u + m := by omega
    rw [hsum, Nat.choose_symm_add]

/-- Combinatorial interpretation of $s_d^{(n)}(k)$ (`\label{rem:sd-nfold-comb}`):
$s_d^{(n)}(k)$ equals the number of weak $n$-compositions
$(\ell_1,\dots,\ell_n) \in (\mathbb{N}^d)^n$ with $\sum_{i=1}^n \ell_i = k$
(equivalently $n \times d$ nonnegative integer arrays with column sums $k_u$). -/
theorem convConstOne_pow_eq_card_arrays {d n : ℕ} (hn : 1 ≤ n) (k : Fin d → ℕ) :
    (convConstOne d ^ n) k =
      (((Fintype.piFinset fun _ : Fin n ↦ boxIic k).filter
        (fun ℓ ↦ ∑ i : Fin n, ℓ i = k)).card : ℝ) := by
  rw [pow_apply_sum_pi (convConstOne d) n k hn]
  simp only [convConstOne_apply, Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Numerical caution in `\label{rem:sd-nfold-comb}`: when $n = 2$ and $k = (1, 1)$,
the multinomial line-interleaving count is `6` whereas $s_2^{(2)}(1, 1) = 4$. -/
theorem multiset_interleaving_example :
    ((2 + 1 + 1 - 1).factorial / ((2 - 1).factorial * (1).factorial * (1).factorial) = 6) ∧
      (convConstOne 2 ^ 2) ![1, 1] = 4 := by
  refine ⟨by decide, ?_⟩
  rw [convConstOne_pow_apply (by decide : 1 ≤ 2)]
  rw [Fin.prod_univ_two]
  norm_num [Nat.multichoose_two]

end ExamplesAndMultiset

section CombinatorialIdentity

/-- Section `\label{subsec:comb-identity}` (`\eqref{eq:multiindex-comb-identity}`):
the $d$-dimensional binomial–multiset identity obtained by evaluating $\delta_d = s_d^{(-1)}$
via `convInv_eq_binomial_sum`. -/
theorem sum_neg_one_pow_choose_mul_prod_multichoose_eq (d : ℕ) (k : Fin d → ℕ) :
    ∑ n ∈ Finset.range (l1Norm k + 1),
      (-1 : ℝ) ^ n * ((l1Norm k + 1).choose (n + 1) : ℝ) *
        (∏ u : Fin d, (n.multichoose (k u) : ℝ)) =
      if ∀ u : Fin d, k u ≤ 1 then (-1 : ℝ) ^ l1Norm k else 0 := by
  have hL : convInv (convConstOne d) k = convDiff d k := by rw [convInv_convConstOne]
  rw [convDiff_apply] at hL
  rw [← hL, convInv_eq_binomial_sum k]
  have hnorm : normalize (convConstOne d) = convConstOne d := by
    ext m; simp [normalize_apply]
  rw [hnorm, convConstOne_apply, inv_one, one_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn0 : n = 0
  · subst hn0
    rw [pow_zero (convConstOne d), one_eq_convUnit, convUnit_apply]
    have hprod0 : (∏ u : Fin d, ((0 : ℕ).multichoose (k u) : ℝ)) = if k = 0 then 1 else 0 := by
      by_cases hk : k = 0
      · subst hk; simp [Nat.multichoose_zero_right]
      · rw [ite_eq_right hk]
        have hex : ∃ u : Fin d, k u ≠ 0 := by
          by_contra! hzero
          exact hk (funext hzero)
        obtain ⟨u, hu⟩ := hex
        refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hu
        simp [hm, Nat.multichoose_zero_succ]
    rw [hprod0]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    rw [convConstOne_pow_apply hn1 k]

/-- Regression residual check (`\eqref{eq:inverse-check-residual}`):
for any `b` matching `δ_d` on `boxIic k` (in particular any valid inversion routine on
`{0,...,K}^d`), the convolution residual `(s_d * b) k - e_0 k` vanishes. -/
theorem convConstOne_mul_convInv_sub_convUnit_eq_zero {d : ℕ} (k : Fin d → ℕ)
    (b : MultiSeq d) (hb : ∀ ℓ ∈ boxIic k, b ℓ = convDiff d ℓ) :
    (convConstOne d * b) k - convUnit d k = 0 := by
  have hconv : (convConstOne d * b) k = (convConstOne d * convDiff d) k := by
    rw [mul_apply, mul_apply]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hsub : k - ℓ ∈ boxIic k := mem_boxIic.mpr fun u ↦ Nat.sub_le _ _
    rw [hb (k - ℓ) hsub]
  rw [hconv, convConstOne_mul_convDiff, one_eq_convUnit, sub_self]

end CombinatorialIdentity

section NewtonInversion

/-- Truncated Newton reciprocal update step (`\eqref{eq:newton-multi}`,
`\eqref{eq:newton-update-app}`):
$P_{b, \mathrm{next}} = P_b (2 - P_a P_b) \bmod \mathfrak{m}^{2m}$ in
$\mathbb{R}[x_1,\dots,x_d]$. -/
noncomputable def newtonUpdate (d m : ℕ) (Pa Pb : MvPowerSeries (Fin d) ℝ) :
    MvPolynomial (Fin d) ℝ :=
  MvPowerSeries.truncTotal (2 * m) (Pb * (2 - Pa * Pb))

theorem newtonUpdate_def (d m : ℕ) (Pa Pb : MvPowerSeries (Fin d) ℝ) :
    newtonUpdate d m Pa Pb = MvPowerSeries.truncTotal (2 * m) (Pb * (2 - Pa * Pb)) := rfl

private lemma mvPowerSeries_coeff_sq_eq_zero_of_lt {d m : ℕ}
    {E : MvPowerSeries (Fin d) ℝ}
    (hE : ∀ x : Fin d →₀ ℕ, x.degree < m → MvPowerSeries.coeff x E = 0)
    {x : Fin d →₀ ℕ} (hx : x.degree < 2 * m) :
    MvPowerSeries.coeff x (E ^ 2) = 0 := by
  rw [pow_two, MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  rw [Finset.mem_antidiagonal] at hpq
  have hdeg : pq.1.degree + pq.2.degree = x.degree := by
    rw [← map_add, hpq]
  have hor : pq.1.degree < m ∨ pq.2.degree < m := by omega
  rcases hor with h1 | h2
  · rw [hE pq.1 h1, zero_mul]
  · rw [hE pq.2 h2, mul_zero]

/-- Appendix `\label{app:newton-proof}`: algebraic step identity for Newton reciprocal update:
$P_a P_{b,\mathrm{next}} = 1 - E_m^2$ modulo $\mathfrak{m}^{2m}$, so every monomial of total degree
$< 2m$ in $1 - P_a \cdot \mathrm{newtonUpdate}(d, m, P_a, P_b)$ vanishes and its polynomial
truncation lies in $\mathfrak{m}^{2m}$. -/
theorem newton_step_spec (d m : ℕ) (Pa Pb : MvPowerSeries (Fin d) ℝ)
    (hPb : ∀ x : Fin d →₀ ℕ, x.degree < m → MvPowerSeries.coeff x (1 - Pa * Pb) = 0) :
    ∀ x : Fin d →₀ ℕ, x.degree < 2 * m →
      MvPowerSeries.coeff x (1 - Pa * (newtonUpdate d m Pa Pb : MvPowerSeries (Fin d) ℝ)) = 0 := by
  intro x hx
  rw [map_sub, MvPowerSeries.coeff_one]
  have htrunc_mul :
      MvPowerSeries.coeff x (Pa * (newtonUpdate d m Pa Pb : MvPowerSeries (Fin d) ℝ)) =
        MvPowerSeries.coeff x (Pa * (Pb * (2 - Pa * Pb))) := by
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun pq hpq ↦ ?_
    rw [Finset.mem_antidiagonal] at hpq
    congr 1
    have hdeg2 : pq.2.degree < 2 * m := by
      have hsum : pq.1.degree + pq.2.degree = x.degree := by rw [← map_add, hpq]
      omega
    rw [newtonUpdate_def, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal _ hdeg2]
  have hsq : Pa * (Pb * (2 - Pa * Pb)) = 1 - (1 - Pa * Pb) ^ 2 := by ring
  rw [htrunc_mul, hsq, map_sub, MvPowerSeries.coeff_one]
  have hE2 := mvPowerSeries_coeff_sq_eq_zero_of_lt hPb hx
  rw [hE2]
  ring

/-- Polynomial-ideal form of `\label{app:newton-proof}`: for any truncation level `N`,
`(1 - P_a * P_{b,\mathrm{next}}).truncTotal N ∈ (idealOfVars (Fin d) ℝ) ^ (2 * m)`. -/
theorem newton_error_mem_ideal_pow (d m N : ℕ) (Pa Pb : MvPowerSeries (Fin d) ℝ)
    (hPb : ∀ x : Fin d →₀ ℕ, x.degree < m → MvPowerSeries.coeff x (1 - Pa * Pb) = 0) :
    (MvPowerSeries.truncTotal N
        (1 - Pa * (newtonUpdate d m Pa Pb : MvPowerSeries (Fin d) ℝ))) ∈
      MvPolynomial.idealOfVars (Fin d) ℝ ^ (2 * m) := by
  rw [MvPolynomial.mem_pow_idealOfVars_iff']
  intro x hx
  rw [MvPowerSeries.coeff_truncTotal_eq_ite]
  split_ifs
  · exact newton_step_spec d m Pa Pb hPb x hx
  · rfl

/-- Remark `\label{rem:newton-meaning}`: any series `P_b` satisfying $1 - P_a P_b \equiv 0$
at all total degrees $< m$ agrees coefficientwise with $P_a^{-1}$ (`convInv a`) on all multi-indices
$k$ with $|k|_1 < m$. -/
theorem coeff_newtonUpdate_eq_invOfUnit {d m : ℕ} {a : MultiSeq d} (ha : a 0 ≠ 0)
    (Pb : MvPowerSeries (Fin d) ℝ)
    (hPb : ∀ x : Fin d →₀ ℕ, x.degree < m →
      MvPowerSeries.coeff x (1 - toMvPowerSeriesEquiv d a * Pb) = 0)
    (k : Fin d → ℕ) (hk : l1Norm k < m) :
    MvPowerSeries.coeff (piEquivFinsupp d k) Pb = convInv a k := by
  let diff : MvPowerSeries (Fin d) ℝ := Pb - toMvPowerSeriesEquiv d (convInv a)
  have hmul : toMvPowerSeriesEquiv d a * diff =
      -(1 - toMvPowerSeriesEquiv d a * Pb) := by
    have hinv : toMvPowerSeriesEquiv d a * toMvPowerSeriesEquiv d (convInv a) = 1 := by
      rw [← map_mul, mul_convInv ha, map_one]
    dsimp [diff]
    rw [mul_sub, hinv]
    ring
  have hdeg_all : ∀ n : ℕ, ∀ x : Fin d →₀ ℕ, x.degree < m → x.degree = n →
      MvPowerSeries.coeff x diff = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hx hxn
      have hzero : MvPowerSeries.coeff x (toMvPowerSeriesEquiv d a * diff) = 0 := by
        rw [hmul, map_neg, hPb x hx, neg_zero]
      rw [MvPowerSeries.coeff_mul] at hzero
      have h0mem : (0, x) ∈ Finset.antidiagonal x := by
        rw [Finset.mem_antidiagonal, zero_add]
      rw [← Finset.add_sum_erase _ _ h0mem] at hzero
      have hrest : ∑ pq ∈ (Finset.antidiagonal x).erase (0, x),
          MvPowerSeries.coeff pq.1 (toMvPowerSeriesEquiv d a) *
            MvPowerSeries.coeff pq.2 diff = 0 := by
        refine Finset.sum_eq_zero fun pq hpq ↦ ?_
        rw [Finset.mem_erase, Finset.mem_antidiagonal] at hpq
        have hlt : pq.2 < x := by
          have hle : pq.2 ≤ x := by
            rw [← hpq.2]
            exact le_add_self
          refine lt_of_le_of_ne hle fun heq ↦ ?_
          apply hpq.1
          ext1
          · have hq : pq.1 + x = x := heq ▸ hpq.2
            exact add_eq_right.mp hq
          · exact heq
        have hdeg_strict : pq.2.degree < n := by
          rw [← hxn]
          exact Finsupp.degree_strictMono hlt
        have hdeg_m : pq.2.degree < m := lt_trans hdeg_strict (hxn ▸ hx)
        rw [ih pq.2.degree hdeg_strict pq.2 hdeg_m rfl, mul_zero]
      rw [hrest, add_zero] at hzero
      have ha0 : MvPowerSeries.coeff (0 : Fin d →₀ ℕ) (toMvPowerSeriesEquiv d a) ≠ 0 := by
        have hpi : (0 : Fin d →₀ ℕ) = piEquivFinsupp d 0 := (piEquivFinsupp d).map_zero.symm
        rw [hpi, toMvPowerSeriesEquiv_apply_coeff]
        exact ha
      exact (mul_eq_zero.mp hzero).resolve_left ha0
  have hdiff0 : MvPowerSeries.coeff (piEquivFinsupp d k) diff = 0 := by
    refine hdeg_all (l1Norm k) (piEquivFinsupp d k) ?_ ?_
    · simpa [piEquivFinsupp_degree, l1Norm_def] using hk
    · simp [l1Norm_def]
  dsimp [diff] at hdiff0
  rw [map_sub, toMvPowerSeriesEquiv_apply_coeff, sub_eq_zero] at hdiff0
  exact hdiff0

/-- Combined Newton iteration corollary (`\label{app:newton-proof}` + `\label{rem:newton-meaning}`):
starting from $P_b$ accurate modulo $\mathfrak{m}^m$, `newtonUpdate d m Pa Pb` agrees
coefficientwise with `convInv a` on all multi-indices with $|k|_1 < 2m$. -/
theorem coeff_newtonUpdate_eq_convInv {d m : ℕ} {a : MultiSeq d} (ha : a 0 ≠ 0)
    (Pb : MvPowerSeries (Fin d) ℝ)
    (hPb : ∀ x : Fin d →₀ ℕ, x.degree < m →
      MvPowerSeries.coeff x (1 - toMvPowerSeriesEquiv d a * Pb) = 0)
    (k : Fin d → ℕ) (hk : l1Norm k < 2 * m) :
    (newtonUpdate d m (toMvPowerSeriesEquiv d a) Pb).coeff (piEquivFinsupp d k) =
      convInv a k := by
  have hdeg : (piEquivFinsupp d k).degree < 2 * m := by
    simpa [piEquivFinsupp_degree, l1Norm_def] using hk
  rw [newtonUpdate_def, MvPowerSeries.coeff_truncTotal _ hdeg]
  have hstep := newton_step_spec d m (toMvPowerSeriesEquiv d a) Pb hPb
  have hnext := coeff_newtonUpdate_eq_invOfUnit ha
    (newtonUpdate d m (toMvPowerSeriesEquiv d a) Pb : MvPowerSeries (Fin d) ℝ) hstep k hk
  simpa [newtonUpdate_def, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal _ hdeg]
    using hnext

/-- Explicit $N$-step Newton reciprocal iterate $P_{b,N}$ in $\mathbb{R}[x_1,\dots,x_d]$
(`main.tex:618`, Appendix `\label{app:newton-proof}`), initialized at $P_{b,0} = a_0^{-1}$
(accurate modulo $\mathfrak{m}^{2^0}$) and updated by
$P_{b,N+1} = P_{b,N}(2 - P_a P_{b,N}) \bmod \mathfrak{m}^{2^{N+1}}$. -/
noncomputable def newtonIter (d : ℕ) (Pa : MvPowerSeries (Fin d) ℝ) (a₀ : ℝ) :
    ℕ → MvPolynomial (Fin d) ℝ
  | 0 => MvPolynomial.C a₀⁻¹
  | N + 1 => newtonUpdate d (2 ^ N) Pa (newtonIter d Pa a₀ N)

@[simp]
theorem newtonIter_zero (d : ℕ) (Pa : MvPowerSeries (Fin d) ℝ) (a₀ : ℝ) :
    newtonIter d Pa a₀ 0 = MvPolynomial.C a₀⁻¹ := rfl

@[simp]
theorem newtonIter_succ (d : ℕ) (Pa : MvPowerSeries (Fin d) ℝ) (a₀ : ℝ) (N : ℕ) :
    newtonIter d Pa a₀ (N + 1) = newtonUpdate d (2 ^ N) Pa (newtonIter d Pa a₀ N) := rfl

/-- Appendix `\label{app:newton-proof}`: by induction on `N`, when `a 0 ≠ 0`, every monomial of
total degree `< 2 ^ N` in $1 - P_a P_{b,N}$ has coefficient `0`. -/
theorem newtonIter_spec {d : ℕ} {a : MultiSeq d} (ha : a 0 ≠ 0) (N : ℕ) :
    ∀ x : Fin d →₀ ℕ, x.degree < 2 ^ N →
      MvPowerSeries.coeff x
        (1 - toMvPowerSeriesEquiv d a *
          (newtonIter d (toMvPowerSeriesEquiv d a) (a 0) N : MvPowerSeries (Fin d) ℝ)) = 0 := by
  induction N with
  | zero =>
    intro x hx
    rw [pow_zero] at hx
    have hx0 : x = 0 := (Finsupp.degree_eq_zero_iff x).mp (by omega)
    subst hx0
    rw [newtonIter_zero, map_sub, MvPowerSeries.coeff_one, ite_eq_left rfl,
      MvPolynomial.coe_C, MvPowerSeries.coeff_mul_C,
      show (0 : Fin d →₀ ℕ) = piEquivFinsupp d 0 from (piEquivFinsupp d).map_zero.symm,
      toMvPowerSeriesEquiv_apply_coeff, mul_inv_cancel₀ ha, sub_self]
  | succ N ih =>
    intro x hx
    have hx' : x.degree < 2 * 2 ^ N := by simpa [Nat.pow_succ'] using hx
    exact newton_step_spec d (2 ^ N) (toMvPowerSeriesEquiv d a)
      (newtonIter d (toMvPowerSeriesEquiv d a) (a 0) N : MvPowerSeries (Fin d) ℝ) ih x hx'

/-- Polynomial-ideal form of `\label{app:newton-proof}` for the $N$-step iterate: for any
truncation level `M`, `(1 - P_a * P_{b,N}).truncTotal M ∈ (idealOfVars (Fin d) ℝ) ^ (2 ^ N)`. -/
theorem newtonIter_error_mem_ideal_pow {d : ℕ} {a : MultiSeq d} (ha : a 0 ≠ 0) (N M : ℕ) :
    MvPowerSeries.truncTotal M
        (1 - toMvPowerSeriesEquiv d a *
          (newtonIter d (toMvPowerSeriesEquiv d a) (a 0) N : MvPowerSeries (Fin d) ℝ)) ∈
      MvPolynomial.idealOfVars (Fin d) ℝ ^ (2 ^ N) := by
  rw [MvPolynomial.mem_pow_idealOfVars_iff']
  intro x hx
  rw [MvPowerSeries.coeff_truncTotal_eq_ite]
  split_ifs
  · exact newtonIter_spec ha N x hx
  · rfl

/-- Combined $N$-step Newton coefficient theorem (`\label{app:newton-proof}` +
`\label{rem:newton-meaning}`): when `a 0 ≠ 0`, `newtonIter` at step `N` agrees with `convInv a`
at all multi-indices `k` with `l1Norm k < 2 ^ N`. -/
theorem coeff_newtonIter_eq_convInv {d : ℕ} {a : MultiSeq d} (ha : a 0 ≠ 0) (N : ℕ)
    (k : Fin d → ℕ) (hk : l1Norm k < 2 ^ N) :
    (newtonIter d (toMvPowerSeriesEquiv d a) (a 0) N).coeff (piEquivFinsupp d k) =
      convInv a k := by
  rw [← MvPolynomial.coeff_coe (R := ℝ)]
  exact coeff_newtonUpdate_eq_invOfUnit ha _ (newtonIter_spec ha N) k hk

end NewtonInversion

end Papers.arxiv_2606_31455
