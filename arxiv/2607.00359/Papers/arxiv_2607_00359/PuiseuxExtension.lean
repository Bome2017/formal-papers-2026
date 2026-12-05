module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichuan Cao, Ruyong Feng, Yunfei Li, and
   Ruichen Qiu, "The Equivalence Problem for Generalized Airy Operators", arXiv:2607.00359 (v1),
   https://arxiv.org/abs/2607.00359. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.RatFunc.Derivative
public import PaperLib.NumberTheory.FunctionField.LaurentInf
public import TauCeti.RingTheory.LaurentSeries.Puiseux.AlgClosure
public import TauCeti.RingTheory.LaurentSeries.Puiseux.Derivative

import TauCeti.RingTheory.Derivation.Localization

/-!
# Puiseux Series Embedding at Infinity and Formal Exponential Differential Extension

This module formalizes the Puiseux series expansion at infinity $x = \infty$ ($t = 1 / x$),
the coordinate derivation $\delta = \frac{d}{dx} = -t^2 \frac{d}{dt}$, and a formal exponential
differential field extension of the Puiseux series field over an algebraically closed field $k$ of
characteristic zero, supporting the formal solution theory of generalized Airy operators in
`arXiv:2607.00359v1`.

## Main declarations

- `toPuiseuxInf`, `toPuiseuxInf_def`, `toPuiseuxInf_injective`,
  `toPuiseuxInf_X`, `toPuiseuxInf_inv_X`, `toPuiseuxInf_C`,
  `addVal_toPuiseuxInf_poly`: canonical $k$-algebra embedding
  $k(x) \hookrightarrow \bigcup_{r \ge 1} k((t^{1/r}))$ at $x = \infty$ ($t = 1 / x$) and its
  $t$-adic valuation on polynomials.
- `Papers.arxiv_2607_00359.dxDerivation`, `Papers.arxiv_2607_00359.dxDerivation_def`,
  `dxDerivation_single`, `dxDerivation_toPuiseuxInf`,
  `Papers.arxiv_2607_00359.dxDerivation_eq_zero_iff`,
  `Papers.arxiv_2607_00359.addVal_add_one_le_addVal_dxDerivation`,
  `Papers.arxiv_2607_00359.addVal_dxDerivation_eq_add_one`,
  `Papers.arxiv_2607_00359.continuous_dxDerivation`,
  `Papers.arxiv_2607_00359.dxDerivation_mem_range_levelEmbedding`,
  `Papers.arxiv_2607_00359.addVal_eq_neg_div_of_aeval_add_eq_zero`: coordinate derivation
  $\delta = -t^2 \frac{d}{dt}$ on Puiseux series, compatibility with `RatFunc.deriv`, constant
  field characterization, valuation shift laws, continuity, level invariance, and root valuation
  formula for $P(\eta) + Q(x) = 0$.
- `Papers.arxiv_2607_00359.ExpDiffExt`, `Papers.arxiv_2607_00359.ExpDiffExt.derivation`,
  `Papers.arxiv_2607_00359.ExpDiffExt.derivation_algebraMap_puiseux`,
  `Papers.arxiv_2607_00359.ExpDiffExt.derivation_eq_zero_iff`,
  `Papers.arxiv_2607_00359.ExpDiffExt.expInt`, `Papers.arxiv_2607_00359.ExpDiffExt.expInt_ne_zero`,
  `Papers.arxiv_2607_00359.ExpDiffExt.derivation_expInt`,
  `Papers.arxiv_2607_00359.ExpDiffExt.logDeriv_expInt_mul`,
  `Papers.arxiv_2607_00359.ExpDiffExt.ofRatFunc`,
  `Papers.arxiv_2607_00359.ExpDiffExt.ofRatFunc_def`,
  `Papers.arxiv_2607_00359.ExpDiffExt.ofRatFunc_eq_algebraMap_toPuiseuxInf`,
  `Papers.arxiv_2607_00359.ExpDiffExt.ofRatFunc_injective`,
  `Papers.arxiv_2607_00359.ExpDiffExt.derivation_ofRatFunc`,
  `Papers.arxiv_2607_00359.ExpDiffExt.ordT`,
  `Papers.arxiv_2607_00359.ExpDiffExt.ordT_algebraMap_puiseux`,
  `Papers.arxiv_2607_00359.ExpDiffExt.ordT_ofRatFunc_poly`: formal exponential differential field
  extension of `TauCeti.puiseuxField k` with constant field $k$, formal exponentials
  $\exp(\int \eta\,dx)$, and Gauss $t$-adic valuation extending `TauCeti.puiseuxField.addVal k`.

## Source correspondence

In `equivalenceofAiryoperators.tex` (`arXiv:2607.00359v1`):

- Section 2 (lines 150--181): `Papers.arxiv_2607_00359.toPuiseuxInf`,
  `Papers.arxiv_2607_00359.addVal_toPuiseuxInf_poly`,
  `Papers.arxiv_2607_00359.dxDerivation`, `Papers.arxiv_2607_00359.dxDerivation_single`,
  `Papers.arxiv_2607_00359.dxDerivation_toPuiseuxInf`,
  `Papers.arxiv_2607_00359.addVal_eq_neg_div_of_aeval_add_eq_zero`,
  `Papers.arxiv_2607_00359.ExpDiffExt`, `Papers.arxiv_2607_00359.ExpDiffExt.derivation`,
  `Papers.arxiv_2607_00359.ExpDiffExt.derivation_eq_zero_iff`,
  `Papers.arxiv_2607_00359.ExpDiffExt.ofRatFunc`, `Papers.arxiv_2607_00359.ExpDiffExt.ordT`.
- Section 2 (lines 263--267): `Papers.arxiv_2607_00359.ExpDiffExt.expInt`,
  `Papers.arxiv_2607_00359.ExpDiffExt.expInt_ne_zero`,
  `Papers.arxiv_2607_00359.ExpDiffExt.derivation_expInt`,
  `Papers.arxiv_2607_00359.ExpDiffExt.logDeriv_expInt_mul`.
-/

public section

open scoped Polynomial LaurentSeries

/-! ### Embedding of `RatFunc k` into `TauCeti.puiseuxField k` at infinity -/

namespace Papers.arxiv_2607_00359

open RatFunc TauCeti.puiseuxField

section Embedding

variable (k : Type*) [Field k]

/-- The canonical $k$-algebra embedding $k(x) \hookrightarrow \bigcup_{r \ge 1} k((t^{1/r}))$ at
$x = \infty$, sending the uniformizer $t = x^{-1}$ (`RatFunc.X⁻¹`) to `single k 1 1` and $x$
(`RatFunc.X`) to `single k (-1) 1`. -/
noncomputable def toPuiseuxInf : RatFunc k →ₐ[k] TauCeti.puiseuxField k :=
  (TauCeti.puiseuxField.levelEmbedding k 1).comp (RatFunc.toLaurentInf k)

end Embedding

section EmbeddingAPI

variable {k : Type*} [Field k]

/-- Definitional characterization of `toPuiseuxInf`. -/
theorem toPuiseuxInf_def :
    toPuiseuxInf k = (TauCeti.puiseuxField.levelEmbedding k 1).comp (RatFunc.toLaurentInf k) := by
  rfl

/-- The embedding `toPuiseuxInf k` is injective. -/
theorem toPuiseuxInf_injective : Function.Injective (toPuiseuxInf k) :=
  (toPuiseuxInf k).toRingHom.injective

/-- Under `toPuiseuxInf`, the indeterminate $x$ (`RatFunc.X`) maps to $t^{-1}$
(`TauCeti.puiseuxField.single k (-1) 1`). -/
@[simp, grind =]
theorem toPuiseuxInf_X :
    toPuiseuxInf k (RatFunc.X : RatFunc k) = TauCeti.puiseuxField.single k (-1) 1 := by
  rw [toPuiseuxInf_def, AlgHom.comp_apply, toLaurentInf_X]
  apply Subtype.ext
  rw [TauCeti.puiseuxField.coe_levelEmbedding, LaurentSeries.ramifiedEmbedding_single,
    TauCeti.puiseuxField.coe_single]
  norm_num

/-- Under `toPuiseuxInf`, the uniformizer $t = x^{-1}$ (`RatFunc.X⁻¹`) maps to $t$
(`TauCeti.puiseuxField.single k 1 1`). -/
@[grind =]
theorem toPuiseuxInf_inv_X :
    toPuiseuxInf k (RatFunc.X : RatFunc k)⁻¹ = TauCeti.puiseuxField.single k 1 1 := by
  simp

/-- Constants `RatFunc.C c` map to `algebraMap k (TauCeti.puiseuxField k) c` under
`toPuiseuxInf`. -/
@[simp, grind =]
theorem toPuiseuxInf_C (c : k) :
    toPuiseuxInf k (RatFunc.C c) = algebraMap k (TauCeti.puiseuxField k) c := by
  rw [← RatFunc.algebraMap_eq_C, AlgHom.commutes]

/-- A polynomial $Q \in k[X]$ of degree $m \in \mathbb{N}$ has $t$-adic valuation $-m$ under
`toPuiseuxInf`. -/
theorem addVal_toPuiseuxInf_poly {Q : k[X]} {m : ℕ} (hQ : Q.degree = (m : WithBot ℕ)) :
    TauCeti.puiseuxField.addVal k (toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q)) = -(m : ℚ) := by
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    simp at hQ
  have hdeg : Q.natDegree = m := Polynomial.natDegree_eq_of_degree_eq_some hQ
  set f : LaurentSeries k := toLaurentInf k (algebraMap k[X] (RatFunc k) Q)
  have hf0 : f ≠ 0 :=
    (map_ne_zero_iff _ (toLaurentInf_injective k)).mpr (RatFunc.algebraMap_ne_zero hQ0)
  rw [toPuiseuxInf_def, AlgHom.comp_apply, TauCeti.puiseuxField.addVal_levelEmbedding,
    ← HahnSeries.order_eq_orderTop_of_ne_zero hf0, WithTop.map_coe,
    show f.order = -(Q.natDegree : ℤ) from order_toLaurentInf_poly k Q, hdeg]
  norm_num

end EmbeddingAPI

/-! ### Coordinate derivation $\delta = \frac{d}{dx} = -t^2 \frac{d}{dt}$ on Puiseux series -/

section DxDerivationDef

variable (k : Type*) [Field k] [CharZero k]

/-- The coordinate derivation $\delta = \frac{d}{dx} = -t^2 \frac{d}{dt}$ on
`TauCeti.puiseuxField k`, extending the formal derivative on $k(x)$ along $t = 1 / x$. -/
noncomputable def dxDerivation :
    Derivation k (TauCeti.puiseuxField k) (TauCeti.puiseuxField k) :=
  -(TauCeti.puiseuxField.single k 2 1) • TauCeti.puiseuxField.derivation k

end DxDerivationDef

section DxDerivationAPI

variable {k : Type*} [Field k] [CharZero k]

/-- Definitional characterization of `Papers.arxiv_2607_00359.dxDerivation`. -/
theorem dxDerivation_def :
    dxDerivation k = -(single k 2 1) • derivation k := by
  rfl

/-- Power rule for $\delta = -t^2 \frac{d}{dt}$: $\delta(a t^q) = -q a t^{q + 1}$. -/
@[simp, grind =]
theorem dxDerivation_single (q : ℚ) (a : k) :
    dxDerivation k (single k q a) = single k (q + 1) ((-q) • a) := by
  rw [dxDerivation_def, _root_.smul_apply, smul_eq_mul, derivation_single]
  apply Subtype.ext
  rw [MulMemClass.coe_mul, NegMemClass.coe_neg, coe_single, coe_single, coe_single,
    ← HahnSeries.single_neg, HahnSeries.single_mul_single, neg_smul, neg_one_mul]
  congr 2
  ring

private theorem dxDerivation_toPuiseuxInf_poly (p : k[X]) :
    dxDerivation k (toPuiseuxInf k (algebraMap k[X] (RatFunc k) p)) =
      toPuiseuxInf k (algebraMap k[X] (RatFunc k) p.derivative) := by
  induction p using Polynomial.induction_on with
  | C c =>
    rw [RatFunc.algebraMap_C, toPuiseuxInf_C, Derivation.map_algebraMap,
      Polynomial.derivative_C, map_zero, map_zero]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq, Polynomial.derivative_add, map_add, map_add]
  | monomial n c ih =>
    set q : k[X] := Polynomial.C c * Polynomial.X ^ n
    have hX : dxDerivation k (toPuiseuxInf k (algebraMap k[X] (RatFunc k) Polynomial.X)) =
        1 := by
      rw [RatFunc.algebraMap_X, toPuiseuxInf_X, dxDerivation_single]
      apply Subtype.ext
      norm_num [coe_single]
    rw [show Polynomial.C c * Polynomial.X ^ (n + 1) = q * Polynomial.X by simp [q, pow_succ,
      mul_assoc], map_mul, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih, hX, mul_one]
    conv_rhs => rw [Polynomial.derivative_mul, Polynomial.derivative_X, mul_one]
    simp only [map_add, map_mul]
    ring

/-- The derivation $\delta = -t^2 \frac{d}{dt}$ on `TauCeti.puiseuxField k` commutes with the
embedding `toPuiseuxInf` and `RatFunc.deriv` on $k(x)$. -/
@[simp, grind =]
theorem dxDerivation_toPuiseuxInf (f : RatFunc k) :
    dxDerivation k (toPuiseuxInf k f) = toPuiseuxInf k (RatFunc.deriv f) := by
  conv_lhs => rw [← f.num_div_denom]
  rw [map_div₀, (dxDerivation k).leibniz_div, dxDerivation_toPuiseuxInf_poly,
    dxDerivation_toPuiseuxInf_poly, RatFunc.deriv_def, map_div₀]
  simp only [smul_eq_mul, map_sub, map_mul, map_pow, div_eq_mul_inv, inv_pow]
  ring

/-- In characteristic zero, the kernel of `dxDerivation k` is the field of constants $k$. -/
theorem dxDerivation_eq_zero_iff {ξ : TauCeti.puiseuxField k} :
    dxDerivation k ξ = 0 ↔ ξ ∈ Set.range (algebraMap k (TauCeti.puiseuxField k)) := by
  have hs : -(single k 2 (1 : k)) ≠ 0 :=
    neg_ne_zero.mpr (mt single_eq_zero_iff.mp one_ne_zero)
  rw [dxDerivation_def, _root_.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hs,
    derivation_eq_zero_iff, Set.mem_range]

/-- Applying $\delta = -t^2 \frac{d}{dt}$ increases the $t$-adic valuation by at least $1$:
$\mathrm{ord}_t(\xi) + 1 \le \mathrm{ord}_t(\delta(\xi))$. -/
theorem addVal_add_one_le_addVal_dxDerivation (ξ : TauCeti.puiseuxField k) :
    addVal k ξ + 1 ≤ addVal k (dxDerivation k ξ) := by
  rw [dxDerivation_def, _root_.smul_apply, smul_eq_mul, AddValuation.map_mul,
    AddValuation.map_neg, addVal_single 2 one_ne_zero]
  calc
    addVal k ξ + 1 ≤ (addVal k (derivation k ξ) + 1) + 1 :=
      add_le_add_left (addVal_le_addVal_derivation_add_one ξ) 1
    _ = addVal k (derivation k ξ) + (1 + 1) := add_assoc _ _ _
    _ = (2 : WithTop ℚ) + addVal k (derivation k ξ) := by
      rw [add_comm]
      norm_num

/-- For any nonzero Puiseux series $\xi$ with $\mathrm{ord}_t(\xi) \ne 0$,
$\mathrm{ord}_t(\delta(\xi)) = \mathrm{ord}_t(\xi) + 1$. -/
theorem addVal_dxDerivation_eq_add_one {ξ : TauCeti.puiseuxField k} (hξ : ξ ≠ 0)
    (h0 : addVal k ξ ≠ 0) :
    addVal k (dxDerivation k ξ) = addVal k ξ + 1 := by
  refine le_antisymm ?_ (addVal_add_one_le_addVal_dxDerivation ξ)
  have hx : (ξ : HahnSeries ℚ k) ≠ 0 := by simpa using hξ
  set q : ℚ := (ξ : HahnSeries ℚ k).order
  have hord : addVal k ξ = (q : WithTop ℚ) := by
    rw [addVal_apply, ← HahnSeries.order_eq_orderTop_of_ne_zero hx]
  have hq0 : q ≠ 0 := by
    intro hq
    apply h0
    rw [hord, hq, WithTop.coe_zero]
  have hc : (ξ : HahnSeries ℚ k).coeff q ≠ 0 := by
    rw [← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.mpr hx
  have hdc : (derivation k ξ : HahnSeries ℚ k).coeff (q - 1) ≠ 0 := by
    rw [coe_derivation, TauCeti.coeff_ratHahnSeriesDerivation_sub_one]
    exact smul_ne_zero hq0 hc
  have hle : addVal k (derivation k ξ) ≤ ((q - 1 : ℚ) : WithTop ℚ) := by
    rw [addVal_apply]
    exact HahnSeries.orderTop_le_of_coeff_ne_zero hdc
  rw [dxDerivation_def, _root_.smul_apply, smul_eq_mul, AddValuation.map_mul,
    AddValuation.map_neg, addVal_single 2 one_ne_zero, hord]
  calc
    (2 : WithTop ℚ) + addVal k (derivation k ξ) ≤ (2 : WithTop ℚ) + ((q - 1 : ℚ) : WithTop ℚ) :=
      add_le_add_right hle _
    _ = (q : WithTop ℚ) + 1 := by
      rw [← WithTop.coe_ofNat, ← WithTop.coe_add, ← WithTop.coe_one, ← WithTop.coe_add]
      congr 1
      ring

/-- The derivation `dxDerivation k` is continuous for the valuation topology on
`TauCeti.puiseuxField k`. -/
theorem continuous_dxDerivation : Continuous (dxDerivation k) := by
  have hfun : (dxDerivation k : TauCeti.puiseuxField k → TauCeti.puiseuxField k) =
      fun ξ ↦ -(single k 2 1) * derivation k ξ := by
    ext ξ
    rw [dxDerivation_def, _root_.smul_apply, smul_eq_mul]
  rw [hfun]
  exact continuous_const.mul continuous_derivation

/-- Every ramified level $k((t^{1/n}))$ is preserved by `dxDerivation k`. -/
theorem dxDerivation_mem_range_levelEmbedding {n : ℕ+} {ξ : TauCeti.puiseuxField k}
    (hξ : ξ ∈ (levelEmbedding k n).range) :
    dxDerivation k ξ ∈ (levelEmbedding k n).range := by
  rw [dxDerivation_def, _root_.smul_apply, smul_eq_mul]
  have ht2 : single k 2 (1 : k) ∈ (levelEmbedding k n).range := by
    have hsq : single k 2 (1 : k) = single k 1 (1 : k) ^ 2 := by
      rw [single_pow]
      norm_num
    rw [hsq, ← levelEmbedding_single_self n]
    exact (levelEmbedding k n).range.pow_mem ⟨HahnSeries.single (n : ℤ) 1, rfl⟩ 2
  exact mul_mem (neg_mem ht2) (derivation_mem_range_levelEmbedding hξ)

end DxDerivationAPI

section RootValuation

variable {k : Type*} [Field k]

private theorem zero_le_addVal_algebraMap (c : k) :
    (0 : WithTop ℚ) ≤ addVal k (algebraMap k (TauCeti.puiseuxField k) c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hsingle : algebraMap k (TauCeti.puiseuxField k) c = single k 0 c := by
      have h1 : single k 0 (1 : k) = 1 := by
        apply Subtype.ext
        simp [coe_single]
      rw [← mul_one (algebraMap k (TauCeti.puiseuxField k) c), ← h1, algebraMap_mul_single, mul_one]
    rw [hsingle, addVal_single 0 hc, WithTop.coe_zero]

/-- If $P \in k[X]$ is monic of positive degree $n$, $Q \in k[X]$ has positive degree $m$, and
$\eta \in \bigcup_{r \ge 1} k((t^{1/r}))$ satisfies $P(\eta) + Q(x) = 0$ at $x = 1 / t$, then
$\mathrm{ord}_t(\eta) = -m / n$. -/
theorem addVal_eq_neg_div_of_aeval_add_eq_zero {P Q : k[X]} {n m : ℕ}
    (hP : P.Monic) (hPn : P.degree = (n : WithBot ℕ)) (hQm : Q.degree = (m : WithBot ℕ))
    (hn : n ≠ 0) (hm : m ≠ 0) {η : TauCeti.puiseuxField k}
    (hη : Polynomial.aeval η P + toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q) = 0) :
    addVal k η = -(m : ℚ) / (n : ℚ) := by
  have hPdeg : P.natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some hPn
  have haeval_eq :
      Polynomial.aeval η P = -toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q) :=
    eq_neg_of_add_eq_zero_left hη
  have hvalP : addVal k (Polynomial.aeval η P) = (-(m : ℚ) : WithTop ℚ) := by
    rw [haeval_eq, AddValuation.map_neg, addVal_toPuiseuxInf_poly hQm]
  have hm_neg : (-(m : ℚ) : WithTop ℚ) < (0 : WithTop ℚ) := by
    exact_mod_cast neg_lt_zero.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))
  have hη_neg : addVal k η < (0 : WithTop ℚ) := by
    by_contra! hnonneg
    have hge : (0 : WithTop ℚ) ≤ addVal k (Polynomial.aeval η P) := by
      rw [Polynomial.aeval_eq_sum_range, hPdeg]
      refine AddValuation.map_le_sum (addVal k) fun i _ ↦ ?_
      rw [Algebra.smul_def, AddValuation.map_mul, AddValuation.map_pow]
      exact add_nonneg (zero_le_addVal_algebraMap (P.coeff i)) (nsmul_nonneg hnonneg i)
    exact not_lt_of_ge (hvalP ▸ hge) hm_neg
  obtain ⟨r, hr'⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hη_neg)
  have hr : addVal k η = (r : WithTop ℚ) := hr'.symm
  have hr_neg : r < 0 := by
    rw [hr, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hη_neg
    exact hη_neg
  have hsplit :
      Polynomial.aeval η P =
        η ^ n +
          ∑ i ∈ Finset.range n, algebraMap k (TauCeti.puiseuxField k) (P.coeff i) * η ^ i := by
    rw [Polynomial.aeval_eq_sum_range, hPdeg, Finset.sum_range_succ, ← hPdeg,
      Polynomial.coeff_natDegree, hP.leadingCoeff, one_smul, add_comm]
    simp_rw [Algebra.smul_def]
  have hlead : addVal k (η ^ n) = (((n : ℚ) * r : ℚ) : WithTop ℚ) := by
    rw [AddValuation.map_pow, hr, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have hrest :
      addVal k (η ^ n) <
        addVal k
          (∑ i ∈ Finset.range n, algebraMap k (TauCeti.puiseuxField k) (P.coeff i) * η ^ i) := by
    rw [hlead]
    refine AddValuation.map_lt_sum (addVal k) WithTop.coe_ne_top fun i hi ↦ ?_
    have hi_lt : (i : ℚ) < (n : ℚ) := Nat.cast_lt.mpr (Finset.mem_range.mp hi)
    have hmul_lt : (n : ℚ) * r < (i : ℚ) * r := mul_lt_mul_of_neg_right hi_lt hr_neg
    rw [AddValuation.map_mul, AddValuation.map_pow, hr, ← WithTop.coe_nsmul, nsmul_eq_mul]
    calc
      (((n : ℚ) * r : ℚ) : WithTop ℚ) < (((i : ℚ) * r : ℚ) : WithTop ℚ) :=
        WithTop.coe_lt_coe.mpr hmul_lt
      _ = 0 + (((i : ℚ) * r : ℚ) : WithTop ℚ) := (zero_add _).symm
      _ ≤ addVal k (algebraMap k (TauCeti.puiseuxField k) (P.coeff i)) +
            (((i : ℚ) * r : ℚ) : WithTop ℚ) :=
        add_le_add_left (zero_le_addVal_algebraMap _) _
  have htot : (((n : ℚ) * r : ℚ) : WithTop ℚ) = (-(m : ℚ) : WithTop ℚ) := by
    rw [← hlead, ← AddValuation.map_add_eq_of_lt_left (addVal k) hrest, ← hsplit, hvalP]
  have hnr : (n : ℚ) * r = -(m : ℚ) := WithTop.coe_inj.mp htot
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hr_eq : r = -(m : ℚ) / (n : ℚ) := eq_div_of_mul_eq hn_ne (by linarith)
  rw [hr, hr_eq]

end RootValuation

/-! ### Formal exponential differential field extension `ExpDiffExt` -/

section ExpDiffExtLogDeriv

universe u

variable (k : Type u) [Field k] [CharZero k]

private theorem isLogDeriv_zero :
    ∃ u : (TauCeti.puiseuxField k)ˣ,
      dxDerivation k (u : TauCeti.puiseuxField k) / (u : TauCeti.puiseuxField k) = 0 :=
  ⟨1, by simp⟩

private theorem isLogDeriv_add {x y : TauCeti.puiseuxField k}
    (hx : ∃ u : (TauCeti.puiseuxField k)ˣ, dxDerivation k u / u = x)
    (hy : ∃ u : (TauCeti.puiseuxField k)ˣ, dxDerivation k u / u = y) :
    ∃ u : (TauCeti.puiseuxField k)ˣ, dxDerivation k u / u = x + y := by
  obtain ⟨u₁, rfl⟩ := hx
  obtain ⟨u₂, rfl⟩ := hy
  refine ⟨u₁ * u₂, ?_⟩
  have h1 : (u₁ : TauCeti.puiseuxField k) ≠ 0 := u₁.ne_zero
  have h2 : (u₂ : TauCeti.puiseuxField k) ≠ 0 := u₂.ne_zero
  rw [Units.val_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

private theorem isLogDeriv_neg {x : TauCeti.puiseuxField k}
    (hx : ∃ u : (TauCeti.puiseuxField k)ˣ, dxDerivation k u / u = x) :
    ∃ u : (TauCeti.puiseuxField k)ˣ, dxDerivation k u / u = -x := by
  obtain ⟨u, rfl⟩ := hx
  refine ⟨u⁻¹, ?_⟩
  have h1 : (u : TauCeti.puiseuxField k) ≠ 0 := u.ne_zero
  rw [Units.val_inv_eq_inv_val, (dxDerivation k).leibniz_inv, smul_eq_mul]
  field_simp

private theorem isLogDeriv_nsmul (m : ℕ) {x : TauCeti.puiseuxField k}
    (hx : ∃ u : (TauCeti.puiseuxField k)ˣ, dxDerivation k u / u = x) :
    ∃ u : (TauCeti.puiseuxField k)ˣ, dxDerivation k u / u = m • x := by
  induction m with
  | zero => simpa using isLogDeriv_zero k
  | succ m ih =>
    rw [succ_nsmul]
    exact isLogDeriv_add k ih hx

private theorem isLogDeriv_zsmul (z : ℤ) {x : TauCeti.puiseuxField k}
    (hx : ∃ u : (TauCeti.puiseuxField k)ˣ, dxDerivation k u / u = x) :
    ∃ u : (TauCeti.puiseuxField k)ˣ, dxDerivation k u / u = z • x := by
  cases z with
  | ofNat m => simpa using isLogDeriv_nsmul k m hx
  | negSucc m =>
    rw [negSucc_zsmul]
    exact isLogDeriv_neg k (isLogDeriv_nsmul k (m + 1) hx)

private theorem dxDerivation_pow_div_pow (v : TauCeti.puiseuxField k) (hv : v ≠ 0) (n : ℕ) :
    dxDerivation k (v ^ n) / v ^ n = (n : TauCeti.puiseuxField k) * (dxDerivation k v / v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hvn : v ^ n ≠ 0 := pow_ne_zero n hv
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      show (v ^ n * dxDerivation k v + v * dxDerivation k (v ^ n)) / (v ^ n * v) =
        dxDerivation k (v ^ n) / v ^ n + dxDerivation k v / v by field_simp; ring,
      ih, Nat.cast_succ]
    ring

end ExpDiffExtLogDeriv

section ExpDiffExtPrivate

universe u

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

private theorem isLogDeriv_inv_natCast_smul {n : ℕ} (hn : n ≠ 0) {x : TauCeti.puiseuxField k}
    (hx : ∃ u : (TauCeti.puiseuxField k)ˣ, dxDerivation k u / u = x) :
    ∃ u : (TauCeti.puiseuxField k)ˣ, dxDerivation k u / u = (n : ℚ)⁻¹ • x := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (u : TauCeti.puiseuxField k)
    (Nat.pos_of_ne_zero hn)
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [zero_pow hn] at hv
    exact u.ne_zero hv.symm
  refine ⟨Units.mk0 v hv0, ?_⟩
  have hnK : (n : TauCeti.puiseuxField k) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [Units.val_mk0, ← hv, dxDerivation_pow_div_pow k v hv0 n, Algebra.smul_def, map_inv₀,
    map_natCast, inv_mul_cancel_left₀ hnK]

private noncomputable def logDerivSubmodule : Submodule ℚ (TauCeti.puiseuxField k) where
  carrier := {x | ∃ u : (TauCeti.puiseuxField k)ˣ, dxDerivation k u / u = x}
  zero_mem' := isLogDeriv_zero k
  add_mem' hx hy := isLogDeriv_add k hx hy
  smul_mem' q x hx := by
    have hq : q • x = q.num • ((q.den : ℚ)⁻¹ • x) := by
      rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, ← div_eq_mul_inv, Rat.num_div_den]
    rw [hq]
    exact isLogDeriv_zsmul k q.num (isLogDeriv_inv_natCast_smul k q.den_nz hx)

private def ExpGrade : Type u :=
  TauCeti.puiseuxField k ⧸ logDerivSubmodule k

private noncomputable instance : AddCommGroup (ExpGrade k) :=
  inferInstanceAs (AddCommGroup (TauCeti.puiseuxField k ⧸ logDerivSubmodule k))

private noncomputable instance : Module ℚ (ExpGrade k) :=
  inferInstanceAs (Module ℚ (TauCeti.puiseuxField k ⧸ logDerivSubmodule k))

private noncomputable def expGradeMk : TauCeti.puiseuxField k →ₗ[ℚ] ExpGrade k :=
  (logDerivSubmodule k).mkQ

private theorem expGradeMk_surjective : Function.Surjective (expGradeMk k) :=
  Submodule.mkQ_surjective (logDerivSubmodule k)

private theorem expGradeMk_eq_zero_iff {x : TauCeti.puiseuxField k} :
    expGradeMk k x = 0 ↔ x ∈ logDerivSubmodule k :=
  Submodule.Quotient.mk_eq_zero (logDerivSubmodule k)

private def ExpIdx : Type u :=
  Module.Basis.ofVectorSpaceIndex ℚ (ExpGrade k)

private noncomputable instance : LinearOrder (ExpIdx k) :=
  let _ : DecidableRel (@WellOrderingRel (ExpIdx k)) := Classical.decRel _
  linearOrderOfSTO (@WellOrderingRel (ExpIdx k))

private noncomputable def expBasis : Module.Basis (ExpIdx k) ℚ (ExpGrade k) :=
  Module.Basis.ofVectorSpace ℚ (ExpGrade k)

private noncomputable def expGradeToLex : ExpGrade k ≃+ Lex (ExpIdx k →₀ ℚ) where
  toEquiv := (expBasis k).repr.toEquiv.trans toLex
  map_add' x y := by simp

private noncomputable instance : LinearOrder (ExpGrade k) :=
  LinearOrder.lift' (expGradeToLex k) (expGradeToLex k).injective

private theorem expGrade_le_iff {α β : ExpGrade k} :
    α ≤ β ↔ expGradeToLex k α ≤ expGradeToLex k β :=
  Iff.rfl

private noncomputable instance : IsOrderedCancelAddMonoid (ExpGrade k) where
  add_le_add_left α β h γ := by
    rw [expGrade_le_iff] at h ⊢
    rw [map_add, map_add]
    exact add_le_add h le_rfl
  le_of_add_le_add_left α β γ h := by
    rw [expGrade_le_iff]
    rw [expGrade_le_iff, map_add, map_add] at h
    exact le_of_add_le_add_left h

private noncomputable def expSec : ExpGrade k →ₗ[ℚ] TauCeti.puiseuxField k :=
  (expBasis k).constr ℚ fun i ↦ Function.surjInv (expGradeMk_surjective k) (expBasis k i)

private theorem expGradeMk_expSec (γ : ExpGrade k) :
    expGradeMk k (expSec k γ) = γ := by
  have hcomp : (expGradeMk k).comp (expSec k) = LinearMap.id := by
    refine (expBasis k).ext fun i ↦ ?_
    simp [expSec, Function.surjInv_eq (expGradeMk_surjective k)]
  exact DFunLike.congr_fun hcomp γ

private abbrev expGroupRing : Type u :=
  AddMonoidAlgebra (TauCeti.puiseuxField k) (ExpGrade k)

private noncomputable def derivationAFun (a : expGroupRing k) : expGroupRing k :=
  a.coeff.sum fun γ c ↦ AddMonoidAlgebra.single γ (dxDerivation k c + c * expSec k γ)

private theorem derivationAFun_zero : derivationAFun k 0 = 0 := by
  simp [derivationAFun]

private theorem derivationAFun_single (γ : ExpGrade k) (c : TauCeti.puiseuxField k) :
    derivationAFun k (AddMonoidAlgebra.single γ c) =
      AddMonoidAlgebra.single γ (dxDerivation k c + c * expSec k γ) := by
  simp [derivationAFun]

private theorem derivationAFun_add (a b : expGroupRing k) :
    derivationAFun k (a + b) = derivationAFun k a + derivationAFun k b := by
  rw [derivationAFun, AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
  · rfl
  · intro γ
    simp
  · intro γ c₁ c₂
    rw [map_add, add_mul, add_add_add_comm, AddMonoidAlgebra.single_add]

private theorem derivationAFun_smul (r : k) (a : expGroupRing k) :
    derivationAFun k (r • a) = r • derivationAFun k a := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp [derivationAFun_zero]
  | add x y hx hy => rw [smul_add, derivationAFun_add, hx, hy, derivationAFun_add, smul_add]
  | single γ c =>
    rw [AddMonoidAlgebra.smul_single, derivationAFun_single, derivationAFun_single,
      AddMonoidAlgebra.smul_single, Derivation.map_smul, Algebra.smul_def, Algebra.smul_def,
      Algebra.smul_def]
    congr 1
    ring

private theorem derivationAFun_one : derivationAFun k 1 = 0 := by
  change derivationAFun k (AddMonoidAlgebra.single 0 1) = 0
  rw [derivationAFun_single, Derivation.map_one_eq_zero, map_zero, mul_zero, add_zero,
    AddMonoidAlgebra.single_zero]

private theorem derivationAFun_leibniz (a b : expGroupRing k) :
    derivationAFun k (a * b) = a * derivationAFun k b + b * derivationAFun k a := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp [derivationAFun_zero]
  | add x y hx hy =>
    rw [add_mul, derivationAFun_add, hx, hy, derivationAFun_add, add_mul, mul_add]
    abel
  | single α x =>
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => simp [derivationAFun_zero]
    | add u v hu hv =>
      rw [mul_add, derivationAFun_add, hu, hv, derivationAFun_add, mul_add, add_mul]
      abel
    | single β y =>
      rw [AddMonoidAlgebra.single_mul_single, derivationAFun_single, derivationAFun_single,
        derivationAFun_single, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single, add_comm β α, ← AddMonoidAlgebra.single_add,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add]
      congr 1
      ring

private noncomputable def derivationA : Derivation k (expGroupRing k) (expGroupRing k) where
  toFun := derivationAFun k
  map_add' := derivationAFun_add k
  map_smul' := derivationAFun_smul k
  map_one_eq_zero' := derivationAFun_one k
  leibniz' a b := by
    rw [smul_eq_mul, smul_eq_mul]
    exact derivationAFun_leibniz k a b

private theorem coeff_derivationA (a : expGroupRing k) (γ : ExpGrade k) :
    (derivationA k a).coeff γ = dxDerivation k (a.coeff γ) + a.coeff γ * expSec k γ := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, map_add]
    ring
  | single α c =>
    change (derivationAFun k (AddMonoidAlgebra.single α c)).coeff γ = _
    rw [derivationAFun_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
    classical
    by_cases h : α = γ
    · subst h
      simp
    · simp [h]

private theorem coeff_mul_eq_sum_filter [DecidableEq (ExpGrade k)] (a b : expGroupRing k)
    (δ : ExpGrade k) :
    (a * b).coeff δ =
      ∑ p ∈ (a.coeff.support ×ˢ b.coeff.support).filter (fun p ↦ p.1 + p.2 = δ),
        a.coeff p.1 * b.coeff p.2 := by
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  simp_rw [Finsupp.sum]
  rw [Finset.sum_filter, Finset.sum_product]

private theorem coeff_mul_at_add_of_forall_gt_eq_zero {a b : expGroupRing k} {α β : ExpGrade k}
    (ha : ∀ γ, α < γ → a.coeff γ = 0) (hb : ∀ γ, β < γ → b.coeff γ = 0) :
    (a * b).coeff (α + β) = a.coeff α * b.coeff β := by
  classical
  rw [coeff_mul_eq_sum_filter k a b (α + β)]
  refine Finset.sum_eq_single (α, β) ?_ ?_
  · intro p hp hne
    rw [Finset.mem_filter, Finset.mem_product, Finsupp.mem_support_iff,
      Finsupp.mem_support_iff] at hp
    have hle1 : p.1 ≤ α := le_of_not_gt fun hgt ↦ hp.1.1 (ha p.1 hgt)
    have hle2 : p.2 ≤ β := le_of_not_gt fun hgt ↦ hp.1.2 (hb p.2 hgt)
    have heq1 : p.1 = α := by
      rcases lt_or_eq_of_le hle1 with hlt | heq
      · exact False.elim ((ne_of_lt (add_lt_add_of_lt_of_le hlt hle2)) hp.2)
      · exact heq
    have heq2 : p.2 = β := add_left_cancel (heq1 ▸ hp.2)
    exact False.elim (hne (Prod.ext heq1 heq2))
  · intro hnot
    rw [Finset.mem_filter, Finset.mem_product, Finsupp.mem_support_iff,
      Finsupp.mem_support_iff, not_and_or] at hnot
    rcases hnot with hnot1 | hnot2
    · rcases not_and_or.mp hnot1 with h1 | h2
      · push Not at h1
        rw [h1, zero_mul]
      · push Not at h2
        rw [h2, mul_zero]
    · exact False.elim (hnot2 rfl)

private theorem top_eq_of_derivationA_mul_eq {p q : expGroupRing k} (hp : p ≠ 0) (hq : q ≠ 0)
    (hcross : derivationA k p * q = p * derivationA k q) :
    let hp' : p.coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_eq_zero.mp hp)
    let hq' : q.coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_eq_zero.mp hq)
    p.coeff.support.max' hp' = q.coeff.support.max' hq' ∧
      ∃ c : k,
        p.coeff (p.coeff.support.max' hp') =
          algebraMap k (TauCeti.puiseuxField k) c * q.coeff (q.coeff.support.max' hq') := by
  intro hp' hq'
  set α := p.coeff.support.max' hp'
  set β := q.coeff.support.max' hq'
  have hp_gt : ∀ γ, α < γ → p.coeff γ = 0 := fun γ hγ ↦
    Finsupp.notMem_support_iff.mp fun hm ↦ not_lt_of_ge (Finset.le_max' _ _ hm) hγ
  have hq_gt : ∀ γ, β < γ → q.coeff γ = 0 := fun γ hγ ↦
    Finsupp.notMem_support_iff.mp fun hm ↦ not_lt_of_ge (Finset.le_max' _ _ hm) hγ
  have hdp_gt : ∀ γ, α < γ → (derivationA k p).coeff γ = 0 := fun γ hγ ↦ by
    rw [coeff_derivationA, hp_gt γ hγ, map_zero, zero_mul, add_zero]
  have hdq_gt : ∀ γ, β < γ → (derivationA k q).coeff γ = 0 := fun γ hγ ↦ by
    rw [coeff_derivationA, hq_gt γ hγ, map_zero, zero_mul, add_zero]
  have hcoeff := congrArg (fun a : expGroupRing k ↦ a.coeff (α + β)) hcross
  rw [coeff_mul_at_add_of_forall_gt_eq_zero k hdp_gt hq_gt,
    coeff_mul_at_add_of_forall_gt_eq_zero k hp_gt hdq_gt,
    coeff_derivationA, coeff_derivationA] at hcoeff
  set x := p.coeff α
  set y := q.coeff β
  have hx : x ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hp')
  have hy : y ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hq')
  have hxy : x / y ≠ 0 := div_ne_zero hx hy
  have hlog : dxDerivation k (x / y) / (x / y) = expSec k (β - α) := by
    rw [(dxDerivation k).leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_sub]
    field_simp
    linear_combination hcoeff
  have hmem : expSec k (β - α) ∈ logDerivSubmodule k := ⟨Units.mk0 (x / y) hxy, hlog⟩
  have hsub : β - α = 0 := by
    rw [← expGradeMk_expSec k (β - α)]
    exact (expGradeMk_eq_zero_iff k).mpr hmem
  have hαβ : α = β := (sub_eq_zero.mp hsub).symm
  refine ⟨hαβ, ?_⟩
  rw [← hαβ, sub_self, map_zero] at hlog
  have hdx0 : dxDerivation k (x / y) = 0 := (div_eq_zero_iff.mp hlog).resolve_right hxy
  obtain ⟨c, hc⟩ := dxDerivation_eq_zero_iff.mp hdx0
  exact ⟨c, ((eq_div_iff hy).mp hc).symm⟩

private noncomputable def gaussValFun (a : expGroupRing k) : WithZero (Multiplicative ℚ) :=
  a.coeff.support.sup fun γ ↦ valuation k (a.coeff γ)

private theorem le_gaussValFun (a : expGroupRing k) (γ : ExpGrade k) :
    valuation k (a.coeff γ) ≤ gaussValFun k a := by
  by_cases hγ : γ ∈ a.coeff.support
  · exact Finset.le_sup (f := fun δ ↦ valuation k (a.coeff δ)) hγ
  · rw [Finsupp.notMem_support_iff.mp hγ, map_zero]
    exact zero_le

private theorem gaussValFun_zero : gaussValFun k 0 = 0 := by
  simp [gaussValFun]

private theorem gaussValFun_eq_zero_iff {a : expGroupRing k} :
    gaussValFun k a = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ AddMonoidAlgebra.ext (Finsupp.ext fun γ ↦ ?_), fun h ↦ h ▸ gaussValFun_zero k⟩
  have hle : valuation k (a.coeff γ) ≤ 0 := h ▸ le_gaussValFun k a γ
  exact (Valuation.zero_iff (valuation k)).mp (le_antisymm hle zero_le)

private theorem gaussValFun_single (γ : ExpGrade k) (c : TauCeti.puiseuxField k) :
    gaussValFun k (AddMonoidAlgebra.single γ c) = valuation k c := by
  refine le_antisymm (Finset.sup_le fun δ hδ ↦ ?_) ?_
  · rw [AddMonoidAlgebra.coeff_single] at hδ ⊢
    classical
    by_cases h : γ = δ
    · subst h
      simp
    · simp [h]
  · simpa using le_gaussValFun k (AddMonoidAlgebra.single γ c) γ

private theorem gaussValFun_one : gaussValFun k 1 = 1 := by
  change gaussValFun k (AddMonoidAlgebra.single 0 1) = 1
  rw [gaussValFun_single, map_one]

private theorem gaussValFun_add_le (a b : expGroupRing k) :
    gaussValFun k (a + b) ≤ max (gaussValFun k a) (gaussValFun k b) :=
  Finset.sup_le fun γ _ ↦
    ((valuation k).map_add (a.coeff γ) (b.coeff γ)).trans
      (max_le_max (le_gaussValFun k a γ) (le_gaussValFun k b γ))

private theorem gaussValFun_mul (a b : expGroupRing k) :
    gaussValFun k (a * b) = gaussValFun k a * gaussValFun k b := by
  classical
  have hle : gaussValFun k (a * b) ≤ gaussValFun k a * gaussValFun k b := by
    refine Finset.sup_le fun δ _ ↦ ?_
    rw [coeff_mul_eq_sum_filter k a b δ]
    refine (valuation k).map_sum_le fun p _ ↦ ?_
    rw [map_mul]
    exact mul_le_mul' (le_gaussValFun k a p.1) (le_gaussValFun k b p.2)
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [gaussValFun_zero]
  rcases eq_or_ne b 0 with rfl | hb0
  · simp [gaussValFun_zero]
  refine le_antisymm hle ?_
  have hva0 : gaussValFun k a ≠ 0 := mt (gaussValFun_eq_zero_iff k).mp ha0
  have hvb0 : gaussValFun k b ≠ 0 := mt (gaussValFun_eq_zero_iff k).mp hb0
  have hvab0 : gaussValFun k a * gaussValFun k b ≠ 0 := mul_ne_zero hva0 hvb0
  have ha_supp : a.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_eq_zero.mp ha0)
  have hb_supp : b.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_eq_zero.mp hb0)
  obtain ⟨α₁, hα₁, hα₁_eq⟩ :=
    Finset.exists_mem_eq_sup a.coeff.support ha_supp (fun γ ↦ valuation k (a.coeff γ))
  obtain ⟨β₁, hβ₁, hβ₁_eq⟩ :=
    Finset.exists_mem_eq_sup b.coeff.support hb_supp (fun γ ↦ valuation k (b.coeff γ))
  set Sa := a.coeff.support.filter (fun α ↦ valuation k (a.coeff α) = gaussValFun k a)
  set Sb := b.coeff.support.filter (fun β ↦ valuation k (b.coeff β) = gaussValFun k b)
  have hSa : Sa.Nonempty := ⟨α₁, Finset.mem_filter.mpr ⟨hα₁, hα₁_eq.symm⟩⟩
  have hSb : Sb.Nonempty := ⟨β₁, Finset.mem_filter.mpr ⟨hβ₁, hβ₁_eq.symm⟩⟩
  set α₀ := Sa.min' hSa
  set β₀ := Sb.min' hSb
  have hα₀_mem : α₀ ∈ Sa := Finset.min'_mem Sa hSa
  have hβ₀_mem : β₀ ∈ Sb := Finset.min'_mem Sb hSb
  have hα₀_val : valuation k (a.coeff α₀) = gaussValFun k a := (Finset.mem_filter.mp hα₀_mem).2
  have hβ₀_val : valuation k (b.coeff β₀) = gaussValFun k b := (Finset.mem_filter.mp hβ₀_mem).2
  set S := (a.coeff.support ×ˢ b.coeff.support).filter (fun p ↦ p.1 + p.2 = α₀ + β₀)
  have hp₀ : (α₀, β₀) ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hα₀_mem).1, (Finset.mem_filter.mp hβ₀_mem).1⟩,
      rfl⟩
  have hterm_lt :
      ∀ p ∈ S.erase (α₀, β₀),
        valuation k (a.coeff p.1 * b.coeff p.2) < gaussValFun k a * gaussValFun k b := by
    intro p hp
    obtain ⟨hne, hpS⟩ := Finset.mem_erase.mp hp
    obtain ⟨hp_prod, hp_sum⟩ := Finset.mem_filter.mp hpS
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_prod
    rw [map_mul]
    rcases lt_trichotomy p.1 α₀ with hlt1 | heq1 | hgt1
    · have hnot : p.1 ∉ Sa := fun hm ↦ not_lt_of_ge (Finset.min'_le Sa p.1 hm) hlt1
      have hne_val : valuation k (a.coeff p.1) ≠ gaussValFun k a := fun he ↦
        hnot (Finset.mem_filter.mpr ⟨hp1, he⟩)
      have hlt_val : valuation k (a.coeff p.1) < gaussValFun k a :=
        lt_of_le_of_ne (le_gaussValFun k a p.1) hne_val
      have hvb_p2 : 0 < valuation k (b.coeff p.2) :=
        WithZero.pos_iff_ne_zero.mpr
          (mt (Valuation.zero_iff _).mp (Finsupp.mem_support_iff.mp hp2))
      calc
        valuation k (a.coeff p.1) * valuation k (b.coeff p.2) <
            gaussValFun k a * valuation k (b.coeff p.2) :=
          mul_lt_mul_of_pos_right hlt_val hvb_p2
        _ ≤ gaussValFun k a * gaussValFun k b := by
          gcongr
          exact le_gaussValFun k b p.2
    · have heq2 : p.2 = β₀ := add_left_cancel (heq1 ▸ hp_sum)
      exact False.elim (hne (Prod.ext heq1 heq2))
    · have hlt2 : p.2 < β₀ := by
        by_contra! hge2
        exact ne_of_gt (add_lt_add_of_lt_of_le hgt1 hge2) hp_sum
      have hnot : p.2 ∉ Sb := fun hm ↦ not_lt_of_ge (Finset.min'_le Sb p.2 hm) hlt2
      have hne_val : valuation k (b.coeff p.2) ≠ gaussValFun k b := fun he ↦
        hnot (Finset.mem_filter.mpr ⟨hp2, he⟩)
      have hlt_val : valuation k (b.coeff p.2) < gaussValFun k b :=
        lt_of_le_of_ne (le_gaussValFun k b p.2) hne_val
      calc
        valuation k (a.coeff p.1) * valuation k (b.coeff p.2) ≤
            gaussValFun k a * valuation k (b.coeff p.2) := by
          gcongr
          exact le_gaussValFun k a p.1
        _ < gaussValFun k a * gaussValFun k b :=
          mul_lt_mul_of_pos_left hlt_val (WithZero.pos_iff_ne_zero.mpr hva0)
  have hsum_lt :
      valuation k (∑ p ∈ S.erase (α₀, β₀), a.coeff p.1 * b.coeff p.2) <
        valuation k (a.coeff α₀ * b.coeff β₀) := by
    rw [map_mul, hα₀_val, hβ₀_val]
    exact (valuation k).map_sum_lt hvab0 hterm_lt
  have hval_at : valuation k ((a * b).coeff (α₀ + β₀)) = gaussValFun k a * gaussValFun k b := by
    rw [coeff_mul_eq_sum_filter k a b (α₀ + β₀), ← Finset.add_sum_erase _ _ hp₀]
    dsimp only
    rw [add_comm, (valuation k).map_add_eq_of_lt_right hsum_lt, map_mul, hα₀_val, hβ₀_val]
  exact hval_at ▸ le_gaussValFun k (a * b) (α₀ + β₀)

private noncomputable def gaussValuation :
    Valuation (expGroupRing k) (WithZero (Multiplicative ℚ)) where
  toFun := gaussValFun k
  map_zero' := gaussValFun_zero k
  map_one' := gaussValFun_one k
  map_mul' := gaussValFun_mul k
  map_add_le_max' := gaussValFun_add_le k

private theorem nonZeroDivisors_le_gaussValuation_supp_compl :
    nonZeroDivisors (expGroupRing k) ≤ (gaussValuation k).supp.primeCompl := by
  intro s hs
  rw [Ideal.mem_primeCompl_iff, Valuation.mem_supp_iff]
  exact mt (gaussValFun_eq_zero_iff k).mp (mem_nonZeroDivisors_iff_ne_zero.mp hs)

end ExpDiffExtPrivate

section ExpDiffExtPublic

universe u

/-- Formal exponential differential field extension of `TauCeti.puiseuxField k` over an
algebraically closed field $k$ of characteristic zero, realized as the fraction field of the group
algebra of $\mathrm{puiseuxField}\; k$ modulo logarithmic derivatives. Its constant field is $k$,
and every Puiseux series $\eta$ admits a nonzero formal exponential $\exp(\int \eta\,dx)$ with
logarithmic derivative $\eta$. -/
noncomputable def ExpDiffExt (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] : Type u :=
  FractionRing (expGroupRing k)

namespace ExpDiffExt

section Instances

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- Field structure on `Papers.arxiv_2607_00359.ExpDiffExt k`. -/
@[no_expose]
noncomputable instance instField : Field (ExpDiffExt k) :=
  inferInstanceAs (Field (FractionRing (expGroupRing k)))

private noncomputable instance instAlgebraGroupRing : Algebra (expGroupRing k) (ExpDiffExt k) :=
  inferInstanceAs (Algebra (expGroupRing k) (FractionRing (expGroupRing k)))

private instance instIsFractionRing : IsFractionRing (expGroupRing k) (ExpDiffExt k) :=
  inferInstanceAs (IsFractionRing (expGroupRing k) (FractionRing (expGroupRing k)))

/-- `TauCeti.puiseuxField k`-algebra structure on `ExpDiffExt k`. -/
@[no_expose]
noncomputable instance instAlgebraPuiseux : Algebra (TauCeti.puiseuxField k) (ExpDiffExt k) :=
  inferInstanceAs (Algebra (TauCeti.puiseuxField k) (FractionRing (expGroupRing k)))

private instance instIsScalarTowerPuiseuxGroupRing :
    IsScalarTower (TauCeti.puiseuxField k) (expGroupRing k) (ExpDiffExt k) :=
  inferInstanceAs
    (IsScalarTower (TauCeti.puiseuxField k) (expGroupRing k) (FractionRing (expGroupRing k)))

/-- Base field $k$-algebra structure on `ExpDiffExt k`. -/
noncomputable instance instAlgebraBase : Algebra k (ExpDiffExt k) :=
  RingHom.toAlgebra
    ((algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k)).comp
      (algebraMap k (TauCeti.puiseuxField k)))

/-- Scalar tower `k → TauCeti.puiseuxField k → ExpDiffExt k`. -/
instance instIsScalarTower : IsScalarTower k (TauCeti.puiseuxField k) (ExpDiffExt k) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

private instance instIsScalarTowerBaseGroupRing :
    IsScalarTower k (expGroupRing k) (ExpDiffExt k) :=
  IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k (TauCeti.puiseuxField k) (ExpDiffExt k),
      IsScalarTower.algebraMap_apply (TauCeti.puiseuxField k) (expGroupRing k) (ExpDiffExt k),
      ← IsScalarTower.algebraMap_apply k (TauCeti.puiseuxField k) (expGroupRing k)]

/-- Characteristic zero instance on `ExpDiffExt k`. -/
instance instCharZero : CharZero (ExpDiffExt k) :=
  ⟨fun _ _ h ↦ (Nat.cast_inj (R := k)).mp <| (algebraMap k (ExpDiffExt k)).injective <| by
    simpa only [map_natCast] using h⟩

end Instances

section DerivationDef

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

/-- The differential-field derivation $\delta$ on `ExpDiffExt k`, extending
`Papers.arxiv_2607_00359.dxDerivation k` and acting on formal exponentials by
$\delta(\exp(\int \eta\,dx)) = \eta \exp(\int \eta\,dx)$. -/
noncomputable def derivation : Derivation k (ExpDiffExt k) (ExpDiffExt k) :=
  (((Algebra.linearMap (expGroupRing k) (ExpDiffExt k)).compDer
    (derivationA k)).extendOfIsLocalization (nonZeroDivisors (expGroupRing k)))

end DerivationDef

section DerivationAndExpInt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

private theorem derivation_algebraMap_groupRing (a : expGroupRing k) :
    derivation k (algebraMap (expGroupRing k) (ExpDiffExt k) a) =
      algebraMap (expGroupRing k) (ExpDiffExt k) (derivationA k a) := by
  simp [derivation]

/-- The derivation on `ExpDiffExt k` extends `dxDerivation k` on `TauCeti.puiseuxField k`. -/
@[simp, grind =]
theorem derivation_algebraMap_puiseux (ξ : TauCeti.puiseuxField k) :
    derivation k (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) ξ) =
      algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) (dxDerivation k ξ) := by
  rw [IsScalarTower.algebraMap_apply (TauCeti.puiseuxField k) (expGroupRing k) (ExpDiffExt k),
    derivation_algebraMap_groupRing, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
    Algebra.algebraMap_self, RingHom.id_apply]
  change algebraMap (expGroupRing k) (ExpDiffExt k) (derivationAFun k (AddMonoidAlgebra.single 0 ξ))
    = _
  rw [derivationAFun_single, map_zero, mul_zero, add_zero,
    IsScalarTower.algebraMap_apply (TauCeti.puiseuxField k) (expGroupRing k) (ExpDiffExt k),
    AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
    RingHom.id_apply]

/-- The constant field of `(ExpDiffExt k, derivation k)` is equal to the base field $k$. -/
theorem derivation_eq_zero_iff {z : ExpDiffExt k} :
    derivation k z = 0 ↔ z ∈ Set.range (algebraMap k (ExpDiffExt k)) := by
  refine ⟨fun hz0 ↦ ?_, ?_⟩
  · obtain ⟨⟨p, q, hq_mem⟩, hzq⟩ := IsLocalization.surj (nonZeroDivisors (expGroupRing k)) z
    have hq0 : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq_mem
    have hq_map0 : algebraMap (expGroupRing k) (ExpDiffExt k) q ≠ 0 :=
      mt (IsFractionRing.to_map_eq_zero_iff (R := expGroupRing k) (K := ExpDiffExt k)).mp hq0
    have hdiff := congrArg (derivation k) hzq
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hz0, mul_zero, add_zero,
      derivation_algebraMap_groupRing, derivation_algebraMap_groupRing] at hdiff
    have hcross_map :
        algebraMap (expGroupRing k) (ExpDiffExt k) (derivationA k p * q) =
          algebraMap (expGroupRing k) (ExpDiffExt k) (p * derivationA k q) := by
      rw [map_mul, map_mul, ← hdiff, ← hzq]
      ring
    have hcross : derivationA k p * q = p * derivationA k q :=
      IsFractionRing.injective (expGroupRing k) (ExpDiffExt k) hcross_map
    rcases eq_or_ne p 0 with rfl | hp0
    · rw [map_zero] at hzq
      exact ⟨0, by rw [map_zero, (mul_eq_zero.mp hzq).resolve_right hq_map0]⟩
    · obtain ⟨hαβ, c, hc⟩ := top_eq_of_derivationA_mul_eq k hp0 hq0 hcross
      set hp' : p.coeff.support.Nonempty :=
        Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_eq_zero.mp hp0)
      set hq' : q.coeff.support.Nonempty :=
        Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_eq_zero.mp hq0)
      set α := p.coeff.support.max' hp'
      set p₁ : expGroupRing k := p - algebraMap k (expGroupRing k) c * q
      have hp₁_zero : p₁ = 0 := by
        by_contra hp₁0
        have hcross₁ : derivationA k p₁ * q = p₁ * derivationA k q := by
          have hcmul : derivationA k (algebraMap k (expGroupRing k) c * q) =
              algebraMap k (expGroupRing k) c * derivationA k q := by
            rw [← Algebra.smul_def, Derivation.map_smul, Algebra.smul_def]
          rw [map_sub, hcmul, sub_mul, hcross, sub_mul]
          ring
        obtain ⟨hα₁β, -⟩ := top_eq_of_derivationA_mul_eq k hp₁0 hq0 hcross₁
        set hp₁' : p₁.coeff.support.Nonempty :=
          Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_eq_zero.mp hp₁0)
        have hα_eq : p₁.coeff.support.max' hp₁' = α := hα₁β.trans hαβ.symm
        have hmem_supp : α ∈ p₁.coeff.support := hα_eq ▸ Finset.max'_mem _ hp₁'
        have hcoeff0 : p₁.coeff α = 0 := by
          simp only [p₁, ← Algebra.smul_def, AddMonoidAlgebra.coeff_sub,
            AddMonoidAlgebra.coeff_smul, Finsupp.sub_apply, Finsupp.smul_apply]
          rw [Algebra.smul_def, hc, ← hαβ, sub_self]
        exact Finsupp.mem_support_iff.mp hmem_supp hcoeff0
      have hp_eq : p = algebraMap k (expGroupRing k) c * q := sub_eq_zero.mp hp₁_zero
      refine ⟨c, ?_⟩
      apply mul_right_cancel₀ hq_map0
      rw [hzq, hp_eq, map_mul,
        ← IsScalarTower.algebraMap_apply k (expGroupRing k) (ExpDiffExt k)]
  · rintro ⟨c, rfl⟩
    exact Derivation.map_algebraMap (derivation k) c

private theorem mem_logDerivSubmodule_sub_expSec (η : TauCeti.puiseuxField k) :
    η - expSec k (expGradeMk k η) ∈ logDerivSubmodule k := by
  rw [← expGradeMk_eq_zero_iff k, map_sub, expGradeMk_expSec, sub_self]

/-- Formal exponential $\exp(\int \eta\,dx) \in \mathrm{ExpDiffExt}\; k$ associated to a Puiseux
series $\eta \in \mathrm{puiseuxField}\; k$, satisfying $\delta(E) = \eta E$ and $E \ne 0$. -/
noncomputable def expInt (η : TauCeti.puiseuxField k) : ExpDiffExt k :=
  let u : (TauCeti.puiseuxField k)ˣ := (mem_logDerivSubmodule_sub_expSec η).choose
  algebraMap (expGroupRing k) (ExpDiffExt k)
    (AddMonoidAlgebra.single (expGradeMk k η) (u : TauCeti.puiseuxField k))

/-- Every formal exponential `ExpDiffExt.expInt η` is nonzero. -/
theorem expInt_ne_zero (η : TauCeti.puiseuxField k) : expInt η ≠ 0 := by
  rw [expInt]
  set u : (TauCeti.puiseuxField k)ˣ := (mem_logDerivSubmodule_sub_expSec η).choose
  refine mt (IsFractionRing.to_map_eq_zero_iff (R := expGroupRing k) (K := ExpDiffExt k)).mp ?_
  exact AddMonoidAlgebra.single_ne_zero.mpr u.ne_zero

/-- The formal exponential `ExpDiffExt.expInt η` satisfies
$\delta(\exp(\int \eta\,dx)) = \eta \exp(\int \eta\,dx)$. -/
@[simp, grind =]
theorem derivation_expInt (η : TauCeti.puiseuxField k) :
    derivation k (expInt η) =
      algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) η * expInt η := by
  rw [expInt]
  set u : (TauCeti.puiseuxField k)ˣ := (mem_logDerivSubmodule_sub_expSec η).choose
  have hu : dxDerivation k (u : TauCeti.puiseuxField k) / (u : TauCeti.puiseuxField k) =
      η - expSec k (expGradeMk k η) :=
    (mem_logDerivSubmodule_sub_expSec η).choose_spec
  have hu_deriv :
      dxDerivation k (u : TauCeti.puiseuxField k) +
          (u : TauCeti.puiseuxField k) * expSec k (expGradeMk k η) =
        η * (u : TauCeti.puiseuxField k) := by
    have hmul := (div_eq_iff u.ne_zero).mp hu
    linear_combination hmul
  rw [derivation_algebraMap_groupRing]
  change algebraMap (expGroupRing k) (ExpDiffExt k)
    (derivationAFun k (AddMonoidAlgebra.single (expGradeMk k η) u)) = _
  rw [derivationAFun_single, hu_deriv,
    IsScalarTower.algebraMap_apply (TauCeti.puiseuxField k) (expGroupRing k) (ExpDiffExt k),
    ← map_mul, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
    RingHom.id_apply, AddMonoidAlgebra.single_mul_single, zero_add]

/-- Logarithmic derivative of an exponential-Puiseux product $z = \exp(\int \eta\,dx) h$ for
nonzero $h \in \mathrm{puiseuxField}\; k$: $\delta(z) / z = \eta + \delta(h) / h$. -/
theorem logDeriv_expInt_mul {η h : TauCeti.puiseuxField k} (hh : h ≠ 0) :
    derivation k (expInt η * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h) /
        (expInt η * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h) =
      algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) (η + dxDerivation k h / h) := by
  have hE : expInt η ≠ 0 := expInt_ne_zero η
  have hH : algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k)).injective).mpr hh
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivation_algebraMap_puiseux,
    derivation_expInt, map_add, map_div₀]
  field_simp
  ring

end DerivationAndExpInt

section OfRatFuncAndOrdT

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

/-- Canonical $k$-algebra embedding $k(x) \hookrightarrow \mathrm{ExpDiffExt}\; k$ factoring
through `toPuiseuxInf k`. -/
noncomputable def ofRatFunc : RatFunc k →ₐ[k] ExpDiffExt k :=
  (IsScalarTower.toAlgHom k (TauCeti.puiseuxField k) (ExpDiffExt k)).comp (toPuiseuxInf k)

private noncomputable def extValuation :
    Valuation (ExpDiffExt k) (WithZero (Multiplicative ℚ)) :=
  (gaussValuation k).extendToLocalization (nonZeroDivisors_le_gaussValuation_supp_compl k)
    (ExpDiffExt k)

private noncomputable def ordTFun (z : ExpDiffExt k) : WithTop ℚ :=
  if extValuation k z = 0 then ⊤ else ((-WithZero.log (extValuation k z) : ℚ) : WithTop ℚ)

private theorem ordTFun_zero : ordTFun k 0 = ⊤ := by
  simp [ordTFun]

private theorem ordTFun_one : ordTFun k 1 = 0 := by
  have h1 : (1 : WithZero (Multiplicative ℚ)) ≠ 0 := one_ne_zero
  simp [ordTFun, h1]

private theorem log_mul_of_ne_zero {a b : WithZero (Multiplicative ℚ)} (ha : a ≠ 0) (hb : b ≠ 0) :
    WithZero.log (a * b) = WithZero.log a + WithZero.log b := by
  rw [← WithZero.exp_log ha, ← WithZero.exp_log hb, ← WithZero.exp_add, WithZero.log_exp,
    WithZero.log_exp, WithZero.log_exp]

private theorem ordTFun_mul (x y : ExpDiffExt k) :
    ordTFun k (x * y) = ordTFun k x + ordTFun k y := by
  by_cases hx : extValuation k x = 0
  · simp [ordTFun, hx]
  by_cases hy : extValuation k y = 0
  · simp [ordTFun, hy]
  have hxy : extValuation k x * extValuation k y ≠ 0 := mul_ne_zero hx hy
  simp only [ordTFun, map_mul, hx, hy, hxy, ↓reduceIte, log_mul_of_ne_zero hx hy, neg_add_rev,
    WithTop.coe_add, add_comm]

private theorem ordTFun_add (x y : ExpDiffExt k) :
    min (ordTFun k x) (ordTFun k y) ≤ ordTFun k (x + y) := by
  by_cases hxy : extValuation k (x + y) = 0
  · simp [ordTFun, hxy]
  have hmax := (extValuation k).map_add x y
  rcases le_max_iff.mp hmax with hle | hle
  · have hx : extValuation k x ≠ 0 := fun hx0 ↦
      hxy (le_antisymm (hx0 ▸ hle) zero_le)
    have hlog : WithZero.log (extValuation k (x + y)) ≤ WithZero.log (extValuation k x) := by
      rw [← WithZero.exp_le_exp, WithZero.exp_log hxy, WithZero.exp_log hx]
      exact hle
    refine (min_le_left _ _).trans ?_
    simp only [ordTFun, hx, hxy, ↓reduceIte, WithTop.coe_le_coe, neg_le_neg_iff]
    exact hlog
  · have hy : extValuation k y ≠ 0 := fun hy0 ↦
      hxy (le_antisymm (hy0 ▸ hle) zero_le)
    have hlog : WithZero.log (extValuation k (x + y)) ≤ WithZero.log (extValuation k y) := by
      rw [← WithZero.exp_le_exp, WithZero.exp_log hxy, WithZero.exp_log hy]
      exact hle
    refine (min_le_right _ _).trans ?_
    simp only [ordTFun, hy, hxy, ↓reduceIte, WithTop.coe_le_coe, neg_le_neg_iff]
    exact hlog

/-- Additive Gauss $t$-adic valuation $\mathrm{ord}_t$ on `ExpDiffExt k`, extending
`TauCeti.puiseuxField.addVal k`. -/
noncomputable def ordT : AddValuation (ExpDiffExt k) (WithTop ℚ) :=
  AddValuation.of (ordTFun k) (ordTFun_zero k) (ordTFun_one k) (ordTFun_add k) (ordTFun_mul k)

end OfRatFuncAndOrdT

section OfRatFuncAndOrdTAPI

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- Definitional characterization of `ExpDiffExt.ofRatFunc`. -/
theorem ofRatFunc_def :
    ofRatFunc k =
      (IsScalarTower.toAlgHom k (TauCeti.puiseuxField k) (ExpDiffExt k)).comp
        (toPuiseuxInf k) := by
  rfl

/-- `ExpDiffExt.ofRatFunc k f` agrees with `toPuiseuxInf k f` embedded into
`ExpDiffExt k`. -/
theorem ofRatFunc_eq_algebraMap_toPuiseuxInf (f : RatFunc k) :
    ofRatFunc k f =
      algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) (toPuiseuxInf k f) := by
  rfl

/-- The embedding `ExpDiffExt.ofRatFunc k` is injective. -/
theorem ofRatFunc_injective : Function.Injective (ofRatFunc k) :=
  (ofRatFunc k).toRingHom.injective

/-- `ExpDiffExt.derivation k` commutes with `ExpDiffExt.ofRatFunc k` and `RatFunc.deriv`. -/
@[simp, grind =]
theorem derivation_ofRatFunc (f : RatFunc k) :
    derivation k (ofRatFunc k f) = ofRatFunc k (RatFunc.deriv f) := by
  rw [ofRatFunc_eq_algebraMap_toPuiseuxInf, ofRatFunc_eq_algebraMap_toPuiseuxInf,
    derivation_algebraMap_puiseux, dxDerivation_toPuiseuxInf]

/-- `ExpDiffExt.ordT k` extends `TauCeti.puiseuxField.addVal k` along the canonical embedding
`TauCeti.puiseuxField k →+* ExpDiffExt k`. -/
@[simp, grind =]
theorem ordT_algebraMap_puiseux (ξ : TauCeti.puiseuxField k) :
    ordT k (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) ξ) =
      TauCeti.puiseuxField.addVal k ξ := by
  have hext : extValuation k (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) ξ) =
      valuation k ξ := by
    rw [IsScalarTower.algebraMap_apply (TauCeti.puiseuxField k) (expGroupRing k) (ExpDiffExt k),
      extValuation, Valuation.extendToLocalization_apply_map_apply,
      AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    exact gaussValFun_single k 0 ξ
  rw [ordT, AddValuation.of_apply, ordTFun, hext]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · have hv0 : valuation k ξ ≠ 0 := mt (Valuation.zero_iff _).mp hξ
    have hx : (ξ : HahnSeries ℚ k) ≠ 0 := by simpa using hξ
    rw [ite_eq_right hv0, valuation_apply, HahnSeries.valuation_eq_exp_neg_order hx,
      WithZero.log_exp, neg_neg, addVal_apply, ← HahnSeries.order_eq_orderTop_of_ne_zero hx]

/-- For a polynomial $Q \in k[X]$ of degree $m \in \mathbb{N}$,
`ExpDiffExt.ordT k` assigns valuation $-m$ to `ofRatFunc k Q`. -/
theorem ordT_ofRatFunc_poly {Q : k[X]} {m : ℕ} (hQ : Q.degree = (m : WithBot ℕ)) :
    ordT k (ofRatFunc k (algebraMap k[X] (RatFunc k) Q)) = -(m : ℚ) := by
  rw [ofRatFunc_eq_algebraMap_toPuiseuxInf, ordT_algebraMap_puiseux,
    addVal_toPuiseuxInf_poly hQ]

end OfRatFuncAndOrdTAPI

end ExpDiffExt

end ExpDiffExtPublic

end Papers.arxiv_2607_00359
