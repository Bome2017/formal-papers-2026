module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet-Hoang Tran, Thieu N. Vo,
   and Tan M. Nguyen, "A one-dimensional coherent domain with non-Prüfer integral
   closure", arXiv:2609.21013 (v1), https://arxiv.org/abs/2609.21013v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Polynomial.Basic
public import Papers.arxiv_2609_21013.UltraproductRing

import Mathlib.RingTheory.KrullDimension.Field

/-!
# Irrational-Exponent Obstruction in the Fraction Field of $R$

This module formalizes the irrational-exponent element $z = \bar v / \bar u \in \mathrm{Frac}(R)$
and the Diophantine order-separation lemma of Viet-Hoang Tran, Thieu N. Vo, and Tan M. Nguyen,
*A one-dimensional coherent domain with non-Prüfer integral closure*, `arXiv:2609.21013v1`:

1. **Irrational shift and fraction-field element**:
   with $\alpha = \sqrt{2} - 1$ (`alphaIrr`), $d_n = \lfloor \alpha n \rfloor$ (`shiftExp n`),
   $v = [t^{n^2 + d_n}] \in A$ (`elemV U`), and $\bar v \in R$ (`elemVBar U`), define
   $z = \bar v / \bar u \in F$ (`obstructionElem U F`) for any fraction field $F$ of
   $R = \text{\texttt{counterexampleRing}}\, U$.
2. **Order separation (`lem:separation`, `eq:error`)**:
   along any free ultrafilter $U$, every polynomial $f \in R[T]$ vanishing at $z$ has all
   coefficients in $\mathfrak{m}$ (`coeff_mem_maximalIdeal_of_aeval_obstructionElem_eq_zero`), via
   the cleared-denominator relation $h = \sum_{i=0}^d b_i v^i u^{d-i} \in P$
   (`sum_mul_elemV_pow_elemU_pow_mem_cutP`).
3. **Fiber isomorphism and Krull dimension of $R[z]$**:
   $R[z] / \mathfrak{m} R[z] \simeq (R / \mathfrak{m})[T]$
   (`adjoinObstructionQuotientEquiv`) and $\dim R[z] \ge 2$
   (`two_le_ringKrullDim_adjoin_obstructionElem`) via the prime chain
   $0 \subsetneq \mathfrak{m} R[z] \subsetneq \mathfrak{m} R[z] + z R[z]$.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2609_21013`.

- `alphaIrr`, `alphaIrr_def`, `alphaIrr_pos`, `alphaIrr_lt_one`, `irrational_alphaIrr`
- `shiftExp`, `shiftExp_def`, `shiftExp_le_mul`, `mul_lt_shiftExp_add_one`, `shiftExp_le_self`
- `elemV`, `elemV_def`, `elemV_notMem_cutP`, `elemV_mem_cutQ`, `elemVBar`, `elemVBar_def`,
  `elemVBar_ne_zero`, `elemVBar_mem_maximalIdeal`
- `obstructionElem`, `obstructionElem_def`, `obstructionElem_mem_adjoin`,
  `aeval_obstructionElem_adjoin_surjective`
- `sum_mul_elemV_pow_elemU_pow_mem_cutP`,
  `coeff_mem_maximalIdeal_of_aeval_obstructionElem_eq_zero`,
  `ker_aeval_obstructionElem_le_map_C`, `maximalIdeal_ext_adjoinObstruction`
- `adjoinObstructionQuotientEquiv`, `adjoinObstructionQuotientEquiv_mk_algebraMap`,
  `adjoinObstructionQuotientEquiv_mk_self`
- `isPrime_maximalIdeal_ext_adjoinObstruction`,
  `isMaximal_maximalIdeal_ext_adjoinObstruction_sup_span`,
  `bot_lt_maximalIdeal_ext_adjoinObstruction`,
  `maximalIdeal_ext_adjoinObstruction_lt_sup_span`,
  `two_le_ringKrullDim_adjoin_obstructionElem`

## Source correspondence

- `core.tex`, lines 156–164:
  `alphaIrr`, `shiftExp`, `elemV`, `elemVBar`, `obstructionElem`.
- `core.tex`, lines 166–224: `sum_mul_elemV_pow_elemU_pow_mem_cutP`,
  `coeff_mem_maximalIdeal_of_aeval_obstructionElem_eq_zero`, `adjoinObstructionQuotientEquiv`,
  `two_le_ringKrullDim_adjoin_obstructionElem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21013

open Filter
open scoped Polynomial

/-! ### Irrational shift $\alpha = \sqrt{2} - 1$ and element $v = [t^{n^2 + d_n}]$ -/

section ObstructionElements

/-- The irrational slope $\alpha = \sqrt{2} - 1 \in (0, 1)$. -/
noncomputable def alphaIrr : ℝ :=
  Real.sqrt 2 - 1

/-- Unfolding identity for `alphaIrr`. -/
theorem alphaIrr_def : alphaIrr = Real.sqrt 2 - 1 := by
  rfl

/-- Positivity of $\alpha = \sqrt{2} - 1$. -/
theorem alphaIrr_pos : 0 < alphaIrr := by
  rw [alphaIrr_def, sub_pos, Real.lt_sqrt (by norm_num)]
  norm_num

/-- Upper bound $\alpha = \sqrt{2} - 1 < 1$. -/
theorem alphaIrr_lt_one : alphaIrr < 1 := by
  rw [alphaIrr_def, sub_lt_iff_lt_add]
  have hlt : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  linarith

/-- The slope $\alpha = \sqrt{2} - 1$ is irrational. -/
theorem irrational_alphaIrr : Irrational alphaIrr := by
  rw [alphaIrr_def]
  simpa using irrational_sqrt_two.sub_natCast 1

/-- The integer shift sequence $d_n = \lfloor (\sqrt{2} - 1) n \rfloor$. -/
noncomputable def shiftExp (n : ℕ) : ℕ :=
  Nat.floor (alphaIrr * n)

/-- Unfolding identity for `shiftExp`. -/
theorem shiftExp_def (n : ℕ) : shiftExp n = Nat.floor (alphaIrr * n) := by
  rfl

/-- Upper bound `(shiftExp n : ℝ) ≤ alphaIrr * n`. -/
theorem shiftExp_le_mul (n : ℕ) : (shiftExp n : ℝ) ≤ alphaIrr * n :=
  Nat.floor_le (mul_nonneg alphaIrr_pos.le (Nat.cast_nonneg n))

/-- Strict lower bound `alphaIrr * n < (shiftExp n : ℝ) + 1`. -/
theorem mul_lt_shiftExp_add_one (n : ℕ) : alphaIrr * n < (shiftExp n : ℝ) + 1 :=
  Nat.lt_floor_add_one (alphaIrr * n)

/-- Upper bound `shiftExp n ≤ n`. -/
theorem shiftExp_le_self (n : ℕ) : shiftExp n ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [shiftExp_def]
  · have hlt : (shiftExp n : ℝ) < n := by
      calc (shiftExp n : ℝ) ≤ alphaIrr * n := shiftExp_le_mul n
        _ < 1 * n := mul_lt_mul_of_pos_right alphaIrr_lt_one (Nat.cast_pos.mpr hn)
        _ = n := one_mul _
    exact (Nat.cast_lt (α := ℝ)).mp hlt |>.le

private lemma abs_alphaIrr_sub_shiftExp_div_lt {n : ℕ} (hn : 0 < n) :
    |alphaIrr - (shiftExp n : ℝ) / n| < (1 : ℝ) / n := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnonneg : 0 ≤ alphaIrr - (shiftExp n : ℝ) / n := by
    rw [sub_nonneg, div_le_iff₀ hnpos]
    exact shiftExp_le_mul n
  have hlt : alphaIrr - (shiftExp n : ℝ) / n < (1 : ℝ) / n := by
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hnpos]
    linarith [mul_lt_shiftExp_add_one n]
  rwa [abs_of_nonneg hnonneg]

/-- The element $v = [t^{n^2 + d_n}] \in A = \prod_{\mathcal{U}} A_n$. -/
noncomputable def elemV (U : Ultrafilter CurveIndex) : curveUltraproduct U :=
  ((fun n : CurveIndex ↦
    (⟨(PowerSeries.X : PowerSeries ℚ) ^ (n.1 ^ 2 + shiftExp n.1),
      X_pow_mem_curveSubalgebra_of_mem
        (mem_curveSemigroup_of_sq_le (Nat.le_add_right _ _))⟩ :
      curveDomain n.1)) : curveUltraproduct U)

/-- Unfolding identity for `elemV`. -/
theorem elemV_def (U : Ultrafilter CurveIndex) :
    elemV U =
      ((fun n : CurveIndex ↦
        (⟨(PowerSeries.X : PowerSeries ℚ) ^ (n.1 ^ 2 + shiftExp n.1),
          X_pow_mem_curveSubalgebra_of_mem
            (mem_curveSemigroup_of_sq_le (Nat.le_add_right _ _))⟩ :
          curveDomain n.1)) : curveUltraproduct U) := by
  rfl

/-- The element $v = [t^{n^2 + d_n}]$ does not belong to $P$. -/
theorem elemV_notMem_cutP (U : Ultrafilter CurveIndex) : elemV U ∉ cutP U := by
  rw [elemV_def, mem_cutP_coe_iff]
  intro h
  obtain ⟨n, hn⟩ := (h 2 (by omega)).exists
  have hord : ((PowerSeries.X : PowerSeries ℚ) ^ (n.1 ^ 2 + shiftExp n.1)).order =
      ((n.1 ^ 2 + shiftExp n.1 : ℕ) : ℕ∞) :=
    PowerSeries.order_X_pow (n.1 ^ 2 + shiftExp n.1)
  change ((2 * n.1 ^ 2 : ℕ) : ℕ∞) <
      ((PowerSeries.X : PowerSeries ℚ) ^ (n.1 ^ 2 + shiftExp n.1)).order at hn
  rw [hord, Nat.cast_lt] at hn
  have hn2 : 2 ≤ n.1 := n.2
  have hle : n.1 ^ 2 + shiftExp n.1 ≤ 2 * n.1 ^ 2 := by
    have hs : shiftExp n.1 ≤ n.1 := shiftExp_le_self n.1
    nlinarith
  omega

/-- The element $v = [t^{n^2 + d_n}]$ belongs to $Q$. -/
theorem elemV_mem_cutQ (U : Ultrafilter CurveIndex) : elemV U ∈ cutQ U := by
  rw [elemV_def, mem_cutQ_coe_iff]
  refine ⟨1 / 2, by norm_num, Eventually.of_forall fun n ↦ ?_⟩
  have hord : ((PowerSeries.X : PowerSeries ℚ) ^ (n.1 ^ 2 + shiftExp n.1)).order =
      (WithTop.some (n.1 ^ 2 + shiftExp n.1) : WithTop ℕ) :=
    PowerSeries.order_X_pow (n.1 ^ 2 + shiftExp n.1)
  change WithTop.some (1 / 2 * (n.1 : ℝ) ^ 2) <
    WithTop.map Nat.cast
      (((PowerSeries.X : PowerSeries ℚ) ^ (n.1 ^ 2 + shiftExp n.1)).order : WithTop ℕ)
  rw [hord, WithTop.map_coe, WithTop.coe_lt_coe]
  have hnpos : (0 : ℝ) < (n.1 : ℝ) ^ 2 := by
    have : (0 : ℝ) < n.1 := Nat.cast_pos.mpr (by have := n.2; omega)
    exact sq_pos_of_pos this
  push_cast
  have hs : (0 : ℝ) ≤ shiftExp n.1 := Nat.cast_nonneg _
  linarith

/-- The image $\bar v \in R$ of $v = [t^{n^2 + d_n}] \in A$. -/
noncomputable def elemVBar (U : Ultrafilter CurveIndex) : counterexampleRing U :=
  algebraMap (quotDomain U) (counterexampleRing U) (Ideal.Quotient.mk (cutP U) (elemV U))

/-- Unfolding identity for `elemVBar`. -/
theorem elemVBar_def (U : Ultrafilter CurveIndex) :
    elemVBar U =
      algebraMap (quotDomain U) (counterexampleRing U) (Ideal.Quotient.mk (cutP U) (elemV U)) := by
  rfl

/-- The element $\bar v \in R$ is nonzero. -/
theorem elemVBar_ne_zero (U : Ultrafilter CurveIndex) : elemVBar U ≠ 0 := by
  intro h0
  have hinj : Function.Injective (algebraMap (quotDomain U) (counterexampleRing U)) :=
    IsLocalization.injective (counterexampleRing U) (primeQBar U).primeCompl_le_nonZeroDivisors
  have hq0 : Ideal.Quotient.mk (cutP U) (elemV U) = 0 := by
    apply hinj
    rw [map_zero]
    exact h0
  exact elemV_notMem_cutP U (Ideal.Quotient.eq_zero_iff_mem.mp hq0)

/-- The element $\bar v$ belongs to the maximal ideal of $R$. -/
theorem elemVBar_mem_maximalIdeal (U : Ultrafilter CurveIndex) :
    elemVBar U ∈ IsLocalRing.maximalIdeal (counterexampleRing U) := by
  rw [maximalIdeal_counterexampleRing, elemVBar_def]
  exact Ideal.mem_map_of_mem _ ((mem_primeQBar_mk_iff U (elemV U)).mpr (elemV_mem_cutQ U))

/-- The fraction-field obstruction element $z = \bar v / \bar u \in F = \mathrm{Frac}(R)$. -/
noncomputable def obstructionElem (U : Ultrafilter CurveIndex) (F : Type*) [Field F]
    [Algebra (counterexampleRing U) F] : F :=
  algebraMap (counterexampleRing U) F (elemVBar U) /
    algebraMap (counterexampleRing U) F (elemUBar U)

/-- Unfolding identity for `obstructionElem`. -/
theorem obstructionElem_def (U : Ultrafilter CurveIndex) (F : Type*) [Field F]
    [Algebra (counterexampleRing U) F] :
    obstructionElem U F =
      algebraMap (counterexampleRing U) F (elemVBar U) /
        algebraMap (counterexampleRing U) F (elemUBar U) := by
  rfl

/-- `obstructionElem U F` belongs to the simple subalgebra $R[z] \subseteq F$. -/
theorem obstructionElem_mem_adjoin (U : Ultrafilter CurveIndex) (F : Type*) [Field F]
    [Algebra (counterexampleRing U) F] :
    obstructionElem U F ∈ Algebra.adjoin (counterexampleRing U) ({obstructionElem U F} : Set F) :=
  Algebra.self_mem_adjoin_singleton (counterexampleRing U) (obstructionElem U F)

/-- Surjectivity of polynomial evaluation $R[X] \twoheadrightarrow R[z]$ onto
`Algebra.adjoin R {z}`. -/
theorem aeval_obstructionElem_adjoin_surjective (U : Ultrafilter CurveIndex) (F : Type*) [Field F]
    [Algebra (counterexampleRing U) F] :
    Function.Surjective
      (Polynomial.aeval (R := counterexampleRing U)
        (⟨obstructionElem U F, obstructionElem_mem_adjoin U F⟩ :
          Algebra.adjoin (counterexampleRing U) ({obstructionElem U F} : Set F))) := by
  let R := counterexampleRing U
  let z := obstructionElem U F
  let Rz := Algebra.adjoin R ({z} : Set F)
  rintro ⟨y, hy⟩
  refine Algebra.adjoin_induction
    (p := fun y hy ↦ ∃ f : R[X],
      Polynomial.aeval (R := R) (⟨z, obstructionElem_mem_adjoin U F⟩ : Rz) f = ⟨y, hy⟩)
    (fun w hw ↦ ?_)
    (fun r ↦ ⟨Polynomial.C r, Subtype.ext (by simp)⟩)
    (fun _ _ _ _ ⟨f, hf⟩ ⟨g, hg⟩ ↦ ⟨f + g, by simp [hf, hg]⟩)
    (fun _ _ _ _ ⟨f, hf⟩ ⟨g, hg⟩ ↦ ⟨f * g, by simp [hf, hg]⟩)
    hy
  rcases Set.mem_singleton_iff.mp hw with rfl
  exact ⟨Polynomial.X, by simp⟩

end ObstructionElements

/-! ### Diophantine order separation and `lem:separation` -/

section Separation

private noncomputable def intFracGap (x : ℝ) : ℝ :=
  min (x - (Int.floor x : ℝ)) ((Int.floor x : ℝ) + 1 - x)

private lemma intFracGap_pos {x : ℝ} (hx : x ∉ Set.range (Int.cast : ℤ → ℝ)) :
    0 < intFracGap x := by
  rw [intFracGap, lt_min_iff]
  refine ⟨sub_pos.mpr ?_, sub_pos.mpr (Int.lt_floor_add_one x)⟩
  refine lt_of_le_of_ne (Int.floor_le x) fun heq ↦ hx ⟨Int.floor x, heq⟩

private lemma intFracGap_le_abs_sub (x : ℝ) (m : ℤ) :
    intFracGap x ≤ |x - (m : ℝ)| := by
  rw [intFracGap]
  rcases le_or_gt m (Int.floor x) with hm | hm
  · have hcast : (m : ℝ) ≤ (Int.floor x : ℝ) := Int.cast_le.mpr hm
    have hnonneg : 0 ≤ x - (m : ℝ) := by linarith [Int.floor_le x]
    rw [abs_of_nonneg hnonneg]
    exact min_le_of_left_le (by linarith)
  · have hm1 : Int.floor x + 1 ≤ m := hm
    have hcast : (Int.floor x : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm1
    have hnonpos : x - (m : ℝ) ≤ 0 := by linarith [Int.lt_floor_add_one x]
    rw [abs_of_nonpos hnonpos]
    exact min_le_of_right_le (by linarith)

private lemma order_toNat_mem_curveSemigroup {n : ℕ} {φ : curveDomain n} (hφ : φ ≠ 0) :
    (φ : PowerSeries ℚ).order.toNat ∈ curveSemigroup n := by
  have hps : (φ : PowerSeries ℚ) ≠ 0 := fun h0 ↦ hφ (Subtype.ext h0)
  have hne : PowerSeries.coeff (φ : PowerSeries ℚ).order.toNat (φ : PowerSeries ℚ) ≠ 0 :=
    PowerSeries.coeff_order hps
  by_contra hnot
  exact hne (mem_curveSubalgebra_iff.mp φ.2 _ hnot)

private lemma order_sum_eq_of_unique_lt {ι : Type*} (s : Finset ι)
    (f : ι → PowerSeries ℚ) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hmin : ∀ i ∈ s, i ≠ i₀ → (f i₀).order < (f i).order) :
    (∑ i ∈ s, f i).order = (f i₀).order := by
  classical
  have hle_sum : (f i₀).order ≤ (∑ i ∈ s, f i).order := by
    refine PowerSeries.le_order _ _ fun m hm ↦ ?_
    rw [map_sum, Finset.sum_eq_zero]
    intro i hi
    have hlt : (m : ℕ∞) < (f i).order := by
      by_cases hEq : i = i₀
      · subst hEq; exact hm
      · exact lt_of_lt_of_le hm (hmin i hi hEq).le
    exact PowerSeries.coeff_of_lt_order m hlt
  cases hord : (f i₀).order with
  | top =>
    have htop : (f i₀).order = ⊤ := hord
    exact le_antisymm le_top (htop ▸ hle_sum)
  | coe k =>
    have hfi₀_ne : f i₀ ≠ 0 := fun h0 ↦ by
      rw [h0, PowerSeries.order_zero] at hord
      exact WithTop.top_ne_coe hord
    have hcoeff_sum : PowerSeries.coeff k (∑ i ∈ s, f i) = PowerSeries.coeff k (f i₀) := by
      rw [map_sum, Finset.sum_eq_single i₀]
      · intro i hi hne
        have hlt : (k : ℕ∞) < (f i).order := by
          rw [← hord]
          exact hmin i hi hne
        exact PowerSeries.coeff_of_lt_order k hlt
      · intro hnot
        exact absurd hi₀ hnot
    have hk_eq : (f i₀).order.toNat = k := by rw [hord]; rfl
    have hcoeff_ne : PowerSeries.coeff k (∑ i ∈ s, f i) ≠ 0 := by
      rw [hcoeff_sum, ← hk_eq]
      exact PowerSeries.coeff_order hfi₀_ne
    have hsum_le : (∑ i ∈ s, f i).order ≤ k := PowerSeries.order_le k hcoeff_ne
    have hle_sum' : (k : ℕ∞) ≤ (∑ i ∈ s, f i).order := by simpa [hord] using hle_sum
    exact le_antisymm hsum_le hle_sum'

private lemma notMem_cutQ_coe_iff (U : Ultrafilter CurveIndex)
    (a : (n : CurveIndex) → curveDomain n.1) :
    (a : curveUltraproduct U) ∉ cutQ U ↔
      ∀ η : ℝ, 0 < η → ∀ᶠ n in (U : Filter CurveIndex),
        WithTop.map Nat.cast (a n : PowerSeries ℚ).order ≤ WithTop.some (η * (n.1 : ℝ) ^ 2) := by
  rw [mem_cutQ_coe_iff]
  push Not
  constructor
  · intro h η hη
    exact h η hη
  · intro h η hη
    exact h η hη

private lemma natCast_order_le_of_withTop_le {φ : PowerSeries ℚ} {M : ℝ}
    (h : WithTop.map Nat.cast φ.order ≤ WithTop.some M) :
    φ ≠ 0 ∧ (φ.order.toNat : ℝ) ≤ M := by
  cases hord : φ.order with
  | top =>
    have htop : (WithTop.map Nat.cast φ.order : WithTop ℝ) = ⊤ := by rw [hord]; rfl
    rw [htop] at h
    exact absurd h (not_le_of_gt (WithTop.coe_lt_top M))
  | coe e =>
    have hne : φ ≠ 0 := fun h0 ↦ by
      rw [h0, PowerSeries.order_zero] at hord
      exact WithTop.top_ne_coe hord
    have hmap : (WithTop.map Nat.cast φ.order : WithTop ℝ) = WithTop.some (e : ℝ) := by
      rw [hord]
      exact WithTop.map_natCast e
    rw [hmap, WithTop.coe_le_coe] at h
    have hto : φ.order.toNat = e := by rw [hord]; rfl
    exact ⟨hne, hto ▸ h⟩

/-- Cleared-denominator relation in $A$ (`\eqref{eq:error}`): if $f \in R[T]$ vanishes at $z$ and
$s \in A$, $b_i \in A$ satisfy $c_i \bar s = \bar b_i$ in $R$ for $0 \le i \le d$
($\deg f \le d$), then $h = \sum_{i=0}^d b_i v^i u^{d-i} \in P$. -/
theorem sum_mul_elemV_pow_elemU_pow_mem_cutP (U : Ultrafilter CurveIndex)
    {F : Type*} [Field F] [Algebra (counterexampleRing U) F]
    [IsFractionRing (counterexampleRing U) F]
    {f : (counterexampleRing U)[X]} (hf : Polynomial.aeval (obstructionElem U F) f = 0)
    {d : ℕ} (hd : f.natDegree ≤ d) (s : curveUltraproduct U) (b : ℕ → curveUltraproduct U)
    (hb : ∀ i ∈ Finset.range (d + 1),
      f.coeff i * algebraMap (quotDomain U) (counterexampleRing U)
        (Ideal.Quotient.mk (cutP U) s) =
        algebraMap (quotDomain U) (counterexampleRing U) (Ideal.Quotient.mk (cutP U) (b i))) :
    (∑ i ∈ Finset.range (d + 1), b i * elemV U ^ i * elemU U ^ (d - i)) ∈ cutP U := by
  let R := counterexampleRing U
  let qmk := Ideal.Quotient.mk (cutP U)
  let h := ∑ i ∈ Finset.range (d + 1), b i * elemV U ^ i * elemU U ^ (d - i)
  have hf_sum : ∑ i ∈ Finset.range (d + 1),
      algebraMap R F (f.coeff i) * (obstructionElem U F) ^ i = 0 := by
    rw [← hf, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hd)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def]
  have huF : algebraMap R F (elemUBar U) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr (elemUBar_ne_zero U)
  have hterm : ∀ i ∈ Finset.range (d + 1),
      algebraMap R F (algebraMap (quotDomain U) R
        (qmk (b i * elemV U ^ i * elemU U ^ (d - i)))) =
        algebraMap R F (algebraMap (quotDomain U) R (qmk s)) *
          (algebraMap R F (elemUBar U)) ^ d *
          (algebraMap R F (f.coeff i) * (obstructionElem U F) ^ i) := by
    intro i hi
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hbi : algebraMap R F (f.coeff i) *
        algebraMap R F (algebraMap (quotDomain U) R (qmk s)) =
        algebraMap R F (algebraMap (quotDomain U) R (qmk (b i))) := by
      rw [← map_mul, hb i hi]
    simp only [map_mul, map_pow]
    rw [← elemVBar_def, ← elemUBar_def, ← hbi, obstructionElem_def, div_pow]
    have hpow_split : (algebraMap R F (elemUBar U)) ^ d =
        (algebraMap R F (elemUBar U)) ^ i * (algebraMap R F (elemUBar U)) ^ (d - i) := by
      rw [← pow_add, Nat.add_sub_of_le hi_le]
    have hpow_ne : (algebraMap R F (elemUBar U)) ^ i ≠ 0 := pow_ne_zero i huF
    rw [hpow_split]
    dsimp only [R] at hpow_ne ⊢
    field_simp [hpow_ne]
  have hF_zero :
      algebraMap R F (algebraMap (quotDomain U) R (qmk h)) = 0 := by
    have hsum_eq :
        algebraMap R F (algebraMap (quotDomain U) R (qmk h)) =
          ∑ i ∈ Finset.range (d + 1),
            algebraMap R F (algebraMap (quotDomain U) R
              (qmk (b i * elemV U ^ i * elemU U ^ (d - i)))) := by
      simp only [h, map_sum]
    have hsum_eq2 :
        (∑ i ∈ Finset.range (d + 1),
          algebraMap R F (algebraMap (quotDomain U) R
            (qmk (b i * elemV U ^ i * elemU U ^ (d - i))))) =
          algebraMap R F (algebraMap (quotDomain U) R (qmk s)) *
            (algebraMap R F (elemUBar U)) ^ d *
            ∑ i ∈ Finset.range (d + 1),
              algebraMap R F (f.coeff i) * (obstructionElem U F) ^ i := by
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    rw [hsum_eq, hsum_eq2, hf_sum, mul_zero]
  have hR_zero : algebraMap (quotDomain U) R (qmk h) = 0 :=
    IsFractionRing.injective R F (hF_zero.trans (map_zero _).symm)
  have hQ_zero : qmk h = 0 :=
    IsLocalization.injective R (primeQBar U).primeCompl_le_nonZeroDivisors
      (hR_zero.trans (map_zero _).symm)
  exact Ideal.Quotient.eq_zero_iff_mem.mp hQ_zero

/-- **Order separation (`lem:separation`, first assertion)**: along any free ultrafilter $U$,
every polynomial $f \in R[T]$ vanishing at $z = \bar v / \bar u \in F$ has all coefficients in the
maximal ideal $\mathfrak{m}$ of $R$. -/
theorem coeff_mem_maximalIdeal_of_aeval_obstructionElem_eq_zero
    {U : Ultrafilter CurveIndex} (hU : U.IsFree) {F : Type*} [Field F]
    [Algebra (counterexampleRing U) F] [IsFractionRing (counterexampleRing U) F]
    {f : (counterexampleRing U)[X]} (hf : Polynomial.aeval (obstructionElem U F) f = 0)
    (i : ℕ) :
    f.coeff i ∈ IsLocalRing.maximalIdeal (counterexampleRing U) := by
  classical
  let R := counterexampleRing U
  let qmk := Ideal.Quotient.mk (cutP U)
  by_contra hnot_mem
  have hd_pos : 1 ≤ f.natDegree := by
    by_contra! h0
    have hd0 : f.natDegree = 0 := by omega
    have hfC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hcoeff0 : f.coeff 0 = 0 := by
      apply IsFractionRing.injective R F
      have hfa : Polynomial.aeval (obstructionElem U F) (Polynomial.C (f.coeff 0)) = 0 :=
        hfC ▸ hf
      rw [Polynomial.aeval_C] at hfa
      exact hfa.trans (map_zero _).symm
    by_cases hi0 : i = 0
    · subst hi0
      rw [hcoeff0] at hnot_mem
      exact hnot_mem (IsLocalRing.maximalIdeal R).zero_mem
    · rw [hfC, Polynomial.coeff_C_of_ne_zero hi0] at hnot_mem
      exact hnot_mem (IsLocalRing.maximalIdeal R).zero_mem
  let d := f.natDegree
  have hsurj : ∀ k : ℕ, ∃ (b' : quotDomain U) (s' : (primeQBar U).primeCompl),
      f.coeff k * algebraMap (quotDomain U) R s'.1 = algebraMap (quotDomain U) R b' := by
    intro k
    obtain ⟨⟨b', s'⟩, hks⟩ := IsLocalization.surj (primeQBar U).primeCompl (f.coeff k)
    exact ⟨b', s', hks⟩
  choose b' s' hbs' using hsurj
  let S : (primeQBar U).primeCompl := ∏ k ∈ Finset.range (d + 1), s' k
  have hS_ex : ∃ s : curveUltraproduct U, qmk s = S.1 := Ideal.Quotient.mk_surjective S.1
  obtain ⟨s, hs_eq⟩ := hS_ex
  have hs_notMem : s ∉ cutQ U := by
    intro hsQ
    exact S.2 (hs_eq ▸ (mem_primeQBar_mk_iff U s).mpr hsQ)
  have hbk_ex : ∀ k : ℕ, ∃ b : curveUltraproduct U,
      qmk b = b' k * ∏ j ∈ (Finset.range (d + 1)).erase k, (s' j).1 :=
    fun k ↦ Ideal.Quotient.mk_surjective _
  choose b hb_eq using hbk_ex
  have hb_rel : ∀ k ∈ Finset.range (d + 1),
      f.coeff k * algebraMap (quotDomain U) R (qmk s) =
        algebraMap (quotDomain U) R (qmk (b k)) := by
    intro k hk
    have hprod_S : S.1 = (s' k).1 * ∏ j ∈ (Finset.range (d + 1)).erase k, (s' j).1 := by
      have hS_prod : S.1 = ∏ j ∈ Finset.range (d + 1), (s' j).1 := by
        dsimp only [S]
        exact map_prod (primeQBar U).primeCompl.subtype s' (Finset.range (d + 1))
      rw [hS_prod]
      exact (Finset.mul_prod_erase (Finset.range (d + 1)) (fun j ↦ (s' j).1) hk).symm
    rw [hs_eq, hb_eq k, hprod_S, map_mul, map_mul, ← mul_assoc, hbs' k]
  let J : Finset ℕ := (Finset.range (d + 1)).filter (fun k ↦ b k ∉ cutQ U)
  have hJ : J.Nonempty := by
    by_contra hJ_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hJ_empty
    have hallQ : ∀ k ∈ Finset.range (d + 1), b k ∈ cutQ U := by
      intro k hk
      by_contra hkQ
      have hmem : k ∈ J := Finset.mem_filter.mpr ⟨hk, hkQ⟩
      rw [hJ_empty] at hmem
      exact Finset.notMem_empty k hmem
    have hcoeff_m : ∀ k : ℕ, f.coeff k ∈ IsLocalRing.maximalIdeal R := by
      intro k
      by_cases hk : k ≤ d
      · have hk_range : k ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
        have hbk_m : algebraMap (quotDomain U) R (qmk (b k)) ∈ IsLocalRing.maximalIdeal R := by
          rw [maximalIdeal_counterexampleRing]
          exact Ideal.mem_map_of_mem _ ((mem_primeQBar_mk_iff U (b k)).mpr (hallQ k hk_range))
        have hs_unit : IsUnit (algebraMap (quotDomain U) R (qmk s)) := by
          rw [hs_eq]
          exact IsLocalization.map_units R S
        obtain ⟨u, hu⟩ := hs_unit
        have hcoeff_eq : f.coeff k = algebraMap (quotDomain U) R (qmk (b k)) * (u⁻¹ : Rˣ).1 := by
          calc f.coeff k = f.coeff k * ((u : Rˣ).1 * (u⁻¹ : Rˣ).1) := by simp
            _ = (f.coeff k * algebraMap (quotDomain U) R (qmk s)) * (u⁻¹ : Rˣ).1 := by
                rw [hu, mul_assoc]
            _ = algebraMap (quotDomain U) R (qmk (b k)) * (u⁻¹ : Rˣ).1 := by
                rw [hb_rel k hk_range]
        rw [hcoeff_eq]
        exact (IsLocalRing.maximalIdeal R).mul_mem_right _ hbk_m
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]
        exact (IsLocalRing.maximalIdeal R).zero_mem
    exact hnot_mem (hcoeff_m i)
  have hh_mem :
      (∑ k ∈ Finset.range (d + 1), b k * elemV U ^ k * elemU U ^ (d - k)) ∈ cutP U :=
    sum_mul_elemV_pow_elemU_pow_mem_cutP U hf le_rfl s b hb_rel
  have hbRep_ex : ∀ k : ℕ, ∃ rep : (n : CurveIndex) → curveDomain n.1,
      (rep : curveUltraproduct U) = b k :=
    fun k ↦ Product.inductionOn (b k) fun rep ↦ ⟨rep, rfl⟩
  choose bRep hbRep using hbRep_ex
  let uRep : (n : CurveIndex) → curveDomain n.1 := fun n ↦
    ⟨(PowerSeries.X : PowerSeries ℚ) ^ (n.1 ^ 2),
      X_pow_mem_curveSubalgebra_of_mem (mem_curveSemigroup_of_sq_le le_rfl)⟩
  let vRep : (n : CurveIndex) → curveDomain n.1 := fun n ↦
    ⟨(PowerSeries.X : PowerSeries ℚ) ^ (n.1 ^ 2 + shiftExp n.1),
      X_pow_mem_curveSubalgebra_of_mem (mem_curveSemigroup_of_sq_le (Nat.le_add_right _ _))⟩
  let hRep : (n : CurveIndex) → curveDomain n.1 :=
    ∑ k ∈ Finset.range (d + 1), bRep k * vRep ^ k * uRep ^ (d - k)
  have hh_eq : (hRep : curveUltraproduct U) =
      ∑ k ∈ Finset.range (d + 1), b k * elemV U ^ k * elemU U ^ (d - k) := by
    have hu_eq : (uRep : curveUltraproduct U) = elemU U := (elemU_def U).symm
    have hv_eq : (vRep : curveUltraproduct U) = elemV U := (elemV_def U).symm
    simp only [hRep, Product.coe_sum, Product.coe_mul, Product.coe_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hbRep k, hu_eq, hv_eq]
  have hh_cutP : ∀ C : ℕ, 1 ≤ C → ∀ᶠ n in (U : Filter CurveIndex),
      ((C * n.1 ^ 2 : ℕ) : ℕ∞) < (hRep n : PowerSeries ℚ).order :=
    (mem_cutP_coe_iff U hRep).mp (hh_eq ▸ hh_mem)
  let Jc : Finset ℕ := Finset.range (d + 1) \ J
  have hJc_eps : ∀ k ∈ Jc, ∃ εk : ℝ, 0 < εk ∧ ∀ᶠ n in (U : Filter CurveIndex),
      WithTop.some (εk * (n.1 : ℝ) ^ 2) <
        WithTop.map Nat.cast (bRep k n : PowerSeries ℚ).order := by
    intro k hk
    have hk_mem : k ∈ Finset.range (d + 1) := (Finset.mem_sdiff.mp hk).1
    have hk_notJ : k ∉ J := (Finset.mem_sdiff.mp hk).2
    have hbkQ : b k ∈ cutQ U := by
      by_contra hnotQ
      exact hk_notJ (Finset.mem_filter.mpr ⟨hk_mem, hnotQ⟩)
    rw [← hbRep k, mem_cutQ_coe_iff] at hbkQ
    exact hbkQ
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ∀ k ∈ Jc, ∀ᶠ n in (U : Filter CurveIndex),
      WithTop.some (ε * (n.1 : ℝ) ^ 2) <
        WithTop.map Nat.cast (bRep k n : PowerSeries ℚ).order := by
    by_cases hJc : Jc.Nonempty
    · choose εk hεk_pos hεk_ev using fun k (hk : k ∈ Jc) ↦ hJc_eps k hk
      let ε : ℝ := Jc.inf' hJc fun k ↦ if hk : k ∈ Jc then εk k hk else 1
      have hε_pos : 0 < ε := by
        rw [Finset.lt_inf'_iff]
        intro k hk
        simp only [dite_eq_left hk]
        exact hεk_pos k hk
      refine ⟨ε, hε_pos, fun k hk ↦ ?_⟩
      have hε_le : ε ≤ εk k hk := by
        have hle := Finset.inf'_le (fun m ↦ if hm : m ∈ Jc then εk m hm else 1) hk
        simpa [hk] using hle
      filter_upwards [hεk_ev k hk] with n hn
      have hle_wt : WithTop.some (ε * (n.1 : ℝ) ^ 2) ≤
          WithTop.some (εk k hk * (n.1 : ℝ) ^ 2) :=
        WithTop.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hε_le (sq_nonneg _))
      exact lt_of_le_of_lt hle_wt hn
    · refine ⟨1, zero_lt_one, fun k hk ↦ absurd ⟨k, hk⟩ hJc⟩
  obtain ⟨ε, hε_pos, hε_ev⟩ := hε_ex
  let K : Finset ℕ := Finset.Icc 1 d
  have hK : K.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hd_pos⟩⟩
  let δ : ℝ := K.inf' hK fun k ↦ intFracGap ((k : ℝ) * alphaIrr)
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro k hk
    have hk_pos : k ≠ 0 := by
      have hk1 := (Finset.mem_Icc.mp hk).1
      omega
    have hirr : Irrational ((k : ℝ) * alphaIrr) := irrational_alphaIrr.natCast_mul hk_pos
    exact intFracGap_pos fun ⟨m, hm⟩ ↦ hirr.ne_int m hm.symm
  let η : ℝ := min (min (ε / 4) (δ / 4)) (1 / 4) / 2
  have hη_pos : 0 < η := by positivity
  have hη_lt_eps : η < ε / 4 := by
    have h1 : η < min (min (ε / 4) (δ / 4)) (1 / 4) := half_lt_self (by positivity)
    exact lt_of_lt_of_le h1 (le_trans (min_le_left _ _) (min_le_left _ _))
  have hη_lt_delta : η < δ / 4 := by
    have h1 : η < min (min (ε / 4) (δ / 4)) (1 / 4) := half_lt_self (by positivity)
    exact lt_of_lt_of_le h1 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hη_lt_quarter : η < 1 / 4 := by
    have h1 : η < min (min (ε / 4) (δ / 4)) (1 / 4) := half_lt_self (by positivity)
    exact lt_of_lt_of_le h1 (min_le_right _ _)
  let μ : ℝ := min (δ / 4) η
  have hμ_pos : 0 < μ := lt_min (by positivity) hη_pos
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((d : ℝ) / μ)
  have hev_N : ∀ᶠ n in (U : Filter CurveIndex), N ≤ n.1 := isFree_eventually_le_val hU N
  have hev_J : ∀ᶠ n in (U : Filter CurveIndex), ∀ k ∈ J,
      WithTop.map Nat.cast (bRep k n : PowerSeries ℚ).order ≤
        WithTop.some (η * (n.1 : ℝ) ^ 2) := by
    rw [Filter.eventually_all_finset]
    intro k hk
    have hbk_notQ : (bRep k : curveUltraproduct U) ∉ cutQ U := by
      rw [hbRep k]
      exact (Finset.mem_filter.mp hk).2
    exact (notMem_cutQ_coe_iff U (bRep k)).mp hbk_notQ η hη_pos
  have hev_Jc : ∀ᶠ n in (U : Filter CurveIndex), ∀ k ∈ Jc,
      WithTop.some (ε * (n.1 : ℝ) ^ 2) <
        WithTop.map Nat.cast (bRep k n : PowerSeries ℚ).order := by
    rw [Filter.eventually_all_finset]
    intro k hk
    exact hε_ev k hk
  have hev_h : ∀ᶠ n in (U : Filter CurveIndex),
      (((d + 1) * n.1 ^ 2 : ℕ) : ℕ∞) < (hRep n : PowerSeries ℚ).order :=
    hh_cutP (d + 1) (Nat.le_add_left 1 d)
  obtain ⟨n, hnN, hnJ, hnJc, hnh⟩ :=
    (hev_N.and (hev_J.and (hev_Jc.and hev_h))).exists
  have hn_pos : 0 < n.1 := by have := n.2; omega
  have hdn_lt_μ : (d : ℝ) / (n.1 : ℝ) < μ := by
    have hn_real : (0 : ℝ) < n.1 := Nat.cast_pos.mpr hn_pos
    have hN_lt_n : (d : ℝ) / μ < (n.1 : ℝ) := lt_of_lt_of_le hN_gt (Nat.cast_le.mpr hnN)
    exact (div_lt_iff₀ hn_real).mpr ((div_lt_iff₀ hμ_pos).mp hN_lt_n |>.trans_eq (mul_comm _ _))
  have hdn_lt_delta : (d : ℝ) / (n.1 : ℝ) < δ / 4 := lt_of_lt_of_le hdn_lt_μ (min_le_left _ _)
  have hdn_lt_eta : (d : ℝ) / (n.1 : ℝ) < η := lt_of_lt_of_le hdn_lt_μ (min_le_right _ _)
  let e : ℕ → ℕ := fun k ↦ (bRep k n : PowerSeries ℚ).order.toNat
  have he_spec : ∀ k ∈ J, (bRep k n : curveDomain n.1) ≠ 0 ∧ (e k : ℝ) ≤ η * (n.1 : ℝ) ^ 2 := by
    intro k hk
    obtain ⟨hne, hle⟩ := natCast_order_le_of_withTop_le (hnJ k hk)
    exact ⟨fun h0 ↦ hne (congrArg Subtype.val h0), hle⟩
  have he_ord : ∀ k ∈ J, (bRep k n : PowerSeries ℚ).order = (e k : ℕ∞) := fun k hk ↦ by
    have hps_ne : (bRep k n : PowerSeries ℚ) ≠ 0 := fun h0 ↦ (he_spec k hk).1 (Subtype.ext h0)
    exact (PowerSeries.coe_toNat_order hps_ne).symm
  have he_inj : Set.InjOn (fun k ↦ e k + k * shiftExp n.1) (J : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    by_contra hne
    have hk₁_le : k₁ ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk₁).1)
    have hk₂_le : k₂ ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk₂).1)
    have hsep_lt : ∀ {a b : ℕ}, a ∈ J → b ∈ J → b < a →
        e a + a * shiftExp n.1 = e b + b * shiftExp n.1 → False := by
      intro a b ha hb hba hab_eq
      have ha_le : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      have hsem_a : e a ∈ curveSemigroup n.1 := order_toNat_mem_curveSemigroup (he_spec a ha).1
      have hsem_b : e b ∈ curveSemigroup n.1 := order_toNat_mem_curveSemigroup (he_spec b hb).1
      let qa := e a / n.1
      let ra := e a % n.1
      let qb := e b / n.1
      let rb := e b % n.1
      have hra_le : ra ≤ qa := mod_le_div_of_mem_curveSemigroup hn_pos hsem_a
      have hrb_le : rb ≤ qb := mod_le_div_of_mem_curveSemigroup hn_pos hsem_b
      have hda_eq : qa * n.1 + ra = e a := Nat.div_add_mod' (e a) n.1
      have hdb_eq : qb * n.1 + rb = e b := Nat.div_add_mod' (e b) n.1
      have hn_real : (0 : ℝ) < n.1 := Nat.cast_pos.mpr hn_pos
      have hqa_bound : (qa : ℝ) / n.1 ≤ η := by
        have h1 : (qa : ℝ) * n.1 ≤ (e a : ℝ) := by
          have : qa * n.1 ≤ e a := by omega
          exact_mod_cast this
        rw [div_le_iff₀ hn_real]
        calc (qa : ℝ) ≤ (e a : ℝ) / n.1 := (le_div_iff₀ hn_real).mpr h1
          _ ≤ (η * (n.1 : ℝ) ^ 2) / n.1 := div_le_div_of_nonneg_right (he_spec a ha).2 hn_real.le
          _ = η * n.1 := by field_simp [hn_real.ne']
      have hqb_bound : (qb : ℝ) / n.1 ≤ η := by
        have h1 : (qb : ℝ) * n.1 ≤ (e b : ℝ) := by
          have : qb * n.1 ≤ e b := by omega
          exact_mod_cast this
        rw [div_le_iff₀ hn_real]
        calc (qb : ℝ) ≤ (e b : ℝ) / n.1 := (le_div_iff₀ hn_real).mpr h1
          _ ≤ (η * (n.1 : ℝ) ^ 2) / n.1 := div_le_div_of_nonneg_right (he_spec b hb).2 hn_real.le
          _ = η * n.1 := by field_simp [hn_real.ne']
      have hra_bound : (ra : ℝ) / n.1 ≤ η :=
        le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hra_le) hn_real.le) hqa_bound
      have hrb_bound : (rb : ℝ) / n.1 ≤ η :=
        le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hrb_le) hn_real.le) hqb_bound
      let diff : ℕ := a - b
      have hdiff_mem : diff ∈ K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hδ_le : δ ≤ intFracGap ((diff : ℝ) * alphaIrr) := Finset.inf'_le _ hdiff_mem
      have hdiff_eq : a = b + diff := by omega
      have hid_real :
          (qa : ℝ) * n.1 + ra + diff * (shiftExp n.1 : ℝ) = (qb : ℝ) * n.1 + rb := by
        have hid_nat : qa * n.1 + ra + diff * shiftExp n.1 = qb * n.1 + rb := by
          have hadd := hab_eq
          rw [← hda_eq, ← hdb_eq, hdiff_eq, Nat.add_mul] at hadd
          omega
        exact_mod_cast hid_nat
      have happrox :
          (diff : ℝ) * alphaIrr - ((qb : ℤ) - (qa : ℤ) : ℤ) =
            ((rb : ℝ) - (ra : ℝ)) / n.1 +
              (diff : ℝ) * (alphaIrr - (shiftExp n.1 : ℝ) / n.1) := by
        push_cast
        have h1 : (diff : ℝ) * (shiftExp n.1 : ℝ) / n.1 - ((qb : ℝ) - (qa : ℝ)) =
            ((rb : ℝ) - (ra : ℝ)) / n.1 := by
          field_simp [hn_real.ne']
          linarith
        rw [← h1]
        ring
      have hrem_abs : |((rb : ℝ) - (ra : ℝ)) / n.1| ≤ η := by
        rw [abs_le]
        constructor
        · have : 0 ≤ (rb : ℝ) / n.1 := by positivity
          linarith [show (rb : ℝ) / n.1 - (ra : ℝ) / n.1 = ((rb : ℝ) - (ra : ℝ)) / n.1 by ring]
        · have : 0 ≤ (ra : ℝ) / n.1 := by positivity
          linarith [show (rb : ℝ) / n.1 - (ra : ℝ) / n.1 = ((rb : ℝ) - (ra : ℝ)) / n.1 by ring]
      have hslope_abs : |(diff : ℝ) * (alphaIrr - (shiftExp n.1 : ℝ) / n.1)| < (d : ℝ) / n.1 := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg diff)]
        have hdiff_pos : (0 : ℝ) < diff := Nat.cast_pos.mpr (by omega)
        have hdiff_le : (diff : ℝ) ≤ d := by exact_mod_cast (by omega : diff ≤ d)
        calc (diff : ℝ) * |alphaIrr - (shiftExp n.1 : ℝ) / n.1|
            < (diff : ℝ) * ((1 : ℝ) / n.1) :=
              mul_lt_mul_of_pos_left (abs_alphaIrr_sub_shiftExp_div_lt hn_pos) hdiff_pos
          _ ≤ (d : ℝ) * ((1 : ℝ) / n.1) :=
              mul_le_mul_of_nonneg_right hdiff_le (by positivity)
          _ = (d : ℝ) / n.1 := by ring
      have hgap_lt : intFracGap ((diff : ℝ) * alphaIrr) < δ / 2 := by
        calc intFracGap ((diff : ℝ) * alphaIrr)
            ≤ |(diff : ℝ) * alphaIrr - (((qb : ℤ) - (qa : ℤ) : ℤ) : ℝ)| :=
              intFracGap_le_abs_sub _ _
          _ = |((rb : ℝ) - (ra : ℝ)) / n.1 +
                (diff : ℝ) * (alphaIrr - (shiftExp n.1 : ℝ) / n.1)| := by rw [happrox]
          _ ≤ |((rb : ℝ) - (ra : ℝ)) / n.1| +
                |(diff : ℝ) * (alphaIrr - (shiftExp n.1 : ℝ) / n.1)| := abs_add_le _ _
          _ < η + (d : ℝ) / n.1 := add_lt_add_of_le_of_lt hrem_abs hslope_abs
          _ < δ / 4 + δ / 4 := add_lt_add hη_lt_delta hdn_lt_delta
          _ = δ / 2 := by ring
      linarith
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact hsep_lt hk₂ hk₁ hlt heq.symm
    · exact hne rfl
    · exact hsep_lt hk₁ hk₂ hgt heq
  obtain ⟨i₀, hi₀, hi₀_min⟩ := Finset.exists_min_image J (fun k ↦ e k + k * shiftExp n.1) hJ
  let gTerm : ℕ → PowerSeries ℚ := fun k ↦
    (bRep k n : PowerSeries ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ (k * shiftExp n.1)
  have hi₀_bound : (e i₀ + i₀ * shiftExp n.1 : ℝ) < 2 * η * (n.1 : ℝ) ^ 2 := by
    have hi₀_le : i₀ ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi₀).1)
    have hn_real : (0 : ℝ) < n.1 := Nat.cast_pos.mpr hn_pos
    have hterm1 : (e i₀ : ℝ) ≤ η * (n.1 : ℝ) ^ 2 := (he_spec i₀ hi₀).2
    have hterm2 : (i₀ * shiftExp n.1 : ℝ) < η * (n.1 : ℝ) ^ 2 := by
      have hi₀_real : (i₀ : ℝ) ≤ d := Nat.cast_le.mpr hi₀_le
      have hs_le : (shiftExp n.1 : ℝ) ≤ n.1 := Nat.cast_le.mpr (shiftExp_le_self n.1)
      calc (i₀ : ℝ) * (shiftExp n.1 : ℝ) ≤ (d : ℝ) * n.1 :=
            mul_le_mul hi₀_real hs_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ = ((d : ℝ) / n.1) * (n.1 : ℝ) ^ 2 := by field_simp [hn_real.ne']
        _ < η * (n.1 : ℝ) ^ 2 := mul_lt_mul_of_pos_right hdn_lt_eta (sq_pos_of_pos hn_real)
    linarith
  have hgTerm_ord_J : ∀ k ∈ J, (gTerm k).order = ((e k + k * shiftExp n.1 : ℕ) : ℕ∞) := by
    intro k hk
    simp only [gTerm, PowerSeries.order_mul, PowerSeries.order_X_pow, he_ord k hk, ← Nat.cast_add]
  have hgTerm_min : ∀ k ∈ Finset.range (d + 1), k ≠ i₀ → (gTerm i₀).order < (gTerm k).order := by
    intro k hk hne
    rw [hgTerm_ord_J i₀ hi₀]
    by_cases hkJ : k ∈ J
    · rw [hgTerm_ord_J k hkJ, Nat.cast_lt]
      have hle := hi₀_min k hkJ
      have hneq : e i₀ + i₀ * shiftExp n.1 ≠ e k + k * shiftExp n.1 := fun h ↦
        hne (he_inj hkJ hi₀ h.symm)
      omega
    · have hkJc : k ∈ Jc := Finset.mem_sdiff.mpr ⟨hk, hkJ⟩
      have hbk_gt := hnJc k hkJc
      have hn2_pos : (0 : ℝ) < (n.1 : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hn_pos)
      have h2eta : 2 * η < ε := by linarith
      have hi₀_lt_eps : ((e i₀ + i₀ * shiftExp n.1 : ℕ) : ℝ) < ε * (n.1 : ℝ) ^ 2 := by
        push_cast
        calc (e i₀ : ℝ) + (i₀ : ℝ) * (shiftExp n.1 : ℝ) < 2 * η * (n.1 : ℝ) ^ 2 := hi₀_bound
          _ < ε * (n.1 : ℝ) ^ 2 := mul_lt_mul_of_pos_right h2eta hn2_pos
      have hlt_b : ((e i₀ + i₀ * shiftExp n.1 : ℕ) : ℕ∞) < (bRep k n : PowerSeries ℚ).order := by
        cases hord : (bRep k n : PowerSeries ℚ).order with
        | top => exact WithTop.coe_lt_top _
        | coe m =>
          have hmap :
              (WithTop.map Nat.cast (bRep k n : PowerSeries ℚ).order : WithTop ℝ) =
                WithTop.some (m : ℝ) := by
            rw [hord]
            exact WithTop.map_natCast m
          rw [hmap, WithTop.coe_lt_coe] at hbk_gt
          have hnat : e i₀ + i₀ * shiftExp n.1 < m :=
            Nat.cast_lt.mp (lt_trans hi₀_lt_eps hbk_gt)
          rw [Nat.cast_lt]
          exact hnat
      have hle_mul : (bRep k n : PowerSeries ℚ).order ≤ (gTerm k).order := by
        simp only [gTerm, PowerSeries.order_mul, PowerSeries.order_X_pow]
        exact le_add_of_nonneg_right zero_le
      exact lt_of_lt_of_le hlt_b hle_mul
  have hg_ord : (∑ k ∈ Finset.range (d + 1), gTerm k).order =
      ((e i₀ + i₀ * shiftExp n.1 : ℕ) : ℕ∞) := by
    rw [order_sum_eq_of_unique_lt (Finset.range (d + 1)) gTerm
      (Finset.mem_filter.mp hi₀).1 hgTerm_min]
    exact hgTerm_ord_J i₀ hi₀
  have hg_lt_sq : (∑ k ∈ Finset.range (d + 1), gTerm k).order < ((n.1 ^ 2 : ℕ) : ℕ∞) := by
    rw [hg_ord, Nat.cast_lt, ← Nat.cast_lt (α := ℝ)]
    have hn2_pos : (0 : ℝ) < (n.1 : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hn_pos)
    have h2eta : 2 * η < 1 := by linarith
    calc ((e i₀ + i₀ * shiftExp n.1 : ℕ) : ℝ) < 2 * η * (n.1 : ℝ) ^ 2 := by
          push_cast; exact hi₀_bound
      _ < 1 * (n.1 : ℝ) ^ 2 := mul_lt_mul_of_pos_right h2eta hn2_pos
      _ = ((n.1 ^ 2 : ℕ) : ℝ) := by push_cast; ring
  have hh_fac : (hRep n : PowerSeries ℚ) =
      (PowerSeries.X : PowerSeries ℚ) ^ (d * n.1 ^ 2) *
        ∑ k ∈ Finset.range (d + 1), gTerm k := by
    have hrep_sum : (hRep n : PowerSeries ℚ) = ∑ k ∈ Finset.range (d + 1),
        (bRep k n : PowerSeries ℚ) *
          ((PowerSeries.X : PowerSeries ℚ) ^ (n.1 ^ 2 + shiftExp n.1)) ^ k *
          ((PowerSeries.X : PowerSeries ℚ) ^ (n.1 ^ 2)) ^ (d - k) := by
      change ((curveSubalgebra ℚ n.1).val (hRep n)) = _
      dsimp only [hRep, uRep, vRep]
      rw [Finset.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Pi.mul_apply, Pi.pow_apply, map_mul, map_pow]
      rfl
    rw [hrep_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← pow_mul, ← pow_mul]
    have hexp : (n.1 ^ 2 + shiftExp n.1) * k + n.1 ^ 2 * (d - k) =
        d * n.1 ^ 2 + k * shiftExp n.1 := by
      have hk_mul : k * n.1 ^ 2 + (d - k) * n.1 ^ 2 = d * n.1 ^ 2 := by
        rw [← add_mul, Nat.add_sub_of_le hk_le]
      nlinarith
    simp only [gTerm]
    calc (bRep k n : PowerSeries ℚ) *
          (PowerSeries.X : PowerSeries ℚ) ^ ((n.1 ^ 2 + shiftExp n.1) * k) *
          (PowerSeries.X : PowerSeries ℚ) ^ (n.1 ^ 2 * (d - k))
        = (bRep k n : PowerSeries ℚ) *
            ((PowerSeries.X : PowerSeries ℚ) ^ ((n.1 ^ 2 + shiftExp n.1) * k) *
              (PowerSeries.X : PowerSeries ℚ) ^ (n.1 ^ 2 * (d - k))) := mul_assoc _ _ _
      _ = (bRep k n : PowerSeries ℚ) *
            (PowerSeries.X : PowerSeries ℚ) ^ (d * n.1 ^ 2 + k * shiftExp n.1) := by
          rw [← pow_add, hexp]
      _ = (PowerSeries.X : PowerSeries ℚ) ^ (d * n.1 ^ 2) *
            ((bRep k n : PowerSeries ℚ) *
              (PowerSeries.X : PowerSeries ℚ) ^ (k * shiftExp n.1)) := by
          rw [pow_add]
          ring
  have hh_lt : (hRep n : PowerSeries ℚ).order < (((d + 1) * n.1 ^ 2 : ℕ) : ℕ∞) := by
    rw [hh_fac, PowerSeries.order_mul, PowerSeries.order_X_pow]
    have hcast : (((d + 1) * n.1 ^ 2 : ℕ) : ℕ∞) =
        ((d * n.1 ^ 2 : ℕ) : ℕ∞) + ((n.1 ^ 2 : ℕ) : ℕ∞) := by
      rw [← Nat.cast_add, add_mul, one_mul]
    rw [hcast]
    exact WithTop.add_lt_add_left WithTop.coe_ne_top hg_lt_sq
  exact not_lt_of_gt hh_lt hnh

/-- Every polynomial in the evaluation kernel $\mathcal{H} = \ker(R[T] \to F)$, $T \mapsto z$,
has all coefficients in $\mathfrak{m}$, so $\mathcal{H} \le \mathfrak{m}[T]$. -/
theorem ker_aeval_obstructionElem_le_map_C
    {U : Ultrafilter CurveIndex} (hU : U.IsFree) {F : Type*} [Field F]
    [Algebra (counterexampleRing U) F] [IsFractionRing (counterexampleRing U) F] :
    RingHom.ker (Polynomial.aeval (obstructionElem U F) :
      (counterexampleRing U)[X] →ₐ[counterexampleRing U] F).toRingHom ≤
      (IsLocalRing.maximalIdeal (counterexampleRing U)).map Polynomial.C := by
  intro f hf
  rw [Ideal.mem_map_C_iff]
  exact coeff_mem_maximalIdeal_of_aeval_obstructionElem_eq_zero hU hf

end Separation

/-! ### Residue fiber $R[z] / \mathfrak{m} R[z] \cong (R / \mathfrak{m})[T]$ and
$\dim R[z] \ge 2$ -/

section FiberAndDimension

private noncomputable def evalToAdjoin {U : Ultrafilter CurveIndex} {F : Type*} [Field F]
    [Algebra (counterexampleRing U) F] :
    (counterexampleRing U)[X] →ₐ[counterexampleRing U]
      Algebra.adjoin (counterexampleRing U) ({obstructionElem U F} : Set F) :=
  Polynomial.aeval ⟨obstructionElem U F, obstructionElem_mem_adjoin U F⟩

private lemma coe_evalToAdjoin {U : Ultrafilter CurveIndex} {F : Type*} [Field F]
    [Algebra (counterexampleRing U) F] (f : (counterexampleRing U)[X]) :
    ((evalToAdjoin (U := U) (F := F) f :
      Algebra.adjoin (counterexampleRing U) ({obstructionElem U F} : Set F)) : F) =
      Polynomial.aeval (obstructionElem U F) f := by
  let R := counterexampleRing U
  let Rz := Algebra.adjoin R ({obstructionElem U F} : Set F)
  have hcomp : Rz.val.comp (evalToAdjoin (U := U) (F := F)) =
      Polynomial.aeval (obstructionElem U F) := by
    ext
    simp [evalToAdjoin]
  exact AlgHom.congr_fun hcomp f

private lemma ker_evalToAdjoin {U : Ultrafilter CurveIndex} {F : Type*} [Field F]
    [Algebra (counterexampleRing U) F] :
    RingHom.ker (evalToAdjoin (U := U) (F := F)).toRingHom =
      RingHom.ker (Polynomial.aeval (obstructionElem U F) :
        (counterexampleRing U)[X] →ₐ[counterexampleRing U] F).toRingHom := by
  ext f
  simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← coe_evalToAdjoin (U := U) (F := F) f]
  exact ⟨fun h ↦ by rw [h, ZeroMemClass.coe_zero], fun h ↦ Subtype.ext h⟩

/-- The extended ideal $\mathfrak{m} R[z]$ inside `Algebra.adjoin R {z}`. -/
noncomputable def maximalIdeal_ext_adjoinObstruction (U : Ultrafilter CurveIndex)
    (F : Type*) [Field F] [Algebra (counterexampleRing U) F] :
    Ideal (Algebra.adjoin (counterexampleRing U) ({obstructionElem U F} : Set F)) :=
  (IsLocalRing.maximalIdeal (counterexampleRing U)).map
    (algebraMap (counterexampleRing U)
      (Algebra.adjoin (counterexampleRing U) ({obstructionElem U F} : Set F)))

private lemma evalToAdjoin_surjective {U : Ultrafilter CurveIndex} {F : Type*} [Field F]
    [Algebra (counterexampleRing U) F] :
    Function.Surjective (evalToAdjoin (U := U) (F := F)).toRingHom :=
  aeval_obstructionElem_adjoin_surjective U F

private noncomputable def evalQuotEquiv {U : Ultrafilter CurveIndex} {F : Type*} [Field F]
    [Algebra (counterexampleRing U) F] :
    ((counterexampleRing U)[X] ⧸
      RingHom.ker (evalToAdjoin (U := U) (F := F)).toRingHom) ≃+*
      Algebra.adjoin (counterexampleRing U) ({obstructionElem U F} : Set F) :=
  RingHom.quotientKerEquivOfSurjective
    (evalToAdjoin_surjective (U := U) (F := F))

private noncomputable def adjoinToResiduePoly {U : Ultrafilter CurveIndex} (hU : U.IsFree)
    {F : Type*} [Field F] [Algebra (counterexampleRing U) F]
    [IsFractionRing (counterexampleRing U) F] :
    Algebra.adjoin (counterexampleRing U) ({obstructionElem U F} : Set F) →+*
      (counterexampleRing U ⧸ IsLocalRing.maximalIdeal (counterexampleRing U))[X] :=
  let qMap : (counterexampleRing U)[X] →+*
      (counterexampleRing U ⧸ IsLocalRing.maximalIdeal (counterexampleRing U))[X] :=
    Polynomial.mapRingHom
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (counterexampleRing U)))
  let hker_le : RingHom.ker (evalToAdjoin (U := U) (F := F)).toRingHom ≤ RingHom.ker qMap := by
    rw [Polynomial.ker_mapRingHom, Ideal.mk_ker]
    exact ker_evalToAdjoin.trans_le (ker_aeval_obstructionElem_le_map_C hU)
  let liftMap : ((counterexampleRing U)[X] ⧸
      RingHom.ker (evalToAdjoin (U := U) (F := F)).toRingHom) →+*
      (counterexampleRing U ⧸ IsLocalRing.maximalIdeal (counterexampleRing U))[X] :=
    Ideal.Quotient.lift (RingHom.ker (evalToAdjoin (U := U) (F := F)).toRingHom) qMap
      (fun _ hx ↦ RingHom.mem_ker.mp (hker_le hx))
  liftMap.comp (evalQuotEquiv (U := U) (F := F)).symm.toRingHom

private lemma adjoinToResiduePoly_comp_eval {U : Ultrafilter CurveIndex} (hU : U.IsFree)
    {F : Type*} [Field F] [Algebra (counterexampleRing U) F]
    [IsFractionRing (counterexampleRing U) F] (f : (counterexampleRing U)[X]) :
    adjoinToResiduePoly hU (evalToAdjoin (U := U) (F := F) f) =
      Polynomial.mapRingHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (counterexampleRing U)))
        f := by
  have he1 : (evalQuotEquiv (U := U) (F := F)).symm (evalToAdjoin (U := U) (F := F) f) =
      Ideal.Quotient.mk (RingHom.ker (evalToAdjoin (U := U) (F := F)).toRingHom) f := by
    refine (evalQuotEquiv (U := U) (F := F)).symm_apply_eq.mpr ?_
    change (evalToAdjoin (U := U) (F := F)).toRingHom f =
      RingHom.quotientKerEquivOfSurjective (evalToAdjoin_surjective (U := U) (F := F))
        (Ideal.Quotient.mk (RingHom.ker (evalToAdjoin (U := U) (F := F)).toRingHom) f)
    rw [RingHom.quotientKerEquivOfSurjective_apply_mk]
  dsimp only [adjoinToResiduePoly]
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  rw [he1, Ideal.Quotient.lift_mk]

private lemma adjoinToResiduePoly_surjective {U : Ultrafilter CurveIndex} (hU : U.IsFree)
    {F : Type*} [Field F] [Algebra (counterexampleRing U) F]
    [IsFractionRing (counterexampleRing U) F] :
    Function.Surjective (adjoinToResiduePoly (U := U) hU (F := F)) := by
  intro p
  obtain ⟨f, rfl⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective p
  exact ⟨evalToAdjoin (U := U) (F := F) f, adjoinToResiduePoly_comp_eval hU f⟩

private lemma ker_adjoinToResiduePoly {U : Ultrafilter CurveIndex} (hU : U.IsFree)
    {F : Type*} [Field F] [Algebra (counterexampleRing U) F]
    [IsFractionRing (counterexampleRing U) F] :
    RingHom.ker (adjoinToResiduePoly (U := U) hU (F := F)) =
      maximalIdeal_ext_adjoinObstruction U F := by
  let R := counterexampleRing U
  let m := IsLocalRing.maximalIdeal R
  let Rz := Algebra.adjoin R ({obstructionElem U F} : Set F)
  have hmap_eq :
      (m.map (Polynomial.C : R →+* R[X])).map (evalToAdjoin (U := U) (F := F)).toRingHom =
      maximalIdeal_ext_adjoinObstruction U F := by
    have hcomp : (evalToAdjoin (U := U) (F := F)).toRingHom.comp (Polynomial.C : R →+* R[X]) =
        algebraMap R Rz := by
      ext r
      simp [evalToAdjoin]
      rfl
    rw [Ideal.map_map, hcomp]
    rfl
  ext y
  obtain ⟨f, rfl⟩ := aeval_obstructionElem_adjoin_surjective U F y
  change adjoinToResiduePoly hU (evalToAdjoin (U := U) (F := F) f) = 0 ↔
    evalToAdjoin (U := U) (F := F) f ∈ maximalIdeal_ext_adjoinObstruction U F
  rw [adjoinToResiduePoly_comp_eval hU f, ← RingHom.mem_ker,
    Polynomial.ker_mapRingHom, Ideal.mk_ker, ← hmap_eq]
  constructor
  · intro hf
    exact Ideal.mem_map_of_mem _ hf
  · intro hf
    have hcomap :
        ((m.map (Polynomial.C : R →+* R[X])).map
          (evalToAdjoin (U := U) (F := F)).toRingHom).comap
          (evalToAdjoin (U := U) (F := F)).toRingHom =
          m.map (Polynomial.C : R →+* R[X]) := by
      refine le_antisymm (fun g hg ↦ ?_) Ideal.le_comap_map
      have hg' : (evalToAdjoin (U := U) (F := F)).toRingHom g ∈
          (m.map (Polynomial.C : R →+* R[X])).map
            (evalToAdjoin (U := U) (F := F)).toRingHom :=
        hg
      rw [Ideal.mem_map_iff_of_surjective (evalToAdjoin (U := U) (F := F)).toRingHom
        (evalToAdjoin_surjective (U := U) (F := F))] at hg'
      obtain ⟨k, hk, hkg⟩ := hg'
      have hdiff_ker : k - g ∈ RingHom.ker (evalToAdjoin (U := U) (F := F)).toRingHom := by
        rw [RingHom.mem_ker, map_sub, hkg, sub_self]
      have hdiff_m : k - g ∈ m.map (Polynomial.C : R →+* R[X]) :=
        (ker_evalToAdjoin.trans_le (ker_aeval_obstructionElem_le_map_C hU)) hdiff_ker
      simpa using Ideal.sub_mem _ hk hdiff_m
    rw [← hcomap, Ideal.mem_comap]
    exact hf

/-- **Fiber isomorphism (`lem:separation`)**: along any free ultrafilter $U$,
$R[z] / \mathfrak{m} R[z] \simeq (R / \mathfrak{m})[T]$. -/
noncomputable def adjoinObstructionQuotientEquiv {U : Ultrafilter CurveIndex} (hU : U.IsFree)
    (F : Type*) [Field F] [Algebra (counterexampleRing U) F]
    [IsFractionRing (counterexampleRing U) F] :
    (Algebra.adjoin (counterexampleRing U) ({obstructionElem U F} : Set F) ⧸
      maximalIdeal_ext_adjoinObstruction U F) ≃+*
      (counterexampleRing U ⧸ IsLocalRing.maximalIdeal (counterexampleRing U))[X] :=
  (Ideal.quotEquivOfEq (ker_adjoinToResiduePoly (U := U) hU (F := F)).symm).trans
    (RingHom.quotientKerEquivOfSurjective (adjoinToResiduePoly_surjective (U := U) hU (F := F)))

/-- Image of $r \in R$ under `adjoinObstructionQuotientEquiv` is the constant polynomial
`Polynomial.C (Ideal.Quotient.mk m r)`. -/
theorem adjoinObstructionQuotientEquiv_mk_algebraMap {U : Ultrafilter CurveIndex} (hU : U.IsFree)
    (F : Type*) [Field F] [Algebra (counterexampleRing U) F]
    [IsFractionRing (counterexampleRing U) F] (r : counterexampleRing U) :
    adjoinObstructionQuotientEquiv hU F
      (Ideal.Quotient.mk (maximalIdeal_ext_adjoinObstruction U F)
        (algebraMap (counterexampleRing U) _ r)) =
      Polynomial.C (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (counterexampleRing U)) r) := by
  have hev : (algebraMap (counterexampleRing U)
      (Algebra.adjoin (counterexampleRing U) ({obstructionElem U F} : Set F)) r) =
      evalToAdjoin (U := U) (F := F) (Polynomial.C r) := by
    simp [evalToAdjoin]
  rw [hev]
  dsimp only [adjoinObstructionQuotientEquiv]
  rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk, adjoinToResiduePoly_comp_eval hU]
  simp

/-- Simp-normal form for `adjoinObstructionQuotientEquiv_mk_algebraMap`. -/
@[simp]
theorem adjoinObstructionQuotientEquiv_algebraMap {U : Ultrafilter CurveIndex} (hU : U.IsFree)
    (F : Type*) [Field F] [Algebra (counterexampleRing U) F]
    [IsFractionRing (counterexampleRing U) F] (r : counterexampleRing U) :
    adjoinObstructionQuotientEquiv hU F
      (algebraMap (counterexampleRing U)
        (Algebra.adjoin (counterexampleRing U) ({obstructionElem U F} : Set F) ⧸
          maximalIdeal_ext_adjoinObstruction U F) r) =
      Polynomial.C (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (counterexampleRing U)) r) := by
  rw [← Ideal.Quotient.mk_algebraMap]
  exact adjoinObstructionQuotientEquiv_mk_algebraMap hU F r

/-- Image of $z \in R[z]$ under `adjoinObstructionQuotientEquiv` is the indeterminate
`Polynomial.X`. -/
@[simp]
theorem adjoinObstructionQuotientEquiv_mk_self {U : Ultrafilter CurveIndex} (hU : U.IsFree)
    (F : Type*) [Field F] [Algebra (counterexampleRing U) F]
    [IsFractionRing (counterexampleRing U) F] :
    adjoinObstructionQuotientEquiv hU F
      (Ideal.Quotient.mk (maximalIdeal_ext_adjoinObstruction U F)
        ⟨obstructionElem U F, obstructionElem_mem_adjoin U F⟩) =
      Polynomial.X := by
  have hev : (⟨obstructionElem U F, obstructionElem_mem_adjoin U F⟩ :
      Algebra.adjoin (counterexampleRing U) ({obstructionElem U F} : Set F)) =
      evalToAdjoin (U := U) (F := F) Polynomial.X := by
    simp [evalToAdjoin]
  rw [hev]
  dsimp only [adjoinObstructionQuotientEquiv]
  rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk, adjoinToResiduePoly_comp_eval hU]
  simp

/-- The extended ideal $\mathfrak{m} R[z]$ is prime in $R[z]$. -/
theorem isPrime_maximalIdeal_ext_adjoinObstruction {U : Ultrafilter CurveIndex} (hU : U.IsFree)
    (F : Type*) [Field F] [Algebra (counterexampleRing U) F]
    [IsFractionRing (counterexampleRing U) F] :
    (maximalIdeal_ext_adjoinObstruction U F).IsPrime := by
  rw [← ker_adjoinToResiduePoly (U := U) hU (F := F)]
  exact RingHom.ker_isPrime _

/-- The ideal $\mathfrak{m} R[z] + z R[z]$ is maximal (hence prime) in $R[z]$. -/
theorem isMaximal_maximalIdeal_ext_adjoinObstruction_sup_span {U : Ultrafilter CurveIndex}
    (hU : U.IsFree) (F : Type*) [Field F] [Algebra (counterexampleRing U) F]
    [IsFractionRing (counterexampleRing U) F] :
    (maximalIdeal_ext_adjoinObstruction U F ⊔
      Ideal.span {(⟨obstructionElem U F, obstructionElem_mem_adjoin U F⟩ :
        Algebra.adjoin (counterexampleRing U) ({obstructionElem U F} : Set F))}).IsMaximal := by
  let R := counterexampleRing U
  let m := IsLocalRing.maximalIdeal R
  have : m.IsMaximal := IsLocalRing.maximalIdeal.isMaximal R
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  let Rz := Algebra.adjoin R ({obstructionElem U F} : Set F)
  let zElt : Rz := ⟨obstructionElem U F, obstructionElem_mem_adjoin U F⟩
  let φ : Rz →+* R ⧸ m :=
    (Polynomial.evalRingHom (0 : R ⧸ m)).comp (adjoinToResiduePoly hU)
  have hφ_surj : Function.Surjective φ := by
    intro q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨algebraMap R Rz r, ?_⟩
    have hev : algebraMap R Rz r = evalToAdjoin (U := U) (F := F) (Polynomial.C r) := by
      simp [evalToAdjoin]
      rfl
    rw [hev]
    change Polynomial.eval 0 (adjoinToResiduePoly hU
      (evalToAdjoin (U := U) (F := F) (Polynomial.C r))) = _
    rw [adjoinToResiduePoly_comp_eval hU]
    simp
    rfl
  have hker : RingHom.ker φ = maximalIdeal_ext_adjoinObstruction U F ⊔ Ideal.span {zElt} := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · intro y hy
      rw [RingHom.mem_ker] at hy
      obtain ⟨f, rfl⟩ := aeval_obstructionElem_adjoin_surjective U F y
      have h0 : Polynomial.eval 0
          (Polynomial.mapRingHom (Ideal.Quotient.mk m) f) = 0 := by
        dsimp only [φ] at hy
        change Polynomial.eval 0 (adjoinToResiduePoly hU
          (evalToAdjoin (U := U) (F := F) f)) = 0 at hy
        rwa [adjoinToResiduePoly_comp_eval hU] at hy
      have hc0 : f.coeff 0 ∈ m := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        have hcoeff0 : (Polynomial.map (Ideal.Quotient.mk m) f).coeff 0 =
            Ideal.Quotient.mk m (f.coeff 0) :=
          Polynomial.coeff_map (Ideal.Quotient.mk m) 0
        rw [← hcoeff0, Polynomial.coeff_zero_eq_eval_zero]
        exact h0
      have hdvd : (Polynomial.X : (counterexampleRing U)[X]) ∣
          f - Polynomial.C (f.coeff 0) :=
        Polynomial.X_dvd_iff.mpr (by simp)
      rcases hdvd with ⟨g, hg⟩
      have hf_split : f = Polynomial.C (f.coeff 0) + Polynomial.X * g := by
        rw [← hg]
        ring
      have hev_split : evalToAdjoin (U := U) (F := F) f =
          algebraMap R Rz (f.coeff 0) + zElt * evalToAdjoin (U := U) (F := F) g := by
        conv_lhs => rw [hf_split]
        rw [map_add, map_mul]
        have hC : evalToAdjoin (U := U) (F := F) (Polynomial.C (f.coeff 0)) =
            algebraMap R Rz (f.coeff 0) := by
          simp [evalToAdjoin]
          rfl
        have hX : evalToAdjoin (U := U) (F := F) Polynomial.X = zElt := by
          simp [evalToAdjoin, zElt]
        rw [hC, hX]
      change (evalToAdjoin (U := U) (F := F) f : Rz) ∈ _
      rw [hev_split]
      exact Ideal.add_mem _
        (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hc0))
        (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr
          ⟨evalToAdjoin (U := U) (F := F) g, rfl⟩))
    · intro y hy
      rw [RingHom.mem_ker]
      have hy_ker : y ∈ RingHom.ker (adjoinToResiduePoly (U := U) hU (F := F)) := by
        rwa [ker_adjoinToResiduePoly hU]
      change Polynomial.eval 0 (adjoinToResiduePoly hU y) = 0
      rw [RingHom.mem_ker.mp hy_ker, Polynomial.eval_zero]
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      have hz_ev : zElt = evalToAdjoin (U := U) (F := F) Polynomial.X := by
        simp [evalToAdjoin, zElt]
      change Polynomial.eval 0 (adjoinToResiduePoly hU zElt) = 0
      rw [hz_ev, adjoinToResiduePoly_comp_eval hU]
      simp
  rw [← hker]
  exact RingHom.ker_isMaximal_of_surjective φ hφ_surj

/-- Strict inclusion $0 \subsetneq \mathfrak{m} R[z]$, witnessed by $0 \ne \bar u \in
\mathfrak{m} R[z]$. -/
theorem bot_lt_maximalIdeal_ext_adjoinObstruction {U : Ultrafilter CurveIndex}
    (F : Type*) [Field F] [Algebra (counterexampleRing U) F]
    [IsFractionRing (counterexampleRing U) F] :
    (⊥ : Ideal (Algebra.adjoin (counterexampleRing U) ({obstructionElem U F} : Set F))) <
      maximalIdeal_ext_adjoinObstruction U F := by
  let R := counterexampleRing U
  refine bot_lt_iff_ne_bot.mpr ((Submodule.ne_bot_iff _).mpr
    ⟨algebraMap R _ (elemUBar U),
      Ideal.mem_map_of_mem _ (elemUBar_mem_maximalIdeal U), fun h0 ↦ ?_⟩)
  have hF0 : algebraMap R F (elemUBar U) = 0 := congrArg Subtype.val h0
  exact elemUBar_ne_zero U (IsFractionRing.injective R F (hF0.trans (map_zero _).symm))

/-- Strict inclusion $\mathfrak{m} R[z] \subsetneq \mathfrak{m} R[z] + z R[z]$, witnessed by
$z \notin \mathfrak{m} R[z]$. -/
theorem maximalIdeal_ext_adjoinObstruction_lt_sup_span {U : Ultrafilter CurveIndex}
    (hU : U.IsFree) (F : Type*) [Field F] [Algebra (counterexampleRing U) F]
    [IsFractionRing (counterexampleRing U) F] :
    maximalIdeal_ext_adjoinObstruction U F <
      maximalIdeal_ext_adjoinObstruction U F ⊔
        Ideal.span {(⟨obstructionElem U F, obstructionElem_mem_adjoin U F⟩ :
          Algebra.adjoin (counterexampleRing U) ({obstructionElem U F} : Set F))} := by
  refine lt_of_le_of_ne le_sup_left fun heq ↦ ?_
  let R := counterexampleRing U
  let Rz := Algebra.adjoin R ({obstructionElem U F} : Set F)
  let zElt : Rz := ⟨obstructionElem U F, obstructionElem_mem_adjoin U F⟩
  have hz_mem : zElt ∈ maximalIdeal_ext_adjoinObstruction U F := by
    rw [heq]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self zElt)
  have hmk0 : Ideal.Quotient.mk (maximalIdeal_ext_adjoinObstruction U F) zElt = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hz_mem
  have hX0 : (Polynomial.X :
      (R ⧸ IsLocalRing.maximalIdeal R)[X]) = 0 := by
    simpa [zElt] using congrArg (adjoinObstructionQuotientEquiv hU F) hmk0
  have h1 : ((1 : R ⧸ IsLocalRing.maximalIdeal R)) = 0 := by
    simpa using congrArg (fun p : (R ⧸ IsLocalRing.maximalIdeal R)[X] ↦ p.coeff 1) hX0
  exact one_ne_zero h1

/-- **Krull dimension lower bound (`lem:separation`)**: along any free ultrafilter $U$,
$\dim R[z] \ge 2$. -/
theorem two_le_ringKrullDim_adjoin_obstructionElem {U : Ultrafilter CurveIndex} (hU : U.IsFree)
    (F : Type*) [Field F] [Algebra (counterexampleRing U) F]
    [IsFractionRing (counterexampleRing U) F] :
    (2 : WithBot ℕ∞) ≤
      ringKrullDim (Algebra.adjoin (counterexampleRing U) ({obstructionElem U F} : Set F)) := by
  let R := counterexampleRing U
  let Rz := Algebra.adjoin R ({obstructionElem U F} : Set F)
  let zElt : Rz := ⟨obstructionElem U F, obstructionElem_mem_adjoin U F⟩
  have : (maximalIdeal_ext_adjoinObstruction U F).IsPrime :=
    isPrime_maximalIdeal_ext_adjoinObstruction hU F
  have : (maximalIdeal_ext_adjoinObstruction U F ⊔ Ideal.span {zElt}).IsPrime :=
    (isMaximal_maximalIdeal_ext_adjoinObstruction_sup_span hU F).isPrime
  have : IsDomain Rz := Subalgebra.isDomain _
  let p₀ : PrimeSpectrum Rz := ⟨⊥, Ideal.isPrime_bot⟩
  let p₁ : PrimeSpectrum Rz := ⟨maximalIdeal_ext_adjoinObstruction U F, inferInstance⟩
  let p₂ : PrimeSpectrum Rz :=
    ⟨maximalIdeal_ext_adjoinObstruction U F ⊔ Ideal.span {zElt}, inferInstance⟩
  let s : LTSeries (PrimeSpectrum Rz) :=
    ⟨2, ![p₀, p₁, p₂], fun i ↦ by
      fin_cases i
      · exact bot_lt_maximalIdeal_ext_adjoinObstruction F
      · exact maximalIdeal_ext_adjoinObstruction_lt_sup_span hU F⟩
  exact Order.LTSeries.length_le_krullDim s

end FiberAndDimension

end Papers.arxiv_2609_21013
