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

public import PaperLib.Order.Filter.BoundedUltralimit
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.PowerSeries.Order
public import Papers.arxiv_2609_21013.CoherentUltraproduct
public import Papers.arxiv_2609_21013.PlaneCurves

import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Papers.arxiv_2609_21013.UniformRelations

/-!
# Ultraproduct Ring and One-Dimensional Coherent Local Domain

This module constructs the ultraproduct ring $A = \prod_{\mathcal{U}} A_n$ of the plane-curve
power series domains $A_n = \mathbb{Q}[[t^n, t^{n+1}]]$ along an ultrafilter $\mathcal{U}$ on
$\{n \in \mathbb{N} \mid 2 \le n\}$, defines the nested order-cut prime ideals $P \subsetneq Q$,
proves the divisibility identity $a P = P$ and radical identity $\sqrt{a A} = Q$ for
$a \in Q \setminus P$, and establishes that the localized quotient $R = (A / P)_{Q / P}$ is a
one-dimensional coherent local domain with nonzero element $\bar u \in \mathfrak{m}$.

## Main declarations

All declarations lie in `namespace Papers.arxiv_2609_21013`:
- `CurveIndex`, `infinite_curveIndex`, `hyperfilterCurve`, `isFree_hyperfilterCurve`,
  `isFree_eventually_le_val`: the index subtype $\{n \in \mathbb{N} \mid 2 \le n\}$ and canonical
  nonprincipal ultrafilters on it.
- `curveUltraproduct`, `isDomain_curveUltraproduct`, `isCoherentRing_curveUltraproduct`: the
  ultraproduct ring $A = \prod_{\mathcal{U}} A_n$, its integrality, and its coherence.
- `cutP`, `cutP_def`, `mem_cutP_iff`, `mem_cutP_coe_iff`, `cutQ`, `cutQ_def`, `mem_cutQ_iff`,
  `mem_cutQ_coe_iff`, `cutP_le_cutQ`, `cutP_isPrime`, `cutQ_isPrime`, `elemU`, `elemU_def`,
  `elemU_mem_cutQ`, `elemU_notMem_cutP`, `cutP_lt_cutQ`: the prime order cuts $P \subsetneq Q$
  and the witnessing element $u = [t^{n^2}] \in Q \setminus P$.
- `span_singleton_mul_cutP`, `radical_span_singleton_eq_cutQ`: the divisibility identity $a P = P$
  for $a \notin P$ and the radical identity $\sqrt{a A} = Q$ for $a \in Q \setminus P$.
- `quotDomain`, `isDomain_quotDomain`, `primeQBar`, `primeQBar_def`, `isPrime_primeQBar`,
  `instIsPrimePrimeQBar`, `mem_primeQBar_mk_iff`, `counterexampleRing`,
  `isDomain_counterexampleRing`, `isLocalRing_counterexampleRing`, `isCoherentRing_quotDomain`,
  `isCoherentRing_counterexampleRing`, `maximalIdeal_counterexampleRing`,
  `isPrime_eq_bot_or_maximalIdeal_counterexampleRing`, `elemUBar`, `elemUBar_def`,
  `elemUBar_ne_zero`, `elemUBar_mem_maximalIdeal`, `bot_lt_maximalIdeal_counterexampleRing`,
  `ringKrullDim_counterexampleRing_eq_one`: the one-dimensional coherent local domain
  $R = (A / P)_{Q / P}$.

## Source correspondence

Formalizes lines 3–27 and 85–152 of `core.tex`
(`arXiv:2609.21013v1`):
- Lines 3–11: `CurveIndex`, `hyperfilterCurve`,
  `curveUltraproduct`, `isDomain_curveUltraproduct`.
- Lines 85–93 (`\label{lem:uniform}`, second assertion): `isCoherentRing_curveUltraproduct`.
- Lines 12–27, 105–111 (`\eqref{eq:P}`, `\eqref{eq:Q}`): `cutP`, `cutQ`, `cutP_le_cutQ`,
  `cutP_isPrime`, `cutQ_isPrime`, `elemU`, `elemU_mem_cutQ`, `elemU_notMem_cutP`, `cutP_lt_cutQ`.
- Lines 113–123 (`\eqref{eq:divisible}`): `span_singleton_mul_cutP`.
- Lines 138–151 (`\eqref{eq:radical}`): `radical_span_singleton_eq_cutQ`.
- Lines 95–152: `quotDomain`, `primeQBar`, `counterexampleRing`,
  `isDomain_counterexampleRing`, `isLocalRing_counterexampleRing`, `isCoherentRing_quotDomain`,
  `isCoherentRing_counterexampleRing`, `maximalIdeal_counterexampleRing`,
  `isPrime_eq_bot_or_maximalIdeal_counterexampleRing`, `elemUBar`, `elemUBar_ne_zero`,
  `elemUBar_mem_maximalIdeal`, `bot_lt_maximalIdeal_counterexampleRing`,
  `ringKrullDim_counterexampleRing_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21013

open Filter

/-! ### Index Set and Ultraproduct Ring $A = \prod_{\mathcal{U}} A_n$ -/

section IndexAndUltraproduct

/-- The index set $\{n \in \mathbb{N} \mid 2 \le n\}$ parametrizing the plane-curve power series
domains $A_n$. -/
abbrev CurveIndex : Type :=
  {n : ℕ // 2 ≤ n}

/-- The index set `CurveIndex` is infinite. -/
theorem infinite_curveIndex : Infinite CurveIndex :=
  Infinite.of_injective (fun n : ℕ ↦ (⟨n + 2, by omega⟩ : CurveIndex)) fun a b h ↦ by
    have hv : a + 2 = b + 2 := congrArg Subtype.val h
    omega

/-- A canonical free (nonprincipal) ultrafilter on `CurveIndex`. -/
noncomputable def hyperfilterCurve : Ultrafilter CurveIndex :=
  @Filter.hyperfilter CurveIndex infinite_curveIndex

/-- `hyperfilterCurve` is a free (nonprincipal) ultrafilter on `CurveIndex`. -/
theorem isFree_hyperfilterCurve : hyperfilterCurve.IsFree :=
  @Ultrafilter.isFree_hyperfilter CurveIndex infinite_curveIndex

/-- Along any free ultrafilter `U` on `CurveIndex`, the coordinate index satisfies `N ≤ n.1`
`U`-eventually for every `N : ℕ`. -/
theorem isFree_eventually_le_val {U : Ultrafilter CurveIndex} (hU : U.IsFree) (N : ℕ) :
    ∀ᶠ n : CurveIndex in (U : Filter CurveIndex), N ≤ n.1 := by
  have hfin : {n : CurveIndex | n.1 < N}.Finite :=
    Set.Finite.preimage Subtype.val_injective.injOn (Set.finite_lt_nat N)
  have hcompl : {n : CurveIndex | n.1 < N}ᶜ ∈ (U : Filter CurveIndex) :=
    (Ultrafilter.isFree_iff_compl_mem_of_finite U).mp hU _ hfin
  exact Filter.mem_of_superset hcompl fun n hn ↦ Nat.le_of_not_lt hn

/-- The ultraproduct ring $A = \prod_{\mathcal{U}} A_n$ of the rational plane-curve power series
domains $A_n = \mathbb{Q}[[t^n, t^{n+1}]]$. -/
abbrev curveUltraproduct (U : Ultrafilter CurveIndex) : Type :=
  (U : Filter CurveIndex).Product (fun n ↦ curveDomain n.1)

/-- The ultraproduct `curveUltraproduct U` is an integral domain. -/
theorem isDomain_curveUltraproduct (U : Ultrafilter CurveIndex) :
    IsDomain (curveUltraproduct U) :=
  product_isDomain

/-- The ultraproduct `curveUltraproduct U` is a coherent ring. -/
theorem isCoherentRing_curveUltraproduct (U : Ultrafilter CurveIndex) :
    TauCeti.IsCoherentRing (curveUltraproduct U) :=
  isCoherentRing_product_of_forall_ker_span_fin (U : Filter CurveIndex)
    (fun n ↦ curveDomain n.1) fun n r f ↦ exists_fin_span_ker_linearMap_curveDomain n.2 r f

end IndexAndUltraproduct

/-! ### Order Helpers and Nested Prime Order Cuts $P \subsetneq Q$ -/

section OrderCuts

private noncomputable def orderReal (φ : PowerSeries ℚ) : WithTop ℝ :=
  WithTop.map Nat.cast φ.order

private lemma withTop_map_mono {α β : Type*} [Preorder α] [Preorder β]
    {f : α → β} (hf : Monotone f) {a b : WithTop α} (hab : a ≤ b) :
    WithTop.map f a ≤ WithTop.map f b := by
  cases a with
  | top =>
    cases b with
    | top => exact le_top
    | coe b => exact absurd hab (not_le_of_gt (WithTop.coe_lt_top b))
  | coe a =>
    cases b with
    | top => exact le_top
    | coe b => exact WithTop.coe_le_coe.mpr (hf (WithTop.coe_le_coe.mp hab))

private lemma orderReal_zero : orderReal 0 = ⊤ := by
  rw [orderReal, PowerSeries.order_zero]
  rfl

private lemma orderReal_one : orderReal 1 = 0 := by
  rw [orderReal, PowerSeries.order_one]
  change WithTop.map Nat.cast (WithTop.some 0) = WithTop.some (0 : ℝ)
  rw [WithTop.map_coe, Nat.cast_zero]

private lemma orderReal_mul (φ ψ : PowerSeries ℚ) :
    orderReal (φ * ψ) = orderReal φ + orderReal ψ := by
  simp only [orderReal, PowerSeries.order_mul]
  exact WithTop.map_add (Nat.castAddMonoidHom ℝ) φ.order ψ.order

private lemma orderReal_pow (φ : PowerSeries ℚ) (k : ℕ) :
    orderReal (φ ^ k) = k • orderReal φ := by
  induction k with
  | zero => simp [orderReal_one]
  | succ k ih =>
    rw [pow_succ, orderReal_mul, ih, succ_nsmul]

private lemma min_orderReal_le_orderReal_add (φ ψ : PowerSeries ℚ) :
    min (orderReal φ) (orderReal ψ) ≤ orderReal (φ + ψ) := by
  have hmono : Monotone (Nat.cast : ℕ → ℝ) := Nat.mono_cast
  simp only [orderReal]
  rcases le_total φ.order ψ.order with h | h
  · rw [min_eq_left (withTop_map_mono hmono h)]
    exact withTop_map_mono hmono
      (le_trans (le_min le_rfl h) (PowerSeries.min_order_le_order_add φ ψ))
  · rw [min_eq_right (withTop_map_mono hmono h)]
    exact withTop_map_mono hmono
      (le_trans (le_min h le_rfl) (PowerSeries.min_order_le_order_add φ ψ))

private lemma orderReal_nonneg (φ : PowerSeries ℚ) : (0 : WithTop ℝ) ≤ orderReal φ := by
  rw [← orderReal_one]
  have h0 : (1 : PowerSeries ℚ).order ≤ φ.order := by
    rw [PowerSeries.order_one]
    exact zero_le
  exact withTop_map_mono Nat.mono_cast h0

private lemma natCast_lt_orderReal_iff {φ : PowerSeries ℚ} {m : ℕ} :
    WithTop.some (m : ℝ) < orderReal φ ↔ (m : ℕ∞) < φ.order := by
  simp only [orderReal]
  cases h : φ.order with
  | top =>
    change WithTop.some (m : ℝ) < WithTop.map Nat.cast (⊤ : WithTop ℕ) ↔ (m : ℕ∞) < ⊤
    rw [WithTop.map_top]
    simp
  | coe k =>
    change WithTop.some (m : ℝ) < WithTop.map Nat.cast (WithTop.some k) ↔
      (m : ℕ∞) < (k : ℕ∞)
    rw [WithTop.map_coe, WithTop.coe_lt_coe, Nat.cast_lt, Nat.cast_lt]

private lemma coe_mul_lt_orderReal_pow_of_lt {φ : PowerSeries ℚ} {r : ℝ}
    (h : WithTop.some r < orderReal φ) {N : ℕ} (hN : 1 ≤ N) :
    WithTop.some ((N : ℝ) * r) < orderReal (φ ^ N) := by
  rw [orderReal_pow]
  cases hφ : φ.order with
  | top =>
    have htop : orderReal φ = ⊤ := by
      rw [orderReal, hφ]
      rfl
    rw [htop]
    have hNtop : N • (⊤ : WithTop ℝ) = ⊤ := by
      cases N with
      | zero => omega
      | succ m => simp [succ_nsmul]
    rw [hNtop]
    exact WithTop.coe_lt_top _
  | coe k =>
    have hord : orderReal φ = WithTop.some (k : ℝ) := by
      rw [orderReal, hφ]
      change WithTop.map Nat.cast (k : WithTop ℕ) = WithTop.some (k : ℝ)
      exact WithTop.map_natCast k
    rw [hord] at h ⊢
    have hrk : r < (k : ℝ) := WithTop.coe_lt_coe.mp h
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← WithTop.coe_nsmul, WithTop.coe_lt_coe, nsmul_eq_mul]
    exact mul_lt_mul_of_pos_left hrk hNpos

private lemma cutP_carrier_congr {U : Ultrafilter CurveIndex}
    {a b : (n : CurveIndex) → curveDomain n.1}
    (hab : (a : curveUltraproduct U) = (b : curveUltraproduct U))
    (ha : ∀ C : ℕ, 1 ≤ C → ∀ᶠ n in (U : Filter CurveIndex),
      ((C * n.1 ^ 2 : ℕ) : ℕ∞) < (a n : PowerSeries ℚ).order) :
    ∀ C : ℕ, 1 ≤ C → ∀ᶠ n in (U : Filter CurveIndex),
      ((C * n.1 ^ 2 : ℕ) : ℕ∞) < (b n : PowerSeries ℚ).order := by
  intro C hC
  have heq : ∀ᶠ n in (U : Filter CurveIndex), a n = b n := Filter.Product.coe_eq.mp hab
  filter_upwards [heq, ha C hC] with n hne han
  simpa [hne] using han

private lemma cutQ_carrier_congr {U : Ultrafilter CurveIndex}
    {a b : (n : CurveIndex) → curveDomain n.1}
    (hab : (a : curveUltraproduct U) = (b : curveUltraproduct U))
    (ha : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in (U : Filter CurveIndex),
      WithTop.some (ε * (n.1 : ℝ) ^ 2) <
        WithTop.map Nat.cast (a n : PowerSeries ℚ).order) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in (U : Filter CurveIndex),
      WithTop.some (ε * (n.1 : ℝ) ^ 2) <
        WithTop.map Nat.cast (b n : PowerSeries ℚ).order := by
  rcases ha with ⟨ε, hε, haε⟩
  have heq : ∀ᶠ n in (U : Filter CurveIndex), a n = b n := Filter.Product.coe_eq.mp hab
  refine ⟨ε, hε, ?_⟩
  filter_upwards [heq, haε] with n hne han
  simpa [hne] using han

/-- The prime order cut $P \subseteq A$ consisting of elements $[a_n]$ whose $t$-adic order
grows faster than $C n^2$ `U`-eventually for every integer $C \ge 1$. -/
def cutP (U : Ultrafilter CurveIndex) : Ideal (curveUltraproduct U) where
  carrier :=
    {x | ∃ a : (n : CurveIndex) → curveDomain n.1, (a : curveUltraproduct U) = x ∧
      ∀ C : ℕ, 1 ≤ C → ∀ᶠ n in (U : Filter CurveIndex),
        ((C * n.1 ^ 2 : ℕ) : ℕ∞) < (a n : PowerSeries ℚ).order}
  zero_mem' := by
    refine ⟨0, Product.coe_zero, fun C _ ↦ Eventually.of_forall fun n ↦ ?_⟩
    change ((C * n.1 ^ 2 : ℕ) : ℕ∞) < (0 : PowerSeries ℚ).order
    rw [PowerSeries.order_zero]
    exact WithTop.coe_lt_top _
  add_mem' := by
    rintro x y ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    refine ⟨a + b, by rw [Product.coe_add], fun C hC ↦ ?_⟩
    filter_upwards [ha C hC, hb C hC] with n han hbn
    have hadd : ((a n + b n : curveDomain n.1) : PowerSeries ℚ) =
        (a n : PowerSeries ℚ) + (b n : PowerSeries ℚ) := rfl
    rw [Pi.add_apply, hadd]
    exact lt_of_lt_of_le (lt_min han hbn) (PowerSeries.min_order_le_order_add _ _)
  smul_mem' := by
    rintro c x ⟨a, rfl, ha⟩
    refine Product.inductionOn c fun r ↦ ?_
    refine ⟨r * a, by rw [Product.coe_mul, smul_eq_mul], fun C hC ↦ ?_⟩
    filter_upwards [ha C hC] with n han
    have hmul : ((r n * a n : curveDomain n.1) : PowerSeries ℚ) =
        (r n : PowerSeries ℚ) * (a n : PowerSeries ℚ) := rfl
    rw [Pi.mul_apply, hmul, PowerSeries.order_mul]
    exact lt_of_lt_of_le han (le_add_of_nonneg_left zero_le)

/-- Carrier unfolding identity for `cutP`. -/
theorem cutP_def (U : Ultrafilter CurveIndex) :
    (cutP U : Set (curveUltraproduct U)) =
      {x | ∃ a : (n : CurveIndex) → curveDomain n.1, (a : curveUltraproduct U) = x ∧
        ∀ C : ℕ, 1 ≤ C → ∀ᶠ n in (U : Filter CurveIndex),
          ((C * n.1 ^ 2 : ℕ) : ℕ∞) < (a n : PowerSeries ℚ).order} := by
  rfl

/-- Membership characterization in `cutP U`. -/
theorem mem_cutP_iff (U : Ultrafilter CurveIndex) (x : curveUltraproduct U) :
    x ∈ cutP U ↔
      ∃ a : (n : CurveIndex) → curveDomain n.1, (a : curveUltraproduct U) = x ∧
        ∀ C : ℕ, 1 ≤ C → ∀ᶠ n in (U : Filter CurveIndex),
          ((C * n.1 ^ 2 : ℕ) : ℕ∞) < (a n : PowerSeries ℚ).order := by
  rfl

/-- Coordinatewise membership criterion in `cutP U` for a representative section `a`. -/
theorem mem_cutP_coe_iff (U : Ultrafilter CurveIndex) (a : (n : CurveIndex) → curveDomain n.1) :
    (a : curveUltraproduct U) ∈ cutP U ↔
      ∀ C : ℕ, 1 ≤ C → ∀ᶠ n in (U : Filter CurveIndex),
        ((C * n.1 ^ 2 : ℕ) : ℕ∞) < (a n : PowerSeries ℚ).order := by
  refine ⟨?_, fun ha ↦ ⟨a, rfl, ha⟩⟩
  rintro ⟨b, hba, hb⟩
  exact cutP_carrier_congr hba hb

/-- The prime order cut $Q \subseteq A$ consisting of elements $[a_n]$ whose $t$-adic order
exceeds $\varepsilon n^2$ `U`-eventually for some real $\varepsilon > 0$. -/
def cutQ (U : Ultrafilter CurveIndex) : Ideal (curveUltraproduct U) where
  carrier :=
    {x | ∃ a : (n : CurveIndex) → curveDomain n.1, (a : curveUltraproduct U) = x ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in (U : Filter CurveIndex),
        WithTop.some (ε * (n.1 : ℝ) ^ 2) <
          WithTop.map Nat.cast (a n : PowerSeries ℚ).order}
  zero_mem' := by
    refine ⟨0, Product.coe_zero, 1, zero_lt_one, Eventually.of_forall fun n ↦ ?_⟩
    change WithTop.some (1 * (n.1 : ℝ) ^ 2) < orderReal 0
    rw [orderReal_zero]
    exact WithTop.coe_lt_top _
  add_mem' := by
    rintro x y ⟨a, rfl, ε₁, hε₁, ha⟩ ⟨b, rfl, ε₂, hε₂, hb⟩
    refine ⟨a + b, by rw [Product.coe_add], min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
    filter_upwards [ha, hb] with n han hbn
    have hn0 : (0 : ℝ) ≤ (n.1 : ℝ) ^ 2 := sq_nonneg _
    have h1 : WithTop.some (min ε₁ ε₂ * (n.1 : ℝ) ^ 2) ≤
        WithTop.some (ε₁ * (n.1 : ℝ) ^ 2) :=
      WithTop.coe_le_coe.mpr (mul_le_mul_of_nonneg_right (min_le_left _ _) hn0)
    have h2 : WithTop.some (min ε₁ ε₂ * (n.1 : ℝ) ^ 2) ≤
        WithTop.some (ε₂ * (n.1 : ℝ) ^ 2) :=
      WithTop.coe_le_coe.mpr (mul_le_mul_of_nonneg_right (min_le_right _ _) hn0)
    have ha' : WithTop.some (min ε₁ ε₂ * (n.1 : ℝ) ^ 2) < orderReal (a n) :=
      lt_of_le_of_lt h1 han
    have hb' : WithTop.some (min ε₁ ε₂ * (n.1 : ℝ) ^ 2) < orderReal (b n) :=
      lt_of_le_of_lt h2 hbn
    have hadd : ((a n + b n : curveDomain n.1) : PowerSeries ℚ) =
        (a n : PowerSeries ℚ) + (b n : PowerSeries ℚ) := rfl
    change WithTop.some (min ε₁ ε₂ * (n.1 : ℝ) ^ 2) <
      orderReal ((a n + b n : curveDomain n.1) : PowerSeries ℚ)
    rw [hadd]
    exact lt_of_lt_of_le (lt_min ha' hb') (min_orderReal_le_orderReal_add _ _)
  smul_mem' := by
    rintro c x ⟨a, rfl, ε, hε, ha⟩
    refine Product.inductionOn c fun r ↦ ?_
    refine ⟨r * a, by rw [Product.coe_mul, smul_eq_mul], ε, hε, ?_⟩
    filter_upwards [ha] with n han
    have hmul : ((r n * a n : curveDomain n.1) : PowerSeries ℚ) =
        (r n : PowerSeries ℚ) * (a n : PowerSeries ℚ) := rfl
    change WithTop.some (ε * (n.1 : ℝ) ^ 2) <
      orderReal ((r n * a n : curveDomain n.1) : PowerSeries ℚ)
    rw [hmul, orderReal_mul]
    exact lt_of_lt_of_le han (le_add_of_nonneg_left (orderReal_nonneg _))

/-- Carrier unfolding identity for `cutQ`. -/
theorem cutQ_def (U : Ultrafilter CurveIndex) :
    (cutQ U : Set (curveUltraproduct U)) =
      {x | ∃ a : (n : CurveIndex) → curveDomain n.1, (a : curveUltraproduct U) = x ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in (U : Filter CurveIndex),
          WithTop.some (ε * (n.1 : ℝ) ^ 2) <
            WithTop.map Nat.cast (a n : PowerSeries ℚ).order} := by
  rfl

/-- Membership characterization in `cutQ U`. -/
theorem mem_cutQ_iff (U : Ultrafilter CurveIndex) (x : curveUltraproduct U) :
    x ∈ cutQ U ↔
      ∃ a : (n : CurveIndex) → curveDomain n.1, (a : curveUltraproduct U) = x ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in (U : Filter CurveIndex),
          WithTop.some (ε * (n.1 : ℝ) ^ 2) <
            WithTop.map Nat.cast (a n : PowerSeries ℚ).order := by
  rfl

/-- Coordinatewise membership criterion in `cutQ U` for a representative section `a`. -/
theorem mem_cutQ_coe_iff (U : Ultrafilter CurveIndex) (a : (n : CurveIndex) → curveDomain n.1) :
    (a : curveUltraproduct U) ∈ cutQ U ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in (U : Filter CurveIndex),
        WithTop.some (ε * (n.1 : ℝ) ^ 2) <
          WithTop.map Nat.cast (a n : PowerSeries ℚ).order := by
  refine ⟨?_, fun ha ↦ ⟨a, rfl, ha⟩⟩
  rintro ⟨b, hba, hb⟩
  exact cutQ_carrier_congr hba hb

/-- Inclusion of order cuts $P \le Q$. -/
theorem cutP_le_cutQ (U : Ultrafilter CurveIndex) : cutP U ≤ cutQ U := by
  rintro x ⟨a, rfl, ha⟩
  refine (mem_cutQ_coe_iff U a).mpr ⟨1, zero_lt_one, ?_⟩
  filter_upwards [ha 1 le_rfl] with n han
  have hcast : (1 : ℝ) * (n.1 : ℝ) ^ 2 = ((1 * n.1 ^ 2 : ℕ) : ℝ) := by push_cast; ring
  change WithTop.some ((1 : ℝ) * (n.1 : ℝ) ^ 2) < orderReal (a n)
  rw [hcast]
  exact natCast_lt_orderReal_iff.mpr han

/-- The order cut `cutP U` is a prime ideal of `curveUltraproduct U`. -/
theorem cutP_isPrime (U : Ultrafilter CurveIndex) : (cutP U).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : ((1 : (n : CurveIndex) → curveDomain n.1) : curveUltraproduct U) ∈ cutP U := by
      rw [Product.coe_one, htop]
      trivial
    have hev := (mem_cutP_coe_iff U _).mp h1 1 le_rfl
    obtain ⟨n, hn⟩ := hev.exists
    have hord : ((1 : curveDomain n.1) : PowerSeries ℚ).order = 0 := PowerSeries.order_one
    rw [Pi.one_apply, hord] at hn
    exact not_lt_zero hn
  · intro x y hxy
    refine Product.inductionOn₂ x y (fun a b hxy' ↦ ?_) hxy
    by_contra! hnot
    rcases hnot with ⟨ha, hb⟩
    rw [mem_cutP_coe_iff] at ha hb
    push Not at ha hb
    obtain ⟨C, hC, haC⟩ := ha
    obtain ⟨D, hD, hbD⟩ := hb
    have hmul_mem : ((a * b : (n : CurveIndex) → curveDomain n.1) : curveUltraproduct U) ∈
        cutP U := by
      rwa [Product.coe_mul]
    have hCD : 1 ≤ C + D := le_add_of_le_of_nonneg hC (Nat.zero_le D)
    have hmul_gt := (mem_cutP_coe_iff U (a * b)).mp hmul_mem (C + D) hCD
    obtain ⟨n, han, hbn, habn⟩ := (haC.and (hbD.and hmul_gt)).exists
    have hmul_ps : (((a * b) n : curveDomain n.1) : PowerSeries ℚ) =
        (a n : PowerSeries ℚ) * (b n : PowerSeries ℚ) := rfl
    have hord : (((a * b) n : curveDomain n.1) : PowerSeries ℚ).order =
        (a n : PowerSeries ℚ).order + (b n : PowerSeries ℚ).order := by
      rw [hmul_ps, PowerSeries.order_mul]
    have hle : (((a * b) n : curveDomain n.1) : PowerSeries ℚ).order ≤
        (((C + D) * n.1 ^ 2 : ℕ) : ℕ∞) := by
      rw [hord, add_mul, Nat.cast_add]
      exact add_le_add han hbn
    exact not_lt_of_ge hle habn

/-- Scoped `IsPrime` instance for `cutP U`. -/
scoped instance instIsPrimeCutP (U : Ultrafilter CurveIndex) : (cutP U).IsPrime :=
  cutP_isPrime U

/-- The order cut `cutQ U` is a prime ideal of `curveUltraproduct U`. -/
theorem cutQ_isPrime (U : Ultrafilter CurveIndex) : (cutQ U).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : ((1 : (n : CurveIndex) → curveDomain n.1) : curveUltraproduct U) ∈ cutQ U := by
      rw [Product.coe_one, htop]
      trivial
    obtain ⟨ε, hε, hev⟩ := (mem_cutQ_coe_iff U _).mp h1
    obtain ⟨n, hn⟩ := hev.exists
    have hn1 : ((1 : (n : CurveIndex) → curveDomain n.1) n : PowerSeries ℚ) = 1 := rfl
    change WithTop.some (ε * (n.1 : ℝ) ^ 2) <
      orderReal (((1 : (n : CurveIndex) → curveDomain n.1) n : curveDomain n.1) : PowerSeries ℚ)
      at hn
    rw [hn1, orderReal_one] at hn
    have hnpos : (0 : ℝ) < (n.1 : ℝ) ^ 2 := by
      have : (0 : ℝ) < n.1 := Nat.cast_pos.mpr (by have := n.2; omega)
      exact sq_pos_of_pos this
    have hpos : (0 : ℝ) < ε * (n.1 : ℝ) ^ 2 := mul_pos hε hnpos
    exact not_lt_of_gt hpos (WithTop.coe_lt_coe.mp hn)
  · intro x y hxy
    refine Product.inductionOn₂ x y (fun a b hxy' ↦ ?_) hxy
    by_contra! hnot
    rcases hnot with ⟨ha, hb⟩
    have hmul_mem : ((a * b : (n : CurveIndex) → curveDomain n.1) : curveUltraproduct U) ∈
        cutQ U := by
      rwa [Product.coe_mul]
    obtain ⟨ε, hε, hev⟩ := (mem_cutQ_coe_iff U (a * b)).mp hmul_mem
    have hε2 : 0 < ε / 2 := half_pos hε
    have ha_not : ¬ ∀ᶠ n in (U : Filter CurveIndex),
        WithTop.some (ε / 2 * (n.1 : ℝ) ^ 2) < orderReal (a n) :=
      fun h ↦ ha ((mem_cutQ_coe_iff U a).mpr ⟨ε / 2, hε2, h⟩)
    have hb_not : ¬ ∀ᶠ n in (U : Filter CurveIndex),
        WithTop.some (ε / 2 * (n.1 : ℝ) ^ 2) < orderReal (b n) :=
      fun h ↦ hb ((mem_cutQ_coe_iff U b).mpr ⟨ε / 2, hε2, h⟩)
    have ha_le : ∀ᶠ n in (U : Filter CurveIndex),
        orderReal (a n) ≤ WithTop.some (ε / 2 * (n.1 : ℝ) ^ 2) := by
      push Not at ha_not
      exact ha_not
    have hb_le : ∀ᶠ n in (U : Filter CurveIndex),
        orderReal (b n) ≤ WithTop.some (ε / 2 * (n.1 : ℝ) ^ 2) := by
      push Not at hb_not
      exact hb_not
    obtain ⟨n, han, hbn, habn⟩ := (ha_le.and (hb_le.and hev)).exists
    have hmul_ps : (((a * b) n : curveDomain n.1) : PowerSeries ℚ) =
        (a n : PowerSeries ℚ) * (b n : PowerSeries ℚ) := rfl
    have hmul_eq : orderReal (((a * b) n : curveDomain n.1) : PowerSeries ℚ) =
        orderReal (a n) + orderReal (b n) := by
      rw [hmul_ps, orderReal_mul]
    have hle : orderReal (((a * b) n : curveDomain n.1) : PowerSeries ℚ) ≤
        WithTop.some (ε * (n.1 : ℝ) ^ 2) := by
      rw [hmul_eq]
      calc
        orderReal (a n) + orderReal (b n)
            ≤ WithTop.some (ε / 2 * (n.1 : ℝ) ^ 2) +
                WithTop.some (ε / 2 * (n.1 : ℝ) ^ 2) := add_le_add han hbn
        _ = WithTop.some (ε * (n.1 : ℝ) ^ 2) := by
          rw [← WithTop.coe_add]
          congr 1
          ring
    exact not_lt_of_ge hle habn

/-- Scoped `IsPrime` instance for `cutQ U`. -/
scoped instance instIsPrimeCutQ (U : Ultrafilter CurveIndex) : (cutQ U).IsPrime :=
  cutQ_isPrime U

/-- The witnessing element $u = [t^{n^2}] \in A = \prod_{\mathcal{U}} A_n$. -/
noncomputable def elemU (U : Ultrafilter CurveIndex) : curveUltraproduct U :=
  ((fun n : CurveIndex ↦
    (⟨(PowerSeries.X : PowerSeries ℚ) ^ (n.1 ^ 2),
      X_pow_mem_curveSubalgebra_of_mem (mem_curveSemigroup_of_sq_le le_rfl)⟩ :
      curveDomain n.1)) : curveUltraproduct U)

/-- Unfolding identity for `elemU`. -/
theorem elemU_def (U : Ultrafilter CurveIndex) :
    elemU U =
      ((fun n : CurveIndex ↦
        (⟨(PowerSeries.X : PowerSeries ℚ) ^ (n.1 ^ 2),
          X_pow_mem_curveSubalgebra_of_mem (mem_curveSemigroup_of_sq_le le_rfl)⟩ :
          curveDomain n.1)) : curveUltraproduct U) := by
  rfl

/-- The witnessing element $u = [t^{n^2}]$ belongs to $Q$. -/
theorem elemU_mem_cutQ (U : Ultrafilter CurveIndex) : elemU U ∈ cutQ U := by
  rw [elemU_def, mem_cutQ_coe_iff]
  refine ⟨1 / 2, by norm_num, Eventually.of_forall fun n ↦ ?_⟩
  have hord : ((PowerSeries.X : PowerSeries ℚ) ^ (n.1 ^ 2)).order =
      (WithTop.some (n.1 ^ 2) : WithTop ℕ) :=
    PowerSeries.order_X_pow (n.1 ^ 2)
  change WithTop.some (1 / 2 * (n.1 : ℝ) ^ 2) <
    WithTop.map Nat.cast (((PowerSeries.X : PowerSeries ℚ) ^ (n.1 ^ 2)).order : WithTop ℕ)
  rw [hord, WithTop.map_coe, WithTop.coe_lt_coe]
  have hnpos : (0 : ℝ) < (n.1 : ℝ) ^ 2 := by
    have : (0 : ℝ) < n.1 := Nat.cast_pos.mpr (by have := n.2; omega)
    exact sq_pos_of_pos this
  push_cast
  linarith

/-- The witnessing element $u = [t^{n^2}]$ does not belong to $P$. -/
theorem elemU_notMem_cutP (U : Ultrafilter CurveIndex) : elemU U ∉ cutP U := by
  rw [elemU_def, mem_cutP_coe_iff]
  intro h
  obtain ⟨n, hn⟩ := (h 1 le_rfl).exists
  have hord : ((PowerSeries.X : PowerSeries ℚ) ^ (n.1 ^ 2)).order = (n.1 ^ 2 : ℕ) :=
    PowerSeries.order_X_pow (n.1 ^ 2)
  change ((1 * n.1 ^ 2 : ℕ) : ℕ∞) < ((PowerSeries.X : PowerSeries ℚ) ^ (n.1 ^ 2)).order at hn
  rw [hord, one_mul] at hn
  exact lt_irrefl _ hn

/-- Strict inclusion $P < Q$ of prime order cuts in `curveUltraproduct U`. -/
theorem cutP_lt_cutQ (U : Ultrafilter CurveIndex) : cutP U < cutQ U :=
  lt_of_le_of_ne (cutP_le_cutQ U) fun h ↦
    elemU_notMem_cutP U (h ▸ elemU_mem_cutQ U)

end OrderCuts

/-! ### Divisibility $a P = P$ and Radical $\sqrt{a A} = Q$ -/

section DivisibilityAndRadical

/-- For every $a \notin P$, the prime cut $P$ satisfies $a P = P$ as ideals of $A$. -/
theorem span_singleton_mul_cutP (U : Ultrafilter CurveIndex) {a : curveUltraproduct U}
    (ha : a ∉ cutP U) :
    Ideal.span {a} * cutP U = cutP U := by
  classical
  refine (span_singleton_mul_eq_self_iff (cutP U) a).mpr fun p hp ↦ ?_
  refine Product.inductionOn₂ a p (fun aRep pRep haRep hpRep ↦ ?_) ha hp
  rw [mem_cutP_coe_iff] at haRep hpRep
  push Not at haRep
  obtain ⟨C, hC, haC⟩ := haRep
  have hp_C1 : ∀ᶠ n in (U : Filter CurveIndex),
      (((C + 1) * n.1 ^ 2 : ℕ) : ℕ∞) < (pRep n : PowerSeries ℚ).order :=
    hpRep (C + 1) (Nat.le_add_left 1 C)
  have hgood : ∀ᶠ n in (U : Filter CurveIndex),
      (aRep n : PowerSeries ℚ).order + (n.1 ^ 2 : ℕ) ≤ (pRep n : PowerSeries ℚ).order := by
    filter_upwards [haC, hp_C1] with n han hpn
    calc
      (aRep n : PowerSeries ℚ).order + (n.1 ^ 2 : ℕ)
          ≤ ((C * n.1 ^ 2 : ℕ) : ℕ∞) + ((n.1 ^ 2 : ℕ) : ℕ∞) := add_le_add han le_rfl
      _ = (((C + 1) * n.1 ^ 2 : ℕ) : ℕ∞) := by
        rw [← Nat.cast_add, add_mul, one_mul]
      _ ≤ (pRep n : PowerSeries ℚ).order := hpn.le
  have ha_ne : ∀ᶠ n in (U : Filter CurveIndex), aRep n ≠ 0 := by
    filter_upwards [haC] with n han h0
    have htop : (aRep n : PowerSeries ℚ).order = ⊤ := by
      rw [h0]
      exact PowerSeries.order_zero
    rw [htop] at han
    exact absurd han (not_le_of_gt (WithTop.coe_lt_top _))
  have hex : ∀ (n : CurveIndex),
      aRep n ≠ 0 →
      (aRep n : PowerSeries ℚ).order + (n.1 ^ 2 : ℕ) ≤ (pRep n : PowerSeries ℚ).order →
      ∃ b : curveDomain n.1,
        aRep n * b = pRep n ∧
          (aRep n : PowerSeries ℚ).order + (b : PowerSeries ℚ).order =
            (pRep n : PowerSeries ℚ).order :=
    fun _ hn0 hord ↦ exists_mul_eq_in_curveSubalgebra_of_order_add_sq_le hn0 hord
  let bRep (n : CurveIndex) : curveDomain n.1 :=
    if h : aRep n ≠ 0 ∧
        (aRep n : PowerSeries ℚ).order + (n.1 ^ 2 : ℕ) ≤ (pRep n : PowerSeries ℚ).order then
      (hex n h.1 h.2).choose
    else
      0
  refine ⟨(bRep : curveUltraproduct U), ?_, ?_⟩
  · rw [mem_cutP_coe_iff]
    intro D hD
    filter_upwards [ha_ne, hgood, haC, hpRep (C + D) (by omega)] with n hn0 hord han hpn
    have hspec := (hex n hn0 hord).choose_spec
    have hb_eq : bRep n = (hex n hn0 hord).choose := by
      dsimp only [bRep]
      exact dite_eq_left ⟨hn0, hord⟩
    have hord_eq : (aRep n : PowerSeries ℚ).order + (bRep n : PowerSeries ℚ).order =
        (pRep n : PowerSeries ℚ).order := hb_eq ▸ hspec.2
    by_contra! hle
    have hbad : (pRep n : PowerSeries ℚ).order ≤ (((C + D) * n.1 ^ 2 : ℕ) : ℕ∞) := by
      calc
        (pRep n : PowerSeries ℚ).order
            = (aRep n : PowerSeries ℚ).order + (bRep n : PowerSeries ℚ).order := hord_eq.symm
        _ ≤ ((C * n.1 ^ 2 : ℕ) : ℕ∞) + ((D * n.1 ^ 2 : ℕ) : ℕ∞) := add_le_add han hle
        _ = (((C + D) * n.1 ^ 2 : ℕ) : ℕ∞) := by
          rw [← Nat.cast_add, add_mul]
    exact not_lt_of_ge hbad hpn
  · rw [← Product.coe_mul, Product.coe_eq]
    filter_upwards [ha_ne, hgood] with n hn0 hord
    have hspec := (hex n hn0 hord).choose_spec
    change aRep n * bRep n = pRep n
    have hb_eq : bRep n = (hex n hn0 hord).choose := by
      dsimp only [bRep]
      exact dite_eq_left ⟨hn0, hord⟩
    rw [hb_eq]
    exact hspec.1

/-- For every $a \in Q \setminus P$, the radical of the principal ideal $(a)$ in $A$ equals $Q$. -/
theorem radical_span_singleton_eq_cutQ (U : Ultrafilter CurveIndex) {a : curveUltraproduct U}
    (haQ : a ∈ cutQ U) (haP : a ∉ cutP U) :
    (Ideal.span {a}).radical = cutQ U := by
  classical
  refine le_antisymm ?_ ?_
  · have hle : Ideal.span {a} ≤ cutQ U := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haQ)
    exact (cutQ_isPrime U).isRadical.radical_le_iff.mpr hle
  · intro b hbQ
    refine Product.inductionOn₂ a b (fun aRep bRep haP' hbQ' ↦ ?_) haP hbQ
    rw [mem_cutP_coe_iff] at haP'
    push Not at haP'
    obtain ⟨C, _, haC⟩ := haP'
    obtain ⟨ε, hε, hbε⟩ := (mem_cutQ_coe_iff U bRep).mp hbQ'
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (((C + 1 : ℕ) : ℝ) / ε)
    have hN_pos : 1 ≤ N := by
      have hpos : (0 : ℝ) < ((C + 1 : ℕ) : ℝ) / ε := div_pos (by positivity) hε
      have hN0 : (0 : ℝ) < (N : ℝ) := lt_trans hpos hN_gt
      exact Nat.succ_le_of_lt (Nat.cast_pos.mp hN0)
    have hCN : ((C + 1 : ℕ) : ℝ) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN_gt
    have ha_ne : ∀ᶠ n in (U : Filter CurveIndex), aRep n ≠ 0 := by
      filter_upwards [haC] with n han h0
      have htop : (aRep n : PowerSeries ℚ).order = ⊤ := by
        rw [h0]
        exact PowerSeries.order_zero
      rw [htop] at han
      exact absurd han (not_le_of_gt (WithTop.coe_lt_top _))
    have hgood : ∀ᶠ n in (U : Filter CurveIndex),
        (aRep n : PowerSeries ℚ).order + (n.1 ^ 2 : ℕ) ≤
          ((bRep n ^ N : curveDomain n.1) : PowerSeries ℚ).order := by
      filter_upwards [haC, hbε] with n han hbn
      have hpow_real : WithTop.some ((N : ℝ) * (ε * (n.1 : ℝ) ^ 2)) <
          orderReal ((bRep n : PowerSeries ℚ) ^ N) :=
        coe_mul_lt_orderReal_pow_of_lt hbn hN_pos
      have hnpos : (0 : ℝ) < (n.1 : ℝ) ^ 2 := by
        have : (0 : ℝ) < n.1 := Nat.cast_pos.mpr (by have := n.2; omega)
        exact sq_pos_of_pos this
      have hmul_lt : (((C + 1) * n.1 ^ 2 : ℕ) : ℝ) < (N : ℝ) * (ε * (n.1 : ℝ) ^ 2) := by
        calc
          (((C + 1) * n.1 ^ 2 : ℕ) : ℝ)
              = ((C + 1 : ℕ) : ℝ) * (n.1 : ℝ) ^ 2 := by push_cast; ring
          _ < ((N : ℝ) * ε) * (n.1 : ℝ) ^ 2 := mul_lt_mul_of_pos_right hCN hnpos
          _ = (N : ℝ) * (ε * (n.1 : ℝ) ^ 2) := by ring
      have hlt_real : WithTop.some ((((C + 1) * n.1 ^ 2 : ℕ) : ℝ)) <
          orderReal ((bRep n ^ N : curveDomain n.1) : PowerSeries ℚ) :=
        lt_trans (WithTop.coe_lt_coe.mpr hmul_lt) hpow_real
      have hlt_nat : (((C + 1) * n.1 ^ 2 : ℕ) : ℕ∞) <
          ((bRep n ^ N : curveDomain n.1) : PowerSeries ℚ).order :=
        natCast_lt_orderReal_iff.mp hlt_real
      calc
        (aRep n : PowerSeries ℚ).order + (n.1 ^ 2 : ℕ)
            ≤ ((C * n.1 ^ 2 : ℕ) : ℕ∞) + ((n.1 ^ 2 : ℕ) : ℕ∞) := add_le_add han le_rfl
        _ = (((C + 1) * n.1 ^ 2 : ℕ) : ℕ∞) := by
          rw [← Nat.cast_add, add_mul, one_mul]
        _ ≤ ((bRep n ^ N : curveDomain n.1) : PowerSeries ℚ).order := hlt_nat.le
    have hex : ∀ (n : CurveIndex),
        aRep n ≠ 0 →
        (aRep n : PowerSeries ℚ).order + (n.1 ^ 2 : ℕ) ≤
          ((bRep n ^ N : curveDomain n.1) : PowerSeries ℚ).order →
        ∃ q : curveDomain n.1,
          aRep n * q = bRep n ^ N ∧
            (aRep n : PowerSeries ℚ).order + (q : PowerSeries ℚ).order =
              ((bRep n ^ N : curveDomain n.1) : PowerSeries ℚ).order :=
      fun _ hn0 hord ↦ exists_mul_eq_in_curveSubalgebra_of_order_add_sq_le hn0 hord
    let qRep (n : CurveIndex) : curveDomain n.1 :=
      if h : aRep n ≠ 0 ∧
          (aRep n : PowerSeries ℚ).order + (n.1 ^ 2 : ℕ) ≤
            ((bRep n ^ N : curveDomain n.1) : PowerSeries ℚ).order then
        (hex n h.1 h.2).choose
      else
        0
    refine ⟨N, ?_⟩
    rw [Ideal.mem_span_singleton]
    refine ⟨(qRep : curveUltraproduct U), ?_⟩
    rw [← Product.coe_pow, ← Product.coe_mul, Product.coe_eq]
    filter_upwards [ha_ne, hgood] with n hn0 hord
    have hspec := (hex n hn0 hord).choose_spec
    change bRep n ^ N = aRep n * qRep n
    have hq_eq : qRep n = (hex n hn0 hord).choose := by
      dsimp only [qRep]
      exact dite_eq_left ⟨hn0, hord⟩
    rw [hq_eq]
    exact hspec.1.symm

end DivisibilityAndRadical

/-! ### The One-Dimensional Coherent Local Domain $R = (A / P)_{Q / P}$ -/

section CounterexampleRing

/-- The quotient integral domain $A / P$. -/
abbrev quotDomain (U : Ultrafilter CurveIndex) : Type :=
  curveUltraproduct U ⧸ cutP U

/-- The quotient ring `quotDomain U = A / P` is an integral domain. -/
theorem isDomain_quotDomain (U : Ultrafilter CurveIndex) :
    IsDomain (quotDomain U) :=
  Ideal.Quotient.isDomain (cutP U)

/-- The image prime ideal $\bar Q = Q / P$ in `quotDomain U = A / P`. -/
noncomputable def primeQBar (U : Ultrafilter CurveIndex) : Ideal (quotDomain U) :=
  (cutQ U).map (Ideal.Quotient.mk (cutP U))

/-- Unfolding identity for `primeQBar`. -/
theorem primeQBar_def (U : Ultrafilter CurveIndex) :
    primeQBar U = (cutQ U).map (Ideal.Quotient.mk (cutP U)) := by
  rfl

/-- The ideal `primeQBar U = Q / P` is prime in `quotDomain U = A / P`. -/
theorem isPrime_primeQBar (U : Ultrafilter CurveIndex) : (primeQBar U).IsPrime :=
  Ideal.isPrime_map_quotientMk_of_isPrime (cutP_le_cutQ U)

/-- Scoped `IsPrime` instance for `primeQBar U`. -/
scoped instance instIsPrimePrimeQBar (U : Ultrafilter CurveIndex) : (primeQBar U).IsPrime :=
  isPrime_primeQBar U

/-- Membership characterization for `primeQBar U`: `[x] ∈ Q / P ↔ x ∈ Q`. -/
theorem mem_primeQBar_mk_iff (U : Ultrafilter CurveIndex) (x : curveUltraproduct U) :
    Ideal.Quotient.mk (cutP U) x ∈ primeQBar U ↔ x ∈ cutQ U := by
  have hcomap : (primeQBar U).comap (Ideal.Quotient.mk (cutP U)) = cutQ U := by
    rw [primeQBar_def, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    change cutQ U ⊔ RingHom.ker (Ideal.Quotient.mk (cutP U)) = cutQ U
    rw [Ideal.mk_ker, sup_of_le_left (cutP_le_cutQ U)]
  rw [← hcomap, Ideal.mem_comap]

/-- The localized quotient ring $R = (A / P)_{Q / P}$. -/
abbrev counterexampleRing (U : Ultrafilter CurveIndex) : Type :=
  Localization.AtPrime (primeQBar U)

/-- The localized ring `counterexampleRing U` is an integral domain. -/
theorem isDomain_counterexampleRing (U : Ultrafilter CurveIndex) :
    IsDomain (counterexampleRing U) :=
  IsLocalization.isDomain_of_local_atPrime (isPrime_primeQBar U)

/-- Scoped `IsDomain` instance for `counterexampleRing U`. -/
scoped instance instIsDomainCounterexampleRing (U : Ultrafilter CurveIndex) :
    IsDomain (counterexampleRing U) :=
  isDomain_counterexampleRing U

/-- The localized ring `counterexampleRing U` is a local ring. -/
theorem isLocalRing_counterexampleRing (U : Ultrafilter CurveIndex) :
    IsLocalRing (counterexampleRing U) :=
  inferInstance

/-- The quotient ring `quotDomain U = A / P` is coherent. -/
theorem isCoherentRing_quotDomain (U : Ultrafilter CurveIndex) :
    TauCeti.IsCoherentRing (quotDomain U) := by
  have : TauCeti.IsCoherentRing (curveUltraproduct U) := isCoherentRing_curveUltraproduct U
  exact isCoherentRing_quotient_of_forall_notMem_span_singleton_mul_eq
    (fun a ha ↦ span_singleton_mul_cutP U ha)

/-- The localized quotient ring `counterexampleRing U = (A / P)_{Q / P}` is coherent. -/
theorem isCoherentRing_counterexampleRing (U : Ultrafilter CurveIndex) :
    TauCeti.IsCoherentRing (counterexampleRing U) := by
  have : TauCeti.IsCoherentRing (quotDomain U) := isCoherentRing_quotDomain U
  exact TauCeti.IsCoherentRing.localization (primeQBar U).primeCompl

/-- The maximal ideal of `counterexampleRing U` is the extension of `primeQBar U = Q / P`. -/
theorem maximalIdeal_counterexampleRing (U : Ultrafilter CurveIndex) :
    IsLocalRing.maximalIdeal (counterexampleRing U) =
      (primeQBar U).map (algebraMap (quotDomain U) (counterexampleRing U)) :=
  (Localization.AtPrime.map_eq_maximalIdeal (I := primeQBar U)).symm

/-- The only prime ideals of `counterexampleRing U` are `⊥` and its maximal ideal. -/
theorem isPrime_eq_bot_or_maximalIdeal_counterexampleRing (U : Ultrafilter CurveIndex)
    (p : Ideal (counterexampleRing U)) (hp : p.IsPrime) :
    p = ⊥ ∨ p = IsLocalRing.maximalIdeal (counterexampleRing U) := by
  let q : Ideal (quotDomain U) := p.under (quotDomain U)
  have hq_map : q.map (algebraMap (quotDomain U) (counterexampleRing U)) = p :=
    IsLocalization.map_under (primeQBar U).primeCompl (counterexampleRing U) p
  have hp_le : p ≤ IsLocalRing.maximalIdeal (counterexampleRing U) :=
    IsLocalRing.le_maximalIdeal hp.ne_top
  have hq_le : q ≤ primeQBar U :=
    (Ideal.comap_mono hp_le).trans_eq
      (Localization.AtPrime.under_maximalIdeal (I := primeQBar U))
  let qA : Ideal (curveUltraproduct U) := q.comap (Ideal.Quotient.mk (cutP U))
  have hqA_map : qA.map (Ideal.Quotient.mk (cutP U)) = q :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective q
  have hP_le_qA : cutP U ≤ qA := by
    intro x hx
    change Ideal.Quotient.mk (cutP U) x ∈ q
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact q.zero_mem
  have hqA_le_Q : qA ≤ cutQ U := by
    intro x hx
    exact (mem_primeQBar_mk_iff U x).mp (hq_le hx)
  by_cases hqA_eq : qA = cutP U
  · left
    have hq_bot : q = ⊥ := by
      rw [← hqA_map, hqA_eq, Ideal.map_quotient_self]
    rw [← hq_map, hq_bot, Ideal.map_bot]
  · right
    have hex : ∃ a ∈ qA, a ∉ cutP U := by
      by_contra! hall
      exact hqA_eq (le_antisymm hall hP_le_qA)
    obtain ⟨a, haqA, haP⟩ := hex
    have hqA_prime : qA.IsPrime := Ideal.IsPrime.comap (Ideal.Quotient.mk (cutP U))
    have hrad : (Ideal.span {a}).radical = cutQ U :=
      radical_span_singleton_eq_cutQ U (hqA_le_Q haqA) haP
    have hQ_le_qA : cutQ U ≤ qA := by
      rw [← hrad]
      exact hqA_prime.isRadical.radical_le_iff.mpr
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haqA))
    have hqA_eq_Q : qA = cutQ U := le_antisymm hqA_le_Q hQ_le_qA
    have hq_eq : q = primeQBar U := by
      rw [← hqA_map, hqA_eq_Q, primeQBar_def]
    rw [← hq_map, hq_eq, maximalIdeal_counterexampleRing]

/-- The image $\bar u \in R$ of the witnessing element $u = [t^{n^2}] \in A$. -/
noncomputable def elemUBar (U : Ultrafilter CurveIndex) : counterexampleRing U :=
  algebraMap (quotDomain U) (counterexampleRing U) (Ideal.Quotient.mk (cutP U) (elemU U))

/-- Unfolding identity for `elemUBar`. -/
theorem elemUBar_def (U : Ultrafilter CurveIndex) :
    elemUBar U =
      algebraMap (quotDomain U) (counterexampleRing U) (Ideal.Quotient.mk (cutP U) (elemU U)) := by
  rfl

/-- The element $\bar u \in R$ is nonzero. -/
theorem elemUBar_ne_zero (U : Ultrafilter CurveIndex) : elemUBar U ≠ 0 := by
  intro h0
  have hinj : Function.Injective (algebraMap (quotDomain U) (counterexampleRing U)) :=
    IsLocalization.injective (counterexampleRing U) (primeQBar U).primeCompl_le_nonZeroDivisors
  have hq0 : Ideal.Quotient.mk (cutP U) (elemU U) = 0 := by
    apply hinj
    rw [map_zero]
    exact h0
  exact elemU_notMem_cutP U (Ideal.Quotient.eq_zero_iff_mem.mp hq0)

/-- The element $\bar u$ belongs to the maximal ideal of $R$. -/
theorem elemUBar_mem_maximalIdeal (U : Ultrafilter CurveIndex) :
    elemUBar U ∈ IsLocalRing.maximalIdeal (counterexampleRing U) := by
  rw [maximalIdeal_counterexampleRing, elemUBar_def]
  exact Ideal.mem_map_of_mem _ ((mem_primeQBar_mk_iff U (elemU U)).mpr (elemU_mem_cutQ U))

/-- In `counterexampleRing U`, the zero ideal is strictly contained in the maximal ideal. -/
theorem bot_lt_maximalIdeal_counterexampleRing (U : Ultrafilter CurveIndex) :
    (⊥ : Ideal (counterexampleRing U)) < IsLocalRing.maximalIdeal (counterexampleRing U) := by
  refine bot_lt_iff_ne_bot.mpr fun hbot ↦ elemUBar_ne_zero U ?_
  have hmem := elemUBar_mem_maximalIdeal U
  rwa [hbot, Ideal.mem_bot] at hmem

/-- The Krull dimension of `counterexampleRing U = (A / P)_{Q / P}` is equal to `1`. -/
theorem ringKrullDim_counterexampleRing_eq_one (U : Ultrafilter CurveIndex) :
    ringKrullDim (counterexampleRing U) = 1 := by
  refine le_antisymm ?_ ?_
  · change ringKrullDim (counterexampleRing U) ≤ ((1 : ℕ) : WithBot ℕ∞)
    rw [← Ring.krullDimLE_iff]
    refine Ring.KrullDimLE.mk₁' fun p hp0 hp ↦ ?_
    rcases isPrime_eq_bot_or_maximalIdeal_counterexampleRing U p hp with rfl | rfl
    · exact absurd rfl hp0
    · exact IsLocalRing.maximalIdeal.isMaximal (counterexampleRing U)
  · have hnz : elemUBar U ∈ nonZeroDivisors (counterexampleRing U) :=
      mem_nonZeroDivisors_of_ne_zero (elemUBar_ne_zero U)
    have hle : Ideal.span {elemUBar U} ≤ IsLocalRing.maximalIdeal (counterexampleRing U) :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (elemUBar_mem_maximalIdeal U))
    have hntop : Ideal.span {elemUBar U} ≠ ⊤ :=
      ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal _).ne_top hle
    have _ : Nontrivial (counterexampleRing U ⧸ Ideal.span {elemUBar U}) :=
      Ideal.Quotient.nontrivial_iff.mpr hntop
    have h0 : (0 : WithBot ℕ∞) ≤
        ringKrullDim (counterexampleRing U ⧸ Ideal.span {elemUBar U}) :=
      ringKrullDim_nonneg_of_nontrivial
    have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hnz
    calc
      (1 : WithBot ℕ∞) = 0 + 1 := (zero_add 1).symm
      _ ≤ ringKrullDim (counterexampleRing U ⧸ Ideal.span {elemUBar U}) + 1 :=
        add_le_add h0 le_rfl
      _ ≤ ringKrullDim (counterexampleRing U) := h1

end CounterexampleRing

end Papers.arxiv_2609_21013
