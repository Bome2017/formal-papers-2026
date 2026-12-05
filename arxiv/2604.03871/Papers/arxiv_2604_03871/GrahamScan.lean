module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianwei Li, Daniel Ovalle, Barnabas Poczos,
   Carl Laird, Ignacio Grossmann, Javier Pena, "Efficient Convexification of Kolmogorov-Arnold
   Networks with Polynomial Functional Forms Via a Continuous Graham Scan Approach",
   arXiv:2604.03871, https://arxiv.org/abs/2604.03871. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03871.ConvexIntervals
public import Papers.arxiv_2604_03871.Bitangent

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# Continuous Graham Scan Algorithm and Stack Invariants

Formalizes Section 3.3, Lemmas `\label{lemma.intervals}`, `\label{lemma.stack}` (including the
embedded stack claim), and
Algorithm `\label{alg:graham}` of `arXiv:2604.03871`.
-/

public section

namespace Papers.arxiv_2604_03871

open Set Filter Topology Polynomial

/-! ### 1. Triple-Interval Bitangent Properties -/

/-- Lemma `\label{lemma.intervals}`, strict slope ordering: if `I₁ < I₂ < I₃` and
`slope(bitan(I₁, I₂)) > slope(bitan(I₂, I₃))`, then `slope(bitan(I₁, I₃))` lies strictly
between them. -/
theorem bitan_triple_slopes_strict (p : Polynomial ℝ) {I₁ I₂ I₃ : ClosedInterval}
    (h12 : I₁.hi < I₂.lo) (h23 : I₂.hi < I₃.lo)
    (hslope : bitanSlope p I₂.lo I₂.hi I₃.lo I₃.hi < bitanSlope p I₁.lo I₁.hi I₂.lo I₂.hi) :
    bitanSlope p I₂.lo I₂.hi I₃.lo I₃.hi < bitanSlope p I₁.lo I₁.hi I₃.lo I₃.hi ∧
      bitanSlope p I₁.lo I₁.hi I₃.lo I₃.hi < bitanSlope p I₁.lo I₁.hi I₂.lo I₂.hi := by
  have h13 : I₁.hi < I₃.lo := h12.trans (I₂.le.trans_lt h23)
  have heq1 := restrictedConj_bitanSlope_eq p I₁.le I₂.le h12
  have heq2 := restrictedConj_bitanSlope_eq p I₂.le I₃.le h23
  refine ⟨?_, ?_⟩
  · by_contra! hle
    have h1 := (bitanSlope_le_iff p I₁.le I₃.le h13).mp hle
    have h2 := restrictedConj_gt_of_lt p I₁.le I₂.le h12 heq1 hslope
    linarith
  · apply (bitanSlope_lt_iff p I₁.le I₃.le h13).mpr
    have h2 := restrictedConj_lt_of_gt p I₂.le I₃.le h23 heq2 hslope
    linarith

/-- Lemma `\label{lemma.intervals}`, weak slope ordering. -/
theorem bitan_triple_slopes_le (p : Polynomial ℝ) {I₁ I₂ I₃ : ClosedInterval}
    (h12 : I₁.hi < I₂.lo) (h23 : I₂.hi < I₃.lo)
    (hslope : bitanSlope p I₂.lo I₂.hi I₃.lo I₃.hi ≤ bitanSlope p I₁.lo I₁.hi I₂.lo I₂.hi) :
    bitanSlope p I₂.lo I₂.hi I₃.lo I₃.hi ≤ bitanSlope p I₁.lo I₁.hi I₃.lo I₃.hi ∧
      bitanSlope p I₁.lo I₁.hi I₃.lo I₃.hi ≤ bitanSlope p I₁.lo I₁.hi I₂.lo I₂.hi := by
  rcases eq_or_lt_of_le hslope with heq | hlt
  · have h13 : I₁.hi < I₃.lo := h12.trans (I₂.le.trans_lt h23)
    have heq1 := restrictedConj_bitanSlope_eq p I₁.le I₂.le h12
    have heq2 := restrictedConj_bitanSlope_eq p I₂.le I₃.le h23
    obtain ⟨_, _, huniq⟩ := existsUnique_bitangent_slope p I₁.le I₃.le h13
    have hs1_eq : bitanSlope p I₁.lo I₁.hi I₂.lo I₂.hi = bitanSlope p I₁.lo I₁.hi I₃.lo I₃.hi :=
      (huniq _ (by dsimp only; rw [heq1, ← heq, heq2])).trans
        (huniq _ (restrictedConj_bitanSlope_eq p I₁.le I₃.le h13)).symm
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨h1, h2⟩ := bitan_triple_slopes_strict p h12 h23 hlt
    exact ⟨h1.le, h2.le⟩

/-- Lemma `\label{lemma.intervals}`, minorization gluing (`\eqref{slopes.glued}`): if
`bitan(I₁, I₂) ≤ p` on `[I₁.lo, I₂.hi]` and `bitan(I₂, I₃) ≤ p` on `[I₂.lo, I₃.hi]` with
`slope(bitan(I₂, I₃)) ≤ slope(bitan(I₁, I₂))`, then `bitan(I₁, I₃) ≤ p` on `[I₁.lo, I₃.hi]`. -/
theorem bitan_triple_minorizes (p : Polynomial ℝ) {I₁ I₂ I₃ : ClosedInterval}
    (h12 : I₁.hi < I₂.lo) (h23 : I₂.hi < I₃.lo)
    (hslope : bitanSlope p I₂.lo I₂.hi I₃.lo I₃.hi ≤ bitanSlope p I₁.lo I₁.hi I₂.lo I₂.hi)
    (hmin12 : ∀ x ∈ Icc I₁.lo I₂.hi, bitanFn p I₁.lo I₁.hi I₂.lo I₂.hi x ≤ p.eval x)
    (hmin23 : ∀ x ∈ Icc I₂.lo I₃.hi, bitanFn p I₂.lo I₂.hi I₃.lo I₃.hi x ≤ p.eval x) :
    ∀ x ∈ Icc I₁.lo I₃.hi, bitanFn p I₁.lo I₁.hi I₃.lo I₃.hi x ≤ p.eval x := by
  have h13 : I₁.hi < I₃.lo := h12.trans (I₂.le.trans_lt h23)
  obtain ⟨_, ⟨x₁, hx₁, hx₁_eq⟩, _⟩ := isBitangent_bitanFn p I₁.le I₂.le h12
  obtain ⟨_, _, ⟨x₃, hx₃, hx₃_eq⟩⟩ := isBitangent_bitanFn p I₂.le I₃.le h23
  have hbit13 := (isBitangent_bitanFn p I₁.le I₃.le h13).1
  obtain ⟨hs_lo, hs_hi⟩ := bitan_triple_slopes_le p h12 h23 hslope
  have hx₁_le : bitanFn p I₁.lo I₁.hi I₃.lo I₃.hi x₁ ≤ bitanFn p I₁.lo I₁.hi I₂.lo I₂.hi x₁ := by
    simp only [bitanFn_apply]; linarith [hbit13 x₁ (Or.inl hx₁)]
  have hx₃_le : bitanFn p I₁.lo I₁.hi I₃.lo I₃.hi x₃ ≤ bitanFn p I₂.lo I₂.hi I₃.lo I₃.hi x₃ := by
    simp only [bitanFn_apply]; linarith [hbit13 x₃ (Or.inr hx₃)]
  intro x hx
  by_cases hx2 : x ≤ I₂.hi
  · rcases le_or_gt x₁ x with hx1_le_x | hx_lt_x1
    · have hmul : bitanSlope p I₁.lo I₁.hi I₃.lo I₃.hi * (x - x₁) ≤
          bitanSlope p I₁.lo I₁.hi I₂.lo I₂.hi * (x - x₁) :=
        mul_le_mul_of_nonneg_right hs_hi (sub_nonneg.mpr hx1_le_x)
      have hfn : bitanFn p I₁.lo I₁.hi I₃.lo I₃.hi x ≤
          bitanFn p I₁.lo I₁.hi I₂.lo I₂.hi x := by
        simp only [bitanFn_apply] at hx₁_le ⊢; linarith
      exact hfn.trans (hmin12 x ⟨hx.1, hx2⟩)
    · exact hbit13 x (Or.inl ⟨hx.1, hx_lt_x1.le.trans hx₁.2⟩)
  · push Not at hx2
    rcases le_or_gt x x₃ with hx_le_x3 | hx3_lt_x
    · have hmul : bitanSlope p I₂.lo I₂.hi I₃.lo I₃.hi * (x₃ - x) ≤
          bitanSlope p I₁.lo I₁.hi I₃.lo I₃.hi * (x₃ - x) :=
        mul_le_mul_of_nonneg_right hs_lo (sub_nonneg.mpr hx_le_x3)
      have hfn : bitanFn p I₁.lo I₁.hi I₃.lo I₃.hi x ≤
          bitanFn p I₂.lo I₂.hi I₃.lo I₃.hi x := by
        simp only [bitanFn_apply] at hx₃_le ⊢; linarith
      exact hfn.trans (hmin23 x ⟨I₂.le.trans hx2.le, hx.2⟩)
    · exact hbit13 x (Or.inr ⟨hx₃.1.trans hx3_lt_x.le, hx.2⟩)

/-! ### 2. Contact-Point Ordering and One-Sided Derivative Bounds -/

theorem bitangent_left_deriv_le {p : Polynomial ℝ} {a₁ b₁ a₂ b₂ s c xL : ℝ}
    (hbit : IsBitangent p a₁ b₁ a₂ b₂ s c) (hxL : xL ∈ Icc a₁ b₁)
    (hcontact : s * xL + c = p.eval xL) (hlt : a₁ < xL) :
    (Polynomial.derivative p).eval xL ≤ s := by
  have htend : Tendsto (slope (fun x ↦ p.eval x) xL) (𝓝[<] xL)
      (𝓝 ((Polynomial.derivative p).eval xL)) :=
    (hasDerivAt_iff_tendsto_slope.mp (p.hasDerivAt xL)).mono_left
      (nhdsWithin_mono xL fun _ hx ↦ ne_of_lt hx)
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT hlt] with x hx
  rw [slope_def_field]
  have hsub : x - xL < 0 := sub_neg.mpr hx.2
  have hle_p : s * x + c ≤ p.eval x := hbit.1 x (Or.inl ⟨hx.1.le, hx.2.le.trans hxL.2⟩)
  exact (div_le_iff_of_neg hsub).mpr (by linarith)

theorem bitangent_right_deriv_ge {p : Polynomial ℝ} {a₁ b₁ a₂ b₂ s c xU : ℝ}
    (hbit : IsBitangent p a₁ b₁ a₂ b₂ s c) (hxU : xU ∈ Icc a₂ b₂)
    (hcontact : s * xU + c = p.eval xU) (hlt : xU < b₂) :
    s ≤ (Polynomial.derivative p).eval xU := by
  have htend : Tendsto (slope (fun x ↦ p.eval x) xU) (𝓝[>] xU)
      (𝓝 ((Polynomial.derivative p).eval xU)) :=
    (hasDerivAt_iff_tendsto_slope.mp (p.hasDerivAt xU)).mono_left
      (nhdsWithin_mono xU fun _ hx ↦ ne_of_gt hx)
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT hlt] with x hx
  rw [slope_def_field]
  have hsub : 0 < x - xU := sub_pos.mpr hx.1
  have hle_p : s * x + c ≤ p.eval x := hbit.1 x (Or.inr ⟨hxU.1.trans hx.1.le, hx.2.le⟩)
  exact (le_div_iff₀ hsub).mpr (by linarith)

/-- Lemma `\label{lemma.slopes}`: for consecutive bitangents with strictly increasing slopes
`s₁ < s₂`, the contact points in `I₂` satisfy `x₁^U ≤ x₂^L`, and one-sided interior contact
points satisfy the derivative inequalities `p'(x₁^L) ≤ s₁`, `s₁ ≤ p'(x₁^U)`, `p'(x₂^L) ≤ s₂`,
and `s₂ ≤ p'(x₂^U)`. -/
theorem bitan_contact_order_and_deriv (p : Polynomial ℝ) {I₁ I₂ I₃ : ClosedInterval}
    (h12 : I₁.hi < I₂.lo) (h23 : I₂.hi < I₃.lo)
    (hslope : bitanSlope p I₁.lo I₁.hi I₂.lo I₂.hi < bitanSlope p I₂.lo I₂.hi I₃.lo I₃.hi)
    {x₁L x₁U x₂L x₂U : ℝ}
    (hx₁L : x₁L ∈ I₁.toSet) (hcontact₁L : bitanFn p I₁.lo I₁.hi I₂.lo I₂.hi x₁L = p.eval x₁L)
    (hx₁U : x₁U ∈ I₂.toSet) (hcontact₁U : bitanFn p I₁.lo I₁.hi I₂.lo I₂.hi x₁U = p.eval x₁U)
    (hx₂L : x₂L ∈ I₂.toSet) (hcontact₂L : bitanFn p I₂.lo I₂.hi I₃.lo I₃.hi x₂L = p.eval x₂L)
    (hx₂U : x₂U ∈ I₃.toSet) (hcontact₂U : bitanFn p I₂.lo I₂.hi I₃.lo I₃.hi x₂U = p.eval x₂U) :
    x₁U ≤ x₂L ∧
      (I₁.lo < x₁L → (Polynomial.derivative p).eval x₁L ≤ bitanSlope p I₁.lo I₁.hi I₂.lo I₂.hi) ∧
      (x₁U < I₂.hi → bitanSlope p I₁.lo I₁.hi I₂.lo I₂.hi ≤ (Polynomial.derivative p).eval x₁U) ∧
      (I₂.lo < x₂L → (Polynomial.derivative p).eval x₂L ≤ bitanSlope p I₂.lo I₂.hi I₃.lo I₃.hi) ∧
      (x₂U < I₃.hi →
        bitanSlope p I₂.lo I₂.hi I₃.lo I₃.hi ≤ (Polynomial.derivative p).eval x₂U) := by
  have hbit1 := isBitangent_bitanFn p I₁.le I₂.le h12
  have hbit2 := isBitangent_bitanFn p I₂.le I₃.le h23
  have horder : x₁U ≤ x₂L := by
    have h1 := hbit1.1 x₂L (Or.inr hx₂L)
    have h2 := hbit2.1 x₁U (Or.inl hx₁U)
    simp only [bitanFn_apply] at hcontact₁U hcontact₂L
    have hmul : (bitanSlope p I₂.lo I₂.hi I₃.lo I₃.hi -
        bitanSlope p I₁.lo I₁.hi I₂.lo I₂.hi) * (x₁U - x₂L) ≤ 0 := by linarith
    have hdiff : x₁U - x₂L ≤ 0 :=
      nonpos_of_mul_nonpos_right hmul (sub_pos.mpr hslope)
    linarith
  exact ⟨horder,
    bitangent_left_deriv_le hbit1 hx₁L hcontact₁L,
    bitangent_right_deriv_ge hbit1 hx₁U hcontact₁U,
    bitangent_left_deriv_le hbit2 hx₂L hcontact₂L,
    bitangent_right_deriv_ge hbit2 hx₂U hcontact₂U⟩

/-! ### 3. Continuous Graham Scan and Stack Invariant
-/

/-- Default closed interval `[0, 0]` used for totalized `List.getD` indexing. -/
def fallbackInterval : ClosedInterval := ⟨0, 0, le_rfl⟩

private theorem getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- Inner `while` loop of Continuous Graham Scan: pops top stack entries
`(a, b)` whose bitangent slope is greater than or equal to the candidate slope for `(j, m)`,
updating the left interval index to `a` and incrementing the bitangent evaluation counter. -/
noncomputable def continuousGrahamPop (p : Polynomial ℝ) (CI : List ClosedInterval) :
    List (ℕ × ℕ) → ℕ → ℕ → ℕ → List (ℕ × ℕ) × ℕ
  | [], j, m, q => ([(j, m)], q)
  | (a, b) :: rest, j, m, q =>
      let Ia := CI.getD a fallbackInterval
      let Ib := CI.getD b fallbackInterval
      let Ij := CI.getD j fallbackInterval
      let Im := CI.getD m fallbackInterval
      if bitanSlope p Ij.lo Ij.hi Im.lo Im.hi ≤
          bitanSlope p Ia.lo Ia.hi Ib.lo Ib.hi then
        continuousGrahamPop p CI rest a m (q + 1)
      else
        ((j, m) :: (a, b) :: rest, q)

/-- Single outer iteration of Continuous Graham Scan. -/
noncomputable def continuousGrahamStep (p : Polynomial ℝ) (CI : List ClosedInterval)
    (st : List (ℕ × ℕ) × ℕ) (i : ℕ) : List (ℕ × ℕ) × ℕ :=
  continuousGrahamPop p CI st.1 i (i + 1) (st.2 + 1)

/-- Prefix execution of `steps` outer iterations of Continuous Graham Scan. -/
noncomputable def continuousGrahamRun (p : Polynomial ℝ) (CI : List ClosedInterval)
    (steps : ℕ) : List (ℕ × ℕ) × ℕ :=
  (List.range steps).foldl (continuousGrahamStep p CI) ([], 0)

/-- Continuous Graham Scan: returns the final stack of bitangent
interval-index pairs `[(i_1, i_2), ..., (i_r, i_{r+1})]` ordered from bottom to top. -/
noncomputable def continuousGrahamScan (p : Polynomial ℝ) (xL xU : ℝ) (h : xL ≤ xU) :
    List (ℕ × ℕ) :=
  let CI := convexIntervals p xL xU h
  (continuousGrahamRun p CI (CI.length - 1)).1.reverse

/-- Total number of `bitan` evaluations performed by Continuous Graham Scan. -/
@[expose] noncomputable def continuousGrahamQueries
    (p : Polynomial ℝ) (xL xU : ℝ) (h : xL ≤ xU) : ℕ :=
  let CI := convexIntervals p xL xU h
  (continuousGrahamRun p CI (CI.length - 1)).2

theorem continuousGrahamQueries_def (p : Polynomial ℝ) (xL xU : ℝ) (h : xL ≤ xU) :
    continuousGrahamQueries p xL xU h =
      (continuousGrahamRun p (convexIntervals p xL xU h)
        ((convexIntervals p xL xU h).length - 1)).2 :=
  rfl

/-- Top-of-stack invariant for `continuousGrahamPop`. -/
def TopStackInv (p : Polynomial ℝ) (CI : List ClosedInterval) (m : ℕ)
    (S : List (ℕ × ℕ)) : Prop :=
  S ≠ [] ∧
    (∀ hne : S ≠ [], (S.head hne).2 = m) ∧
    (∀ hne : S ≠ [], (S.getLast hne).1 = 0) ∧
    (∀ e ∈ S, e.1 < e.2 ∧ e.2 ≤ m) ∧
    S.IsChain (fun e₁ e₂ ↦ e₂.2 = e₁.1) ∧
    (∀ e ∈ S, ∀ x ∈ Icc (CI.getD e.1 fallbackInterval).lo (CI.getD e.2 fallbackInterval).hi,
      bitanFn p (CI.getD e.1 fallbackInterval).lo (CI.getD e.1 fallbackInterval).hi
        (CI.getD e.2 fallbackInterval).lo (CI.getD e.2 fallbackInterval).hi x ≤ p.eval x) ∧
    S.IsChain (fun e₁ e₂ ↦
      bitanSlope p (CI.getD e₂.1 fallbackInterval).lo (CI.getD e₂.1 fallbackInterval).hi
        (CI.getD e₂.2 fallbackInterval).lo (CI.getD e₂.2 fallbackInterval).hi <
      bitanSlope p (CI.getD e₁.1 fallbackInterval).lo (CI.getD e₁.1 fallbackInterval).hi
        (CI.getD e₁.2 fallbackInterval).lo (CI.getD e₁.2 fallbackInterval).hi)

private theorem getD_hi_lt_lo_of_pairwise {CI : List ClosedInterval}
    (hpw : CI.Pairwise (fun I₁ I₂ ↦ I₁.hi < I₂.lo)) {a b : ℕ} (hab : a < b) (hb : b < CI.length) :
    (CI.getD a fallbackInterval).hi < (CI.getD b fallbackInterval).lo := by
  rw [List.pairwise_iff_getElem] at hpw
  rw [getD_eq_getElem CI fallbackInterval (hab.trans hb), getD_eq_getElem CI fallbackInterval hb]
  exact hpw a b (hab.trans hb) hb hab

private theorem isChain_snd_le_head :
    ∀ {l : List (ℕ × ℕ)} (hne : l ≠ []),
      l.IsChain (fun e₁ e₂ ↦ e₂.2 = e₁.1) →
      (∀ e ∈ l, e.1 < e.2) →
      ∀ e ∈ l, e.2 ≤ (l.head hne).2
  | [], hne, _, _, _, _ => False.elim (hne rfl)
  | [_], _, _, _, e, he => by rw [List.mem_singleton] at he; subst he; exact le_rfl
  | x :: y :: tl, _, hch, hb, e, he => by
      have hch_c := List.isChain_cons_cons.mp hch
      rcases List.mem_cons.mp he with rfl | he'
      · exact le_rfl
      · exact (isChain_snd_le_head (List.cons_ne_nil y tl) hch_c.2
          (fun z hz ↦ hb z (List.mem_cons_of_mem _ hz)) e he').trans
          (hch_c.1.le.trans (hb x List.mem_cons_self).le)

/-- Embedded Claim and `while`-loop invariant for `\label{lemma.stack}`: `continuousGrahamPop`
preserves the chain, minorization, strict slope monotonicity, and potential `q + S.length`. -/
theorem continuousGrahamPop_claim (p : Polynomial ℝ) {CI : List ClosedInterval}
    (hpw : CI.Pairwise (fun I₁ I₂ ↦ I₁.hi < I₂.lo)) :
    ∀ (S : List (ℕ × ℕ)) (j m q : ℕ),
      m < CI.length → j < m →
      (∀ x ∈ Icc (CI.getD j fallbackInterval).lo (CI.getD m fallbackInterval).hi,
        bitanFn p (CI.getD j fallbackInterval).lo (CI.getD j fallbackInterval).hi
          (CI.getD m fallbackInterval).lo (CI.getD m fallbackInterval).hi x ≤ p.eval x) →
      ((S = [] ∧ j = 0) ∨ TopStackInv p CI j S) →
      let res := continuousGrahamPop p CI S j m q
      TopStackInv p CI m res.1 ∧ res.2 + res.1.length = q + S.length + 1
  | [], j, m, q, _, hjm, hmin, hst => by
      have hj0 : j = 0 := by
        rcases hst with ⟨_, h⟩ | ⟨hne, _⟩
        · exact h
        · exact False.elim (hne rfl)
      subst hj0
      dsimp only [continuousGrahamPop]
      refine ⟨⟨by simp, fun _ ↦ rfl, fun _ ↦ rfl, ?_, List.isChain_singleton _, ?_,
        List.isChain_singleton _⟩, ?_⟩
      · intro e he; rw [List.mem_singleton] at he; subst he; exact ⟨hjm, le_rfl⟩
      · intro e he; rw [List.mem_singleton] at he; subst he; exact hmin
      · simp
  | (a, b) :: rest, j, m, q, hm_len, hjm, hmin, hst => by
      have hinv : TopStackInv p CI j ((a, b) :: rest) := by
        rcases hst with ⟨hne, _⟩ | hinv
        · exact False.elim (List.cons_ne_nil _ _ hne)
        · exact hinv
      obtain ⟨_, hhd, hlast, hbnds, hchain, hmins, hslopes⟩ := hinv
      have hbj : b = j := hhd (List.cons_ne_nil _ _)
      subst hbj
      have hab : a < b := (hbnds (a, b) (List.mem_cons_self ..)).1
      have h12 : (CI.getD a fallbackInterval).hi < (CI.getD b fallbackInterval).lo :=
        getD_hi_lt_lo_of_pairwise hpw hab (hjm.trans hm_len)
      have h23 : (CI.getD b fallbackInterval).hi < (CI.getD m fallbackInterval).lo :=
        getD_hi_lt_lo_of_pairwise hpw hjm hm_len
      dsimp only [continuousGrahamPop]
      split_ifs with hslope
      · have hmin_am : ∀ x ∈ Icc (CI.getD a fallbackInterval).lo (CI.getD m fallbackInterval).hi,
            bitanFn p (CI.getD a fallbackInterval).lo (CI.getD a fallbackInterval).hi
              (CI.getD m fallbackInterval).lo (CI.getD m fallbackInterval).hi x ≤ p.eval x :=
          bitan_triple_minorizes p h12 h23 hslope
            (hmins (a, b) (List.mem_cons_self ..)) hmin
        have hrest_inv : (rest = [] ∧ a = 0) ∨ TopStackInv p CI a rest := by
          cases rest with
          | nil => left; exact ⟨rfl, hlast (List.cons_ne_nil _ _)⟩
          | cons e₂ tl =>
              right
              have hchain_cons := List.isChain_cons_cons.mp hchain
              have hslopes_cons := List.isChain_cons_cons.mp hslopes
              refine ⟨List.cons_ne_nil _ _, fun _ ↦ hchain_cons.1,
                fun _ ↦ by simpa using hlast (List.cons_ne_nil _ _), ?_,
                hchain_cons.2, fun e he ↦ hmins e (List.mem_cons_of_mem _ he), hslopes_cons.2⟩
              intro e he
              refine ⟨(hbnds e (List.mem_cons_of_mem _ he)).1, ?_⟩
              exact (isChain_snd_le_head (List.cons_ne_nil e₂ tl) hchain_cons.2
                (fun z hz ↦ (hbnds z (List.mem_cons_of_mem _ hz)).1) e he).trans
                hchain_cons.1.le
        obtain ⟨hres_inv, hres_pot⟩ :=
          continuousGrahamPop_claim p hpw rest a m (q + 1) hm_len (hab.trans hjm) hmin_am hrest_inv
        refine ⟨hres_inv, ?_⟩
        simp only [List.length_cons] at hres_pot ⊢
        rw [hres_pot]; ring
      · push Not at hslope
        refine ⟨⟨List.cons_ne_nil _ _, fun _ ↦ rfl,
          fun _ ↦ by simpa using hlast (List.cons_ne_nil _ _), ?_,
          List.isChain_cons_cons.mpr ⟨rfl, hchain⟩, ?_,
          List.isChain_cons_cons.mpr ⟨hslope, hslopes⟩⟩, ?_⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · exact ⟨hjm, le_rfl⟩
          · have hb_e := hbnds e he'; exact ⟨hb_e.1, hb_e.2.trans hjm.le⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · exact hmin
          · exact hmins e he'
        · simp only [List.length_cons]; ring

private theorem consecutive_bitan_minorizes (p : Polynomial ℝ) (xL xU : ℝ) (h : xL ≤ xU)
    {i : ℕ} (hi : i + 1 < (convexIntervals p xL xU h).length) :
    let CI := convexIntervals p xL xU h
    ∀ x ∈ Icc (CI.getD i fallbackInterval).lo (CI.getD (i + 1) fallbackInterval).hi,
      bitanFn p (CI.getD i fallbackInterval).lo (CI.getD i fallbackInterval).hi
        (CI.getD (i + 1) fallbackInterval).lo (CI.getD (i + 1) fallbackInterval).hi x ≤
        p.eval x := by
  set CI := convexIntervals p xL xU h
  have hpw := convexIntervals_pairwise_lt p xL xU h
  have hconc_chain := concaveOn_gap_convexIntervals p xL xU h
  rw [List.isChain_iff_getElem] at hconc_chain
  have hconc : ConcaveOn ℝ (Icc (CI.getD i fallbackInterval).hi
      (CI.getD (i + 1) fallbackInterval).lo) p.eval := by
    rw [getD_eq_getElem CI fallbackInterval (Nat.lt_of_succ_lt hi),
      getD_eq_getElem CI fallbackInterval hi]
    exact hconc_chain i hi
  have h12 : (CI.getD i fallbackInterval).hi < (CI.getD (i + 1) fallbackInterval).lo :=
    getD_hi_lt_lo_of_pairwise hpw (Nat.lt_succ_self i) hi
  exact bitanFn_le_of_concave_gap p (CI.getD i fallbackInterval).le
    (CI.getD (i + 1) fallbackInterval).le h12 hconc

theorem continuousGrahamRun_inv (p : Polynomial ℝ) (xL xU : ℝ) (h : xL ≤ xU) :
    ∀ m ≤ (convexIntervals p xL xU h).length - 1,
      let CI := convexIntervals p xL xU h
      let res := continuousGrahamRun p CI m
      ((m = 0 ∧ res.1 = []) ∨ (1 ≤ m ∧ TopStackInv p CI m res.1)) ∧
        res.2 + res.1.length = 2 * m
  | 0, _ => by simp [continuousGrahamRun]
  | i + 1, hm => by
      have hi_le : i ≤ (convexIntervals p xL xU h).length - 1 := Nat.le_of_succ_le hm
      have hi1_lt : i + 1 < (convexIntervals p xL xU h).length := by
        have hpos : 1 ≤ (convexIntervals p xL xU h).length :=
          List.length_pos_iff.mpr (convexIntervals_nonempty p xL xU h)
        omega
      obtain ⟨hprev, hpot⟩ := continuousGrahamRun_inv p xL xU h i hi_le
      dsimp only
      set CI := convexIntervals p xL xU h
      have hrun_succ : continuousGrahamRun p CI (i + 1) =
          continuousGrahamStep p CI (continuousGrahamRun p CI i) i := by
        simp [continuousGrahamRun, List.range_succ]
      rw [hrun_succ]
      dsimp only [continuousGrahamStep]
      have hst : ((continuousGrahamRun p CI i).1 = [] ∧ i = 0) ∨
          TopStackInv p CI i (continuousGrahamRun p CI i).1 := by
        rcases hprev with ⟨rfl, hnil⟩ | ⟨_, hinv⟩
        · exact Or.inl ⟨hnil, rfl⟩
        · exact Or.inr hinv
      obtain ⟨hinv', hpot'⟩ := continuousGrahamPop_claim p (convexIntervals_pairwise_lt p xL xU h)
        (continuousGrahamRun p CI i).1 i (i + 1) ((continuousGrahamRun p CI i).2 + 1)
        hi1_lt (Nat.lt_succ_self i) (consecutive_bitan_minorizes p xL xU h hi1_lt) hst
      refine ⟨Or.inr ⟨Nat.succ_le_succ (Nat.zero_le i), hinv'⟩, ?_⟩
      dsimp only [CI] at hpot hpot' ⊢
      omega

/-- Lemma `\label{lemma.stack}`: at the end of iteration `i` (`i < k = |CI| - 1`), the reversed
stack `S = [(i_1, i_2), ..., (i_r, i_{r+1})]` satisfies `0 = i_1 < ... < i_{r+1} = i + 1`,
each bitangent minorizes `p.eval` on `[CI[i_t].lo, CI[i_{t+1}].hi]`, adjacent slopes strictly
increase, and total bitangent evaluations are at most `2 * (i + 1)`. -/
theorem continuousGrahamScan_step_inv (p : Polynomial ℝ) (xL xU : ℝ) (h : xL ≤ xU)
    {i : ℕ} (hi : i < (convexIntervals p xL xU h).length - 1) :
    let CI := convexIntervals p xL xU h
    let S := (continuousGrahamRun p CI (i + 1)).1.reverse
    S ≠ [] ∧
      (∀ hne : S ≠ [], (S.head hne).1 = 0) ∧
      (∀ hne : S ≠ [], (S.getLast hne).2 = i + 1) ∧
      (∀ e ∈ S, e.1 < e.2 ∧ e.2 ≤ i + 1) ∧
      S.IsChain (fun e₁ e₂ ↦ e₁.2 = e₂.1) ∧
      (∀ e ∈ S, ∀ x ∈ Icc (CI.getD e.1 fallbackInterval).lo (CI.getD e.2 fallbackInterval).hi,
        bitanFn p (CI.getD e.1 fallbackInterval).lo (CI.getD e.1 fallbackInterval).hi
          (CI.getD e.2 fallbackInterval).lo (CI.getD e.2 fallbackInterval).hi x ≤ p.eval x) ∧
      S.IsChain (fun e₁ e₂ ↦
        bitanSlope p (CI.getD e₁.1 fallbackInterval).lo (CI.getD e₁.1 fallbackInterval).hi
          (CI.getD e₁.2 fallbackInterval).lo (CI.getD e₁.2 fallbackInterval).hi <
        bitanSlope p (CI.getD e₂.1 fallbackInterval).lo (CI.getD e₂.1 fallbackInterval).hi
          (CI.getD e₂.2 fallbackInterval).lo (CI.getD e₂.2 fallbackInterval).hi) ∧
      (continuousGrahamRun p CI (i + 1)).2 ≤ 2 * (i + 1) := by
  obtain ⟨hdisj, hpot⟩ := continuousGrahamRun_inv p xL xU h (i + 1) (Nat.succ_le_of_lt hi)
  rcases hdisj with ⟨h0, _⟩ | ⟨_, hne, hhd, hlast, hbnds, hchain, hmins, hslopes⟩
  · omega
  · dsimp only
    refine ⟨List.reverse_ne_nil_iff.mpr hne, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
    · intro _; rw [List.head_reverse]; exact hlast hne
    · intro _; rw [List.getLast_reverse]; exact hhd hne
    · intro e he; exact hbnds e (List.mem_reverse.mp he)
    · exact List.isChain_reverse.mpr (hchain.imp fun {_ _} hxy ↦ hxy)
    · intro e he; exact hmins e (List.mem_reverse.mp he)
    · exact List.isChain_reverse.mpr (hslopes.imp fun {_ _} hxy ↦ hxy)


/-- Output stack invariant for `continuousGrahamScan`. -/
theorem continuousGrahamScan_inv (p : Polynomial ℝ) (xL xU : ℝ) (h : xL ≤ xU) :
    let CI := convexIntervals p xL xU h
    let S := continuousGrahamScan p xL xU h
    (CI.length = 1 ∧ S = []) ∨
      (2 ≤ CI.length ∧ S ≠ [] ∧
        (∀ hne : S ≠ [], (S.head hne).1 = 0) ∧
        (∀ hne : S ≠ [], (S.getLast hne).2 = CI.length - 1) ∧
        (∀ e ∈ S, e.1 < e.2 ∧ e.2 ≤ CI.length - 1) ∧
        S.IsChain (fun e₁ e₂ ↦ e₁.2 = e₂.1) ∧
        (∀ e ∈ S, ∀ x ∈ Icc (CI.getD e.1 fallbackInterval).lo (CI.getD e.2 fallbackInterval).hi,
          bitanFn p (CI.getD e.1 fallbackInterval).lo (CI.getD e.1 fallbackInterval).hi
            (CI.getD e.2 fallbackInterval).lo (CI.getD e.2 fallbackInterval).hi x ≤ p.eval x) ∧
        S.IsChain (fun e₁ e₂ ↦
          bitanSlope p (CI.getD e₁.1 fallbackInterval).lo (CI.getD e₁.1 fallbackInterval).hi
            (CI.getD e₁.2 fallbackInterval).lo (CI.getD e₁.2 fallbackInterval).hi <
          bitanSlope p (CI.getD e₂.1 fallbackInterval).lo (CI.getD e₂.1 fallbackInterval).hi
            (CI.getD e₂.2 fallbackInterval).lo (CI.getD e₂.2 fallbackInterval).hi)) := by
  set CI := convexIntervals p xL xU h
  have hne_ci := convexIntervals_nonempty p xL xU h
  have hpos : 1 ≤ CI.length := List.length_pos_iff.mpr hne_ci
  rcases eq_or_lt_of_le hpos with h1 | h2
  · left
    refine ⟨h1.symm, ?_⟩
    simp [continuousGrahamScan, CI, ← h1, continuousGrahamRun]
  · right
    have h2' : 2 ≤ (convexIntervals p xL xU h).length := h2
    have hk_eq : (convexIntervals p xL xU h).length - 1 - 1 + 1 =
        (convexIntervals p xL xU h).length - 1 := by omega
    have hstep := continuousGrahamScan_step_inv p xL xU h
      (i := (convexIntervals p xL xU h).length - 1 - 1) (by omega)
    dsimp only at hstep
    rw [hk_eq] at hstep
    rcases hstep with ⟨hne, hhd, hlast, hbnds, hchain, hmins, hslopes, _⟩
    exact ⟨h2, hne, hhd, hlast, hbnds, hchain, hmins, hslopes⟩

end Papers.arxiv_2604_03871
