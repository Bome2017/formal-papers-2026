module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Luc Baril, José L. Ramírez, Samuel
   Ramírez, "Fibonacci Polyominoes: Refined Enumeration and Dyck-Path Bijections",
   arXiv:2609.30097, https://arxiv.org/abs/2609.30097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30097.AreaSeries
public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# Bivariate Perimeter Series and Catalan Coefficients for Fibonacci Polyominoes

This module formalizes Subsection 2.2 (Theorems 2.6–2.9) of Jean-Luc Baril, José L. Ramírez, and
Samuel Ramírez, *Fibonacci Polyominoes: Refined Enumeration and Dyck-Path Bijections*
(`arXiv:2609.30097`), under standard Lean axioms, and re-exports
`Papers.arxiv_2609_30097.AreaSeries` to complete Section 2. Using the kernel method and formal
power-series square roots (`PowerSeries.posSqrt`), it proves:
- closed-form bivariate perimeter generating function
  $2 x P(x, y) = 1 + x - y - 3 x y - (1 + x) \sqrt{(1 - y)(1 - y - 4 x y)}$;
- horizontal-semiperimeter slice expansion
  $(1 - y)^n [x^n] P(x, y) = y^n (y C_n + (1 - y) C_{n-1})$;
- vertical-semiperimeter slice expansion $[y] P(x, y) = x$ and
  $[y^n] P(x, y) = (1 + x) x \sum_{k=0}^{n-2} C_{k+1} \binom{n-2}{k} x^k$ ($n \ge 2$);
- explicit Catalan-binomial perimeter coefficients
  $p(m, n) = C_m \binom{n - 2}{m - 1} + C_{m - 1} \binom{n - 2}{m - 2}$ and diagonal formula
  $p(n, n) = C_{n - 1}$.

## Main declarations
- `Papers.arxiv_2609_30097.fibPerimGF`, `Papers.arxiv_2609_30097.perimDiscriminant`,
  `Papers.arxiv_2609_30097.perimSqrt`, `Papers.arxiv_2609_30097.perimSqrt_sq`,
  `Papers.arxiv_2609_30097.two_mul_X_mul_fibPerimGF`: bivariate perimeter GF and kernel-method
  closed form.
- `Papers.arxiv_2609_30097.one_sub_X_pow_mul_coeff_fibPerimGF`,
  `Papers.arxiv_2609_30097.fibPerimYSlice`, `Papers.arxiv_2609_30097.fibPerimYSlice_one`,
  `Papers.arxiv_2609_30097.fibPerimYSlice_eq`: slice generating functions $[x^n] P(x, y)$ and
  $[y^n] P(x, y)$.
- `Papers.arxiv_2609_30097.fibPolysOfPerim_card_of_one_le`,
  `Papers.arxiv_2609_30097.fibPolysOfPerim_card`,
  `Papers.arxiv_2609_30097.fibPolysOfPerim_diag_card`: Catalan-binomial perimeter coefficients.

## Source correspondence
- `main-2.tex`:
  - Theorem 2.6: `two_mul_X_mul_fibPerimGF`, `perimSqrt_sq`.
  - Theorem 2.7: `one_sub_X_pow_mul_coeff_fibPerimGF`.
  - Theorem 2.8: `fibPerimYSlice_one`, `fibPerimYSlice_eq`.
  - Theorem 2.9: `fibPolysOfPerim_card`,
    `fibPolysOfPerim_card_of_one_le`, `fibPolysOfPerim_diag_card`.

## Formalization Notes
None.
-/

@[expose] public section

open Combinatorics.Grid

namespace Papers.arxiv_2609_30097

open scoped PowerSeries

/-- Lift `Invertible (2 : R)` to formal power series `R⟦X⟧` via `PowerSeries.C`. -/
noncomputable local instance instInvertibleTwoPS {R : Type*} [CommRing R]
    [Invertible (2 : R)] : Invertible (2 : R⟦X⟧) where
  invOf := PowerSeries.C (⅟(2 : R))
  invOf_mul_self := by rw [← map_ofNat PowerSeries.C 2, ← map_mul, invOf_mul_self, map_one]
  mul_invOf_self := by rw [← map_ofNat PowerSeries.C 2, ← map_mul, mul_invOf_self, map_one]

section PerimeterSeries

/-- Bivariate perimeter generating function $P(x, y) = \sum_{m, n} p(m, n) x^m y^n$ in
$(\mathbb{Q}⟦y⟧)⟦x⟧$ (outer `PowerSeries.X` is $x$, inner `PowerSeries.X` is $y$). -/
noncomputable def fibPerimGF : (ℚ⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun m ↦ PowerSeries.mk fun n ↦ ((fibPolysOfPerim m n).card : ℚ)

lemma fibPerimGF_def : fibPerimGF =
    PowerSeries.mk fun m ↦ PowerSeries.mk fun n ↦ ((fibPolysOfPerim m n).card : ℚ) := rfl

@[simp, grind =] lemma coeff_x_fibPerimGF (m : ℕ) :
    PowerSeries.coeff m fibPerimGF = PowerSeries.mk fun n ↦ ((fibPolysOfPerim m n).card : ℚ) :=
  PowerSeries.coeff_mk m _

@[grind =] lemma coeff_y_coeff_x_fibPerimGF (m n : ℕ) :
    PowerSeries.coeff n (PowerSeries.coeff m fibPerimGF) = ((fibPolysOfPerim m n).card : ℚ) := by
  rw [coeff_x_fibPerimGF, PowerSeries.coeff_mk]

/-- Discriminant $(1 - y)(1 - y - 4 x y)$ in $(\mathbb{Q}⟦y⟧)⟦x⟧$. -/
noncomputable def perimDiscriminant : (ℚ⟦X⟧)⟦X⟧ :=
  (1 - PowerSeries.C PowerSeries.X) *
    (1 - PowerSeries.C PowerSeries.X - 4 * PowerSeries.C PowerSeries.X * PowerSeries.X)

/-- Formal square root $\sqrt{(1 - y)(1 - y - 4 x y)} = (1 - y) \sqrt{1 - 4 x y / (1 - y)}$ in
$(\mathbb{Q}⟦y⟧)⟦x⟧$ with constant term $1 - y$ at $x = 0$. -/
noncomputable def perimSqrt : (ℚ⟦X⟧)⟦X⟧ :=
  PowerSeries.C (1 - PowerSeries.X) *
    PowerSeries.posSqrt
      (1 - 4 * PowerSeries.C (PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1) *
        PowerSeries.X)

private lemma one_sub_X_mul_inv :
    (1 - PowerSeries.X : ℚ⟦X⟧) * PowerSeries.invOfUnit (1 - PowerSeries.X) 1 = 1 :=
  PowerSeries.mul_invOfUnit (1 - PowerSeries.X) 1 (by simp)

/-- `perimSqrt` squares to `perimDiscriminant` in $(\mathbb{Q}⟦y⟧)⟦x⟧$. -/
theorem perimSqrt_sq : perimSqrt ^ 2 = perimDiscriminant := by
  let u := PowerSeries.invOfUnit (1 - PowerSeries.X : ℚ⟦X⟧) 1
  have hL : PowerSeries.C (1 - PowerSeries.X) ^ 2 *
      (1 - 4 * PowerSeries.C (PowerSeries.X * u) * PowerSeries.X) =
      PowerSeries.C ((1 - PowerSeries.X) ^ 2) -
        PowerSeries.C (4 * PowerSeries.X * (1 - PowerSeries.X) * ((1 - PowerSeries.X) * u)) *
          PowerSeries.X := by
    simp only [map_pow, map_mul, map_sub, map_one, map_ofNat]; ring
  have hR : perimDiscriminant = PowerSeries.C ((1 - PowerSeries.X) ^ 2) -
      PowerSeries.C (4 * PowerSeries.X * (1 - PowerSeries.X) * 1) * PowerSeries.X := by
    rw [perimDiscriminant]; simp only [map_pow, map_mul, map_sub, map_one, map_ofNat]; ring
  change (PowerSeries.C (1 - PowerSeries.X) *
    PowerSeries.posSqrt (1 - 4 * PowerSeries.C (PowerSeries.X * u) * PowerSeries.X)) ^ 2 = _
  rw [mul_pow, PowerSeries.posSqrt_sq (by simp), hL,
    show (1 - PowerSeries.X) * u = 1 from one_sub_X_mul_inv, ← hR]

private def perimFirstColCount (m r h : ℕ) : ℕ :=
  ((fibPolysOfPerim m (r + h)).filter fun P ↦ P.colHeight 0 = h).card

private lemma perimFirstColCount_zero_left (r h : ℕ) : perimFirstColCount 0 r h = 0 := by
  rw [perimFirstColCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro P hP; have := P.one_le_xper
  have := (mem_fibPolysOfPerim.mp (Finset.mem_filter.mp hP).1).1; omega

private lemma perimFirstColCount_zero_col (m r : ℕ) : perimFirstColCount m r 0 = 0 := by
  rw [perimFirstColCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro P hP; have := P.one_le_colHeight P.numCols_pos
  have := (Finset.mem_filter.mp hP).2; omega

private lemma perimFirstColCount_one_left (r h : ℕ) (hh : 1 ≤ h) :
    perimFirstColCount 1 r h = if r = 0 then 1 else 0 := by
  by_cases hr0 : r = 0
  · subst hr0
    rw [perimFirstColCount, zero_add, fibPolysOfPerim_one_left hh,
      ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0,
      Finset.filter_true_of_mem (fun P hP ↦ by
        rw [Finset.mem_singleton.mp hP, FibonacciPolyomino.colHeight_zero_singleCol h hh]),
      Finset.card_singleton]
  · rw [perimFirstColCount, fibPolysOfPerim_one_left (by omega : 1 ≤ r + h),
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hr0, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro P hP; rw [Finset.mem_singleton.mp hP,
      FibonacciPolyomino.colHeight_zero_singleCol (r + h) (by omega)]; omega

private lemma perimFirstColCount_one_col_of_two_le {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    perimFirstColCount m r 1 = 0 := by
  rw [perimFirstColCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro P hP; obtain ⟨hper, hh⟩ := Finset.mem_filter.mp hP
  obtain ⟨hx, _⟩ := mem_fibPolysOfPerim.mp hper
  have := P.two_le_colHeight (k := 0) (by rw [← P.xper_eq_numCols]; omega); omega

private lemma sum_perimFirstColCount (m n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), perimFirstColCount m (n - k) k = (fibPolysOfPerim m n).card := by
  have hpart : fibPolysOfPerim m n = (Finset.range (n + 1)).biUnion fun k ↦
      (fibPolysOfPerim m n).filter fun P ↦ P.colHeight 0 = k := by
    ext P; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    refine ⟨fun hP ↦ ⟨P.colHeight 0, ?_, hP, rfl⟩, fun ⟨_, _, hP, _⟩ ↦ hP⟩
    have hle := (P.colHeight_le_yper 0).trans_eq (mem_fibPolysOfPerim.mp hP).2; omega
  have hdisj : ((Finset.range (n + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun k ↦ (fibPolysOfPerim m n).filter fun P ↦ P.colHeight 0 = k :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ hne <| by
      rw [← (Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
  conv_rhs => rw [hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk; rw [perimFirstColCount, show n - k + k = n by omega]

private lemma perimFirstColCount_rec {m : ℕ} (hm : 2 ≤ m) (r : ℕ) {h : ℕ} (hh : 2 ≤ h) :
    perimFirstColCount m r h =
      (∑ k ∈ Finset.Icc (h - 1) (r + h - 1), perimFirstColCount (m - 1) (r + h - 1 - k) k) +
        ∑ k ∈ Finset.Icc 1 (h - 2), perimFirstColCount (m - 1) r k := by
  let S := (fibPolysOfPerim m (r + h)).filter fun P ↦ P.colHeight 0 = h
  let T1 := (Finset.Icc (h - 1) (r + h - 1)).biUnion fun k ↦
    (fibPolysOfPerim (m - 1) (r + h - 1)).filter fun Q ↦ Q.colHeight 0 = k
  let T2 := (Finset.Icc 1 (h - 2)).biUnion fun k ↦
    (fibPolysOfPerim (m - 1) (r + k)).filter fun Q ↦ Q.colHeight 0 = k
  have hdisj12 : Disjoint T1 T2 := Finset.disjoint_left.mpr fun Q hQ1 hQ2 ↦ by
    simp only [T1, T2, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter] at hQ1 hQ2
    obtain ⟨k1, ⟨hk1, _⟩, _, rfl⟩ := hQ1; obtain ⟨k2, ⟨_, hk2⟩, _, heq⟩ := hQ2; omega
  have hbij : S.card = (T1 ∪ T2).card := by
    refine Finset.card_bij
      (fun P hP ↦ (FibonacciPolyomino.prependEquiv.symm ⟨P, by
        have hx := (mem_fibPolysOfPerim.mp (Finset.mem_filter.mp hP).1).1
        rw [← P.xper_eq_numCols]; omega⟩).2) ?_ ?_ ?_
    · intro P hP
      obtain ⟨hper, hh0⟩ := Finset.mem_filter.mp hP; obtain ⟨hx, hy⟩ := mem_fibPolysOfPerim.mp hper
      have hP2 : 2 ≤ P.numCols := by rw [← P.xper_eq_numCols]; omega
      let pr := FibonacciPolyomino.prependEquiv.symm ⟨P, hP2⟩
      change pr.2 ∈ T1 ∪ T2
      have hP_eq : FibonacciPolyomino.prependCol pr.1.1 pr.1.2 pr.2 = P :=
        congrArg Subtype.val (FibonacciPolyomino.prependEquiv.apply_symm_apply ⟨P, hP2⟩)
      have hpr1 : pr.1.1 = h := by
        have := FibonacciPolyomino.colHeight_zero_prependCol pr.1.1 pr.1.2 pr.2
        rw [hP_eq] at this; omega
      have hQx : pr.2.xper = m - 1 := by
        have := FibonacciPolyomino.xper_prependCol pr.1.1 pr.1.2 pr.2; rw [hP_eq] at this; omega
      have hQy := FibonacciPolyomino.yper_prependCol pr.1.1 pr.1.2 pr.2
      rw [hP_eq, hy, hpr1] at hQy; rw [Finset.mem_union]
      by_cases hle : h - 1 ≤ pr.2.colHeight 0
      · left; simp only [T1, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
          mem_fibPolysOfPerim]
        have := pr.2.colHeight_le_yper 0
        exact ⟨pr.2.colHeight 0, ⟨hle, by omega⟩, ⟨hQx, by omega⟩, rfl⟩
      · right; simp only [T2, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
          mem_fibPolysOfPerim]
        have := pr.2.one_le_colHeight pr.2.numCols_pos
        exact ⟨pr.2.colHeight 0, ⟨by omega, by omega⟩, ⟨hQx, by omega⟩, rfl⟩
    · intro P₁ hP₁ P₂ hP₂ heq
      have h1 := (Finset.mem_filter.mp hP₁).2; have h2 := (Finset.mem_filter.mp hP₂).2
      exact congrArg Subtype.val (FibonacciPolyomino.prependEquiv.symm.injective
        (Prod.ext (Subtype.ext (by simp [h1, h2])) heq))
    · intro Q hQ
      refine ⟨FibonacciPolyomino.prependCol h hh Q, ?_,
        congrArg Prod.snd (FibonacciPolyomino.prependEquiv.symm_apply_apply (⟨h, hh⟩, Q))⟩
      simp only [S, Finset.mem_filter, mem_fibPolysOfPerim, FibonacciPolyomino.xper_prependCol,
        FibonacciPolyomino.yper_prependCol, FibonacciPolyomino.colHeight_zero_prependCol]
      rcases Finset.mem_union.mp hQ with hQ1 | hQ2
      · simp only [T1, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
          mem_fibPolysOfPerim] at hQ1
        obtain ⟨k, ⟨hk1, _⟩, ⟨hQx, hQy⟩, rfl⟩ := hQ1; exact ⟨⟨by omega, by omega⟩, trivial⟩
      · simp only [T2, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
          mem_fibPolysOfPerim] at hQ2
        obtain ⟨k, ⟨_, hk2⟩, ⟨hQx, hQy⟩, rfl⟩ := hQ2; exact ⟨⟨by omega, by omega⟩, trivial⟩
  rw [perimFirstColCount, show ((fibPolysOfPerim m (r + h)).filter _) = S from rfl,
    hbij, Finset.card_union_of_disjoint hdisj12]
  have hd1 : ((Finset.Icc (h - 1) (r + h - 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun k ↦ (fibPolysOfPerim (m - 1) (r + h - 1)).filter fun Q ↦ Q.colHeight 0 = k :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ a b ↦ hne <| by
      rw [← (Finset.mem_filter.mp a).2, (Finset.mem_filter.mp b).2]
  have hd2 : ((Finset.Icc 1 (h - 2) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun k ↦ (fibPolysOfPerim (m - 1) (r + k)).filter fun Q ↦ Q.colHeight 0 = k :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ a b ↦ hne <| by
      rw [← (Finset.mem_filter.mp a).2, (Finset.mem_filter.mp b).2]
  rw [Finset.card_biUnion hd1, Finset.card_biUnion hd2]; congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk; rw [perimFirstColCount, show r + h - 1 - k + k = r + h - 1 by omega]

private noncomputable def swapPS : (ℚ⟦X⟧)⟦X⟧ ≃+* (ℚ⟦X⟧)⟦X⟧ where
  toFun F := PowerSeries.mk fun n ↦ PowerSeries.mk fun m ↦
    PowerSeries.coeff n (PowerSeries.coeff m F)
  invFun F := PowerSeries.mk fun m ↦ PowerSeries.mk fun n ↦
    PowerSeries.coeff m (PowerSeries.coeff n F)
  left_inv F := by
    ext m n; dsimp only; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  right_inv F := by
    ext n m; dsimp only; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  map_mul' F G := by
    apply PowerSeries.ext; intro n; apply PowerSeries.ext; intro m
    have hL : PowerSeries.coeff m (PowerSeries.coeff n
        (PowerSeries.mk fun n ↦ PowerSeries.mk fun m ↦
          PowerSeries.coeff n (PowerSeries.coeff m (F * G)))) =
        ∑ q ∈ Finset.antidiagonal n, ∑ p ∈ Finset.antidiagonal m,
          PowerSeries.coeff q.1 (PowerSeries.coeff p.1 F) *
            PowerSeries.coeff q.2 (PowerSeries.coeff p.2 G) := by
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum]
      simp_rw [PowerSeries.coeff_mul]
      exact Finset.sum_comm
    have hR : PowerSeries.coeff m (PowerSeries.coeff n
        ((PowerSeries.mk fun n ↦ PowerSeries.mk fun m ↦
          PowerSeries.coeff n (PowerSeries.coeff m F)) *
        (PowerSeries.mk fun n ↦ PowerSeries.mk fun m ↦
          PowerSeries.coeff n (PowerSeries.coeff m G)))) =
        ∑ q ∈ Finset.antidiagonal n, ∑ p ∈ Finset.antidiagonal m,
          PowerSeries.coeff q.1 (PowerSeries.coeff p.1 F) *
            PowerSeries.coeff q.2 (PowerSeries.coeff p.2 G) := by
      rw [PowerSeries.coeff_mul, map_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    exact hL.trans hR.symm
  map_add' F G := by ext n m; simp

@[simp] private lemma coeff_swapPS (F : (ℚ⟦X⟧)⟦X⟧) (n m : ℕ) :
    PowerSeries.coeff m (PowerSeries.coeff n (swapPS F)) =
      PowerSeries.coeff n (PowerSeries.coeff m F) := by
  change PowerSeries.coeff m (PowerSeries.coeff n
    (PowerSeries.mk fun n ↦ PowerSeries.mk fun m ↦ PowerSeries.coeff n (PowerSeries.coeff m F))) =
      _
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]

private lemma fibPolysOfPerim_zero_left (n : ℕ) : fibPolysOfPerim 0 n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro P hP; have := P.one_le_xper; have := (mem_fibPolysOfPerim.mp hP).1; omega

private noncomputable def fibPerimGF_yx : (ℚ⟦X⟧)⟦X⟧ := swapPS fibPerimGF

private noncomputable def fibPerimCatGF : ((ℚ⟦X⟧)⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun h ↦ PowerSeries.mk fun r ↦ PowerSeries.mk fun m ↦
    (perimFirstColCount m r h : ℚ)

private noncomputable def perimYSubTGF : ((ℚ⟦X⟧)⟦X⟧)⟦X⟧ :=
  (PowerSeries.C (PowerSeries.X : (ℚ⟦X⟧)⟦X⟧) - PowerSeries.X) * fibPerimCatGF

private lemma coeff_perimYSubTGF_of_two_le {m : ℕ} (hm : 2 ≤ m) (s h : ℕ) :
    PowerSeries.coeff m (PowerSeries.coeff s (PowerSeries.coeff h perimYSubTGF)) =
      if h ≤ 1 then 0
      else if h = 2 then (if 1 ≤ s then ((fibPolysOfPerim (m - 1) s).card : ℚ) else 0)
      else -(perimFirstColCount (m - 1) s (h - 2) : ℚ) +
        (if 1 ≤ s then ∑ k ∈ Finset.Icc 1 (h - 2), (perimFirstColCount (m - 1) (s - 1) k : ℚ)
          else 0) -
        ∑ k ∈ Finset.Icc 1 (h - 3), (perimFirstColCount (m - 1) s k : ℚ) := by
  rw [perimYSubTGF, sub_mul, map_sub, map_sub, map_sub, PowerSeries.coeff_C_mul]
  have hy : PowerSeries.coeff m (PowerSeries.coeff s
      ((PowerSeries.X : (ℚ⟦X⟧)⟦X⟧) * PowerSeries.coeff h fibPerimCatGF)) =
      if 1 ≤ s then (perimFirstColCount m (s - 1) h : ℚ) else 0 := by
    cases s with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
    | succ r => rw [mul_comm, PowerSeries.coeff_succ_mul_X]; simp [fibPerimCatGF]
  have ht : PowerSeries.coeff m (PowerSeries.coeff s (PowerSeries.coeff h
      (PowerSeries.X * fibPerimCatGF))) =
      if 1 ≤ h then (perimFirstColCount m s (h - 1) : ℚ) else 0 := by
    cases h with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
    | succ d => rw [mul_comm, PowerSeries.coeff_succ_mul_X]; simp [fibPerimCatGF]
  rw [hy, ht]
  rcases h with _ | _ | _ | j
  · simp [perimFirstColCount_zero_col]
  · simp [perimFirstColCount_zero_col, perimFirstColCount_one_col_of_two_le hm]
  · simp only [show ¬(2 ≤ 1) by decide, ↓reduceIte, show 1 ≤ 2 by decide,
      perimFirstColCount_one_col_of_two_le hm, Nat.cast_zero, sub_zero]
    rcases s with _ | r
    · simp
    · simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
      rw [perimFirstColCount_rec hm r (le_refl 2), ← sum_perimFirstColCount]
      congr 1
      have hrng : Finset.range (r + 2) = insert 0 (Finset.Icc 1 (r + 1)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [show Finset.Icc 1 (2 - 2) = ∅ from rfl, Finset.sum_empty, add_zero, hrng,
        Finset.sum_insert (by simp), perimFirstColCount_zero_col, zero_add,
        show 2 - 1 = 1 from rfl, show r + 2 - 1 = r + 1 by omega]
  · simp only [show ¬(j + 3 ≤ 1) by omega, show j + 3 ≠ 2 by omega, show 1 ≤ j + 3 by omega,
      ↓reduceIte, show j + 3 - 1 = j + 2 by omega, show j + 3 - 2 = j + 1 by omega,
      show j + 3 - 3 = j by omega]
    rcases s with _ | r
    · rw [ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_right_iff.mpr fun _ ↦ by omega,
        perimFirstColCount_rec hm 0 (by omega : 2 ≤ j + 2),
        show j + 2 - 2 = j by omega]
      have hI : Finset.Icc (j + 2 - 1) (0 + (j + 2) - 1) = {j + 1} := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
      rw [hI, Finset.sum_singleton, show 0 + (j + 2) - 1 - (j + 1) = 0 by omega]
      simp only [zero_sub, Nat.cast_sum, Nat.cast_add, neg_add_rev]; ring
    · simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
      rw [perimFirstColCount_rec hm r (by omega : 2 ≤ j + 3),
        perimFirstColCount_rec hm (r + 1) (by omega : 2 ≤ j + 2)]
      have hins : Finset.Icc (j + 1) (r + j + 2) =
          insert (j + 1) (Finset.Icc (j + 2) (r + j + 2)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [show j + 3 - 1 = j + 2 by omega, show r + (j + 3) - 1 = r + j + 2 by omega,
        show j + 2 - 1 = j + 1 by omega, show r + 1 + (j + 2) - 1 = r + j + 2 by omega,
        show j + 3 - 2 = j + 1 by omega, show j + 2 - 2 = j by omega,
        hins, Finset.sum_insert (by simp), show r + j + 2 - (j + 1) = r + 1 by omega]
      push_cast; ring

private noncomputable abbrev yA : (ℚ⟦X⟧)⟦X⟧ := PowerSeries.X
private noncomputable abbrev xA : (ℚ⟦X⟧)⟦X⟧ := PowerSeries.C PowerSeries.X

private lemma fibPerimCatGF_cleared_eq :
    ((1 - PowerSeries.X) * (PowerSeries.C yA - PowerSeries.X) +
        PowerSeries.C (xA * (1 - yA)) * PowerSeries.X ^ 2) * fibPerimCatGF =
      PowerSeries.C xA * PowerSeries.X * (PowerSeries.C yA - PowerSeries.X) +
        PowerSeries.C xA * PowerSeries.X ^ 2 * (1 - PowerSeries.X) *
          PowerSeries.C fibPerimGF_yx := by
  have hLHS : ((1 - PowerSeries.X) * (PowerSeries.C yA - PowerSeries.X) +
      PowerSeries.C (xA * (1 - yA)) * PowerSeries.X ^ 2) * fibPerimCatGF =
      perimYSubTGF - perimYSubTGF * PowerSeries.X +
        (PowerSeries.C xA * fibPerimCatGF -
          PowerSeries.C xA * (PowerSeries.C yA * fibPerimCatGF)) * PowerSeries.X ^ 2 := by
    dsimp only [perimYSubTGF, yA]; simp only [map_sub, map_mul, map_one]; ring
  have hRHS : PowerSeries.C xA * PowerSeries.X * (PowerSeries.C yA - PowerSeries.X) +
      PowerSeries.C xA * PowerSeries.X ^ 2 * (1 - PowerSeries.X) * PowerSeries.C fibPerimGF_yx =
      PowerSeries.monomial 1 (xA * yA) - PowerSeries.monomial 2 xA +
        PowerSeries.monomial 2 (xA * fibPerimGF_yx) -
        PowerSeries.monomial 3 (xA * fibPerimGF_yx) := by
    simp only [PowerSeries.monomial_eq_C_mul_X_pow, pow_one, map_mul]; ring
  have hxA : ∀ (G : (ℚ⟦X⟧)⟦X⟧) (b a : ℕ), PowerSeries.coeff a (PowerSeries.coeff b (xA * G)) =
      if 1 ≤ a then PowerSeries.coeff (a - 1) (PowerSeries.coeff b G) else 0 := fun G b a ↦ by
    rw [xA, PowerSeries.coeff_C_mul]
    cases a with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
    | succ a => rw [mul_comm, PowerSeries.coeff_succ_mul_X]; simp
  have hyA : ∀ (G : (ℚ⟦X⟧)⟦X⟧) (b a : ℕ), PowerSeries.coeff a (PowerSeries.coeff b (yA * G)) =
      if 1 ≤ b then PowerSeries.coeff a (PowerSeries.coeff (b - 1) G) else 0 := fun G b a ↦ by
    cases b with
    | zero => simp [yA, PowerSeries.coeff_zero_eq_constantCoeff]
    | succ b => rw [yA, mul_comm, PowerSeries.coeff_succ_mul_X]; simp
  have hc0 : PowerSeries.coeff 0 fibPerimCatGF = 0 := by
    ext r m; simp [fibPerimCatGF, perimFirstColCount_zero_col]
  have hy0 : PowerSeries.coeff 0 perimYSubTGF = 0 := by
    rw [perimYSubTGF, sub_mul, map_sub, PowerSeries.coeff_C_mul, hc0, mul_zero,
      PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul,
      sub_self]
  have hc1 : PowerSeries.coeff 1 fibPerimCatGF = xA := by
    ext r m; dsimp only [fibPerimCatGF, xA]
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_C]
    rcases m with _ | _ | k
    · rw [perimFirstColCount_zero_left]
      split_ifs <;> simp [PowerSeries.coeff_zero_eq_constantCoeff]
    · rw [perimFirstColCount_one_left r 1 (le_refl 1)]; split_ifs <;> simp
    · rw [perimFirstColCount_one_col_of_two_le (by omega) r]
      split_ifs <;> simp [PowerSeries.coeff_X]
  have hy1 : PowerSeries.coeff 1 perimYSubTGF = xA * yA := by
    rw [perimYSubTGF, sub_mul, map_sub, PowerSeries.coeff_C_mul, hc1,
      mul_comm PowerSeries.X fibPerimCatGF, PowerSeries.coeff_succ_mul_X, hc0, sub_zero,
      mul_comm]
  have hy_m0 : ∀ d b, PowerSeries.coeff 0 (PowerSeries.coeff b (PowerSeries.coeff d
      perimYSubTGF)) = 0 := fun d b ↦ by
    rw [perimYSubTGF, sub_mul, map_sub, map_sub, map_sub, PowerSeries.coeff_C_mul, hyA]
    cases d with
    | zero => split_ifs <;> simp [fibPerimCatGF, perimFirstColCount_zero_left]
    | succ d =>
      rw [mul_comm PowerSeries.X fibPerimCatGF, PowerSeries.coeff_succ_mul_X]
      split_ifs <;> simp [fibPerimCatGF, perimFirstColCount_zero_left]
  have hy_m1 : ∀ {d : ℕ}, 2 ≤ d → ∀ b,
      PowerSeries.coeff 1 (PowerSeries.coeff b (PowerSeries.coeff d perimYSubTGF)) =
        (if b = 1 then 1 else 0) - if b = 0 then 1 else 0 := by
    intro d hd b; obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
    rw [perimYSubTGF, sub_mul, map_sub, map_sub, map_sub, PowerSeries.coeff_C_mul, hyA,
      mul_comm PowerSeries.X fibPerimCatGF, PowerSeries.coeff_succ_mul_X]
    rcases b with _ | _ | b'
    · simp only [↓reduceIte, fibPerimCatGF, PowerSeries.coeff_mk,
        perimFirstColCount_one_left 0 (d' + 1) (by omega)]; norm_num
    · simp only [le_refl, ↓reduceIte, Nat.sub_self, fibPerimCatGF, PowerSeries.coeff_mk,
        perimFirstColCount_one_left 0 (d' + 2) (by omega),
        perimFirstColCount_one_left 1 (d' + 1) (by omega), one_ne_zero]; norm_num
    · simp only [show 1 ≤ b' + 2 by omega, ↓reduceIte, Nat.add_sub_cancel, fibPerimCatGF,
        PowerSeries.coeff_mk, perimFirstColCount_one_left (b' + 1) (d' + 2) (by omega),
        perimFirstColCount_one_left (b' + 2) (d' + 1) (by omega),
        show b' + 1 ≠ 0 by omega, show b' + 2 ≠ 0 by omega, show b' + 2 ≠ 1 by omega]; norm_num
  have hp0 : ∀ b, PowerSeries.coeff 0 (PowerSeries.coeff b fibPerimGF_yx) = 0 := fun b ↦ by
    rw [fibPerimGF_yx, coeff_swapPS, coeff_y_coeff_x_fibPerimGF, fibPolysOfPerim_zero_left]; simp
  have hp_eq : ∀ a b, PowerSeries.coeff (a + 1) (PowerSeries.coeff b fibPerimGF_yx) =
      if 1 ≤ b then ((fibPolysOfPerim (a + 1) b).card : ℚ) else 0 := fun a b ↦ by
    rw [fibPerimGF_yx, coeff_swapPS, coeff_y_coeff_x_fibPerimGF]
    cases b with
    | zero => rw [fibPolysOfPerim_eq_empty_of_lt (by omega)]; simp
    | succ b => simp
  have hX2_0 : PowerSeries.coeff 0
      ((PowerSeries.C xA * fibPerimCatGF -
        PowerSeries.C xA * (PowerSeries.C yA * fibPerimCatGF)) * PowerSeries.X ^ 2) = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (by decide), mul_zero]
  have hX2_1 : PowerSeries.coeff 1
      ((PowerSeries.C xA * fibPerimCatGF -
        PowerSeries.C xA * (PowerSeries.C yA * fibPerimCatGF)) * PowerSeries.X ^ 2) = 0 := by
    rw [PowerSeries.coeff_mul_X_pow', ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
  apply PowerSeries.ext; intro h; rw [hLHS, hRHS]
  rcases h with _ | _ | _ | _ | j
  · rw [map_add, map_sub, hy0, zero_sub, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      PowerSeries.constantCoeff_X, mul_zero, neg_zero, zero_add,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hX2_0, map_sub, map_add, map_sub,
      PowerSeries.coeff_monomial, PowerSeries.coeff_monomial, PowerSeries.coeff_monomial,
      PowerSeries.coeff_monomial]; simp
  · change PowerSeries.coeff 1 _ = PowerSeries.coeff 1 _
    rw [map_add, map_sub, hy1, PowerSeries.coeff_succ_mul_X, hy0, sub_zero, hX2_1, add_zero,
      map_sub, map_add, map_sub, PowerSeries.coeff_monomial, PowerSeries.coeff_monomial,
      PowerSeries.coeff_monomial, PowerSeries.coeff_monomial]; simp
  · change PowerSeries.coeff 2 _ = PowerSeries.coeff 2 _
    rw [map_add, map_sub, PowerSeries.coeff_succ_mul_X, hy1, PowerSeries.coeff_mul_X_pow',
      ite_eq_left_iff.mpr fun h ↦ absurd (le_refl 2) h, show (2 : ℕ) - 2 = 0 from rfl, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hc0, mul_zero,
      mul_zero, mul_zero, sub_self, add_zero, map_sub, map_add, map_sub]
    simp only [PowerSeries.coeff_monomial, OfNat.ofNat_ne_one, ↓reduceIte, Nat.reduceEqDiff,
      zero_sub, sub_zero]
    ext s m
    rw [map_sub, map_sub, map_add, map_add, map_neg, map_neg, hxA, hxA]
    rcases m with _ | _ | r_m
    · rw [hy_m0]; simp only [show ¬(1 ≤ 0) by decide, ↓reduceIte, sub_zero, add_zero]
      dsimp only [xA]; rw [PowerSeries.coeff_C]; rcases s with _ | s' <;> simp
    · rw [show (0 : ℕ) + 1 = 1 from rfl, hy_m1 (le_refl 2), hp0]
      simp only [le_refl, ↓reduceIte, Nat.sub_self, add_zero]
      dsimp only [yA, xA]; rw [PowerSeries.coeff_X, PowerSeries.coeff_C]
      rcases s with _ | _ | s' <;> simp
    · rw [show r_m + 1 + 1 = r_m + 2 from rfl, coeff_perimYSubTGF_of_two_le (by omega),
        show (r_m + 2) - 1 = r_m + 1 by omega, hp_eq]
      simp only [show ¬(2 ≤ 1) by decide, show 1 ≤ r_m + 2 by omega, ↓reduceIte]
      have hy_zero : PowerSeries.coeff (r_m + 1) (PowerSeries.coeff s yA) = 0 := by
        dsimp only [yA]; rw [PowerSeries.coeff_X]; split_ifs <;> simp [PowerSeries.coeff_one]
      have hx_zero : PowerSeries.coeff (r_m + 2) (PowerSeries.coeff s xA) = 0 := by
        dsimp only [xA]; rw [PowerSeries.coeff_C]; split_ifs <;> simp [PowerSeries.coeff_X]
      rw [hy_zero, hx_zero]; ring
  · change PowerSeries.coeff 3 _ = PowerSeries.coeff 3 _
    rw [map_add, map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_X_pow',
      ite_eq_left_iff.mpr fun h ↦ absurd (by decide : 2 ≤ 3) h,
      show (3 : ℕ) - 2 = 1 from rfl, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, map_sub, map_add, map_sub]
    simp only [PowerSeries.coeff_monomial, ↓reduceIte, Nat.reduceEqDiff, sub_self, zero_add,
      zero_sub]
    ext s m
    rw [map_add, map_add, map_sub, map_sub, map_sub, map_sub, map_neg, map_neg, hxA, hxA, hxA]
    rcases m with _ | _ | r_m
    · rw [hy_m0, hy_m0]; simp
    · rw [show (0 : ℕ) + 1 = 1 from rfl, hy_m1 (by decide), hy_m1 (le_refl 2), hp0, hyA]
      simp [fibPerimCatGF, perimFirstColCount_zero_left]
    · rw [show r_m + 1 + 1 = r_m + 2 from rfl, coeff_perimYSubTGF_of_two_le (by omega),
        coeff_perimYSubTGF_of_two_le (by omega), hyA, show r_m + 2 - 1 = r_m + 1 by omega, hp_eq]
      simp only [show ¬(3 ≤ 1) by decide, show (3 : ℕ) ≠ 2 by decide, show ¬(2 ≤ 1) by decide,
        show 1 ≤ r_m + 2 by omega, ↓reduceIte, show 3 - 2 = 1 from rfl,
        Finset.Icc_self, Finset.sum_singleton, show Finset.Icc 1 (3 - 3) = ∅ from rfl,
        Finset.sum_empty, fibPerimCatGF, PowerSeries.coeff_mk]
      split_ifs <;> ring
  · change PowerSeries.coeff (j + 4) _ = PowerSeries.coeff (j + 4) _
    rw [map_add, map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_X_pow',
      ite_eq_left_iff.mpr fun _ ↦ by omega, show j + 4 - 2 = j + 2 by omega, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      map_sub, map_add, map_sub, PowerSeries.coeff_monomial, PowerSeries.coeff_monomial,
      PowerSeries.coeff_monomial, PowerSeries.coeff_monomial,
      ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_right_iff.mpr fun _ ↦ by omega,
      ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_right_iff.mpr fun _ ↦ by omega,
      sub_zero, add_zero, sub_zero]
    ext s m
    rw [map_add, map_add, map_sub, map_sub, map_sub, map_sub, hxA, hxA, map_zero, map_zero]
    rcases m with _ | _ | r_m
    · rw [hy_m0, hy_m0]; simp
    · rw [show (0 : ℕ) + 1 = 1 from rfl, hy_m1 (by omega), hy_m1 (by omega), hyA]
      simp [fibPerimCatGF, perimFirstColCount_zero_left]
    · rw [show r_m + 1 + 1 = r_m + 2 from rfl, coeff_perimYSubTGF_of_two_le (by omega),
        coeff_perimYSubTGF_of_two_le (by omega), hyA, show r_m + 2 - 1 = r_m + 1 by omega]
      simp only [show ¬(j + 4 ≤ 1) by omega, show j + 4 ≠ 2 by omega,
        show ¬(j + 3 ≤ 1) by omega, show j + 3 ≠ 2 by omega, show 1 ≤ r_m + 2 by omega, ↓reduceIte,
        show j + 4 - 2 = j + 2 by omega, show j + 4 - 3 = j + 1 by omega,
        show j + 3 - 2 = j + 1 by omega, show j + 3 - 3 = j by omega, fibPerimCatGF,
        PowerSeries.coeff_mk]
      have hB : ∀ b, (∑ k ∈ Finset.Icc 1 (j + 2), (perimFirstColCount (r_m + 1) b k : ℚ)) =
          (∑ k ∈ Finset.Icc 1 (j + 1), (perimFirstColCount (r_m + 1) b k : ℚ)) +
            (perimFirstColCount (r_m + 1) b (j + 2) : ℚ) := fun b ↦ by
        have hins : Finset.Icc 1 (j + 2) = insert (j + 2) (Finset.Icc 1 (j + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp)]; ring
      have hB' : (∑ k ∈ Finset.Icc 1 (j + 1), (perimFirstColCount (r_m + 1) s k : ℚ)) =
          (∑ k ∈ Finset.Icc 1 j, (perimFirstColCount (r_m + 1) s k : ℚ)) +
            (perimFirstColCount (r_m + 1) s (j + 1) : ℚ) := by
        have hins : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp)]; ring
      split_ifs with hs1
      · rw [hB (s - 1), hB']; ring
      · rw [hB']; ring

private lemma coeff_mul_t0_pow_of_lt (v G : (ℚ⟦X⟧)⟦X⟧) {h n : ℕ} (hn : n < h) :
    PowerSeries.coeff n (G * (PowerSeries.X * v) ^ h) = 0 := by
  rw [mul_pow, show G * (PowerSeries.X ^ h * v ^ h) = (G * v ^ h) * PowerSeries.X ^ h by ring,
    PowerSeries.coeff_mul_X_pow', ite_eq_right_iff.mpr fun _ ↦ by omega]

private noncomputable def evalSeries (v : (ℚ⟦X⟧)⟦X⟧) (F : ((ℚ⟦X⟧)⟦X⟧)⟦X⟧) : (ℚ⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ h ∈ Finset.range (n + 1),
    PowerSeries.coeff n (PowerSeries.coeff h F * (PowerSeries.X * v) ^ h)

private lemma mul_evalSeries (v a : (ℚ⟦X⟧)⟦X⟧) (F : ((ℚ⟦X⟧)⟦X⟧)⟦X⟧) :
    a * evalSeries v F = PowerSeries.mk fun n ↦ ∑ h ∈ Finset.range (n + 1),
      PowerSeries.coeff n (a * (PowerSeries.coeff h F * (PowerSeries.X * v) ^ h)) := by
  apply PowerSeries.ext; intro n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  have hex : ∀ p ∈ Finset.antidiagonal n,
      PowerSeries.coeff p.1 a * PowerSeries.coeff p.2 (evalSeries v F) =
        ∑ h ∈ Finset.range (n + 1), PowerSeries.coeff p.1 a *
          PowerSeries.coeff p.2 (PowerSeries.coeff h F * (PowerSeries.X * v) ^ h) := by
    intro p hp; rw [evalSeries, PowerSeries.coeff_mk, Finset.mul_sum]
    have hp_eq := Finset.mem_antidiagonal.mp hp
    rw [Finset.sum_subset (Finset.range_mono (by omega : p.2 + 1 ≤ n + 1))]
    intro h _ hhp; rw [Finset.mem_range] at hhp
    rw [coeff_mul_t0_pow_of_lt v _ (by omega), mul_zero]
  rw [Finset.sum_congr rfl hex, Finset.sum_comm]
  exact Finset.sum_congr rfl fun h _ ↦
    (PowerSeries.coeff_mul n a (PowerSeries.coeff h F * (PowerSeries.X * v) ^ h)).symm

private lemma evalSeries_add (v : (ℚ⟦X⟧)⟦X⟧) (F G : ((ℚ⟦X⟧)⟦X⟧)⟦X⟧) :
    evalSeries v (F + G) = evalSeries v F + evalSeries v G := by
  ext n; simp only [evalSeries, PowerSeries.coeff_mk, map_add, add_mul, Finset.sum_add_distrib]

private lemma evalSeries_sub (v : (ℚ⟦X⟧)⟦X⟧) (F G : ((ℚ⟦X⟧)⟦X⟧)⟦X⟧) :
    evalSeries v (F - G) = evalSeries v F - evalSeries v G := by
  ext n; simp only [evalSeries, PowerSeries.coeff_mk, map_sub, sub_mul, Finset.sum_sub_distrib]

private lemma evalSeries_C (v a : (ℚ⟦X⟧)⟦X⟧) : evalSeries v (PowerSeries.C a) = a := by
  ext n; rw [evalSeries, PowerSeries.coeff_mk, Finset.sum_eq_single 0
    (fun h _ hh ↦ by
      rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hh, zero_mul, map_zero])
    (by simp)]
  simp

private lemma evalSeries_C_mul (v a : (ℚ⟦X⟧)⟦X⟧) (F : ((ℚ⟦X⟧)⟦X⟧)⟦X⟧) :
    evalSeries v (PowerSeries.C a * F) = a * evalSeries v F := by
  rw [mul_evalSeries]; ext n
  simp only [evalSeries, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, mul_assoc]

private lemma evalSeries_X_mul (v : (ℚ⟦X⟧)⟦X⟧) (F : ((ℚ⟦X⟧)⟦X⟧)⟦X⟧) :
    evalSeries v (PowerSeries.X * F) = (PowerSeries.X * v) * evalSeries v F := by
  apply PowerSeries.ext; intro n; cases n with
  | zero => simp [evalSeries, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ m =>
    have hc0 : PowerSeries.coeff 0 (PowerSeries.X * F) = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul]
    rw [evalSeries, PowerSeries.coeff_mk, Finset.sum_range_succ', hc0, zero_mul, map_zero,
      add_zero,
      show (PowerSeries.X * v) * evalSeries v F = (v * evalSeries v F) * PowerSeries.X by ring,
      PowerSeries.coeff_succ_mul_X, mul_evalSeries, PowerSeries.coeff_mk]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [mul_comm PowerSeries.X F, PowerSeries.coeff_succ_mul_X, pow_succ,
      show PowerSeries.coeff h F * ((PowerSeries.X * v) ^ h * (PowerSeries.X * v)) =
        (v * (PowerSeries.coeff h F * (PowerSeries.X * v) ^ h)) * PowerSeries.X by ring,
      PowerSeries.coeff_succ_mul_X]

private lemma kernel_quad {A : Type*} [CommRing A] {x y U delta t0 : A}
    (hU : U = 1 + x * (1 - y)) (hdelta : delta ^ 2 = (1 - y) * (1 - y - 4 * x * y))
    (ht0 : 2 * U * t0 = 1 + y - delta) :
    4 * U * ((1 - t0) * (y - t0) + x * (1 - y) * t0 ^ 2) = 0 := by
  subst hU
  linear_combination (2 * (1 + x * (1 - y)) * t0 - (1 + y + delta)) * ht0 + hdelta

private lemma kernel_algebra {A : Type*} [CommRing A] {x y U delta t0 P Q : A}
    (hU : U = 1 + x * (1 - y)) (hQ : Q = 1 + x - y - 3 * x * y - (1 + x) * delta)
    (hdelta : delta ^ 2 = (1 - y) * (1 - y - 4 * x * y)) (ht0 : 2 * U * t0 = 1 + y - delta)
    (hev : 0 = x * t0 * (y - t0) + x * t0 ^ 2 * (1 - t0) * P) :
    4 * U ^ 2 * t0 ^ 2 * (1 - t0) * (2 * x * P - Q) = 0 := by
  subst hU hQ
  have hQA : 4 * (1 + x * (1 - y)) ^ 2 * t0 * (1 - t0) *
      (1 + x - y - 3 * x * y - (1 + x) * delta) =
      8 * (1 + x * (1 - y)) ^ 2 * x * (t0 - y) := by
    linear_combination
      (-delta ^ 2 * x - delta ^ 2 + 2 * delta * x ^ 2 * y - 2 * delta * x ^ 2 -
        2 * delta * x + t0 * (-2 * delta * x ^ 2 * y + 2 * delta * x ^ 2 -
          2 * delta * x * y + 4 * delta * x + 2 * delta - 6 * x ^ 2 * y ^ 2 +
          8 * x ^ 2 * y - 2 * x ^ 2 - 2 * x * y ^ 2 + 10 * x * y - 4 * x + 2 * y - 2) +
        6 * x ^ 2 * y ^ 2 - 4 * x ^ 2 * y - 2 * x ^ 2 + 5 * x * y ^ 2 -
        8 * x * y - x + y ^ 2 - 2 * y + 1) * ht0 +
      (delta * (x + 1) - 2 * x ^ 2 * y + 2 * x ^ 2 - x * y + x - y - 1) * hdelta
  linear_combination -8 * (1 + x * (1 - y)) ^ 2 * hev - t0 * hQA

private noncomputable abbrev discA : (ℚ⟦X⟧)⟦X⟧ := (1 - yA) * (1 - yA - 4 * xA * yA)

private lemma fibPerimGF_yx_eq :
    2 * xA * fibPerimGF_yx =
      1 + xA - yA - 3 * xA * yA - (1 + xA) * PowerSeries.posSqrt discA := by
  let deltaA := PowerSeries.posSqrt discA
  let UA : (ℚ⟦X⟧)⟦X⟧ := 1 + xA * (1 - yA)
  have hdisc0 : PowerSeries.constantCoeff discA = 1 := by simp [discA, yA]
  have hdelta_sq : deltaA ^ 2 = discA := PowerSeries.posSqrt_sq hdisc0
  have hU_unit : IsUnit UA := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp only [UA, xA, yA, map_add, map_one, map_mul, map_sub, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, sub_zero, mul_one, PowerSeries.isUnit_iff_constantCoeff,
      add_zero, isUnit_one]
  obtain ⟨u2U, hu2U⟩ : IsUnit (2 * UA) := (isUnit_of_invertible 2).mul hU_unit
  let t0 : (ℚ⟦X⟧)⟦X⟧ := (1 + yA - deltaA) * (↑u2U⁻¹ : (ℚ⟦X⟧)⟦X⟧)
  have h2Ut0 : 2 * UA * t0 = 1 + yA - deltaA := by
    rw [show 2 * UA * t0 = (1 + yA - deltaA) * ((↑u2U⁻¹ : (ℚ⟦X⟧)⟦X⟧) * (2 * UA)) by ring,
      ← hu2U, Units.inv_mul, mul_one]
  have ht0_cc : PowerSeries.constantCoeff t0 = 0 := by
    have h0 : PowerSeries.constantCoeff (2 * UA) * PowerSeries.constantCoeff t0 = 0 := by
      rw [← map_mul, h2Ut0]; simp [deltaA, yA]
    exact (PowerSeries.isUnit_iff_constantCoeff.mp ⟨u2U, hu2U⟩).mul_right_eq_zero.mp h0
  have h4U_unit : IsUnit (4 * UA) := by
    rw [show (4 : (ℚ⟦X⟧)⟦X⟧) * UA = 2 * (2 * UA) by ring]
    exact (isUnit_of_invertible 2).mul ⟨u2U, hu2U⟩
  have h4U2_unit : IsUnit (4 * UA ^ 2) := by
    rw [show (4 : (ℚ⟦X⟧)⟦X⟧) * UA ^ 2 = (2 * UA) * (2 * UA) by ring]
    exact ⟨u2U * u2U, by simp [hu2U]⟩
  have hquad : (1 - t0) * (yA - t0) + xA * (1 - yA) * t0 ^ 2 = 0 :=
    h4U_unit.mul_right_eq_zero.mp (kernel_quad rfl hdelta_sq h2Ut0)
  let vA : (ℚ⟦X⟧)⟦X⟧ := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) t0
  have ht0_eq : t0 = PowerSeries.X * vA := by
    ext n; cases n with
    | zero =>
      rw [← PowerSeries.coeff_zero_eq_constantCoeff] at ht0_cc
      rw [ht0_cc, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
        PowerSeries.constantCoeff_X, zero_mul]
    | succ n => rw [mul_comm, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk]
  have hcat_poly :
      PowerSeries.C yA * fibPerimCatGF -
        PowerSeries.C (1 + yA) * (PowerSeries.X * fibPerimCatGF) +
        PowerSeries.C UA * (PowerSeries.X * (PowerSeries.X * fibPerimCatGF)) =
      PowerSeries.C (xA * yA) * (PowerSeries.X * PowerSeries.C 1) +
        PowerSeries.C (xA * fibPerimGF_yx - xA) *
          (PowerSeries.X * (PowerSeries.X * PowerSeries.C 1)) -
        PowerSeries.C (xA * fibPerimGF_yx) *
          (PowerSeries.X * (PowerSeries.X * (PowerSeries.X * PowerSeries.C 1))) := by
    have hfe := fibPerimCatGF_cleared_eq
    have hUeq : UA = 1 + xA * (1 - yA) := rfl
    rw [hUeq]; simp only [map_add, map_sub, map_mul, map_one]
    calc PowerSeries.C yA * fibPerimCatGF -
          (1 + PowerSeries.C yA) * (PowerSeries.X * fibPerimCatGF) +
          (1 + PowerSeries.C xA * (1 - PowerSeries.C yA)) *
            (PowerSeries.X * (PowerSeries.X * fibPerimCatGF))
        = ((1 - PowerSeries.X) * (PowerSeries.C yA - PowerSeries.X) +
            PowerSeries.C (xA * (1 - yA)) * PowerSeries.X ^ 2) * fibPerimCatGF := by
          simp only [map_sub, map_mul, map_one]; ring
      _ = PowerSeries.C xA * PowerSeries.X * (PowerSeries.C yA - PowerSeries.X) +
            PowerSeries.C xA * PowerSeries.X ^ 2 * (1 - PowerSeries.X) *
              PowerSeries.C fibPerimGF_yx := hfe
      _ = _ := by ring
  have hev_raw := congrArg (evalSeries vA) hcat_poly
  simp only [evalSeries_add, evalSeries_sub, evalSeries_C_mul, evalSeries_X_mul, evalSeries_C,
    ← ht0_eq] at hev_raw
  have hev_eq : 0 = xA * t0 * (yA - t0) + xA * t0 ^ 2 * (1 - t0) * fibPerimGF_yx := by
    have hLHS_quad : yA * evalSeries vA fibPerimCatGF -
        (1 + yA) * (t0 * evalSeries vA fibPerimCatGF) +
        UA * (t0 * (t0 * evalSeries vA fibPerimCatGF)) =
        ((1 - t0) * (yA - t0) + xA * (1 - yA) * t0 ^ 2) * evalSeries vA fibPerimCatGF := by
      dsimp only [UA]; ring
    rw [hLHS_quad, hquad, zero_mul] at hev_raw; linear_combination hev_raw
  let QA : (ℚ⟦X⟧)⟦X⟧ := 1 + xA - yA - 3 * xA * yA - (1 + xA) * deltaA
  have hcomb : 4 * UA ^ 2 * t0 ^ 2 * (1 - t0) * (2 * xA * fibPerimGF_yx - QA) = 0 :=
    kernel_algebra rfl rfl hdelta_sq h2Ut0 hev_eq
  have ht0_c1 : PowerSeries.coeff 1 t0 = 1 := by
    have hc1 := congrArg (PowerSeries.coeff 1) h2Ut0
    have hdelta_c1 : PowerSeries.coeff 1 deltaA = -(1 + 2 * PowerSeries.X) := by
      dsimp only [deltaA]; rw [PowerSeries.coeff_one_posSqrt]
      have hdisc_c1 : PowerSeries.coeff 1 discA = -2 * (1 + 2 * PowerSeries.X) := by
        have hdexp : discA = 1 - PowerSeries.C (2 * (1 + 2 * PowerSeries.X)) * PowerSeries.X +
            PowerSeries.C (1 + 4 * PowerSeries.X) * PowerSeries.X ^ 2 := by
          dsimp only [discA, yA, xA]; simp only [map_add, map_mul, map_one, map_ofNat]; ring
        rw [hdexp, map_add, map_sub,
          show (PowerSeries.coeff 1 (1 : (ℚ⟦X⟧)⟦X⟧)) = 0 by rw [PowerSeries.coeff_one]; simp,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, PowerSeries.coeff_C_mul,
          show (PowerSeries.coeff 1 (PowerSeries.X ^ 2 : (ℚ⟦X⟧)⟦X⟧)) = 0 by
            rw [PowerSeries.coeff_X_pow]; simp]
        ring
      rw [hdisc_c1]
      have hinv2 : (⅟(2 : ℚ⟦X⟧) : ℚ⟦X⟧) * 2 = 1 := invOf_mul_self (2 : ℚ⟦X⟧)
      linear_combination -(1 + 2 * PowerSeries.X) * hinv2
    have h2U_cc : PowerSeries.constantCoeff (2 * UA) = 2 * (1 + PowerSeries.X) := by
      rw [map_mul, ← map_ofNat PowerSeries.C 2, PowerSeries.constantCoeff_C]; simp [UA, xA, yA]
    have hc1_lhs : PowerSeries.coeff 1 (2 * UA * t0) =
        2 * (1 + PowerSeries.X) * PowerSeries.coeff 1 t0 := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
      simp only [Nat.sub_zero, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, ht0_cc,
        mul_zero, add_zero, h2U_cc]
    rw [hc1_lhs, map_sub, map_add, PowerSeries.coeff_one_X,
      show (PowerSeries.coeff 1 (1 : (ℚ⟦X⟧)⟦X⟧)) = 0 by rw [PowerSeries.coeff_one]; simp,
      zero_add, hdelta_c1] at hc1
    have hu_c0 : IsUnit (2 * (1 + PowerSeries.X : ℚ⟦X⟧)) := by
      rw [← h2U_cc]; exact PowerSeries.isUnit_iff_constantCoeff.mp ⟨u2U, hu2U⟩
    exact sub_eq_zero.mp (hu_c0.mul_right_eq_zero.mp (by linear_combination hc1))
  have hv_unit : IsUnit vA := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [vA, ht0_c1]
  have h1mt0_unit : IsUnit (1 - t0) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp [ht0_cc]
  have hX2_zero : PowerSeries.X ^ 2 *
      ((4 * UA ^ 2 * vA ^ 2 * (1 - t0)) * (2 * xA * fibPerimGF_yx - QA)) = 0 := by
    rw [show PowerSeries.X ^ 2 * ((4 * UA ^ 2 * vA ^ 2 * (1 - t0)) *
        (2 * xA * fibPerimGF_yx - QA)) =
        4 * UA ^ 2 * t0 ^ 2 * (1 - t0) * (2 * xA * fibPerimGF_yx - QA) by rw [ht0_eq]; ring,
      hcomb]
  have hunit_zero : (4 * UA ^ 2 * vA ^ 2 * (1 - t0)) * (2 * xA * fibPerimGF_yx - QA) = 0 := by
    apply PowerSeries.ext; intro n
    have hn2 := congrArg (PowerSeries.coeff (n + 2)) hX2_zero
    rwa [mul_comm (PowerSeries.X ^ 2), PowerSeries.coeff_mul_X_pow',
      ite_eq_left_iff.mpr fun _ ↦ by omega, Nat.add_sub_cancel, map_zero] at hn2
  exact sub_eq_zero.mp
    (((h4U2_unit.mul (hv_unit.pow 2)).mul h1mt0_unit).mul_right_eq_zero.mp hunit_zero)

/-- Closed-form generating function for nonempty Fibonacci polyominoes by horizontal and vertical
semiperimeter: $2 x P(x, y) = 1 + x - y - 3 x y - (1 + x) \sqrt{(1 - y)(1 - y - 4 x y)}$. -/
theorem two_mul_X_mul_fibPerimGF :
    2 * PowerSeries.X * fibPerimGF =
      1 + PowerSeries.X - PowerSeries.C PowerSeries.X -
        3 * PowerSeries.C PowerSeries.X * PowerSeries.X -
        (1 + PowerSeries.X) * perimSqrt := by
  have hswap := congrArg swapPS fibPerimGF_yx_eq
  have hswap_Pyx : swapPS fibPerimGF_yx = fibPerimGF := swapPS.apply_symm_apply fibPerimGF
  have hswap_xA : swapPS xA = PowerSeries.X := by
    ext m n; rw [coeff_swapPS, xA, PowerSeries.coeff_C, PowerSeries.coeff_X]
    rcases m with _ | _ | m <;> rcases n with _ | _ | n <;> simp [PowerSeries.coeff_X]
  have hswap_yA : swapPS yA = PowerSeries.C PowerSeries.X := by
    ext m n; rw [coeff_swapPS, yA, PowerSeries.coeff_C, PowerSeries.coeff_X]
    rcases m with _ | _ | m <;> rcases n with _ | _ | n <;> simp [PowerSeries.coeff_X]
  have hswap_delta : swapPS (PowerSeries.posSqrt discA) = perimSqrt := by
    have hcc_lhs : PowerSeries.constantCoeff (swapPS (PowerSeries.posSqrt discA)) =
        1 - PowerSeries.X := by
      have h1 : PowerSeries.constantCoeff (swapPS (PowerSeries.posSqrt discA)) =
          PowerSeries.map PowerSeries.constantCoeff (PowerSeries.posSqrt discA) := by
        ext n; simp [← PowerSeries.coeff_zero_eq_constantCoeff]
      have h2 : PowerSeries.map PowerSeries.constantCoeff discA =
          (1 - PowerSeries.X : ℚ⟦X⟧) ^ 2 := by
        simp only [discA, yA, xA, map_mul, map_sub, map_one, map_ofNat, PowerSeries.map_X,
          PowerSeries.map_C, PowerSeries.constantCoeff_X, map_zero, mul_zero, sq]; ring
      rw [h1, PowerSeries.map_posSqrt PowerSeries.constantCoeff discA, h2,
        PowerSeries.posSqrt_sq_self (by simp)]
    apply PowerSeries.eq_of_sq_eq_of_constantCoeff
    · rw [hcc_lhs, perimSqrt, map_mul, PowerSeries.constantCoeff_C,
        PowerSeries.constantCoeff_posSqrt, mul_one]
    · rw [hcc_lhs, PowerSeries.isUnit_iff_constantCoeff, map_mul, map_sub, map_one,
        PowerSeries.constantCoeff_X, sub_zero, mul_one, ← map_ofNat PowerSeries.C 2,
        PowerSeries.constantCoeff_C]
      norm_num
    · rw [← map_pow, PowerSeries.posSqrt_sq (by simp [discA, yA])]
    · rw [perimSqrt_sq, perimDiscriminant]
      simp only [discA, map_mul, map_sub, map_one, map_ofNat, hswap_xA, hswap_yA]; ring
  have hLHS : swapPS (2 * xA * fibPerimGF_yx) = 2 * PowerSeries.X * fibPerimGF := by
    simp only [map_mul, map_ofNat, hswap_xA, hswap_Pyx]
  have hRHS : swapPS (1 + xA - yA - 3 * xA * yA - (1 + xA) * PowerSeries.posSqrt discA) =
      1 + PowerSeries.X - PowerSeries.C PowerSeries.X -
        3 * PowerSeries.C PowerSeries.X * PowerSeries.X - (1 + PowerSeries.X) * perimSqrt := by
    simp only [map_sub, map_add, map_mul, map_one, map_ofNat, hswap_xA, hswap_yA, hswap_delta]
    ring
  rw [hLHS, hRHS] at hswap; exact hswap

/-- Cleared-denominator Catalan formula for $[x^n] P(x, y)$ ($n \ge 1$):
$(1 - y)^n [x^n] P(x, y) = y^n (y C_n + (1 - y) C_{n - 1})$. -/
theorem one_sub_X_pow_mul_coeff_fibPerimGF {n : ℕ} (hn : 1 ≤ n) :
    (1 - PowerSeries.X : ℚ⟦X⟧) ^ n * PowerSeries.coeff n fibPerimGF =
      PowerSeries.X ^ n *
        (PowerSeries.X * (catalan n : ℚ⟦X⟧) + (1 - PowerSeries.X) * (catalan (n - 1) : ℚ⟦X⟧)) := by
  let z : ℚ⟦X⟧ := PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1
  have hresc : (1 - 4 * PowerSeries.C z * PowerSeries.X : (ℚ⟦X⟧)⟦X⟧) =
      PowerSeries.rescale z (1 - 4 * PowerSeries.X) := by
    apply PowerSeries.ext; intro k; rcases k with _ | _ | k
    · simp
    · rw [PowerSeries.coeff_rescale, map_sub, map_sub,
        show (PowerSeries.coeff 1 (1 : (ℚ⟦X⟧)⟦X⟧)) = 0 by rw [PowerSeries.coeff_one]; simp,
        show (4 : (ℚ⟦X⟧)⟦X⟧) * PowerSeries.C z * PowerSeries.X = PowerSeries.C (4 * z) *
          PowerSeries.X by rw [← map_ofNat PowerSeries.C 4, ← map_mul],
        PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one,
        show (4 : (ℚ⟦X⟧)⟦X⟧) * PowerSeries.X = PowerSeries.C 4 * PowerSeries.X by
          rw [← map_ofNat PowerSeries.C 4],
        PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one]; ring
    · rw [PowerSeries.coeff_rescale, map_sub, map_sub,
        show PowerSeries.coeff (k + 2) (1 : (ℚ⟦X⟧)⟦X⟧) = 0 by
          rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ by omega],
        show (4 : (ℚ⟦X⟧)⟦X⟧) * PowerSeries.C z * PowerSeries.X = PowerSeries.C (4 * z) *
          PowerSeries.X by rw [← map_ofNat PowerSeries.C 4, ← map_mul],
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right_iff.mpr (by omega),
        show (4 : (ℚ⟦X⟧)⟦X⟧) * PowerSeries.X = PowerSeries.C 4 * PowerSeries.X by
          rw [← map_ofNat PowerSeries.C 4],
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right_iff.mpr (by omega)]; simp
  have hsqrt_succ : ∀ k : ℕ, PowerSeries.coeff (k + 1) perimSqrt =
      -(2 : ℚ⟦X⟧) * (1 - PowerSeries.X) * z ^ (k + 1) * (catalan k : ℚ⟦X⟧) := fun k ↦ by
    rw [perimSqrt, PowerSeries.coeff_C_mul]
    change (1 - PowerSeries.X) *
      PowerSeries.coeff (k + 1) (PowerSeries.posSqrt (1 - 4 * PowerSeries.C z * PowerSeries.X)) = _
    rw [hresc, ← PowerSeries.rescale_posSqrt, PowerSeries.coeff_rescale,
      PowerSeries.coeff_succ_posSqrt_one_sub_four_mul_X]; ring
  have h2x := congrArg (PowerSeries.coeff (n + 1)) two_mul_X_mul_fibPerimGF
  have hLHS : PowerSeries.coeff (n + 1) (2 * PowerSeries.X * fibPerimGF) =
      2 * PowerSeries.coeff n fibPerimGF := by
    rw [show (2 : (ℚ⟦X⟧)⟦X⟧) * PowerSeries.X * fibPerimGF =
        (PowerSeries.C 2 * fibPerimGF) * PowerSeries.X by rw [map_ofNat]; ring,
      PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul]
  have hlin0 : PowerSeries.coeff (n + 1) (1 + PowerSeries.X - PowerSeries.C PowerSeries.X -
      3 * PowerSeries.C PowerSeries.X * PowerSeries.X : (ℚ⟦X⟧)⟦X⟧) = 0 := by
    rw [show (3 : (ℚ⟦X⟧)⟦X⟧) * PowerSeries.C PowerSeries.X * PowerSeries.X =
        PowerSeries.C (3 * PowerSeries.X) * PowerSeries.X by
          rw [← map_ofNat PowerSeries.C 3, ← map_mul]]
    simp only [map_sub, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X,
      PowerSeries.coeff_C, PowerSeries.coeff_succ_mul_X]
    rw [ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_right_iff.mpr fun _ ↦ by omega,
      ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_right_iff.mpr fun _ ↦ by omega]; simp
  have hmul1 : PowerSeries.coeff (n + 1) ((1 + PowerSeries.X) * perimSqrt) =
      PowerSeries.coeff (n + 1) perimSqrt + PowerSeries.coeff n perimSqrt := by
    rw [add_mul, one_mul, mul_comm PowerSeries.X, map_add, PowerSeries.coeff_succ_mul_X]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [hLHS, map_sub, hlin0, zero_sub, hmul1, hsqrt_succ (m + 1), hsqrt_succ m] at h2x
  have hcoeff_z : PowerSeries.coeff (m + 1) fibPerimGF = (1 - PowerSeries.X) * z ^ (m + 1) *
      (z * (catalan (m + 1) : ℚ⟦X⟧) + (catalan m : ℚ⟦X⟧)) := by
    refine (isUnit_of_invertible (2 : ℚ⟦X⟧)).mul_left_inj.mp ?_
    linear_combination h2x
  have h1z : (1 - PowerSeries.X) * z = PowerSeries.X := by
    dsimp only [z]; rw [← mul_assoc, mul_comm (1 - PowerSeries.X), mul_assoc,
      one_sub_X_mul_inv, mul_one]
  generalize hz_eq : z = z0 at hcoeff_z h1z
  rw [hcoeff_z, Nat.add_sub_cancel]
  calc (1 - PowerSeries.X) ^ (m + 1) *
        ((1 - PowerSeries.X) * z0 ^ (m + 1) *
          (z0 * (catalan (m + 1) : ℚ⟦X⟧) + (catalan m : ℚ⟦X⟧)))
      = ((1 - PowerSeries.X) * z0) ^ (m + 1) *
          (((1 - PowerSeries.X) * z0) * (catalan (m + 1) : ℚ⟦X⟧) +
            (1 - PowerSeries.X) * (catalan m : ℚ⟦X⟧)) := by
        rw [mul_pow (1 - PowerSeries.X) z0]; ring
    _ = PowerSeries.X ^ (m + 1) *
          (PowerSeries.X * (catalan (m + 1) : ℚ⟦X⟧) +
            (1 - PowerSeries.X) * (catalan m : ℚ⟦X⟧)) := by rw [h1z]

private lemma coeff_fibPerimGF_eq_z {n : ℕ} (hn : 1 ≤ n) :
    let u := PowerSeries.invOfUnit (1 - PowerSeries.X : ℚ⟦X⟧) 1
    PowerSeries.coeff n fibPerimGF =
      (catalan n : ℚ⟦X⟧) * PowerSeries.X ^ (n + 1) * u ^ n +
        (catalan (n - 1) : ℚ⟦X⟧) * PowerSeries.X ^ n * u ^ (n - 1) := by
  intro u
  have hmul := congrArg (· * u ^ n) (one_sub_X_pow_mul_coeff_fibPerimGF hn)
  have h1 : (1 - PowerSeries.X) ^ n * PowerSeries.coeff n fibPerimGF * u ^ n =
      PowerSeries.coeff n fibPerimGF := by
    calc (1 - PowerSeries.X) ^ n * PowerSeries.coeff n fibPerimGF * u ^ n
        = ((1 - PowerSeries.X) * u) ^ n * PowerSeries.coeff n fibPerimGF := by rw [mul_pow]; ring
      _ = PowerSeries.coeff n fibPerimGF := by
          rw [show (1 - PowerSeries.X) * u = 1 from one_sub_X_mul_inv, one_pow, one_mul]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [h1, Nat.add_sub_cancel] at hmul; rw [hmul, Nat.add_sub_cancel, pow_succ u]
  calc PowerSeries.X ^ (m + 1) *
        (PowerSeries.X * (catalan (m + 1) : ℚ⟦X⟧) + (1 - PowerSeries.X) * (catalan m : ℚ⟦X⟧)) *
        (u ^ m * u)
      = (catalan (m + 1) : ℚ⟦X⟧) * PowerSeries.X ^ (m + 2) * (u ^ m * u) +
          (catalan m : ℚ⟦X⟧) * PowerSeries.X ^ (m + 1) * u ^ m *
            ((1 - PowerSeries.X) * u) := by ring
    _ = (catalan (m + 1) : ℚ⟦X⟧) * PowerSeries.X ^ (m + 2) * (u ^ m * u) +
          (catalan m : ℚ⟦X⟧) * PowerSeries.X ^ (m + 1) * u ^ m := by
        rw [show (1 - PowerSeries.X) * u = 1 from one_sub_X_mul_inv, mul_one]

private lemma coeff_inv_one_sub_X_pow : ∀ (k d : ℕ), 1 ≤ k →
    PowerSeries.coeff d (PowerSeries.invOfUnit (1 - PowerSeries.X : ℚ⟦X⟧) 1 ^ k) =
      ((d + k - 1).choose (k - 1) : ℚ)
  | 0, _, hk => by omega
  | 1, d, _ => by
    rw [pow_one, Nat.add_sub_cancel, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one]
    have h1 : (1 - PowerSeries.X) * (PowerSeries.mk fun _ ↦ (1 : ℚ)) = 1 := by
      ext m; cases m with
      | zero => simp
      | succ m =>
        rw [sub_mul, one_mul, map_sub, mul_comm PowerSeries.X, PowerSeries.coeff_succ_mul_X]; simp
    have heq : PowerSeries.invOfUnit (1 - PowerSeries.X : ℚ⟦X⟧) 1 =
        PowerSeries.mk fun _ ↦ (1 : ℚ) := by
      calc PowerSeries.invOfUnit (1 - PowerSeries.X : ℚ⟦X⟧) 1
          = PowerSeries.invOfUnit (1 - PowerSeries.X : ℚ⟦X⟧) 1 *
              ((1 - PowerSeries.X) * PowerSeries.mk fun _ ↦ (1 : ℚ)) := by rw [h1, mul_one]
        _ = PowerSeries.mk fun _ ↦ (1 : ℚ) := by
            rw [← mul_assoc, mul_comm _ (1 - PowerSeries.X), one_sub_X_mul_inv, one_mul]
    rw [heq, PowerSeries.coeff_mk]
  | k + 2, d, _ => by
    let u := PowerSeries.invOfUnit (1 - PowerSeries.X : ℚ⟦X⟧) 1
    change PowerSeries.coeff d (u ^ (k + 2)) = _
    induction d with
    | zero =>
      have h0 : PowerSeries.constantCoeff u = 1 := by
        have h := congrArg PowerSeries.constantCoeff one_sub_X_mul_inv
        simpa only [map_mul, map_sub, map_one, PowerSeries.constantCoeff_X, sub_zero, one_mul]
          using h
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, h0, one_pow, zero_add,
        Nat.choose_self, Nat.cast_one]
    | succ d ih =>
      have hstep : (1 - PowerSeries.X) * u ^ (k + 2) = u ^ (k + 1) := by
        rw [pow_succ u (k + 1), ← mul_assoc, mul_comm (1 - PowerSeries.X), mul_assoc,
          show (1 - PowerSeries.X) * u = 1 from one_sub_X_mul_inv, mul_one]
      have hc := congrArg (PowerSeries.coeff (d + 1)) hstep
      rw [sub_mul, one_mul, mul_comm PowerSeries.X, map_sub, PowerSeries.coeff_succ_mul_X,
        ih, coeff_inv_one_sub_X_pow (k + 1) (d + 1) (by omega)] at hc
      have hpas : ((d + 1 + (k + 2) - 1).choose (k + 2 - 1) : ℚ) =
          ((d + (k + 2) - 1).choose (k + 2 - 1) : ℚ) +
            ((d + 1 + (k + 1) - 1).choose (k + 1 - 1) : ℚ) := by
        rw [show d + 1 + (k + 2) - 1 = (d + k + 1) + 1 by omega,
          show d + (k + 2) - 1 = d + k + 1 by omega, show d + 1 + (k + 1) - 1 = d + k + 1 by omega,
          show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega,
          Nat.choose_succ_succ, Nat.cast_add]; ring
      linarith

/-- Coefficient $[y^n] P(x, y) \in \mathbb{Q}⟦x⟧$ of the perimeter generating function. -/
noncomputable def fibPerimYSlice (n : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun m ↦ PowerSeries.coeff n (PowerSeries.coeff m fibPerimGF)

lemma fibPerimYSlice_def (n : ℕ) : fibPerimYSlice n =
    PowerSeries.mk fun m ↦ PowerSeries.coeff n (PowerSeries.coeff m fibPerimGF) := rfl

@[simp, grind =] lemma coeff_fibPerimYSlice (n m : ℕ) :
    PowerSeries.coeff m (fibPerimYSlice n) =
      PowerSeries.coeff n (PowerSeries.coeff m fibPerimGF) := PowerSeries.coeff_mk m _

/-- Base vertical-semiperimeter slice $[y] P(x, y) = x$. -/
theorem fibPerimYSlice_one : fibPerimYSlice 1 = PowerSeries.X := by
  ext m; rw [coeff_fibPerimYSlice, coeff_y_coeff_x_fibPerimGF, PowerSeries.coeff_X]
  rcases m with _ | _ | k
  · rw [fibPolysOfPerim_zero_left]; simp
  · rw [fibPolysOfPerim_one_left (le_refl 1)]; simp
  · rw [fibPolysOfPerim_eq_empty_of_lt (by omega : 1 < k + 2)]; simp

/-- For $m \ge 1$ and $n \ge 2$, the perimeter coefficient $p(m, n)$ equals
$C_m \binom{n - 2}{m - 1} + C_{m - 1} \binom{n - 2}{m - 2}$ (with the second summand for $m \ge 2$,
matching $\binom{n - 2}{-1} = 0$ at $m = 1$). -/
theorem fibPolysOfPerim_card_of_one_le (m n : ℕ) (hm : 1 ≤ m) (hn : 2 ≤ n) :
    (fibPolysOfPerim m n).card = catalan m * (n - 2).choose (m - 1) +
      if 2 ≤ m then catalan (m - 1) * (n - 2).choose (m - 2) else 0 := by
  let u := PowerSeries.invOfUnit (1 - PowerSeries.X : ℚ⟦X⟧) 1
  have hq := congrArg (PowerSeries.coeff n) (coeff_fibPerimGF_eq_z hm)
  rw [coeff_y_coeff_x_fibPerimGF, map_add] at hq
  have ht1 : PowerSeries.coeff n ((catalan m : ℚ⟦X⟧) * PowerSeries.X ^ (m + 1) * u ^ m) =
      (catalan m : ℚ) * ((n - 2).choose (m - 1) : ℚ) := by
    rw [show (catalan m : ℚ⟦X⟧) * PowerSeries.X ^ (m + 1) * u ^ m =
        (PowerSeries.C (catalan m : ℚ) * u ^ m) * PowerSeries.X ^ (m + 1) by
        rw [map_natCast]; ring, PowerSeries.coeff_mul_X_pow']
    by_cases hmn : m + 1 ≤ n
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hmn hnot, PowerSeries.coeff_C_mul,
        coeff_inv_one_sub_X_pow m (n - (m + 1)) hm, show n - (m + 1) + m - 1 = n - 2 by omega]
    · rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle hmn,
        Nat.choose_eq_zero_of_lt (by omega : n - 2 < m - 1), Nat.cast_zero, mul_zero]
  rw [ht1] at hq
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp only [Nat.not_ofNat_le_one, ↓reduceIte, add_zero, Nat.sub_self, pow_zero, mul_one,
      catalan_zero, Nat.cast_one, one_mul, pow_one, PowerSeries.coeff_X] at hq ⊢
    rw [ite_eq_right_iff.mpr fun _ ↦ by omega, add_zero] at hq; exact_mod_cast hq
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (by omega : 2 ≤ m) hnot]
    have ht2 : PowerSeries.coeff n ((catalan (m - 1) : ℚ⟦X⟧) * PowerSeries.X ^ m * u ^ (m - 1)) =
        (catalan (m - 1) : ℚ) * ((n - 2).choose (m - 2) : ℚ) := by
      rw [show (catalan (m - 1) : ℚ⟦X⟧) * PowerSeries.X ^ m * u ^ (m - 1) =
          (PowerSeries.C (catalan (m - 1) : ℚ) * u ^ (m - 1)) * PowerSeries.X ^ m by
          rw [map_natCast]; ring, PowerSeries.coeff_mul_X_pow']
      by_cases hmn : m ≤ n
      · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hmn hnot, PowerSeries.coeff_C_mul,
          coeff_inv_one_sub_X_pow (m - 1) (n - m) (by omega),
          show n - m + (m - 1) - 1 = n - 2 by omega, show m - 1 - 1 = m - 2 by omega]
      · rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle hmn,
          Nat.choose_eq_zero_of_lt (by omega : n - 2 < m - 2), Nat.cast_zero, mul_zero]
    rw [ht2] at hq; exact_mod_cast hq

/-- For $m, n \ge 2$, $p(m, n) = C_m \binom{n - 2}{m - 1} + C_{m - 1} \binom{n - 2}{m - 2}$. -/
theorem fibPolysOfPerim_card (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (fibPolysOfPerim m n).card =
      catalan m * (n - 2).choose (m - 1) + catalan (m - 1) * (n - 2).choose (m - 2) := by
  rw [fibPolysOfPerim_card_of_one_le m n (by omega) hn,
    ite_eq_left_iff.mpr fun hnot ↦ absurd hm hnot]

/-- Diagonal Catalan enumeration $p(n, n) = C_{n - 1}$ for every $n \ge 2$. -/
theorem fibPolysOfPerim_diag_card (n : ℕ) (hn : 2 ≤ n) :
    (fibPolysOfPerim n n).card = catalan (n - 1) := by
  rw [fibPolysOfPerim_card n n hn hn, Nat.choose_eq_zero_of_lt (by omega : n - 2 < n - 1),
    mul_zero, zero_add, Nat.choose_self, mul_one]

/-- Vertical-semiperimeter slice expansion for $n \ge 2$:
$[y^n] P(x, y) = (1 + x) x \sum_{k=0}^{n-2} C_{k+1} \binom{n-2}{k} x^k$. -/
theorem fibPerimYSlice_eq {n : ℕ} (hn : 2 ≤ n) :
    fibPerimYSlice n = (1 + PowerSeries.X) * PowerSeries.X * ∑ k ∈ Finset.range (n - 1),
      PowerSeries.C ((catalan (k + 1) : ℚ) * ((n - 2).choose k : ℚ)) * PowerSeries.X ^ k := by
  apply PowerSeries.ext; intro m
  rw [coeff_fibPerimYSlice, coeff_y_coeff_x_fibPerimGF]
  let S : ℚ⟦X⟧ := ∑ k ∈ Finset.range (n - 1),
    PowerSeries.C ((catalan (k + 1) : ℚ) * ((n - 2).choose k : ℚ)) * PowerSeries.X ^ k
  have hS_coeff : ∀ j : ℕ, PowerSeries.coeff j S =
      (catalan (j + 1) : ℚ) * ((n - 2).choose j : ℚ) := by
    intro j; dsimp only [S]; rw [map_sum]
    have hterm : ∀ k, PowerSeries.coeff j
        (PowerSeries.C ((catalan (k + 1) : ℚ) * ((n - 2).choose k : ℚ)) * PowerSeries.X ^ k) =
        if j = k then (catalan (k + 1) : ℚ) * ((n - 2).choose k : ℚ) else 0 := fun k ↦ by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp_rw [hterm]
    by_cases hj : j < n - 1
    · rw [Finset.sum_eq_single j (fun k _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)
        (fun h ↦ absurd (Finset.mem_range.mpr hj) h)]; simp
    · rw [Finset.sum_eq_zero (fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ by
          rw [Finset.mem_range] at hk; omega),
        Nat.choose_eq_zero_of_lt (by omega : n - 2 < j), Nat.cast_zero, mul_zero]
  change ((fibPolysOfPerim m n).card : ℚ) =
    PowerSeries.coeff m ((1 + PowerSeries.X) * PowerSeries.X * S)
  rw [show (1 + PowerSeries.X) * PowerSeries.X * S =
      S * PowerSeries.X + S * PowerSeries.X ^ 2 by ring, map_add]
  rcases m with _ | _ | r
  · rw [fibPolysOfPerim_zero_left, PowerSeries.coeff_mul_X_pow']
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · rw [fibPolysOfPerim_card_of_one_le 1 n (le_refl 1) hn, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_mul_X_pow', ite_eq_right_iff.mpr fun _ ↦ by omega, add_zero, hS_coeff 0]
    simp
  · rw [fibPolysOfPerim_card (r + 2) n (by omega) hn, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_mul_X_pow', ite_eq_left_iff.mpr fun _ ↦ by omega,
      show r + 2 - 2 = r by omega, show r + 2 - 1 = r + 1 by omega, hS_coeff (r + 1), hS_coeff r]
    push_cast; ring

end PerimeterSeries

end Papers.arxiv_2609_30097
