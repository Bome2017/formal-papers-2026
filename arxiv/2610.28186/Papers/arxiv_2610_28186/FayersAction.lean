module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Xiong, "Sharp Euler-factor positivity
   for the BG-rank-refined five-core crank", arXiv:2610.28186v1, https://arxiv.org/abs/2610.28186v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28186.Defs
public import Papers.arxiv_2610_28186.SeriesTools
public import Papers.arxiv_2610_28186.AbacusCoordinates
public import Papers.arxiv_2610_28186.CoreCoordinates

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reciprocity and Fayers' Level-Five Action on Partitions

Formalization of the reciprocity symmetry for $\Psi$, $\Omega$, and $K_{n, j}$ (numerator part of
Corollary `cor:reciprocity`), together with Fayers' level-five affine dihedral action at
$(s, t) = (2, 5)$ (Lemma `lem:fayers-specialization`) and its translation and reflection
consequences for the crank polynomials $K_{n, j}$ (Corollaries `cor:bg-translation` and
`cor:bg-reflections`).

## Main declarations

- `quadQ_reflIota`, `linL_reflIota`, `negSignCount_reflIota`, `thetaOfA_reflIota`,
  `phiOfA_reflIota`: coordinate reflection symmetries on the affine lattice $\mathcal{A}$.
- `jointSeries_reciprocity`, `tenCoreSeries_reciprocity`, `crankPoly_reciprocity`,
  `laurentEvalOne`, `crankPoly_eval_one`: $z \leftrightarrow z^{-1}$ reciprocity and evaluation at
  $z = 1$.
- `fayersW0`, `fayersW1`, `fayersTau`, `fayersW0YD`, `fayersW1YD`, `fayersTauYD`: Fayers'
  generators $w_0, w_1$ and translation $\tau^k$ on $\mathbb{Z}$ and on `YoungDiagram`.
- `paperBetaSet_fayersW0YD`, `paperBetaSet_fayersW1YD`, `paperBetaSet_fayersTauYD`,
  `bgRank_fayersW0YD`, `bgRank_fayersW1YD`, `bgRank_fayersTauYD`,
  `paperCharge_five_fayersW0YD`, `paperCharge_five_fayersW1YD`, `paperCharge_five_fayersTauYD`,
  `paperCore_five_fayersW0YD`, `paperCore_five_fayersW1YD`, `paperCore_five_fayersTauYD`,
  `fiveCoreCrank_fayersW0YD`, `fiveCoreCrank_fayersW1YD`, `fiveCoreCrank_fayersTauYD`,
  `card_fayersW0YD`, `card_fayersW1YD`, `card_fayersTauYD`: Lemma `lem:fayers-specialization`.
- `crankPolyZ`, `bgShift_nonneg`, `bgShift_eq`, `crankPolyZ_translation`,
  `crankPolyZ_reflection_w0`, `crankPolyZ_reflection_w1`, `crankPoly_two`, `crankPoly_neg_two`:
  Corollaries `cor:bg-translation` and `cor:bg-reflections` for $K_{n, j}$.

## Source correspondence

- `bg_five_core_20261020.tex` (`arXiv:2610.28186`), Section 11.1
  and Section 11.2: Corollary `cor:reciprocity` (`eq:reciprocity`), Lemma
  `lem:fayers-specialization` (`eq:fayers-reflections`, `eq:fayers-bg-reflections`,
  `eq:fayers-position-translation`), Corollary `cor:bg-translation` (`eq:bg-shift`,
  `eq:five-families`), and Corollary `cor:bg-reflections` (`eq:bg-reflection-distributions`,
  `eq:bg-three-representatives`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_28186

open scoped BigOperators
open PowerSeries LaurentPolynomial

/-! ### 1. Reciprocity for $\Psi$, $\Omega$, and $K_{n, j}$ -/

/-- Coordinate reflection preserves $Q$: $Q(\iota a) = Q(a)$. -/
theorem quadQ_reflIota (a : Fin 5 → ℤ) : quadQ (reflIota a) = quadQ a := by
  rw [quadQ_eq_sum, quadQ_eq_sum]
  simp only [reflIota_zero, reflIota_one, reflIota_two, reflIota_three, reflIota_four]
  ring

/-- Action of coordinate reflection on $L$: $L(\iota a) = 4 - L(a)$ for $\sum_i a_i = 1$. -/
theorem linL_reflIota {a : Fin 5 → ℤ} (ha : ∑ i : Fin 5, a i = 1) :
    linL (reflIota a) = 4 - linL a := by
  rw [linL_eq_sum, linL_eq_sum]
  rw [Fin.sum_univ_five] at ha
  simp only [reflIota_one, reflIota_two, reflIota_three, reflIota_four]
  linarith

/-- Coordinate reflection reverses the edge signs: $e_i(\iota a) = e_{3 - i}(a)$. -/
lemma edgeSign_reflIota (a : Fin 5 → ℤ) (i : Fin 5) :
    edgeSign (reflIota a) i = edgeSign a (3 - i) := by
  fin_cases i <;> simp [edgeSign_def, reflIota_def, add_comm]

/-- Coordinate reflection preserves the negative edge-sign count: $k(\iota a) = k(a)$. -/
theorem negSignCount_reflIota (a : Fin 5 → ℤ) : negSignCount (reflIota a) = negSignCount a := by
  rw [negSignCount_def, negSignCount_def]
  refine Finset.card_bij (fun i _ ↦ 3 - i)
    (fun i hi ↦ ?_) (fun x _ y _ h ↦ by rw [← sub_sub_cancel 3 x, ← sub_sub_cancel 3 y, h])
    (fun j hj ↦ ?_)
  · rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, by rw [← edgeSign_reflIota]; exact hi.2⟩
  · rw [Finset.mem_filter] at hj
    refine ⟨3 - j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, sub_sub_cancel 3 j⟩
    rw [edgeSign_reflIota, sub_sub_cancel]; exact hj.2

/-- Coordinate reflection preserves the theta weight $\Theta_a$: $\Theta_{\iota a} = \Theta_a$. -/
theorem thetaOfA_reflIota (a : Fin 5 → ℤ) : thetaOfA (reflIota a) = thetaOfA a := by
  rw [thetaOfA_def, thetaOfA_def, negSignCount_reflIota]

/-- Coordinate reflection preserves $\Phi_a$: $\Phi_{\iota a} = \Phi_a$ on $\mathcal{A}$. -/
theorem phiOfA_reflIota {a : Fin 5 → ℤ} (ha : ∑ i : Fin 5, a i = 1) :
    phiOfA (reflIota a) = phiOfA a := by
  have ha' : ∑ i : Fin 5, reflIota a i = 1 := by rw [sum_reflIota, ha]
  rw [phiOfA_eq_three_weights ha', phiOfA_eq_three_weights ha, negSignCount_reflIota]

@[simp]
lemma invertZ_X : invertZ PowerSeries.X = PowerSeries.X := by
  rw [invertZ_def, PowerSeries.map_X]

@[simp]
lemma invertZ_liftUQToUZQ (F : SeriesUQ) : invertZ (liftUQToUZQ F) = liftUQToUZQ F := by
  refine PowerSeries.ext fun n ↦ LaurentPolynomial.ext fun j ↦ ?_
  rw [← coeffQU_def, ← coeffQU_def, coeffQU_invertZ, coeffQU_def, coeff_liftUQToUZQ,
    coeff_laurentUToUZ, LaurentPolynomial.invert_C]

@[simp]
lemma invertZ_liftLaurentZToUZQ (p : LaurentPolynomial ℤ) :
    invertZ (liftLaurentZToUZQ p) = liftLaurentZToUZQ (LaurentPolynomial.invert p) := by
  refine PowerSeries.ext fun n ↦ LaurentPolynomial.ext fun j ↦ ?_
  rw [← coeffQU_def, ← coeffQU_def, coeffQU_invertZ, coeffQU_def, coeffQU_def,
    coeff_liftLaurentZToUZQ, coeff_liftLaurentZToUZQ]
  split_ifs
  · rw [LaurentPolynomial.C_apply, LaurentPolynomial.C_apply]
    split_ifs <;> simp
  · simp

lemma invertZ_latticeSeries (F : LatticeA → SeriesUZQ) :
    invertZ (latticeSeries F) = latticeSeries (fun a ↦ invertZ (F a)) := by
  refine PowerSeries.ext fun n ↦ LaurentPolynomial.ext fun j ↦ ?_
  rw [← coeffQU_def, ← coeffQU_def, coeffQU_invertZ, coeffQU_def, coeffQU_def,
    coeff_latticeSeries, coeff_latticeSeries, laurent_coeff_sum_eq, laurent_coeff_sum_eq, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← coeffQU_def, ← coeffQU_invertZ, map_mul, map_pow, invertZ_X, coeffQU_def]

private def reflIotaEquiv : LatticeA ≃ LatticeA where
  toFun a := ⟨reflIota a.1, by rw [sum_reflIota, a.2]⟩
  invFun a := ⟨reflIota a.1, by rw [sum_reflIota, a.2]⟩
  left_inv a := Subtype.ext (reflIota_reflIota a.1)
  right_inv a := Subtype.ext (reflIota_reflIota a.1)

/-- Reciprocity for the joint generating series: $\Psi(u, z, q) = z^4 \Psi(u, z^{-1}, q)$. -/
theorem jointSeries_reciprocity :
    jointSeries = liftLaurentZToUZQ (LaurentPolynomial.T 4) * invertZ jointSeries := by
  rw [← latticePsi_eq_jointSeries, latticePsi_def, invertZ_latticeSeries, mul_latticeSeries]
  rw [← latticeSeries_reindex reflIotaEquiv (fun a ↦ quadQ_reflIota a.1)]
  refine latticeSeries_congr fun a ↦ ?_
  change liftUQToUZQ (phiOfA (reflIota a.1)) *
      liftLaurentZToUZQ (LaurentPolynomial.T (linL (reflIota a.1))) =
    liftLaurentZToUZQ (LaurentPolynomial.T 4) *
      invertZ (liftUQToUZQ (phiOfA a.1) *
        liftLaurentZToUZQ (LaurentPolynomial.T (linL a.1)))
  rw [map_mul, invertZ_liftUQToUZQ, invertZ_liftLaurentZToUZQ, phiOfA_reflIota a.2,
    linL_reflIota a.2, LaurentPolynomial.invert_T]
  have hT : (LaurentPolynomial.T 4 : LaurentPolynomial ℤ) *
      LaurentPolynomial.T (-linL a.1) = LaurentPolynomial.T (4 - linL a.1) :=
    (LaurentPolynomial.T_sub 4 (linL a.1)).symm
  calc liftUQToUZQ (phiOfA a.1) * liftLaurentZToUZQ (LaurentPolynomial.T (4 - linL a.1))
      = liftUQToUZQ (phiOfA a.1) *
          (liftLaurentZToUZQ (LaurentPolynomial.T 4) *
            liftLaurentZToUZQ (LaurentPolynomial.T (-linL a.1))) := by
          rw [← map_mul, hT]
    _ = liftLaurentZToUZQ (LaurentPolynomial.T 4) *
          (liftUQToUZQ (phiOfA a.1) *
            liftLaurentZToUZQ (LaurentPolynomial.T (-linL a.1))) := by ring

/-- Reciprocity for the ten-core numerator series:
$\Omega(u, z, q) = z^4 \Omega(u, z^{-1}, q)$. -/
theorem tenCoreSeries_reciprocity :
    tenCoreSeries = liftLaurentZToUZQ (LaurentPolynomial.T 4) * invertZ tenCoreSeries := by
  have hD : invertZ eulerDUZQ = eulerDUZQ := by
    rw [eulerDUZQ_def, liftZToUZQ_def, RingHom.comp_apply, invertZ_liftUQToUZQ]
  rw [tenCoreSeries_def, map_mul, map_pow, hD]
  conv_lhs => rw [jointSeries_reciprocity]
  ring

/-- Reciprocity for the crank Laurent polynomials (Equation `eq:reciprocity`):
$K_{n, j}(z) = z^4 K_{n, j}(z^{-1})$. -/
theorem crankPoly_reciprocity (n : ℕ) (j : ℤ) :
    crankPoly n j = LaurentPolynomial.T 4 * LaurentPolynomial.invert (crankPoly n j) := by
  rw [← coeffQU_jointSeries_succ]
  conv_lhs => rw [jointSeries_reciprocity]
  rw [coeffQU_liftLaurentZToUZQ_mul, coeffQU_invertZ]

/-- Reciprocity for the fifth cyclotomic polynomial: $z^4 [5]_{z^{-1}} = [5]_z$. -/
theorem fiveCyclotomic_reciprocity :
    LaurentPolynomial.T 4 * LaurentPolynomial.invert fiveCyclotomic = fiveCyclotomic := by
  rw [fiveCyclotomic_def]
  simp only [map_add, map_one, LaurentPolynomial.invert_T, mul_add, mul_one,
    ← LaurentPolynomial.T_add]
  norm_num [LaurentPolynomial.T_zero]
  ring

/-- Ring homomorphism evaluating a Laurent polynomial in $\mathbb{Z}[z, z^{-1}]$ at $z = 1$. -/
noncomputable def laurentEvalOne : LaurentPolynomial ℤ →+* ℤ :=
  LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)

/-- Definitional formula for `laurentEvalOne`. -/
lemma laurentEvalOne_def :
    laurentEvalOne = LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) := by rfl

@[simp]
lemma laurentEvalOne_T (k : ℤ) : laurentEvalOne (LaurentPolynomial.T k) = 1 := by
  rw [laurentEvalOne_def, LaurentPolynomial.eval₂_T, one_zpow, Units.val_one]

lemma laurentEvalOne_C (a : ℤ) : laurentEvalOne (LaurentPolynomial.C a) = a := by
  rw [laurentEvalOne_def, LaurentPolynomial.eval₂_C, RingHom.id_apply]

lemma laurentEvalOne_eq_sum_coeff (p : LaurentPolynomial ℤ) :
    laurentEvalOne p = ∑ k ∈ p.coeff.support, p.coeff k := by
  rw [laurentEvalOne_def]
  have h1 : LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) p = p.smeval (1 : ℤˣ) :=
    LaurentPolynomial.eval₂_eq_smeval p (1 : ℤˣ)
  rw [h1, LaurentPolynomial.smeval_eq_sum, Finsupp.sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

@[simp]
lemma laurentEvalOne_fiveCyclotomic : laurentEvalOne fiveCyclotomic = 5 := by
  rw [fiveCyclotomic_def]
  simp

@[simp]
lemma laurentEvalOne_invert (p : LaurentPolynomial ℤ) :
    laurentEvalOne (LaurentPolynomial.invert p) = laurentEvalOne p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T n a => simp

/-- Evaluation of $K_{n, j}(z)$ at $z = 1$ counts partitions of $5n + 4$ with BG-rank $j$:
$K_{n, j}(1) = p_j(5n + 4)$. -/
theorem crankPoly_eval_one (n : ℕ) (j : ℤ) :
    laurentEvalOne (crankPoly n j) = (bgPartitionCount (5 * n + 4) j : ℤ) := by
  rw [crankPoly_def, map_sum, bgPartitionCount_def]
  simp

/-! ### 2. Fayers' level-five action at $(s, t) = (2, 5)$ (`lem:fayers-specialization`) -/

/-- First reflection generator $w_0$ of Fayers' level-five action on $\mathbb{Z}$
(Equation `eq:fayers-reflections`). -/
def fayersW0 (x : ℤ) : ℤ :=
  if Even x then x - 5 else x + 5

/-- Definitional formula for `fayersW0`. -/
lemma fayersW0_def (x : ℤ) : fayersW0 x = if Even x then x - 5 else x + 5 := by rfl

lemma fayersW0_even {x : ℤ} (hx : Even x) : fayersW0 x = x - 5 := by simp [fayersW0_def, hx]

lemma fayersW0_odd {x : ℤ} (hx : Odd x) : fayersW0 x = x + 5 := by
  simp [fayersW0_def, Int.not_even_iff_odd.mpr hx]

lemma fayersW0_eq_sub_five_mul_negOnePow (x : ℤ) : fayersW0 x = x - 5 * negOnePow x := by
  rw [fayersW0_def, negOnePow_def]; split_ifs <;> ring

private lemma negOnePow_add_five_mul (s x : ℤ) (hs : s = 1 ∨ s = -1) :
    negOnePow (x + 5 * (s * negOnePow x)) = -negOnePow x := by
  rw [negOnePow_add, negOnePow_odd_mul ⟨2, by norm_num⟩,
    show s * negOnePow x = negOnePow (if s = 1 then x else x + 1) by
      rcases hs with rfl | rfl <;> simp]
  rcases negOnePow_eq_one_or_neg_one (if s = 1 then x else x + 1) with h | h <;> simp [h]

lemma fayersW0_involutive : Function.Involutive fayersW0 := fun x ↦ by
  rw [fayersW0_eq_sub_five_mul_negOnePow, fayersW0_eq_sub_five_mul_negOnePow,
    show x - 5 * negOnePow x = x + 5 * ((-1 : ℤ) * negOnePow x) by ring,
    negOnePow_add_five_mul (-1) x (Or.inr rfl)]
  ring

@[simp] lemma fayersW0_fayersW0 (x : ℤ) : fayersW0 (fayersW0 x) = x := fayersW0_involutive x

/-- Second reflection generator $w_1$ of Fayers' level-five action on $\mathbb{Z}$
(Equation `eq:fayers-reflections`). -/
def fayersW1 (x : ℤ) : ℤ :=
  if Even x then x + 5 else x - 5

/-- Definitional formula for `fayersW1`. -/
lemma fayersW1_def (x : ℤ) : fayersW1 x = if Even x then x + 5 else x - 5 := by rfl

lemma fayersW1_even {x : ℤ} (hx : Even x) : fayersW1 x = x + 5 := by simp [fayersW1_def, hx]

lemma fayersW1_odd {x : ℤ} (hx : Odd x) : fayersW1 x = x - 5 := by
  simp [fayersW1_def, Int.not_even_iff_odd.mpr hx]

lemma fayersW1_eq_add_five_mul_negOnePow (x : ℤ) : fayersW1 x = x + 5 * negOnePow x := by
  rw [fayersW1_def, negOnePow_def]; split_ifs <;> ring

lemma fayersW1_involutive : Function.Involutive fayersW1 := fun x ↦ by
  rw [fayersW1_eq_add_five_mul_negOnePow, fayersW1_eq_add_five_mul_negOnePow,
    show x + 5 * negOnePow x = x + 5 * ((1 : ℤ) * negOnePow x) by ring,
    negOnePow_add_five_mul 1 x (Or.inl rfl)]
  ring

@[simp] lemma fayersW1_fayersW1 (x : ℤ) : fayersW1 (fayersW1 x) = x := fayersW1_involutive x

/-- Translation iterate $\tau^k(x) = x + 10 k (-1)^x$ on $\mathbb{Z}$
(Equation `eq:fayers-position-translation`). -/
def fayersTau (k : ℤ) (x : ℤ) : ℤ :=
  x + 10 * k * negOnePow x

/-- Definitional formula for `fayersTau`. -/
lemma fayersTau_def (k : ℤ) (x : ℤ) : fayersTau k x = x + 10 * k * negOnePow x := by rfl

@[simp] lemma fayersTau_zero (x : ℤ) : fayersTau 0 x = x := by simp [fayersTau_def]

@[simp]
lemma negOnePow_fayersTau (k : ℤ) (x : ℤ) : negOnePow (fayersTau k x) = negOnePow x := by
  rw [fayersTau_def, negOnePow_add,
    show 10 * k * negOnePow x = 2 * (5 * k * negOnePow x) by ring, negOnePow_two_mul, mul_one]

lemma fayersTau_add (k₁ k₂ : ℤ) (x : ℤ) :
    fayersTau (k₁ + k₂) x = fayersTau k₁ (fayersTau k₂ x) := by
  rw [fayersTau_def, fayersTau_def, negOnePow_fayersTau, fayersTau_def]; ring

/-- $\tau^1 = w_0 \circ w_1$ on $\mathbb{Z}$ (Equation `eq:fayers-position-translation`). -/
theorem fayersTau_one_eq (x : ℤ) : fayersTau 1 x = fayersW0 (fayersW1 x) := by
  rw [fayersTau_def, fayersW0_eq_sub_five_mul_negOnePow, fayersW1_eq_add_five_mul_negOnePow,
    show x + 5 * negOnePow x = x + 5 * ((1 : ℤ) * negOnePow x) by ring,
    negOnePow_add_five_mul 1 x (Or.inl rfl)]
  ring

/-- $\tau^{-1} = w_1 \circ w_0$ on $\mathbb{Z}$. -/
theorem fayersTau_neg_one_eq (x : ℤ) : fayersTau (-1) x = fayersW1 (fayersW0 x) := by
  rw [fayersTau_def, fayersW1_eq_add_five_mul_negOnePow, fayersW0_eq_sub_five_mul_negOnePow,
    show x - 5 * negOnePow x = x + 5 * ((-1 : ℤ) * negOnePow x) by ring,
    negOnePow_add_five_mul (-1) x (Or.inr rfl)]
  ring

private lemma paperCoreQuotientEquiv_two_eq_iff (μ : YoungDiagram)
    (c : ZeroSumCharge 2) (ν : Fin 2 → YoungDiagram) :
    (paperCoreQuotientEquiv 2 (by decide)).symm (c, ν) = μ ↔
      c.1 0 = bgRank μ ∧ ν 0 = paperQuotient 2 (by decide) μ 0 ∧
        ν 1 = paperQuotient 2 (by decide) μ 1 := by
  rw [Equiv.symm_apply_eq, paperCoreQuotientEquiv_apply, Prod.mk.injEq, Subtype.ext_iff]
  constructor
  · rintro ⟨hc, hν⟩
    have h0 := congrFun hc 0; dsimp only at h0
    exact ⟨by rw [h0, paperCharge_two_zero], congrFun hν 0, congrFun hν 1⟩
  · rintro ⟨h0, hν0, hν1⟩
    refine ⟨funext fun r ↦ ?_, funext fun r ↦ ?_⟩
    · fin_cases r
      · simpa only [Fin.zero_eta, paperCharge_two_zero] using h0
      · have hsum := c.2; rw [Fin.sum_univ_two] at hsum
        simp only [Fin.mk_one, paperCharge_two_one]; linarith
    · fin_cases r
      · simpa only [Fin.zero_eta] using hν0
      · simpa only [Fin.mk_one] using hν1

private lemma fayersSwap_invol_aux (c : ℤ) (μ : YoungDiagram) :
    let step (σ : YoungDiagram) : YoungDiagram :=
      (paperCoreQuotientEquiv 2 (by decide)).symm
        (⟨![c - bgRank σ, bgRank σ - c], by simp [Fin.sum_univ_two]⟩,
          ![paperQuotient 2 (by decide) σ 1, paperQuotient 2 (by decide) σ 0])
    step (step μ) = μ := by
  intro step
  set σ : YoungDiagram := step μ
  have hbg : bgRank σ = c - bgRank μ := by
    rw [← paperCharge_two_zero]; dsimp only [σ, step]
    rw [paperCharge_paperCoreQuotientEquiv_symm]; rfl
  have hq : paperQuotient 2 (by decide) σ =
      ![paperQuotient 2 (by decide) μ 1, paperQuotient 2 (by decide) μ 0] :=
    paperQuotient_paperCoreQuotientEquiv_symm 2 (by decide) _ _
  change (paperCoreQuotientEquiv 2 (by decide)).symm
      (⟨![c - bgRank σ, bgRank σ - c], by simp [Fin.sum_univ_two]⟩,
        ![paperQuotient 2 (by decide) σ 1, paperQuotient 2 (by decide) σ 0]) = μ
  rw [paperCoreQuotientEquiv_two_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.cons_val_zero, hbg]; ring
  · simp only [Matrix.cons_val_zero, hq, Matrix.cons_val_one]
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hq]

private lemma fayersTauYD_cancel_aux (k : ℤ) (μ : YoungDiagram) :
    let step (m : ℤ) (σ : YoungDiagram) : YoungDiagram :=
      (paperCoreQuotientEquiv 2 (by decide)).symm
        (⟨![bgRank σ + 5 * m, -bgRank σ - 5 * m], by simp [Fin.sum_univ_two]⟩,
          paperQuotient 2 (by decide) σ)
    step (-k) (step k μ) = μ := by
  intro step
  set σ : YoungDiagram := step k μ
  have hbg : bgRank σ = bgRank μ + 5 * k := by
    rw [← paperCharge_two_zero]; dsimp only [σ, step]
    rw [paperCharge_paperCoreQuotientEquiv_symm]; rfl
  have hq : paperQuotient 2 (by decide) σ = paperQuotient 2 (by decide) μ :=
    paperQuotient_paperCoreQuotientEquiv_symm 2 (by decide) _ _
  change (paperCoreQuotientEquiv 2 (by decide)).symm
      (⟨![bgRank σ + 5 * (-k), -bgRank σ - 5 * (-k)], by simp [Fin.sum_univ_two]; ring⟩,
        paperQuotient 2 (by decide) σ) = μ
  rw [paperCoreQuotientEquiv_two_eq_iff]
  refine ⟨?_, by rw [hq], by rw [hq]⟩
  simp only [Matrix.cons_val_zero, hbg]; ring

/-- Induced bijection $w_0$ on `YoungDiagram`, sending $2$-abacus coordinates
$((j, -j), (\nu_0, \nu_1)) \mapsto ((3 - j, j - 3), (\nu_1, \nu_0))$. -/
noncomputable def fayersW0YD : YoungDiagram ≃ YoungDiagram where
  toFun μ :=
    (paperCoreQuotientEquiv 2 (by decide)).symm
      (⟨![3 - bgRank μ, bgRank μ - 3], by simp [Fin.sum_univ_two]⟩,
        ![paperQuotient 2 (by decide) μ 1, paperQuotient 2 (by decide) μ 0])
  invFun μ :=
    (paperCoreQuotientEquiv 2 (by decide)).symm
      (⟨![3 - bgRank μ, bgRank μ - 3], by simp [Fin.sum_univ_two]⟩,
        ![paperQuotient 2 (by decide) μ 1, paperQuotient 2 (by decide) μ 0])
  left_inv := fayersSwap_invol_aux 3
  right_inv := fayersSwap_invol_aux 3

/-- Definitional formula for `fayersW0YD`. -/
lemma fayersW0YD_apply (μ : YoungDiagram) :
    fayersW0YD μ =
      (paperCoreQuotientEquiv 2 (by decide)).symm
        (⟨![3 - bgRank μ, bgRank μ - 3], by simp [Fin.sum_univ_two]⟩,
          ![paperQuotient 2 (by decide) μ 1, paperQuotient 2 (by decide) μ 0]) := by rfl

@[simp] lemma fayersW0YD_symm : fayersW0YD.symm = fayersW0YD := by rfl
lemma fayersW0YD_involutive : Function.Involutive fayersW0YD := fayersW0YD.left_inv
@[simp] lemma fayersW0YD_fayersW0YD (μ : YoungDiagram) : fayersW0YD (fayersW0YD μ) = μ :=
  fayersW0YD_involutive μ

/-- Induced bijection $w_1$ on `YoungDiagram`, sending $2$-abacus coordinates
$((j, -j), (\nu_0, \nu_1)) \mapsto ((-2 - j, j + 2), (\nu_1, \nu_0))$. -/
noncomputable def fayersW1YD : YoungDiagram ≃ YoungDiagram where
  toFun μ :=
    (paperCoreQuotientEquiv 2 (by decide)).symm
      (⟨![-2 - bgRank μ, bgRank μ - (-2)], by simp [Fin.sum_univ_two]; ring⟩,
        ![paperQuotient 2 (by decide) μ 1, paperQuotient 2 (by decide) μ 0])
  invFun μ :=
    (paperCoreQuotientEquiv 2 (by decide)).symm
      (⟨![-2 - bgRank μ, bgRank μ - (-2)], by simp [Fin.sum_univ_two]; ring⟩,
        ![paperQuotient 2 (by decide) μ 1, paperQuotient 2 (by decide) μ 0])
  left_inv := fayersSwap_invol_aux (-2)
  right_inv := fayersSwap_invol_aux (-2)

/-- Definitional formula for `fayersW1YD`. -/
lemma fayersW1YD_apply (μ : YoungDiagram) :
    fayersW1YD μ =
      (paperCoreQuotientEquiv 2 (by decide)).symm
        (⟨![-2 - bgRank μ, bgRank μ - (-2)], by simp [Fin.sum_univ_two]; ring⟩,
          ![paperQuotient 2 (by decide) μ 1, paperQuotient 2 (by decide) μ 0]) := by rfl

@[simp] lemma fayersW1YD_symm : fayersW1YD.symm = fayersW1YD := by rfl
lemma fayersW1YD_involutive : Function.Involutive fayersW1YD := fayersW1YD.left_inv
@[simp] lemma fayersW1YD_fayersW1YD (μ : YoungDiagram) : fayersW1YD (fayersW1YD μ) = μ :=
  fayersW1YD_involutive μ

/-- Induced translation bijection $\tau^k$ on `YoungDiagram`, sending $2$-abacus coordinates
$((j, -j), (\nu_0, \nu_1)) \mapsto ((j + 5k, -j - 5k), (\nu_0, \nu_1))$. -/
noncomputable def fayersTauYD (k : ℤ) : YoungDiagram ≃ YoungDiagram where
  toFun μ :=
    (paperCoreQuotientEquiv 2 (by decide)).symm
      (⟨![bgRank μ + 5 * k, -bgRank μ - 5 * k], by simp [Fin.sum_univ_two]⟩,
        paperQuotient 2 (by decide) μ)
  invFun μ :=
    (paperCoreQuotientEquiv 2 (by decide)).symm
      (⟨![bgRank μ + 5 * (-k), -bgRank μ - 5 * (-k)], by simp [Fin.sum_univ_two]; ring⟩,
        paperQuotient 2 (by decide) μ)
  left_inv := fayersTauYD_cancel_aux k
  right_inv μ := by simpa only [neg_neg] using fayersTauYD_cancel_aux (-k) μ

/-- Definitional formula for `fayersTauYD`. -/
lemma fayersTauYD_apply (k : ℤ) (μ : YoungDiagram) :
    fayersTauYD k μ =
      (paperCoreQuotientEquiv 2 (by decide)).symm
        (⟨![bgRank μ + 5 * k, -bgRank μ - 5 * k], by simp [Fin.sum_univ_two]⟩,
          paperQuotient 2 (by decide) μ) := by rfl

@[simp] lemma fayersTauYD_symm (k : ℤ) : (fayersTauYD k).symm = fayersTauYD (-k) :=
  Equiv.ext fun _ ↦ rfl

/-! #### Two-quotient interchange and BG-rank action -/

/-- $w_0$ shifts BG-rank by $\mathrm{BG}(w_0 \mu) = 3 - \mathrm{BG}(\mu)$
(Equation `eq:fayers-bg-reflections`). -/
@[simp]
theorem bgRank_fayersW0YD (μ : YoungDiagram) : bgRank (fayersW0YD μ) = 3 - bgRank μ := by
  rw [← paperCharge_two_zero, fayersW0YD_apply, paperCharge_paperCoreQuotientEquiv_symm]; rfl

/-- $w_1$ shifts BG-rank by $\mathrm{BG}(w_1 \mu) = -2 - \mathrm{BG}(\mu)$
(Equation `eq:fayers-bg-reflections`). -/
@[simp]
theorem bgRank_fayersW1YD (μ : YoungDiagram) : bgRank (fayersW1YD μ) = -2 - bgRank μ := by
  rw [← paperCharge_two_zero, fayersW1YD_apply, paperCharge_paperCoreQuotientEquiv_symm]; rfl

/-- $\tau^k$ shifts BG-rank by $\mathrm{BG}(\tau^k \mu) = \mathrm{BG}(\mu) + 5k$. -/
@[simp]
theorem bgRank_fayersTauYD (k : ℤ) (μ : YoungDiagram) :
    bgRank (fayersTauYD k μ) = bgRank μ + 5 * k := by
  rw [← paperCharge_two_zero, fayersTauYD_apply, paperCharge_paperCoreQuotientEquiv_symm]; rfl

@[simp]
lemma paperQuotient_two_fayersW0YD_zero (μ : YoungDiagram) :
    paperQuotient 2 (by decide) (fayersW0YD μ) 0 = paperQuotient 2 (by decide) μ 1 := by
  rw [fayersW0YD_apply, paperQuotient_paperCoreQuotientEquiv_symm]; rfl

@[simp]
lemma paperQuotient_two_fayersW0YD_one (μ : YoungDiagram) :
    paperQuotient 2 (by decide) (fayersW0YD μ) 1 = paperQuotient 2 (by decide) μ 0 := by
  rw [fayersW0YD_apply, paperQuotient_paperCoreQuotientEquiv_symm]; rfl

/-- $w_0$ interchanges the two $2$-quotient components of $\mu$. -/
theorem paperQuotient_two_fayersW0YD (μ : YoungDiagram) :
    paperQuotient 2 (by decide) (fayersW0YD μ) 0 = paperQuotient 2 (by decide) μ 1 ∧
      paperQuotient 2 (by decide) (fayersW0YD μ) 1 = paperQuotient 2 (by decide) μ 0 :=
  ⟨paperQuotient_two_fayersW0YD_zero μ, paperQuotient_two_fayersW0YD_one μ⟩

@[simp]
lemma paperQuotient_two_fayersW1YD_zero (μ : YoungDiagram) :
    paperQuotient 2 (by decide) (fayersW1YD μ) 0 = paperQuotient 2 (by decide) μ 1 := by
  rw [fayersW1YD_apply, paperQuotient_paperCoreQuotientEquiv_symm]; rfl

@[simp]
lemma paperQuotient_two_fayersW1YD_one (μ : YoungDiagram) :
    paperQuotient 2 (by decide) (fayersW1YD μ) 1 = paperQuotient 2 (by decide) μ 0 := by
  rw [fayersW1YD_apply, paperQuotient_paperCoreQuotientEquiv_symm]; rfl

/-- $w_1$ interchanges the two $2$-quotient components of $\mu$. -/
theorem paperQuotient_two_fayersW1YD (μ : YoungDiagram) :
    paperQuotient 2 (by decide) (fayersW1YD μ) 0 = paperQuotient 2 (by decide) μ 1 ∧
      paperQuotient 2 (by decide) (fayersW1YD μ) 1 = paperQuotient 2 (by decide) μ 0 :=
  ⟨paperQuotient_two_fayersW1YD_zero μ, paperQuotient_two_fayersW1YD_one μ⟩

/-- $\tau^k$ preserves each $2$-quotient component of $\mu$. -/
@[simp]
theorem paperQuotient_two_fayersTauYD (k : ℤ) (μ : YoungDiagram) (r : Fin 2) :
    paperQuotient 2 (by decide) (fayersTauYD k μ) r = paperQuotient 2 (by decide) μ r := by
  rw [fayersTauYD_apply, paperQuotient_paperCoreQuotientEquiv_symm]

/-! #### Action on `paperBetaSet` and dihedral group relations -/

private lemma mem_shiftedBetaSet_add_iff (ν : YoungDiagram) (c h q : ℤ) :
    q ∈ ν.shiftedBetaSet (c + h) ↔ q - h ∈ ν.shiftedBetaSet c := by
  rw [YoungDiagram.mem_shiftedBetaSet_iff, YoungDiagram.mem_shiftedBetaSet_iff]
  exact exists_congr fun _ ↦ ⟨fun heq ↦ by linarith, fun heq ↦ by linarith⟩

private lemma mem_image_of_involutive {f : ℤ → ℤ} (hf : Function.Involutive f)
    {S : Set ℤ} {x : ℤ} : x ∈ f '' S ↔ f x ∈ S :=
  ⟨fun ⟨y, hy, hxy⟩ ↦ by rw [← hxy, hf y]; exact hy, fun hx ↦ ⟨f x, hx, hf x⟩⟩

private lemma mem_paperBetaSet_two_zero_iff (μ : YoungDiagram) (q : ℤ) :
    (0 : ℤ) + 2 * q ∈ paperBetaSet μ ↔ q ∈ paperRunner 2 μ 0 := by
  simp [mem_paperRunner_iff]

private lemma mem_paperBetaSet_two_one_iff (μ : YoungDiagram) (q : ℤ) :
    (1 : ℤ) + 2 * q ∈ paperBetaSet μ ↔ q ∈ paperRunner 2 μ 1 := by
  simp [mem_paperRunner_iff]

/-- Beta-set formula for $w_0$: $\mathcal{B}_{w_0 \mu} = w_0(\mathcal{B}_\mu)$. -/
theorem paperBetaSet_fayersW0YD (μ : YoungDiagram) :
    paperBetaSet (fayersW0YD μ) = fayersW0 '' paperBetaSet μ := by
  ext x
  rw [mem_image_of_involutive fayersW0_involutive]
  rcases Int.even_or_odd x with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hx : q + q = (0 : ℤ) + 2 * q := by ring
    have hfx : fayersW0 (q + q) = (1 : ℤ) + 2 * (q - 3) := by
      rw [fayersW0_even ⟨q, rfl⟩]; ring
    rw [hfx, hx, mem_paperBetaSet_two_zero_iff, mem_paperBetaSet_two_one_iff]
    rw [paperRunner_eq_shiftedBetaSet 2 (by decide), paperRunner_eq_shiftedBetaSet 2 (by decide),
      paperQuotient_two_fayersW0YD_zero, paperCharge_two_zero, bgRank_fayersW0YD,
      paperCharge_two_one,
      show (3 - bgRank μ) - 1 = (-bgRank μ - 1) + 3 by ring,
      mem_shiftedBetaSet_add_iff]
  · have hx : 2 * q + 1 = (1 : ℤ) + 2 * q := by ring
    have hfx : fayersW0 (2 * q + 1) = (0 : ℤ) + 2 * (q + 3) := by
      rw [fayersW0_odd ⟨q, rfl⟩]; ring
    rw [hfx, hx, mem_paperBetaSet_two_one_iff, mem_paperBetaSet_two_zero_iff]
    rw [paperRunner_eq_shiftedBetaSet 2 (by decide), paperRunner_eq_shiftedBetaSet 2 (by decide),
      paperQuotient_two_fayersW0YD_one, paperCharge_two_one, bgRank_fayersW0YD,
      paperCharge_two_zero,
      show -(3 - bgRank μ) - 1 = (bgRank μ - 1) + (-3) by ring,
      mem_shiftedBetaSet_add_iff, sub_neg_eq_add]

/-- Beta-set formula for $w_1$: $\mathcal{B}_{w_1 \mu} = w_1(\mathcal{B}_\mu)$. -/
theorem paperBetaSet_fayersW1YD (μ : YoungDiagram) :
    paperBetaSet (fayersW1YD μ) = fayersW1 '' paperBetaSet μ := by
  ext x
  rw [mem_image_of_involutive fayersW1_involutive]
  rcases Int.even_or_odd x with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hx : q + q = (0 : ℤ) + 2 * q := by ring
    have hfx : fayersW1 (q + q) = (1 : ℤ) + 2 * (q + 2) := by
      rw [fayersW1_even ⟨q, rfl⟩]; ring
    rw [hfx, hx, mem_paperBetaSet_two_zero_iff, mem_paperBetaSet_two_one_iff]
    rw [paperRunner_eq_shiftedBetaSet 2 (by decide), paperRunner_eq_shiftedBetaSet 2 (by decide),
      paperQuotient_two_fayersW1YD_zero, paperCharge_two_zero, bgRank_fayersW1YD,
      paperCharge_two_one,
      show (-2 - bgRank μ) - 1 = (-bgRank μ - 1) + (-2) by ring,
      mem_shiftedBetaSet_add_iff, sub_neg_eq_add]
  · have hx : 2 * q + 1 = (1 : ℤ) + 2 * q := by ring
    have hfx : fayersW1 (2 * q + 1) = (0 : ℤ) + 2 * (q - 2) := by
      rw [fayersW1_odd ⟨q, rfl⟩]; ring
    rw [hfx, hx, mem_paperBetaSet_two_one_iff, mem_paperBetaSet_two_zero_iff]
    rw [paperRunner_eq_shiftedBetaSet 2 (by decide), paperRunner_eq_shiftedBetaSet 2 (by decide),
      paperQuotient_two_fayersW1YD_one, paperCharge_two_one, bgRank_fayersW1YD,
      paperCharge_two_zero,
      show -(-2 - bgRank μ) - 1 = (bgRank μ - 1) + 2 by ring,
      mem_shiftedBetaSet_add_iff]

/-- Beta-set formula for $\tau^k$: $\mathcal{B}_{\tau^k \mu} = \tau^k(\mathcal{B}_\mu)$. -/
theorem paperBetaSet_fayersTauYD (k : ℤ) (μ : YoungDiagram) :
    paperBetaSet (fayersTauYD k μ) = fayersTau k '' paperBetaSet μ := by
  ext x
  have himg : x ∈ fayersTau k '' paperBetaSet μ ↔ fayersTau (-k) x ∈ paperBetaSet μ := by
    refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hx ↦ ⟨fayersTau (-k) x, hx, ?_⟩⟩
    · rw [← hxy, ← fayersTau_add, neg_add_cancel, fayersTau_zero]; exact hy
    · rw [← fayersTau_add, add_neg_cancel, fayersTau_zero]
  rw [himg]
  rcases Int.even_or_odd x with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hx : q + q = (0 : ℤ) + 2 * q := by ring
    have hfx : fayersTau (-k) (q + q) = (0 : ℤ) + 2 * (q - 5 * k) := by
      rw [fayersTau_def, negOnePow_even ⟨q, rfl⟩]; ring
    rw [hfx, hx, mem_paperBetaSet_two_zero_iff, mem_paperBetaSet_two_zero_iff]
    rw [paperRunner_eq_shiftedBetaSet 2 (by decide), paperRunner_eq_shiftedBetaSet 2 (by decide),
      paperQuotient_two_fayersTauYD, paperCharge_two_zero, bgRank_fayersTauYD,
      paperCharge_two_zero,
      show (bgRank μ + 5 * k) - 1 = (bgRank μ - 1) + 5 * k by ring,
      mem_shiftedBetaSet_add_iff]
  · have hx : 2 * q + 1 = (1 : ℤ) + 2 * q := by ring
    have hfx : fayersTau (-k) (2 * q + 1) = (1 : ℤ) + 2 * (q + 5 * k) := by
      rw [fayersTau_def, negOnePow_odd ⟨q, rfl⟩]; ring
    rw [hfx, hx, mem_paperBetaSet_two_one_iff, mem_paperBetaSet_two_one_iff]
    rw [paperRunner_eq_shiftedBetaSet 2 (by decide), paperRunner_eq_shiftedBetaSet 2 (by decide),
      paperQuotient_two_fayersTauYD, paperCharge_two_one, bgRank_fayersTauYD,
      paperCharge_two_one,
      show -(bgRank μ + 5 * k) - 1 = (-bgRank μ - 1) + -(5 * k) by ring,
      mem_shiftedBetaSet_add_iff, sub_neg_eq_add]

@[simp]
theorem fayersTauYD_zero (μ : YoungDiagram) : fayersTauYD 0 μ = μ := by
  rw [← paperBetaSet_inj, paperBetaSet_fayersTauYD]
  simp

theorem fayersTauYD_add (k₁ k₂ : ℤ) (μ : YoungDiagram) :
    fayersTauYD (k₁ + k₂) μ = fayersTauYD k₁ (fayersTauYD k₂ μ) := by
  rw [← paperBetaSet_inj, paperBetaSet_fayersTauYD, paperBetaSet_fayersTauYD,
    paperBetaSet_fayersTauYD, ← Set.image_comp]
  congr 1; exact funext (fayersTau_add k₁ k₂)

theorem fayersTauYD_one (μ : YoungDiagram) :
    fayersTauYD 1 μ = fayersW0YD (fayersW1YD μ) := by
  rw [← paperBetaSet_inj, paperBetaSet_fayersTauYD, paperBetaSet_fayersW0YD,
    paperBetaSet_fayersW1YD, ← Set.image_comp]
  congr 1; exact funext fayersTau_one_eq

theorem fayersTauYD_neg_one (μ : YoungDiagram) :
    fayersTauYD (-1) μ = fayersW1YD (fayersW0YD μ) := by
  rw [← paperBetaSet_inj, paperBetaSet_fayersTauYD, paperBetaSet_fayersW1YD,
    paperBetaSet_fayersW0YD, ← Set.image_comp]
  congr 1; exact funext fayersTau_neg_one_eq

/-! #### Preservation of five-runner charges, five-core, and integer crank -/

private def pairSwap (p : ℤ) (a : ℤ) : ℤ :=
  a + negOnePow (p + a)

private lemma pairSwap_involutive (p : ℤ) : Function.Involutive (pairSwap p) := fun a ↦ by
  simp only [pairSwap]
  have hneg : negOnePow (p + (a + negOnePow (p + a))) = -negOnePow (p + a) := by
    rw [show p + (a + negOnePow (p + a)) = (p + a) + negOnePow (p + a) by ring, negOnePow_add]
    rcases negOnePow_eq_one_or_neg_one (p + a) with h | h <;> simp [h]
  rw [hneg]; ring

private lemma pairSwap_mem_Icc {p M B a : ℤ} (hM : Even (p + M)) (hB : Odd (p + B))
    (haM : M ≤ a) (haB : a ≤ B) : M ≤ pairSwap p a ∧ pairSwap p a ≤ B := by
  simp only [pairSwap]
  by_cases ha : Even (p + a)
  · rw [negOnePow_even ha]
    have hne : a ≠ B := fun h ↦ by
      rw [h] at ha; exact (Int.not_even_iff_odd.mpr hB) ha
    omega
  · rw [negOnePow_odd (Int.not_even_iff_odd.mp ha)]
    have hne : a ≠ M := fun h ↦ ha (h ▸ hM)
    omega

private lemma card_mayaCutoffFinset_shiftedBetaSet_local (d : ℤ) (μ : YoungDiagram) {M B : ℤ}
    (hM : M ≤ d - (μ.colLen 0 : ℤ)) (hB : (μ.rowLen 0 : ℤ) + d ≤ B) :
    ((Abacus.mayaCutoffFinset (μ.shiftedBetaSet d) M B).card : ℤ) = d - M + 1 := by
  have heq : Abacus.mayaCutoffFinset (μ.shiftedBetaSet d) M B =
      (Finset.range (d - M + 1).toNat).image (fun i : ℕ ↦ μ.intBetaNumber i + d) := by
    ext q
    simp only [Abacus.mem_mayaCutoffFinset, YoungDiagram.mem_shiftedBetaSet_iff,
      Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hqM, _⟩, ⟨i, hi⟩⟩
      refine ⟨i, ?_, hi⟩
      by_contra hge
      rw [← hi, μ.intBetaNumber_eq_neg_of_colLen_le (by omega)] at hqM; omega
    · rintro ⟨i, hi, rfl⟩
      have hle := μ.strictAnti_intBetaNumber.antitone (Nat.zero_le i)
      simp only [YoungDiagram.intBetaNumber_apply] at hle ⊢
      exact ⟨⟨by omega, by omega⟩, ⟨i, rfl⟩⟩
  rw [heq, Finset.card_image_of_injective _
    (fun _ _ h ↦ μ.strictAnti_intBetaNumber.injective (by linarith)), Finset.card_range]
  omega

private lemma paperCharge_eq_of_pairSwap {h : ℕ} (hh : 1 ≤ h) {μ₁ μ₂ : YoungDiagram}
    {r : Fin h} {p : ℤ}
    (hrun : ∀ a : ℤ, a ∈ paperRunner h μ₁ r ↔ pairSwap p a ∈ paperRunner h μ₂ r) :
    paperCharge h hh μ₁ r = paperCharge h hh μ₂ r := by
  let c₁ := paperCharge h hh μ₁ r
  let ν₁ := paperQuotient h hh μ₁ r
  let c₂ := paperCharge h hh μ₂ r
  let ν₂ := paperQuotient h hh μ₂ r
  let M₀ : ℤ := min ((c₁ - 1) - (ν₁.colLen 0 : ℤ)) ((c₂ - 1) - (ν₂.colLen 0 : ℤ))
  let B₀ : ℤ := max ((ν₁.rowLen 0 : ℤ) + (c₁ - 1)) ((ν₂.rowLen 0 : ℤ) + (c₂ - 1))
  let M : ℤ := if Even (p + M₀) then M₀ else M₀ - 1
  let B : ℤ := if Odd (p + B₀) then B₀ else B₀ + 1
  have hM_le : M ≤ M₀ := by dsimp only [M]; split_ifs <;> omega
  have hB_ge : B₀ ≤ B := by dsimp only [B]; split_ifs <;> omega
  have hM_even : Even (p + M) := by
    dsimp only [M]; split_ifs with h
    · exact h
    · rcases Int.not_even_iff_odd.mp h with ⟨k, hk⟩
      exact ⟨k, by linarith⟩
  have hB_odd : Odd (p + B) := by
    dsimp only [B]; split_ifs with h
    · exact h
    · rcases Int.not_odd_iff_even.mp h with ⟨k, hk⟩
      exact ⟨k, by linarith⟩
  have hcard :
      (Abacus.mayaCutoffFinset (paperRunner h μ₁ r) M B).card =
        (Abacus.mayaCutoffFinset (paperRunner h μ₂ r) M B).card := by
    refine Finset.card_bij (fun a _ ↦ pairSwap p a) (fun a ha ↦ ?_)
      (fun _ _ _ _ heq ↦ (pairSwap_involutive p).injective heq) (fun b hb ↦ ?_)
    · rw [Abacus.mem_mayaCutoffFinset] at ha ⊢
      exact ⟨pairSwap_mem_Icc hM_even hB_odd ha.1.1 ha.1.2, (hrun a).mp ha.2⟩
    · rw [Abacus.mem_mayaCutoffFinset] at hb
      refine ⟨pairSwap p b, Abacus.mem_mayaCutoffFinset.mpr
        ⟨pairSwap_mem_Icc hM_even hB_odd hb.1.1 hb.1.2, ?_⟩, pairSwap_involutive p b⟩
      rw [hrun, pairSwap_involutive]; exact hb.2
  have hcast := congrArg (fun n : ℕ ↦ (n : ℤ)) hcard
  rw [paperRunner_eq_shiftedBetaSet h hh μ₁ r, paperRunner_eq_shiftedBetaSet h hh μ₂ r,
    card_mayaCutoffFinset_shiftedBetaSet_local (c₁ - 1) ν₁
      (le_trans hM_le (min_le_left _ _)) (le_trans (le_max_left _ _) hB_ge),
    card_mayaCutoffFinset_shiftedBetaSet_local (c₂ - 1) ν₂
      (le_trans hM_le (min_le_right _ _)) (le_trans (le_max_right _ _) hB_ge)] at hcast
  linarith

/-- $w_0$ preserves all five-runner charges. -/
@[simp]
theorem paperCharge_five_fayersW0YD (μ : YoungDiagram) (r : Fin 5) :
    paperCharge 5 (by decide) (fayersW0YD μ) r = paperCharge 5 (by decide) μ r := by
  refine paperCharge_eq_of_pairSwap (by decide) (p := (r.1 : ℤ) + 1) fun a ↦ ?_
  rw [mem_paperRunner_iff, mem_paperRunner_iff, paperBetaSet_fayersW0YD,
    mem_image_of_involutive fayersW0_involutive, fayersW0_eq_sub_five_mul_negOnePow]
  have hpar : negOnePow ((r.1 : ℤ) + 5 * a) = -negOnePow (((r.1 : ℤ) + 1) + a) := by
    rw [negOnePow_add, negOnePow_odd_mul ⟨2, by norm_num⟩,
      show ((r.1 : ℤ) + 1) + a = (r.1 : ℤ) + a + 1 by ring,
      negOnePow_add, negOnePow_add, negOnePow_one]
    ring
  simp only [Nat.cast_ofNat, pairSwap]
  rw [show (r.1 : ℤ) + 5 * a - 5 * negOnePow ((r.1 : ℤ) + 5 * a) =
    (r.1 : ℤ) + 5 * (a + negOnePow ((r.1 : ℤ) + 1 + a)) by rw [hpar]; ring]

/-- $w_1$ preserves all five-runner charges. -/
@[simp]
theorem paperCharge_five_fayersW1YD (μ : YoungDiagram) (r : Fin 5) :
    paperCharge 5 (by decide) (fayersW1YD μ) r = paperCharge 5 (by decide) μ r := by
  refine paperCharge_eq_of_pairSwap (by decide) (p := (r.1 : ℤ)) fun a ↦ ?_
  rw [mem_paperRunner_iff, mem_paperRunner_iff, paperBetaSet_fayersW1YD,
    mem_image_of_involutive fayersW1_involutive, fayersW1_eq_add_five_mul_negOnePow]
  have hpar : negOnePow ((r.1 : ℤ) + 5 * a) = negOnePow ((r.1 : ℤ) + a) := by
    rw [negOnePow_add, negOnePow_odd_mul ⟨2, by norm_num⟩, negOnePow_add]
  simp only [Nat.cast_ofNat, pairSwap]
  rw [show (r.1 : ℤ) + 5 * a + 5 * negOnePow ((r.1 : ℤ) + 5 * a) =
    (r.1 : ℤ) + 5 * (a + negOnePow ((r.1 : ℤ) + a)) by rw [hpar]; ring]

/-- $\tau^k$ preserves all five-runner charges. -/
@[simp]
theorem paperCharge_five_fayersTauYD (k : ℤ) (μ : YoungDiagram) (r : Fin 5) :
    paperCharge 5 (by decide) (fayersTauYD k μ) r = paperCharge 5 (by decide) μ r := by
  induction k using Int.induction_on with
  | zero => rw [fayersTauYD_zero]
  | succ n ih =>
    rw [add_comm, fayersTauYD_add, fayersTauYD_one, paperCharge_five_fayersW0YD,
      paperCharge_five_fayersW1YD, ih]
  | pred n ih =>
    rw [sub_eq_neg_add, fayersTauYD_add, fayersTauYD_neg_one, paperCharge_five_fayersW1YD,
      paperCharge_five_fayersW0YD, ih]

private lemma paperCore_eq_of_paperCharge_eq {h : ℕ} (hh : 1 ≤ h) {μ₁ μ₂ : YoungDiagram}
    (hc : ∀ r : Fin h, paperCharge h hh μ₁ r = paperCharge h hh μ₂ r) :
    paperCore h hh μ₁ = paperCore h hh μ₂ := by
  apply (coreChargeEquiv h hh).injective
  refine Subtype.ext (funext fun r ↦ ?_)
  rw [coreChargeEquiv_apply_val, coreChargeEquiv_apply_val, paperCharge_core, paperCharge_core,
    hc r]

/-- $w_0$ preserves the five-core. -/
@[simp]
theorem paperCore_five_fayersW0YD (μ : YoungDiagram) :
    paperCore 5 (by decide) (fayersW0YD μ) = paperCore 5 (by decide) μ :=
  paperCore_eq_of_paperCharge_eq (by decide) (paperCharge_five_fayersW0YD μ)

/-- $w_1$ preserves the five-core. -/
@[simp]
theorem paperCore_five_fayersW1YD (μ : YoungDiagram) :
    paperCore 5 (by decide) (fayersW1YD μ) = paperCore 5 (by decide) μ :=
  paperCore_eq_of_paperCharge_eq (by decide) (paperCharge_five_fayersW1YD μ)

/-- $\tau^k$ preserves the five-core. -/
@[simp]
theorem paperCore_five_fayersTauYD (k : ℤ) (μ : YoungDiagram) :
    paperCore 5 (by decide) (fayersTauYD k μ) = paperCore 5 (by decide) μ :=
  paperCore_eq_of_paperCharge_eq (by decide) (paperCharge_five_fayersTauYD k μ)

/-- $w_0$ preserves the integer five-core crank. -/
@[simp]
theorem fiveCoreCrank_fayersW0YD (μ : YoungDiagram) :
    fiveCoreCrank (fayersW0YD μ) = fiveCoreCrank μ := by
  rw [fiveCoreCrank_eq_charges, fiveCoreCrank_eq_charges,
    paperCharge_five_fayersW0YD, paperCharge_five_fayersW0YD, paperCharge_five_fayersW0YD]

/-- $w_1$ preserves the integer five-core crank. -/
@[simp]
theorem fiveCoreCrank_fayersW1YD (μ : YoungDiagram) :
    fiveCoreCrank (fayersW1YD μ) = fiveCoreCrank μ := by
  rw [fiveCoreCrank_eq_charges, fiveCoreCrank_eq_charges,
    paperCharge_five_fayersW1YD, paperCharge_five_fayersW1YD, paperCharge_five_fayersW1YD]

/-- $\tau^k$ preserves the integer five-core crank. -/
@[simp]
theorem fiveCoreCrank_fayersTauYD (k : ℤ) (μ : YoungDiagram) :
    fiveCoreCrank (fayersTauYD k μ) = fiveCoreCrank μ := by
  rw [fiveCoreCrank_eq_charges, fiveCoreCrank_eq_charges,
    paperCharge_five_fayersTauYD, paperCharge_five_fayersTauYD, paperCharge_five_fayersTauYD]

/-! #### Size shift formulas -/

private lemma card_eq_twoCore_bgRank_add_quotient (μ : YoungDiagram) :
    (μ.card : ℤ) =
      bgRank μ * (2 * bgRank μ - 1) +
        2 * (((paperQuotient 2 (by decide) μ 0).card : ℤ) +
          ((paperQuotient 2 (by decide) μ 1).card : ℤ)) := by
  have h1 := card_eq_core_add_mul_sum_paperQuotient 2 (by decide) μ
  have h2 := card_twoCore_eq (paperCore 2 (by decide) μ).2
  rw [← bgRank_eq_bgRank_twoCore] at h2
  rw [Fin.sum_univ_two] at h1
  have hcast := congrArg (fun n : ℕ ↦ (n : ℤ)) h1
  push_cast at hcast
  linarith

/-- Size shift under $w_0$: $|w_0 \mu| = |\mu| + 5(3 - 2 \mathrm{BG}(\mu))$. -/
theorem card_fayersW0YD (μ : YoungDiagram) :
    ((fayersW0YD μ).card : ℤ) = (μ.card : ℤ) + 5 * (3 - 2 * bgRank μ) := by
  rw [card_eq_twoCore_bgRank_add_quotient (fayersW0YD μ), card_eq_twoCore_bgRank_add_quotient μ,
    bgRank_fayersW0YD, paperQuotient_two_fayersW0YD_zero, paperQuotient_two_fayersW0YD_one]
  ring

/-- Size shift under $w_1$: $|w_1 \mu| = |\mu| + 5(2 \mathrm{BG}(\mu) + 2)$. -/
theorem card_fayersW1YD (μ : YoungDiagram) :
    ((fayersW1YD μ).card : ℤ) = (μ.card : ℤ) + 5 * (2 * bgRank μ + 2) := by
  rw [card_eq_twoCore_bgRank_add_quotient (fayersW1YD μ), card_eq_twoCore_bgRank_add_quotient μ,
    bgRank_fayersW1YD, paperQuotient_two_fayersW1YD_zero, paperQuotient_two_fayersW1YD_one]
  ring

/-- Size shift under $\tau^k$:
$|\tau^k \mu| = |\mu| + 5(10 k^2 + (4 \mathrm{BG}(\mu) - 1) k)$. -/
theorem card_fayersTauYD (k : ℤ) (μ : YoungDiagram) :
    ((fayersTauYD k μ).card : ℤ) =
      (μ.card : ℤ) + 5 * (10 * k ^ 2 + (4 * bgRank μ - 1) * k) := by
  rw [card_eq_twoCore_bgRank_add_quotient (fayersTauYD k μ),
    card_eq_twoCore_bgRank_add_quotient μ, bgRank_fayersTauYD, paperQuotient_two_fayersTauYD,
    paperQuotient_two_fayersTauYD]
  ring

/-! ### 3. Translation and reflection identities for $K_{n, j}$ -/

/-- Integer-indexed crank polynomial $K_{n, j}(z)$, with negative first indices interpreted as
zero (Corollaries `cor:bg-translation` and `cor:bg-reflections`). -/
noncomputable def crankPolyZ (n : ℤ) (j : ℤ) : LaurentPolynomial ℤ :=
  if 0 ≤ n then crankPoly n.toNat j else 0

/-- Definitional formula for `crankPolyZ`. -/
lemma crankPolyZ_def (n : ℤ) (j : ℤ) :
    crankPolyZ n j = if 0 ≤ n then crankPoly n.toNat j else 0 := by rfl

@[simp]
lemma crankPolyZ_natCast (n : ℕ) (j : ℤ) : crankPolyZ (n : ℤ) j = crankPoly n j := by
  simp [crankPolyZ_def]

lemma crankPolyZ_of_nonneg {n : ℤ} (hn : 0 ≤ n) (j : ℤ) :
    crankPolyZ n j = crankPoly n.toNat j := by
  simp [crankPolyZ_def, hn]

lemma crankPolyZ_of_neg {n : ℤ} (hn : n < 0) (j : ℤ) : crankPolyZ n j = 0 := by
  have hnot : ¬ (0 ≤ n) := by omega
  simp [crankPolyZ_def, hnot]

/-- Nonnegativity of the BG-rank translation shift $\Delta = 10 k^2 + (4r - 1) k$ for
$r \in \{-2, -1, 0, 1, 2\}$ and $k \in \mathbb{Z}$ (Corollary `cor:bg-translation`). -/
theorem bgShift_nonneg {r k : ℤ} (hr : -2 ≤ r) (hr' : r ≤ 2) :
    0 ≤ 10 * k ^ 2 + (4 * r - 1) * k := by
  have hk : k = 0 ∨ 1 ≤ k ∨ k ≤ -1 := by omega
  rcases hk with rfl | hk | hk <;> nlinarith

/-- Two-core size difference formula (Equation `eq:bg-shift`):
$5 (10 k^2 + (4r - 1) k) = (r + 5k)(2(r + 5k) - 1) - r(2r - 1)$. -/
theorem bgShift_eq {r k : ℤ} :
    5 * (10 * k ^ 2 + (4 * r - 1) * k) =
      (r + 5 * k) * (2 * (r + 5 * k) - 1) - r * (2 * r - 1) := by
  ring

private lemma crankPoly_eq_crankPolyZ_of_equiv {n : ℕ} {j j' δ : ℤ}
    (e : YoungDiagram ≃ YoungDiagram)
    (hcard_fwd : ∀ μ : YoungDiagram, bgRank μ = j → ((e μ).card : ℤ) = (μ.card : ℤ) + 5 * δ)
    (hbg_fwd : ∀ μ : YoungDiagram, bgRank μ = j → bgRank (e μ) = j')
    (hcard_bwd : ∀ μ : YoungDiagram, bgRank μ = j' →
      ((e.symm μ).card : ℤ) = (μ.card : ℤ) - 5 * δ)
    (hbg_bwd : ∀ μ : YoungDiagram, bgRank μ = j' → bgRank (e.symm μ) = j)
    (hcrank : ∀ μ : YoungDiagram, fiveCoreCrank (e μ) = fiveCoreCrank μ) :
    crankPoly n j = crankPolyZ ((n : ℤ) + δ) j' := by
  by_cases hnn : 0 ≤ (n : ℤ) + δ
  · rw [crankPolyZ_of_nonneg hnn, crankPoly_def, crankPoly_def]
    set m : ℕ := ((n : ℤ) + δ).toNat
    have hm : (m : ℤ) = (n : ℤ) + δ := Int.toNat_of_nonneg hnn
    refine Finset.sum_bij
      (fun p hp ↦
        (e (YoungDiagram.ofPartition p)).toPartition (by
          have h1 := hcard_fwd (YoungDiagram.ofPartition p)
            (by rw [← partBgRank_def]; exact (Finset.mem_filter.mp hp).2)
          rw [YoungDiagram.card_ofPartition] at h1; omega))
      (fun p hp ↦ ?_) (fun _ _ _ _ heq ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ ?_)
    · rw [Finset.mem_filter] at hp ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [partBgRank_def, YoungDiagram.ofPartition_toPartition]
      exact hbg_fwd _ (by rw [← partBgRank_def]; exact hp.2)
    · have hYD := congrArg YoungDiagram.ofPartition heq
      rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.ofPartition_toPartition] at hYD
      exact YoungDiagram.ofPartition_injective (e.injective hYD)
    · rw [Finset.mem_filter] at hq
      let p : Nat.Partition (5 * n + 4) :=
        (e.symm (YoungDiagram.ofPartition q)).toPartition (by
          have h1 := hcard_bwd (YoungDiagram.ofPartition q)
            (by rw [← partBgRank_def]; exact hq.2)
          rw [YoungDiagram.card_ofPartition] at h1; omega)
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [partBgRank_def, YoungDiagram.ofPartition_toPartition]
        exact hbg_bwd _ (by rw [← partBgRank_def]; exact hq.2)
      · apply YoungDiagram.ofPartition_injective
        rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.ofPartition_toPartition,
          Equiv.apply_symm_apply]
    · rw [partFiveCoreCrank_def, partFiveCoreCrank_def, YoungDiagram.ofPartition_toPartition,
        hcrank]
  · rw [crankPolyZ_of_neg (by omega), crankPoly_def]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    exfalso
    have h1 := hcard_fwd (YoungDiagram.ofPartition p)
      (by rw [← partBgRank_def]; exact (Finset.mem_filter.mp hp).2)
    rw [YoungDiagram.card_ofPartition] at h1
    have h0 : (0 : ℤ) ≤ ((e (YoungDiagram.ofPartition p)).card : ℤ) := Nat.cast_nonneg _
    omega

/-- Translation identity for crank polynomials (Corollary `cor:bg-translation`,
Equation `eq:five-families`): for $r \in \{-2, -1, 0, 1, 2\}$ and $k \in \mathbb{Z}$,
$K_{n, r + 5k}(z) = K_{n - (10k^2 + (4r - 1)k), r}(z)$ with negative first indices zero. -/
theorem crankPolyZ_translation (n : ℕ) {r k : ℤ} (hr : -2 ≤ r) (hr' : r ≤ 2) :
    crankPoly n (r + 5 * k) =
      crankPolyZ ((n : ℤ) - (10 * k ^ 2 + (4 * r - 1) * k)) r := by
  have hΔ : 0 ≤ 10 * k ^ 2 + (4 * r - 1) * k := bgShift_nonneg hr hr'
  set d : ℕ := (10 * k ^ 2 + (4 * r - 1) * k).toNat
  have hd : (d : ℤ) = 10 * k ^ 2 + (4 * r - 1) * k := Int.toNat_of_nonneg hΔ
  rw [← hd, sub_eq_add_neg]
  refine crankPoly_eq_crankPolyZ_of_equiv (fayersTauYD (-k)) (δ := -(d : ℤ))
    (fun μ hbg ↦ by rw [card_fayersTauYD, hbg, hd]; ring)
    (fun μ hbg ↦ by rw [bgRank_fayersTauYD, hbg]; ring)
    (fun μ hbg ↦ by rw [fayersTauYD_symm, neg_neg, card_fayersTauYD, hbg, hd]; ring)
    (fun μ hbg ↦ by rw [fayersTauYD_symm, neg_neg, bgRank_fayersTauYD, hbg])
    (fiveCoreCrank_fayersTauYD (-k))

/-- First reflection identity for crank polynomials (Corollary `cor:bg-reflections`,
Equation `eq:bg-reflection-distributions`): $K_{n, j}(z) = K_{n + 3 - 2j, 3 - j}(z)$. -/
theorem crankPolyZ_reflection_w0 (n : ℕ) (j : ℤ) :
    crankPoly n j = crankPolyZ ((n : ℤ) + 3 - 2 * j) (3 - j) := by
  rw [show (n : ℤ) + 3 - 2 * j = (n : ℤ) + (3 - 2 * j) by ring]
  refine crankPoly_eq_crankPolyZ_of_equiv fayersW0YD (δ := 3 - 2 * j)
    (fun μ hbg ↦ by rw [card_fayersW0YD, hbg])
    (fun μ hbg ↦ by rw [bgRank_fayersW0YD, hbg])
    (fun μ hbg ↦ by rw [fayersW0YD_symm, card_fayersW0YD, hbg]; ring)
    (fun μ hbg ↦ by rw [fayersW0YD_symm, bgRank_fayersW0YD, hbg]; ring)
    fiveCoreCrank_fayersW0YD

/-- Second reflection identity for crank polynomials (Corollary `cor:bg-reflections`,
Equation `eq:bg-reflection-distributions`): $K_{n, j}(z) = K_{n + 2j + 2, -2 - j}(z)$. -/
theorem crankPolyZ_reflection_w1 (n : ℕ) (j : ℤ) :
    crankPoly n j = crankPolyZ ((n : ℤ) + 2 * j + 2) (-2 - j) := by
  rw [show (n : ℤ) + 2 * j + 2 = (n : ℤ) + (2 * j + 2) by ring]
  refine crankPoly_eq_crankPolyZ_of_equiv fayersW1YD (δ := 2 * j + 2)
    (fun μ hbg ↦ by rw [card_fayersW1YD, hbg])
    (fun μ hbg ↦ by rw [bgRank_fayersW1YD, hbg])
    (fun μ hbg ↦ by rw [fayersW1YD_symm, card_fayersW1YD, hbg]; ring)
    (fun μ hbg ↦ by rw [fayersW1YD_symm, bgRank_fayersW1YD, hbg]; ring)
    fiveCoreCrank_fayersW1YD

/-- Reduction of BG-rank $2$ to BG-rank $1$ (Equation `eq:bg-three-representatives`):
$K_{n, 2}(z) = K_{n - 1, 1}(z)$. -/
theorem crankPoly_two (n : ℕ) : crankPoly n 2 = crankPolyZ ((n : ℤ) - 1) 1 := by
  simpa [sub_eq_add_neg, add_assoc] using crankPolyZ_reflection_w0 n 2

/-- Reduction of BG-rank $-2$ to BG-rank $0$ (Equation `eq:bg-three-representatives`):
$K_{n, -2}(z) = K_{n - 2, 0}(z)$. -/
theorem crankPoly_neg_two (n : ℕ) : crankPoly n (-2) = crankPolyZ ((n : ℤ) - 2) 0 := by
  simpa [sub_eq_add_neg, add_assoc] using crankPolyZ_reflection_w1 n (-2)

end Papers.arxiv_2610_28186
