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
public import Papers.arxiv_2610_28186.CoreCoordinates
public import Mathlib.Data.Fin.VecNotation

import Papers.arxiv_2610_28186.ThetaKernel
import Papers.arxiv_2610_28186.OneFactorBoundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive Lattice Factorization and Exceptional One-Factor Pairs

Formalization of Section 4 (Theorem `thm:expansion`, Theorem `thm:strong`, and Theorem `thm:main`)
and Section 5.2 (Corollary `cor:exceptional-pairs` and the explicit negative example at
$b = (1, -1, -1, 1, 1)$) of `arXiv:2610.28186`.

## Main declarations

- `invTA`, `quadQ_invT_sub`, `quadQ_invT`, `linL_rotRho_invT`, `chargeOfA_sub_invT`: involution $T$
  on $\mathcal{A}$ and its action on $Q$, $L \circ \rho$, and five-runner charges (`eq:T`,
  `eq:pair-degrees`, `eq:charge-change`).
- `edgeSign_invT_of_even`, `negSignCount_invT_of_even`, `thetaOfA_invT_of_even`,
  `edgeSign_invT_of_odd`, `edgeSign_invT_zero_eq_two_of_odd`,
  `sigmaCharge_chargeOfA_invT_of_odd`, `thetaOfA_sub_X_pow_mul_invT_of_odd`,
  `thetaOfA_sub_X_pow_mul_invT_of_even`: parity analysis and exact factorizations
  (`eq:even-positive`, `eq:odd-factor`) for arbitrary Euler multiplicity $\ell$.
- `bareQuotientSeries`, `fiveCyclotomic_mul_bareQuotientSeries`, `pairedDiff`, `pairedKernel`,
  `bareQuotientSeries_eq_paired`: divisibility $[5]_z \Xi = \Omega$ (`eq:Xi`,
  `eq:signed-divisibility`) and bare paired expansion.
- `eightFactorSeries`, `nineFactorSeries`, `quotientSeries`, `isNonnegUQ_pairedKernel`,
  `eightFactorSeries_eq_paired`, `isNonnegUZQ_eightFactorSeries`, `isNonnegUZQ_quotientSeries`,
  `crankQuotient`, `fiveCyclotomic_mul_crankQuotient`, `isNonnegLaurent_crankQuotient`,
  `coeffQU_zero_quotientSeries`: Theorem `thm:expansion`, Theorem `thm:strong`, and Theorem
  `thm:main` (`eq:positive-lattice`, `eq:H-generating`).
- `pairedOneFactor`, `nineFactorSeries_eq_paired`, `mem_exceptionalSet_iff_parity`,
  `pairedOneFactor_eq_kernelA_of_all_odd`, `pairedOneFactor_eq_kernelA'_of_parity10011`,
  `isNonnegUQ_pairedOneFactor_of_not_mem`, `exceptionalExample`, `exceptional_example_neg`:
  Corollary `cor:exceptional-pairs` and the explicit exceptional witness $b = (1, -1, -1, 1, 1)$.

## Source correspondence

- `bg_five_core_20261020.tex` (`arXiv:2610.28186`), Section 1
  (Theorems `thm:main`, `thm:strong`), Section 4 (Theorem `thm:expansion`, Equations `eq:T`,
  `eq:paired-kernel`, `eq:positive-lattice`, `eq:Xi`, `eq:signed-divisibility`, `eq:pair-degrees`,
  `eq:charge-change`, `eq:even-positive`, `eq:odd-factor`, `eq:H-generating`), and Section 5.2
  (Corollary `cor:exceptional-pairs` and the example $b = (1, -1, -1, 1, 1)$).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_28186

open scoped BigOperators
open PowerSeries LaurentPolynomial

/-! ### Involution $T$ on $\mathcal{A}$ (`eq:T`, `eq:pair-degrees`, `eq:charge-change`) -/

/-- The lattice pairing involution $T$ restricted to $\mathcal{A}$ (Equation `eq:T`). -/
def invTA : LatticeA ≃ LatticeA where
  toFun a := ⟨invT a.1, (sum_invT a.1).trans a.2⟩
  invFun a := ⟨invT a.1, (sum_invT a.1).trans a.2⟩
  left_inv a := Subtype.ext (invT_invT a.1)
  right_inv a := Subtype.ext (invT_invT a.1)

/-- Definitional characterization of `invTA`. -/
lemma invTA_def :
    invTA =
      { toFun := fun a ↦ ⟨invT a.1, (sum_invT a.1).trans a.2⟩
        invFun := fun a ↦ ⟨invT a.1, (sum_invT a.1).trans a.2⟩
        left_inv := fun a ↦ Subtype.ext (invT_invT a.1)
        right_inv := fun a ↦ Subtype.ext (invT_invT a.1) } := by rfl

@[simp]
lemma invTA_apply_val (a : LatticeA) : (invTA a).1 = invT a.1 := by rfl

lemma invTA_apply (a : LatticeA) : invTA a = ⟨invT a.1, (sum_invT a.1).trans a.2⟩ := by rfl

@[simp]
lemma invTA_symm : invTA.symm = invTA := by rfl

@[simp]
lemma invTA_invTA (a : LatticeA) : invTA (invTA a) = a :=
  Subtype.ext (invT_invT a.1)

/-- General quadratic-form shift under $T$: $Q(Ta) - Q(a) = a_4 \sum_{i=0}^4 a_i$. -/
theorem quadQ_invT_sub (a : Fin 5 → ℤ) :
    quadQ (invT a) - quadQ a = a 4 * ∑ i : Fin 5, a i := by
  rw [quadQ_eq_sum, quadQ_eq_sum, Fin.sum_univ_five]
  simp only [invT_zero, invT_one, invT_two, invT_three, invT_four]
  ring

/-- Quadratic-form shift on $\mathcal{A}$: $Q(Ta) = Q(a) + a_4$ (Equation `eq:pair-degrees`). -/
theorem quadQ_invT {a : Fin 5 → ℤ} (ha : ∑ i : Fin 5, a i = 1) :
    quadQ (invT a) = quadQ a + a 4 := by
  have h := quadQ_invT_sub a
  rw [ha, mul_one] at h
  linarith

/-- Linear-form shift under $T$: $L(\rho(Ta)) = L(\rho a) + 5 a_4$ (Equation `eq:pair-degrees`). -/
theorem linL_rotRho_invT (a : Fin 5 → ℤ) :
    linL (rotRho (invT a)) = linL (rotRho a) + 5 * a 4 := by
  rw [linL_eq_sum, linL_eq_sum]
  simp only [rotRho_one, rotRho_two, rotRho_three, rotRho_four, invT_zero, invT_one, invT_two,
    invT_three]
  ring

/-- Charge change under $T$: $c(b) - c(Tb) = (2 b_4, b_4, 0, -b_4, -2 b_4)$
(Equation `eq:charge-change`). -/
theorem chargeOfA_sub_invT (b : Fin 5 → ℤ) :
    chargeOfA b - chargeOfA (invT b) = ![2 * b 4, b 4, 0, -b 4, -2 * b 4] := by
  ext r
  fin_cases r <;>
    simp only [Pi.sub_apply, chargeOfA_zero, chargeOfA_one, chargeOfA_two, chargeOfA_three,
      chargeOfA_four, invT_zero, invT_one, invT_two, invT_three, invT_four, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    ring

/-! ### Edge-sign parity and theta factorizations under $T$ (`eq:even-positive`, `eq:odd-factor`) -/

/-- When $b_4$ is even, $T$ preserves all five edge signs. -/
theorem edgeSign_invT_of_even {b : Fin 5 → ℤ} (hb : Even (b 4)) (i : Fin 5) :
    edgeSign (invT b) i = edgeSign b i := by
  obtain ⟨k, hk⟩ := hb
  fin_cases i <;>
    simp only [edgeSign_def, invT_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    split_ifs <;> omega

/-- When $b_4$ is even, $T$ preserves the negative edge-sign count $k(b)$. -/
theorem negSignCount_invT_of_even {b : Fin 5 → ℤ} (hb : Even (b 4)) :
    negSignCount (invT b) = negSignCount b := by
  simp only [negSignCount_def, edgeSign_invT_of_even hb]

/-- When $b_4$ is even, $T$ preserves the theta weight $\Theta_b$. -/
theorem thetaOfA_invT_of_even {b : Fin 5 → ℤ} (hb : Even (b 4)) :
    thetaOfA (invT b) = thetaOfA b := by
  rw [thetaOfA_def, thetaOfA_def, negSignCount_invT_of_even hb]

/-- Even-shift factorization (Equation `eq:even-positive`, for arbitrary $\ell \ge 1$):
when $b_4 = 2t$ with $t \ge 1$,
$(\Theta_b - q^{2t} \Theta_{Tb}) / D(q)^\ell =
\Theta_{Tb} \prod_{m \ge 1} (1 - q^{2m})^{-(\ell - \delta_{m, t})}$. -/
theorem thetaOfA_sub_X_pow_mul_invT_of_even {b : Fin 5 → ℤ} {t : ℕ} (ht : 1 ≤ t)
    (hb : b 4 = 2 * (t : ℤ)) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (thetaOfA b - PowerSeries.X ^ (2 * t) * thetaOfA (invT b)) * eulerDInvUQ ^ ℓ =
      thetaOfA (invT b) *
        liftZToUQ (PowerSeries.expand 2 (NeZero.ne 2)
          (eulerProd (Function.update (fun _ ↦ ℓ) t (ℓ - 1)))) := by
  have hev : Even (b 4) := ⟨(t : ℤ), by omega⟩
  rw [← thetaOfA_invT_of_even hev,
    show thetaOfA (invT b) - PowerSeries.X ^ (2 * t) * thetaOfA (invT b) =
        thetaOfA (invT b) * (1 - PowerSeries.X ^ (2 * t)) by ring,
    mul_assoc]
  congr 1
  have h1 : (1 - PowerSeries.X ^ (2 * t) : SeriesUQ) =
      liftZToUQ (PowerSeries.expand 2 (NeZero.ne 2) (1 - PowerSeries.X ^ t)) := by
    rw [map_sub, map_one, map_pow, PowerSeries.expand_X, map_sub, map_one, map_pow,
      map_pow, liftZToUQ_X, ← pow_mul]
  have h2 : eulerDInvUQ ^ ℓ =
      liftZToUQ (PowerSeries.expand 2 (NeZero.ne 2) (eulerEInv ^ ℓ)) := by
    rw [eulerDInvUQ_def, eulerDInv_def, ← map_pow, ← map_pow]
  rw [h1, h2, ← map_mul, ← map_mul, ← pow_one (1 - PowerSeries.X ^ t : SeriesZ), ← seriesR_def,
    seriesR_eq_eulerProd ht hℓ]

/-- When $b_4$ is odd, $T$ flips precisely edge signs $e_0$ and $e_2$ and fixes $e_1, e_3, e_4$. -/
theorem edgeSign_invT_of_odd {b : Fin 5 → ℤ} (hb : Odd (b 4)) (i : Fin 5) :
    edgeSign (invT b) i = if i = 0 ∨ i = 2 then -edgeSign b i else edgeSign b i := by
  obtain ⟨k, hk⟩ := hb
  fin_cases i <;>
    simp only [edgeSign_def, invT_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.reduceEq,
      or_self, true_or, or_true, ↓reduceIte] <;>
    split_ifs <;> omega

/-- When $b \in \mathcal{A}$ has odd $b_4$, the two flipped edge signs at $Tb$ agree:
$e_0(Tb) = e_2(Tb)$. -/
theorem edgeSign_invT_zero_eq_two_of_odd {b : Fin 5 → ℤ} (ha : ∑ i : Fin 5, b i = 1)
    (hb : Odd (b 4)) :
    edgeSign (invT b) 0 = edgeSign (invT b) 2 := by
  rw [Fin.sum_univ_five] at ha
  obtain ⟨k, hk⟩ := hb
  simp only [edgeSign_def, invT_def, Fin.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  split_ifs <;> omega

/-- When $b \in \mathcal{A}$ has odd $b_4$, precisely runner signs $\sigma_1$ and $\sigma_3$ flip
under $T$, while $\sigma_0, \sigma_2, \sigma_4$ remain fixed. -/
theorem sigmaCharge_chargeOfA_invT_of_odd {b : Fin 5 → ℤ} (ha : ∑ i : Fin 5, b i = 1)
    (hb : Odd (b 4)) (r : Fin 5) :
    sigmaCharge (chargeOfA (invT b)) r =
      if r = 1 ∨ r = 3 then -sigmaCharge (chargeOfA b) r else sigmaCharge (chargeOfA b) r := by
  have haT : ∑ i : Fin 5, invT b i = 1 := (sum_invT b).trans ha
  obtain ⟨h0, h1, h2, h3, h4⟩ := sigmaCharge_chargeOfA_eq_edgeSign ha
  obtain ⟨h0', h1', h2', h3', h4'⟩ := sigmaCharge_chargeOfA_eq_edgeSign haT
  fin_cases r
  · simpa [h0, h0'] using edgeSign_invT_of_odd hb 4
  · simpa [h1, h1'] using edgeSign_invT_of_odd hb 2
  · simpa [h2, h2'] using edgeSign_invT_of_odd hb 1
  · simpa [h3, h3'] using edgeSign_invT_of_odd hb 0
  · simpa [h4, h4'] using edgeSign_invT_of_odd hb 3

/-- When $b \in \mathcal{A}$ has odd $b_4$, the two flipped runner signs at $Tb$ agree:
$\sigma_1(c(Tb)) = \sigma_3(c(Tb))$. -/
theorem sigmaCharge_chargeOfA_invT_one_eq_three {b : Fin 5 → ℤ} (ha : ∑ i : Fin 5, b i = 1)
    (hb : Odd (b 4)) :
    sigmaCharge (chargeOfA (invT b)) 1 = sigmaCharge (chargeOfA (invT b)) 3 := by
  have haT : ∑ i : Fin 5, invT b i = 1 := (sum_invT b).trans ha
  obtain ⟨_, h1', _, h3', _⟩ := sigmaCharge_chargeOfA_eq_edgeSign haT
  rw [h1', h3', edgeSign_invT_zero_eq_two_of_odd ha hb]

private lemma odd_sign_trichotomy {b : Fin 5 → ℤ} (ha : ∑ i : Fin 5, b i = 1) (hb : Odd (b 4)) :
    let a := invT b
    let k3 := (({1, 3, 4} : Finset (Fin 5)).filter fun i ↦ edgeSign a i = -1).card
    (k3 = 0 ∨ k3 = 2) ∧
      (negSignCount a = k3 + if edgeSign a 0 = -1 then 2 else 0) ∧
      (negSignCount b = k3 + if edgeSign a 0 = 1 then 2 else 0) ∧
      (∏ r ∈ ({0, 2, 4} : Finset (Fin 5)),
          if sigmaCharge (chargeOfA a) r = 1 then thetaS else thetaSInv) =
        if k3 = 0 then thetaS ^ 3 else thetaS * thetaSInv ^ 2 := by
  intro a k3
  have haT : ∑ i : Fin 5, a i = 1 := (sum_invT b).trans ha
  have h02 : edgeSign a 0 = edgeSign a 2 := edgeSign_invT_zero_eq_two_of_odd ha hb
  have hprod := prod_edgeSign_eq_one a
  rw [Fin.prod_univ_five] at hprod
  have hba : ∀ i : Fin 5,
      edgeSign b i = if i = 0 ∨ i = 2 then -edgeSign a i else edgeSign a i := fun i ↦ by
    have hflip : edgeSign a i = if i = 0 ∨ i = 2 then -edgeSign b i else edgeSign b i :=
      edgeSign_invT_of_odd hb i
    split_ifs at hflip ⊢ <;> omega
  obtain ⟨hs0, _, hs2, _, hs4⟩ := sigmaCharge_chargeOfA_eq_edgeSign haT
  have hk3 : k3 = (if edgeSign a 1 = -1 then 1 else 0) +
      (if edgeSign a 3 = -1 then 1 else 0) + (if edgeSign a 4 = -1 then 1 else 0) := by
    simp only [k3, Finset.card_filter, Finset.sum_insert, Finset.mem_insert,
      Finset.mem_singleton, Finset.sum_singleton, Fin.reduceEq, or_self, not_false_eq_true]
    omega
  have hka : negSignCount a =
      (if edgeSign a 0 = -1 then 1 else 0) + (if edgeSign a 1 = -1 then 1 else 0) +
      (if edgeSign a 2 = -1 then 1 else 0) + (if edgeSign a 3 = -1 then 1 else 0) +
      (if edgeSign a 4 = -1 then 1 else 0) := by
    rw [negSignCount_def, Finset.card_filter, Fin.sum_univ_five]
  have hkb : negSignCount b =
      (if edgeSign b 0 = -1 then 1 else 0) + (if edgeSign b 1 = -1 then 1 else 0) +
      (if edgeSign b 2 = -1 then 1 else 0) + (if edgeSign b 3 = -1 then 1 else 0) +
      (if edgeSign b 4 = -1 then 1 else 0) := by
    rw [negSignCount_def, Finset.card_filter, Fin.sum_univ_five]
  have hprod3 :
      (∏ r ∈ ({0, 2, 4} : Finset (Fin 5)),
          if sigmaCharge (chargeOfA a) r = 1 then thetaS else thetaSInv) =
        (if edgeSign a 4 = 1 then thetaS else thetaSInv) *
          ((if edgeSign a 1 = 1 then thetaS else thetaSInv) *
            (if edgeSign a 3 = 1 then thetaS else thetaSInv)) := by
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      hs0, hs2, hs4]
  rw [hprod3]
  have hb0 := hba 0; have hb1 := hba 1; have hb2 := hba 2; have hb3 := hba 3; have hb4 := hba 4
  simp only [Fin.reduceEq, or_self, true_or, or_true, ↓reduceIte] at hb0 hb1 hb2 hb3 hb4
  rw [hb0, hb1, hb2, hb3, hb4, ← h02] at hkb
  rw [← h02] at hprod hka
  rcases edgeSign_eq_one_or_neg_one a 0 with h0 | h0 <;>
  rcases edgeSign_eq_one_or_neg_one a 1 with h1 | h1 <;>
  rcases edgeSign_eq_one_or_neg_one a 3 with h3 | h3 <;>
  rcases edgeSign_eq_one_or_neg_one a 4 with h4 | h4 <;>
  simp only [h0, h1, h3, h4, neg_neg, Int.reduceEq, ↓reduceIte,
    Nat.reduceAdd] at hprod hk3 hka hkb ⊢ <;>
  norm_num at hprod <;>
  exact ⟨by omega, by omega, by omega, by rw [hk3]; split_ifs <;> first | contradiction | ring⟩

/-- Relationship between $k(b)$ and $k(Tb)$ when $b \in \mathcal{A}$ has odd $b_4$. -/
theorem negSignCount_invT_of_odd {b : Fin 5 → ℤ} (ha : ∑ i : Fin 5, b i = 1) (hb : Odd (b 4)) :
    (edgeSign (invT b) 0 = 1 → negSignCount b = negSignCount (invT b) + 2) ∧
      (edgeSign (invT b) 0 = -1 → negSignCount (invT b) = negSignCount b + 2) := by
  obtain ⟨_, hka, hkb, _⟩ := odd_sign_trichotomy ha hb
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩ <;> simp only [h1] at hka hkb <;>
    norm_num at hka hkb <;> omega

/-- Shift of the five-core BG-rank $\beta(c(b)) = \beta(c(Tb)) + \sigma_1(c(Tb))$ for odd $b_4$. -/
theorem betaCharge_chargeOfA_sub_invT_of_odd {b : Fin 5 → ℤ} (ha : ∑ i : Fin 5, b i = 1)
    (hb : Odd (b 4)) :
    betaCharge (chargeOfA b) =
      betaCharge (chargeOfA (invT b)) + sigmaCharge (chargeOfA (invT b)) 1 := by
  have haT : ∑ i : Fin 5, invT b i = 1 := (sum_invT b).trans ha
  rw [betaCharge_chargeOfA ha, betaCharge_chargeOfA haT,
    (sigmaCharge_chargeOfA_eq_edgeSign haT).2.1, ← edgeSign_invT_zero_eq_two_of_odd ha hb]
  obtain ⟨hk3, hka, hkb, _⟩ := odd_sign_trichotomy ha hb
  rcases edgeSign_eq_one_or_neg_one (invT b) 0 with h0 | h0 <;>
    rcases hk3 with h3 | h3 <;>
    simp only [h0, h3] at hka hkb ⊢ <;>
    norm_num at hka hkb <;> omega

private lemma invertU_thetaKernel (ℓ t : ℕ) :
    invertU (thetaKernel ℓ t) =
      (PowerSeries.C (LaurentPolynomial.T (-1)) * thetaS ^ 2 -
        PowerSeries.X ^ (2 * t + 1) * thetaSInv ^ 2) * eulerDInvUQ ^ ℓ := by
  rw [thetaKernel_def, map_mul, map_sub, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    invertU_X, eulerDInvUQ_def, invertU_liftZToUQ, ← eulerDInvUQ_def, thetaSInv_def,
    invertU_invertU, invertU_C_T]

/-- Odd-shift factorization (Equation `eq:odd-factor`, for arbitrary Euler multiplicity $\ell$):
when $b \in \mathcal{A}$ satisfies $b_4 = 2t + 1$,
$(\Theta_b - q^{2t+1} \Theta_{Tb}) / D(q)^\ell =
u^{\beta(c(Tb))} \bigl(\prod_{r \in \{0, 2, 4\}} S_{\sigma_r(c(Tb))}\bigr)
\mathcal{F}_{\ell, t}(u^{\sigma_1(c(Tb))}, q)$. -/
theorem thetaOfA_sub_X_pow_mul_invT_of_odd {b : Fin 5 → ℤ} (ha : ∑ i : Fin 5, b i = 1)
    {t : ℕ} (hb : b 4 = 2 * (t : ℤ) + 1) (ℓ : ℕ) :
    (thetaOfA b - PowerSeries.X ^ (2 * t + 1) * thetaOfA (invT b)) * eulerDInvUQ ^ ℓ =
      PowerSeries.C (LaurentPolynomial.T (betaCharge (chargeOfA (invT b)))) *
        (∏ r ∈ ({0, 2, 4} : Finset (Fin 5)),
          if sigmaCharge (chargeOfA (invT b)) r = 1 then thetaS else thetaSInv) *
        (if sigmaCharge (chargeOfA (invT b)) 1 = 1 then thetaKernel ℓ t
          else invertU (thetaKernel ℓ t)) := by
  have hodd : Odd (b 4) := ⟨(t : ℤ), hb⟩
  have haT : ∑ i : Fin 5, invT b i = 1 := (sum_invT b).trans ha
  have hsig1 : sigmaCharge (chargeOfA (invT b)) 1 = edgeSign (invT b) 0 := by
    rw [(sigmaCharge_chargeOfA_eq_edgeSign haT).2.1, ← edgeSign_invT_zero_eq_two_of_odd ha hodd]
  have hT : (PowerSeries.C (LaurentPolynomial.T 1) : SeriesUQ) *
      PowerSeries.C (LaurentPolynomial.T (-1)) = 1 := by
    rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one]
  obtain ⟨hk3, hka, hkb, hprod⟩ := odd_sign_trichotomy ha hodd
  rw [betaCharge_chargeOfA haT, hprod, hsig1, thetaOfA_def, thetaOfA_def]
  rcases edgeSign_eq_one_or_neg_one (invT b) 0 with h0 | h0 <;>
    rcases hk3 with h3 | h3
  · simp only [h0, h3, ↓reduceIte, show (1 : ℤ) ≠ -1 by decide,
      add_zero, zero_add] at hka hkb ⊢
    rw [hka, hkb, thetaK_def, thetaK_def, thetaU_def, thetaU_def, thetaKernel_def]
    simp only [show ((0 : ℕ) : ℤ) / 2 - 1 = -1 by decide,
      show ((2 : ℕ) : ℤ) / 2 - 1 = 0 by decide, LaurentPolynomial.T_zero, map_one, one_mul]
    linear_combination -hT * thetaS ^ 3 * thetaSInv ^ 2 * eulerDInvUQ ^ ℓ
  · simp only [h0, h3, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (1 : ℤ) ≠ -1 by decide,
      add_zero] at hka hkb ⊢
    rw [hka, hkb, thetaK_def, thetaK_def, thetaU_def, thetaU_def, thetaKernel_def]
    simp only [show ((2 : ℕ) : ℤ) / 2 - 1 = 0 by decide,
      show ((4 : ℕ) : ℤ) / 2 - 1 = 1 by decide, LaurentPolynomial.T_zero, map_one, one_mul,
      show 5 - 4 = 1 by rfl, show 5 - 2 = 3 by rfl, pow_one]
    ring
  · simp only [h0, h3, ↓reduceIte, show (-1 : ℤ) ≠ 1 by decide, add_zero, zero_add] at hka hkb ⊢
    rw [hka, hkb, thetaK_def, thetaK_def, thetaU_def, thetaU_def, invertU_thetaKernel]
    simp only [show ((0 : ℕ) : ℤ) / 2 - 1 = -1 by decide,
      show ((2 : ℕ) : ℤ) / 2 - 1 = 0 by decide, LaurentPolynomial.T_zero, map_one, one_mul]
    ring
  · simp only [h0, h3, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide,
      add_zero] at hka hkb ⊢
    rw [hka, hkb, thetaK_def, thetaK_def, thetaU_def, thetaU_def, invertU_thetaKernel]
    simp only [show ((2 : ℕ) : ℤ) / 2 - 1 = 0 by decide,
      show ((4 : ℕ) : ℤ) / 2 - 1 = 1 by decide, LaurentPolynomial.T_zero, map_one, one_mul,
      show 5 - 4 = 1 by rfl, show 5 - 2 = 3 by rfl, pow_one]
    linear_combination -hT * thetaS ^ 3 * thetaSInv ^ 2 * eulerDInvUQ ^ ℓ

/-! ### Bare quotient $\Xi$, divisibility by $[5]_z$, and pairing (`eq:Xi`–`eq:positive-lattice`) -/

/-- The bare quotient series
$\Xi(u, z, q) = \sum_{a \in \mathcal{A}} q^{Q(a)} \Theta_a(u, q) z^{L(\rho a)} g_{a_4}(z)$
(Equation `eq:Xi`). -/
noncomputable def bareQuotientSeries : SeriesUZQ :=
  latticeSeries fun a ↦
    liftUQToUZQ (thetaOfA a.1) *
      liftLaurentZToUZQ (LaurentPolynomial.T (linL (rotRho a.1)) * signedGeomZ5 (a.1 4))

/-- Definitional formula for `bareQuotientSeries`. -/
lemma bareQuotientSeries_def :
    bareQuotientSeries =
      latticeSeries fun a ↦
        liftUQToUZQ (thetaOfA a.1) *
          liftLaurentZToUZQ (LaurentPolynomial.T (linL (rotRho a.1)) * signedGeomZ5 (a.1 4)) :=
  by rfl

private def rotRhoAInv : LatticeA ≃ LatticeA where
  toFun a := ⟨![a.1 1, a.1 2, a.1 3, a.1 4, a.1 0], by
    have h := a.2; rw [Fin.sum_univ_five] at h ⊢; simp; linarith⟩
  invFun a := ⟨rotRho a.1, (sum_rotRho a.1).trans a.2⟩
  left_inv a := Subtype.ext (by ext i; fin_cases i <;> simp)
  right_inv a := Subtype.ext (by ext i; fin_cases i <;> simp)

private lemma rotRho_rotRhoAInv (a : LatticeA) : rotRho (rotRhoAInv a).1 = a.1 := by
  ext i; fin_cases i <;> simp [rotRhoAInv]

/-- Formal divisibility by $[5]_z$ before clearing Euler factors: $[5]_z \Xi = \Omega$
(Equation `eq:signed-divisibility`). -/
theorem fiveCyclotomic_mul_bareQuotientSeries :
    liftLaurentZToUZQ fiveCyclotomic * bareQuotientSeries = tenCoreSeries := by
  rw [← latticeOmega_eq_tenCoreSeries]
  refine mul_left_cancel_liftLaurentZToUZQ one_sub_T_one_ne_zero ?_
  rw [← mul_assoc, ← map_mul, fiveCyclotomic_mul_one_sub_T, bareQuotientSeries_def,
    mul_latticeSeries]
  have hstep :
      (latticeSeries fun a ↦
        liftLaurentZToUZQ (1 - LaurentPolynomial.T 5) *
          (liftUQToUZQ (thetaOfA a.1) *
            liftLaurentZToUZQ (LaurentPolynomial.T (linL (rotRho a.1)) * signedGeomZ5 (a.1 4)))) =
      latticeSeries (fun a ↦
        liftUQToUZQ (thetaOfA a.1) * liftLaurentZToUZQ (LaurentPolynomial.T (linL (rotRho a.1)))) -
      latticeSeries (fun a ↦
        liftUQToUZQ (thetaOfA a.1) *
          liftLaurentZToUZQ (LaurentPolynomial.T 1 * LaurentPolynomial.T (linL a.1))) := by
    rw [← latticeSeries_sub]
    refine latticeSeries_congr fun a ↦ ?_
    have hpoly :
        (1 - LaurentPolynomial.T 5) *
            (LaurentPolynomial.T (linL (rotRho a.1)) * signedGeomZ5 (a.1 4)) =
          LaurentPolynomial.T (linL (rotRho a.1)) -
            LaurentPolynomial.T 1 * LaurentPolynomial.T (linL a.1) := by
      have hlin : linL (rotRho a.1) + 5 * a.1 4 = 1 + linL a.1 := by
        have := linL_rotRho a.2; linarith
      calc (1 - LaurentPolynomial.T 5) *
              (LaurentPolynomial.T (linL (rotRho a.1)) * signedGeomZ5 (a.1 4))
          = LaurentPolynomial.T (linL (rotRho a.1)) *
              ((1 - LaurentPolynomial.T 5) * signedGeomZ5 (a.1 4)) := by ring
        _ = LaurentPolynomial.T (linL (rotRho a.1)) *
              (1 - LaurentPolynomial.T (5 * a.1 4)) := by rw [one_sub_T5_mul_signedGeomZ5]
        _ = LaurentPolynomial.T (linL (rotRho a.1)) -
              LaurentPolynomial.T (linL (rotRho a.1) + 5 * a.1 4) := by
              rw [mul_sub, mul_one, ← LaurentPolynomial.T_add]
        _ = LaurentPolynomial.T (linL (rotRho a.1)) -
              LaurentPolynomial.T 1 * LaurentPolynomial.T (linL a.1) := by
              rw [hlin, LaurentPolynomial.T_add]
    calc liftLaurentZToUZQ (1 - LaurentPolynomial.T 5) *
            (liftUQToUZQ (thetaOfA a.1) *
              liftLaurentZToUZQ
                (LaurentPolynomial.T (linL (rotRho a.1)) * signedGeomZ5 (a.1 4)))
        = liftUQToUZQ (thetaOfA a.1) *
            (liftLaurentZToUZQ (1 - LaurentPolynomial.T 5) *
              liftLaurentZToUZQ
                (LaurentPolynomial.T (linL (rotRho a.1)) * signedGeomZ5 (a.1 4))) := by ring
      _ = liftUQToUZQ (thetaOfA a.1) *
            liftLaurentZToUZQ ((1 - LaurentPolynomial.T 5) *
              (LaurentPolynomial.T (linL (rotRho a.1)) * signedGeomZ5 (a.1 4))) := by
            rw [← liftLaurentZToUZQ.map_mul]
      _ = liftUQToUZQ (thetaOfA a.1) *
            liftLaurentZToUZQ (LaurentPolynomial.T (linL (rotRho a.1))) -
          liftUQToUZQ (thetaOfA a.1) *
            liftLaurentZToUZQ (LaurentPolynomial.T 1 * LaurentPolynomial.T (linL a.1)) := by
            rw [hpoly, map_sub, mul_sub]
  have hfirst :
      (latticeSeries fun a ↦
        liftUQToUZQ (thetaOfA a.1) * liftLaurentZToUZQ (LaurentPolynomial.T (linL (rotRho a.1)))) =
      latticeOmega := by
    rw [latticeOmega_def,
      ← latticeSeries_reindex rotRhoAInv
        (fun a ↦ by rw [← quadQ_rotRho (rotRhoAInv a).1, rotRho_rotRhoAInv])]
    refine latticeSeries_congr fun a ↦ ?_
    rw [← thetaOfA_rotRho (rotRhoAInv a).1, rotRho_rotRhoAInv]
  have hsecond :
      (latticeSeries fun a ↦
        liftUQToUZQ (thetaOfA a.1) *
          liftLaurentZToUZQ (LaurentPolynomial.T 1 * LaurentPolynomial.T (linL a.1))) =
      liftLaurentZToUZQ (LaurentPolynomial.T 1) * latticeOmega := by
    rw [latticeOmega_def, mul_latticeSeries]
    exact latticeSeries_congr fun a ↦ by rw [liftLaurentZToUZQ.map_mul]; ring
  rw [hstep, hfirst, hsecond, map_sub, map_one, sub_mul, one_mul]

/-- The paired theta difference $\Theta_b - q^{b_4} \Theta_{Tb}$ for $b_4 > 0$ (and $0$ otherwise).
-/
noncomputable def pairedDiff (b : LatticeA) : SeriesUQ :=
  if 0 < b.1 4 then
    thetaOfA b.1 - PowerSeries.X ^ (b.1 4).toNat * thetaOfA (invT b.1)
  else 0

/-- Definitional formula for `pairedDiff`. -/
lemma pairedDiff_def (b : LatticeA) :
    pairedDiff b =
      if 0 < b.1 4 then
        thetaOfA b.1 - PowerSeries.X ^ (b.1 4).toNat * thetaOfA (invT b.1)
      else 0 := by rfl

lemma pairedDiff_of_pos {b : LatticeA} (hb : 0 < b.1 4) :
    pairedDiff b = thetaOfA b.1 - PowerSeries.X ^ (b.1 4).toNat * thetaOfA (invT b.1) := by
  simp [pairedDiff_def, hb]

lemma pairedDiff_of_nonpos {b : LatticeA} (hb : b.1 4 ≤ 0) : pairedDiff b = 0 := by
  simp [pairedDiff_def, not_lt.mpr hb]

/-- The two-factor paired kernel $\mathcal{B}_b = (\Theta_b - q^{b_4} \Theta_{Tb}) / D(q)^2$
for $b_4 > 0$, and $0$ otherwise (Equation `eq:paired-kernel`). -/
noncomputable def pairedKernel (b : LatticeA) : SeriesUQ :=
  pairedDiff b * eulerDInvUQ ^ 2

/-- Definitional formula for `pairedKernel`. -/
lemma pairedKernel_def (b : LatticeA) : pairedKernel b = pairedDiff b * eulerDInvUQ ^ 2 := by rfl

lemma pairedKernel_of_pos {b : LatticeA} (hb : 0 < b.1 4) :
    pairedKernel b =
      (thetaOfA b.1 - PowerSeries.X ^ (b.1 4).toNat * thetaOfA (invT b.1)) * eulerDInvUQ ^ 2 := by
  rw [pairedKernel_def, pairedDiff_of_pos hb]

/-- Paired lattice expansion of the bare quotient $\Xi(u, z, q)$ before dividing by Euler factors:
$\Xi = \sum_{b \in \mathcal{A}, \, b_4 > 0} q^{Q(b)} z^{L(\rho b)} [b_4]_{z^5}
(\Theta_b - q^{b_4} \Theta_{Tb})$. -/
theorem bareQuotientSeries_eq_paired :
    bareQuotientSeries =
      latticeSeries fun b ↦
        if 0 < b.1 4 then
          liftUQToUZQ (pairedDiff b) *
            liftLaurentZToUZQ (LaurentPolynomial.T (linL (rotRho b.1)) * geomZ5 (b.1 4).toNat)
        else 0 := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [bareQuotientSeries_def, coeff_latticeSeries, coeff_latticeSeries]
  let B := latticeABox n
  let posF : LatticeA → SeriesUZQ := fun b ↦
    liftUQToUZQ (thetaOfA b.1) *
      liftLaurentZToUZQ (LaurentPolynomial.T (linL (rotRho b.1)) * geomZ5 (b.1 4).toNat)
  let negF : LatticeA → SeriesUZQ := fun b ↦
    liftUQToUZQ (PowerSeries.X ^ (b.1 4).toNat * thetaOfA (invT b.1)) *
      liftLaurentZToUZQ (LaurentPolynomial.T (linL (rotRho b.1)) * geomZ5 (b.1 4).toNat)
  let bareF : LatticeA → SeriesUZQ := fun a ↦
    liftUQToUZQ (thetaOfA a.1) *
      liftLaurentZToUZQ (LaurentPolynomial.T (linL (rotRho a.1)) * signedGeomZ5 (a.1 4))
  have hsplit :
      (∑ a ∈ B, (PowerSeries.X ^ (quadQ a.1).toNat * bareF a).coeff n) =
        (∑ b ∈ B.filter (fun a ↦ 0 < a.1 4),
            (PowerSeries.X ^ (quadQ b.1).toNat * bareF b).coeff n) +
          ∑ a ∈ B.filter (fun a ↦ a.1 4 < 0),
            (PowerSeries.X ^ (quadQ a.1).toNat * bareF a).coeff n := by
    rw [← Finset.sum_filter_add_sum_filter_not B (fun a ↦ 0 < a.1 4)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (B.filter (fun a ↦ ¬ 0 < a.1 4))
      (fun a ↦ a.1 4 < 0)]
    have hzero :
        ∑ a ∈ (B.filter (fun a ↦ ¬ 0 < a.1 4)).filter (fun a ↦ ¬ a.1 4 < 0),
          (PowerSeries.X ^ (quadQ a.1).toNat * bareF a).coeff n = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      rw [Finset.mem_filter, Finset.mem_filter] at ha
      have ha4 : a.1 4 = 0 := by omega
      simp [bareF, ha4, signedGeomZ5_zero]
    rw [hzero, add_zero, Finset.filter_filter]
    congr 1; ext a; simp only [Finset.mem_filter]; constructor
    · rintro ⟨haB, _, hlt⟩; exact ⟨haB, hlt⟩
    · rintro ⟨haB, hlt⟩; exact ⟨haB, by omega, hlt⟩
  have hpos_eq :
      ∑ b ∈ B.filter (fun a ↦ 0 < a.1 4),
          (PowerSeries.X ^ (quadQ b.1).toNat * bareF b).coeff n =
        ∑ b ∈ B.filter (fun a ↦ 0 < a.1 4),
          (PowerSeries.X ^ (quadQ b.1).toNat * posF b).coeff n := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb4 : 0 < b.1 4 := (Finset.mem_filter.mp hb).2
    have hsg : signedGeomZ5 (b.1 4) = geomZ5 (b.1 4).toNat := by
      have hcast : ((b.1 4).toNat : ℤ) = b.1 4 := Int.toNat_of_nonneg (le_of_lt hb4)
      conv_lhs => rw [← hcast]
      exact signedGeomZ5_of_nonneg
    simp only [bareF, posF, hsg]
  have hneg_eq :
      ∑ a ∈ B.filter (fun a ↦ a.1 4 < 0),
          (PowerSeries.X ^ (quadQ a.1).toNat * bareF a).coeff n =
        ∑ b ∈ B.filter (fun a ↦ 0 < a.1 4),
          -(PowerSeries.X ^ (quadQ b.1).toNat * negF b).coeff n := by
    have hbij :
        ∑ a ∈ B.filter (fun a ↦ a.1 4 < 0),
            (PowerSeries.X ^ (quadQ a.1).toNat * bareF a).coeff n =
          ∑ b ∈ (B.filter (fun a ↦ 0 < a.1 4)).filter (fun b ↦ quadQ (invT b.1) ≤ (n : ℤ)),
            -(PowerSeries.X ^ (quadQ b.1).toNat * negF b).coeff n := by
      refine Finset.sum_bij (fun a _ ↦ invTA a)
        (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ invTA.injective h) (fun b hb ↦ ?_) (fun a ha ↦ ?_)
      · rw [Finset.mem_filter, mem_latticeABox_iff] at ha
        rw [Finset.mem_filter, Finset.mem_filter, mem_latticeABox_iff]
        have hQ : quadQ (invT a.1) = quadQ a.1 + a.1 4 := quadQ_invT a.2
        exact ⟨⟨by simp [hQ]; omega, by simp; omega⟩, by simp [invT_invT, ha.1]⟩
      · rw [Finset.mem_filter, Finset.mem_filter, mem_latticeABox_iff] at hb
        refine ⟨invTA b, Finset.mem_filter.mpr
          ⟨mem_latticeABox_iff.mpr (by simpa using hb.2), by simp; omega⟩, invTA_invTA b⟩
      · rw [Finset.mem_filter] at ha
        set b : LatticeA := invTA a
        have hb4 : 0 < b.1 4 := by simp [b]; omega
        set s : ℕ := (b.1 4).toNat
        have hs_pos : 0 < s := by omega
        have hs_cast : (s : ℤ) = b.1 4 := Int.toNat_of_nonneg (le_of_lt hb4)
        have ha4 : a.1 4 = -(s : ℤ) := by
          simp only [b, invTA_apply_val, invT_four] at hs_cast; omega
        have ha_eq : a.1 = invT b.1 := by simp [b, invT_invT]
        have hQ : (quadQ a.1).toNat = (quadQ b.1).toNat + s := by
          have hQb := one_le_quadQ b
          have hQa := quadQ_invT b.2
          rw [← ha_eq] at hQa; omega
        have hL : linL (rotRho a.1) = linL (rotRho b.1) + 5 * (s : ℤ) := by
          rw [ha_eq, linL_rotRho_invT, hs_cast]
        have hpoly : LaurentPolynomial.T (linL (rotRho a.1)) * signedGeomZ5 (a.1 4) =
            -(LaurentPolynomial.T (linL (rotRho b.1)) * geomZ5 s) := by
          rw [hL, ha4, signedGeomZ5_neg_nat hs_pos, LaurentPolynomial.T_add]
          have hT : (LaurentPolynomial.T (5 * (s : ℤ)) : LaurentPolynomial ℤ) *
              LaurentPolynomial.T (-5 * (s : ℤ)) = 1 := by
            rw [← LaurentPolynomial.T_add, show 5 * (s : ℤ) + -5 * (s : ℤ) = 0 by ring,
              LaurentPolynomial.T_zero]
          calc LaurentPolynomial.T (linL (rotRho b.1)) * LaurentPolynomial.T (5 * (s : ℤ)) *
                (-LaurentPolynomial.T (-5 * (s : ℤ)) * geomZ5 s)
              = -(LaurentPolynomial.T (linL (rotRho b.1)) *
                  (LaurentPolynomial.T (5 * (s : ℤ)) * LaurentPolynomial.T (-5 * (s : ℤ))) *
                  geomZ5 s) := by ring
            _ = -(LaurentPolynomial.T (linL (rotRho b.1)) * geomZ5 s) := by rw [hT, mul_one]
        rw [← map_neg]
        congr 1
        dsimp only [bareF, negF]
        have hXs : liftUQToUZQ (PowerSeries.X ^ s * thetaOfA (invT b.1)) =
            PowerSeries.X ^ s * liftUQToUZQ (thetaOfA (invT b.1)) := by
          rw [liftUQToUZQ.map_mul, liftUQToUZQ.map_pow, liftUQToUZQ_X]
        change PowerSeries.X ^ (quadQ a.1).toNat *
            (liftUQToUZQ (thetaOfA a.1) *
              liftLaurentZToUZQ
                (LaurentPolynomial.T (linL (rotRho a.1)) * signedGeomZ5 (a.1 4))) =
          -(PowerSeries.X ^ (quadQ b.1).toNat *
            (liftUQToUZQ (PowerSeries.X ^ s * thetaOfA (invT b.1)) *
              liftLaurentZToUZQ (LaurentPolynomial.T (linL (rotRho b.1)) * geomZ5 s)))
        rw [hQ, hpoly, liftLaurentZToUZQ.map_neg, ha_eq, hXs, pow_add]
        ring
    rw [hbij]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun b hb hnot ↦ ?_
    have hgt : ¬ quadQ (invT b.1) ≤ (n : ℤ) := fun hle ↦ hnot (Finset.mem_filter.mpr ⟨hb, hle⟩)
    rw [Finset.mem_filter] at hb
    have hQb := one_le_quadQ b
    have hQa := quadQ_invT b.2
    have hdeg : n < (quadQ b.1).toNat + (b.1 4).toNat := by omega
    rw [show PowerSeries.X ^ (quadQ b.1).toNat * negF b =
        PowerSeries.X ^ ((quadQ b.1).toNat + (b.1 4).toNat) *
          (liftUQToUZQ (thetaOfA (invT b.1)) *
            liftLaurentZToUZQ (LaurentPolynomial.T (linL (rotRho b.1)) * geomZ5 (b.1 4).toNat)) by
      simp only [negF, map_mul, map_pow, liftUQToUZQ_X, pow_add]; ring]
    rw [PowerSeries.coeff_X_pow_mul']
    simp [show ¬ (quadQ b.1).toNat + (b.1 4).toNat ≤ n by omega]
  rw [hsplit, hpos_eq, hneg_eq, ← Finset.sum_add_distrib]
  have hrhs :
      (∑ b ∈ B, (PowerSeries.X ^ (quadQ b.1).toNat *
          if 0 < b.1 4 then
            liftUQToUZQ (pairedDiff b) *
              liftLaurentZToUZQ (LaurentPolynomial.T (linL (rotRho b.1)) * geomZ5 (b.1 4).toNat)
          else 0).coeff n) =
        ∑ b ∈ B.filter (fun a ↦ 0 < a.1 4),
          (PowerSeries.X ^ (quadQ b.1).toNat *
            (liftUQToUZQ (pairedDiff b) *
              liftLaurentZToUZQ
                (LaurentPolynomial.T (linL (rotRho b.1)) * geomZ5 (b.1 4).toNat))).coeff n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp
  rw [hrhs]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb4 : 0 < b.1 4 := (Finset.mem_filter.mp hb).2
  rw [← sub_eq_add_neg, ← map_sub]
  congr 1
  simp only [posF, negF, pairedDiff_of_pos hb4, map_sub, sub_mul, mul_sub]

/-- The eight-factor series $\mathcal{G}(u, z, q) = \Xi(u, z, q) / D(q)^2$
(Equations `eq:strong`, `eq:positive-lattice`). -/
noncomputable def eightFactorSeries : SeriesUZQ :=
  bareQuotientSeries * eulerDInvUZQ ^ 2

/-- Definitional formula for `eightFactorSeries`. -/
lemma eightFactorSeries_def : eightFactorSeries = bareQuotientSeries * eulerDInvUZQ ^ 2 := by rfl

/-- The nine-factor series $\mathcal{G}_9(u, z, q) = \Xi(u, z, q) / D(q)$
(Equation `eq:G9-def`). -/
noncomputable def nineFactorSeries : SeriesUZQ :=
  bareQuotientSeries * eulerDInvUZQ

/-- Definitional formula for `nineFactorSeries`. -/
lemma nineFactorSeries_def : nineFactorSeries = bareQuotientSeries * eulerDInvUZQ := by rfl

/-- The quotient generating series $\Psi(u, z, q) / [5]_z = \Xi(u, z, q) / D(q)^{10}$
(Equation `eq:H-generating`). -/
noncomputable def quotientSeries : SeriesUZQ :=
  bareQuotientSeries * eulerDInvUZQ ^ 10

/-- Definitional formula for `quotientSeries`. -/
lemma quotientSeries_def : quotientSeries = bareQuotientSeries * eulerDInvUZQ ^ 10 := by rfl

/-- $[5]_z \mathcal{G} = D(q)^8 \Psi$. -/
theorem fiveCyclotomic_mul_eightFactorSeries :
    liftLaurentZToUZQ fiveCyclotomic * eightFactorSeries = eulerDUZQ ^ 8 * jointSeries := by
  rw [eightFactorSeries_def, ← mul_assoc, fiveCyclotomic_mul_bareQuotientSeries, tenCoreSeries_def]
  calc eulerDUZQ ^ 10 * jointSeries * eulerDInvUZQ ^ 2
      = eulerDUZQ ^ 8 * (eulerDUZQ * eulerDInvUZQ) ^ 2 * jointSeries := by ring
    _ = eulerDUZQ ^ 8 * jointSeries := by rw [eulerDUZQ_mul_eulerDInvUZQ, one_pow, mul_one]

/-- $[5]_z \mathcal{G}_9 = D(q)^9 \Psi$. -/
theorem fiveCyclotomic_mul_nineFactorSeries :
    liftLaurentZToUZQ fiveCyclotomic * nineFactorSeries = eulerDUZQ ^ 9 * jointSeries := by
  rw [nineFactorSeries_def, ← mul_assoc, fiveCyclotomic_mul_bareQuotientSeries, tenCoreSeries_def]
  calc eulerDUZQ ^ 10 * jointSeries * eulerDInvUZQ
      = eulerDUZQ ^ 9 * (eulerDUZQ * eulerDInvUZQ) * jointSeries := by ring
    _ = eulerDUZQ ^ 9 * jointSeries := by rw [eulerDUZQ_mul_eulerDInvUZQ, mul_one]

/-- $[5]_z (\Psi / [5]_z) = \Psi$. -/
theorem fiveCyclotomic_mul_quotientSeries :
    liftLaurentZToUZQ fiveCyclotomic * quotientSeries = jointSeries := by
  rw [quotientSeries_def, ← mul_assoc, fiveCyclotomic_mul_bareQuotientSeries, tenCoreSeries_def]
  calc eulerDUZQ ^ 10 * jointSeries * eulerDInvUZQ ^ 10
      = (eulerDUZQ * eulerDInvUZQ) ^ 10 * jointSeries := by ring
    _ = jointSeries := by rw [eulerDUZQ_mul_eulerDInvUZQ, one_pow, one_mul]

/-- Relation $\Psi / [5]_z = \mathcal{G} / D(q)^8$ (Equation `eq:H-generating`). -/
lemma quotientSeries_eq_eightFactorSeries_mul :
    quotientSeries = eightFactorSeries * eulerDInvUZQ ^ 8 := by
  rw [quotientSeries_def, eightFactorSeries_def]; ring

private lemma isNonnegUQ_prod_three_sigma (a : Fin 5 → ℤ) :
    IsNonnegUQ (∏ r ∈ ({0, 2, 4} : Finset (Fin 5)),
      if sigmaCharge (chargeOfA a) r = 1 then thetaS else thetaSInv) := by
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  have h1 : ∀ r : Fin 5,
      IsNonnegUQ (if sigmaCharge (chargeOfA a) r = 1 then thetaS else thetaSInv) := fun r ↦ by
    split_ifs
    · exact isNonnegUQ_thetaS
    · exact isNonnegUQ_thetaSInv
  exact isNonnegUQ_mul (h1 0) (isNonnegUQ_mul (h1 2) (h1 4))

/-- Nonnegativity of each two-factor paired kernel $\mathcal{B}_b \in \mathbb{N}[u, u^{-1}][[q]]$
for $b \in \mathcal{A}$ with $b_4 > 0$ (Theorem `thm:expansion`). -/
theorem isNonnegUQ_pairedKernel {b : LatticeA} (hb : 0 < b.1 4) :
    IsNonnegUQ (pairedKernel b) := by
  rw [pairedKernel_of_pos hb]
  set s : ℕ := (b.1 4).toNat
  have hs_pos : 0 < s := by omega
  have hs_cast : (s : ℤ) = b.1 4 := Int.toNat_of_nonneg (le_of_lt hb)
  rcases Nat.even_or_odd s with ⟨t, ht⟩ | ⟨t, ht⟩
  · have ht1 : 1 ≤ t := by omega
    have h2t : s = 2 * t := by omega
    rw [h2t, thetaOfA_sub_X_pow_mul_invT_of_even ht1 (by omega) (by omega)]
    exact isNonnegUQ_mul (isNonnegUQ_thetaOfA _)
      (isNonnegUQ_liftZToUQ (isNonnegZ_expand (NeZero.ne 2) (isNonnegZ_eulerProd _)))
  · rw [ht, thetaOfA_sub_X_pow_mul_invT_of_odd b.2 (by omega) 2]
    refine isNonnegUQ_mul
      (isNonnegUQ_mul (isNonnegUQ_C (isNonnegLaurent_T _)) (isNonnegUQ_prod_three_sigma _)) ?_
    split_ifs
    · exact isNonnegUQ_thetaKernel le_rfl t
    · exact isNonnegUQ_invertU (isNonnegUQ_thetaKernel le_rfl t)

/-- **Theorem `thm:expansion`** (Equation `eq:positive-lattice`): positive paired lattice expansion
$\mathcal{G}(u, z, q) = \sum_{b \in \mathcal{A}, \, b_4 > 0} q^{Q(b)} z^{L(\rho b)} [b_4]_{z^5}
\mathcal{B}_b(u, q)$. -/
theorem eightFactorSeries_eq_paired :
    eightFactorSeries =
      latticeSeries fun b ↦
        if 0 < b.1 4 then
          liftUQToUZQ (pairedKernel b) *
            liftLaurentZToUZQ (LaurentPolynomial.T (linL (rotRho b.1)) * geomZ5 (b.1 4).toNat)
        else 0 := by
  rw [eightFactorSeries_def, bareQuotientSeries_eq_paired, mul_comm, mul_latticeSeries]
  refine latticeSeries_congr fun b ↦ ?_
  split_ifs with hb
  · have hD : eulerDInvUZQ ^ 2 = liftUQToUZQ (eulerDInvUQ ^ 2) := by
      rw [eulerDInvUZQ_def, eulerDInvUQ_def, liftZToUZQ_def, RingHom.comp_apply, map_pow]
    rw [pairedKernel_def, liftUQToUZQ.map_mul, hD]; ring
  · simp

/-- **Theorem `thm:strong`** (Eight-factor positivity):
$\mathcal{G}(u, z, q) = D(q)^8 \Psi(u, z, q) / [5]_z \in
\mathbb{N}[u, u^{-1}, z, z^{-1}][[q]]$. -/
theorem isNonnegUZQ_eightFactorSeries : IsNonnegUZQ eightFactorSeries := by
  rw [eightFactorSeries_eq_paired]
  refine isNonnegUZQ_latticeSeries fun b ↦ ?_
  split_ifs with hb
  · exact isNonnegUZQ_mul (isNonnegUZQ_liftUQToUZQ (isNonnegUQ_pairedKernel hb))
      (isNonnegUZQ_liftLaurentZToUZQ
        (isNonnegLaurent_mul (isNonnegLaurent_T _) (isNonnegLaurent_geomZ5 _)))
  · exact isNonnegUZQ_zero

/-- Nonnegativity of the quotient generating series $\Psi(u, z, q) / [5]_z$. -/
theorem isNonnegUZQ_quotientSeries : IsNonnegUZQ quotientSeries := by
  rw [quotientSeries_eq_eightFactorSeries_mul]
  exact isNonnegUZQ_mul isNonnegUZQ_eightFactorSeries
    (isNonnegUZQ_pow isNonnegUZQ_eulerDInvUZQ 8)

/-- The crank quotient polynomial $H_{n, j}(z) = [q^{n+1} u^j](\Psi(u, z, q) / [5]_z)$
(Theorem `thm:main`, Equation `eq:H-generating`). -/
noncomputable def crankQuotient (n : ℕ) (j : ℤ) : LaurentPolynomial ℤ :=
  coeffQU (n + 1) j quotientSeries

/-- Definitional formula for `crankQuotient`. -/
lemma crankQuotient_def (n : ℕ) (j : ℤ) :
    crankQuotient n j = coeffQU (n + 1) j quotientSeries := by rfl

/-- Exact divisibility identity $[5]_z H_{n, j}(z) = K_{n, j}(z)$ (Theorem `thm:main`). -/
theorem fiveCyclotomic_mul_crankQuotient (n : ℕ) (j : ℤ) :
    fiveCyclotomic * crankQuotient n j = crankPoly n j := by
  rw [crankQuotient_def, ← coeffQU_liftLaurentZToUZQ_mul, fiveCyclotomic_mul_quotientSeries,
    coeffQU_jointSeries_succ]

/-- **Theorem `thm:main`** (OPAC--005 with fixed BG-rank):
$H_{n, j}(z) = K_{n, j}(z) / [5]_z \in \mathbb{N}[z, z^{-1}]$ for every $n \in \mathbb{N}$ and
$j \in \mathbb{Z}$. -/
theorem isNonnegLaurent_crankQuotient (n : ℕ) (j : ℤ) :
    IsNonnegLaurent (crankQuotient n j) := by
  rw [crankQuotient_def]
  exact isNonnegUZQ_iff_forall_coeffQU.mp isNonnegUZQ_quotientSeries (n + 1) j

/-- The $q^0$ coefficient of $\Psi(u, z, q) / [5]_z$ vanishes (Equation `eq:H-generating`). -/
theorem coeffQU_zero_quotientSeries (j : ℤ) :
    coeffQU 0 j quotientSeries = 0 := by
  refine mul_left_cancel_fiveCyclotomic ?_
  rw [← coeffQU_liftLaurentZToUZQ_mul, fiveCyclotomic_mul_quotientSeries, coeffQU_jointSeries_zero,
    mul_zero]

/-! ### Exceptional one-factor pairs (`cor:exceptional-pairs`, Section 5.2) -/

/-- The one-factor paired kernel $(\Theta_b - q^{b_4} \Theta_{Tb}) / D(q)$ for $b_4 > 0$,
and $0$ otherwise (Section 5.2). -/
noncomputable def pairedOneFactor (b : LatticeA) : SeriesUQ :=
  pairedDiff b * eulerDInvUQ

/-- Definitional formula for `pairedOneFactor`. -/
lemma pairedOneFactor_def (b : LatticeA) :
    pairedOneFactor b = pairedDiff b * eulerDInvUQ := by rfl

lemma pairedOneFactor_of_pos {b : LatticeA} (hb : 0 < b.1 4) :
    pairedOneFactor b =
      (thetaOfA b.1 - PowerSeries.X ^ (b.1 4).toNat * thetaOfA (invT b.1)) * eulerDInvUQ := by
  rw [pairedOneFactor_def, pairedDiff_of_pos hb]

/-- Paired lattice expansion of the nine-factor series $\mathcal{G}_9 = \Omega / ([5]_z D(q))$
(Section 5.2 and Equation `eq:nine-slot-expansion`). -/
theorem nineFactorSeries_eq_paired :
    nineFactorSeries =
      latticeSeries fun b ↦
        if 0 < b.1 4 then
          liftUQToUZQ (pairedOneFactor b) *
            liftLaurentZToUZQ (LaurentPolynomial.T (linL (rotRho b.1)) * geomZ5 (b.1 4).toNat)
        else 0 := by
  rw [nineFactorSeries_def, bareQuotientSeries_eq_paired, mul_comm, mul_latticeSeries]
  refine latticeSeries_congr fun b ↦ ?_
  split_ifs with hb
  · have hD : eulerDInvUZQ = liftUQToUZQ eulerDInvUQ := by
      rw [eulerDInvUZQ_def, eulerDInvUQ_def, liftZToUZQ_def, RingHom.comp_apply]
    rw [pairedOneFactor_def, liftUQToUZQ.map_mul, hD]; ring
  · simp

private lemma negSignCount_eq_zero_iff_all_odd {a : Fin 5 → ℤ} (ha4 : Odd (a 4)) :
    negSignCount a = 0 ↔ ∀ i : Fin 5, Odd (a i) := by
  have hall : negSignCount a = 0 ↔ ∀ i : Fin 5, edgeSign a i = 1 := by
    rw [negSignCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    refine ⟨fun h i ↦ ?_, fun h i _ hneg ↦ by have := h i; omega⟩
    rcases edgeSign_eq_one_or_neg_one a i with hi | hi
    · exact hi
    · exact False.elim (h (Finset.mem_univ i) hi)
  rw [hall]
  obtain ⟨k4, hk4⟩ := ha4
  constructor
  · intro h i
    have hev : ∀ j : Fin 5, (a j + a (j + 1)) % 2 = 0 := fun j ↦ by
      have hj := h j
      rw [edgeSign_def] at hj
      by_cases he : (a j + a (j + 1)) % 2 = 0
      · exact he
      · simp [he] at hj
    have he4 : (a 4 + a 0) % 2 = 0 := by simpa using hev 4
    have he0 : (a 0 + a 1) % 2 = 0 := by simpa using hev 0
    have he1 : (a 1 + a 2) % 2 = 0 := by simpa using hev 1
    have he2 : (a 2 + a 3) % 2 = 0 := by simpa using hev 2
    fin_cases i
    · exact ⟨(a 0 - 1) / 2, by change a 0 = _; omega⟩
    · exact ⟨(a 1 - 1) / 2, by change a 1 = _; omega⟩
    · exact ⟨(a 2 - 1) / 2, by change a 2 = _; omega⟩
    · exact ⟨(a 3 - 1) / 2, by change a 3 = _; omega⟩
    · exact ⟨k4, hk4⟩
  · intro hodd i
    obtain ⟨k1, hk1⟩ := hodd i
    obtain ⟨k2, hk2⟩ := hodd (i + 1)
    rw [edgeSign_def]
    simp [show (a i + a (i + 1)) % 2 = 0 by omega]

private lemma pair_set_eq_zero_two_of_odd {b : LatticeA} (hb4 : b.1 4 = 1) :
    ({negSignCount b.1, negSignCount (invT b.1)} : Set ℕ) = {0, 2} ↔
      negSignCount b.1 = 0 ∨ negSignCount (invT b.1) = 0 := by
  have hodd : Odd (b.1 4) := ⟨0, by omega⟩
  obtain ⟨hk3, hka, hkb, _⟩ := odd_sign_trichotomy b.2 hodd
  constructor
  · intro hset
    have h0mem : (0 : ℕ) ∈ ({negSignCount b.1, negSignCount (invT b.1)} : Set ℕ) := by
      rw [hset]; simp
    simpa [eq_comm] using h0mem
  · intro h0
    rcases edgeSign_eq_one_or_neg_one (invT b.1) 0 with he0 | he0 <;>
      rcases hk3 with h3 | h3 <;>
      simp only [he0, h3] at hka hkb <;>
      norm_num at hka hkb
    · rw [hka, hkb]; ext x; simp [or_comm]
    · omega
    · rw [hka, hkb]
    · omega

/-- Parity characterization of the exceptional set $\mathcal{E}$
(Corollary `cor:exceptional-pairs`): $b \in \mathcal{E}$ iff $b_4 = 1$ and either all five
coordinates are odd or $b$ has parity pattern $(1, 0, 0, 1, 1)$. -/
theorem mem_exceptionalSet_iff_parity {b : LatticeA} :
    b ∈ exceptionalSet ↔
      b.1 4 = 1 ∧
        ((∀ i : Fin 5, Odd (b.1 i)) ∨
          (Odd (b.1 0) ∧ Even (b.1 1) ∧ Even (b.1 2) ∧ Odd (b.1 3) ∧ Odd (b.1 4))) := by
  rw [mem_exceptionalSet_iff]
  refine and_congr_right fun hb4 ↦ ?_
  rw [pair_set_eq_zero_two_of_odd hb4,
    negSignCount_eq_zero_iff_all_odd (⟨0, by omega⟩ : Odd (b.1 4)),
    negSignCount_eq_zero_iff_all_odd (⟨-1, by simp [hb4]⟩ : Odd (invT b.1 4))]
  refine or_congr_right ?_
  constructor
  · intro hall
    have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; have h3 := hall 3
    simp only [invT_zero, invT_one, invT_two, invT_three, hb4] at h0 h1 h2 h3
    obtain ⟨k1, hk1⟩ := h1; obtain ⟨k2, hk2⟩ := h2
    exact ⟨h0, ⟨k1, by omega⟩, ⟨k2, by omega⟩, h3, ⟨0, by omega⟩⟩
  · rintro ⟨h0, ⟨k1, hk1⟩, ⟨k2, hk2⟩, h3, _⟩ i
    fin_cases i
    · simpa [invT_zero] using h0
    · exact ⟨k1, by simp [invT_one, hb4]; omega⟩
    · exact ⟨k2, by simp [invT_two, hb4]; omega⟩
    · simpa [invT_three] using h3
    · exact ⟨-1, by simp [invT_four, hb4]⟩

/-- For an exceptional vector $b \in \mathcal{A}$ with $b_4 = 1$ and all coordinates odd, the
one-factor paired kernel equals $\mathsf{A}$. -/
theorem pairedOneFactor_eq_kernelA_of_all_odd {b : LatticeA}
    (hb4 : b.1 4 = 1) (hodd : ∀ i : Fin 5, Odd (b.1 i)) :
    pairedOneFactor b = kernelA := by
  have hk0 : negSignCount b.1 = 0 := (negSignCount_eq_zero_iff_all_odd (hodd 4)).mpr hodd
  have hk2 : negSignCount (invT b.1) = 2 := by
    obtain ⟨hk3, hka, hkb, _⟩ := odd_sign_trichotomy b.2 (hodd 4)
    rcases edgeSign_eq_one_or_neg_one (invT b.1) 0 with he0 | he0 <;>
      rcases hk3 with h3 | h3 <;>
      simp only [he0, h3] at hka hkb <;> norm_num at hka hkb <;> omega
  rw [pairedOneFactor_of_pos (by omega), hb4, show (1 : ℤ).toNat = 1 by rfl, pow_one,
    thetaOfA_def, thetaOfA_def, hk0, hk2, kernelA_def]

/-- For an exceptional vector $b \in \mathcal{A}$ with $b_4 = 1$ and parity pattern
$(1, 0, 0, 1, 1)$, the one-factor paired kernel equals $\mathsf{A}'$. -/
theorem pairedOneFactor_eq_kernelA'_of_parity10011 {b : LatticeA}
    (hb4 : b.1 4 = 1)
    (hpar : Odd (b.1 0) ∧ Even (b.1 1) ∧ Even (b.1 2) ∧ Odd (b.1 3) ∧ Odd (b.1 4)) :
    pairedOneFactor b = kernelA' := by
  have hallT : ∀ i : Fin 5, Odd (invT b.1 i) := by
    rcases hpar with ⟨h0, ⟨k1, hk1⟩, ⟨k2, hk2⟩, h3, _⟩
    intro i; fin_cases i
    · simpa [invT_zero] using h0
    · exact ⟨k1, by simp [invT_one, hb4]; omega⟩
    · exact ⟨k2, by simp [invT_two, hb4]; omega⟩
    · simpa [invT_three] using h3
    · exact ⟨-1, by simp [invT_four, hb4]⟩
  have hkT0 : negSignCount (invT b.1) = 0 :=
    (negSignCount_eq_zero_iff_all_odd (hallT 4)).mpr hallT
  have hk2 : negSignCount b.1 = 2 := by
    obtain ⟨hk3, hka, hkb, _⟩ := odd_sign_trichotomy b.2 hpar.2.2.2.2
    rcases edgeSign_eq_one_or_neg_one (invT b.1) 0 with he0 | he0 <;>
      rcases hk3 with h3 | h3 <;>
      simp only [he0, h3] at hka hkb <;> norm_num at hka hkb <;> omega
  rw [pairedOneFactor_of_pos (by omega), hb4, show (1 : ℤ).toNat = 1 by rfl, pow_one,
    thetaOfA_def, thetaOfA_def, hk2, hkT0, kernelA'_def]

/-- **Corollary `cor:exceptional-pairs`**: for every $b \in \mathcal{A}$ with $b_4 > 0$ and
$b \notin \mathcal{E}$, the one-factor paired kernel $(\Theta_b - q^{b_4} \Theta_{Tb}) / D(q)$
lies in $\mathbb{N}[u, u^{-1}][[q]]$. -/
theorem isNonnegUQ_pairedOneFactor_of_not_mem {b : LatticeA}
    (hb : 0 < b.1 4) (hne : b ∉ exceptionalSet) :
    IsNonnegUQ (pairedOneFactor b) := by
  rw [pairedOneFactor_of_pos hb]
  set s : ℕ := (b.1 4).toNat
  have hs_pos : 0 < s := by omega
  have hs_cast : (s : ℤ) = b.1 4 := Int.toNat_of_nonneg (le_of_lt hb)
  rcases Nat.even_or_odd s with ⟨t, ht⟩ | ⟨t, ht⟩
  · have ht1 : 1 ≤ t := by omega
    have h2t : s = 2 * t := by omega
    rw [h2t, ← pow_one eulerDInvUQ, thetaOfA_sub_X_pow_mul_invT_of_even ht1 (by omega) le_rfl]
    exact isNonnegUQ_mul (isNonnegUQ_thetaOfA _)
      (isNonnegUQ_liftZToUQ (isNonnegZ_expand (NeZero.ne 2) (isNonnegZ_eulerProd _)))
  · rcases Nat.eq_zero_or_pos t with rfl | ht1
    · have hb4 : b.1 4 = 1 := by omega
      have hs1 : s = 1 := by omega
      have hodd : Odd (b.1 4) := ⟨0, by omega⟩
      have hnot0 : ¬ (negSignCount b.1 = 0 ∨ negSignCount (invT b.1) = 0) := fun h0 ↦
        hne (mem_exceptionalSet_iff.mpr ⟨hb4, (pair_set_eq_zero_two_of_odd hb4).mpr h0⟩)
      obtain ⟨hk3, hka, hkb, _⟩ := odd_sign_trichotomy b.2 hodd
      rw [hs1, pow_one, thetaOfA_def, thetaOfA_def]
      rcases edgeSign_eq_one_or_neg_one (invT b.1) 0 with he0 | he0 <;>
        rcases hk3 with h3 | h3 <;>
        simp only [he0, h3] at hka hkb <;> norm_num at hka hkb
      · exact False.elim (hnot0 (Or.inr hka))
      · rw [hka, hkb, ← kernelC_def]; exact isNonnegUQ_kernelC
      · exact False.elim (hnot0 (Or.inl hkb))
      · rw [hka, hkb, ← kernelB_def]; exact isNonnegUQ_kernelB
    · rw [ht, ← pow_one eulerDInvUQ, thetaOfA_sub_X_pow_mul_invT_of_odd b.2 (by omega) 1]
      have hker : IsNonnegUQ (thetaKernel 1 t) :=
        (isNonnegUQ_thetaKernel_iff 1 t).mpr (Or.inr ⟨rfl, ht1⟩)
      refine isNonnegUQ_mul
        (isNonnegUQ_mul (isNonnegUQ_C (isNonnegLaurent_T _)) (isNonnegUQ_prod_three_sigma _)) ?_
      split_ifs
      · exact hker
      · exact isNonnegUQ_invertU hker

/-! ### Explicit exceptional example $b = (1, -1, -1, 1, 1)$ (Section 5.2) -/

/-- Explicit exceptional lattice vector $b = (1, -1, -1, 1, 1) \in \mathcal{A}$ from Section 5.2.
-/
def exceptionalExample : LatticeA :=
  ⟨![1, -1, -1, 1, 1], by decide⟩

/-- Definitional formula for `exceptionalExample`. -/
lemma exceptionalExample_def : exceptionalExample = ⟨![1, -1, -1, 1, 1], by decide⟩ := by rfl

/-- The explicit witness $b = (1, -1, -1, 1, 1)$ satisfies $Q(b) = 4$, $k(b) = 0$, $k(Tb) = 2$,
$b \in \mathcal{E}$, and has one-factor paired kernel $\mathsf{A}$. -/
theorem exceptionalExample_props :
    quadQ exceptionalExample.1 = 4 ∧
      negSignCount exceptionalExample.1 = 0 ∧
      negSignCount (invT exceptionalExample.1) = 2 ∧
      exceptionalExample ∈ exceptionalSet ∧
      pairedOneFactor exceptionalExample = kernelA := by
  have hQ : quadQ exceptionalExample.1 = 4 := by
    rw [exceptionalExample_def, quadQ_eq_sum]; decide
  have hallOdd : ∀ i : Fin 5, Odd (exceptionalExample.1 i) := fun i ↦ by
    rw [exceptionalExample_def]; fin_cases i <;> decide
  have hk0 : negSignCount exceptionalExample.1 = 0 :=
    (negSignCount_eq_zero_iff_all_odd (hallOdd 4)).mpr hallOdd
  have hk2 : negSignCount (invT exceptionalExample.1) = 2 := by
    obtain ⟨hk3, hka, hkb, _⟩ := odd_sign_trichotomy exceptionalExample.2 (hallOdd 4)
    rcases edgeSign_eq_one_or_neg_one (invT exceptionalExample.1) 0 with he0 | he0 <;>
      rcases hk3 with h3 | h3 <;>
      simp only [he0, h3] at hka hkb <;> norm_num at hka hkb <;> omega
  have hmem : exceptionalExample ∈ exceptionalSet := by
    rw [mem_exceptionalSet_iff, hk0, hk2]
    exact ⟨rfl, rfl⟩
  have hker : pairedOneFactor exceptionalExample = kernelA :=
    pairedOneFactor_eq_kernelA_of_all_odd rfl hallOdd
  exact ⟨hQ, hk0, hk2, hmem, hker⟩

private lemma ps_coeff_mul_zero {R : Type*} [Semiring R] (F G : PowerSeries R) :
    (F * G).coeff 0 = F.coeff 0 * G.coeff 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]

private lemma ps_coeff_mul_one {R : Type*} [Semiring R] (F G : PowerSeries R) :
    (F * G).coeff 1 = F.coeff 0 * G.coeff 1 + F.coeff 1 * G.coeff 0 := by
  rw [PowerSeries.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
    Finset.sum_pair (by decide)]

private lemma ps_coeff_mul_two {R : Type*} [Semiring R] (F G : PowerSeries R) :
    (F * G).coeff 2 =
      F.coeff 0 * G.coeff 2 + F.coeff 1 * G.coeff 1 + F.coeff 2 * G.coeff 0 := by
  rw [PowerSeries.coeff_mul, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]

private lemma coeff_thetaS_zero : thetaS.coeff 0 = 1 := by
  refine LaurentPolynomial.ext fun j ↦ ?_
  rw [coeff_coeff_thetaS, LaurentPolynomial.coeff_one]
  by_cases hj : j = 0
  · subst hj; simp
  · have hne : j * (2 * j - 1) ≠ (0 : ℤ) := fun h ↦ by
      rcases mul_eq_zero.mp h with h1 | h2 <;> omega
    simp [hj, hne]

private lemma coeff_thetaS_one : thetaS.coeff 1 = LaurentPolynomial.T 1 := by
  refine LaurentPolynomial.ext fun j ↦ ?_
  rw [coeff_coeff_thetaS, LaurentPolynomial.T_apply]
  by_cases hj : j = 1
  · subst hj; simp
  · have hne : j * (2 * j - 1) ≠ (1 : ℤ) := by
      rcases le_or_gt j 0 with h1 | h1
      · rcases le_or_gt j (-1) with h2 | h2 <;> nlinarith
      · have hj2 : 2 ≤ j := by omega
        nlinarith
    simp [show (1 : ℤ) ≠ j from fun h ↦ hj h.symm, hne]

private lemma coeff_thetaS_two : thetaS.coeff 2 = 0 := by
  refine LaurentPolynomial.ext fun j ↦ ?_
  rw [coeff_coeff_thetaS]
  have hne : j * (2 * j - 1) ≠ (2 : ℤ) := by
    rcases le_or_gt j 0 with h1 | h1
    · rcases le_or_gt j (-1) with h2 | h2 <;> nlinarith
    · rcases le_or_gt j 1 with h2 | h2 <;> nlinarith
  simp [hne]

private lemma coeff_eulerDInvUQ_low :
    eulerDInvUQ.coeff 0 = 1 ∧ eulerDInvUQ.coeff 1 = 0 ∧ eulerDInvUQ.coeff 2 = 1 := by
  have he0 : eulerDInv.coeff 0 = 1 := by
    rw [eulerDInv_def]; change (PowerSeries.expand 2 (NeZero.ne 2) eulerEInv).coeff (2 * 0) = 1
    rw [PowerSeries.coeff_expand_mul, eulerEInv_def, Nat.Partition.coeff_partitionSeries]; simp
  have he1 : eulerDInv.coeff 1 = 0 := by
    rw [eulerDInv_def]
    exact PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by decide)
  have he2 : eulerDInv.coeff 2 = 1 := by
    rw [eulerDInv_def]; change (PowerSeries.expand 2 (NeZero.ne 2) eulerEInv).coeff (2 * 1) = 1
    rw [PowerSeries.coeff_expand_mul, eulerEInv_def, Nat.Partition.coeff_partitionSeries]; decide
  rw [eulerDInvUQ_def, coeff_liftZToUQ, coeff_liftZToUQ, coeff_liftZToUQ, he0, he1, he2]
  exact ⟨map_one _, map_zero _, map_one _⟩

/-- Explicit negative coefficient $[u^{-1} q^2] \mathsf{A} = -1$ (Section 5.2). -/
theorem exceptional_example_neg : ((kernelA.coeff 2).coeff (-1)) = -1 := by
  have hS2_0 : (thetaS ^ 2).coeff 0 = 1 := by
    rw [sq, ps_coeff_mul_zero, coeff_thetaS_zero, mul_one]
  have hS2_1 : (thetaS ^ 2).coeff 1 = 2 * LaurentPolynomial.T 1 := by
    rw [sq, ps_coeff_mul_one, coeff_thetaS_zero, coeff_thetaS_one]; ring
  have hS2_2 : (thetaS ^ 2).coeff 2 = LaurentPolynomial.T 2 := by
    rw [sq, ps_coeff_mul_two, coeff_thetaS_zero, coeff_thetaS_one, coeff_thetaS_two,
      ← LaurentPolynomial.T_add]
    simp
  have hS3_0 : (thetaS ^ 3).coeff 0 = 1 := by
    rw [pow_succ, ps_coeff_mul_zero, hS2_0, coeff_thetaS_zero, mul_one]
  have hS3_1 : (thetaS ^ 3).coeff 1 = 3 * LaurentPolynomial.T 1 := by
    rw [pow_succ, ps_coeff_mul_one, hS2_0, hS2_1, coeff_thetaS_zero, coeff_thetaS_one]; ring
  have hS3_2 : (thetaS ^ 3).coeff 2 = 3 * LaurentPolynomial.T 2 := by
    rw [pow_succ, ps_coeff_mul_two, hS2_0, hS2_1, hS2_2, coeff_thetaS_zero, coeff_thetaS_one,
      coeff_thetaS_two, mul_assoc, ← LaurentPolynomial.T_add]
    simp; ring
  have hS5_0 : (thetaS ^ 5).coeff 0 = 1 := by
    rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, ps_coeff_mul_zero, hS3_0, hS2_0, mul_one]
  have hS5_1 : (thetaS ^ 5).coeff 1 = 5 * LaurentPolynomial.T 1 := by
    rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, ps_coeff_mul_one, hS3_0, hS3_1, hS2_0, hS2_1]; ring
  have hS5_2 : (thetaS ^ 5).coeff 2 = 10 * LaurentPolynomial.T 2 := by
    rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, ps_coeff_mul_two, hS3_0, hS3_1, hS3_2, hS2_0, hS2_1,
      hS2_2]
    have hTT : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) * LaurentPolynomial.T 1 =
        LaurentPolynomial.T 2 := by rw [← LaurentPolynomial.T_add]; rfl
    linear_combination 6 * hTT
  have hSI0 : thetaSInv.coeff 0 = 1 := by
    rw [thetaSInv_def, coeff_invertU, coeff_thetaS_zero, map_one]
  have hSI1 : thetaSInv.coeff 1 = LaurentPolynomial.T (-1) := by
    rw [thetaSInv_def, coeff_invertU, coeff_thetaS_one, LaurentPolynomial.invert_T]
  have hSI2_0 : (thetaSInv ^ 2).coeff 0 = 1 := by
    rw [sq, ps_coeff_mul_zero, hSI0, mul_one]
  have hSI2_1 : (thetaSInv ^ 2).coeff 1 = 2 * LaurentPolynomial.T (-1) := by
    rw [sq, ps_coeff_mul_one, hSI0, hSI1]; ring
  have hK0_0 : (thetaK 0).coeff 0 = LaurentPolynomial.T (-1) := by
    rw [thetaK_def, thetaU_def]
    simp only [Nat.cast_zero, Int.zero_ediv, zero_sub, Nat.sub_zero, pow_zero, mul_one,
      PowerSeries.coeff_C_mul, hS5_0]
  have hK0_1 : (thetaK 0).coeff 1 = 5 := by
    rw [thetaK_def, thetaU_def]
    simp only [Nat.cast_zero, Int.zero_ediv, zero_sub, Nat.sub_zero, pow_zero, mul_one,
      PowerSeries.coeff_C_mul, hS5_1]
    have hT : (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) * LaurentPolynomial.T 1 = 1 := by
      rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
    linear_combination 5 * hT
  have hK0_2 : (thetaK 0).coeff 2 = 10 * LaurentPolynomial.T 1 := by
    rw [thetaK_def, thetaU_def]
    simp only [Nat.cast_zero, Int.zero_ediv, zero_sub, Nat.sub_zero, pow_zero, mul_one,
      PowerSeries.coeff_C_mul, hS5_2]
    have hT : (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) * LaurentPolynomial.T 2 =
        LaurentPolynomial.T 1 := by rw [← LaurentPolynomial.T_add]; rfl
    linear_combination 10 * hT
  have hK2_0 : (thetaK 2).coeff 0 = 1 := by
    rw [thetaK_def, thetaU_def]
    simp only [show ((2 : ℕ) : ℤ) / 2 - 1 = 0 by decide, LaurentPolynomial.T_zero, map_one,
      one_mul, show 5 - 2 = 3 by rfl, ps_coeff_mul_zero, hS3_0, hSI2_0, mul_one]
  have hK2_1 : (thetaK 2).coeff 1 = 3 * LaurentPolynomial.T 1 + 2 * LaurentPolynomial.T (-1) := by
    rw [thetaK_def, thetaU_def]
    simp only [show ((2 : ℕ) : ℤ) / 2 - 1 = 0 by decide, LaurentPolynomial.T_zero, map_one,
      one_mul, show 5 - 2 = 3 by rfl, ps_coeff_mul_one, hS3_0, hS3_1, hSI2_0, hSI2_1]
    ring
  obtain ⟨hd0, hd1, hd2⟩ := coeff_eulerDInvUQ_low
  have hA2 : kernelA.coeff 2 = 7 * LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) := by
    rw [kernelA_def, ps_coeff_mul_two, hd0, hd1, hd2]
    simp only [map_sub, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_succ_X_mul,
      hK0_0, hK0_1, hK0_2, hK2_0, hK2_1]
    ring
  rw [hA2]
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    show (7 * LaurentPolynomial.T 1 : LaurentPolynomial ℤ) =
      LaurentPolynomial.C 7 * LaurentPolynomial.T 1 by simp,
    LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply]
  norm_num

/-- In particular, the one-factor paired kernel at $b = (1, -1, -1, 1, 1)$ is not coefficientwise
nonnegative. -/
theorem not_isNonnegUQ_pairedOneFactor_exceptionalExample :
    ¬ IsNonnegUQ (pairedOneFactor exceptionalExample) := by
  rw [exceptionalExample_props.2.2.2.2]
  intro hnn
  have hge := isNonnegUQ_iff.mp hnn 2 (-1)
  rw [exceptional_example_neg] at hge
  omega

end Papers.arxiv_2610_28186
