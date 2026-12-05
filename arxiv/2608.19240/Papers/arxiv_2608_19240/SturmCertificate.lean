module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasily Stodolsky, "A Nonmonotone
   Real-Rootedness Set for Symmetric Imaginary Shifts", arXiv:2608.19240,
   https://arxiv.org/abs/2608.19240. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Sturm.Sequence
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.Separable
public import Papers.arxiv_2608_19240.Defs

import PaperLib.FieldTheory.RealClosure.BudanFourier
import PaperLib.FieldTheory.RealClosure.SylvesterIsolation
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.List.SignVariations
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Sturm.Sequence

/-!
# Exact Sturm Certificates and Membership Claims for `arXiv:2608.19240`

This module formalizes Section 4 (*Exact Sturm certificate*) of Stodolsky (`arXiv:2608.19240`):

1. Exact rational expansions of the three reduced quartics `P_{6/25}`, `P_{3/10}`, and `P_{12/25}`.
2. Exact rational Sturm chains `S₀ = P_ω`, `S₁ = P_ω'`, `S_{j+1} = -rem(S_{j-1}, S_j)` of degrees
   `4, 3, 2, 1, 0`, proving square-freeness via the nonzero constant last remainder.
3. Exact endpoint sign rows and variation counts at `0⁺` (`4, 3, 4`) and `+∞` (`0, 1, 0`), yielding
   `4`, `2`, and `4` distinct positive real roots via Sturm's theorem (`Polynomial.sturm_theorem`).
4. Bijection under `t = z^2` giving `8`, `4`, and `8` distinct real zeros of `A_ω`, and hence
   `6/25 ∈ ΩF`, `3/10 ∉ ΩF`, and `12/25 ∈ ΩF`.

## Main declarations

- `Papers.arxiv_2608_19240.P_6_25`, `P_3_10`, `P_12_25` and `PRat_6_25`, `PRat_3_10`,
  `PRat_12_25`: explicit quartics of Section 4.
- `Papers.arxiv_2608_19240.sturmSeq_P_6_25`, `sturmSeq_P_3_10`, `sturmSeq_P_12_25`: exact
  rational Sturm chains.
- `Papers.arxiv_2608_19240.separable_P_6_25`, `separable_P_3_10`, `separable_P_12_25`:
  square-freeness of the three quartics.
- `Papers.arxiv_2608_19240.card_pos_roots_P_6_25`, `card_pos_roots_P_3_10`,
  `card_pos_roots_P_12_25`: positive real root counts `4`, `2`, `4`.
- `Papers.arxiv_2608_19240.ncard_real_zeros_A_6_25`, `ncard_real_zeros_A_3_10`,
  `ncard_real_zeros_A_12_25`: distinct real root counts `8`, `4`, `8`.
- `Papers.arxiv_2608_19240.mem_ΩF_6_25`, `not_mem_ΩF_3_10`, `mem_ΩF_12_25`: membership claims.
-/

public section

namespace Papers.arxiv_2608_19240

open Polynomial SignType

/-! ### Explicit rational quartics (Section 4) -/

/-- Exact rational quartic `P_{6/25}(t)` from Section 4 of `arXiv:2608.19240`. -/
noncomputable def P_6_25 : ℚ[X] :=
  X ^ 4 - C (2237 / 1250 : ℚ) * X ^ 3 + C (161441 / 250000 : ℚ) * X ^ 2 -
    C (5715517 / 97656250 : ℚ) * X + C (173989 / 976562500 : ℚ)

/-- Definitional unfolding of `P_6_25`. -/
theorem P_6_25_def :
    P_6_25 =
      X ^ 4 - C (2237 / 1250 : ℚ) * X ^ 3 + C (161441 / 250000 : ℚ) * X ^ 2 -
        C (5715517 / 97656250 : ℚ) * X + C (173989 / 976562500 : ℚ) := by rfl

/-- Exact rational quartic `P_{3/10}(t)` from Section 4 of `arXiv:2608.19240`. -/
noncomputable def P_3_10 : ℚ[X] :=
  X ^ 4 - C (3371 / 1250 : ℚ) * X ^ 3 + C (1333057 / 1250000 : ℚ) * X ^ 2 -
    C (267506531 / 1953125000 : ℚ) * X + C (906531301 / 9765625000000 : ℚ)

/-- Definitional unfolding of `P_3_10`. -/
theorem P_3_10_def :
    P_3_10 =
      X ^ 4 - C (3371 / 1250 : ℚ) * X ^ 3 + C (1333057 / 1250000 : ℚ) * X ^ 2 -
        C (267506531 / 1953125000 : ℚ) * X + C (906531301 / 9765625000000 : ℚ) := by rfl

/-- Exact rational quartic `P_{12/25}(t)` from Section 4 of `arXiv:2608.19240`. -/
noncomputable def P_12_25 : ℚ[X] :=
  X ^ 4 - C (1657 / 250 : ℚ) * X ^ 3 + C (5734597 / 1250000 : ℚ) * X ^ 2 -
    C (194818069 / 244140625 : ℚ) * X + C (1243480589 / 122070312500 : ℚ)

/-- Definitional unfolding of `P_12_25`. -/
theorem P_12_25_def :
    P_12_25 =
      X ^ 4 - C (1657 / 250 : ℚ) * X ^ 3 + C (5734597 / 1250000 : ℚ) * X ^ 2 -
        C (194818069 / 244140625 : ℚ) * X + C (1243480589 / 122070312500 : ℚ) := by rfl

/-- Exact expansion `PRat (6 / 25) = P_6_25`. -/
theorem PRat_6_25 : PRat (6 / 25) = P_6_25 := by
  rw [PRat_def, P_6_25_def]
  apply Polynomial.funext; intro t
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring

/-- Exact expansion `PRat (3 / 10) = P_3_10`. -/
theorem PRat_3_10 : PRat (3 / 10) = P_3_10 := by
  rw [PRat_def, P_3_10_def]
  apply Polynomial.funext; intro t
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring

/-- Exact expansion `PRat (12 / 25) = P_12_25`. -/
theorem PRat_12_25 : PRat (12 / 25) = P_12_25 := by
  rw [PRat_def, P_12_25_def]
  apply Polynomial.funext; intro t
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring

/-! ### General Sturm-certificate and even-quartic bridges -/

private lemma degree_C_mul_X_pow_lt {K : Type*} [Field K]
    (c : K) {k n : ℕ} (h : k < n) : (C c * X ^ k).degree < (n : WithBot ℕ) := by
  calc
    (C c * X ^ k).degree ≤ (C c).degree + (X ^ k).degree := degree_mul_le _ _
    _ ≤ (0 : WithBot ℕ) + (k : WithBot ℕ) := add_le_add degree_C_le (by rw [degree_X_pow])
    _ = (k : WithBot ℕ) := zero_add _
    _ < (n : WithBot ℕ) := by exact_mod_cast h

private lemma quartic_deg_lc (a₃ a₂ a₁ a₀ : ℚ) :
    (X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).degree = (4 : WithBot ℕ) ∧
    (X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).leadingCoeff = 1 := by
  set tail : ℚ[X] := C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀
  have htail : tail.degree < (X ^ 4 : ℚ[X]).degree := by
    rw [degree_X_pow]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
        · exact degree_C_mul_X_pow_lt _ (by omega)
        · exact degree_C_mul_X_pow_lt _ (by omega)
      · simpa using degree_C_mul_X_pow_lt a₁ (k := 1) (n := 4) (by omega)
    · exact lt_of_le_of_lt degree_C_le (by decide)
  have heq : X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ = X ^ 4 + tail := by ring
  rw [heq]
  exact ⟨by rw [degree_add_eq_left_of_degree_lt htail, degree_X_pow]; rfl,
    by rw [leadingCoeff_add_of_degree_lt' htail, leadingCoeff_X_pow]⟩

private lemma cubic_deg_lc {a₃ : ℚ} (h3 : a₃ ≠ 0) (a₂ a₁ a₀ : ℚ) :
    (C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).degree = (3 : WithBot ℕ) ∧
    (C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).leadingCoeff = a₃ := by
  set lead : ℚ[X] := C a₃ * X ^ 3
  set tail : ℚ[X] := C a₂ * X ^ 2 + C a₁ * X + C a₀
  have hlead_deg : lead.degree = (3 : WithBot ℕ) := by
    rw [degree_mul, degree_C h3, degree_X_pow, zero_add]; rfl
  have hlead_lc : lead.leadingCoeff = a₃ := by
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, mul_one]
  have htail : tail.degree < lead.degree := by
    rw [hlead_deg]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · exact degree_C_mul_X_pow_lt a₂ (k := 2) (n := 3) (by omega)
      · simpa using degree_C_mul_X_pow_lt a₁ (k := 1) (n := 3) (by omega)
    · exact lt_of_le_of_lt degree_C_le (by decide)
  have heq : C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ = lead + tail := by ring
  rw [heq]
  exact ⟨by rw [degree_add_eq_left_of_degree_lt htail, hlead_deg],
    by rw [leadingCoeff_add_of_degree_lt' htail, hlead_lc]⟩

private lemma quadratic_deg_lc {a₂ : ℚ} (h2 : a₂ ≠ 0) (a₁ a₀ : ℚ) :
    (C a₂ * X ^ 2 + C a₁ * X + C a₀).degree = (2 : WithBot ℕ) ∧
    (C a₂ * X ^ 2 + C a₁ * X + C a₀).leadingCoeff = a₂ := by
  set lead : ℚ[X] := C a₂ * X ^ 2
  set tail : ℚ[X] := C a₁ * X + C a₀
  have hlead_deg : lead.degree = (2 : WithBot ℕ) := by
    rw [degree_mul, degree_C h2, degree_X_pow, zero_add]; rfl
  have hlead_lc : lead.leadingCoeff = a₂ := by
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, mul_one]
  have htail : tail.degree < lead.degree := by
    rw [hlead_deg]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · simpa using degree_C_mul_X_pow_lt a₁ (k := 1) (n := 2) (by omega)
    · exact lt_of_le_of_lt degree_C_le (by decide)
  have heq : C a₂ * X ^ 2 + C a₁ * X + C a₀ = lead + tail := by ring
  rw [heq]
  exact ⟨by rw [degree_add_eq_left_of_degree_lt htail, hlead_deg],
    by rw [leadingCoeff_add_of_degree_lt' htail, hlead_lc]⟩

private lemma linear_deg_lc {a₁ : ℚ} (h1 : a₁ ≠ 0) (a₀ : ℚ) :
    (C a₁ * X + C a₀).degree = (1 : WithBot ℕ) ∧ (C a₁ * X + C a₀).leadingCoeff = a₁ := by
  have hlead_deg : (C a₁ * X).degree = (1 : WithBot ℕ) := by
    rw [degree_mul, degree_C h1, degree_X, zero_add]
  have hlead_lc : (C a₁ * X).leadingCoeff = a₁ := by
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one]
  have htail : (C a₀).degree < (C a₁ * X).degree := by
    rw [hlead_deg]; exact lt_of_le_of_lt degree_C_le (by decide)
  exact ⟨by rw [degree_add_eq_left_of_degree_lt htail, hlead_deg],
    by rw [leadingCoeff_add_of_degree_lt' htail, hlead_lc]⟩

private lemma neg_mod_eq_of_eq_mul_sub {p q u r : ℚ[X]} (hq : q ≠ 0)
    (h : p = u * q - r) (hdeg : r.degree < q.degree) : (-p) % q = r := by
  have hdiv : q * ((-p) / q) + (-p) % q = -p := EuclideanDomain.div_add_mod (-p) q
  have hdiff : r - (-p) % q = q * ((-p) / q + u) := by
    have h1 : -p = q * (-u) + r := by rw [h]; ring
    have h2 : q * ((-p) / q) + (-p) % q = q * (-u) + r := hdiv.trans h1
    linear_combination -h2
  by_contra hne
  have hsub_ne : r - (-p) % q ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hfac_ne : (-p) / q + u ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdiff
    exact hsub_ne hdiff
  have hlt : (r - (-p) % q).degree < q.degree :=
    lt_of_le_of_lt (degree_sub_le _ _) (max_lt hdeg (Polynomial.degree_mod_lt (-p) hq))
  have hge : q.degree ≤ (q * ((-p) / q + u)).degree := by
    rw [degree_mul]
    have h0 : (0 : WithBot ℕ) ≤ ((-p) / q + u).degree := Polynomial.zero_le_degree_iff.mpr hfac_ne
    calc
      q.degree = q.degree + 0 := (add_zero _).symm
      _ ≤ q.degree + ((-p) / q + u).degree := add_le_add_right h0 q.degree
  rw [← hdiff] at hge
  exact not_lt_of_ge hge hlt

private lemma neg_mod_C_eq_zero {p : ℚ[X]} {c : ℚ} (hc : c ≠ 0) : (-p) % C c = 0 := by
  refine EuclideanDomain.mod_eq_zero.mpr ?_
  exact ⟨C c⁻¹ * (-p), by rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, map_one, one_mul]⟩

private lemma sturmSeq_of_quartic_chain {P S₁ S₂ S₃ : ℚ[X]} {c : ℚ} (hc : c ≠ 0)
    (hd0 : P.degree = (4 : WithBot ℕ)) (hd1 : S₁.degree = (3 : WithBot ℕ))
    (hd2 : S₂.degree = (2 : WithBot ℕ)) (hd3 : S₃.degree = (1 : WithBot ℕ)) {Q₁ Q₂ Q₃ : ℚ[X]}
    (heq1 : P = Q₁ * S₁ - S₂) (heq2 : S₁ = Q₂ * S₂ - S₃) (heq3 : S₂ = Q₃ * S₃ - C c) :
    sturmSeq P S₁ = [P, S₁, S₂, S₃, C c] := by
  have hP0 : P ≠ 0 := fun h ↦ by rw [h, degree_zero] at hd0; cases hd0
  have h10 : S₁ ≠ 0 := fun h ↦ by rw [h, degree_zero] at hd1; cases hd1
  have h20 : S₂ ≠ 0 := fun h ↦ by rw [h, degree_zero] at hd2; cases hd2
  have h30 : S₃ ≠ 0 := fun h ↦ by rw [h, degree_zero] at hd3; cases hd3
  have hm1 : (-P) % S₁ = S₂ := neg_mod_eq_of_eq_mul_sub h10 heq1 (by rw [hd2, hd1]; decide)
  have hm2 : (-S₁) % S₂ = S₃ := neg_mod_eq_of_eq_mul_sub h20 heq2 (by rw [hd3, hd2]; decide)
  have hm3 : (-S₂) % S₃ = C c :=
    neg_mod_eq_of_eq_mul_sub h30 heq3 (by rw [degree_C hc, hd3]; decide)
  have hm4 : (-S₃) % C c = 0 := neg_mod_C_eq_zero hc
  have hc0 : (C c : ℚ[X]) ≠ 0 := C_ne_zero.mpr hc
  rw [sturmSeq_cons hP0, hm1, sturmSeq_cons h10, hm2, sturmSeq_cons h20, hm3,
    sturmSeq_cons h30, hm4, sturmSeq_zero_right]
  simp [hc0]

private lemma separable_of_sturmSeq_last_C {P : ℚ[X]} {c : ℚ} (hc : c ≠ 0)
    (hlast : (sturmSeq P P.derivative).getLast? = some (C c)) : P.Separable := by
  have hassoc := Polynomial.associated_getLast_sturmSeq_gcd hlast
  have hunit_c : IsUnit (C c : ℚ[X]) := isUnit_C.mpr hc.isUnit
  have hunit_g : IsUnit (EuclideanDomain.gcd P P.derivative) := hassoc.isUnit_iff.mp hunit_c
  rw [Polynomial.Separable]
  obtain ⟨u, hu⟩ := hunit_g
  refine ⟨(u⁻¹ : ℚ[X]ˣ).val * EuclideanDomain.gcdA P P.derivative,
    (u⁻¹ : ℚ[X]ˣ).val * EuclideanDomain.gcdB P P.derivative, ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab P P.derivative
  calc
    (u⁻¹ : ℚ[X]ˣ).val * EuclideanDomain.gcdA P P.derivative * P +
        (u⁻¹ : ℚ[X]ˣ).val * EuclideanDomain.gcdB P P.derivative * P.derivative
      = (u⁻¹ : ℚ[X]ˣ).val * (P * EuclideanDomain.gcdA P P.derivative +
          P.derivative * EuclideanDomain.gcdB P P.derivative) := by ring
    _ = (u⁻¹ : ℚ[X]ˣ).val * EuclideanDomain.gcd P P.derivative := by rw [← hbez]
    _ = (u⁻¹ : ℚ[X]ˣ).val * (u : ℚ[X]) := by rw [← hu]
    _ = 1 := Units.inv_mul u

private lemma eq_bot_or_top_or_extOf {α : Type*} (a : WithBot (WithTop α)) :
    a = ⊥ ∨ a = ⊤ ∨ ∃ x : α, a = extOf x := by
  rcases a with _ | (_ | x)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨x, rfl⟩)

private lemma evalAtExt_C_mul {R : Type*} [Field R] (c : R) (hc : c ≠ 0) (q : R[X])
    (a : WithBot (WithTop R)) :
    evalAtExt (C c * q) a = c * evalAtExt q a := by
  rcases eq_bot_or_top_or_extOf a with rfl | rfl | ⟨x, rfl⟩
  · rcases eq_or_ne q 0 with rfl | hq
    · simp [evalAtExt_bot]
    · rw [evalAtExt_bot, evalAtExt_bot, leadingCoeff_mul, leadingCoeff_C,
        natDegree_mul (C_ne_zero.mpr hc) hq, natDegree_C, zero_add, mul_assoc]
  · rw [evalAtExt_top, evalAtExt_top, leadingCoeff_mul, leadingCoeff_C]
  · rw [evalAtExt_extOf, evalAtExt_extOf, eval_mul, eval_C]

private lemma signVariationsAtExt_map_C_mul {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (cs : List R[X]) {c : R} (hc : c ≠ 0) (a : WithBot (WithTop R)) :
    signVariationsAtExt (cs.map (C c * ·)) a = signVariationsAtExt cs a := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have hsign : ((cs.map (C c * ·)).map (evalAtExt · a)).map SignType.sign =
        ((cs.map Neg.neg).map (evalAtExt · a)).map SignType.sign := by
      simp only [List.map_map, Function.comp_def, evalAtExt_C_mul c hc, evalAtExt_neg]
      congr 1
      ext q
      rcases lt_trichotomy (evalAtExt q a) 0 with h | h | h
      · rw [sign_pos (mul_pos_of_neg_of_neg hneg h), sign_pos (neg_pos.mpr h)]
      · simp [h]
      · rw [sign_neg (mul_neg_of_neg_of_pos hneg h), sign_neg (neg_neg_of_pos h)]
    rw [signVariationsAtExt_def, List.signVariations_congr hsign, ← signVariationsAtExt_def,
      signVariationsAtExt_map_neg]
  · have hsign : ((cs.map (C c * ·)).map (evalAtExt · a)).map SignType.sign =
        (cs.map (evalAtExt · a)).map SignType.sign := by
      simp only [List.map_map, Function.comp_def, evalAtExt_C_mul c hc]
      congr 1
      ext q
      rcases lt_trichotomy (evalAtExt q a) 0 with h | h | h
      · rw [sign_neg (mul_neg_of_pos_of_neg hpos h), sign_neg h]
      · simp [h]
      · rw [sign_pos (mul_pos hpos h), sign_pos h]
    rw [signVariationsAtExt_def, List.signVariations_congr hsign, ← signVariationsAtExt_def]

private lemma list_map_sign_self (s : List SignType) : s.map SignType.sign = s := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [ih]

private lemma card_pos_roots_of_sturm_signs {P S₁ S₂ S₃ : ℚ[X]} {c : ℚ} (hc : c ≠ 0)
    (hP0 : P ≠ 0) (hsturm : sturmSeq P P.derivative = [P, S₁, S₂, S₃, C c])
    (s0 sinf : List SignType)
    (he0 : [P.eval 0, S₁.eval 0, S₂.eval 0, S₃.eval 0, c].map SignType.sign = s0)
    (heinf : [P.leadingCoeff, S₁.leadingCoeff, S₂.leadingCoeff, S₃.leadingCoeff, c].map
      SignType.sign = sinf) :
    ((P.map (algebraMap ℚ ℝ)).roots.toFinset.filter (0 < ·)).card =
      List.signVariations s0 - List.signVariations sinf := by
  set f : ℝ[X] := P.map (algebraMap ℚ ℝ)
  have hf0 : f ≠ 0 := fun h ↦ hP0 <|
    Polynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective (by simpa [f] using h)
  have hsturm_f : sturmSeq f f.derivative =
      (sturmSeq P P.derivative).map (Polynomial.map (algebraMap ℚ ℝ)) := by
    have hderiv : f.derivative = P.derivative.map (algebraMap ℚ ℝ) := by
      simp [f, Polynomial.derivative_map]
    rw [hderiv, Polynomial.sturmSeq_map]
  have hlast_f : (sylvesterSeq f 1).getLast? = some (C (c : ℝ)) := by
    rw [sylvesterSeq_one_eq, hsturm_f, hsturm]
    simp
  have hmul : (reducedSylvesterSeq f 1).map (C (c : ℝ) * ·) = sturmSeq f f.derivative := by
    rw [← sylvesterSeq_one_eq]
    exact map_mul_last_reducedSylvesterSeq hlast_f
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have hV (a : WithBot (WithTop ℚ)) :
      signVariationsAtExt (reducedSylvesterSeq f 1) (WithBot.map (WithTop.map (algebraMap ℚ ℝ)) a) =
        signVariationsAtExt (sturmSeq P P.derivative) a := by
    rw [← signVariationsAtExt_map_C_mul (reducedSylvesterSeq f 1) hcR
      (WithBot.map (WithTop.map (algebraMap ℚ ℝ)) a), hmul, hsturm_f]
    exact signVariationsAtExt_map (sturmSeq P P.derivative) (algebraMap ℚ ℝ) Rat.cast_strictMono a
  have hV0 : signVariationsAtExt (reducedSylvesterSeq f 1) (extOf (0 : ℝ)) =
      List.signVariations s0 := by
    have h0 := hV (extOf (0 : ℚ))
    have hmap0 : WithBot.map (WithTop.map (algebraMap ℚ ℝ)) (extOf (0 : ℚ)) = extOf (0 : ℝ) := by
      simp [extOf_def]
    rw [hmap0] at h0
    rw [h0, hsturm, signVariationsAtExt_def]
    have hcongr : ([P, S₁, S₂, S₃, C c].map (evalAtExt · (extOf 0))).map SignType.sign =
        s0.map SignType.sign := by
      rw [list_map_sign_self, ← he0]
      simp [evalAtExt_extOf]
    exact List.signVariations_congr hcongr
  have hVtop : signVariationsAtExt (reducedSylvesterSeq f 1) (⊤ : WithBot (WithTop ℝ)) =
      List.signVariations sinf := by
    have htop := hV (⊤ : WithBot (WithTop ℚ))
    have hmaptop : WithBot.map (WithTop.map (algebraMap ℚ ℝ)) (⊤ : WithBot (WithTop ℚ)) =
        (⊤ : WithBot (WithTop ℝ)) := rfl
    rw [hmaptop] at htop
    rw [htop, hsturm, signVariationsAtExt_def]
    have hcongr : ([P, S₁, S₂, S₃, C c].map (evalAtExt · ⊤)).map SignType.sign =
        sinf.map SignType.sign := by
      rw [list_map_sign_self, ← heinf]
      simp [evalAtExt_top]
    exact List.signVariations_congr hcongr
  have hst := Polynomial.sturm_theorem hf0 (extOf_lt_top (0 : ℝ))
  rw [hV0, hVtop] at hst
  refine Eq.trans ?_ hst.symm
  congr 1
  ext r
  simp [extOf_lt_extOf_iff]

private lemma card_roots_toFinset_comp_X_sq {p : ℝ[X]} (hp : p ≠ 0) (hp0 : p.eval 0 ≠ 0) :
    (p.comp (X ^ 2)).roots.toFinset.card = 2 * (p.roots.toFinset.filter (0 < ·)).card := by
  have hq : p.comp (X ^ 2) ≠ 0 := by
    intro h
    have h0 : p.eval 0 = 0 := by
      have h' := congrArg (fun q : ℝ[X] ↦ q.eval 0) h
      simpa [eval_comp] using h'
    exact hp0 h0
  have hbij :
      ((p.roots.toFinset.filter (0 < ·)) ×ˢ ({true, false} : Finset Bool)).card =
        (p.comp (X ^ 2)).roots.toFinset.card := by
    refine Finset.card_bij
      (fun pair _ ↦ if pair.2 then Real.sqrt pair.1 else -Real.sqrt pair.1) ?_ ?_ ?_
    · rintro ⟨t, b⟩ hmem
      simp only [Finset.mem_product, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp,
        IsRoot.def, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with ⟨⟨hpt, htpos⟩, _⟩
      rw [Multiset.mem_toFinset, mem_roots hq, IsRoot.def, eval_comp, eval_pow, eval_X]
      cases b <;> simp [Real.sq_sqrt htpos.le, hpt]
    · rintro ⟨t₁, b₁⟩ h₁ ⟨t₂, b₂⟩ h₂ heq
      simp only [Finset.mem_product, Finset.mem_filter] at h₁ h₂
      have ht1 : 0 < t₁ := h₁.1.2
      have ht2 : 0 < t₂ := h₂.1.2
      have hsq : t₁ = t₂ := by
        have h' := congrArg (fun x : ℝ ↦ x ^ 2) heq
        cases b₁ <;> cases b₂ <;> simpa [Real.sq_sqrt ht1.le, Real.sq_sqrt ht2.le] using h'
      subst hsq
      have hsqrt_pos : 0 < Real.sqrt t₁ := Real.sqrt_pos.mpr ht1
      cases b₁ <;> cases b₂ <;> simp at heq ⊢ <;> linarith
    · intro x hx
      rw [Multiset.mem_toFinset, mem_roots hq, IsRoot.def, eval_comp, eval_pow, eval_X] at hx
      have hx0 : x ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by norm_num)] at hx
        exact hp0 hx
      have hxsq : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
      rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
      · refine ⟨(x ^ 2, false), ?_, ?_⟩
        · simp [Multiset.mem_toFinset, mem_roots hp, IsRoot.def, hx, hxsq]
        · simp only [Bool.false_eq_true, ↓reduceIte]
          nlinarith [Real.sqrt_nonneg (x ^ 2), Real.sq_sqrt (sq_nonneg x)]
      · refine ⟨(x ^ 2, true), ?_, ?_⟩
        · simp [Multiset.mem_toFinset, mem_roots hp, IsRoot.def, hx, hxsq]
        · simp only [↓reduceIte]
          nlinarith [Real.sqrt_nonneg (x ^ 2), Real.sq_sqrt (sq_nonneg x)]
  rw [← hbij, Finset.card_product]
  have hbool : ({true, false} : Finset Bool).card = 2 := by decide
  rw [hbool, mul_comm]

private lemma ncard_real_zeros_eq_card_roots_toFinset {q : ℝ[X]} (hq : q ≠ 0) :
    Set.ncard {x : ℝ | (q.map Complex.ofRealHom).eval (x : ℂ) = 0} = q.roots.toFinset.card := by
  have hset :
      {x : ℝ | (q.map Complex.ofRealHom).eval (x : ℂ) = 0} = (q.roots.toFinset : Set ℝ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hq, IsRoot.def]
    rw [eval_map, ← Complex.ofRealHom_eq_coe, eval₂_hom]
    simp [Complex.ofRealHom_eq_coe]
  rw [hset, Set.ncard_coe_finset]

private lemma separable_comp_X_sq {p : ℝ[X]} (hsep : p.Separable) (hp0 : p.eval 0 ≠ 0) :
    (p.comp (X ^ 2)).Separable := by
  rw [Polynomial.Separable] at hsep ⊢
  rw [Polynomial.derivative_comp, Polynomial.derivative_X_pow]
  have h1 : IsCoprime (p.comp (X ^ 2)) (p.derivative.comp (X ^ 2)) := by
    obtain ⟨a, b, hab⟩ := hsep
    refine ⟨a.comp (X ^ 2), b.comp (X ^ 2), ?_⟩
    have h := congrArg (fun r : ℝ[X] ↦ r.comp (X ^ 2)) hab
    simpa [Polynomial.add_comp, Polynomial.mul_comp] using h
  have h2 : IsCoprime (p.comp (X ^ 2)) (C ((2 : ℕ) : ℝ) * X ^ (2 - 1)) := by
    set q : ℝ[X] := p.comp (X ^ 2)
    have hq0 : q.coeff 0 ≠ 0 := by
      rw [coeff_zero_eq_eval_zero, eval_comp, eval_pow, eval_X, zero_pow (by norm_num)]
      exact hp0
    have hX : IsCoprime q X := by
      refine ⟨C (q.coeff 0)⁻¹, -C (q.coeff 0)⁻¹ * q.divX, ?_⟩
      have hdiv := Polynomial.X_mul_divX_add q
      have hsub : q - X * q.divX = C (q.coeff 0) := (eq_sub_of_add_eq' hdiv).symm
      calc
        C (q.coeff 0)⁻¹ * q + -C (q.coeff 0)⁻¹ * q.divX * X
          = C (q.coeff 0)⁻¹ * (q - X * q.divX) := by ring
        _ = C (q.coeff 0)⁻¹ * C (q.coeff 0) := by rw [hsub]
        _ = C ((q.coeff 0)⁻¹ * q.coeff 0) := C_mul.symm
        _ = 1 := by rw [inv_mul_cancel₀ hq0, map_one]
    have h2u : IsCoprime q (C ((2 : ℕ) : ℝ)) :=
      ⟨0, C (2⁻¹ : ℝ), by rw [zero_mul, zero_add, ← C_mul]; norm_num⟩
    simpa using h2u.mul_right hX
  exact h2.mul_right h1

private lemma all_complex_zeros_real_iff_splits {q : ℝ[X]} (hq : q ≠ 0) :
    (∀ z : ℂ, (q.map Complex.ofRealHom).eval z = 0 → z.im = 0) ↔ q.Splits := by
  constructor
  · intro hall
    rw [Polynomial.splits_iff_card_roots]
    have hC_splits : (q.map Complex.ofRealHom).Splits := IsAlgClosed.splits _
    have hC_card : (q.map Complex.ofRealHom).roots.card = q.natDegree := by
      rw [Polynomial.splits_iff_card_roots.mp hC_splits,
        natDegree_map_eq_of_injective Complex.ofRealHom.injective]
    have hroots_eq : q.roots.map Complex.ofReal = (q.map Complex.ofRealHom).roots := by
      ext z
      rw [Polynomial.count_roots]
      by_cases hzim : z.im = 0
      · have hz : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzim])
        rw [hz]
        by_cases hmem : z.re ∈ q.roots
        · rw [Multiset.count_map_eq_count Complex.ofReal q.roots
              Complex.ofReal_injective.injOn z.re hmem,
            Polynomial.count_roots, ← Complex.ofRealHom_eq_coe]
          exact Polynomial.eq_rootMultiplicity_map Complex.ofRealHom.injective z.re
        · have hnotR : (z.re : ℂ) ∉ q.roots.map Complex.ofReal := by
            simp only [Multiset.mem_map]
            rintro ⟨r, hr, heq⟩
            exact hmem (Complex.ofReal_injective heq ▸ hr)
          rw [Multiset.count_eq_zero_of_notMem hnotR, ← Complex.ofRealHom_eq_coe,
            ← Polynomial.eq_rootMultiplicity_map Complex.ofRealHom.injective z.re]
          exact (Polynomial.rootMultiplicity_eq_zero_iff.mpr fun hr ↦
            absurd ((mem_roots hq).mpr hr) hmem).symm
      · have hnotR : z ∉ q.roots.map Complex.ofReal := by
          simp only [Multiset.mem_map]
          rintro ⟨r, _, rfl⟩
          exact hzim (Complex.ofReal_im r)
        rw [Multiset.count_eq_zero_of_notMem hnotR,
          (Polynomial.rootMultiplicity_eq_zero_iff).mpr (fun h0 ↦ absurd (hall z h0) hzim)]
    rw [← Multiset.card_map Complex.ofReal, hroots_eq, hC_card]
  · intro hsplits z hz
    have hprod := hsplits.eq_prod_roots
    have hev : (q.map Complex.ofRealHom).eval z =
        (q.leadingCoeff : ℂ) * (q.roots.map fun r : ℝ ↦ z - (r : ℂ)).prod := by
      rw [eval_map]
      conv_lhs => rw [hprod]
      rw [eval₂_mul, eval₂_C, Complex.ofRealHom_eq_coe]
      congr 1
      have hhom := map_multiset_prod (Polynomial.eval₂RingHom Complex.ofRealHom z)
        (q.roots.map (X - C ·))
      simpa [Polynomial.coe_eval₂RingHom, Multiset.map_map, Function.comp_def,
        Complex.ofRealHom_eq_coe] using hhom
    rw [hev, mul_eq_zero] at hz
    have hlc : (q.leadingCoeff : ℂ) ≠ 0 := by
      exact_mod_cast leadingCoeff_ne_zero.mpr hq
    rcases hz with h0 | hprod0
    · exact absurd h0 hlc
    · rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod0
      rcases hprod0 with ⟨r, _, hr⟩
      have hzr : z = (r : ℂ) := sub_eq_zero.mp hr
      rw [hzr, Complex.ofReal_im]

private lemma map_sign_five {a b c d e : ℚ} {sa sb sc sd se : SignType}
    (ha : SignType.sign a = sa) (hb : SignType.sign b = sb) (hc : SignType.sign c = sc)
    (hd : SignType.sign d = sd) (he : SignType.sign e = se) :
    [a, b, c, d, e].map SignType.sign = [sa, sb, sc, sd, se] := by
  simp only [List.map_cons, List.map_nil, ha, hb, hc, hd, he]

/-! ### Exact Sturm chain for `ω = 6 / 25` -/

/-- First Sturm remainder `S₁ = P_{6/25}'`. -/
noncomputable def S1_6_25 : ℚ[X] :=
  C (4 : ℚ) * X ^ 3 - C (6711 / 1250 : ℚ) * X ^ 2 + C (161441 / 125000 : ℚ) * X -
    C (5715517 / 97656250 : ℚ)

/-- Second Sturm remainder `S₂ = -rem(S₀, S₁)` for `ω = 6 / 25`. -/
noncomputable def S2_6_25 : ℚ[X] :=
  C (6940457 / 25000000 : ℚ) * X ^ 2 - C (1257027953 / 12500000000 : ℚ) * X +
    C (12437633529 / 1953125000000 : ℚ)

/-- Third Sturm remainder `S₃ = -rem(S₁, S₂)` for `ω = 6 / 25`. -/
noncomputable def S3_6_25 : ℚ[X] :=
  C (828402768035302424 / 3763276825691328125 : ℚ) * X -
    C (14765205772420796408 / 470409603211416015625 : ℚ)

/-- Terminal Sturm constant `S₄ = -rem(S₂, S₃)` for `ω = 6 / 25`. -/
def c4_6_25 : ℚ :=
  194899989813946950830191281851112286310139561 /
    83770891856512582460774600236850070312500000000

/-- Exact rational Sturm sequence of `P_{6/25}` has degrees `4, 3, 2, 1, 0` with nonzero terminal
constant `c4_6_25`. -/
theorem sturmSeq_P_6_25 :
    sturmSeq P_6_25 P_6_25.derivative =
      [P_6_25, S1_6_25, S2_6_25, S3_6_25, C c4_6_25] := by
  have hderiv : P_6_25.derivative = S1_6_25 := by
    rw [P_6_25_def, S1_6_25]
    apply Polynomial.funext; intro t
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_pow,
      derivative_X, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_zero]
    ring
  rw [hderiv]
  have hd0 : P_6_25.degree = (4 : WithBot ℕ) := by
    have h := (quartic_deg_lc (-2237 / 1250) (161441 / 250000) (-5715517 / 97656250)
      (173989 / 976562500)).1
    convert h using 2; rw [P_6_25_def]; apply Polynomial.funext; intro t
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring
  have hd1 : S1_6_25.degree = (3 : WithBot ℕ) := by
    have h := (cubic_deg_lc (a₃ := 4) (by norm_num) (-6711 / 1250) (161441 / 125000)
      (-5715517 / 97656250)).1
    convert h using 2; rw [S1_6_25]; apply Polynomial.funext; intro t
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring
  have hd2 : S2_6_25.degree = (2 : WithBot ℕ) := by
    have h := (quadratic_deg_lc (a₂ := 6940457 / 25000000) (by norm_num)
      (-1257027953 / 12500000000) (12437633529 / 1953125000000)).1
    convert h using 2; rw [S2_6_25]; apply Polynomial.funext; intro t
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring
  have hd3 : S3_6_25.degree = (1 : WithBot ℕ) := by
    have h := (linear_deg_lc (a₁ := 828402768035302424 / 3763276825691328125) (by norm_num)
      (-14765205772420796408 / 470409603211416015625)).1
    convert h using 2; rw [S3_6_25]; apply Polynomial.funext; intro t
    simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C]; ring
  refine sturmSeq_of_quartic_chain (by unfold c4_6_25; norm_num) hd0 hd1 hd2 hd3
    (Q₁ := C (1 / 4 : ℚ) * X - C (2237 / 20000 : ℚ))
    (Q₂ := C (100000000 / 6940457 : ℚ) * X - C (680142547940000 / 48169943368849 : ℚ))
    (Q₃ := C (334321420643931623993 / 265088885771296775680 : ℚ) * X -
      C (3801911123687563598770127686841625641319 /
        13725022921771021510373310502805515520000 : ℚ)) ?_ ?_ ?_
  · rw [P_6_25_def, S1_6_25, S2_6_25]; apply Polynomial.funext; intro t
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring
  · rw [S1_6_25, S2_6_25, S3_6_25]; apply Polynomial.funext; intro t
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring
  · rw [S2_6_25, S3_6_25, c4_6_25]; apply Polynomial.funext; intro t
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring

/-- `P_{6/25}` is separable (hence square-free). -/
theorem separable_P_6_25 : (PReal (6 / 25)).Separable := by
  have hlast : (sturmSeq P_6_25 P_6_25.derivative).getLast? = some (C c4_6_25) := by
    rw [sturmSeq_P_6_25]; rfl
  have hsepQ : P_6_25.Separable := separable_of_sturmSeq_last_C (by unfold c4_6_25; norm_num) hlast
  have hmap : PReal (6 / 25 : ℝ) = P_6_25.map (algebraMap ℚ ℝ) := by
    simpa [PRat_6_25] using PReal_eq_map_PRat (6 / 25)
  rw [hmap]
  exact hsepQ.map

/-- `P_{6/25}` has `4` distinct positive real roots (Sturm certificate: `V(0⁺) = 4`,
`V(+∞) = 0`). -/
theorem card_pos_roots_P_6_25 :
    ((PReal (6 / 25)).roots.toFinset.filter (0 < ·)).card = 4 := by
  have hmap : PReal (6 / 25 : ℝ) = P_6_25.map (algebraMap ℚ ℝ) := by
    simpa [PRat_6_25] using PReal_eq_map_PRat (6 / 25)
  rw [hmap]
  have hP0 : P_6_25 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun p : ℚ[X] ↦ p.eval 0) h
    rw [P_6_25_def] at h0
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_zero] at h0
    norm_num at h0
  have he0 : [P_6_25.eval 0, S1_6_25.eval 0, S2_6_25.eval 0, S3_6_25.eval 0, c4_6_25].map
      SignType.sign = [1, -1, 1, -1, 1] := by
    rw [P_6_25_def, S1_6_25, S2_6_25, S3_6_25, c4_6_25]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    exact map_sign_five (sign_pos (by norm_num)) (sign_neg (by norm_num))
      (sign_pos (by norm_num)) (sign_neg (by norm_num)) (sign_pos (by norm_num))
  have heinf : [P_6_25.leadingCoeff, S1_6_25.leadingCoeff, S2_6_25.leadingCoeff,
      S3_6_25.leadingCoeff, c4_6_25].map SignType.sign = [1, 1, 1, 1, 1] := by
    have hlc0 : P_6_25.leadingCoeff = 1 := by
      have h := (quartic_deg_lc (-2237 / 1250) (161441 / 250000) (-5715517 / 97656250)
        (173989 / 976562500)).2
      convert h using 2; rw [P_6_25_def]; apply Polynomial.funext; intro t
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring
    have hlc1 : S1_6_25.leadingCoeff = 4 := by
      have h := (cubic_deg_lc (a₃ := 4) (by norm_num) (-6711 / 1250) (161441 / 125000)
        (-5715517 / 97656250)).2
      convert h using 2; rw [S1_6_25]; apply Polynomial.funext; intro t
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring
    have hlc2 : S2_6_25.leadingCoeff = 6940457 / 25000000 := by
      have h := (quadratic_deg_lc (a₂ := 6940457 / 25000000) (by norm_num)
        (-1257027953 / 12500000000) (12437633529 / 1953125000000)).2
      convert h using 2; rw [S2_6_25]; apply Polynomial.funext; intro t
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring
    have hlc3 : S3_6_25.leadingCoeff = 828402768035302424 / 3763276825691328125 := by
      have h := (linear_deg_lc (a₁ := 828402768035302424 / 3763276825691328125) (by norm_num)
        (-14765205772420796408 / 470409603211416015625)).2
      convert h using 2; rw [S3_6_25]; apply Polynomial.funext; intro t
      simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C]; ring
    rw [hlc0, hlc1, hlc2, hlc3, c4_6_25]
    exact map_sign_five (sign_pos (by norm_num)) (sign_pos (by norm_num))
      (sign_pos (by norm_num)) (sign_pos (by norm_num)) (sign_pos (by norm_num))
  rw [card_pos_roots_of_sturm_signs (by unfold c4_6_25; norm_num) hP0 sturmSeq_P_6_25 _ _ he0 heinf]
  decide

/-! ### Exact Sturm chain for `ω = 3 / 10` -/

/-- First Sturm remainder `S₁ = P_{3/10}'`. -/
noncomputable def S1_3_10 : ℚ[X] :=
  C (4 : ℚ) * X ^ 3 - C (10113 / 1250 : ℚ) * X ^ 2 + C (1333057 / 625000 : ℚ) * X -
    C (267506531 / 1953125000 : ℚ)

/-- Second Sturm remainder `S₂ = -rem(S₀, S₁)` for `ω = 3 / 10`. -/
noncomputable def S2_3_10 : ℚ[X] :=
  C (20760353 / 25000000 : ℚ) * X ^ 2 - C (16048518991 / 62500000000 : ℚ) * X +
    C (898138390797 / 39062500000000 : ℚ)

/-- Third Sturm remainder `S₃ = -rem(S₁, S₂)` for `ω = 3 / 10`. -/
noncomputable def S3_3_10 : ℚ[X] :=
  C (130746946774951298 / 1346850802139403125 : ℚ) * X -
    C (88885671111913734677 / 1683563502674253906250 : ℚ)

/-- Terminal Sturm constant `S₄ = -rem(S₂, S₃)` for `ω = 3 / 10`. -/
def c4_3_10 : ℚ :=
  -(43059916805571817041269482125665152792844761641 /
    333882111151795852051197856872750078125000000000)

/-- Exact rational Sturm sequence of `P_{3/10}` has degrees `4, 3, 2, 1, 0` with nonzero terminal
constant `c4_3_10`. -/
theorem sturmSeq_P_3_10 :
    sturmSeq P_3_10 P_3_10.derivative =
      [P_3_10, S1_3_10, S2_3_10, S3_3_10, C c4_3_10] := by
  have hderiv : P_3_10.derivative = S1_3_10 := by
    rw [P_3_10_def, S1_3_10]
    apply Polynomial.funext; intro t
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_pow,
      derivative_X, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_zero]
    ring
  rw [hderiv]
  have hd0 : P_3_10.degree = (4 : WithBot ℕ) := by
    have h := (quartic_deg_lc (-3371 / 1250) (1333057 / 1250000) (-267506531 / 1953125000)
      (906531301 / 9765625000000)).1
    convert h using 2; rw [P_3_10_def]; apply Polynomial.funext; intro t
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring
  have hd1 : S1_3_10.degree = (3 : WithBot ℕ) := by
    have h := (cubic_deg_lc (a₃ := 4) (by norm_num) (-10113 / 1250) (1333057 / 625000)
      (-267506531 / 1953125000)).1
    convert h using 2; rw [S1_3_10]; apply Polynomial.funext; intro t
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring
  have hd2 : S2_3_10.degree = (2 : WithBot ℕ) := by
    have h := (quadratic_deg_lc (a₂ := 20760353 / 25000000) (by norm_num)
      (-16048518991 / 62500000000) (898138390797 / 39062500000000)).1
    convert h using 2; rw [S2_3_10]; apply Polynomial.funext; intro t
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring
  have hd3 : S3_3_10.degree = (1 : WithBot ℕ) := by
    have h := (linear_deg_lc (a₁ := 130746946774951298 / 1346850802139403125) (by norm_num)
      (-88885671111913734677 / 1683563502674253906250)).1
    convert h using 2; rw [S3_3_10]; apply Polynomial.funext; intro t
    simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C]; ring
  refine sturmSeq_of_quartic_chain (by unfold c4_3_10; norm_num) hd0 hd1 hd2 hd3
    (Q₁ := C (1 / 4 : ℚ) * X - C (3371 / 20000 : ℚ))
    (Q₂ := C (100000000 / 20760353 : ℚ) * X - C (3557048238140000 / 430992256684609 : ℚ))
    (Q₃ := C (8947551389039092506977 / 1045975574199610384000 : ℚ) * X +
      C (171567345965867164347728342347873533769299 /
        85473820454859738125106651359424020000000 : ℚ)) ?_ ?_ ?_
  · rw [P_3_10_def, S1_3_10, S2_3_10]; apply Polynomial.funext; intro t
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring
  · rw [S1_3_10, S2_3_10, S3_3_10]; apply Polynomial.funext; intro t
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring
  · rw [S2_3_10, S3_3_10, c4_3_10]; apply Polynomial.funext; intro t
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring

/-- `P_{3/10}` is separable (hence square-free). -/
theorem separable_P_3_10 : (PReal (3 / 10)).Separable := by
  have hlast : (sturmSeq P_3_10 P_3_10.derivative).getLast? = some (C c4_3_10) := by
    rw [sturmSeq_P_3_10]; rfl
  have hsepQ : P_3_10.Separable := separable_of_sturmSeq_last_C (by unfold c4_3_10; norm_num) hlast
  have hmap : PReal (3 / 10 : ℝ) = P_3_10.map (algebraMap ℚ ℝ) := by
    simpa [PRat_3_10] using PReal_eq_map_PRat (3 / 10)
  rw [hmap]
  exact hsepQ.map

/-- `P_{3/10}` has `2` distinct positive real roots (Sturm certificate: `V(0⁺) = 3`,
`V(+∞) = 1`). -/
theorem card_pos_roots_P_3_10 :
    ((PReal (3 / 10)).roots.toFinset.filter (0 < ·)).card = 2 := by
  have hmap : PReal (3 / 10 : ℝ) = P_3_10.map (algebraMap ℚ ℝ) := by
    simpa [PRat_3_10] using PReal_eq_map_PRat (3 / 10)
  rw [hmap]
  have hP0 : P_3_10 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun p : ℚ[X] ↦ p.eval 0) h
    rw [P_3_10_def] at h0
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_zero] at h0
    norm_num at h0
  have he0 : [P_3_10.eval 0, S1_3_10.eval 0, S2_3_10.eval 0, S3_3_10.eval 0, c4_3_10].map
      SignType.sign = [1, -1, 1, -1, -1] := by
    rw [P_3_10_def, S1_3_10, S2_3_10, S3_3_10, c4_3_10]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    exact map_sign_five (sign_pos (by norm_num)) (sign_neg (by norm_num))
      (sign_pos (by norm_num)) (sign_neg (by norm_num)) (sign_neg (by norm_num))
  have heinf : [P_3_10.leadingCoeff, S1_3_10.leadingCoeff, S2_3_10.leadingCoeff,
      S3_3_10.leadingCoeff, c4_3_10].map SignType.sign = [1, 1, 1, 1, -1] := by
    have hlc0 : P_3_10.leadingCoeff = 1 := by
      have h := (quartic_deg_lc (-3371 / 1250) (1333057 / 1250000) (-267506531 / 1953125000)
        (906531301 / 9765625000000)).2
      convert h using 2; rw [P_3_10_def]; apply Polynomial.funext; intro t
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring
    have hlc1 : S1_3_10.leadingCoeff = 4 := by
      have h := (cubic_deg_lc (a₃ := 4) (by norm_num) (-10113 / 1250) (1333057 / 625000)
        (-267506531 / 1953125000)).2
      convert h using 2; rw [S1_3_10]; apply Polynomial.funext; intro t
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring
    have hlc2 : S2_3_10.leadingCoeff = 20760353 / 25000000 := by
      have h := (quadratic_deg_lc (a₂ := 20760353 / 25000000) (by norm_num)
        (-16048518991 / 62500000000) (898138390797 / 39062500000000)).2
      convert h using 2; rw [S2_3_10]; apply Polynomial.funext; intro t
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring
    have hlc3 : S3_3_10.leadingCoeff = 130746946774951298 / 1346850802139403125 := by
      have h := (linear_deg_lc (a₁ := 130746946774951298 / 1346850802139403125) (by norm_num)
        (-88885671111913734677 / 1683563502674253906250)).2
      convert h using 2; rw [S3_3_10]; apply Polynomial.funext; intro t
      simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C]; ring
    rw [hlc0, hlc1, hlc2, hlc3, c4_3_10]
    exact map_sign_five (sign_pos (by norm_num)) (sign_pos (by norm_num))
      (sign_pos (by norm_num)) (sign_pos (by norm_num)) (sign_neg (by norm_num))
  rw [card_pos_roots_of_sturm_signs (by unfold c4_3_10; norm_num) hP0 sturmSeq_P_3_10 _ _ he0 heinf]
  decide

/-! ### Exact Sturm chain for `ω = 12 / 25` -/

/-- First Sturm remainder `S₁ = P_{12/25}'`. -/
noncomputable def S1_12_25 : ℚ[X] :=
  C (4 : ℚ) * X ^ 3 - C (4971 / 250 : ℚ) * X ^ 2 + C (5734597 / 625000 : ℚ) * X -
    C (194818069 / 244140625 : ℚ)

/-- Second Sturm remainder `S₂ = -rem(S₀, S₁)` for `ω = 12 / 25`. -/
noncomputable def S2_12_25 : ℚ[X] :=
  C (29715541 / 5000000 : ℚ) * X ^ 2 - C (200150611477 / 62500000000 : ℚ) * X +
    C (312865695621 / 976562500000 : ℚ)

/-- Third Sturm remainder `S₃ = -rem(S₁, S₂)` for `ω = 12 / 25`. -/
noncomputable def S3_12_25 : ℚ[X] :=
  C (300918048703776390872 / 507245735824150390625 : ℚ) * X -
    C (10000355556006007247288 / 63405716978018798828125 : ℚ)

/-- Terminal Sturm constant `S₄ = -rem(S₂, S₃)` for `ω = 12 / 25`. -/
def c4_12_25 : ℚ :=
  245281540440760879747183011310639875250459379370993 /
    2210734180558797364127825294453567502939062500000000

/-- Exact rational Sturm sequence of `P_{12/25}` has degrees `4, 3, 2, 1, 0` with nonzero terminal
constant `c4_12_25`. -/
theorem sturmSeq_P_12_25 :
    sturmSeq P_12_25 P_12_25.derivative =
      [P_12_25, S1_12_25, S2_12_25, S3_12_25, C c4_12_25] := by
  have hderiv : P_12_25.derivative = S1_12_25 := by
    rw [P_12_25_def, S1_12_25]
    apply Polynomial.funext; intro t
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_pow,
      derivative_X, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_zero]
    ring
  rw [hderiv]
  have hd0 : P_12_25.degree = (4 : WithBot ℕ) := by
    have h := (quartic_deg_lc (-1657 / 250) (5734597 / 1250000) (-194818069 / 244140625)
      (1243480589 / 122070312500)).1
    convert h using 2; rw [P_12_25_def]; apply Polynomial.funext; intro t
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring
  have hd1 : S1_12_25.degree = (3 : WithBot ℕ) := by
    have h := (cubic_deg_lc (a₃ := 4) (by norm_num) (-4971 / 250) (5734597 / 625000)
      (-194818069 / 244140625)).1
    convert h using 2; rw [S1_12_25]; apply Polynomial.funext; intro t
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring
  have hd2 : S2_12_25.degree = (2 : WithBot ℕ) := by
    have h := (quadratic_deg_lc (a₂ := 29715541 / 5000000) (by norm_num)
      (-200150611477 / 62500000000) (312865695621 / 976562500000)).1
    convert h using 2; rw [S2_12_25]; apply Polynomial.funext; intro t
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring
  have hd3 : S3_12_25.degree = (1 : WithBot ℕ) := by
    have h := (linear_deg_lc (a₁ := 300918048703776390872 / 507245735824150390625) (by norm_num)
      (-10000355556006007247288 / 63405716978018798828125)).1
    convert h using 2; rw [S3_12_25]; apply Polynomial.funext; intro t
    simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C]; ring
  refine sturmSeq_of_quartic_chain (by unfold c4_12_25; norm_num) hd0 hd1 hd2 hd3
    (Q₁ := C (1 / 4 : ℚ) * X - C (1657 / 4000 : ℚ))
    (Q₂ := C (20000000 / 29715541 : ℚ) * X - C (154945771050400 / 51941963348393 : ℚ))
    (Q₃ := C (192935442687458684451625 / 19258755117041689015808 : ℚ) * X -
      C (198108816129500202715903475656106841625533699 /
        72441337628550672027740579248654499936307200 : ℚ)) ?_ ?_ ?_
  · rw [P_12_25_def, S1_12_25, S2_12_25]; apply Polynomial.funext; intro t
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring
  · rw [S1_12_25, S2_12_25, S3_12_25]; apply Polynomial.funext; intro t
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring
  · rw [S2_12_25, S3_12_25, c4_12_25]; apply Polynomial.funext; intro t
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring

/-- `P_{12/25}` is separable (hence square-free). -/
theorem separable_P_12_25 : (PReal (12 / 25)).Separable := by
  have hlast : (sturmSeq P_12_25 P_12_25.derivative).getLast? = some (C c4_12_25) := by
    rw [sturmSeq_P_12_25]; rfl
  have hsepQ : P_12_25.Separable :=
    separable_of_sturmSeq_last_C (by unfold c4_12_25; norm_num) hlast
  have hmap : PReal (12 / 25 : ℝ) = P_12_25.map (algebraMap ℚ ℝ) := by
    simpa [PRat_12_25] using PReal_eq_map_PRat (12 / 25)
  rw [hmap]
  exact hsepQ.map

/-- `P_{12/25}` has `4` distinct positive real roots (Sturm certificate: `V(0⁺) = 4`,
`V(+∞) = 0`). -/
theorem card_pos_roots_P_12_25 :
    ((PReal (12 / 25)).roots.toFinset.filter (0 < ·)).card = 4 := by
  have hmap : PReal (12 / 25 : ℝ) = P_12_25.map (algebraMap ℚ ℝ) := by
    simpa [PRat_12_25] using PReal_eq_map_PRat (12 / 25)
  rw [hmap]
  have hP0 : P_12_25 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun p : ℚ[X] ↦ p.eval 0) h
    rw [P_12_25_def] at h0
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_zero] at h0
    norm_num at h0
  have he0 : [P_12_25.eval 0, S1_12_25.eval 0, S2_12_25.eval 0, S3_12_25.eval 0, c4_12_25].map
      SignType.sign = [1, -1, 1, -1, 1] := by
    rw [P_12_25_def, S1_12_25, S2_12_25, S3_12_25, c4_12_25]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    exact map_sign_five (sign_pos (by norm_num)) (sign_neg (by norm_num))
      (sign_pos (by norm_num)) (sign_neg (by norm_num)) (sign_pos (by norm_num))
  have heinf : [P_12_25.leadingCoeff, S1_12_25.leadingCoeff, S2_12_25.leadingCoeff,
      S3_12_25.leadingCoeff, c4_12_25].map SignType.sign = [1, 1, 1, 1, 1] := by
    have hlc0 : P_12_25.leadingCoeff = 1 := by
      have h := (quartic_deg_lc (-1657 / 250) (5734597 / 1250000) (-194818069 / 244140625)
        (1243480589 / 122070312500)).2
      convert h using 2; rw [P_12_25_def]; apply Polynomial.funext; intro t
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring
    have hlc1 : S1_12_25.leadingCoeff = 4 := by
      have h := (cubic_deg_lc (a₃ := 4) (by norm_num) (-4971 / 250) (5734597 / 625000)
        (-194818069 / 244140625)).2
      convert h using 2; rw [S1_12_25]; apply Polynomial.funext; intro t
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring
    have hlc2 : S2_12_25.leadingCoeff = 29715541 / 5000000 := by
      have h := (quadratic_deg_lc (a₂ := 29715541 / 5000000) (by norm_num)
        (-200150611477 / 62500000000) (312865695621 / 976562500000)).2
      convert h using 2; rw [S2_12_25]; apply Polynomial.funext; intro t
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring
    have hlc3 : S3_12_25.leadingCoeff = 300918048703776390872 / 507245735824150390625 := by
      have h := (linear_deg_lc (a₁ := 300918048703776390872 / 507245735824150390625) (by norm_num)
        (-10000355556006007247288 / 63405716978018798828125)).2
      convert h using 2; rw [S3_12_25]; apply Polynomial.funext; intro t
      simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C]; ring
    rw [hlc0, hlc1, hlc2, hlc3, c4_12_25]
    exact map_sign_five (sign_pos (by norm_num)) (sign_pos (by norm_num))
      (sign_pos (by norm_num)) (sign_pos (by norm_num)) (sign_pos (by norm_num))
  rw [card_pos_roots_of_sturm_signs (by unfold c4_12_25; norm_num) hP0 sturmSeq_P_12_25
    _ _ he0 heinf]
  decide

/-! ### Distinct real root counts (`8`, `4`, `8`) and membership claims -/

private lemma eval_PReal_zero_6_25 : (PReal (6 / 25)).eval 0 = 173989 / 976562500 := by
  have hmap : PReal (6 / 25 : ℝ) = P_6_25.map (algebraMap ℚ ℝ) := by
    simpa [PRat_6_25] using PReal_eq_map_PRat (6 / 25)
  rw [hmap, P_6_25_def]
  simp only [eval_map, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  norm_num

private lemma eval_PReal_zero_3_10 : (PReal (3 / 10)).eval 0 = 906531301 / 9765625000000 := by
  have hmap : PReal (3 / 10 : ℝ) = P_3_10.map (algebraMap ℚ ℝ) := by
    simpa [PRat_3_10] using PReal_eq_map_PRat (3 / 10)
  rw [hmap, P_3_10_def]
  simp only [eval_map, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  norm_num

private lemma eval_PReal_zero_12_25 : (PReal (12 / 25)).eval 0 = 1243480589 / 122070312500 := by
  have hmap : PReal (12 / 25 : ℝ) = P_12_25.map (algebraMap ℚ ℝ) := by
    simpa [PRat_12_25] using PReal_eq_map_PRat (12 / 25)
  rw [hmap, P_12_25_def]
  simp only [eval_map, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  norm_num

/-- `A_{6/25}` has exactly `8` distinct real zeros. -/
theorem ncard_real_zeros_A_6_25 :
    Set.ncard {x : ℝ | (A (6 / 25)).eval (x : ℂ) = 0} = 8 := by
  rw [A_eq_map_AReal, ncard_real_zeros_eq_card_roots_toFinset (AReal_ne_zero _), AReal_def,
    card_roots_toFinset_comp_X_sq (PReal_ne_zero _) (by rw [eval_PReal_zero_6_25]; norm_num),
    card_pos_roots_P_6_25]

/-- `A_{3/10}` has exactly `4` distinct real zeros. -/
theorem ncard_real_zeros_A_3_10 :
    Set.ncard {x : ℝ | (A (3 / 10)).eval (x : ℂ) = 0} = 4 := by
  rw [A_eq_map_AReal, ncard_real_zeros_eq_card_roots_toFinset (AReal_ne_zero _), AReal_def,
    card_roots_toFinset_comp_X_sq (PReal_ne_zero _) (by rw [eval_PReal_zero_3_10]; norm_num),
    card_pos_roots_P_3_10]

/-- `A_{12/25}` has exactly `8` distinct real zeros. -/
theorem ncard_real_zeros_A_12_25 :
    Set.ncard {x : ℝ | (A (12 / 25)).eval (x : ℂ) = 0} = 8 := by
  rw [A_eq_map_AReal, ncard_real_zeros_eq_card_roots_toFinset (AReal_ne_zero _), AReal_def,
    card_roots_toFinset_comp_X_sq (PReal_ne_zero _) (by rw [eval_PReal_zero_12_25]; norm_num),
    card_pos_roots_P_12_25]

/-- `6 / 25 ∈ ΩF`: all eight zeros of `A_{6/25}` are real. -/
theorem mem_ΩF_6_25 : (6 / 25 : ℝ) ∈ ΩF := by
  rw [mem_ΩF]
  refine ⟨by norm_num, ?_⟩
  rw [A_eq_map_AReal, all_complex_zeros_real_iff_splits (AReal_ne_zero _),
    Polynomial.splits_iff_card_roots]
  have hcard : (AReal (6 / 25)).roots.toFinset.card = 8 := by
    rw [AReal_def, card_roots_toFinset_comp_X_sq (PReal_ne_zero _)
      (by rw [eval_PReal_zero_6_25]; norm_num), card_pos_roots_P_6_25]
  have hle1 : (AReal (6 / 25)).roots.toFinset.card ≤ (AReal (6 / 25)).roots.card :=
    Multiset.toFinset_card_le _
  have hle2 : (AReal (6 / 25)).roots.card ≤ (AReal (6 / 25)).natDegree := Polynomial.card_roots' _
  rw [AReal_natDegree] at hle2 ⊢
  omega

/-- `3 / 10 ∉ ΩF`: `A_{3/10}` is square-free of degree `8` with only `4` real zeros. -/
theorem not_mem_ΩF_3_10 : (3 / 10 : ℝ) ∉ ΩF := by
  rw [mem_ΩF]
  rintro ⟨_, hall⟩
  rw [A_eq_map_AReal, all_complex_zeros_real_iff_splits (AReal_ne_zero _),
    Polynomial.splits_iff_card_roots] at hall
  have hsep : (AReal (3 / 10)).Separable := by
    rw [AReal_def]
    exact separable_comp_X_sq separable_P_3_10 (by rw [eval_PReal_zero_3_10]; norm_num)
  have hnodup : (AReal (3 / 10)).roots.Nodup := Polynomial.nodup_roots hsep
  have hcard : (AReal (3 / 10)).roots.toFinset.card = 4 := by
    rw [AReal_def, card_roots_toFinset_comp_X_sq (PReal_ne_zero _)
      (by rw [eval_PReal_zero_3_10]; norm_num), card_pos_roots_P_3_10]
  rw [Multiset.toFinset_card_of_nodup hnodup] at hcard
  rw [AReal_natDegree] at hall
  omega

/-- `12 / 25 ∈ ΩF`: all eight zeros of `A_{12/25}` are real. -/
theorem mem_ΩF_12_25 : (12 / 25 : ℝ) ∈ ΩF := by
  rw [mem_ΩF]
  refine ⟨by norm_num, ?_⟩
  rw [A_eq_map_AReal, all_complex_zeros_real_iff_splits (AReal_ne_zero _),
    Polynomial.splits_iff_card_roots]
  have hcard : (AReal (12 / 25)).roots.toFinset.card = 8 := by
    rw [AReal_def, card_roots_toFinset_comp_X_sq (PReal_ne_zero _)
      (by rw [eval_PReal_zero_12_25]; norm_num), card_pos_roots_P_12_25]
  have hle1 : (AReal (12 / 25)).roots.toFinset.card ≤ (AReal (12 / 25)).roots.card :=
    Multiset.toFinset_card_le _
  have hle2 : (AReal (12 / 25)).roots.card ≤ (AReal (12 / 25)).natDegree := Polynomial.card_roots' _
  rw [AReal_natDegree] at hle2 ⊢
  omega

end Papers.arxiv_2608_19240
