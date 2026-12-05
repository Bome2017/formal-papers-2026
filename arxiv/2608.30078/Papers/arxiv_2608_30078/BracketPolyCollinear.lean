module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalid Younis, "Sets whose differences
   avoid a bracket quadratic", arXiv:2608.30078, https://arxiv.org/abs/2608.30078. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30078.APPartition
public import Papers.arxiv_2608_30078.BinomialPoly
public import Papers.arxiv_2608_30078.BracketPolyDichotomy
public import Papers.arxiv_2608_30078.BracketPolyEquid
public import Papers.arxiv_2608_30078.BracketPolyMajorArcs
public import Papers.arxiv_2608_30078.Defs
public import Papers.arxiv_2608_30078.HeisenbergNilmanifolds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Collinear Bracket Polynomial Major- and Minor-Arc Estimates: Lemma 7.4

Major- and minor-arc exponential-sum estimates for general bracket polynomials
$P(n) - Q(n)\lfloor R(n)\rfloor$ in the collinear square-root-of-rational regime
($R = \beta Q$ with $\beta \in \mathbb{R} \setminus \mathbb{Q}$, $\beta^2 \in \mathbb{Q}$, and
$P = f Q / g$) from Section 7.3 of Khalid Younis,
*Sets whose differences avoid a bracket quadratic* (`arXiv:2608.30078`), proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.30078».bracketCollinearCharAvg`: double modular character average over
  $j \pmod{h q}$ and $m \pmod{2 g q}$ in Lemma 7.4 (`main.tex:877`).
* `Papers.«arxiv-2608.30078».bracketCollinearFresnelInt`: shifted Fresnel integral
  $\int_0^1 e(\frac{b}{2q}(x + \frac{f}{g})^2)\,dx$ in Lemma 7.4 (`main.tex:877`).
* `Papers.«arxiv-2608.30078».major_arc_asymp_bracket_collinear`: **Lemma 7.4** major-arc
  asymptotic with threshold $X_0$ and error constant $C$ depending only on $(P, Q, R)$
  (independent of the choices of $f, g, h$).
* `Papers.«arxiv-2608.30078».major_minor_arc_bracket_collinear`: **Lemma 7.4** (unlabelled
  collinear major/minor-arc dichotomy, `main.tex:873-913`).

## Source correspondence

* `main.tex` (`arXiv:2608.30078`):
  - Section 7.3 (Lemma "Major and minor arc estimates for bracket polynomials, III", lines
    871–913): `bracketCollinearCharAvg`, `bracketCollinearFresnelInt`,
    `major_arc_asymp_bracket_collinear`, `major_minor_arc_bracket_collinear`.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_30078

/-! ### Section 1: Character Average, Fresnel Integral, and Periodicity Invariance -/

/-- Double modular character average appearing on major arcs in Lemma 7.4 (`main.tex:877`):
$\mathbb{E}_{j \bmod hq} \mathbb{E}_{m \bmod 2gq}
e(\frac{a}{q} P(j) - \frac{a}{q} Q(j) m - \frac{b}{2q} R(j)^2 -
\frac{b}{2q}(m - \frac{f}{g})^2)$. -/
noncomputable def bracketCollinearCharAvg (P Q : Polynomial ℚ) (R : Polynomial ℝ)
    (a b f : ℤ) (q g h : ℕ) : ℂ :=
  ((h * q : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (h * q),
    ((2 * g * q : ℕ) : ℂ)⁻¹ * ∑ m ∈ Finset.range (2 * g * q),
      e ((a : ℝ) / (q : ℝ) * (P.map (algebraMap ℚ ℝ)).eval (j : ℝ) -
        (a : ℝ) / (q : ℝ) * (Q.map (algebraMap ℚ ℝ)).eval (j : ℝ) * (m : ℝ) -
        (b : ℝ) / (2 * (q : ℝ)) * (R.eval (j : ℝ)) ^ 2 -
        (b : ℝ) / (2 * (q : ℝ)) * ((m : ℝ) - (f : ℝ) / (g : ℝ)) ^ 2)

/-- Unfolding lemma for `bracketCollinearCharAvg`. -/
lemma bracketCollinearCharAvg_def (P Q : Polynomial ℚ) (R : Polynomial ℝ)
    (a b f : ℤ) (q g h : ℕ) :
    bracketCollinearCharAvg P Q R a b f q g h =
      ((h * q : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (h * q),
        ((2 * g * q : ℕ) : ℂ)⁻¹ * ∑ m ∈ Finset.range (2 * g * q),
          e ((a : ℝ) / (q : ℝ) * (P.map (algebraMap ℚ ℝ)).eval (j : ℝ) -
            (a : ℝ) / (q : ℝ) * (Q.map (algebraMap ℚ ℝ)).eval (j : ℝ) * (m : ℝ) -
            (b : ℝ) / (2 * (q : ℝ)) * (R.eval (j : ℝ)) ^ 2 -
            (b : ℝ) / (2 * (q : ℝ)) * ((m : ℝ) - (f : ℝ) / (g : ℝ)) ^ 2) := by rfl

/-- Shifted Fresnel integral $\int_0^1 e(\frac{b}{2q}(x + \frac{f}{g})^2)\,dx$ appearing on
major arcs in Lemma 7.4 (`main.tex:877`). -/
noncomputable def bracketCollinearFresnelInt (b f : ℤ) (q g : ℕ) : ℂ :=
  ∫ x in (0 : ℝ)..1, e ((b : ℝ) / (2 * (q : ℝ)) * (x + (f : ℝ) / (g : ℝ)) ^ 2)

/-- Unfolding lemma for `bracketCollinearFresnelInt`. -/
lemma bracketCollinearFresnelInt_def (b f : ℤ) (q g : ℕ) :
    bracketCollinearFresnelInt b f q g =
      ∫ x in (0 : ℝ)..1, e ((b : ℝ) / (2 * (q : ℝ)) * (x + (f : ℝ) / (g : ℝ)) ^ 2) := by rfl

private lemma collinear_m_summand_periodic {P Q : Polynomial ℚ} {R : Polynomial ℝ}
    (hQint : IsIntValuedPoly Q) {q g : ℕ} (hq : 1 ≤ q) (hg : 1 ≤ g)
    (a b f : ℤ) (j m : ℕ) :
    e ((a : ℝ) / (q : ℝ) * (P.map (algebraMap ℚ ℝ)).eval (j : ℝ) -
        (a : ℝ) / (q : ℝ) * (Q.map (algebraMap ℚ ℝ)).eval (j : ℝ) * ((m + 2 * g * q : ℕ) : ℝ) -
        (b : ℝ) / (2 * (q : ℝ)) * (R.eval (j : ℝ)) ^ 2 -
        (b : ℝ) / (2 * (q : ℝ)) * (((m + 2 * g * q : ℕ) : ℝ) - (f : ℝ) / (g : ℝ)) ^ 2) =
      e ((a : ℝ) / (q : ℝ) * (P.map (algebraMap ℚ ℝ)).eval (j : ℝ) -
        (a : ℝ) / (q : ℝ) * (Q.map (algebraMap ℚ ℝ)).eval (j : ℝ) * (m : ℝ) -
        (b : ℝ) / (2 * (q : ℝ)) * (R.eval (j : ℝ)) ^ 2 -
        (b : ℝ) / (2 * (q : ℝ)) * ((m : ℝ) - (f : ℝ) / (g : ℝ)) ^ 2) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hg0 : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set qj : ℤ := intValPoly Q hQint (j : ℤ)
  have hQj : (Q.map (algebraMap ℚ ℝ)).eval (j : ℝ) = (qj : ℝ) :=
    (intValPoly_cast_real hQint (j : ℤ)).symm
  rw [hQj, show (a : ℝ) / (q : ℝ) * (P.map (algebraMap ℚ ℝ)).eval (j : ℝ) -
      (a : ℝ) / (q : ℝ) * (qj : ℝ) * ((m + 2 * g * q : ℕ) : ℝ) -
      (b : ℝ) / (2 * (q : ℝ)) * (R.eval (j : ℝ)) ^ 2 -
      (b : ℝ) / (2 * (q : ℝ)) * (((m + 2 * g * q : ℕ) : ℝ) - (f : ℝ) / (g : ℝ)) ^ 2 =
    ((a : ℝ) / (q : ℝ) * (P.map (algebraMap ℚ ℝ)).eval (j : ℝ) -
      (a : ℝ) / (q : ℝ) * (qj : ℝ) * (m : ℝ) -
      (b : ℝ) / (2 * (q : ℝ)) * (R.eval (j : ℝ)) ^ 2 -
      (b : ℝ) / (2 * (q : ℝ)) * ((m : ℝ) - (f : ℝ) / (g : ℝ)) ^ 2) +
    (((-2 * a * (g : ℤ) * qj -
      b * (g : ℤ) * (2 * (m : ℤ) + 2 * (g : ℤ) * (q : ℤ)) + 2 * b * f : ℤ) : ℝ)) by
    push_cast; field_simp [hq0, hg0]; ring, e_add_int]

private lemma collinear_j_inner_periodic {P Q : Polynomial ℚ} {R : Polynomial ℝ}
    {S : Polynomial ℚ} {h q g : ℕ}
    (hhP : HasIntClearingDen h P) (hhQ : HasIntClearingDen h Q) (hhS : HasIntClearingDen h S)
    (hS_eq : S.map (algebraMap ℚ ℝ) = Polynomial.C (1 / 2 : ℝ) * R ^ 2)
    (hq : 1 ≤ q) (hg : 1 ≤ g) (a b f : ℤ) (j : ℕ) :
    (((2 * g * q : ℕ) : ℂ)⁻¹ * ∑ m ∈ Finset.range (2 * g * q),
        e ((a : ℝ) / (q : ℝ) * (P.map (algebraMap ℚ ℝ)).eval ((j + h * q : ℕ) : ℝ) -
          (a : ℝ) / (q : ℝ) * (Q.map (algebraMap ℚ ℝ)).eval ((j + h * q : ℕ) : ℝ) * (m : ℝ) -
          (b : ℝ) / (2 * (q : ℝ)) * (R.eval ((j + h * q : ℕ) : ℝ)) ^ 2 -
          (b : ℝ) / (2 * (q : ℝ)) * ((m : ℝ) - (f : ℝ) / (g : ℝ)) ^ 2)) =
      (((2 * g * q : ℕ) : ℂ)⁻¹ * ∑ m ∈ Finset.range (2 * g * q),
        e ((a : ℝ) / (q : ℝ) * (P.map (algebraMap ℚ ℝ)).eval (j : ℝ) -
          (a : ℝ) / (q : ℝ) * (Q.map (algebraMap ℚ ℝ)).eval (j : ℝ) * (m : ℝ) -
          (b : ℝ) / (2 * (q : ℝ)) * (R.eval (j : ℝ)) ^ 2 -
          (b : ℝ) / (2 * (q : ℝ)) * ((m : ℝ) - (f : ℝ) / (g : ℝ)) ^ 2)) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have _ := hg
  obtain ⟨mP, hmP⟩ := exists_int_sub_div_of_hasIntClearingDen hhP hq (j : ℤ)
  obtain ⟨mQ, hmQ⟩ := exists_int_sub_div_of_hasIntClearingDen hhQ hq (j : ℤ)
  obtain ⟨mS, hmS⟩ := exists_int_sub_div_of_hasIntClearingDen hhS hq (j : ℤ)
  have hPdiff : (P.map (algebraMap ℚ ℝ)).eval ((j + h * q : ℕ) : ℝ) =
      (P.map (algebraMap ℚ ℝ)).eval (j : ℝ) + (mP : ℝ) * (q : ℝ) := by
    have := (div_eq_iff hq0).mp hmP; push_cast at this ⊢; linarith
  have hQdiff : (Q.map (algebraMap ℚ ℝ)).eval ((j + h * q : ℕ) : ℝ) =
      (Q.map (algebraMap ℚ ℝ)).eval (j : ℝ) + (mQ : ℝ) * (q : ℝ) := by
    have := (div_eq_iff hq0).mp hmQ; push_cast at this ⊢; linarith
  have hR2diff : (R.eval ((j + h * q : ℕ) : ℝ)) ^ 2 =
      (R.eval (j : ℝ)) ^ 2 + 2 * (mS : ℝ) * (q : ℝ) := by
    have h1 := (div_eq_iff hq0).mp hmS
    rw [hS_eq] at h1
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Int.cast_natCast,
      Int.cast_add] at h1
    push_cast at h1 ⊢; linarith
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hPdiff, hQdiff, hR2diff, show (a : ℝ) / (q : ℝ) *
      ((P.map (algebraMap ℚ ℝ)).eval (j : ℝ) + (mP : ℝ) * (q : ℝ)) -
      (a : ℝ) / (q : ℝ) * ((Q.map (algebraMap ℚ ℝ)).eval (j : ℝ) + (mQ : ℝ) * (q : ℝ)) * (m : ℝ) -
      (b : ℝ) / (2 * (q : ℝ)) * ((R.eval (j : ℝ)) ^ 2 + 2 * (mS : ℝ) * (q : ℝ)) -
      (b : ℝ) / (2 * (q : ℝ)) * ((m : ℝ) - (f : ℝ) / (g : ℝ)) ^ 2 =
    ((a : ℝ) / (q : ℝ) * (P.map (algebraMap ℚ ℝ)).eval (j : ℝ) -
      (a : ℝ) / (q : ℝ) * (Q.map (algebraMap ℚ ℝ)).eval (j : ℝ) * (m : ℝ) -
      (b : ℝ) / (2 * (q : ℝ)) * (R.eval (j : ℝ)) ^ 2 -
      (b : ℝ) / (2 * (q : ℝ)) * ((m : ℝ) - (f : ℝ) / (g : ℝ)) ^ 2) +
    (((a * mP - a * mQ * (m : ℤ) - b * mS : ℤ) : ℝ)) by
    push_cast; field_simp [hq0]; ring, e_add_int]

private lemma bracketCollinear_double_eq {P Q : Polynomial ℚ} {R : Polynomial ℝ}
    {S : Polynomial ℚ} {h q g : ℕ}
    (hQint : IsIntValuedPoly Q)
    (hhP : HasIntClearingDen h P) (hhQ : HasIntClearingDen h Q) (hhS : HasIntClearingDen h S)
    (hS_eq : S.map (algebraMap ℚ ℝ) = Polynomial.C (1 / 2 : ℝ) * R ^ 2)
    (hq : 1 ≤ q) (hg : 1 ≤ g) (hh : 1 ≤ h) (a b f : ℤ) :
    bracketCollinearCharAvg P Q R (2 * a) (2 * b) f (2 * q) g h *
        bracketCollinearFresnelInt (2 * b) f (2 * q) g =
      bracketCollinearCharAvg P Q R a b f q g h *
        bracketCollinearFresnelInt b f q g := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2a : ((2 * a : ℤ) : ℝ) / ((2 * q : ℕ) : ℝ) = (a : ℝ) / (q : ℝ) := by
    push_cast; field_simp [hq0]
  have h2b : ((2 * b : ℤ) : ℝ) / (2 * ((2 * q : ℕ) : ℝ)) = (b : ℝ) / (2 * (q : ℝ)) := by
    push_cast; field_simp [hq0]
  have hfr : bracketCollinearFresnelInt (2 * b) f (2 * q) g =
      bracketCollinearFresnelInt b f q g := by
    simp only [bracketCollinearFresnelInt_def, h2b]
  have hch : bracketCollinearCharAvg P Q R (2 * a) (2 * b) f (2 * q) g h =
      bracketCollinearCharAvg P Q R a b f q g h := by
    simp only [bracketCollinearCharAvg_def, h2a, h2b]
    have hm_per (j : ℕ) :
        ((2 * g * (2 * q) : ℕ) : ℂ)⁻¹ * ∑ m ∈ Finset.range (2 * g * (2 * q)),
          e ((a : ℝ) / (q : ℝ) * (P.map (algebraMap ℚ ℝ)).eval (j : ℝ) -
            (a : ℝ) / (q : ℝ) * (Q.map (algebraMap ℚ ℝ)).eval (j : ℝ) * (m : ℝ) -
            (b : ℝ) / (2 * (q : ℝ)) * (R.eval (j : ℝ)) ^ 2 -
            (b : ℝ) / (2 * (q : ℝ)) * ((m : ℝ) - (f : ℝ) / (g : ℝ)) ^ 2) =
        ((2 * g * q : ℕ) : ℂ)⁻¹ * ∑ m ∈ Finset.range (2 * g * q),
          e ((a : ℝ) / (q : ℝ) * (P.map (algebraMap ℚ ℝ)).eval (j : ℝ) -
            (a : ℝ) / (q : ℝ) * (Q.map (algebraMap ℚ ℝ)).eval (j : ℝ) * (m : ℝ) -
            (b : ℝ) / (2 * (q : ℝ)) * (R.eval (j : ℝ)) ^ 2 -
            (b : ℝ) / (2 * (q : ℝ)) * ((m : ℝ) - (f : ℝ) / (g : ℝ)) ^ 2) := by
      rw [show 2 * g * (2 * q) = 2 * (2 * g * q) by ring]
      exact avg_range_mul_eq_of_periodic (Nat.mul_pos (Nat.mul_pos two_pos hg) hq) (by norm_num)
        (collinear_m_summand_periodic hQint hq hg a b f j)
    simp_rw [hm_per]
    rw [show h * (2 * q) = 2 * (h * q) by ring]
    exact avg_range_mul_eq_of_periodic (Nat.mul_pos hh hq) (by norm_num)
      (collinear_j_inner_periodic hhP hhQ hhS hS_eq hq hg a b f)
  rw [hch, hfr]

private lemma bracketCollinear_params_eq {P Q : Polynomial ℚ} {R : Polynomial ℝ}
    {S : Polynomial ℚ} {q g₀ h₀ g h : ℕ} {f₀ f : ℤ}
    (hQint : IsIntValuedPoly Q)
    (hh₀P : HasIntClearingDen h₀ P) (hh₀Q : HasIntClearingDen h₀ Q)
    (hh₀S : HasIntClearingDen h₀ S)
    (hhP : HasIntClearingDen h P) (hhQ : HasIntClearingDen h Q)
    (hhS : HasIntClearingDen h S)
    (hS_eq : S.map (algebraMap ℚ ℝ) = Polynomial.C (1 / 2 : ℝ) * R ^ 2)
    (hq : 1 ≤ q) (hg₀ : 1 ≤ g₀) (hh₀ : 1 ≤ h₀) (hg : 1 ≤ g) (hh : 1 ≤ h)
    (hfg : (f₀ : ℝ) / (g₀ : ℝ) = (f : ℝ) / (g : ℝ)) (a b : ℤ) :
    bracketCollinearCharAvg P Q R a b f₀ q g₀ h₀ *
        bracketCollinearFresnelInt b f₀ q g₀ =
      bracketCollinearCharAvg P Q R a b f q g h *
        bracketCollinearFresnelInt b f q g := by
  have hfr : bracketCollinearFresnelInt b f₀ q g₀ = bracketCollinearFresnelInt b f q g := by
    simp only [bracketCollinearFresnelInt_def, hfg]
  have hch : bracketCollinearCharAvg P Q R a b f₀ q g₀ h₀ =
      bracketCollinearCharAvg P Q R a b f q g h := by
    simp only [bracketCollinearCharAvg_def, hfg]
    have hm_eq (j : ℕ) :
        ((2 * g₀ * q : ℕ) : ℂ)⁻¹ * ∑ m ∈ Finset.range (2 * g₀ * q),
          e ((a : ℝ) / (q : ℝ) * (P.map (algebraMap ℚ ℝ)).eval (j : ℝ) -
            (a : ℝ) / (q : ℝ) * (Q.map (algebraMap ℚ ℝ)).eval (j : ℝ) * (m : ℝ) -
            (b : ℝ) / (2 * (q : ℝ)) * (R.eval (j : ℝ)) ^ 2 -
            (b : ℝ) / (2 * (q : ℝ)) * ((m : ℝ) - (f : ℝ) / (g : ℝ)) ^ 2) =
        ((2 * g * q : ℕ) : ℂ)⁻¹ * ∑ m ∈ Finset.range (2 * g * q),
          e ((a : ℝ) / (q : ℝ) * (P.map (algebraMap ℚ ℝ)).eval (j : ℝ) -
            (a : ℝ) / (q : ℝ) * (Q.map (algebraMap ℚ ℝ)).eval (j : ℝ) * (m : ℝ) -
            (b : ℝ) / (2 * (q : ℝ)) * (R.eval (j : ℝ)) ^ 2 -
            (b : ℝ) / (2 * (q : ℝ)) * ((m : ℝ) - (f : ℝ) / (g : ℝ)) ^ 2) := by
      refine avg_range_eq_of_two_periods
        (Nat.mul_pos (Nat.mul_pos two_pos hg₀) hq)
        (Nat.mul_pos (Nat.mul_pos two_pos hg) hq)
        (fun m ↦ by
          have h1 := collinear_m_summand_periodic (P := P) (R := R) hQint hq hg₀ a b f₀ j m
          rwa [hfg] at h1)
        (collinear_m_summand_periodic hQint hq hg a b f j)
    simp_rw [hm_eq]
    exact avg_range_eq_of_two_periods (Nat.mul_pos hh₀ hq) (Nat.mul_pos hh hq)
      (collinear_j_inner_periodic hh₀P hh₀Q hh₀S hS_eq hq hg a b f)
      (collinear_j_inner_periodic hhP hhQ hhS hS_eq hq hg a b f)
  rw [hch, hfr]

/-! ### Section 2: Lemma 7.4 Major-Arc Asymptotic and Full Dichotomy -/

/-- **Lemma 7.4 (Major-arc asymptotic in the collinear regime)** (`main.tex:873-913`):
when $R = \beta Q$ with $\beta \in \mathbb{R} \setminus \mathbb{Q}$, $\beta^2 \in \mathbb{Q}$, and
$P = f Q / g$, on any major arc $\theta = (a + b\beta)/q + t$ with
$1 \le q \le C_q (3/\delta_1)^{\mathrm{bracketExp1}}$,
$|b| \le C_q (3/\delta_1)^{\mathrm{bracketExp1}}$, and
$|t| \le C_t (2/\delta_2)^{\mathrm{bracketExp2}} X^{-2U}$, the bracket polynomial average
equals `bracketCollinearCharAvg P Q R a b f q g h * bracketCollinearFresnelInt b f q g *
bracketOscInt P Q R t X` up to $O(\delta_2^{-(\mathrm{bracketExp2}+1)} \delta_3^{1/2})$,
uniformly in $(f, g, h)$. -/
theorem major_arc_asymp_bracket_collinear
    {P Q : Polynomial ℚ} {R : Polynomial ℝ} {U : ℕ} {β μ' κ₁ κ₂ κ₃ C_q C_t : ℝ}
    (hU : U = Q.natDegree) (hU1 : 1 ≤ U) (hQ0 : Q.eval 0 = 0)
    (hQint : IsIntValuedPoly Q) (hβ_irr : Irrational β) (hβ2_rat : ∃ r : ℚ, β ^ 2 = r)
    (hR_eq : R = Polynomial.C β * Q.map (algebraMap ℚ ℝ))
    (hPQ_col : ∃ (f₀ : ℤ) (g₀ : ℕ), 1 ≤ g₀ ∧ P = Polynomial.C ((f₀ : ℚ) / (g₀ : ℚ)) * Q)
    (hμ'1 : 1 ≤ μ')
    (hμ'R : ∀ k : ℕ, TauCeti.irrationalityExponent (R.coeff k) ≤ ENNReal.ofReal μ')
    (hκ : IsBracketKappa U U κ₁ κ₂ κ₃) (hCq : 0 < C_q) (hCt : 0 < C_t) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ∀ (f : ℤ) (g h : ℕ), 1 ≤ g → 1 ≤ h →
        P = Polynomial.C ((f : ℚ) / (g : ℚ)) * Q →
        HasIntClearingDen h P → HasIntClearingDen h Q →
        (∀ k : ℕ, ∃ m : ℤ, (h : ℝ) * (R ^ 2).coeff k / 2 = (m : ℝ)) →
        ∀ (a b : ℤ) (q : ℕ) (t : ℝ),
          let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ')
          let δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ')
          let δ₃ : ℝ := (X : ℝ) ^ (-κ₃ / μ')
          1 ≤ q → (q : ℝ) ≤ C_q * (3 / δ₁) ^ bracketExp1 U U →
          |(b : ℝ)| ≤ C_q * (3 / δ₁) ^ bracketExp1 U U →
          |t| ≤ C_t * (2 / δ₂) ^ bracketExp2 U U / (X : ℝ) ^ (2 * U) →
          ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
              e ((((a : ℝ) + (b : ℝ) * β) / (q : ℝ) + t) *
                ((P.map (algebraMap ℚ ℝ)).eval (n : ℝ) -
                  (Q.map (algebraMap ℚ ℝ)).eval (n : ℝ) * (⌊R.eval (n : ℝ)⌋ : ℝ))) -
            bracketCollinearCharAvg P Q R a b f q g h *
              bracketCollinearFresnelInt b f q g * bracketOscInt P Q R t X‖ ≤
            C * δ₂ ^ (-((bracketExp2 U U + 1 : ℕ) : ℝ)) * Real.sqrt δ₃ := by
  let PR := P.map (algebraMap ℚ ℝ)
  let QR := Q.map (algebraMap ℚ ℝ)
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hU; omega
  have hR_deg : U = R.natDegree := by
    rw [hR_eq, Polynomial.natDegree_C_mul hβ_irr.ne_zero,
      Polynomial.natDegree_map_eq_of_injective (RingHom.injective _) Q, hU]
  have hR0 : R.eval 0 = 0 := by
    rw [hR_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero_map, hQ0, map_zero,
      mul_zero]
  have hR_not_rat : NotRatPoly R := (notRatPoly_iff_exists_irrational_coeff _).mpr ⟨U, by
    rw [hR_eq, Polynomial.coeff_C_mul, Polynomial.coeff_map, eq_ratCast]
    have hqU_c : Q.coeff U ≠ 0 := by rw [hU]; exact Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
    rintro ⟨r, hr⟩
    exact hβ_irr ⟨r / Q.coeff U, by push_cast; rw [hr]; field_simp [Rat.cast_ne_zero.mpr hqU_c]⟩⟩
  obtain ⟨rβ, hrβ⟩ := hβ2_rat
  let S : Polynomial ℚ := Polynomial.C (rβ / 2) * Q ^ 2
  have hS_eq : S.map (algebraMap ℚ ℝ) = Polynomial.C (1 / 2 : ℝ) * R ^ 2 := by
    dsimp only [S]
    rw [hR_eq, mul_pow, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, eq_ratCast,
      Rat.cast_div, Rat.cast_ofNat, ← hrβ, ← Polynomial.C_pow]
    ext k; simp only [Polynomial.coeff_C_mul]; ring
  obtain ⟨f₀, g₀, hg₀1, hPQ₀⟩ := hPQ_col
  have hPdeg : P.natDegree ≤ U := by
    rw [hPQ₀]; exact (Polynomial.natDegree_C_mul_le _ _).trans hU.symm.le
  have hPRdeg : PR.natDegree ≤ U := Polynomial.natDegree_map_le.trans hPdeg
  have hQRdeg : QR.natDegree ≤ U := Polynomial.natDegree_map_le.trans hU.symm.le
  rcases (isBracketKappa_iff U U _ _ _).mp hκ with ⟨hκ₁, _, hκ₃, _, _, _, _, h13, _⟩
  obtain ⟨hP_d, hhP_d⟩ := exists_hasIntClearingDen P
  obtain ⟨hQ_d, hhQ_d⟩ := exists_hasIntClearingDen Q
  obtain ⟨hS_d, hhS_d⟩ := exists_hasIntClearingDen S
  set h₀ : ℕ := hP_d * hQ_d * hS_d
  have hhP_d1 : 1 ≤ hP_d := ((hasIntClearingDen_iff _ _).mp hhP_d).1
  have hhQ_d1 : 1 ≤ hQ_d := ((hasIntClearingDen_iff _ _).mp hhQ_d).1
  have hhS_d1 : 1 ≤ hS_d := ((hasIntClearingDen_iff _ _).mp hhS_d).1
  have hh₀1 : 1 ≤ h₀ := Nat.mul_pos (Nat.mul_pos hhP_d1 hhQ_d1) hhS_d1
  have hh₀P : HasIntClearingDen h₀ P := (hasIntClearingDen_iff _ _).mpr ⟨hh₀1, fun k ↦ by
    obtain ⟨m, hm⟩ := ((hasIntClearingDen_iff _ _).mp hhP_d).2 k
    exact ⟨m * ((hQ_d * hS_d : ℕ) : ℤ), by
      dsimp only [h₀]; push_cast; linear_combination (hQ_d : ℚ) * (hS_d : ℚ) * hm⟩⟩
  have hh₀Q : HasIntClearingDen h₀ Q := (hasIntClearingDen_iff _ _).mpr ⟨hh₀1, fun k ↦ by
    obtain ⟨m, hm⟩ := ((hasIntClearingDen_iff _ _).mp hhQ_d).2 k
    exact ⟨((hP_d * hS_d : ℕ) : ℤ) * m, by
      dsimp only [h₀]; push_cast; linear_combination (hP_d : ℚ) * (hS_d : ℚ) * hm⟩⟩
  have hh₀S : HasIntClearingDen h₀ S := (hasIntClearingDen_iff _ _).mpr ⟨hh₀1, fun k ↦ by
    obtain ⟨m, hm⟩ := ((hasIntClearingDen_iff _ _).mp hhS_d).2 k
    exact ⟨((hP_d * hQ_d : ℕ) : ℤ) * m, by
      dsimp only [h₀]; push_cast; linear_combination (hP_d : ℚ) * (hQ_d : ℚ) * hm⟩⟩
  set C_base : ℝ := max C_q 1
  have hCbase1 : 1 ≤ C_base := le_max_right _ _
  have hCq_le : C_q ≤ C_base := le_max_left _ _
  set M_q : ℝ := (h₀ : ℝ) * C_base
  have hMq1 : 1 ≤ M_q := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hh₀1) hCbase1
  set C_Q : ℝ := 2 * (g₀ : ℝ) * C_base
  set C_B : ℝ := 2 * (g₀ : ℝ) * C_base
  set C_F : ℝ := 2 * |(f₀ : ℝ)| * C_base
  have hg₀1R : (1 : ℝ) ≤ (g₀ : ℝ) := by exact_mod_cast hg₀1
  have hCQ1 : 1 ≤ C_Q := by
    dsimp only [C_Q]; nlinarith
  have hCB0 : 0 ≤ C_B := by dsimp only [C_B]; positivity
  have hCF0 : 0 ≤ C_F := by dsimp only [C_F]; positivity
  obtain ⟨X_g3, _, hXg3⟩ :=
    totalequidG3_poly_of_small_q (U := U) hR_deg hU1 hR0 hR_not_rat hμ'1 hμ'R hκ₁ hκ₃ h13 hCQ1
  obtain ⟨X_ap, _, hXap⟩ := exists_ap_grid_bracket_threshold hμ'1 hκ hMq1
  set M_Q : ℝ := ∑ i ∈ Finset.range (U + 1), |QR.coeff i|
  set M_R : ℝ := ∑ i ∈ Finset.range (U + 1), |R.coeff i|
  set L_P : ℝ := ∑ i ∈ Finset.range (U + 1), (i : ℝ) * |PR.coeff i|
  set L_Q : ℝ := ∑ i ∈ Finset.range (U + 1), (i : ℝ) * |QR.coeff i|
  set L_R : ℝ := ∑ i ∈ Finset.range (U + 1), (i : ℝ) * |R.coeff i|
  set M_E : ℝ := L_P + L_Q * (M_R + 1) + M_Q * L_R
  set B₁ : ℝ := (3 : ℝ) ^ bracketExp1 U U
  set B₂ : ℝ := (2 : ℝ) ^ bracketExp2 U U
  set C : ℝ := 10 * Real.pi * M_E * M_q * C_t * B₁ * B₂ +
    30 * ((C_Q + C_B + C_F) * B₁ + M_Q * C_Q * C_t * B₁ * B₂ + 1) +
    2 * Real.pi * M_Q * C_t * B₂ + 8 * M_q * B₁
  refine ⟨C, by positivity, max X_g3 X_ap, by omega, fun X hX f g h hg1 hh1 hPQ hhP hhQ hR2h ↦ ?_⟩
  have hhS : HasIntClearingDen h S := (hasIntClearingDen_iff h S).mpr ⟨hh1, fun k ↦ by
    obtain ⟨m, hm⟩ := hR2h k
    refine ⟨m, Rat.cast_injective (α := ℝ) ?_⟩
    have hc : ((S.map (algebraMap ℚ ℝ)).coeff k) = (R ^ 2).coeff k / 2 := by
      rw [hS_eq, Polynomial.coeff_C_mul]; ring
    rw [Polynomial.coeff_map, eq_ratCast] at hc
    rw [Rat.cast_mul, Rat.cast_natCast, hc, ← mul_div_assoc, hm, Rat.cast_intCast]⟩
  have hfg_eq : (f₀ : ℝ) / (g₀ : ℝ) = (f : ℝ) / (g : ℝ) := by
    have hcoeff : P.coeff Q.natDegree = ((f₀ : ℚ) / (g₀ : ℚ)) * Q.coeff Q.natDegree := by
      conv_lhs => rw [hPQ₀]
      rw [Polynomial.coeff_C_mul]
    have hcoeff2 : P.coeff Q.natDegree = ((f : ℚ) / (g : ℚ)) * Q.coeff Q.natDegree := by
      conv_lhs => rw [hPQ]
      rw [Polynomial.coeff_C_mul]
    have hlc : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
    have hrat : (f₀ : ℚ) / (g₀ : ℚ) = (f : ℚ) / (g : ℚ) :=
      mul_right_cancel₀ hlc (hcoeff.symm.trans hcoeff2)
    exact_mod_cast congrArg (algebraMap ℚ ℝ) hrat
  have hPR_eq : ∀ x : ℝ, PR.eval x = ((f₀ : ℝ) / (g₀ : ℝ)) * QR.eval x := fun x ↦ by
    dsimp only [PR, QR]
    conv_lhs => rw [hPQ₀]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, eq_ratCast]
    push_cast; rfl
  have hR_eval : ∀ x : ℝ, R.eval x = β * QR.eval x := fun x ↦ by
    rw [hR_eq, Polynomial.eval_mul, Polynomial.eval_C]
  intro a b q t δ₁ δ₂ δ₃ hq hqB hbB htB
  have hX1 : 1 ≤ X := by omega
  have hqRpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hg₀0 : (g₀ : ℝ) ≠ 0 := by positivity
  have hqB' : (q : ℝ) ≤ C_base * (3 / δ₁) ^ bracketExp1 U U :=
    hqB.trans (mul_le_mul_of_nonneg_right hCq_le (by positivity))
  have hbB' : |(b : ℝ)| ≤ C_base * (3 / δ₁) ^ bracketExp1 U U :=
    hbB.trans (mul_le_mul_of_nonneg_right hCq_le (by positivity))
  have htB' : |t| ≤ C_t * (2 / δ₂) ^ bracketExp2 U U / (X : ℝ) ^ (U + U) := by
    simpa only [two_mul] using htB
  obtain ⟨hδ₃10, hδ₃X, hceil_le, hq'L_bound⟩ := hXap X (by omega)
  set q' : ℕ := h₀ * q
  set Q_g : ℕ := 2 * g₀ * q
  set B_g : ℤ := 2 * b * (g₀ : ℤ)
  set F_g : ℤ := 2 * b * f₀
  have hq'1 : 1 ≤ q' := Nat.mul_pos hh₀1 hq
  have hQg1 : 1 ≤ Q_g := Nat.mul_pos (Nat.mul_pos two_pos hg₀1) hq
  have hQgRpos : (0 : ℝ) < (Q_g : ℝ) := by positivity
  have hq'B : (q' : ℝ) ≤ M_q * (3 / δ₁) ^ bracketExp1 U U := by
    dsimp only [q', M_q]; push_cast
    exact (mul_le_mul_of_nonneg_left hqB' (by positivity)).trans_eq (by ring)
  have hQgB : ((Q_g : ℤ) : ℝ) ≤ C_Q * (3 / δ₁) ^ bracketExp1 U U := by
    dsimp only [Q_g, C_Q]; push_cast
    exact (mul_le_mul_of_nonneg_left hqB' (by positivity)).trans_eq (by ring)
  have hBgB : |(B_g : ℝ)| ≤ C_B * (3 / δ₁) ^ bracketExp1 U U := by
    dsimp only [B_g, C_B]; push_cast
    rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (by positivity : (0 : ℝ) ≤ g₀)]
    calc 2 * |(b : ℝ)| * (g₀ : ℝ) = (2 * (g₀ : ℝ)) * |(b : ℝ)| := by ring
      _ ≤ (2 * (g₀ : ℝ)) * (C_base * (3 / δ₁) ^ bracketExp1 U U) :=
        mul_le_mul_of_nonneg_left hbB' (by positivity)
      _ = 2 * (g₀ : ℝ) * C_base * (3 / δ₁) ^ bracketExp1 U U := by ring
  have hFgB : |(F_g : ℝ)| ≤ C_F * (3 / δ₁) ^ bracketExp1 U U := by
    dsimp only [F_g, C_F]; push_cast
    rw [abs_mul, abs_mul, abs_of_pos two_pos]
    calc 2 * |(b : ℝ)| * |(f₀ : ℝ)| = (2 * |(f₀ : ℝ)|) * |(b : ℝ)| := by ring
      _ ≤ (2 * |(f₀ : ℝ)|) * (C_base * (3 / δ₁) ^ bracketExp1 U U) :=
        mul_le_mul_of_nonneg_left hbB' (by positivity)
      _ = 2 * |(f₀ : ℝ)| * C_base * (3 / δ₁) ^ bracketExp1 U U := by ring
  have hBQ : Even (B_g * (Q_g : ℤ)) :=
    ⟨b * (g₀ : ℤ) * (Q_g : ℤ), by dsimp only [B_g]; ring⟩
  let f_sum : ℤ → ℂ := fun n ↦
    e ((((a : ℝ) + (b : ℝ) * β) / (q : ℝ) + t) *
      (PR.eval (n : ℝ) - QR.eval (n : ℝ) * (⌊R.eval (n : ℝ)⌋ : ℝ)))
  let I_fr : ℂ := bracketCollinearFresnelInt b f₀ q g₀
  let charAvg (j : ℕ) : ℂ :=
    ((2 * g₀ * q : ℕ) : ℂ)⁻¹ * ∑ m ∈ Finset.range (2 * g₀ * q),
      e ((a : ℝ) / (q : ℝ) * PR.eval (j : ℝ) -
        (a : ℝ) / (q : ℝ) * QR.eval (j : ℝ) * (m : ℝ) -
        (b : ℝ) / (2 * (q : ℝ)) * (R.eval (j : ℝ)) ^ 2 -
        (b : ℝ) / (2 * (q : ℝ)) * ((m : ℝ) - (f₀ : ℝ) / (g₀ : ℝ)) ^ 2)
  have hasm := norm_major_arc_g3_poly_asymp_le (PR := PR) (QR := QR) (R := R) (U := U) (V := U)
    (X := X) (q' := q') (B := B_g) (Q := (Q_g : ℤ)) (F_p := F_g) (t := t) (μ' := μ')
    (κ₁ := κ₁) (κ₂ := κ₂) (κ₃ := κ₃) (M_q := M_q) (C_Q := C_Q) (C_B := C_B) (C_F := C_F)
    (C_t := C_t) hU1 hU1 hX1 hμ'1 hPRdeg hQRdeg hR_deg.symm.le hκ hMq1 hCQ1 hCB0 hCF0 hCt
    hq'1 (by exact_mod_cast hQg1) hBQ hq'B hQgB hBgB hFgB htB'
    hδ₃10 hδ₃X hceil_le hq'L_bound (hXg3 X (by omega) Q_g hQg1 (by simpa [Q_g] using hQgB))
    f_sum (fun _ ↦ (norm_e _).le)
    (fun j ↦ charAvg j * I_fr)
    (fun j ↦ by
      have hIfr : ‖I_fr‖ ≤ 1 := by
        simpa [I_fr, bracketCollinearFresnelInt_def] using
          intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1)
            (f := fun x ↦ e ((b : ℝ) / (2 * (q : ℝ)) * (x + (f₀ : ℝ) / (g₀ : ℝ)) ^ 2))
            (fun _ _ ↦ (norm_e _).le)
      have hch : ‖charAvg j‖ ≤ 1 := by
        dsimp only [charAvg]; rw [norm_mul, norm_inv, Complex.norm_natCast]
        exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (by simp))
          (by positivity)).trans_eq (inv_mul_cancel₀ hQgRpos.ne')
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hIfr).trans hch)
    (fun j ↦ (a : ℝ) / (q : ℝ) * QR.eval (j : ℝ))
    (fun j ↦ (a : ℝ) / (q : ℝ) * PR.eval (j : ℝ) - (b : ℝ) / (2 * (q : ℝ)) * (R.eval (j : ℝ)) ^ 2)
    (fun j _ ↦ ⟨2 * (g₀ : ℤ) * a * intValPoly Q hQint (j : ℤ), by
      rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
        intValPoly_cast_real hQint (j : ℤ)]
      dsimp only [Q_g, QR]; push_cast; field_simp [hqRpos.ne']⟩)
    (fun j _ r_step ↦ by
      set n : ℕ := r_step * q' + j
      obtain ⟨mP, hmP⟩ := exists_int_sub_div_mul_step hh₀P hq (j : ℤ) r_step
      obtain ⟨mQ, hmQ⟩ := exists_int_sub_div_mul_step hh₀Q hq (j : ℤ) r_step
      obtain ⟨mS, hmS⟩ := exists_int_sub_div_mul_step hh₀S hq (j : ℤ) r_step
      have hn_eq : ((j : ℤ) + ((r_step * (h₀ * q) : ℕ) : ℤ) : ℤ) = (n : ℤ) := by
        dsimp only [n, q']; push_cast; ring
      rw [hn_eq] at hmP hmQ hmS
      have hP_step : PR.eval (n : ℝ) - PR.eval (j : ℝ) = (mP : ℝ) * (q : ℝ) := by
        have := (div_eq_iff hqRpos.ne').mp hmP; simpa only [PR, Int.cast_natCast] using this
      have hQ_step : QR.eval (n : ℝ) - QR.eval (j : ℝ) = (mQ : ℝ) * (q : ℝ) := by
        have := (div_eq_iff hqRpos.ne').mp hmQ; simpa only [QR, Int.cast_natCast] using this
      have hR2_step : (R.eval (n : ℝ)) ^ 2 - (R.eval (j : ℝ)) ^ 2 = 2 * (mS : ℝ) * (q : ℝ) := by
        have h1 := (div_eq_iff hqRpos.ne').mp hmS
        rw [hS_eq] at h1
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Int.cast_natCast]
          at h1
        linarith
      have hfac : (⟨(((a : ℝ) + (b : ℝ) * β) / (q : ℝ) + t) * QR.eval (n : ℝ), R.eval (n : ℝ),
            (((a : ℝ) + (b : ℝ) * β) / (q : ℝ) + t) * PR.eval (n : ℝ)⟩ :
          TauCeti.HeisenbergGroup ℝ) =
          (⟨t * QR.eval (n : ℝ), 0, t * (PR.eval (n : ℝ) - QR.eval (n : ℝ) * R.eval (n : ℝ))⟩ *
            g3Map B_g (Q_g : ℤ) F_g (g3TildeSeq (Q_g : ℤ) R (n : ℤ)) *
            ⟨(a : ℝ) / (q : ℝ) * QR.eval (j : ℝ), 0,
              (a : ℝ) / (q : ℝ) * PR.eval (j : ℝ) -
                (b : ℝ) / (2 * (q : ℝ)) * (R.eval (j : ℝ)) ^ 2⟩) *
            ⟨((a * mQ : ℤ) : ℝ), 0, ((a * mP - b * mS : ℤ) : ℝ)⟩ := by
        have hRn := hR_eval (n : ℝ)
        have hPn := hPR_eq (n : ℝ)
        ext <;> simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
          TauCeti.HeisenbergGroup.mul_z, g3Map_x, g3Map_y, g3Map_z, g3TildeSeq_def,
          Matrix.cons_val_zero, add_zero, zero_add, mul_zero]
        · dsimp only [B_g, Q_g]; push_cast; rw [hRn]; field_simp [hqRpos.ne', hg₀0]
          linear_combination (a : ℝ) * hQ_step
        · dsimp only [Q_g]; push_cast; field_simp [hqRpos.ne', hg₀0]
        · have hz1 : (a : ℝ) / (q : ℝ) * PR.eval (n : ℝ) =
              (a : ℝ) / (q : ℝ) * PR.eval (j : ℝ) + (a : ℝ) * (mP : ℝ) := by
            field_simp [hqRpos.ne']; linear_combination (a : ℝ) * hP_step
          have hz2 : (b : ℝ) * β / (q : ℝ) * PR.eval (n : ℝ) =
              (b : ℝ) * (f₀ : ℝ) / ((g₀ : ℝ) * (q : ℝ)) * R.eval (n : ℝ) := by
            rw [hPn, hRn]; field_simp [hqRpos.ne', hg₀0]
          have hz3 : (b : ℝ) / (2 * (q : ℝ)) * (R.eval (n : ℝ)) ^ 2 -
              (b : ℝ) / (2 * (q : ℝ)) * (R.eval (j : ℝ)) ^ 2 = (b : ℝ) * (mS : ℝ) := by
            field_simp [hqRpos.ne']; linear_combination (b : ℝ) * hR2_step
          dsimp only [B_g, Q_g, F_g]; push_cast
          have hsimp : ((2 * b * (g₀ : ℝ)) * (2 * (g₀ : ℝ) * (q : ℝ)) *
                (R.eval (n : ℝ) / (2 * (g₀ : ℝ) * (q : ℝ))) ^ 2 / 2 +
              (2 * b * f₀) * (R.eval (n : ℝ) / (2 * (g₀ : ℝ) * (q : ℝ)))) =
              (b : ℝ) / (2 * (q : ℝ)) * (R.eval (n : ℝ)) ^ 2 +
                (b : ℝ) * (f₀ : ℝ) / ((g₀ : ℝ) * (q : ℝ)) * R.eval (n : ℝ) := by
            field_simp [hqRpos.ne', hg₀0]
          rw [hsimp, mul_div_cancel₀ _ (by positivity : (2 : ℝ) * (g₀ : ℝ) * (q : ℝ) ≠ 0)]
          linear_combination hz1 + hz2 - hz3
      have h1 : f_sum (n : ℤ) =
          F1Heis ⟨(((a : ℝ) + (b : ℝ) * β) / (q : ℝ) + t) * QR.eval (n : ℝ), R.eval (n : ℝ),
            (((a : ℝ) + (b : ℝ) * β) / (q : ℝ) + t) * PR.eval (n : ℝ)⟩ := by
        dsimp only [f_sum]; rw [F1Heis_def]; congr 1; push_cast; ring
      dsimp only; rw [h1, hfac]
      exact F1Heis_mul_int _ (TauCeti.HeisenbergGroup.mem_intSubgroup_iff.mpr
        ⟨a * mQ, 0, a * mP - b * mS, by ext <;> simp⟩))
    (fun j _ n_rep hrep_le ↦ by
      set x₀ : ℝ := t * QR.eval (n_rep : ℝ)
      set z₀ : ℝ := t * (PR.eval (n_rep : ℝ) - QR.eval (n_rep : ℝ) * R.eval (n_rep : ℝ))
      set x₁ : ℝ := (a : ℝ) / (q : ℝ) * QR.eval (j : ℝ)
      set z₁ : ℝ := (a : ℝ) / (q : ℝ) * PR.eval (j : ℝ) -
        (b : ℝ) / (2 * (q : ℝ)) * (R.eval (j : ℝ)) ^ 2
      let phase_jm (m : ℤ) : ℝ :=
        (a : ℝ) / (q : ℝ) * PR.eval (j : ℝ) -
        (a : ℝ) / (q : ℝ) * QR.eval (j : ℝ) * (m : ℝ) -
        (b : ℝ) / (2 * (q : ℝ)) * (R.eval (j : ℝ)) ^ 2 -
        (b : ℝ) / (2 * (q : ℝ)) * ((m : ℝ) - (f₀ : ℝ) / (g₀ : ℝ)) ^ 2
      have hsplit :
          ∫ u in (0 : ℝ)..1, F3Coord B_g (Q_g : ℤ) F_g x₀ z₀ x₁ z₁ (fun _ ↦ u) =
            (Q_g : ℂ)⁻¹ * ∑ m ∈ Finset.range Q_g, ∫ x in (0 : ℝ)..1,
              e (z₀ + phase_jm (m : ℤ) +
                (b : ℝ) / (2 * (q : ℝ)) * (x + (f₀ : ℝ) / (g₀ : ℝ)) ^ 2 + x₀ * x) := by
        rw [show (fun u : ℝ ↦ F3Coord B_g (Q_g : ℤ) F_g x₀ z₀ x₁ z₁ (fun _ ↦ u)) =
            fun u ↦ (fun (m : ℤ) (x : ℝ) ↦
              e (z₀ + phase_jm m +
                (b : ℝ) / (2 * (q : ℝ)) * (x + (f₀ : ℝ) / (g₀ : ℝ)) ^ 2 + x₀ * x))
              ⌊(Q_g : ℝ) * u⌋ (Int.fract ((Q_g : ℝ) * u)) by
          funext u; rw [F3Coord_eq]; congr 1
          dsimp only [phase_jm, x₁, z₁, B_g, Q_g, F_g]
          rw [Int.fract]; push_cast; field_simp [hqRpos.ne', hg₀0]; ring]
        exact integral_piecewise_floor_eq_avg hQg1
          (fun m x ↦ e (z₀ + phase_jm m +
            (b : ℝ) / (2 * (q : ℝ)) * (x + (f₀ : ℝ) / (g₀ : ℝ)) ^ 2 + x₀ * x))
          fun m _ ↦ (continuous_e.comp (((continuous_const.add
            (continuous_const.mul ((continuous_id.add continuous_const).pow 2))).add
              (continuous_const.mul continuous_id)))).continuousOn
      have hchar_eq : e z₀ * (charAvg j * I_fr) =
          (Q_g : ℂ)⁻¹ * ∑ m ∈ Finset.range Q_g, ∫ x in (0 : ℝ)..1,
            e (z₀ + phase_jm (m : ℤ) +
              (b : ℝ) / (2 * (q : ℝ)) * (x + (f₀ : ℝ) / (g₀ : ℝ)) ^ 2) := by
        dsimp only [charAvg, I_fr, Q_g]
        rw [bracketCollinearFresnelInt_def, ← mul_assoc, mul_left_comm (e z₀),
          mul_assoc (((2 * g₀ * q : ℕ) : ℂ)⁻¹), Finset.mul_sum, Finset.sum_mul]
        refine congr_arg _ (Finset.sum_congr rfl fun m _ ↦ ?_)
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x _ ↦ by
          dsimp only [phase_jm]; rw [← e_add, ← e_add]; congr 1
      rw [hsplit, hchar_eq]
      have havg_sub :
          ‖((Q_g : ℂ)⁻¹ * ∑ m ∈ Finset.range Q_g, ∫ x in (0 : ℝ)..1,
                e (z₀ + phase_jm (m : ℤ) +
                  (b : ℝ) / (2 * (q : ℝ)) * (x + (f₀ : ℝ) / (g₀ : ℝ)) ^ 2 + x₀ * x)) -
              (Q_g : ℂ)⁻¹ * ∑ m ∈ Finset.range Q_g, ∫ x in (0 : ℝ)..1,
                e (z₀ + phase_jm (m : ℤ) +
                  (b : ℝ) / (2 * (q : ℝ)) * (x + (f₀ : ℝ) / (g₀ : ℝ)) ^ 2)‖ ≤
            2 * Real.pi * |x₀| := by
        rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
        have hsum := (norm_sum_le (Finset.range Q_g) _).trans (Finset.sum_le_sum fun (m : ℕ) _ ↦
          norm_integral_e_add_lin_sub_le
            (fun x ↦ z₀ + phase_jm (m : ℤ) +
              (b : ℝ) / (2 * (q : ℝ)) * (x + (f₀ : ℝ) / (g₀ : ℝ)) ^ 2)
            (continuous_const.add
              (continuous_const.mul ((continuous_id.add continuous_const).pow 2))) x₀)
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
        exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
          (inv_mul_cancel_left₀ hQgRpos.ne' _)
      have hfin :=
        havg_sub.trans (two_pi_abs_t_mul_Q_rep_le hU1 hX1 hμ'1 hQRdeg hκ hCt hrep_le htB')
      convert hfin using 1)
  have hchar_lift :
      ((q' : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 q', charAvg j * I_fr) =
        bracketCollinearCharAvg P Q R a b f q g h *
          bracketCollinearFresnelInt b f q g := by
    rw [← Finset.sum_mul, ← mul_assoc,
      sum_Icc_eq_sum_range_of_periodic hq'1
        (collinear_j_inner_periodic hh₀P hh₀Q hh₀S hS_eq hq hg₀1 a b f₀),
      ← bracketCollinearCharAvg_def P Q R a b f₀ q g₀ h₀]
    exact bracketCollinear_params_eq hQint hh₀P hh₀Q hh₀S hhP hhQ hhS hS_eq hq hg₀1 hh₀1 hg1 hh1
      hfg_eq a b
  rw [hchar_lift] at hasm
  have hint_eq : (∫ v in (0 : ℝ)..(X : ℝ), e (t * (PR.eval v - QR.eval v * R.eval v))) =
      ∫ v in (0 : ℝ)..(X : ℝ), e (t * PR.eval v - t * QR.eval v * R.eval v) :=
    intervalIntegral.integral_congr fun v _ ↦ by congr 1; ring
  rw [hint_eq] at hasm
  rw [bracketOscInt_def]
  simpa only [f_sum, PR, QR, Int.cast_natCast] using hasm

private lemma exists_nat_rpow_gt {C α : ℝ} (hα : 0 < α) :
    ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → C < (X : ℝ) ^ α := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((max C 1) ^ (1 / α))
  refine ⟨max N 1, le_max_right _ _, fun X hX ↦ ?_⟩
  have hXgt : (max C 1) ^ (1 / α) < (X : ℝ) :=
    lt_of_lt_of_le hN (Nat.cast_le.mpr (le_trans (le_max_left _ _) hX))
  have hrpow := Real.rpow_lt_rpow (by positivity) hXgt hα
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at hrpow
  exact lt_of_le_of_lt (le_max_left _ _) hrpow

private lemma rpow_neg_div_lt_one_tenth {X : ℕ} {κ μ : ℝ} (hX1 : 1 ≤ X)
    (hgt : (10 : ℝ) < (X : ℝ) ^ (κ / μ)) : (X : ℝ) ^ (-κ / μ) < 1 / 10 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  rw [neg_div, Real.rpow_neg hXpos.le, inv_lt_comm₀ (Real.rpow_pos_of_pos hXpos _) (by norm_num)]
  simpa using hgt

/-- **Lemma 7.4** (`main.tex:873-913`, "Major and minor arc estimates for bracket polynomials,
III"): full major- and minor-arc dichotomy for
$\mathbb{E}_{n \in [X]} e(\theta(P(n) - Q(n)\lfloor R(n)\rfloor))$ when $R = \beta Q$ with
$\beta \in \mathbb{R} \setminus \mathbb{Q}$, $\beta^2 \in \mathbb{Q}$, and $P = f Q / g$. -/
theorem major_minor_arc_bracket_collinear
    {P Q : Polynomial ℚ} {R : Polynomial ℝ} {U : ℕ} {β μ' κ₁ κ₂ κ₃ : ℝ}
    (hU : U = Q.natDegree) (hU1 : 1 ≤ U) (hQ0 : Q.eval 0 = 0)
    (hPint : IsIntValuedPoly P) (hQint : IsIntValuedPoly Q)
    (hβ_irr : Irrational β) (hβ2_rat : ∃ r : ℚ, β ^ 2 = r)
    (hR_eq : R = Polynomial.C β * Q.map (algebraMap ℚ ℝ))
    (hPQ_col : ∃ (f₀ : ℤ) (g₀ : ℕ), 1 ≤ g₀ ∧ P = Polynomial.C ((f₀ : ℚ) / (g₀ : ℚ)) * Q)
    (hμ'1 : 1 ≤ μ')
    (hμ'R : ∀ k : ℕ, TauCeti.irrationalityExponent (R.coeff k) ≤ ENNReal.ofReal μ')
    (hκ : IsBracketKappa U U κ₁ κ₂ κ₃) :
    ∃ C₁ C₂ C_q C_t : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C_q ∧ 0 < C_t ∧
      ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ θ : ℝ,
        let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ')
        let δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ')
        let δ₃ : ℝ := (X : ℝ) ^ (-κ₃ / μ')
        ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
            e (θ * ((P.map (algebraMap ℚ ℝ)).eval (n : ℝ) -
              (Q.map (algebraMap ℚ ℝ)).eval (n : ℝ) * (⌊R.eval (n : ℝ)⌋ : ℝ)))‖ ≤
          C₁ * Real.sqrt δ₁ ∨
          ∃ (a b : ℤ) (q : ℕ) (t : ℝ),
            1 ≤ q ∧ (q : ℝ) ≤ C_q * (3 / δ₁) ^ bracketExp1 U U ∧
            |(b : ℝ)| ≤ C_q * (3 / δ₁) ^ bracketExp1 U U ∧
            |t| ≤ C_t * (2 / δ₂) ^ bracketExp2 U U / (X : ℝ) ^ (2 * U) ∧
            θ = ((a : ℝ) + (b : ℝ) * β) / (q : ℝ) + t ∧
            ∀ (f : ℤ) (g h : ℕ), 1 ≤ g → 1 ≤ h →
              P = Polynomial.C ((f : ℚ) / (g : ℚ)) * Q →
              HasIntClearingDen h P → HasIntClearingDen h Q →
              (∀ k : ℕ, ∃ m : ℤ, (h : ℝ) * (R ^ 2).coeff k / 2 = (m : ℝ)) →
              ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
                  e (θ * ((P.map (algebraMap ℚ ℝ)).eval (n : ℝ) -
                    (Q.map (algebraMap ℚ ℝ)).eval (n : ℝ) * (⌊R.eval (n : ℝ)⌋ : ℝ))) -
                bracketCollinearCharAvg P Q R a b f q g h *
                  bracketCollinearFresnelInt b f q g * bracketOscInt P Q R t X‖ ≤
                C₂ * δ₂ ^ (-((bracketExp2 U U + 1 : ℕ) : ℝ)) * Real.sqrt δ₃ := by
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hU; omega
  have hR_deg : U = R.natDegree := by
    rw [hR_eq, Polynomial.natDegree_C_mul hβ_irr.ne_zero,
      Polynomial.natDegree_map_eq_of_injective (RingHom.injective _) Q, hU]
  have hR0 : R.eval 0 = 0 := by
    rw [hR_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero_map, hQ0, map_zero,
      mul_zero]
  have hR_not_rat : NotRatPoly R := (notRatPoly_iff_exists_irrational_coeff _).mpr ⟨U, by
    rw [hR_eq, Polynomial.coeff_C_mul, Polynomial.coeff_map, eq_ratCast]
    have hqU_c : Q.coeff U ≠ 0 := by rw [hU]; exact Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
    rintro ⟨r, hr⟩
    exact hβ_irr ⟨r / Q.coeff U, by push_cast; rw [hr]; field_simp [Rat.cast_ne_zero.mpr hqU_c]⟩⟩
  obtain ⟨f₀, g₀, hg₀1, hPQ₀⟩ := hPQ_col
  have hPdeg : P.natDegree ≤ U := by
    rw [hPQ₀]; exact (Polynomial.natDegree_C_mul_le _ _).trans hU.symm.le
  have hP0 : P.eval 0 = 0 := by
    rw [hPQ₀, Polynomial.eval_mul, Polynomial.eval_C, hQ0, mul_zero]
  rcases (isBracketKappa_iff U U _ _ _).mp hκ with ⟨hκ₁, hκ₂, hκ₃, hκ₃4, h1, h12, _, _, h123⟩
  have hμ0 : 0 < μ' := by linarith
  have hE1 : (1 : ℝ) ≤ (bracketExp1 U U : ℝ) := by exact_mod_cast one_le_bracketExp1 U U
  have hE2 : (1 : ℝ) ≤ (bracketExp2 U U : ℝ) := by exact_mod_cast one_le_bracketExp2 U U
  have hκ₂4 : κ₂ < 1 / 4 := by nlinarith
  have hκ₁₂ : (bracketExp1 U U : ℝ) * κ₁ < κ₂ := by nlinarith
  obtain ⟨X_d1, _, hXd1⟩ := exists_nat_rpow_gt (C := 10) (by positivity : 0 < κ₁ / μ')
  obtain ⟨X_g1, _, hXg1⟩ := exists_binom_approx_of_not_equidG1 hU hR_deg hU1 hU1 hPdeg hQ0 hR0
    hR_not_rat hμ'1 hμ'R hκ₁ h1
  obtain ⟨C_g2, _, X_g2a, _, hXg2a⟩ := expSum_bracket_le_of_totalequidG2_even hU hR_deg hU1 hU1
    hPdeg hP0 hQ0 hR0 hPint hQint hμ'1 hκ₁ hκ₂ hκ₂4 hκ₁₂ (by norm_num : (1 : ℝ) ≤ 2)
  obtain ⟨C_q, C_t, hCq, hCt, X_g2b, _, hXg2b⟩ :=
    major_arcs_of_not_totalequidG2_sq_rat_collinear hU hU1 hPdeg hQ0 hQint hβ_irr hβ2_rat
      hR_eq hμ'1 hμ'R hκ (by norm_num : (1 : ℝ) ≤ 2)
  obtain ⟨C₂, hC₂, X_ma, _, hXma⟩ :=
    major_arc_asymp_bracket_collinear hU hU1 hQ0 hQint hβ_irr hβ2_rat hR_eq
      ⟨f₀, g₀, hg₀1, hPQ₀⟩ hμ'1 hμ'R hκ hCq hCt
  obtain ⟨X_m, _, hXm⟩ := exists_g2_bracket_minor_le_sqrt_delta1 (C_g2 := C_g2) hμ'1 hκ
  refine ⟨25, C₂, C_q, C_t, by norm_num, hC₂, hCq, hCt,
    max (max X_d1 X_g1) (max (max X_g2a X_g2b) (max X_ma X_m)), by omega, fun X hX θ ↦ ?_⟩
  intro δ₁ δ₂ δ₃
  have hX1 : 1 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  by_cases hEq1 : QuotientGroup.IsCoordEquidistributed heisStructConst δ₁ X (g1TildeSeq θ P Q R)
  · exact Or.inl (expSum_bracket_le_of_equidG1 (Real.rpow_pos_of_pos hXpos _)
      (rpow_neg_div_lt_one_tenth hX1 (hXd1 X (by omega))).le hEq1)
  · obtain ⟨k₁, k₂, a, t', A, T, hk₁1, hk₁B, hk₂B, ht'B, hθb, hA0, hAd, hAi, hAb, hT0, hTd, hTb,
      hθQ⟩ := hXg1 X (by omega) θ hEq1
    have h2k₁1 : 1 ≤ 2 * k₁ := by omega
    have h2k₁B : ((2 * k₁ : ℕ) : ℝ) ≤ 2 * (3 / δ₁) ^ bracketExp1 U U := by push_cast; linarith
    have h2k₂B : |((2 * k₂ : ℤ) : ℝ)| ≤ 2 * (3 / δ₁) ^ bracketExp1 U U := by
      push_cast; rw [abs_mul, abs_of_pos two_pos]; linarith
    have h2t'B : ∀ i ∈ Finset.Icc 1 (max U U),
        |t' i| ≤ 2 * (3 / δ₁) ^ bracketExp1 U U / (X : ℝ) ^ i := fun i hi ↦
      (ht'B i hi).trans (div_le_div_of_nonneg_right
        (by dsimp only [δ₁]; have h3p : (0 : ℝ) ≤ (3 / (X : ℝ) ^ (-κ₁ / μ')) ^ bracketExp1 U U := by
              positivity
            linarith)
        (by positivity))
    have h2θb : ∀ i ∈ Finset.Icc 1 (max U U),
        binomCoeff (Q.map (algebraMap ℚ ℝ)) i * θ =
          (((2 * a i : ℤ) : ℝ) - ((2 * k₂ : ℤ) : ℝ) * binomCoeff R i) / ((2 * k₁ : ℕ) : ℝ) +
            t' i := fun i hi ↦ by
      rw [hθb i hi]; push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : k₁ ≠ 0)]
    by_cases hEq2 : QuotientGroup.IsCoordTotallyEquidistributed (zeroStructConst 2) δ₂ X
        (g2TildeSeq ((2 * k₁ : ℕ) : ℤ) (2 * k₂) P R T (binomCoeff R U)
          (binomCoeff (Q.map (algebraMap ℚ ℝ)) U))
    · left
      have hbd := hXg2a X (by omega) θ (2 * k₁) (2 * k₂) (fun i ↦ 2 * a i) t'
        (Polynomial.C 2 * A) T h2k₁1 ⟨(k₁ : ℤ) * (2 * k₂), by push_cast; ring⟩
        h2k₁B h2k₂B h2t'B h2θb
        (by simp [hA0]) ((Polynomial.natDegree_C_mul_le _ _).trans hAd)
        (fun n ↦ by obtain ⟨m, hm⟩ := hAi n; exact ⟨2 * m, by simp [hm]⟩)
        (fun i hi ↦ by rw [binomCoeff_C_mul, hAb i hi]; push_cast; rfl)
        hT0 hTd hTb
        (fun n ↦ by
          have hn := hθQ n; simp only [Polynomial.eval_mul, Polynomial.eval_C]
          push_cast; rw [show (2 : ℝ) * (k₂ : ℝ) / (2 * (k₁ : ℝ)) = (k₂ : ℝ) / (k₁ : ℝ) by
            field_simp [Nat.cast_ne_zero.mpr (by omega : k₁ ≠ 0)],
            show (2 : ℝ) * A.eval (n : ℝ) / (2 * (k₁ : ℝ)) = A.eval (n : ℝ) / (k₁ : ℝ) by
              field_simp [Nat.cast_ne_zero.mpr (by omega : k₁ ≠ 0)]]
          exact hn)
        hEq2
      have hcomp := hXm X (by omega)
      linarith [Real.sqrt_nonneg δ₁]
    · right
      obtain ⟨a₀, b₀, q₀, t₀, hq₀1, hq₀B, hb₀B, ht₀B, hθ₀⟩ :=
        hXg2b X (by omega) θ (2 * k₁) (2 * k₂) (fun i ↦ 2 * a i) t' T
          h2k₁1 h2k₁B h2k₂B
          (fun i hi ↦ h2t'B i (by simpa [max_self] using hi))
          (fun i hi ↦ h2θb i (by simpa [max_self] using hi))
          hT0 (by simpa [max_self] using hTd)
          (fun i hi ↦ hTb i (by simpa [max_self] using hi)) hEq2
      refine ⟨a₀, b₀, q₀, t₀, hq₀1, hq₀B, hb₀B, ht₀B, hθ₀,
        fun f g h hg1 hh1 hPQ hhP hhQ hR2h ↦ ?_⟩
      rw [hθ₀]
      exact hXma X (by omega) f g h hg1 hh1 hPQ hhP hhQ hR2h a₀ b₀ q₀ t₀ hq₀1 hq₀B hb₀B ht₀B

end Papers.arxiv_2608_30078
