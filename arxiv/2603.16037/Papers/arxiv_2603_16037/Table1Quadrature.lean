module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stathis Chadjiconstantinidis, Apostolos
   Bozikas, "On the cumulative residual interval entropy of doubly truncated random variables",
   arXiv:2603.16037, https://arxiv.org/abs/2603.16037. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16037.QuadratureBeta
public import Papers.arxiv_2603_16037.QuadratureExp
public import Papers.arxiv_2603_16037.QuadratureLomax
public import Papers.arxiv_2603_16037.Table1ClosedForm

/-!
# Certified Quadrature Table 1 Values and Lomax Parameterization Analysis

Certifies all 45 quadrature-based entries of Table 1 (`ArXiv.tex` L464–486) of
Chadjiconstantinidis and Bozikas (`arXiv:2603.16037`) within `1 / 2000` (`5e-4`) of the printed
5-decimal values under standard Lean axioms, together with the Table 1 Lomax parameterization
discrepancy (`lomaxMeasure (1 / 2) 2` and `lomaxMeasure 1 3` vs `lomaxMeasure 2 1`,
`lomaxMeasure 1 2`, and `lomaxMeasure 3 1`) and strict grid monotonicity across all 5 quadrature
distributions (`PD(0.3, 0.9)`, `Exp(0.5)`, `Exp(1)`, `Lomax(1 / 2, 2)`, `Lomax(1, 3)`).

## Main declarations

- `table1_power_three_tenths`, `table1_exp_half`, `table1_exp_one`, `table1_lomax_half_two`,
  `table1_lomax_one_three`: certified rational enclosures and 3+-decimal agreement (`≤ 1 / 2000`)
  for all 45 Table 1 quadrature cells.
- `table1_lomax_param_mismatch`: formal separation proving Column 7 (`Lomax(2, 1)`) matches
  `lomaxMeasure (1 / 2) 2` rather than `lomaxMeasure 2 1` or `lomaxMeasure 1 2`, and Column 8
  (`Lomax(3, 1)`) matches `lomaxMeasure 1 3` rather than `lomaxMeasure 3 1` under the survival
  convention of `ArXiv.tex` L457.
- `table1_quadrature_grid_monotonicity`: strict row and column monotonicity on the Table 1 grid
  for all 5 quadrature distributions.

## Source correspondence

- Example 1 and Table 1 (`ArXiv.tex` L456–491) of Chadjiconstantinidis and Bozikas
  (`arXiv:2603.16037`).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_16037

section Table1QuadratureHelpers

private lemma pd03_cell {p1 p2 lo6 hi6 pr5 : ℕ}
    (hchk : checkBeta03 p1 p2 9 32 lo6 hi6 1000000 = true)
    (hpr : pr5 * 100 ≤ 9 * lo6 + 5000 ∧ 9 * hi6 ≤ pr5 * 100 + 5000) :
    (9 * lo6 : ℝ) / 10000000 ≤
        crie (powerMeasure (3 / 10) (9 / 10)) ((p1 : ℝ) / 10) ((p2 : ℝ) / 10) ∧
      crie (powerMeasure (3 / 10) (9 / 10)) ((p1 : ℝ) / 10) ((p2 : ℝ) / 10) ≤
        (9 * hi6 : ℝ) / 10000000 ∧
      |crie (powerMeasure (3 / 10) (9 / 10)) ((p1 : ℝ) / 10) ((p2 : ℝ) / 10) -
          (pr5 : ℝ) / 100000| ≤ 1 / 2000 := by
  have hb := crie_betaMeasure_three_tenths_bounds_of_check hchk
  rw [Nat.cast_ofNat] at hb
  have hsc : crie (powerMeasure (3 / 10) (9 / 10)) ((p1 : ℝ) / 10) ((p2 : ℝ) / 10) =
      (9 / 10 : ℝ) * crie (betaMeasure (3 / 10) 1) ((p1 : ℝ) / 9) ((p2 : ℝ) / 9) := by
    rw [crie_powerMeasure (by norm_num) (by norm_num)]
    ring_nf
  have hlo : (9 * lo6 : ℝ) / 10000000 ≤
      crie (powerMeasure (3 / 10) (9 / 10)) ((p1 : ℝ) / 10) ((p2 : ℝ) / 10) := by
    rw [hsc]; linarith [hb.1]
  have hhi : crie (powerMeasure (3 / 10) (9 / 10)) ((p1 : ℝ) / 10) ((p2 : ℝ) / 10) ≤
      (9 * hi6 : ℝ) / 10000000 := by
    rw [hsc]; linarith [hb.2]
  refine ⟨hlo, hhi, abs_le.mpr ⟨?_, ?_⟩⟩
  · have : ((pr5 * 100 : ℕ) : ℝ) ≤ ((9 * lo6 + 5000 : ℕ) : ℝ) := by exact_mod_cast hpr.1
    push_cast at this; linarith
  · have : ((9 * hi6 : ℕ) : ℝ) ≤ ((pr5 * 100 + 5000 : ℕ) : ℝ) := by exact_mod_cast hpr.2
    push_cast at this; linarith

private lemma exp1_0_3 :
    ((688550 : ℕ) : ℝ) / 1000000 ≤ crie (expMeasure 1) 0 3 ∧
      crie (expMeasure 1) 0 3 ≤ ((688794 : ℕ) : ℝ) / 1000000 := by
  have hb := crie_expMeasure_one_bounds_of_check (tNum := 3) (tDen := 1) (cNum := 1)
    (N1 := 64) (N2 := 64) (loNum := 688550) (hiNum := 688794) (targetDen := 1000000)
    (by decide +kernel)
  push_cast at hb ⊢
  rw [div_one] at hb
  exact hb

private lemma exp1_0_6 :
    ((951044 : ℕ) : ℝ) / 1000000 ≤ crie (expMeasure 1) 0 6 ∧
      crie (expMeasure 1) 0 6 ≤ ((951372 : ℕ) : ℝ) / 1000000 := by
  have hb := crie_expMeasure_one_bounds_of_check (tNum := 6) (tDen := 1) (cNum := 3)
    (N1 := 96) (N2 := 96) (loNum := 951044) (hiNum := 951372) (targetDen := 1000000)
    (by decide +kernel)
  push_cast at hb ⊢
  rw [div_one] at hb
  exact hb

private lemma expHalf_of_unit {t1 t2 : ℝ} (ht1 : 0 ≤ t1) {lo6 hi6 pr5 : ℕ}
    (hb : (lo6 : ℝ) / 1000000 ≤ crie (expMeasure 1) 0 ((t2 - t1) / 2) ∧
      crie (expMeasure 1) 0 ((t2 - t1) / 2) ≤ (hi6 : ℝ) / 1000000)
    (hpr : pr5 * 10 ≤ 2 * lo6 + 500 ∧ 2 * hi6 ≤ pr5 * 10 + 500) :
    (2 * lo6 : ℝ) / 1000000 ≤ crie (expMeasure (1 / 2)) t1 t2 ∧
      crie (expMeasure (1 / 2)) t1 t2 ≤ (2 * hi6 : ℝ) / 1000000 ∧
      |crie (expMeasure (1 / 2)) t1 t2 - (pr5 : ℝ) / 100000| ≤ 1 / 2000 := by
  have hsc : crie (expMeasure (1 / 2)) t1 t2 = 2 * crie (expMeasure 1) 0 ((t2 - t1) / 2) := by
    rw [crie_expMeasure_scale (by norm_num),
      crie_expMeasure_eq_zero zero_lt_one (by positivity),
      show ((1 / 2 : ℝ)⁻¹) = 2 by norm_num,
      show (1 / 2 : ℝ) * t2 - (1 / 2 : ℝ) * t1 = (t2 - t1) / 2 by ring]
  have hlo : (2 * lo6 : ℝ) / 1000000 ≤ crie (expMeasure (1 / 2)) t1 t2 := by
    rw [hsc]; linarith [hb.1]
  have hhi : crie (expMeasure (1 / 2)) t1 t2 ≤ (2 * hi6 : ℝ) / 1000000 := by
    rw [hsc]; linarith [hb.2]
  refine ⟨hlo, hhi, abs_le.mpr ⟨?_, ?_⟩⟩
  · have : ((pr5 * 10 : ℕ) : ℝ) ≤ ((2 * lo6 + 500 : ℕ) : ℝ) := by exact_mod_cast hpr.1
    push_cast at this; linarith
  · have : ((2 * hi6 : ℕ) : ℝ) ≤ ((pr5 * 10 + 500 : ℕ) : ℝ) := by exact_mod_cast hpr.2
    push_cast at this; linarith

private lemma expHalf_cell {t1 t2 tNum tDen cNum N1 N2 lo6 hi6 pr5 : ℕ}
    (ht12 : t1 ≤ t2) (htDen : 0 < tDen) (hd : (t2 - t1) * tDen = 2 * tNum)
    (hchk : checkExp1 tNum tDen cNum N1 N2 lo6 hi6 1000000 = true)
    (hpr : pr5 * 10 ≤ 2 * lo6 + 500 ∧ 2 * hi6 ≤ pr5 * 10 + 500) :
    (2 * lo6 : ℝ) / 1000000 ≤ crie (expMeasure (1 / 2)) t1 t2 ∧
      crie (expMeasure (1 / 2)) t1 t2 ≤ (2 * hi6 : ℝ) / 1000000 ∧
      |crie (expMeasure (1 / 2)) t1 t2 - (pr5 : ℝ) / 100000| ≤ 1 / 2000 := by
  have hb := crie_expMeasure_one_bounds_of_check hchk
  have hdiv : ((t2 : ℝ) - t1) / 2 = (tNum : ℝ) / tDen := by
    have htDenR : (tDen : ℝ) ≠ 0 := (Nat.cast_pos.mpr htDen).ne'
    have hdR : ((t2 : ℝ) - t1) * tDen = 2 * tNum := by
      rw [← Nat.cast_sub ht12]
      exact_mod_cast hd
    field_simp [htDenR]
    linarith
  rw [← hdiv] at hb
  exact expHalf_of_unit (Nat.cast_nonneg t1) hb hpr

private lemma expOne_of_unit {t1 t2 : ℝ} (ht1 : 0 ≤ t1) {lo6 hi6 pr5 : ℕ}
    (hb : (lo6 : ℝ) / 1000000 ≤ crie (expMeasure 1) 0 (t2 - t1) ∧
      crie (expMeasure 1) 0 (t2 - t1) ≤ (hi6 : ℝ) / 1000000)
    (hpr : pr5 * 10 ≤ lo6 + 500 ∧ hi6 ≤ pr5 * 10 + 500) :
    (lo6 : ℝ) / 1000000 ≤ crie (expMeasure 1) t1 t2 ∧
      crie (expMeasure 1) t1 t2 ≤ (hi6 : ℝ) / 1000000 ∧
      |crie (expMeasure 1) t1 t2 - (pr5 : ℝ) / 100000| ≤ 1 / 2000 := by
  rw [crie_expMeasure_eq_zero zero_lt_one ht1]
  refine ⟨hb.1, hb.2, abs_le.mpr ⟨?_, ?_⟩⟩
  · have : ((pr5 * 10 : ℕ) : ℝ) ≤ ((lo6 + 500 : ℕ) : ℝ) := by exact_mod_cast hpr.1
    push_cast at this; linarith
  · have : ((hi6 : ℕ) : ℝ) ≤ ((pr5 * 10 + 500 : ℕ) : ℝ) := by exact_mod_cast hpr.2
    push_cast at this; linarith

private lemma expOne_cell {t1 t2 cNum N1 N2 lo6 hi6 pr5 : ℕ} (ht12 : t1 < t2)
    (hchk : checkExp1 (t2 - t1) 1 cNum N1 N2 lo6 hi6 1000000 = true)
    (hpr : pr5 * 10 ≤ lo6 + 500 ∧ hi6 ≤ pr5 * 10 + 500) :
    (lo6 : ℝ) / 1000000 ≤ crie (expMeasure 1) t1 t2 ∧
      crie (expMeasure 1) t1 t2 ≤ (hi6 : ℝ) / 1000000 ∧
      |crie (expMeasure 1) t1 t2 - (pr5 : ℝ) / 100000| ≤ 1 / 2000 := by
  have hb := crie_expMeasure_one_bounds_of_check hchk
  rw [Nat.cast_one, div_one, Nat.cast_sub ht12.le] at hb
  exact expOne_of_unit (Nat.cast_nonneg t1) hb hpr

private lemma lomaxHalfTwo_cell {t1 pc t2 N1 N2 lo6 hi6 pr5 : ℕ}
    (hchk : checkLomax 2 (2 * t1) pc (2 * t2) 1 N1 N2 lo6 hi6 1000000 = true)
    (hpr : pr5 * 20 ≤ lo6 + 1000 ∧ hi6 ≤ pr5 * 20 + 1000) :
    (lo6 : ℝ) / 2000000 ≤ crie (lomaxMeasure (1 / 2) 2) t1 t2 ∧
      crie (lomaxMeasure (1 / 2) 2) t1 t2 ≤ (hi6 : ℝ) / 2000000 ∧
      |crie (lomaxMeasure (1 / 2) 2) t1 t2 - (pr5 : ℝ) / 100000| ≤ 1 / 2000 := by
  have hb := crie_lomaxMeasure_bounds_of_check hchk
  rw [Nat.cast_ofNat, Nat.cast_one, div_one, div_one] at hb
  have hsc : crie (lomaxMeasure (1 / 2) 2) t1 t2 =
      (1 / 2 : ℝ) * crie (lomaxMeasure 1 2) ((2 * t1 : ℕ) : ℝ) ((2 * t2 : ℕ) : ℝ) := by
    rw [crie_lomaxMeasure_scale (by norm_num) two_pos (Nat.cast_nonneg t1)]
    push_cast
    ring_nf
  have hlo : (lo6 : ℝ) / 2000000 ≤ crie (lomaxMeasure (1 / 2) 2) t1 t2 := by
    rw [hsc]; linarith [hb.1]
  have hhi : crie (lomaxMeasure (1 / 2) 2) t1 t2 ≤ (hi6 : ℝ) / 2000000 := by
    rw [hsc]; linarith [hb.2]
  refine ⟨hlo, hhi, abs_le.mpr ⟨?_, ?_⟩⟩
  · have : ((pr5 * 20 : ℕ) : ℝ) ≤ ((lo6 + 1000 : ℕ) : ℝ) := by exact_mod_cast hpr.1
    push_cast at this; linarith
  · have : ((hi6 : ℕ) : ℝ) ≤ ((pr5 * 20 + 1000 : ℕ) : ℝ) := by exact_mod_cast hpr.2
    push_cast at this; linarith

private lemma lomaxOneThree_cell {p1 pc p2 q N1 N2 lo6 hi6 pr5 : ℕ}
    (hchk : checkLomax 3 p1 pc p2 q N1 N2 lo6 hi6 1000000 = true)
    (hpr : pr5 * 10 ≤ lo6 + 500 ∧ hi6 ≤ pr5 * 10 + 500) :
    (lo6 : ℝ) / 1000000 ≤ crie (lomaxMeasure 1 3) ((p1 : ℝ) / q) ((p2 : ℝ) / q) ∧
      crie (lomaxMeasure 1 3) ((p1 : ℝ) / q) ((p2 : ℝ) / q) ≤ (hi6 : ℝ) / 1000000 ∧
      |crie (lomaxMeasure 1 3) ((p1 : ℝ) / q) ((p2 : ℝ) / q) - (pr5 : ℝ) / 100000| ≤ 1 / 2000 := by
  have hb := crie_lomaxMeasure_bounds_of_check hchk
  rw [Nat.cast_ofNat] at hb
  refine ⟨hb.1, hb.2, abs_le.mpr ⟨?_, ?_⟩⟩
  · have : ((pr5 * 10 : ℕ) : ℝ) ≤ ((lo6 + 500 : ℕ) : ℝ) := by exact_mod_cast hpr.1
    push_cast at this; linarith
  · have : ((hi6 : ℕ) : ℝ) ≤ ((pr5 * 10 + 500 : ℕ) : ℝ) := by exact_mod_cast hpr.2
    push_cast at this; linarith

private lemma pack9
    {P1 P2 P3 P4 P5 P6 P7 P8 P9 Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Q9 R1 R2 R3 R4 R5 R6 R7 R8 R9 : Prop}
    (h1 : P1 ∧ Q1 ∧ R1) (h2 : P2 ∧ Q2 ∧ R2) (h3 : P3 ∧ Q3 ∧ R3)
    (h4 : P4 ∧ Q4 ∧ R4) (h5 : P5 ∧ Q5 ∧ R5) (h6 : P6 ∧ Q6 ∧ R6)
    (h7 : P7 ∧ Q7 ∧ R7) (h8 : P8 ∧ Q8 ∧ R8) (h9 : P9 ∧ Q9 ∧ R9) :
    P1 ∧ Q1 ∧ R1 ∧ P2 ∧ Q2 ∧ R2 ∧ P3 ∧ Q3 ∧ R3 ∧
      P4 ∧ Q4 ∧ R4 ∧ P5 ∧ Q5 ∧ R5 ∧ P6 ∧ Q6 ∧ R6 ∧
      P7 ∧ Q7 ∧ R7 ∧ P8 ∧ Q8 ∧ R8 ∧ P9 ∧ Q9 ∧ R9 :=
  ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, h3.1, h3.2.1, h3.2.2,
   h4.1, h4.2.1, h4.2.2, h5.1, h5.2.1, h5.2.2, h6.1, h6.2.1, h6.2.2,
   h7.1, h7.2.1, h7.2.2, h8.1, h8.2.1, h8.2.2, h9.1, h9.2.1, h9.2.2⟩

end Table1QuadratureHelpers

section Table1QuadratureResults

/-- Certified bounds (`10⁻⁷` resolution and `≤ 1 / 2000` Table 1 agreement) for all 9
`PD(0.3, 0.9)` entries (`ArXiv.tex` L464–474). -/
theorem table1_power_three_tenths :
    (1314747 : ℝ) / 10000000 ≤
        crie (powerMeasure (3 / 10) (9 / 10)) (1 / 10) (6 / 10) ∧
      crie (powerMeasure (3 / 10) (9 / 10)) (1 / 10) (6 / 10) ≤ 1320111 / 10000000 ∧
      |crie (powerMeasure (3 / 10) (9 / 10)) (1 / 10) (6 / 10) - 13180 / 100000| ≤ 1 / 2000 ∧
    (766368 : ℝ) / 10000000 ≤
        crie (powerMeasure (3 / 10) (9 / 10)) (3 / 10) (6 / 10) ∧
      crie (powerMeasure (3 / 10) (9 / 10)) (3 / 10) (6 / 10) ≤ 770130 / 10000000 ∧
      |crie (powerMeasure (3 / 10) (9 / 10)) (3 / 10) (6 / 10) - 7687 / 100000| ≤ 1 / 2000 ∧
    (250299 : ℝ) / 10000000 ≤
        crie (powerMeasure (3 / 10) (9 / 10)) (5 / 10) (6 / 10) ∧
      crie (powerMeasure (3 / 10) (9 / 10)) (5 / 10) (6 / 10) ≤ 252882 / 10000000 ∧
      |crie (powerMeasure (3 / 10) (9 / 10)) (5 / 10) (6 / 10) - 2517 / 100000| ≤ 1 / 2000 ∧
    (1582497 : ℝ) / 10000000 ≤
        crie (powerMeasure (3 / 10) (9 / 10)) (1 / 10) (7 / 10) ∧
      crie (powerMeasure (3 / 10) (9 / 10)) (1 / 10) (7 / 10) ≤ 1588995 / 10000000 ∧
      |crie (powerMeasure (3 / 10) (9 / 10)) (1 / 10) (7 / 10) - 15862 / 100000| ≤ 1 / 2000 ∧
    (1027026 : ℝ) / 10000000 ≤
        crie (powerMeasure (3 / 10) (9 / 10)) (3 / 10) (7 / 10) ∧
      crie (powerMeasure (3 / 10) (9 / 10)) (3 / 10) (7 / 10) ≤ 1031751 / 10000000 ∧
      |crie (powerMeasure (3 / 10) (9 / 10)) (3 / 10) (7 / 10) - 10298 / 100000| ≤ 1 / 2000 ∧
    (504387 : ℝ) / 10000000 ≤
        crie (powerMeasure (3 / 10) (9 / 10)) (5 / 10) (7 / 10) ∧
      crie (powerMeasure (3 / 10) (9 / 10)) (5 / 10) (7 / 10) ≤ 507852 / 10000000 ∧
      |crie (powerMeasure (3 / 10) (9 / 10)) (5 / 10) (7 / 10) - 5063 / 100000| ≤ 1 / 2000 ∧
    (2119491 : ℝ) / 10000000 ≤
        crie (powerMeasure (3 / 10) (9 / 10)) (1 / 10) (9 / 10) ∧
      crie (powerMeasure (3 / 10) (9 / 10)) (1 / 10) (9 / 10) ≤ 2127609 / 10000000 ∧
      |crie (powerMeasure (3 / 10) (9 / 10)) (1 / 10) (9 / 10) - 21241 / 100000| ≤ 1 / 2000 ∧
    (1552446 : ℝ) / 10000000 ≤
        crie (powerMeasure (3 / 10) (9 / 10)) (3 / 10) (9 / 10) ∧
      crie (powerMeasure (3 / 10) (9 / 10)) (3 / 10) (9 / 10) ≤ 1558017 / 10000000 ∧
      |crie (powerMeasure (3 / 10) (9 / 10)) (3 / 10) (9 / 10) - 15559 / 100000| ≤ 1 / 2000 ∧
    (1018908 : ℝ) / 10000000 ≤
        crie (powerMeasure (3 / 10) (9 / 10)) (5 / 10) (9 / 10) ∧
      crie (powerMeasure (3 / 10) (9 / 10)) (5 / 10) (9 / 10) ≤ 1023003 / 10000000 ∧
      |crie (powerMeasure (3 / 10) (9 / 10)) (5 / 10) (9 / 10) - 10214 / 100000| ≤ 1 / 2000 := by
  have c16 := pd03_cell (p1 := 1) (p2 := 6) (lo6 := 146083) (hi6 := 146679) (pr5 := 13180)
    (by decide) ⟨by decide, by decide⟩
  have c36 := pd03_cell (p1 := 3) (p2 := 6) (lo6 := 85152) (hi6 := 85570) (pr5 := 7687)
    (by decide) ⟨by decide, by decide⟩
  have c56 := pd03_cell (p1 := 5) (p2 := 6) (lo6 := 27811) (hi6 := 28098) (pr5 := 2517)
    (by decide) ⟨by decide, by decide⟩
  have c17 := pd03_cell (p1 := 1) (p2 := 7) (lo6 := 175833) (hi6 := 176555) (pr5 := 15862)
    (by decide) ⟨by decide, by decide⟩
  have c37 := pd03_cell (p1 := 3) (p2 := 7) (lo6 := 114114) (hi6 := 114639) (pr5 := 10298)
    (by decide) ⟨by decide, by decide⟩
  have c57 := pd03_cell (p1 := 5) (p2 := 7) (lo6 := 56043) (hi6 := 56428) (pr5 := 5063)
    (by decide) ⟨by decide, by decide⟩
  have c19 := pd03_cell (p1 := 1) (p2 := 9) (lo6 := 235499) (hi6 := 236401) (pr5 := 21241)
    (by decide) ⟨by decide, by decide⟩
  have c39 := pd03_cell (p1 := 3) (p2 := 9) (lo6 := 172494) (hi6 := 173113) (pr5 := 15559)
    (by decide) ⟨by decide, by decide⟩
  have c59 := pd03_cell (p1 := 5) (p2 := 9) (lo6 := 113212) (hi6 := 113667) (pr5 := 10214)
    (by decide) ⟨by decide, by decide⟩
  norm_num at c16 c36 c56 c17 c37 c57 c19 c39 c59 ⊢
  exact pack9 c16 c36 c56 c17 c37 c57 c19 c39 c59

/-- Certified bounds and `≤ 1 / 2000` Table 1 agreement for all 9 `Exp(0.5)` entries
(`ArXiv.tex` L476–486). -/
theorem table1_exp_half :
    (1524388 : ℝ) / 1000000 ≤ crie (expMeasure (1 / 2)) 3 10 ∧
      crie (expMeasure (1 / 2)) 3 10 ≤ 1524922 / 1000000 ∧
      |crie (expMeasure (1 / 2)) 3 10 - 152470 / 100000| ≤ 1 / 2000 ∧
    (762382 : ℝ) / 1000000 ≤ crie (expMeasure (1 / 2)) 7 10 ∧
      crie (expMeasure (1 / 2)) 7 10 ≤ 762638 / 1000000 ∧
      |crie (expMeasure (1 / 2)) 7 10 - 76254 / 100000| ≤ 1 / 2000 ∧
    (255098 : ℝ) / 1000000 ≤ crie (expMeasure (1 / 2)) 9 10 ∧
      crie (expMeasure (1 / 2)) 9 10 ≤ 255166 / 1000000 ∧
      |crie (expMeasure (1 / 2)) 9 10 - 25514 / 100000| ≤ 1 / 2000 ∧
    (1736492 : ℝ) / 1000000 ≤ crie (expMeasure (1 / 2)) 3 12 ∧
      crie (expMeasure (1 / 2)) 3 12 ≤ 1737266 / 1000000 ∧
      |crie (expMeasure (1 / 2)) 3 12 - 173694 / 100000| ≤ 1 / 2000 ∧
    (1199960 : ℝ) / 1000000 ≤ crie (expMeasure (1 / 2)) 7 12 ∧
      crie (expMeasure (1 / 2)) 7 12 ≤ 1200326 / 1000000 ∧
      |crie (expMeasure (1 / 2)) 7 12 - 120018 / 100000| ≤ 1 / 2000 ∧
    (762382 : ℝ) / 1000000 ≤ crie (expMeasure (1 / 2)) 9 12 ∧
      crie (expMeasure (1 / 2)) 9 12 ≤ 762638 / 1000000 ∧
      |crie (expMeasure (1 / 2)) 9 12 - 76254 / 100000| ≤ 1 / 2000 ∧
    (1902088 : ℝ) / 1000000 ≤ crie (expMeasure (1 / 2)) 3 15 ∧
      crie (expMeasure (1 / 2)) 3 15 ≤ 1902744 / 1000000 ∧
      |crie (expMeasure (1 / 2)) 3 15 - 190245 / 100000| ≤ 1 / 2000 ∧
    (1643158 : ℝ) / 1000000 ≤ crie (expMeasure (1 / 2)) 7 15 ∧
      crie (expMeasure (1 / 2)) 7 15 ≤ 1643848 / 1000000 ∧
      |crie (expMeasure (1 / 2)) 7 15 - 164355 / 100000| ≤ 1 / 2000 ∧
    (1377100 : ℝ) / 1000000 ≤ crie (expMeasure (1 / 2)) 9 15 ∧
      crie (expMeasure (1 / 2)) 9 15 ≤ 1377588 / 1000000 ∧
      |crie (expMeasure (1 / 2)) 9 15 - 137740 / 100000| ≤ 1 / 2000 := by
  have c3_10 := expHalf_cell (t1 := 3) (t2 := 10) (tNum := 7) (tDen := 2) (cNum := 3)
    (N1 := 64) (N2 := 64) (lo6 := 762194) (hi6 := 762461) (pr5 := 152470)
    (by decide) (by decide) (by decide) (by decide +kernel) ⟨by decide, by decide⟩
  have c7_10 := expHalf_cell (t1 := 7) (t2 := 10) (tNum := 3) (tDen := 2) (cNum := 1)
    (N1 := 64) (N2 := 64) (lo6 := 381191) (hi6 := 381319) (pr5 := 76254)
    (by decide) (by decide) (by decide) (by decide +kernel) ⟨by decide, by decide⟩
  have c9_10 := expHalf_cell (t1 := 9) (t2 := 10) (tNum := 2) (tDen := 4) (cNum := 1)
    (N1 := 64) (N2 := 64) (lo6 := 127549) (hi6 := 127583) (pr5 := 25514)
    (by decide) (by decide) (by decide) (by decide +kernel) ⟨by decide, by decide⟩
  have c3_12 := expHalf_cell (t1 := 3) (t2 := 12) (tNum := 9) (tDen := 2) (cNum := 4)
    (N1 := 64) (N2 := 64) (lo6 := 868246) (hi6 := 868633) (pr5 := 173694)
    (by decide) (by decide) (by decide) (by decide +kernel) ⟨by decide, by decide⟩
  have c7_12 := expHalf_cell (t1 := 7) (t2 := 12) (tNum := 5) (tDen := 2) (cNum := 2)
    (N1 := 64) (N2 := 64) (lo6 := 599980) (hi6 := 600163) (pr5 := 120018)
    (by decide) (by decide) (by decide) (by decide +kernel) ⟨by decide, by decide⟩
  have c9_12 := c7_10
  have c3_15 := expHalf_of_unit (t1 := 3) (t2 := 15) (by norm_num) (lo6 := 951044) (hi6 := 951372)
    (pr5 := 190245) (by simpa only [show ((15 : ℝ) - 3) / 2 = 6 by norm_num] using exp1_0_6)
    ⟨by decide, by decide⟩
  have c7_15 := expHalf_cell (t1 := 7) (t2 := 15) (tNum := 4) (tDen := 1) (cNum := 2)
    (N1 := 64) (N2 := 64) (lo6 := 821579) (hi6 := 821924) (pr5 := 164355)
    (by decide) (by decide) (by decide) (by decide +kernel) ⟨by decide, by decide⟩
  have c9_15 := expHalf_of_unit (t1 := 9) (t2 := 15) (by norm_num) (lo6 := 688550) (hi6 := 688794)
    (pr5 := 137740) (by simpa only [show ((15 : ℝ) - 9) / 2 = 3 by norm_num] using exp1_0_3)
    ⟨by decide, by decide⟩
  norm_num at c3_10 c7_10 c9_10 c3_12 c7_12 c9_12 c3_15 c7_15 c9_15 ⊢
  rw [crie_expMeasure_table_eq (by norm_num : (0 : ℝ) < 1 / 2)] at c9_12
  exact pack9 c3_10 c7_10 c9_10 c3_12 c7_12 c9_12 c3_15 c7_15 c9_15

/-- Certified bounds and `≤ 1 / 2000` Table 1 agreement for all 9 `Exp(1)` entries
(`ArXiv.tex` L476–486). -/
theorem table1_exp_one :
    (975704 : ℝ) / 1000000 ≤ crie (expMeasure 1) 3 10 ∧
      crie (expMeasure 1) 3 10 ≤ 976476 / 1000000 ∧
      |crie (expMeasure 1) 3 10 - 97614 / 100000| ≤ 1 / 2000 ∧
    (688550 : ℝ) / 1000000 ≤ crie (expMeasure 1) 7 10 ∧
      crie (expMeasure 1) 7 10 ≤ 688794 / 1000000 ∧
      |crie (expMeasure 1) 7 10 - 68870 / 100000| ≤ 1 / 2000 ∧
    (256482 : ℝ) / 1000000 ≤ crie (expMeasure 1) 9 10 ∧
      crie (expMeasure 1) 9 10 ≤ 256547 / 1000000 ∧
      |crie (expMeasure 1) 9 10 - 25652 / 100000| ≤ 1 / 2000 ∧
    (994473 : ℝ) / 1000000 ≤ crie (expMeasure 1) 3 12 ∧
      crie (expMeasure 1) 3 12 ≤ 995053 / 1000000 ∧
      |crie (expMeasure 1) 3 12 - 99480 / 100000| ≤ 1 / 2000 ∧
    (904064 : ℝ) / 1000000 ≤ crie (expMeasure 1) 7 12 ∧
      crie (expMeasure 1) 7 12 ≤ 904503 / 1000000 ∧
      |crie (expMeasure 1) 7 12 - 90432 / 100000| ≤ 1 / 2000 ∧
    (688550 : ℝ) / 1000000 ≤ crie (expMeasure 1) 9 12 ∧
      crie (expMeasure 1) 9 12 ≤ 688794 / 1000000 ∧
      |crie (expMeasure 1) 9 12 - 68870 / 100000| ≤ 1 / 2000 ∧
    (999052 : ℝ) / 1000000 ≤ crie (expMeasure 1) 3 15 ∧
      crie (expMeasure 1) 3 15 ≤ 999932 / 1000000 ∧
      |crie (expMeasure 1) 3 15 - 99955 / 100000| ≤ 1 / 2000 ∧
    (988211 : ℝ) / 1000000 ≤ crie (expMeasure 1) 7 15 ∧
      crie (expMeasure 1) 7 15 ≤ 989074 / 1000000 ∧
      |crie (expMeasure 1) 7 15 - 98871 / 100000| ≤ 1 / 2000 ∧
    (951044 : ℝ) / 1000000 ≤ crie (expMeasure 1) 9 15 ∧
      crie (expMeasure 1) 9 15 ≤ 951372 / 1000000 ∧
      |crie (expMeasure 1) 9 15 - 95123 / 100000| ≤ 1 / 2000 := by
  have c3_10 := expOne_cell (t1 := 3) (t2 := 10) (cNum := 3) (N1 := 64) (N2 := 64)
    (lo6 := 975704) (hi6 := 976476) (pr5 := 97614)
    (by decide) (by decide +kernel) ⟨by decide, by decide⟩
  have c7_10 := expOne_of_unit (t1 := 7) (t2 := 10) (by norm_num) (lo6 := 688550) (hi6 := 688794)
    (pr5 := 68870) (by simpa only [show (10 : ℝ) - 7 = 3 by norm_num] using exp1_0_3)
    ⟨by decide, by decide⟩
  have c9_10 : (256482 : ℝ) / 1000000 ≤ crie (expMeasure 1) 9 10 ∧
      crie (expMeasure 1) 9 10 ≤ 256547 / 1000000 ∧
      |crie (expMeasure 1) 9 10 - 25652 / 100000| ≤ 1 / 2000 := by
    have hb := crie_expMeasure_one_bounds_of_check (tNum := 2) (tDen := 2) (cNum := 1)
      (N1 := 64) (N2 := 64) (loNum := 256482) (hiNum := 256547) (targetDen := 1000000)
      (by decide +kernel)
    push_cast at hb
    rw [show (2 : ℝ) / 2 = (10 : ℝ) - 9 by norm_num] at hb
    exact expOne_of_unit (t1 := 9) (t2 := 10) (by norm_num) hb ⟨by decide, by decide⟩
  have c3_12 := expOne_cell (t1 := 3) (t2 := 12) (cNum := 4) (N1 := 96) (N2 := 96)
    (lo6 := 994473) (hi6 := 995053) (pr5 := 99480)
    (by decide) (by decide +kernel) ⟨by decide, by decide⟩
  have c7_12 := expOne_cell (t1 := 7) (t2 := 12) (cNum := 2) (N1 := 64) (N2 := 64)
    (lo6 := 904064) (hi6 := 904503) (pr5 := 90432)
    (by decide) (by decide +kernel) ⟨by decide, by decide⟩
  have c9_12 := c7_10
  have c3_15 := expOne_cell (t1 := 3) (t2 := 15) (cNum := 5) (N1 := 96) (N2 := 96)
    (lo6 := 999052) (hi6 := 999932) (pr5 := 99955)
    (by decide) (by decide +kernel) ⟨by decide, by decide⟩
  have c7_15 := expOne_cell (t1 := 7) (t2 := 15) (cNum := 3) (N1 := 64) (N2 := 64)
    (lo6 := 988211) (hi6 := 989074) (pr5 := 98871)
    (by decide) (by decide +kernel) ⟨by decide, by decide⟩
  have c9_15 := expOne_of_unit (t1 := 9) (t2 := 15) (by norm_num) (lo6 := 951044) (hi6 := 951372)
    (pr5 := 95123) (by simpa only [show (15 : ℝ) - 9 = 6 by norm_num] using exp1_0_6)
    ⟨by decide, by decide⟩
  norm_num at c3_10 c7_10 c9_10 c3_12 c7_12 c9_12 c3_15 c7_15 c9_15 ⊢
  rw [crie_expMeasure_table_eq zero_lt_one] at c9_12
  exact pack9 c3_10 c7_10 c9_10 c3_12 c7_12 c9_12 c3_15 c7_15 c9_15

/-- Certified bounds and `≤ 1 / 2000` Table 1 agreement for all 9 entries of Column 7
(`Lomax(2, 1)` in Table 1, matching `lomaxMeasure (1 / 2) 2`; `ArXiv.tex` L476–486). -/
theorem table1_lomax_half_two :
    (3221325 : ℝ) / 2000000 ≤ crie (lomaxMeasure (1 / 2) 2) 3 10 ∧
      crie (lomaxMeasure (1 / 2) 2) 3 10 ≤ 3222445 / 2000000 ∧
      |crie (lomaxMeasure (1 / 2) 2) 3 10 - 161098 / 100000| ≤ 1 / 2000 ∧
    (1546625 : ℝ) / 2000000 ≤ crie (lomaxMeasure (1 / 2) 2) 7 10 ∧
      crie (lomaxMeasure (1 / 2) 2) 7 10 ≤ 1547015 / 2000000 ∧
      |crie (lomaxMeasure (1 / 2) 2) 7 10 - 77343 / 100000| ≤ 1 / 2000 ∧
    (507190 : ℝ) / 2000000 ≤ crie (lomaxMeasure (1 / 2) 2) 9 10 ∧
      crie (lomaxMeasure (1 / 2) 2) 9 10 ≤ 507325 / 2000000 ∧
      |crie (lomaxMeasure (1 / 2) 2) 9 10 - 25364 / 100000| ≤ 1 / 2000 ∧
    (3904112 : ℝ) / 2000000 ≤ crie (lomaxMeasure (1 / 2) 2) 3 12 ∧
      crie (lomaxMeasure (1 / 2) 2) 3 12 ≤ 3905724 / 2000000 ∧
      |crie (lomaxMeasure (1 / 2) 2) 3 12 - 195250 / 100000| ≤ 1 / 2000 ∧
    (2567495 : ℝ) / 2000000 ≤ crie (lomaxMeasure (1 / 2) 2) 7 12 ∧
      crie (lomaxMeasure (1 / 2) 2) 7 12 ≤ 2568151 / 2000000 ∧
      |crie (lomaxMeasure (1 / 2) 2) 7 12 - 128394 / 100000| ≤ 1 / 2000 ∧
    (1543753 : ℝ) / 2000000 ≤ crie (lomaxMeasure (1 / 2) 2) 9 12 ∧
      crie (lomaxMeasure (1 / 2) 2) 9 12 ≤ 1544143 / 2000000 ∧
      |crie (lomaxMeasure (1 / 2) 2) 9 12 - 77200 / 100000| ≤ 1 / 2000 ∧
    (4767977 : ℝ) / 2000000 ≤ crie (lomaxMeasure (1 / 2) 2) 3 15 ∧
      crie (lomaxMeasure (1 / 2) 2) 3 15 ≤ 4769091 / 2000000 ∧
      |crie (lomaxMeasure (1 / 2) 2) 3 15 - 238429 / 100000| ≤ 1 / 2000 ∧
    (4013341 : ℝ) / 2000000 ≤ crie (lomaxMeasure (1 / 2) 2) 7 15 ∧
      crie (lomaxMeasure (1 / 2) 2) 7 15 ≤ 4014473 / 2000000 ∧
      |crie (lomaxMeasure (1 / 2) 2) 7 15 - 200701 / 100000| ≤ 1 / 2000 ∧
    (3084714 : ℝ) / 2000000 ≤ crie (lomaxMeasure (1 / 2) 2) 9 15 ∧
      crie (lomaxMeasure (1 / 2) 2) 9 15 ≤ 3085499 / 2000000 ∧
      |crie (lomaxMeasure (1 / 2) 2) 9 15 - 154259 / 100000| ≤ 1 / 2000 := by
  have c3_10 := lomaxHalfTwo_cell (t1 := 3) (pc := 12) (t2 := 10) (N1 := 64) (N2 := 64)
    (lo6 := 3221325) (hi6 := 3222445) (pr5 := 161098) (by decide +kernel) ⟨by decide, by decide⟩
  have c7_10 := lomaxHalfTwo_cell (t1 := 7) (pc := 17) (t2 := 10) (N1 := 64) (N2 := 64)
    (lo6 := 1546625) (hi6 := 1547015) (pr5 := 77343) (by decide +kernel) ⟨by decide, by decide⟩
  have c9_10 := lomaxHalfTwo_cell (t1 := 9) (pc := 19) (t2 := 10) (N1 := 64) (N2 := 64)
    (lo6 := 507190) (hi6 := 507325) (pr5 := 25364) (by decide +kernel) ⟨by decide, by decide⟩
  have c3_12 := lomaxHalfTwo_cell (t1 := 3) (pc := 14) (t2 := 12) (N1 := 64) (N2 := 64)
    (lo6 := 3904112) (hi6 := 3905724) (pr5 := 195250) (by decide +kernel) ⟨by decide, by decide⟩
  have c7_12 := lomaxHalfTwo_cell (t1 := 7) (pc := 19) (t2 := 12) (N1 := 64) (N2 := 64)
    (lo6 := 2567495) (hi6 := 2568151) (pr5 := 128394) (by decide +kernel) ⟨by decide, by decide⟩
  have c9_12 := lomaxHalfTwo_cell (t1 := 9) (pc := 21) (t2 := 12) (N1 := 64) (N2 := 64)
    (lo6 := 1543753) (hi6 := 1544143) (pr5 := 77200) (by decide +kernel) ⟨by decide, by decide⟩
  have c3_15 := lomaxHalfTwo_cell (t1 := 3) (pc := 16) (t2 := 15) (N1 := 96) (N2 := 96)
    (lo6 := 4767977) (hi6 := 4769091) (pr5 := 238429) (by decide +kernel) ⟨by decide, by decide⟩
  have c7_15 := lomaxHalfTwo_cell (t1 := 7) (pc := 21) (t2 := 15) (N1 := 64) (N2 := 64)
    (lo6 := 4013341) (hi6 := 4014473) (pr5 := 200701) (by decide +kernel) ⟨by decide, by decide⟩
  have c9_15 := lomaxHalfTwo_cell (t1 := 9) (pc := 24) (t2 := 15) (N1 := 64) (N2 := 64)
    (lo6 := 3084714) (hi6 := 3085499) (pr5 := 154259) (by decide +kernel) ⟨by decide, by decide⟩
  norm_num at c3_10 c7_10 c9_10 c3_12 c7_12 c9_12 c3_15 c7_15 c9_15 ⊢
  exact pack9 c3_10 c7_10 c9_10 c3_12 c7_12 c9_12 c3_15 c7_15 c9_15

/-- Certified bounds and `≤ 1 / 2000` Table 1 agreement for all 9 entries of Column 8
(`Lomax(3, 1)` in Table 1, matching `lomaxMeasure 1 3`; `ArXiv.tex` L476–486). -/
theorem table1_lomax_one_three :
    (1455014 : ℝ) / 1000000 ≤ crie (lomaxMeasure 1 3) 3 10 ∧
      crie (lomaxMeasure 1 3) 3 10 ≤ 1455626 / 1000000 ∧
      |crie (lomaxMeasure 1 3) 3 10 - 145535 / 100000| ≤ 1 / 2000 ∧
    (771473 : ℝ) / 1000000 ≤ crie (lomaxMeasure 1 3) 7 10 ∧
      crie (lomaxMeasure 1 3) 7 10 ≤ 771733 / 1000000 ∧
      |crie (lomaxMeasure 1 3) 7 10 - 77164 / 100000| ≤ 1 / 2000 ∧
    (254347 : ℝ) / 1000000 ≤ crie (lomaxMeasure 1 3) 9 10 ∧
      crie (lomaxMeasure 1 3) 9 10 ≤ 254414 / 1000000 ∧
      |crie (lomaxMeasure 1 3) 9 10 - 25439 / 100000| ≤ 1 / 2000 ∧
    (1696120 : ℝ) / 1000000 ≤ crie (lomaxMeasure 1 3) 3 12 ∧
      crie (lomaxMeasure 1 3) 3 12 ≤ 1697048 / 1000000 ∧
      |crie (lomaxMeasure 1 3) 3 12 - 169662 / 100000| ≤ 1 / 2000 ∧
    (1262108 : ℝ) / 1000000 ≤ crie (lomaxMeasure 1 3) 7 12 ∧
      crie (lomaxMeasure 1 3) 7 12 ≤ 1262470 / 1000000 ∧
      |crie (lomaxMeasure 1 3) 7 12 - 126233 / 100000| ≤ 1 / 2000 ∧
    (772344 : ℝ) / 1000000 ≤ crie (lomaxMeasure 1 3) 9 12 ∧
      crie (lomaxMeasure 1 3) 9 12 ≤ 772612 / 1000000 ∧
      |crie (lomaxMeasure 1 3) 9 12 - 77252 / 100000| ≤ 1 / 2000 ∧
    (1964885 : ℝ) / 1000000 ≤ crie (lomaxMeasure 1 3) 3 15 ∧
      crie (lomaxMeasure 1 3) 3 15 ≤ 1965528 / 1000000 ∧
      |crie (lomaxMeasure 1 3) 3 15 - 196523 / 100000| ≤ 1 / 2000 ∧
    (1914039 : ℝ) / 1000000 ≤ crie (lomaxMeasure 1 3) 7 15 ∧
      crie (lomaxMeasure 1 3) 7 15 ≤ 1914643 / 1000000 ∧
      |crie (lomaxMeasure 1 3) 7 15 - 191438 / 100000| ≤ 1 / 2000 ∧
    (1518614 : ℝ) / 1000000 ≤ crie (lomaxMeasure 1 3) 9 15 ∧
      crie (lomaxMeasure 1 3) 9 15 ≤ 1519016 / 1000000 ∧
      |crie (lomaxMeasure 1 3) 9 15 - 151885 / 100000| ≤ 1 / 2000 := by
  have c3_10 := lomaxOneThree_cell (p1 := 3) (pc := 6) (p2 := 10) (q := 1) (N1 := 64) (N2 := 64)
    (lo6 := 1455014) (hi6 := 1455626) (pr5 := 145535) (by decide +kernel) ⟨by decide, by decide⟩
  have c7_10 := lomaxOneThree_cell (p1 := 7) (pc := 8) (p2 := 10) (q := 1) (N1 := 64) (N2 := 64)
    (lo6 := 771473) (hi6 := 771733) (pr5 := 77164) (by decide +kernel) ⟨by decide, by decide⟩
  have c9_10 := lomaxOneThree_cell (p1 := 18) (pc := 19) (p2 := 20) (q := 2) (N1 := 64) (N2 := 64)
    (lo6 := 254347) (hi6 := 254414) (pr5 := 25439) (by decide +kernel) ⟨by decide, by decide⟩
  have c3_12 := lomaxOneThree_cell (p1 := 3) (pc := 7) (p2 := 12) (q := 1) (N1 := 64) (N2 := 64)
    (lo6 := 1696120) (hi6 := 1697048) (pr5 := 169662) (by decide +kernel) ⟨by decide, by decide⟩
  have c7_12 := lomaxOneThree_cell (p1 := 7) (pc := 9) (p2 := 12) (q := 1) (N1 := 64) (N2 := 64)
    (lo6 := 1262108) (hi6 := 1262470) (pr5 := 126233) (by decide +kernel) ⟨by decide, by decide⟩
  have c9_12 := lomaxOneThree_cell (p1 := 9) (pc := 10) (p2 := 12) (q := 1) (N1 := 64) (N2 := 64)
    (lo6 := 772344) (hi6 := 772612) (pr5 := 77252) (by decide +kernel) ⟨by decide, by decide⟩
  have c3_15 := lomaxOneThree_cell (p1 := 3) (pc := 8) (p2 := 15) (q := 1) (N1 := 96) (N2 := 96)
    (lo6 := 1964885) (hi6 := 1965528) (pr5 := 196523) (by decide +kernel) ⟨by decide, by decide⟩
  have c7_15 := lomaxOneThree_cell (p1 := 7) (pc := 11) (p2 := 15) (q := 1) (N1 := 64) (N2 := 64)
    (lo6 := 1914039) (hi6 := 1914643) (pr5 := 191438) (by decide +kernel) ⟨by decide, by decide⟩
  have c9_15 := lomaxOneThree_cell (p1 := 9) (pc := 12) (p2 := 15) (q := 1) (N1 := 64) (N2 := 64)
    (lo6 := 1518614) (hi6 := 1519016) (pr5 := 151885) (by decide +kernel) ⟨by decide, by decide⟩
  norm_num at c3_10 c7_10 c9_10 c3_12 c7_12 c9_12 c3_15 c7_15 c9_15 ⊢
  exact pack9 c3_10 c7_10 c9_10 c3_12 c7_12 c9_12 c3_15 c7_15 c9_15

/-- Table 1 Lomax parameterization discrepancy (`ArXiv.tex` L457 vs L476–486): under the paper's
defined survival convention `[λ / (λ + x)]^α` (`lomaxMeasure lam α`), Column 7 (`Lomax(2, 1)`,
`(3, 10)` printed `1.61098`) matches `lomaxMeasure (1 / 2) 2`, contradicting both `lomaxMeasure 2 1`
(`> 1.800`) and `lomaxMeasure 1 2` (`> 1.651`); Column 8 (`Lomax(3, 1)`, `(3, 10)` printed
`1.45535`) matches `lomaxMeasure 1 3`, contradicting `lomaxMeasure 3 1` (`> 1.807`). -/
theorem table1_lomax_param_mismatch :
    |crie (lomaxMeasure (1 / 2) 2) 3 10 - 161098 / 100000| ≤ 1 / 2000 ∧
      161098 / 100000 + 189 / 1000 ≤ crie (lomaxMeasure 2 1) 3 10 ∧
      161098 / 100000 + 40 / 1000 ≤ crie (lomaxMeasure 1 2) 3 10 ∧
    |crie (lomaxMeasure 1 3) 3 10 - 145535 / 100000| ≤ 1 / 2000 ∧
      145535 / 100000 + 351 / 1000 ≤ crie (lomaxMeasure 3 1) 3 10 := by
  have h21_base := crie_lomaxMeasure_bounds_of_check (α := 1) (p1 := 3) (pc := 6) (p2 := 10)
    (q := 2) (N1 := 64) (N2 := 64) (loNum := 900318) (hiNum := 900567) (targetDen := 1000000)
    (by decide +kernel)
  rw [Nat.cast_one] at h21_base
  have h21 : crie (lomaxMeasure 2 1) 3 10 = 2 * crie (lomaxMeasure 1 1) (3 / 2) 5 := by
    rw [crie_lomaxMeasure_scale two_pos one_pos (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have h12_base := crie_lomaxMeasure_bounds_of_check (α := 2) (p1 := 3) (pc := 6) (p2 := 10)
    (q := 1) (N1 := 64) (N2 := 64) (loNum := 1651688) (hiNum := 1652227) (targetDen := 1000000)
    (by decide +kernel)
  rw [Nat.cast_ofNat, Nat.cast_one, div_one, div_one] at h12_base
  have h31_base := crie_lomaxMeasure_bounds_of_check (α := 1) (p1 := 3) (pc := 6) (p2 := 10)
    (q := 3) (N1 := 64) (N2 := 64) (loNum := 602427) (hiNum := 602594) (targetDen := 1000000)
    (by decide +kernel)
  rw [Nat.cast_one] at h31_base
  have h31 : crie (lomaxMeasure 3 1) 3 10 = 3 * crie (lomaxMeasure 1 1) 1 (10 / 3) := by
    rw [crie_lomaxMeasure_scale (by norm_num : (0 : ℝ) < 3) one_pos (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have h21_lb : (161098 : ℝ) / 100000 + 189 / 1000 ≤ crie (lomaxMeasure 2 1) 3 10 := by
    rw [h21]; norm_num at h21_base; linarith [h21_base.1]
  have h12_lb : (161098 : ℝ) / 100000 + 40 / 1000 ≤ crie (lomaxMeasure 1 2) 3 10 := by
    linarith [h12_base.1]
  have h31_lb : (145535 : ℝ) / 100000 + 351 / 1000 ≤ crie (lomaxMeasure 3 1) 3 10 := by
    rw [h31]; norm_num at h31_base; linarith [h31_base.1]
  exact ⟨table1_lomax_half_two.2.2.1, h21_lb, h12_lb, table1_lomax_one_three.2.2.1, h31_lb⟩

private lemma lt_of_bounds {a b ua lb : ℝ} (ha : a ≤ ua) (hb : lb ≤ b) (hlt : ua < lb) :
    a < b :=
  lt_of_le_of_lt ha (lt_of_lt_of_le hlt hb)

/-- Strict row and column Table 1 monotonicity (`ArXiv.tex` L457–458) across all 5 quadrature
distributions (`PD(0.3, 0.9)`, `Exp(0.5)`, `Exp(1)`, `Lomax(1 / 2, 2)`, `Lomax(1, 3)`): strictly
decreasing in `τ₁` and strictly increasing in `τ₂` on the Table 1 grids. -/
theorem table1_quadrature_grid_monotonicity :
    (let μ := powerMeasure (3 / 10) (9 / 10);
      (crie μ (5 / 10) (6 / 10) < crie μ (3 / 10) (6 / 10) ∧
        crie μ (3 / 10) (6 / 10) < crie μ (1 / 10) (6 / 10) ∧
        crie μ (5 / 10) (7 / 10) < crie μ (3 / 10) (7 / 10) ∧
        crie μ (3 / 10) (7 / 10) < crie μ (1 / 10) (7 / 10) ∧
        crie μ (5 / 10) (9 / 10) < crie μ (3 / 10) (9 / 10) ∧
        crie μ (3 / 10) (9 / 10) < crie μ (1 / 10) (9 / 10)) ∧
      (crie μ (1 / 10) (6 / 10) < crie μ (1 / 10) (7 / 10) ∧
        crie μ (1 / 10) (7 / 10) < crie μ (1 / 10) (9 / 10) ∧
        crie μ (3 / 10) (6 / 10) < crie μ (3 / 10) (7 / 10) ∧
        crie μ (3 / 10) (7 / 10) < crie μ (3 / 10) (9 / 10) ∧
        crie μ (5 / 10) (6 / 10) < crie μ (5 / 10) (7 / 10) ∧
        crie μ (5 / 10) (7 / 10) < crie μ (5 / 10) (9 / 10))) ∧
    (∀ μ ∈ ({expMeasure (1 / 2), expMeasure 1, lomaxMeasure (1 / 2) 2,
        lomaxMeasure 1 3} : Set (Measure ℝ)),
      (crie μ 9 10 < crie μ 7 10 ∧ crie μ 7 10 < crie μ 3 10 ∧
        crie μ 9 12 < crie μ 7 12 ∧ crie μ 7 12 < crie μ 3 12 ∧
        crie μ 9 15 < crie μ 7 15 ∧ crie μ 7 15 < crie μ 3 15) ∧
      (crie μ 3 10 < crie μ 3 12 ∧ crie μ 3 12 < crie μ 3 15 ∧
        crie μ 7 10 < crie μ 7 12 ∧ crie μ 7 12 < crie μ 7 15 ∧
        crie μ 9 10 < crie μ 9 12 ∧ crie μ 9 12 < crie μ 9 15)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨h16l, h16u, _, h36l, h36u, _, h56l, h56u, _, h17l, h17u, _, h37l, h37u, _,
      h57l, h57u, _, h19l, h19u, _, h39l, h39u, _, h59l, h59u, _⟩ := table1_power_three_tenths
    exact ⟨⟨lt_of_bounds h56u h36l (by norm_num), lt_of_bounds h36u h16l (by norm_num),
        lt_of_bounds h57u h37l (by norm_num), lt_of_bounds h37u h17l (by norm_num),
        lt_of_bounds h59u h39l (by norm_num), lt_of_bounds h39u h19l (by norm_num)⟩,
      ⟨lt_of_bounds h16u h17l (by norm_num), lt_of_bounds h17u h19l (by norm_num),
        lt_of_bounds h36u h37l (by norm_num), lt_of_bounds h37u h39l (by norm_num),
        lt_of_bounds h56u h57l (by norm_num), lt_of_bounds h57u h59l (by norm_num)⟩⟩
  · intro μ hμ
    rcases hμ with rfl | rfl | rfl | rfl
    · obtain ⟨h310l, h310u, _, h710l, h710u, _, h910l, h910u, _, h312l, h312u, _,
        h712l, h712u, _, h912l, h912u, _, h315l, h315u, _, h715l, h715u, _,
        h915l, h915u, _⟩ := table1_exp_half
      exact ⟨⟨lt_of_bounds h910u h710l (by norm_num), lt_of_bounds h710u h310l (by norm_num),
          lt_of_bounds h912u h712l (by norm_num), lt_of_bounds h712u h312l (by norm_num),
          lt_of_bounds h915u h715l (by norm_num), lt_of_bounds h715u h315l (by norm_num)⟩,
        ⟨lt_of_bounds h310u h312l (by norm_num), lt_of_bounds h312u h315l (by norm_num),
          lt_of_bounds h710u h712l (by norm_num), lt_of_bounds h712u h715l (by norm_num),
          lt_of_bounds h910u h912l (by norm_num), lt_of_bounds h912u h915l (by norm_num)⟩⟩
    · obtain ⟨h310l, h310u, _, h710l, h710u, _, h910l, h910u, _, h312l, h312u, _,
        h712l, h712u, _, h912l, h912u, _, h315l, h315u, _, h715l, h715u, _,
        h915l, h915u, _⟩ := table1_exp_one
      exact ⟨⟨lt_of_bounds h910u h710l (by norm_num), lt_of_bounds h710u h310l (by norm_num),
          lt_of_bounds h912u h712l (by norm_num), lt_of_bounds h712u h312l (by norm_num),
          lt_of_bounds h915u h715l (by norm_num), lt_of_bounds h715u h315l (by norm_num)⟩,
        ⟨lt_of_bounds h310u h312l (by norm_num), lt_of_bounds h312u h315l (by norm_num),
          lt_of_bounds h710u h712l (by norm_num), lt_of_bounds h712u h715l (by norm_num),
          lt_of_bounds h910u h912l (by norm_num), lt_of_bounds h912u h915l (by norm_num)⟩⟩
    · obtain ⟨h310l, h310u, _, h710l, h710u, _, h910l, h910u, _, h312l, h312u, _,
        h712l, h712u, _, h912l, h912u, _, h315l, h315u, _, h715l, h715u, _,
        h915l, h915u, _⟩ := table1_lomax_half_two
      exact ⟨⟨lt_of_bounds h910u h710l (by norm_num), lt_of_bounds h710u h310l (by norm_num),
          lt_of_bounds h912u h712l (by norm_num), lt_of_bounds h712u h312l (by norm_num),
          lt_of_bounds h915u h715l (by norm_num), lt_of_bounds h715u h315l (by norm_num)⟩,
        ⟨lt_of_bounds h310u h312l (by norm_num), lt_of_bounds h312u h315l (by norm_num),
          lt_of_bounds h710u h712l (by norm_num), lt_of_bounds h712u h715l (by norm_num),
          lt_of_bounds h910u h912l (by norm_num), lt_of_bounds h912u h915l (by norm_num)⟩⟩
    · obtain ⟨h310l, h310u, _, h710l, h710u, _, h910l, h910u, _, h312l, h312u, _,
        h712l, h712u, _, h912l, h912u, _, h315l, h315u, _, h715l, h715u, _,
        h915l, h915u, _⟩ := table1_lomax_one_three
      exact ⟨⟨lt_of_bounds h910u h710l (by norm_num), lt_of_bounds h710u h310l (by norm_num),
          lt_of_bounds h912u h712l (by norm_num), lt_of_bounds h712u h312l (by norm_num),
          lt_of_bounds h915u h715l (by norm_num), lt_of_bounds h715u h315l (by norm_num)⟩,
        ⟨lt_of_bounds h310u h312l (by norm_num), lt_of_bounds h312u h315l (by norm_num),
          lt_of_bounds h710u h712l (by norm_num), lt_of_bounds h712u h715l (by norm_num),
          lt_of_bounds h910u h912l (by norm_num), lt_of_bounds h912u h915l (by norm_num)⟩⟩

end Table1QuadratureResults

end Papers.arxiv_2603_16037
