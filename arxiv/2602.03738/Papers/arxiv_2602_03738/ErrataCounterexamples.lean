module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Nugent, Carmen Calatayud Fernandez,
   Susana N. Gomes, "Emergent structures in coupled opinion and network dynamics",
   arXiv:2602.03738 (v1), https://arxiv.org/abs/2602.03738v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03738.Model

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Counterexamples to Overstated Claims in Sections 3.2 and 4.1

Formalizes explicit trajectory counterexamples demonstrating mathematical discrepancies in
Nugent, Calatayud Fernández, and Gomes (`arXiv:2602.03738v1`):

1. `counterexample_thm_3_1_asymmetric`: Theorem 3.1 (`Thm: Exp, logistic weight dynamics`,
   `main.tex:255-257`) asserts that under $\phi(r) > c > 0$ on $[-2, 2]$ and arbitrary weight
   dynamics satisfying `Assumption group: weight dynamics`, every pair $(i, j)$ satisfies
   $x_j(t) - x_i(t) \to 0$ or $w_{ij}(t) \to 0$. The proof (`main.tex:293`) tacitly assumes
   symmetric weights $w_{\tilde{m}, j} = w_{j, \tilde{m}}$; for asymmetric weight dynamics on a
   symmetric strongly connected initial network of $3$ agents, $w_{10}(t) = 1/2$ persists while
   $x_0(t) \le -1 + \ln 2 < 0 = x_1(t)$ for all $t \ge 0$.
2. `counterexample_cor_3_3_unit_weight`: Corollary 3.3 (`Corollary: limit of w_ij (exp,logistic)`,
   `main.tex:315-323`) states that under logistic weight dynamics $w_{ij}(t) \to 0$ whenever
   $2\phi(0) \le 1$, overlooking the upper equilibrium $w_{ij}(0) = 1$ where $w_{ij}(t) \equiv 1$.
3. `counterexample_cor_3_3_half_phi`: Corollary 3.3 (`Corollary: limit of w_ij (exp,logistic)`,
   `main.tex:315-323`) also fails at the boundary $2\phi(0) = 1$ even when $w_{01}(0) \in (0, 1)$:
   with $\phi(r) \equiv 1/2 > 1/4$, $x_i(t) \equiv 0$, and $w_{01}(0) = 1/2$, we have
   $w_{01}(t) \equiv 1/2 \not\to 0$ and $\not\to 1$.
4. `counterexample_cor_3_4_asymmetric`: Corollary 3.4 (`main.tex:328-333`) asserts that under
   logistic weight dynamics, $w_{ij}(0) = 1$ forces $i, j$ into the same opinion cluster; without
   weight symmetry ($w_{ij}(0) = w_{ji}(0)$), a strongly connected $N = 3$ logistic trajectory
   satisfies $w_{12}(t) \equiv 1$ while $x_2(t) - x_1(t) > 1/2$ for all $t \ge 0$.
5. `counterexample_prop_4_1_unnormalized`: Proposition 4.1 (`Prop: BC, memory weight dynamics`,
   `main.tex:375-377`) states that under memory weight dynamics with a smooth bounded confidence
   interaction function $\phi$ of radius $R \in (0, 2)$, $x_j(t) - x_i(t) \to 0$ implies
   $w_{ij}(t) \to 1$, omitting the normalization $\phi(0) = 1$; in general $w_{ij}(t) \to \phi(0)$.
6. `counterexample_orderParameter_eq_one_flatTop` and
   `counterexample_orderParameter_tendsto_one_flatTop`: Section 2 (`eqn: order parameter`,
   `main.tex:71-75`) claims that assuming $\phi(0) = 1 = \max_{[-2,2]} \phi$, $Q = 1$ gives an
   equivalent description of consensus; for flat-top $\phi(r) = \max(1/4, \min(1, 3/2 - |r|))$,
   both a static state $x = (-1/8, 1/8)$ and a symmetric coupled trajectory satisfy $Q = 1$ (resp.
   $Q(x(t)) \to 1$) without consensus unless $0$ is the unique maximizer of $\phi$ on $[-2, 2]$.
7. `standing_assumptions_nonvacuous`: non-vacuity witness showing `StandardAssumptions`,
   `WeightDynamicsAssumptions`, and `IsLogisticWeightDynamics` hold jointly on a non-degenerate
   $3$-agent trajectory with strictly ordered initial opinions.

## Source correspondence

- `main.tex`: Section 2 order parameter (`eqn: order parameter`,
  lines 71–75), Theorem 3.1 (`Thm: Exp, logistic weight dynamics`, lines 255–302), Corollary 3.3
  (`Corollary: limit of w_ij (exp,logistic)`, lines 315–326), Corollary 3.4 (lines 328–333),
  Definition 4.1 (lines 357–359), and Proposition 4.1 (`Prop: BC, memory weight dynamics`,
  lines 375–402).

## Formalization Notes

- Each counterexample theorem in this module provides a verified witness corresponding to an
  entry in `README.md#formalization-notes`.
-/

open Filter Topology
open scoped BigOperators

namespace Papers.arxiv_2602_03738

public section

private noncomputable def asymG (t : ℝ) : ℝ :=
  (1 + (1 / 2 : ℝ) * Real.exp (-t)) / (3 / 2 : ℝ)

private noncomputable def asymU (t : ℝ) : ℝ :=
  (asymG t) ^ ((1 : ℝ) / 4)

private lemma asymG_pos (t : ℝ) : 0 < asymG t := by
  dsimp only [asymG]
  have := Real.exp_pos (-t)
  positivity

private lemma asymG_zero : asymG 0 = 1 := by
  dsimp only [asymG]
  simp only [neg_zero, Real.exp_zero]
  norm_num

private lemma asymG_bounds {t : ℝ} (ht : 0 ≤ t) :
    (2 / 3 : ℝ) < asymG t ∧ asymG t ≤ 1 := by
  dsimp only [asymG]
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_asymG (t : ℝ) :
    HasDerivAt asymG (-(1 / 2 : ℝ) * Real.exp (-t) / (3 / 2 : ℝ)) t := by
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    convert (hasDerivAt_neg t).exp using 1
    ring
  have hnum : HasDerivAt (fun s : ℝ => 1 + (1 / 2 : ℝ) * Real.exp (-s))
      (-(1 / 2 : ℝ) * Real.exp (-t)) t := by
    convert (hexp.const_mul (1 / 2 : ℝ)).const_add 1 using 1
    ring
  exact hnum.div_const (3 / 2 : ℝ)

private lemma asymU_zero : asymU 0 = 1 := by
  simp [asymU, asymG_zero]

private lemma asymU_bounds {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) < asymU t ∧ asymU t ≤ 1 := by
  obtain ⟨hg_gt, hg_le⟩ := asymG_bounds ht
  have hg_pos := asymG_pos t
  refine ⟨?_, ?_⟩
  · have h16 : ((1 / 2 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = 1 / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h16]
    exact Real.rpow_lt_rpow (by norm_num) (by linarith) (by norm_num)
  · calc asymU t = (asymG t) ^ ((1 : ℝ) / 4) := rfl
      _ ≤ (1 : ℝ) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (le_of_lt hg_pos) hg_le (by norm_num)
      _ = 1 := Real.one_rpow _

private lemma hasDerivAt_asymU (t : ℝ) :
    HasDerivAt asymU
      (-((1 / (1 + (1 / 2 : ℝ) * Real.exp (-t))) *
        ((1 / 2 : ℝ) * Real.exp (-t) * (1 / 4 : ℝ) * asymU t))) t := by
  have hg_pos := asymG_pos t
  have hrpow : HasDerivAt (fun y : ℝ => y ^ ((1 : ℝ) / 4))
      (((1 : ℝ) / 4) * (asymG t) ^ ((1 : ℝ) / 4 - 1)) (asymG t) :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hg_pos))
  have hpow_rel : (asymG t) ^ ((1 : ℝ) / 4 - 1) = asymU t / asymG t := by
    rw [Real.rpow_sub hg_pos, Real.rpow_one, div_eq_mul_inv]
    rfl
  refine (hrpow.comp t (hasDerivAt_asymG t)).congr_deriv ?_
  rw [hpow_rel]
  dsimp only [asymG]
  have hden1 : (3 / 2 : ℝ) ≠ 0 := by norm_num
  have hden2 : 1 + (1 / 2 : ℝ) * Real.exp (-t) ≠ 0 := by
    have := Real.exp_pos (-t)
    linarith
  field_simp [hden1, hden2]

private noncomputable def asymX (t : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then -asymU t else if i = 1 then 0 else asymU t

private noncomputable def asymW (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    if i = j then 1
    else if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 1) then (1 / 2 : ℝ) * Real.exp (-t)
    else if (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) then 1 / 2
    else 0

private def asymFPlus : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun _ => 0

private noncomputable def asymFMinus :
    Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun wm => Matrix.of fun i j =>
    if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 1) then (4 / 3 : ℝ) * wm i j else 0

/-- **Counterexample to Theorem 3.1** (`Thm: Exp, logistic weight dynamics`, `main.tex:255-257`):
for $N = 3$ agents with $\phi(r) \equiv 1/4 > 1/8$ on $[-2, 2]$, a symmetric strongly connected
initial network $w(0)$, and asymmetric weight dynamics satisfying `WeightDynamicsAssumptions`,
the off-diagonal edge weight $w_{10}(t) = 1/2$ never vanishes while
$x_0(t) \le -1 + \ln 2 < 0 = x_1(t)$ for all $t \ge 0$, so neither $x_0(t) - x_1(t) \to 0$ nor
$w_{10}(t) \to 0$. -/
theorem counterexample_thm_3_1_asymmetric :
    ∃ (φ : ℝ → ℝ) (fPlus fMinus : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
      (x : ℝ → Fin 3 → ℝ) (w : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
      IsCoupledTrajectory 3 φ fPlus fMinus x w ∧
      StandardAssumptions 3 φ (x 0) (w 0) ∧
      (w 0).IsSymm ∧
      WeightDynamicsAssumptions 3 fPlus fMinus ∧
      (0 < (1 / 8 : ℝ) ∧ ∀ r ∈ Set.Icc (-2 : ℝ) 2, (1 / 8 : ℝ) < φ r) ∧
      (∀ t ≥ (0 : ℝ),
        x t 0 ≤ -1 + Real.log 2 ∧ -1 + Real.log 2 < 0 ∧ x t 1 = 0 ∧ w t 1 0 = 1 / 2) ∧
      (¬ Tendsto (fun t => x t 0 - x t 1) atTop (𝓝 0) ∧
        ¬ Tendsto (fun t => w t 1 0) atTop (𝓝 0)) := by
  refine ⟨fun _ => (1 / 4 : ℝ), asymFPlus, asymFMinus, asymX, asymW, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht i
      obtain ⟨hu_gt, hu_le⟩ := asymU_bounds ht
      fin_cases i <;> dsimp only <;> simp [asymX] <;> constructor <;> linarith
    · intro t ht i j
      have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
      have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      simp only [asymW, Matrix.of_apply, Set.mem_Icc]
      split_ifs <;> constructor <;> linarith
    · intro t ht i
      fin_cases i <;> dsimp only <;> simp [asymW]
    · intro t ht i
      have hd0 : HasDerivAt (fun s => asymX s 0)
          ((1 / degree (asymW t) 0) *
            ∑ j ∈ Finset.univ.erase (0 : Fin 3),
              asymW t 0 j * (1 / 4 : ℝ) * (asymX t j - asymX t 0)) t := by
        have hdeg : degree (asymW t) 0 = 1 + (1 / 2 : ℝ) * Real.exp (-t) := by
          rw [degree_eq_sum, Fin.sum_univ_three]; simp [asymW]
        have hsum : ∑ j ∈ Finset.univ.erase (0 : Fin 3),
            asymW t 0 j * (1 / 4 : ℝ) * (asymX t j - asymX t 0) =
            (1 / 2 : ℝ) * Real.exp (-t) * (1 / 4 : ℝ) * asymU t := by
          have her : (Finset.univ.erase (0 : Fin 3) : Finset (Fin 3)) = {1, 2} := by decide
          rw [her, Finset.sum_pair (by decide)]; simp [asymW, asymX]
        convert (hasDerivAt_asymU t).neg using 1
        · ext s; simp [asymX]
        · rw [hdeg, hsum]; ring
      have hd1 : HasDerivAt (fun s => asymX s 1)
          ((1 / degree (asymW t) 1) *
            ∑ j ∈ Finset.univ.erase (1 : Fin 3),
              asymW t 1 j * (1 / 4 : ℝ) * (asymX t j - asymX t 1)) t := by
        have hsum : ∑ j ∈ Finset.univ.erase (1 : Fin 3),
            asymW t 1 j * (1 / 4 : ℝ) * (asymX t j - asymX t 1) = 0 := by
          have her : (Finset.univ.erase (1 : Fin 3) : Finset (Fin 3)) = {0, 2} := by decide
          rw [her, Finset.sum_pair (by decide)]; simp [asymW, asymX]
        convert hasDerivAt_const t (0 : ℝ) using 1
        · ext s; simp [asymX]
        · rw [hsum, mul_zero]
      have hd2 : HasDerivAt (fun s => asymX s 2)
          ((1 / degree (asymW t) 2) *
            ∑ j ∈ Finset.univ.erase (2 : Fin 3),
              asymW t 2 j * (1 / 4 : ℝ) * (asymX t j - asymX t 2)) t := by
        have hdeg : degree (asymW t) 2 = 1 + (1 / 2 : ℝ) * Real.exp (-t) := by
          rw [degree_eq_sum, Fin.sum_univ_three]; simp [asymW]; ring
        have hsum : ∑ j ∈ Finset.univ.erase (2 : Fin 3),
            asymW t 2 j * (1 / 4 : ℝ) * (asymX t j - asymX t 2) =
            -((1 / 2 : ℝ) * Real.exp (-t) * (1 / 4 : ℝ) * asymU t) := by
          have her : (Finset.univ.erase (2 : Fin 3) : Finset (Fin 3)) = {0, 1} := by decide
          rw [her, Finset.sum_pair (by decide)]; simp [asymW, asymX]
        convert hasDerivAt_asymU t using 1
        · ext s; simp [asymX]
        · rw [hdeg, hsum]; ring
      fin_cases i
      exacts [hd0, hd1, hd2]
    · intro t ht i j hij
      have hexp_half : HasDerivAt (fun s => (1 / 2 : ℝ) * Real.exp (-s))
          (-(1 / 2 : ℝ) * Real.exp (-t)) t := by
        have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
          convert (hasDerivAt_neg t).exp using 1
          ring
        convert hexp.const_mul (1 / 2 : ℝ) using 1
        ring
      have hw01 : HasDerivAt (fun s => asymW s 0 1)
          ((1 / 4 : ℝ) * asymFPlus (asymW t) 0 1 - (1 - 1 / 4) * asymFMinus (asymW t) 0 1) t := by
        convert hexp_half using 1
        · ext s; simp [asymW]
        · simp [asymW, asymFPlus, asymFMinus]; ring
      have hw02 : HasDerivAt (fun s => asymW s 0 2)
          ((1 / 4 : ℝ) * asymFPlus (asymW t) 0 2 - (1 - 1 / 4) * asymFMinus (asymW t) 0 2) t := by
        convert hasDerivAt_const t (0 : ℝ) using 1
        · ext s; simp [asymW]
        · simp [asymW, asymFPlus, asymFMinus]
      have hw10 : HasDerivAt (fun s => asymW s 1 0)
          ((1 / 4 : ℝ) * asymFPlus (asymW t) 1 0 - (1 - 1 / 4) * asymFMinus (asymW t) 1 0) t := by
        convert hasDerivAt_const t (1 / 2 : ℝ) using 1
        · ext s; simp [asymW]
        · simp [asymW, asymFPlus, asymFMinus]
      have hw12 : HasDerivAt (fun s => asymW s 1 2)
          ((1 / 4 : ℝ) * asymFPlus (asymW t) 1 2 - (1 - 1 / 4) * asymFMinus (asymW t) 1 2) t := by
        convert hasDerivAt_const t (1 / 2 : ℝ) using 1
        · ext s; simp [asymW]
        · simp [asymW, asymFPlus, asymFMinus]
      have hw20 : HasDerivAt (fun s => asymW s 2 0)
          ((1 / 4 : ℝ) * asymFPlus (asymW t) 2 0 - (1 - 1 / 4) * asymFMinus (asymW t) 2 0) t := by
        convert hasDerivAt_const t (0 : ℝ) using 1
        · ext s; simp [asymW]
        · simp [asymW, asymFPlus, asymFMinus]
      have hw21 : HasDerivAt (fun s => asymW s 2 1)
          ((1 / 4 : ℝ) * asymFPlus (asymW t) 2 1 - (1 - 1 / 4) * asymFMinus (asymW t) 2 1) t := by
        convert hexp_half using 1
        · ext s; simp [asymW]
        · simp [asymW, asymFPlus, asymFMinus]; ring
      fin_cases i <;> fin_cases j
      exacts [absurd rfl hij, hw01, hw02, hw10, absurd rfl hij, hw12, hw20, hw21, absurd rfl hij]
    · intro t ht i
      have hd0 : HasDerivAt (fun s => asymW s 0 0) 0 t := by
        convert hasDerivAt_const t (1 : ℝ) using 1; ext s; simp [asymW]
      have hd1 : HasDerivAt (fun s => asymW s 1 1) 0 t := by
        convert hasDerivAt_const t (1 : ℝ) using 1; ext s; simp [asymW]
      have hd2 : HasDerivAt (fun s => asymW s 2 2) 0 t := by
        convert hasDerivAt_const t (1 : ℝ) using 1; ext s; simp [asymW]
      fin_cases i
      exacts [hd0, hd1, hd2]
  · refine ⟨⟨0, fun _ _ _ _ => by simp⟩, fun _ _ => by norm_num, fun _ _ => rfl,
      by norm_num, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> dsimp only <;> simp [asymX, asymU_zero]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only <;> simp [asymX, asymU_zero] at hij ⊢
    · intro i j
      fin_cases i <;> fin_cases j <;> dsimp only <;> simp [asymW] <;> norm_num
    · intro i
      fin_cases i <;> dsimp only <;> simp [asymW]
    · intro i j
      have h01 : (asymW 0).supportDigraph.Adj 0 1 := by simp [asymW]
      have h10 : (asymW 0).supportDigraph.Adj 1 0 := by simp [asymW]
      have h12 : (asymW 0).supportDigraph.Adj 1 2 := by simp [asymW]
      have h21 : (asymW 0).supportDigraph.Adj 2 1 := by simp [asymW]
      fin_cases i <;> fin_cases j
      exacts [.refl, .single h01, .tail (.single h01) h12,
        .single h10, .refl, .single h12,
        .tail (.single h21) h10, .single h21, .refl]
  · ext i j
    fin_cases i <;> fin_cases j <;> dsimp only <;> simp [asymW]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro wm hwm i j
      refine ⟨by simp [asymFPlus], ?_⟩
      simp only [asymFMinus, Matrix.of_apply]
      split_ifs
      · have := (hwm i j).1; positivity
      · exact le_rfl
    · refine ⟨0, 4 / 3, le_rfl, by norm_num, ?_, ?_⟩
      · intro w₁ _ w₂ _ i j
        simp [asymFPlus]
      · intro w₁ _ w₂ _ i j
        simp only [asymFMinus, Matrix.of_apply]
        split_ifs
        · rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
          exact mul_le_mul_of_nonneg_left (abs_entry_sub_le_matrixDist w₁ w₂ i j) (by norm_num)
        · simp only [sub_self, abs_zero]
          exact mul_nonneg (by norm_num) (matrixDist_nonneg w₁ w₂)
    · intro _ _ _ _ _; rfl
    · intro wm _ i j h0
      simp only [asymFMinus, Matrix.of_apply]
      split_ifs
      · simp [h0]
      · rfl
  · exact ⟨by norm_num, fun _ _ => by norm_num⟩
  · have hlog_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
          linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
        have h2 : Real.exp (-1 / 2 : ℝ) = (Real.exp (1 / 2 : ℝ))⁻¹ := by
          rw [← Real.exp_neg]; ring_nf
        rw [h2, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1
        linarith
      calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
        _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp
    have hlog_hi : Real.log 2 < 1 := by
      have hexp : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
      calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) hexp
        _ = 1 := Real.log_exp 1
    intro t ht
    obtain ⟨hu_gt, _⟩ := asymU_bounds ht
    refine ⟨?_, by linarith, by simp [asymX], by simp [asymW]⟩
    have hx0 : asymX t 0 = -asymU t := by simp [asymX]
    linarith
  · refine ⟨?_, ?_⟩
    · intro hlim
      obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hlim) (1 / 4 : ℝ) (by norm_num)
      have h := hT (max T 0) (le_max_left T 0)
      obtain ⟨hu_gt, _⟩ := asymU_bounds (le_max_right T 0)
      have hx0 : asymX (max T 0) 0 = -asymU (max T 0) := by simp [asymX]
      have hx1 : asymX (max T 0) 1 = 0 := by simp [asymX]
      rw [Real.dist_eq, sub_zero, hx0, hx1, sub_zero, abs_neg,
        abs_of_pos (by linarith)] at h
      linarith
    · intro hlim
      have heq : (fun t => asymW t 1 0) = fun _ => (1 / 2 : ℝ) := by ext t; simp [asymW]
      rw [heq] at hlim
      have h0 := tendsto_nhds_unique hlim tendsto_const_nhds
      norm_num at h0

/-- **Counterexample to Corollary 3.3** (`Corollary: limit of w_ij (exp,logistic)`,
`main.tex:315-323`): for $N = 2$ agents with $\phi(r) \equiv 1/4 > 1/8$ on $[-2, 2]$ and initial
weights $w_{ij}(0) = 1$, we have $2\phi(0) = 1/2 \le 1$, yet under logistic weight dynamics
$w_{ij}(t) = 1 \to 1 \ne 0$ for all $i, j$. -/
theorem counterexample_cor_3_3_unit_weight :
    ∃ (φ : ℝ → ℝ) (x : ℝ → Fin 2 → ℝ) (w : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      IsCoupledTrajectory 2 φ (logisticF 2) (logisticF 2) x w ∧
      StandardAssumptions 2 φ (x 0) (w 0) ∧
      (0 < (1 / 8 : ℝ) ∧ ∀ r ∈ Set.Icc (-2 : ℝ) 2, (1 / 8 : ℝ) < φ r) ∧
      2 * φ 0 ≤ 1 ∧
      ∀ i j : Fin 2,
        w 0 i j = 1 ∧ (∀ t ≥ (0 : ℝ), w t i j = 1) ∧
        Tendsto (fun t => w t i j) atTop (𝓝 1) ∧
        ¬ Tendsto (fun t => w t i j) atTop (𝓝 0) := by
  let wOne : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => 1
  refine ⟨fun _ => (1 / 4 : ℝ), fun _ _ => 0, fun _ => wOne, ?_, ?_, ?_, by norm_num, ?_⟩
  · refine ⟨fun _ _ _ => ⟨by norm_num, by norm_num⟩, fun _ _ _ _ => ⟨zero_le_one, le_rfl⟩,
      fun _ _ _ => rfl, ?_, ?_, ?_⟩
    · intro t _ i
      convert hasDerivAt_const t (0 : ℝ) using 1
      simp
    · intro t _ i j _
      convert hasDerivAt_const t (wOne i j) using 1
      rw [logisticF_apply]
      norm_num
    · intro t _ i
      exact hasDerivAt_const t (1 : ℝ)
  · refine ⟨⟨0, fun _ _ _ _ => by simp⟩, fun _ _ => by norm_num, fun _ _ => rfl,
      by norm_num, fun _ => ⟨by norm_num, by norm_num⟩, fun _ _ _ => le_rfl,
      fun _ _ => ⟨zero_le_one, le_rfl⟩, fun _ => rfl, ?_⟩
    intro i j
    exact .single (show (0 : ℝ) < 1 by norm_num)
  · exact ⟨by norm_num, fun _ _ => by norm_num⟩
  · intro i j
    refine ⟨rfl, fun _ _ => rfl, tendsto_const_nhds, fun h0 => ?_⟩
    have h := tendsto_nhds_unique h0 tendsto_const_nhds
    norm_num at h

/-- **Boundary sharpness counterexample to Corollary 3.3**
(`Corollary: limit of w_ij (exp,logistic)`, `main.tex:315-323`): for $N = 2$ agents with
$\phi(r) \equiv 1/2 > 1/4$ on $[-2, 2]$, symmetric initial weights $w_{01}(0) = 1/2 \in (0, 1)$,
and $x_i(t) \equiv 0$ (so $x_1(t) - x_0(t) \to 0$), we have $2\phi(0) = 1 \not> 1$ yet
$w_{01}(t) \equiv 1/2$, so neither $w_{01}(t) \to 0$ nor $w_{01}(t) \to 1$. -/
theorem counterexample_cor_3_3_half_phi :
    ∃ (φ : ℝ → ℝ) (x : ℝ → Fin 2 → ℝ) (w : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      IsCoupledTrajectory 2 φ (logisticF 2) (logisticF 2) x w ∧
      StandardAssumptions 2 φ (x 0) (w 0) ∧
      (w 0).IsSymm ∧
      (0 < (1 / 4 : ℝ) ∧ ∀ r ∈ Set.Icc (-2 : ℝ) 2, (1 / 4 : ℝ) < φ r) ∧
      ¬ (2 * φ 0 > 1) ∧
      (0 < w 0 0 1 ∧ w 0 0 1 < 1) ∧
      Tendsto (fun t => x t 1 - x t 0) atTop (𝓝 0) ∧
      (∀ t ≥ (0 : ℝ), w t 0 1 = 1 / 2) ∧
      ¬ Tendsto (fun t => w t 0 1) atTop (𝓝 0) ∧
      ¬ Tendsto (fun t => w t 0 1) atTop (𝓝 1) := by
  set wConst : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = j then 1 else 1 / 2
  refine ⟨fun _ => (1 / 2 : ℝ), fun _ _ => 0, fun _ => wConst,
    ?_, ?_, ?_, ?_, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ _ => ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ i j
      simp only [wConst, Matrix.of_apply]
      split_ifs <;> constructor <;> norm_num
    · intro _ _ i
      simp [wConst]
    · intro t _ i
      convert hasDerivAt_const t (0 : ℝ) using 1
      simp
    · intro t _ i j _
      convert hasDerivAt_const t (wConst i j) using 1
      simp [logisticF_apply]
      ring
    · intro t _ i
      exact hasDerivAt_const t (wConst i i)
  · refine ⟨⟨0, fun _ _ _ _ => by simp⟩, fun _ _ => ⟨by norm_num, by norm_num⟩, fun _ _ => rfl,
      by norm_num, fun _ => ⟨by norm_num, by norm_num⟩, fun _ _ _ => le_rfl, ?_,
      fun _ => by simp [wConst], ?_⟩
    · intro i j
      simp only [wConst, Matrix.of_apply]
      split_ifs <;> constructor <;> norm_num
    · intro i j
      fin_cases i <;> fin_cases j <;> dsimp only
      exacts [.refl, .single (by simp [wConst]), .single (by simp [wConst]), .refl]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [wConst]
  · exact ⟨by norm_num, fun _ _ => by norm_num⟩
  · simp [wConst]; norm_num
  · simp
  · intro _ _; simp [wConst]
  · have heq : (fun _ : ℝ => wConst 0 1) = fun _ => (1 / 2 : ℝ) := by ext; simp [wConst]
    rw [heq]
    intro h0
    have h := tendsto_nhds_unique h0 tendsto_const_nhds
    norm_num at h
  · have heq : (fun _ : ℝ => wConst 0 1) = fun _ => (1 / 2 : ℝ) := by ext; simp [wConst]
    rw [heq]
    intro h1
    have h := tendsto_nhds_unique h1 tendsto_const_nhds
    norm_num at h

private noncomputable def asymLogSigma (t : ℝ) : ℝ :=
  (1 + Real.exp (t / 2))⁻¹

private noncomputable def asymLogG (t : ℝ) : ℝ :=
  (1 + 2 * Real.exp (-t / 2)) / 3

private noncomputable def asymLogU (t : ℝ) : ℝ :=
  (asymLogG t) ^ ((1 : ℝ) / 4)

private lemma asymLogSigma_zero : asymLogSigma 0 = 1 / 2 := by
  simp [asymLogSigma]
  norm_num

private lemma asymLogSigma_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 < asymLogSigma t ∧ asymLogSigma t ≤ 1 / 2 := by
  dsimp only [asymLogSigma]
  have hexp : 1 ≤ Real.exp (t / 2) := Real.one_le_exp (by linarith)
  refine ⟨inv_pos.mpr (by linarith), ?_⟩
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

private lemma hasDerivAt_asymLogSigma (t : ℝ) :
    HasDerivAt asymLogSigma
      (-((1 / 2 : ℝ) * asymLogSigma t * (1 - asymLogSigma t))) t := by
  have hden : 1 + Real.exp (t / 2) ≠ 0 := by linarith [Real.exp_pos (t / 2)]
  have hexp : HasDerivAt (fun s => 1 + Real.exp (s / 2)) ((1 / 2 : ℝ) * Real.exp (t / 2)) t := by
    have hdiv : HasDerivAt (fun s : ℝ => s / 2) (1 / 2 : ℝ) t := by
      convert (hasDerivAt_id t).div_const (2 : ℝ) using 1
      norm_num
    convert hdiv.exp.const_add (1 : ℝ) using 1
    ring
  refine (hexp.inv hden).congr_deriv ?_
  dsimp only [asymLogSigma]
  field_simp [hden]
  ring

private lemma asymLogG_pos (t : ℝ) : 0 < asymLogG t := by
  dsimp only [asymLogG]
  have := Real.exp_pos (-t / 2)
  positivity

private lemma asymLogG_zero : asymLogG 0 = 1 := by
  dsimp only [asymLogG]
  simp only [neg_zero, zero_div, Real.exp_zero]
  norm_num

private lemma asymLogG_bounds {t : ℝ} (ht : 0 ≤ t) :
    (1 / 3 : ℝ) < asymLogG t ∧ asymLogG t ≤ 1 := by
  dsimp only [asymLogG]
  have hexp_pos : 0 < Real.exp (-t / 2) := Real.exp_pos _
  have hexp_le : Real.exp (-t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_asymLogG (t : ℝ) :
    HasDerivAt asymLogG (-(Real.exp (-t / 2)) / 3) t := by
  have hlin : HasDerivAt (fun s : ℝ => -s / 2) (-1 / 2 : ℝ) t := by
    convert (hasDerivAt_id t).neg.div_const (2 : ℝ) using 1
    norm_num
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s / 2)) (-1 / 2 * Real.exp (-t / 2)) t := by
    convert hlin.exp using 1
    ring
  have hnum : HasDerivAt (fun s : ℝ => 1 + 2 * Real.exp (-s / 2)) (-Real.exp (-t / 2)) t := by
    convert (hexp.const_mul (2 : ℝ)).const_add (1 : ℝ) using 1
    ring
  exact hnum.div_const (3 : ℝ)

private lemma asymLogU_zero : asymLogU 0 = 1 := by
  simp [asymLogU, asymLogG_zero]

private lemma asymLogU_bounds {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) < asymLogU t ∧ asymLogU t ≤ 1 := by
  obtain ⟨hg_gt, hg_le⟩ := asymLogG_bounds ht
  have hg_pos := asymLogG_pos t
  refine ⟨?_, ?_⟩
  · have h16 : ((1 / 2 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = 1 / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h16]
    exact Real.rpow_lt_rpow (by norm_num) (by linarith) (by norm_num)
  · calc asymLogU t = (asymLogG t) ^ ((1 : ℝ) / 4) := rfl
      _ ≤ (1 : ℝ) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (le_of_lt hg_pos) hg_le (by norm_num)
      _ = 1 := Real.one_rpow _

private lemma hasDerivAt_asymLogU (t : ℝ) :
    HasDerivAt asymLogU
      (-((1 / (1 + asymLogSigma t)) * (asymLogSigma t * (1 / 4 : ℝ) * asymLogU t))) t := by
  have hg_pos := asymLogG_pos t
  have hrpow : HasDerivAt (fun y : ℝ => y ^ ((1 : ℝ) / 4))
      (((1 : ℝ) / 4) * (asymLogG t) ^ ((1 : ℝ) / 4 - 1)) (asymLogG t) :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hg_pos))
  have hpow_rel : (asymLogG t) ^ ((1 : ℝ) / 4 - 1) = asymLogU t / asymLogG t := by
    rw [Real.rpow_sub hg_pos, Real.rpow_one, div_eq_mul_inv]
    rfl
  refine (hrpow.comp t (hasDerivAt_asymLogG t)).congr_deriv ?_
  rw [hpow_rel]
  dsimp only [asymLogG, asymLogSigma]
  have hexp_inv : Real.exp (-t / 2) = (Real.exp (t / 2))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [hexp_inv]
  have hden1 : Real.exp (t / 2) ≠ 0 := ne_of_gt (Real.exp_pos _)
  have hden2 : 1 + Real.exp (t / 2) ≠ 0 := by linarith [Real.exp_pos (t / 2)]
  have hden3 : 1 + 2 * (Real.exp (t / 2))⁻¹ ≠ 0 := by positivity
  have hden4 : 1 + (1 + Real.exp (t / 2))⁻¹ ≠ 0 := by positivity
  field_simp [hden1, hden2, hden3, hden4]
  ring

private noncomputable def asymLogX (t : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then -asymLogU t else if i = 1 then 0 else asymLogU t

private noncomputable def asymLogW (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    if i = j then 1
    else if i = 1 then 1
    else if j = 1 then asymLogSigma t
    else 0

private lemma asymLog_traj_and_std :
    IsLogisticWeightDynamics 3 (fun _ => (1 / 4 : ℝ)) asymLogX asymLogW ∧
    StandardAssumptions 3 (fun _ => (1 / 4 : ℝ)) (asymLogX 0) (asymLogW 0) := by
  rw [isLogisticWeightDynamics_iff]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t ht i
    obtain ⟨hu_gt, hu_le⟩ := asymLogU_bounds ht
    fin_cases i <;> dsimp only <;> simp [asymLogX] <;> constructor <;> linarith
  · intro t ht i j
    obtain ⟨hs_pos, hs_le⟩ := asymLogSigma_bounds ht
    fin_cases i <;> fin_cases j <;> dsimp only <;> simp [asymLogW] <;> constructor <;> linarith
  · intro t _ i
    fin_cases i <;> dsimp only <;> simp [asymLogW]
  · intro t _ i
    have hd0 : HasDerivAt (fun s => asymLogX s 0)
        ((1 / degree (asymLogW t) 0) *
          ∑ j ∈ Finset.univ.erase (0 : Fin 3),
            asymLogW t 0 j * (1 / 4 : ℝ) * (asymLogX t j - asymLogX t 0)) t := by
      have hdeg : degree (asymLogW t) 0 = 1 + asymLogSigma t := by
        rw [degree_eq_sum, Fin.sum_univ_three]; simp [asymLogW]
      have hsum : ∑ j ∈ Finset.univ.erase (0 : Fin 3),
          asymLogW t 0 j * (1 / 4 : ℝ) * (asymLogX t j - asymLogX t 0) =
          asymLogSigma t * (1 / 4 : ℝ) * asymLogU t := by
        have her : (Finset.univ.erase (0 : Fin 3) : Finset (Fin 3)) = {1, 2} := by decide
        rw [her, Finset.sum_pair (by decide)]; simp [asymLogW, asymLogX]
      convert (hasDerivAt_asymLogU t).neg using 1
      · ext s; simp [asymLogX]
      · rw [hdeg, hsum]; ring
    have hd1 : HasDerivAt (fun s => asymLogX s 1)
        ((1 / degree (asymLogW t) 1) *
          ∑ j ∈ Finset.univ.erase (1 : Fin 3),
            asymLogW t 1 j * (1 / 4 : ℝ) * (asymLogX t j - asymLogX t 1)) t := by
      have hsum : ∑ j ∈ Finset.univ.erase (1 : Fin 3),
          asymLogW t 1 j * (1 / 4 : ℝ) * (asymLogX t j - asymLogX t 1) = 0 := by
        have her : (Finset.univ.erase (1 : Fin 3) : Finset (Fin 3)) = {0, 2} := by decide
        rw [her, Finset.sum_pair (by decide)]; simp [asymLogW, asymLogX]
      convert hasDerivAt_const t (0 : ℝ) using 1
      · ext s; simp [asymLogX]
      · rw [hsum, mul_zero]
    have hd2 : HasDerivAt (fun s => asymLogX s 2)
        ((1 / degree (asymLogW t) 2) *
          ∑ j ∈ Finset.univ.erase (2 : Fin 3),
            asymLogW t 2 j * (1 / 4 : ℝ) * (asymLogX t j - asymLogX t 2)) t := by
      have hdeg : degree (asymLogW t) 2 = 1 + asymLogSigma t := by
        rw [degree_eq_sum, Fin.sum_univ_three]; simp [asymLogW]; ring
      have hsum : ∑ j ∈ Finset.univ.erase (2 : Fin 3),
          asymLogW t 2 j * (1 / 4 : ℝ) * (asymLogX t j - asymLogX t 2) =
          -(asymLogSigma t * (1 / 4 : ℝ) * asymLogU t) := by
        have her : (Finset.univ.erase (2 : Fin 3) : Finset (Fin 3)) = {0, 1} := by decide
        rw [her, Finset.sum_pair (by decide)]; simp [asymLogW, asymLogX]
      convert hasDerivAt_asymLogU t using 1
      · ext s; simp [asymLogX]
      · rw [hdeg, hsum]; ring
    fin_cases i
    exacts [hd0, hd1, hd2]
  · intro t _ i j hij
    have hw01 : HasDerivAt (fun s => asymLogW s 0 1)
        ((1 / 4 : ℝ) * logisticF 3 (asymLogW t) 0 1 -
          (1 - 1 / 4) * logisticF 3 (asymLogW t) 0 1) t := by
      convert hasDerivAt_asymLogSigma t using 1
      · ext s; simp [asymLogW]
      · simp [asymLogW, logisticF_apply]; ring
    have hw02 : HasDerivAt (fun s => asymLogW s 0 2)
        ((1 / 4 : ℝ) * logisticF 3 (asymLogW t) 0 2 -
          (1 - 1 / 4) * logisticF 3 (asymLogW t) 0 2) t := by
      convert hasDerivAt_const t (0 : ℝ) using 1
      · ext s; simp [asymLogW]
      · simp [asymLogW, logisticF_apply]
    have hw10 : HasDerivAt (fun s => asymLogW s 1 0)
        ((1 / 4 : ℝ) * logisticF 3 (asymLogW t) 1 0 -
          (1 - 1 / 4) * logisticF 3 (asymLogW t) 1 0) t := by
      convert hasDerivAt_const t (1 : ℝ) using 1
      · ext s; simp [asymLogW]
      · simp [asymLogW, logisticF_apply]
    have hw12 : HasDerivAt (fun s => asymLogW s 1 2)
        ((1 / 4 : ℝ) * logisticF 3 (asymLogW t) 1 2 -
          (1 - 1 / 4) * logisticF 3 (asymLogW t) 1 2) t := by
      convert hasDerivAt_const t (1 : ℝ) using 1
      · ext s; simp [asymLogW]
      · simp [asymLogW, logisticF_apply]
    have hw20 : HasDerivAt (fun s => asymLogW s 2 0)
        ((1 / 4 : ℝ) * logisticF 3 (asymLogW t) 2 0 -
          (1 - 1 / 4) * logisticF 3 (asymLogW t) 2 0) t := by
      convert hasDerivAt_const t (0 : ℝ) using 1
      · ext s; simp [asymLogW]
      · simp [asymLogW, logisticF_apply]
    have hw21 : HasDerivAt (fun s => asymLogW s 2 1)
        ((1 / 4 : ℝ) * logisticF 3 (asymLogW t) 2 1 -
          (1 - 1 / 4) * logisticF 3 (asymLogW t) 2 1) t := by
      convert hasDerivAt_asymLogSigma t using 1
      · ext s; simp [asymLogW]
      · simp [asymLogW, logisticF_apply]; ring
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, hw01, hw02, hw10, absurd rfl hij, hw12, hw20, hw21, absurd rfl hij]
  · intro t _ i
    have hd0 : HasDerivAt (fun s => asymLogW s 0 0) 0 t := by
      convert hasDerivAt_const t (1 : ℝ) using 1; ext s; simp [asymLogW]
    have hd1 : HasDerivAt (fun s => asymLogW s 1 1) 0 t := by
      convert hasDerivAt_const t (1 : ℝ) using 1; ext s; simp [asymLogW]
    have hd2 : HasDerivAt (fun s => asymLogW s 2 2) 0 t := by
      convert hasDerivAt_const t (1 : ℝ) using 1; ext s; simp [asymLogW]
    fin_cases i
    exacts [hd0, hd1, hd2]
  · refine ⟨⟨0, fun _ _ _ _ => by simp⟩, fun _ _ => by norm_num, fun _ _ => rfl,
      by norm_num, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> dsimp only <;> simp [asymLogX, asymLogU_zero]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only <;> simp [asymLogX, asymLogU_zero] at hij ⊢
    · intro i j
      fin_cases i <;> fin_cases j <;> dsimp only <;> simp [asymLogW, asymLogSigma_zero] <;> norm_num
    · intro i
      fin_cases i <;> dsimp only <;> simp [asymLogW]
    · intro i j
      have h01 : (asymLogW 0).supportDigraph.Adj 0 1 := by
        simp [asymLogW, asymLogSigma_zero]
      have h10 : (asymLogW 0).supportDigraph.Adj 1 0 := by simp [asymLogW]
      have h12 : (asymLogW 0).supportDigraph.Adj 1 2 := by simp [asymLogW]
      have h21 : (asymLogW 0).supportDigraph.Adj 2 1 := by
        simp [asymLogW, asymLogSigma_zero]
      fin_cases i <;> fin_cases j
      exacts [.refl, .single h01, .tail (.single h01) h12,
        .single h10, .refl, .single h12,
        .tail (.single h21) h10, .single h21, .refl]

/-- **Counterexample to Corollary 3.4 without weight symmetry** (`main.tex:328-333`):
for $N = 3$ agents with $\phi(r) \equiv 1/4 > 1/8$ on $[-2, 2]$ and an asymmetric strongly
connected initial network under logistic weight dynamics, $w_{12}(t) \equiv 1$ persists while
$x_2(t) - x_1(t) > 1/2$ for all $t \ge 0$, so $x_2(t) - x_1(t) \not\to 0$. -/
theorem counterexample_cor_3_4_asymmetric :
    ∃ (φ : ℝ → ℝ) (x : ℝ → Fin 3 → ℝ) (w : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
      IsCoupledTrajectory 3 φ (logisticF 3) (logisticF 3) x w ∧
      StandardAssumptions 3 φ (x 0) (w 0) ∧
      (0 < (1 / 8 : ℝ) ∧ ∀ r ∈ Set.Icc (-2 : ℝ) 2, (1 / 8 : ℝ) < φ r) ∧
      (w 0 1 2 = 1 ∧ ∀ t ≥ (0 : ℝ), w t 1 2 = 1) ∧
      (∀ t ≥ (0 : ℝ), (1 / 2 : ℝ) < x t 2 - x t 1) ∧
      ¬ Tendsto (fun t => x t 2 - x t 1) atTop (𝓝 0) := by
  obtain ⟨htraj, hstd⟩ := asymLog_traj_and_std
  refine ⟨fun _ => (1 / 4 : ℝ), asymLogX, asymLogW, isLogisticWeightDynamics_iff.mp htraj, hstd,
    ⟨by norm_num, fun _ _ => by norm_num⟩, ⟨by simp [asymLogW], fun _ _ => by simp [asymLogW]⟩,
    ?_, ?_⟩
  · intro t ht
    obtain ⟨hu_gt, _⟩ := asymLogU_bounds ht
    have hx1 : asymLogX t 1 = 0 := by simp [asymLogX]
    have hx2 : asymLogX t 2 = asymLogU t := by simp [asymLogX]
    linarith
  · intro hlim
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hlim) (1 / 4 : ℝ) (by norm_num)
    have h := hT (max T 0) (le_max_left T 0)
    obtain ⟨hu_gt, _⟩ := asymLogU_bounds (le_max_right T 0)
    have hx1 : asymLogX (max T 0) 1 = 0 := by simp [asymLogX]
    have hx2 : asymLogX (max T 0) 2 = asymLogU (max T 0) := by simp [asymLogX]
    rw [Real.dist_eq, sub_zero, hx1, hx2, sub_zero, abs_of_pos (by linarith)] at h
    linarith

/-- Non-vacuity witness showing that `IsLogisticWeightDynamics`, `StandardAssumptions`, and
`WeightDynamicsAssumptions` hold jointly on a non-degenerate $N = 3$ system with strictly
ordered initial opinions $x_0(0) < x_1(0) < x_2(0)$ and a nontrivial edge weight in $(0, 1)$. -/
theorem standing_assumptions_nonvacuous :
    ∃ (φ : ℝ → ℝ) (x : ℝ → Fin 3 → ℝ) (w : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
      IsLogisticWeightDynamics 3 φ x w ∧
      StandardAssumptions 3 φ (x 0) (w 0) ∧
      WeightDynamicsAssumptions 3 (logisticF 3) (logisticF 3) ∧
      x 0 0 < x 0 1 ∧ x 0 1 < x 0 2 ∧ w 0 0 1 ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨htraj, hstd⟩ := asymLog_traj_and_std
  refine ⟨fun _ => (1 / 4 : ℝ), asymLogX, asymLogW, htraj, hstd,
    weightDynamicsAssumptions_logistic 3, ?_, ?_, ?_⟩
  · simp [asymLogX, asymLogU_zero]
  · simp [asymLogX, asymLogU_zero]
  · simp [asymLogW, asymLogSigma_zero]
    norm_num

private noncomputable def unnormPhi (r : ℝ) : ℝ :=
  max 0 (1 - |r|) / 2

private lemma unnormPhi_lipschitz :
    LipschitzOnWith (1 / 2 : NNReal) unnormPhi (Set.Icc (-2 : ℝ) 2) := by
  intro a _ b _
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
  have h1 : |unnormPhi a - unnormPhi b| ≤ (1 / 2 : ℝ) * |a - b| := by
    dsimp only [unnormPhi]
    have hmax : |max (0 : ℝ) (1 - |a|) - max 0 (1 - |b|)| ≤ |(1 - |a|) - (1 - |b|)| := by
      rw [max_comm (0 : ℝ) (1 - |a|), max_comm (0 : ℝ) (1 - |b|)]
      exact abs_max_sub_max_le_abs (1 - |a|) (1 - |b|) 0
    have habs : |(1 - |a|) - (1 - |b|)| ≤ |a - b| := by
      have : (1 - |a|) - (1 - |b|) = |b| - |a| := by ring
      rw [this, abs_sub_comm]
      exact abs_abs_sub_abs_le_abs_sub a b
    calc |max (0 : ℝ) (1 - |a|) / 2 - max 0 (1 - |b|) / 2|
        = |max (0 : ℝ) (1 - |a|) - max 0 (1 - |b|)| / 2 := by
          rw [← sub_div, abs_div, abs_two]
      _ ≤ |(1 - |a|) - (1 - |b|)| / 2 := div_le_div_of_nonneg_right hmax zero_le_two
      _ ≤ |a - b| / 2 := div_le_div_of_nonneg_right habs zero_le_two
      _ = (1 / 2 : ℝ) * |a - b| := by ring
  calc ENNReal.ofReal |unnormPhi a - unnormPhi b|
      ≤ ENNReal.ofReal ((1 / 2 : ℝ) * |a - b|) := ENNReal.ofReal_le_ofReal h1
    _ = (1 / 2 : NNReal) * ENNReal.ofReal |a - b| := by simp

/-- **Counterexample to Proposition 4.1** (`Prop: BC, memory weight dynamics`, `main.tex:375-377`):
for the smooth bounded confidence interaction function $\phi(r) = \max(0, 1 - |r|) / 2$ of radius
$R = 1 \in (0, 2)$ (with $\phi(0) = 1/2 \ne 1$) and $N = 2$ agents under memory weight dynamics,
$x_1(t) - x_0(t) = 0 \to 0$ as $t \to \infty$, while $w_{01}(t) = 1/2 \to 1/2 \ne 1$. -/
theorem counterexample_prop_4_1_unnormalized :
    ∃ (φ : ℝ → ℝ) (x : ℝ → Fin 2 → ℝ) (w : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      IsCoupledTrajectory 2 φ (memoryFPlus 2) (memoryFMinus 2) x w ∧
      StandardAssumptions 2 φ (x 0) (w 0) ∧
      (∀ r ∈ Set.Ioo (-1 : ℝ) 1, 0 < φ r) ∧
      (∀ r ∈ Set.Icc (-2 : ℝ) 2, 1 ≤ |r| → φ r = 0) ∧
      φ 0 = 1 / 2 ∧
      Tendsto (fun t => x t 1 - x t 0) atTop (𝓝 0) ∧
      (∀ t ≥ (0 : ℝ), w t 0 1 = 1 / 2) ∧
      Tendsto (fun t => w t 0 1) atTop (𝓝 (1 / 2)) ∧
      ¬ Tendsto (fun t => w t 0 1) atTop (𝓝 1) := by
  set wConst : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = j then 1 else 1 / 2
  refine ⟨unnormPhi, fun _ _ => 0, fun _ => wConst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ _ => ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ i j
      simp only [wConst, Matrix.of_apply]
      split_ifs <;> constructor <;> norm_num
    · intro _ _ i
      simp [wConst]
    · intro t _ i
      convert hasDerivAt_const t (0 : ℝ) using 1
      simp
    · intro t _ i j hij
      convert hasDerivAt_const t (wConst i j) using 1
      simp [wConst, hij, memoryFPlus_apply, memoryFMinus_apply, unnormPhi]
      ring
    · intro t _ i
      exact hasDerivAt_const t (wConst i i)
  · refine ⟨⟨1 / 2, unnormPhi_lipschitz⟩, ?_, ?_, ?_,
      fun _ => ⟨by norm_num, by norm_num⟩, fun _ _ _ => le_rfl, ?_, fun _ => by simp [wConst], ?_⟩
    · intro r _
      dsimp only [unnormPhi]
      refine ⟨by positivity, ?_⟩
      have : max (0 : ℝ) (1 - |r|) ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg r])
      linarith
    · intro r _
      simp [unnormPhi, abs_neg]
    · simp [unnormPhi]
    · intro i j
      simp only [wConst, Matrix.of_apply]
      split_ifs <;> constructor <;> norm_num
    · intro i j
      fin_cases i <;> fin_cases j <;> dsimp only
      exacts [.refl, .single (by simp [wConst]), .single (by simp [wConst]), .refl]
  · intro r hr
    rw [Set.mem_Ioo] at hr
    have habs : |r| < 1 := abs_lt.mpr hr
    dsimp only [unnormPhi]
    have : max (0 : ℝ) (1 - |r|) = 1 - |r| := max_eq_right (by linarith)
    linarith
  · intro r _ hr
    dsimp only [unnormPhi]
    have : max (0 : ℝ) (1 - |r|) = 0 := max_eq_left (by linarith)
    rw [this, zero_div]
  · simp [unnormPhi]
  · simp
  · intro _ _; simp [wConst]
  · have heq : (fun _ : ℝ => wConst 0 1) = fun _ => (1 / 2 : ℝ) := by ext; simp [wConst]
    rw [heq]
    exact tendsto_const_nhds
  · have heq : (fun _ : ℝ => wConst 0 1) = fun _ => (1 / 2 : ℝ) := by ext; simp [wConst]
    rw [heq]
    intro h1
    have h := tendsto_nhds_unique h1 tendsto_const_nhds
    norm_num at h

private noncomputable def flatTopPhi (r : ℝ) : ℝ :=
  max (1 / 4 : ℝ) (min 1 (3 / 2 - |r|))

private lemma flatTopPhi_range (r : ℝ) : flatTopPhi r ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [flatTopPhi]
  exact ⟨le_trans (by norm_num) (le_max_left _ _), max_le (by norm_num) (min_le_left _ _)⟩

private lemma flatTopPhi_eq_one {r : ℝ} (hr : |r| ≤ 1 / 2) : flatTopPhi r = 1 := by
  dsimp only [flatTopPhi]
  have hmin : min (1 : ℝ) (3 / 2 - |r|) = 1 := min_eq_left (by linarith)
  rw [hmin]
  exact max_eq_right (by norm_num)

private lemma flatTopPhi_lipschitz :
    LipschitzOnWith 1 flatTopPhi (Set.Icc (-2 : ℝ) 2) := by
  intro a _ b _
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
  have hmin_le : ∀ x y : ℝ, min x 1 - min y 1 ≤ |x - y| := fun x y => by
    have hx := min_le_left x (1 : ℝ)
    have hx1 := min_le_right x (1 : ℝ)
    have hxy := le_abs_self (x - y)
    have h0 := abs_nonneg (x - y)
    rcases min_choice y (1 : ℝ) with h | h <;> rw [h] <;> linarith
  have h1 : |flatTopPhi a - flatTopPhi b| ≤ 1 * |a - b| := by
    dsimp only [flatTopPhi]
    rw [one_mul, max_comm (1 / 4 : ℝ), max_comm (1 / 4 : ℝ)]
    refine (abs_max_sub_max_le_abs _ _ (1 / 4)).trans ?_
    have hmin_abs : |min 1 (3 / 2 - |a|) - min 1 (3 / 2 - |b|)| ≤
        |(3 / 2 - |a|) - (3 / 2 - |b|)| := by
      rw [min_comm (1 : ℝ), min_comm (1 : ℝ)]
      exact abs_le.mpr ⟨by rw [abs_sub_comm]; linarith [hmin_le (3 / 2 - |b|) (3 / 2 - |a|)],
        hmin_le (3 / 2 - |a|) (3 / 2 - |b|)⟩
    refine hmin_abs.trans ?_
    have hsub : (3 / 2 - |a|) - (3 / 2 - |b|) = |b| - |a| := by ring
    rw [hsub, abs_sub_comm]
    exact abs_abs_sub_abs_le_abs_sub a b
  calc ENNReal.ofReal |flatTopPhi a - flatTopPhi b|
      ≤ ENNReal.ofReal (1 * |a - b|) := ENNReal.ofReal_le_ofReal h1
    _ = (1 : NNReal) * ENNReal.ofReal |a - b| := by simp

private lemma flatTop_sSup_eq :
    sSup (flatTopPhi '' Set.Icc (-2 : ℝ) 2) = 1 := by
  have h0 : flatTopPhi 0 = 1 := flatTopPhi_eq_one (by norm_num)
  refine le_antisymm ?_ ?_
  · exact csSup_le ⟨1, 0, by norm_num, h0⟩
      (by rintro _ ⟨r, _, rfl⟩; exact (flatTopPhi_range r).2)
  · exact le_csSup ⟨1, by rintro _ ⟨r, _, rfl⟩; exact (flatTopPhi_range r).2⟩
      ⟨0, by norm_num, h0⟩

/-- **Static counterexample for the order-parameter consensus claim** (`main.tex:75`,
`README.md#formalization-notes` §8): for a Lipschitz even flat-top interaction $\phi \in [0, 1]$
attaining its
maximum $\phi(0) = 1$ across $[-1/2, 1/2]$, $Q(x) = 1$ holds at $x = (-1/8, 1/8)$ even though
$x_0 \ne x_1$. -/
theorem counterexample_orderParameter_eq_one_flatTop :
    ∃ (φ : ℝ → ℝ) (x : Fin 2 → ℝ),
      (∃ Lφ : NNReal, LipschitzOnWith Lφ φ (Set.Icc (-2 : ℝ) 2)) ∧
      (∀ r ∈ Set.Icc (-2 : ℝ) 2, φ r ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ r ∈ Set.Icc (-2 : ℝ) 2, φ (-r) = φ r) ∧
      0 < φ 0 ∧
      (∀ r ∈ Set.Icc (-2 : ℝ) 2, φ r ≤ φ 0) ∧
      (∀ i : Fin 2, x i ∈ Set.Icc (-1 : ℝ) 1) ∧
      orderParameter 2 φ x = 1 ∧
      x 0 ≠ x 1 := by
  let x : Fin 2 → ℝ := ![-1 / 8, 1 / 8]
  have h0 : flatTopPhi 0 = 1 := flatTopPhi_eq_one (by norm_num)
  have hmPhi : sSup (flatTopPhi '' Set.Icc (-2 : ℝ) 2) = 1 := flatTop_sSup_eq
  refine ⟨flatTopPhi, x, ⟨1, flatTopPhi_lipschitz⟩, fun r _ => flatTopPhi_range r,
    fun r _ => by simp [flatTopPhi, abs_neg], by rw [h0]; exact zero_lt_one,
    fun r _ => (flatTopPhi_range r).2.trans h0.symm.le, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [x] <;> norm_num
  · rw [orderParameter_def, hmPhi]
    have hsum : ∑ i : Fin 2, ∑ j : Fin 2, flatTopPhi (x j - x i) = 4 := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      have hdiff : ∀ i j : Fin 2, flatTopPhi (x j - x i) = 1 := fun i j => by
        refine flatTopPhi_eq_one ?_
        fin_cases i <;> fin_cases j <;> simp [x] <;> norm_num
      simp only [hdiff]
      norm_num
    rw [hsum]; norm_num
  · simp [x]; norm_num

private noncomputable def flatTopX (t : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then -(1 / 4 + 1 / (2 * (t + 4))) else 1 / 4 + 1 / (2 * (t + 4))

private noncomputable def flatTopW (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = j then 1 else 1 / (t ^ 2 + 9 * t + 17)

private noncomputable def flatTopFMinusScalar (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else (13 * u ^ 2 + 4 * u - u * Real.sqrt (13 * u ^ 2 + 4 * u)) / 2

private noncomputable def flatTopFMinus :
    Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
  fun wm => Matrix.of fun i j => flatTopFMinusScalar (wm i j)

private lemma flatTopFMinusScalar_nonneg (u : ℝ) : 0 ≤ flatTopFMinusScalar u := by
  dsimp only [flatTopFMinusScalar]
  split_ifs with hu
  · exact le_rfl
  · push Not at hu
    have hlin : 0 ≤ 13 * u ^ 2 + 4 * u := by positivity
    have hsq : (u * Real.sqrt (13 * u ^ 2 + 4 * u)) ^ 2 ≤ (13 * u ^ 2 + 4 * u) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hlin]
      nlinarith [sq_nonneg u]
    have hle := le_of_sq_le_sq hsq hlin
    linarith

private lemma flatTopFMinusScalar_lipschitz_ordered {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v)
    (hv1 : v ≤ 1) :
    |flatTopFMinusScalar u - flatTopFMinusScalar v| ≤ 31 * |u - v| := by
  by_cases hu : u = 0
  · subst hu
    rw [zero_sub, abs_neg, abs_of_nonneg huv]
    have h0 : flatTopFMinusScalar 0 = 0 := by simp [flatTopFMinusScalar]
    rw [h0, zero_sub, abs_neg, abs_of_nonneg (flatTopFMinusScalar_nonneg v)]
    dsimp only [flatTopFMinusScalar]
    split_ifs with hv
    · positivity
    · push Not at hv
      have hsq_nn : 0 ≤ v * Real.sqrt (13 * v ^ 2 + 4 * v) := by positivity
      have hv2 : v ^ 2 ≤ v := by nlinarith
      linarith
  · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
    have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
    dsimp only [flatTopFMinusScalar]
    simp only [not_le.mpr hu_pos, not_le.mpr hv_pos, ↓reduceIte]
    let g : ℝ → ℝ := fun z => z * Real.sqrt (13 * z ^ 2 + 4 * z)
    have hD_pos : 0 < g v + g u := by dsimp [g]; positivity
    let N : ℝ :=
      13 * (v ^ 3 + v ^ 2 * u + v * u ^ 2 + u ^ 3) + 4 * (v ^ 2 + v * u + u ^ 2)
    have hN_nn : 0 ≤ N := by dsimp [N]; positivity
    have hN_ub : N ≤ 64 * v ^ 2 := by
      dsimp [N]
      have h1 : v ^ 3 ≤ v ^ 2 := by nlinarith
      have h2 : v ^ 2 * u ≤ v ^ 2 := by nlinarith
      have h3 : v * u ^ 2 ≤ v ^ 2 := by nlinarith
      have h4 : u ^ 3 ≤ v ^ 2 := by nlinarith
      have h5 : v * u ≤ v ^ 2 := by nlinarith
      have h6 : u ^ 2 ≤ v ^ 2 := by nlinarith
      linarith
    have hD_lb : 4 * v ^ 4 ≤ (g v + g u) ^ 2 := by
      have hgv_nn : 0 ≤ g v := by dsimp [g]; positivity
      have hgu_nn : 0 ≤ g u := by dsimp [g]; positivity
      have h1 : g v ^ 2 ≤ (g v + g u) ^ 2 := by nlinarith
      have hgv_sq : g v ^ 2 = v ^ 2 * (13 * v ^ 2 + 4 * v) := by
        dsimp [g]; rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hv4 : v ^ 4 ≤ v ^ 3 := by nlinarith
      nlinarith
    have hND_sq : N ^ 2 ≤ (32 * (g v + g u)) ^ 2 := by
      calc N ^ 2 ≤ (64 * v ^ 2) ^ 2 := sq_le_sq' (by linarith) hN_ub
        _ = 1024 * (4 * v ^ 4) := by ring
        _ ≤ 1024 * (g v + g u) ^ 2 := mul_le_mul_of_nonneg_left hD_lb (by norm_num)
        _ = (32 * (g v + g u)) ^ 2 := by ring
    have hND : N ≤ 32 * (g v + g u) := le_of_sq_le_sq hND_sq (by positivity)
    have hg_diff_eq : (g v - g u) * (g v + g u) = (v - u) * N := by
      have hsq : g v ^ 2 - g u ^ 2 = (v - u) * N := by
        dsimp [g, N]
        rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
        ring
      linarith [show (g v - g u) * (g v + g u) = g v ^ 2 - g u ^ 2 by ring]
    have hg_abs : |g u - g v| ≤ 32 * |u - v| := by
      rw [abs_sub_comm (g u) (g v), abs_sub_comm u v]
      have h0 : g u ≤ g v := by
        dsimp [g]
        exact mul_le_mul huv (Real.sqrt_le_sqrt (by nlinarith)) (by positivity) hv_pos.le
      rw [abs_of_nonneg (sub_nonneg.mpr h0), abs_of_nonneg (sub_nonneg.mpr huv)]
      have hmul : (g v - g u) * (g v + g u) ≤ (32 * (v - u)) * (g v + g u) := by
        rw [hg_diff_eq]
        calc (v - u) * N ≤ (v - u) * (32 * (g v + g u)) :=
              mul_le_mul_of_nonneg_left hND (sub_nonneg.mpr huv)
          _ = (32 * (v - u)) * (g v + g u) := by ring
      exact le_of_mul_le_mul_right hmul hD_pos
    have hpoly : |(13 * u ^ 2 + 4 * u) - (13 * v ^ 2 + 4 * v)| ≤ 30 * |u - v| := by
      have heq : (13 * u ^ 2 + 4 * u) - (13 * v ^ 2 + 4 * v) =
          (u - v) * (13 * (u + v) + 4) := by ring
      rw [heq, abs_mul, abs_of_pos (show 0 < 13 * (u + v) + 4 by linarith), mul_comm |u - v|]
      have h30 : 13 * (u + v) + 4 ≤ 30 := by linarith
      exact mul_le_mul_of_nonneg_right h30 (abs_nonneg _)
    have hsplit : (13 * u ^ 2 + 4 * u - g u) / 2 - (13 * v ^ 2 + 4 * v - g v) / 2 =
        (((13 * u ^ 2 + 4 * u) - (13 * v ^ 2 + 4 * v)) - (g u - g v)) / 2 := by ring
    change |((13 * u ^ 2 + 4 * u - g u) / 2) - ((13 * v ^ 2 + 4 * v - g v) / 2)| ≤ 31 * |u - v|
    rw [hsplit, abs_div, abs_two]
    have htri : |((13 * u ^ 2 + 4 * u) - (13 * v ^ 2 + 4 * v)) - (g u - g v)| ≤
        |(13 * u ^ 2 + 4 * u) - (13 * v ^ 2 + 4 * v)| + |g u - g v| := abs_sub _ _
    linarith

private lemma flatTopFMinusScalar_lipschitz {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    |flatTopFMinusScalar u - flatTopFMinusScalar v| ≤ 31 * |u - v| := by
  rcases le_total u v with huv | hvu
  · exact flatTopFMinusScalar_lipschitz_ordered hu.1 huv hv.2
  · rw [abs_sub_comm, abs_sub_comm u v]
    exact flatTopFMinusScalar_lipschitz_ordered hv.1 hvu hu.2

private lemma hasDerivAt_flatTopX0 (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s => flatTopX s 0) (1 / (2 * (t + 4) ^ 2)) t := by
  have hden : 2 * (t + 4) ≠ 0 := by linarith
  have hd : HasDerivAt (fun s => 2 * (s + 4)) 2 t := by
    simpa using ((hasDerivAt_id t).add_const 4).const_mul 2
  have hinv := (hasDerivAt_const t (1 : ℝ)).div hd hden
  have hneg := (hinv.const_add (1 / 4 : ℝ)).neg
  convert hneg using 1
  · ext s; simp [flatTopX]
  · field_simp; ring

private lemma hasDerivAt_flatTopX1 (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s => flatTopX s 1) (-(1 / (2 * (t + 4) ^ 2))) t := by
  convert (hasDerivAt_flatTopX0 t ht).neg using 1
  ext s; simp [flatTopX]

private lemma hasDerivAt_flatTopW01 (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s => flatTopW s 0 1) (-((2 * t + 9) / (t ^ 2 + 9 * t + 17) ^ 2)) t := by
  have hden : t ^ 2 + 9 * t + 17 ≠ 0 := by positivity
  have hd : HasDerivAt (fun s => s ^ 2 + 9 * s + 17) (2 * t + 9) t := by
    have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      convert (hasDerivAt_id t).mul (hasDerivAt_id t) using 1
      · ext s; simp [sq]
      · dsimp; ring
    have hl : HasDerivAt (fun s : ℝ => 9 * s) 9 t := by
      simpa using (hasDerivAt_id t).const_mul (9 : ℝ)
    convert (hp.add hl).add_const 17 using 1
  convert (hasDerivAt_const t (1 : ℝ)).div hd hden using 1
  · ext s; simp [flatTopW]
  · field_simp; ring

/-- **Dynamic counterexample for the order-parameter consensus characterization** (`main.tex:75`,
`README.md#formalization-notes` §8): with flat-top $\phi(r) = \max(1/4, \min(1, 3/2 - |r|))$,
symmetric weights,
`StandardAssumptions`, `WeightDynamicsAssumptions`, and $\phi(0) = 1 = \max_{[-2,2]} \phi$, the
coupled trajectory $(x, w)$ satisfies $Q(x(t)) \to 1$ while $x_1(t) - x_0(t) \to 1/2 \ne 0$. -/
theorem counterexample_orderParameter_tendsto_one_flatTop :
    ∃ (φ : ℝ → ℝ) (fPlus fMinus : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (x : ℝ → Fin 2 → ℝ) (w : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      StandardAssumptions 2 φ (x 0) (w 0) ∧
      WeightDynamicsAssumptions 2 fPlus fMinus ∧
      IsCoupledTrajectory 2 φ fPlus fMinus x w ∧
      (φ 0 = 1 ∧ ∀ r ∈ Set.Icc (-2 : ℝ) 2, φ r ≤ φ 0) ∧
      (∀ t ≥ (0 : ℝ), ∀ i j, w t i j = w t j i) ∧
      Tendsto (fun t => orderParameter 2 φ (x t)) atTop (𝓝 1) ∧
      ¬ ReachesConsensus x := by
  have h0 : flatTopPhi 0 = 1 := flatTopPhi_eq_one (by norm_num)
  have hmPhi : sSup (flatTopPhi '' Set.Icc (-2 : ℝ) 2) = 1 := flatTop_sSup_eq
  have hphi_diff : ∀ t ≥ (0 : ℝ),
      flatTopPhi (flatTopX t 1 - flatTopX t 0) = 1 - 1 / (t + 4) := fun t ht => by
    have hdiff : flatTopX t 1 - flatTopX t 0 = 1 / 2 + 1 / (t + 4) := by
      simp [flatTopX]; ring
    rw [hdiff]
    have hpos : 0 < 1 / 2 + 1 / (t + 4) := by positivity
    have hle : 1 / 2 + 1 / (t + 4) ≤ 3 / 4 := by
      have : 1 / (t + 4) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    dsimp only [flatTopPhi]
    rw [abs_of_pos hpos]
    have hmin_le : 3 / 2 - (1 / 2 + 1 / (t + 4)) ≤ 1 := by
      have : 0 < 1 / (t + 4) := by positivity
      linarith
    have hmin : min (1 : ℝ) (3 / 2 - (1 / 2 + 1 / (t + 4))) = 3 / 2 - (1 / 2 + 1 / (t + 4)) :=
      min_eq_right hmin_le
    rw [hmin]
    have h3 : 3 / 2 - (1 / 2 + 1 / (t + 4)) = 1 - 1 / (t + 4) := by ring
    rw [h3]
    exact max_eq_right (by linarith)
  refine ⟨flatTopPhi, fun _ => 0, flatTopFMinus, flatTopX, flatTopW, ?_, ?_, ?_,
    ⟨h0, fun r _ => (flatTopPhi_range r).2.trans h0.symm.le⟩, ?_, ?_, ?_⟩
  · refine ⟨⟨1, flatTopPhi_lipschitz⟩, fun r _ => flatTopPhi_range r,
      fun r _ => by simp [flatTopPhi, abs_neg], by rw [h0]; exact zero_lt_one, ?_, ?_, ?_,
      fun i => by simp [flatTopW], ?_⟩
    · intro i; fin_cases i <;> simp [flatTopX] <;> norm_num
    · intro a b hab
      fin_cases a <;> fin_cases b
      · exact le_rfl
      · simp [flatTopX]; norm_num
      · exact absurd hab (by decide)
      · exact le_rfl
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [flatTopW] <;> norm_num
    · intro i j
      have h01 : (flatTopW 0).supportDigraph.Adj 0 1 := by
        rw [Matrix.supportDigraph_adj]; simp [flatTopW]
      have h10 : (flatTopW 0).supportDigraph.Adj 1 0 := by
        rw [Matrix.supportDigraph_adj]; simp [flatTopW]
      fin_cases i <;> fin_cases j
      exacts [.refl, .single h01, .single h10, .refl]
  · refine ⟨fun wm _ i j => ⟨le_rfl, flatTopFMinusScalar_nonneg (wm i j)⟩, ?_,
      fun _ _ _ _ _ => rfl, fun wm _ i j h => ?_⟩
    · refine ⟨0, 31, le_rfl, by norm_num, fun w₁ _ w₂ _ i j => by simp,
        fun w₁ hw₁ w₂ hw₂ i j => ?_⟩
      dsimp only [flatTopFMinus, Matrix.of_apply]
      exact (flatTopFMinusScalar_lipschitz (hw₁ i j) (hw₂ i j)).trans
        (mul_le_mul_of_nonneg_left (abs_entry_sub_le_matrixDist w₁ w₂ i j) (by norm_num))
    · simp [flatTopFMinus, flatTopFMinusScalar, h]
  · refine ⟨?_, ?_, fun _ _ i => by simp [flatTopW], ?_, ?_, ?_⟩
    · intro t ht i
      have h1 : 1 / (2 * (t + 4)) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h2 : 0 < 1 / (2 * (t + 4)) := by positivity
      fin_cases i <;> dsimp only [flatTopX] <;> split_ifs <;> constructor <;> linarith
    · intro t ht i j
      dsimp only [flatTopW, Matrix.of_apply]
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]; norm_num
      · simp only [hij, ↓reduceIte, Set.mem_Icc]
        exact ⟨by positivity, (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg t])⟩
    · intro t ht i
      have hdeg0 : degree (flatTopW t) 0 = (t ^ 2 + 9 * t + 18) / (t ^ 2 + 9 * t + 17) := by
        rw [degree_eq_sum, Fin.sum_univ_two]; simp [flatTopW]
        field_simp [show t ^ 2 + 9 * t + 17 ≠ 0 by positivity]; ring
      have hdeg1 : degree (flatTopW t) 1 = (t ^ 2 + 9 * t + 18) / (t ^ 2 + 9 * t + 17) := by
        rw [degree_eq_sum, Fin.sum_univ_two]; simp [flatTopW]
        field_simp [show t ^ 2 + 9 * t + 17 ≠ 0 by positivity]; ring
      have hd0 : flatTopX t 1 - flatTopX t 0 = 1 / 2 + 1 / (t + 4) := by
        simp [flatTopX]; ring
      have hφ10 := hphi_diff t ht
      have hφ01 : flatTopPhi (flatTopX t 0 - flatTopX t 1) = 1 - 1 / (t + 4) := by
        have heq : flatTopX t 0 - flatTopX t 1 = -(flatTopX t 1 - flatTopX t 0) := by ring
        rw [← hφ10, heq]
        simp only [flatTopPhi, abs_neg]
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
      rcases hi with rfl | rfl
      · convert hasDerivAt_flatTopX0 t ht using 1
        have he : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
        rw [he, Finset.sum_singleton, hdeg0, hφ10, hd0]
        simp only [flatTopW, Matrix.of_apply, Fin.isValue, zero_ne_one, ↓reduceIte]
        field_simp [show t + 4 ≠ 0 by linarith, show t ^ 2 + 9 * t + 18 ≠ 0 by positivity,
          show t ^ 2 + 9 * t + 17 ≠ 0 by positivity]
        ring
      · convert hasDerivAt_flatTopX1 t ht using 1
        have he : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
        rw [he, Finset.sum_singleton, hdeg1, hφ01]
        have hd1 : flatTopX t 0 - flatTopX t 1 = -(1 / 2 + 1 / (t + 4)) := by linarith
        rw [hd1]
        simp only [flatTopW, Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte]
        field_simp [show t + 4 ≠ 0 by linarith, show t ^ 2 + 9 * t + 18 ≠ 0 by positivity,
          show t ^ 2 + 9 * t + 17 ≠ 0 by positivity]
        ring
    · intro t ht i j hij
      have hsq : 13 * (1 / (t ^ 2 + 9 * t + 17)) ^ 2 + 4 * (1 / (t ^ 2 + 9 * t + 17)) =
          ((2 * t + 9) / (t ^ 2 + 9 * t + 17)) ^ 2 := by
        field_simp [show t ^ 2 + 9 * t + 17 ≠ 0 by positivity]; ring
      have hsqrt : Real.sqrt (13 * (1 / (t ^ 2 + 9 * t + 17)) ^ 2 +
          4 * (1 / (t ^ 2 + 9 * t + 17))) = (2 * t + 9) / (t ^ 2 + 9 * t + 17) := by
        rw [hsq, Real.sqrt_sq (by positivity)]
      have hfm : flatTopFMinusScalar (1 / (t ^ 2 + 9 * t + 17)) =
          (t + 4) * (2 * t + 9) / (t ^ 2 + 9 * t + 17) ^ 2 := by
        dsimp only [flatTopFMinusScalar]
        rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr (by positivity))), hsqrt]
        field_simp [show t ^ 2 + 9 * t + 17 ≠ 0 by positivity]; ring
      have hφ10 := hphi_diff t ht
      have hφ01 : flatTopPhi (flatTopX t 0 - flatTopX t 1) = 1 - 1 / (t + 4) := by
        have heq : flatTopX t 0 - flatTopX t 1 = -(flatTopX t 1 - flatTopX t 0) := by ring
        rw [← hφ10, heq]
        simp only [flatTopPhi, abs_neg]
      have hw_pos : 0 < t ^ 2 + 9 * t + 17 := by positivity
      have ht4 : t + 4 ≠ 0 := by linarith
      have hij_cases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
      rcases hij_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · convert hasDerivAt_flatTopW01 t ht using 1
        simp only [Matrix.zero_apply, mul_zero, zero_sub, flatTopFMinus, Matrix.of_apply,
          flatTopW, Fin.isValue, zero_ne_one, ↓reduceIte, hfm, hφ10]
        field_simp [ht4, hw_pos.ne']; ring
      · convert hasDerivAt_flatTopW01 t ht using 1
        · ext s; simp [flatTopW]
        · simp only [Matrix.zero_apply, mul_zero, zero_sub, flatTopFMinus, Matrix.of_apply,
            flatTopW, Fin.isValue, one_ne_zero, ↓reduceIte, hfm, hφ01]
          field_simp [ht4, hw_pos.ne']; ring
    · intro t _ i
      convert hasDerivAt_const t (1 : ℝ) using 1
      ext s; simp [flatTopW]
  · intro t _ i j
    fin_cases i <;> fin_cases j <;> simp [flatTopW]
  · have hQ_ev : ∀ t ≥ (0 : ℝ),
        orderParameter 2 flatTopPhi (flatTopX t) = 1 - 1 / (2 * (t + 4)) := fun t ht => by
      rw [orderParameter_def, hmPhi, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      have hφ10 := hphi_diff t ht
      have hφ01 : flatTopPhi (flatTopX t 0 - flatTopX t 1) = 1 - 1 / (t + 4) := by
        have heq : flatTopX t 0 - flatTopX t 1 = -(flatTopX t 1 - flatTopX t 0) := by ring
        rw [← hφ10, heq]
        simp only [flatTopPhi, abs_neg]
      rw [sub_self, sub_self, h0, hφ10, hφ01]
      field_simp [show t + 4 ≠ 0 by linarith]; ring
    have hinv : Tendsto (fun t : ℝ => 1 / (2 * (t + 4))) atTop (𝓝 0) := by
      have hlim : Tendsto (fun t : ℝ => 2 * (t + 4)) atTop atTop :=
        Tendsto.const_mul_atTop zero_lt_two (tendsto_id.atTop_add (tendsto_const_nhds (x := 4)))
      convert tendsto_const_nhds.div_atTop hlim using 1
    have h1 : Tendsto (fun t : ℝ => 1 - 1 / (2 * (t + 4))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hQ_ev t ht).symm
  · intro hcons
    obtain ⟨xStar, _, hlim⟩ := reachesConsensus_iff.mp hcons
    have hdiff_lim : Tendsto (fun t => flatTopX t 1 - flatTopX t 0) atTop (𝓝 0) := by
      simpa using (hlim 1).sub (hlim 0)
    have hinv : Tendsto (fun t : ℝ => 1 / (t + 4)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_add (tendsto_const_nhds (x := 4)))
    have hdiff_lim2 : Tendsto (fun t => flatTopX t 1 - flatTopX t 0) atTop (𝓝 (1 / 2)) := by
      have heq : (fun t => flatTopX t 1 - flatTopX t 0) = fun t => 1 / 2 + 1 / (t + 4) := by
        ext t; simp [flatTopX]; ring
      rw [heq]
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hinv
    have hcontra := tendsto_nhds_unique hdiff_lim hdiff_lim2
    norm_num at hcontra

end

end Papers.arxiv_2602_03738
