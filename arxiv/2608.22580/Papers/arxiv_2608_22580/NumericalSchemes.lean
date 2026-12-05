module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Alkhozaae, Julio D. Rossi, Aelson
   Sobral, José Miguel Urbano, "The Monge--Ampère equation on graphs", arXiv:2608.22580,
   https://arxiv.org/abs/2608.22580. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2608_22580.Peeling

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Numerical Schemes and Contraction Convergence on Woven Forests

This module formalizes Section 6 (Subsections 6.1 and 6.2) of Alkhozaae, Rossi, Sobral, and
Urbano, *The Monge--Ampère equation on graphs* (`arXiv:2608.22580`).

## Main declarations

- `Papers.arxiv_2608_22580.scalarBellmanRoot_unique_of_monotone` and
  `Papers.arxiv_2608_22580.scalarBellmanRoot_two_eq`: Lemma 6.1 and
  the explicit quadratic root formula `\eqref{eq:num-d2-root}` for $d = 2$.
- `Papers.arxiv_2608_22580.bisectionIter` and
  `Papers.arxiv_2608_22580.bisection_converges_to_scalarBellmanRoot`: the bisection search for
  $T_f[u](x)$ on $(-\infty, H_1[u](x))$ (`Subsection 6.1`).
- `Papers.arxiv_2608_22580.inhomFixedPointMap`, `Papers.arxiv_2608_22580.inhomSchemeIter`,
  `Papers.arxiv_2608_22580.homFixedPointMap`, and
  `Papers.arxiv_2608_22580.homSchemeIter`: the fixed-point maps $T_f, T_0$ and damped
  iterative schemes `\eqref{eq:num-inhom-scheme}`, `\eqref{eq:num-inhom-d2}`, and
  `\eqref{eq:num-hom-scheme}`.
- `Papers.arxiv_2608_22580.inhomFixedPointMap_fixed_iff`: Remark 6.2 (equivalence between
  fixed points of $T_f$ and strictly graph-convex solutions of `\eqref{eq:M-A}`).
- `Papers.arxiv_2608_22580.barrierNorm`: the barrier-weighted norm
  $\|w\|_b = \max_{x \in \mathcal{U}} |w(x)| / b(x)$.
- `Papers.arxiv_2608_22580.orderStatAvg_sub_abs_le_barrierNorm`: Lemma 6.3
  (`\label{lem:num-H-contraction}`, `\eqref{eq:num-H-estimate}`).
- `Papers.arxiv_2608_22580.scalarBellmanRoot_mono`,
  `Papers.arxiv_2608_22580.scalarBellmanRoot_add_const`,
  `Papers.arxiv_2608_22580.homScalarMap_mono`, and
  `Papers.arxiv_2608_22580.homScalarMap_add_const`: Lemma 6.4.
- `Papers.arxiv_2608_22580.inhomFixedPointMap_contraction` and
  `Papers.arxiv_2608_22580.inhomSchemeIter_converges`: Theorem 6.5
  (`\label{thm:num-inhom-convergence}`, `\eqref{eq:num-inhom-rate}`).
- `Papers.arxiv_2608_22580.homFixedPointMap_contraction` and
  `Papers.arxiv_2608_22580.homSchemeIter_converges`: Theorem 6.6.

## Source correspondence

- Subsection 6.1: `\eqref{eq:num-root-scalar}`, Lemma `\label{lem:num-root}`,
  `\eqref{eq:num-d2-root}`, bisection on $(-\infty, H_1[u](x))$, `\eqref{eq:num-inhom-scheme}`,
  `\eqref{eq:num-inhom-d2}`, Remark 6.2, and `\eqref{eq:num-hom-scheme}`.
- Subsection 6.2: `\eqref{eq:num-barrier}`, barrier norm $\|w\|_b$, Lemma
  `\label{lem:num-H-contraction}` (`\eqref{eq:num-H-estimate}`), Lemma `\label{lem:num-T-monotone}`,
  Theorem `\label{thm:num-inhom-convergence}` (`\eqref{eq:num-inhom-rate}`), and Theorem
  `\label{thm:num-hom-convergence}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_22580

section ScalarRootAndBisection

/-- Lemma 6.1 (`\label{lem:num-root}`, first part): for every $h_1 \le \cdots \le h_d$ ($1 \le d$)
and $F > 0$, equation `\eqref{eq:num-root-scalar}` has a unique solution $t < h_1$. -/
theorem scalarBellmanRoot_unique_of_monotone {d : ℕ} (hd : 1 ≤ d) {h : Fin d → ℝ}
    (hmono : Monotone h) {F : ℝ} (hF : 0 < F) :
    ∃! t : ℝ, t < h ⟨0, by omega⟩ ∧ ∏ i : Fin d, (h i - t) = F := by
  have hmin : minFinVal d hd h = h ⟨0, by omega⟩ := minFinVal_of_monotone hd hmono
  simpa [hmin] using existsUnique_prod_sub_eq d hd F hF h

/-- Lemma 6.1 (`\label{lem:num-root}`, second part, `\eqref{eq:num-d2-root}`): for $d = 2$,
$h_1 \le h_2$, and $F > 0$,
$$T_F(h_1, h_2) = \frac{h_1 + h_2 - \sqrt{(h_2 - h_1)^2 + 4F}}{2}.$$ -/
theorem scalarBellmanRoot_two_eq {h₁ h₂ F : ℝ} (hh : h₁ ≤ h₂) (hF : 0 < F) :
    scalarBellmanRoot 2 (by omega) F hF ![h₁, h₂] =
      (h₁ + h₂ - Real.sqrt ((h₂ - h₁) ^ 2 + 4 * F)) / 2 := by
  let h : Fin 2 → ℝ := ![h₁, h₂]
  have hmono : Monotone h := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [h]
  set disc : ℝ := (h₂ - h₁) ^ 2 + 4 * F
  have hdisc_nonneg : 0 ≤ disc := by dsimp [disc]; positivity
  set s : ℝ := Real.sqrt disc
  set r : ℝ := (h₁ + h₂ - s) / 2
  have hdiff_lt_s : h₂ - h₁ < s := by
    have hlt_sq : (h₂ - h₁) ^ 2 < disc := by dsimp [disc]; linarith
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by dsimp [disc]; positivity)
    nlinarith [Real.sq_sqrt hdisc_nonneg]
  have hr_lt_h1 : r < h₁ := by
    dsimp [r]
    linarith
  have hr_lt_min : r < minFinVal 2 (by omega) h := by
    rw [minFinVal_of_monotone (by omega) hmono]
    simpa [h] using hr_lt_h1
  have hprod : ∏ i : Fin 2, (h i - r) = F := by
    rw [Fin.prod_univ_two]
    have h0 : h 0 - r = (s - (h₂ - h₁)) / 2 := by
      simp only [h, Matrix.cons_val_zero]
      dsimp [r]
      ring
    have h1 : h 1 - r = (s + (h₂ - h₁)) / 2 := by
      simp only [h, Matrix.cons_val_one, Matrix.cons_val_zero]
      dsimp [r]
      ring
    rw [h0, h1]
    have hsq : s ^ 2 = (h₂ - h₁) ^ 2 + 4 * F := Real.sq_sqrt hdisc_nonneg
    calc
      (s - (h₂ - h₁)) / 2 * ((s + (h₂ - h₁)) / 2)
          = (s ^ 2 - (h₂ - h₁) ^ 2) / 4 := by ring
      _ = F := by linarith
  exact scalarBellmanRoot_eq_of_prod_eq (by omega) F hF hr_lt_min hprod

/-- One bisection step on an interval `[a, b]` for a decreasing sign-changing function `P`. -/
noncomputable def bisectionStep (P : ℝ → ℝ) (ab : ℝ × ℝ) : ℝ × ℝ :=
  let m := (ab.1 + ab.2) / 2
  if 0 ≤ P m then (m, ab.2) else (ab.1, m)

/-- `n`-step bisection sequence starting from `[a₀, b₀]`. -/
noncomputable def bisectionIter (P : ℝ → ℝ) (a₀ b₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a₀, b₀)
  | n + 1 => bisectionStep P (bisectionIter P a₀ b₀ n)

/-- Invariant of bisection: bracketing `0 ≤ P a_n`, `P b_n ≤ 0`, `a_n ≤ b_n`, and interval width
`(b₀ - a₀) / 2 ^ n`. -/
theorem bisectionIter_invariant (P : ℝ → ℝ) {a₀ b₀ : ℝ}
    (hab : a₀ ≤ b₀) (hPa : 0 ≤ P a₀) (hPb : P b₀ ≤ 0) (n : ℕ) :
    (bisectionIter P a₀ b₀ n).1 ≤ (bisectionIter P a₀ b₀ n).2 ∧
    0 ≤ P (bisectionIter P a₀ b₀ n).1 ∧
    P (bisectionIter P a₀ b₀ n).2 ≤ 0 ∧
    (bisectionIter P a₀ b₀ n).2 - (bisectionIter P a₀ b₀ n).1 = (b₀ - a₀) / (2 : ℝ) ^ n := by
  induction n with
  | zero =>
    simp [bisectionIter, hab, hPa, hPb]
  | succ n ih =>
    rcases ih with ⟨hle, ha, hb, hwidth⟩
    dsimp [bisectionIter, bisectionStep]
    split_ifs with hm
    · refine ⟨by linarith, hm, hb, ?_⟩
      rw [pow_succ', ← div_div, div_right_comm, ← hwidth]
      ring
    · push Not at hm
      refine ⟨by linarith, ha, hm.le, ?_⟩
      rw [pow_succ', ← div_div, div_right_comm, ← hwidth]
      ring

/-- Existence of a left bracketing point `b₀ - 2 ^ k * η` with `0 ≤ P(a₀)` for the scalar
Bellman polynomial `P(t) = ∏ i, (h i - t) - F`, justifying the doubling search in Subsection 6.1. -/
theorem exists_bisection_bracket {d : ℕ} (hd : 1 ≤ d) (F : ℝ) (hF : 0 < F)
    (h : Fin d → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, 0 ≤ prodDiff d h (minFinVal d hd h - (2 : ℝ) ^ k * η) - F := by
  set m : ℝ := minFinVal d hd h
  set r : ℝ := F ^ ((1 : ℝ) / d) + 1
  have hr_nonneg : 0 ≤ r := by dsimp [r]; positivity
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (r / η) (by norm_num : (1 : ℝ) < 2)
  have hk_mul : r ≤ (2 : ℝ) ^ k * η := (div_lt_iff₀ hη).mp hk |>.le
  have hpow_pos : 0 < (2 : ℝ) ^ k * η := by positivity
  refine ⟨k, sub_nonneg.mpr ?_⟩
  have ht_le : m - (2 : ℝ) ^ k * η ≤ m - r := sub_le_sub_left hk_mul m
  have hanti : prodDiff d h (m - r) ≤ prodDiff d h (m - (2 : ℝ) ^ k * η) :=
    (prodDiff_antiOn hd h) (sub_le_self m hpow_pos.le) (sub_le_self m hr_nonneg) ht_le
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hfactor : ∀ i ∈ (Finset.univ : Finset (Fin d)), r ≤ h i - (m - r) := by
    intro i _
    have hmi := minFinVal_le hd h i
    dsimp [m]
    linarith
  have hpow_ge : r ^ d ≤ prodDiff d h (m - r) := by
    have hcard : r ^ d = ∏ _i ∈ (Finset.univ : Finset (Fin d)), r := by simp
    rw [hcard, prodDiff_def]
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfactor a (Finset.mem_univ a)) ih
        (Finset.prod_nonneg fun _ _ ↦ hr_nonneg)
        (hr_nonneg.trans (hfactor a (Finset.mem_univ a)))
  have hF_le_pow : F ≤ r ^ d := by
    have hbase : F ^ ((1 : ℝ) / d) ≤ r := le_add_of_nonneg_right zero_le_one
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hF.le _) hbase d
    rw [← Real.rpow_natCast _ d, ← Real.rpow_mul hF.le] at hpow
    simpa [hd_ne] using hpow
  exact hF_le_pow.trans (hpow_ge.trans hanti)

/-- Bisection convergence on `[a₀, b₀] ⊆ (-∞, min_i h_i]`: the `n`-th midpoint approximates
`scalarBellmanRoot d hd F hF h` with error at most `(b₀ - a₀) / 2 ^ (n + 1)`. -/
theorem bisection_converges_to_scalarBellmanRoot {d : ℕ} (hd : 1 ≤ d) (F : ℝ) (hF : 0 < F)
    (h : Fin d → ℝ) {a₀ b₀ : ℝ}
    (hab : a₀ ≤ b₀) (hb_le : b₀ ≤ minFinVal d hd h)
    (hPa : 0 ≤ prodDiff d h a₀ - F) (hPb : prodDiff d h b₀ - F ≤ 0) (n : ℕ) :
    let ab := bisectionIter (fun t ↦ prodDiff d h t - F) a₀ b₀ n
    |((ab.1 + ab.2) / 2) - scalarBellmanRoot d hd F hF h| ≤ (b₀ - a₀) / (2 : ℝ) ^ (n + 1) := by
  dsimp only
  set P : ℝ → ℝ := fun t ↦ prodDiff d h t - F
  set tStar : ℝ := scalarBellmanRoot d hd F hF h
  obtain ⟨hle, ha_nonneg, hb_nonpos, hwidth⟩ := bisectionIter_invariant P hab hPa hPb n
  have hb_le_b₀ : (bisectionIter P a₀ b₀ n).2 ≤ b₀ := by
    clear hle ha_nonneg hb_nonpos hwidth
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have hlen := (bisectionIter_invariant P hab hPa hPb n).1
      dsimp [bisectionIter, bisectionStep]
      split_ifs with hm
      · exact ih
      · exact (by linarith : ((bisectionIter P a₀ b₀ n).1 + (bisectionIter P a₀ b₀ n).2) / 2 ≤
          (bisectionIter P a₀ b₀ n).2).trans ih
  have htStar_lt : tStar < minFinVal d hd h := scalarBellmanRoot_lt_min hd F hF h
  have hPtStar : P tStar = 0 := by
    dsimp [P, tStar]
    rw [prodDiff_def, prod_sub_scalarBellmanRoot]
    ring
  have ha_le_tStar : (bisectionIter P a₀ b₀ n).1 ≤ tStar := by
    by_contra! hgt
    have ha_le_min : (bisectionIter P a₀ b₀ n).1 ≤ minFinVal d hd h :=
      hle.trans (hb_le_b₀.trans hb_le)
    rcases eq_or_lt_of_le ha_le_min with ha_eq | ha_lt
    · obtain ⟨i₀, hi₀⟩ := exists_eq_minFinVal hd h
      have hprod0 : prodDiff d h (bisectionIter P a₀ b₀ n).1 = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [ha_eq, hi₀])
      dsimp [P] at ha_nonneg
      linarith
    · have hlt_prod := prodDiff_strictAntiOn hd h htStar_lt ha_lt hgt
      dsimp [P] at ha_nonneg hPtStar
      linarith
  have htStar_le_b : tStar ≤ (bisectionIter P a₀ b₀ n).2 := by
    by_contra! hlt
    have hlt_prod := prodDiff_strictAntiOn hd h (lt_trans hlt htStar_lt) htStar_lt hlt
    dsimp [P] at hb_nonpos hPtStar
    linarith
  rw [abs_le, pow_succ', ← div_div, div_right_comm, ← hwidth]
  constructor <;> linarith

end ScalarRootAndBisection

section GraphSchemesAndRemark

variable {V : Type*}

/-- The inhomogeneous fixed-point operator $T_f[u]$ defined in Subsection 6.1:
$T_f[u](x) = T_{f(x)}(H_1[u](x), \dots, H_d[u](x))$ for $x \in \mathcal{U}$, and
$T_f[u](x) = g(x)$ for $x \in \mathcal{O}$. -/
noncomputable def inhomFixedPointMap (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ x ∉ O, (G.neighborFinset x).card = 2 * d)
    (f : V → ℝ) (hf : ∀ x ∉ O, 0 < f x) (g : O → ℝ)
    (u : V → ℝ) (x : V) : ℝ := by
  classical
  exact if hx : x ∈ O then g ⟨x, hx⟩
  else scalarBellmanRoot d hd (f x) (hf x hx)
    (fun i : Fin d ↦ orderStatAvg G (i.1 + 1) (by omega) x (by have := hdeg x hx; omega) u)

theorem inhomFixedPointMap_of_mem (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ x ∉ O, (G.neighborFinset x).card = 2 * d)
    (f : V → ℝ) (hf : ∀ x ∉ O, 0 < f x) (g : O → ℝ)
    (u : V → ℝ) {x : V} (hx : x ∈ O) :
    inhomFixedPointMap G O hd hdeg f hf g u x = g ⟨x, hx⟩ := by
  unfold inhomFixedPointMap
  simp only [hx, ↓reduceDIte]

theorem inhomFixedPointMap_of_notMem (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ x ∉ O, (G.neighborFinset x).card = 2 * d)
    (f : V → ℝ) (hf : ∀ x ∉ O, 0 < f x) (g : O → ℝ)
    (u : V → ℝ) {x : V} (hx : x ∉ O) :
    inhomFixedPointMap G O hd hdeg f hf g u x =
      scalarBellmanRoot d hd (f x) (hf x hx)
        (fun i : Fin d ↦
          orderStatAvg G (i.1 + 1) (by omega) x (by have := hdeg x hx; omega) u) := by
  unfold inhomFixedPointMap
  simp only [hx, ↓reduceDIte]

theorem inhomFixedPointMap_eq_bellmanOp (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ x ∉ O, (G.neighborFinset x).card = 2 * d)
    (f : V → ℝ) (hf : ∀ x ∉ O, 0 < f x) (g : O → ℝ)
    (u : V → ℝ) {x : V} (hx : x ∉ O) :
    inhomFixedPointMap G O hd hdeg f hf g u x =
      bellmanOp G d x (hdeg x hx) (f x) u := by
  rw [inhomFixedPointMap_of_notMem G O hd hdeg f hf g u hx,
    bellmanOp_eq_scalarBellmanRoot G hd x (hdeg x hx) (hf x hx) u]

/-- One step of the damped inhomogeneous scheme `\eqref{eq:num-inhom-scheme}`:
$u^{m+1}(x) = (1 - \omega) u^m(x) + \omega T_f[u^m](x)$ on $\mathcal{U}$ and $g(x)$ on
$\mathcal{O}$. -/
noncomputable def inhomSchemeStep (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ x ∉ O, (G.neighborFinset x).card = 2 * d)
    (f : V → ℝ) (hf : ∀ x ∉ O, 0 < f x) (g : O → ℝ)
    (ω : ℝ) (u : V → ℝ) (x : V) : ℝ := by
  classical
  exact if hx : x ∈ O then g ⟨x, hx⟩
  else (1 - ω) * u x + ω * inhomFixedPointMap G O hd hdeg f hf g u x

/-- The `m`-th iterate of the inhomogeneous numerical scheme `\eqref{eq:num-inhom-scheme}`. -/
noncomputable def inhomSchemeIter (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ x ∉ O, (G.neighborFinset x).card = 2 * d)
    (f : V → ℝ) (hf : ∀ x ∉ O, 0 < f x) (g : O → ℝ)
    (ω : ℝ) (u₀ : V → ℝ) (m : ℕ) : V → ℝ :=
  (inhomSchemeStep G O hd hdeg f hf g ω)^[m] u₀

/-- Explicit $d = 2$ update formula `\eqref{eq:num-inhom-d2}` for the inhomogeneous scheme. -/
theorem inhomSchemeStep_two_eq (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hdeg : ∀ x ∉ O, (G.neighborFinset x).card = 2 * 2)
    (f : V → ℝ) (hf : ∀ x ∉ O, 0 < f x) (g : O → ℝ)
    (ω : ℝ) (u : V → ℝ) {x : V} (hx : x ∉ O) :
    inhomSchemeStep G O (by omega) hdeg f hf g ω u x =
      (1 - ω) * u x + (ω / 2) *
        (orderStatAvg G 1 le_rfl x (by have := hdeg x hx; omega) u +
         orderStatAvg G 2 (by omega) x (by have := hdeg x hx; omega) u -
         Real.sqrt
           ((orderStatAvg G 2 (by omega) x (by have := hdeg x hx; omega) u -
             orderStatAvg G 1 le_rfl x (by have := hdeg x hx; omega) u) ^ 2 + 4 * f x)) := by
  unfold inhomSchemeStep
  simp only [hx, ↓reduceDIte]
  rw [inhomFixedPointMap_of_notMem G O (by omega) hdeg f hf g u hx]
  have hvec :
      (fun i : Fin 2 ↦
        orderStatAvg G (i.1 + 1) (by omega) x (by have := hdeg x hx; omega) u) =
      ![orderStatAvg G 1 le_rfl x (by have := hdeg x hx; omega) u,
        orderStatAvg G 2 (by omega) x (by have := hdeg x hx; omega) u] := by
    ext i
    fin_cases i <;> rfl
  rw [hvec, scalarBellmanRoot_two_eq
    (orderStatAvg_mono_index G le_rfl (by omega) x (by have := hdeg x hx; omega) u) (hf x hx)]
  ring

/-- Remark 6.2: a function $u$ with $u = g$ on $\mathcal{O}$ is a fixed point of $T_f$ on
$\mathcal{U}$ if and only if $u$ is strictly graph-convex on $\mathcal{U}$ and solves the
inhomogeneous graph Monge–Ampère Dirichlet problem `\eqref{eq:M-A}`. -/
theorem inhomFixedPointMap_fixed_iff (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ x ∉ O, (G.neighborFinset x).card = 2 * d)
    (f : V → ℝ) (hf : ∀ x ∉ O, 0 < f x) (g : O → ℝ) (u : V → ℝ) :
    (u = inhomFixedPointMap G O hd hdeg f hf g u) ↔
      IsStrictlyGraphConvexOn G Oᶜ u ∧
      (∀ x (hx : x ∉ O), graphMongeAmpere G d x (hdeg x hx) u = f x) ∧
      (∀ x (hx : x ∈ O), u x = g ⟨x, hx⟩) := by
  classical
  constructor
  · intro hfix
    have hbdry : ∀ x (hx : x ∈ O), u x = g ⟨x, hx⟩ := fun x hx ↦ by
      rw [hfix, inhomFixedPointMap_of_mem _ _ _ _ _ _ _ _ hx]
    have hbell : ∀ x (hx : x ∉ O), u x = bellmanOp G d x (hdeg x hx) (f x) u := fun x hx ↦ by
      rw [← inhomFixedPointMap_eq_bellmanOp G O hd hdeg f hf g u hx]
      exact congrFun hfix x
    obtain ⟨hconv, hma⟩ :=
      (bellmanOp_fixed_iff_isStrictlyGraphConvexOn_and_graphMongeAmpere_eq
        G O hd hdeg f hf u).mp hbell
    exact ⟨hconv, hma, hbdry⟩
  · rintro ⟨hconv, hma, hbdry⟩
    have hbell :=
      (bellmanOp_fixed_iff_isStrictlyGraphConvexOn_and_graphMongeAmpere_eq
        G O hd hdeg f hf u).mpr ⟨hconv, hma⟩
    ext x
    by_cases hx : x ∈ O
    · rw [inhomFixedPointMap_of_mem _ _ _ _ _ _ _ _ hx]
      exact hbdry x hx
    · rw [inhomFixedPointMap_eq_bellmanOp _ _ _ _ _ _ _ _ hx]
      exact hbell x hx

/-- The homogeneous fixed-point operator $T_0[u]$ defined in Subsection 6.1:
$T_0[u](x) = H_1[u](x)$ for $x \in \mathcal{U}$, and $T_0[u](x) = g(x)$ for $x \in \mathcal{O}$. -/
noncomputable def homFixedPointMap (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hdeg2 : ∀ x ∉ O, 2 ≤ (G.neighborFinset x).card) (g : O → ℝ)
    (u : V → ℝ) (x : V) : ℝ := by
  classical
  exact if hx : x ∈ O then g ⟨x, hx⟩
  else orderStatAvg G 1 le_rfl x (hdeg2 x hx) u

theorem homFixedPointMap_of_mem (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hdeg2 : ∀ x ∉ O, 2 ≤ (G.neighborFinset x).card) (g : O → ℝ)
    (u : V → ℝ) {x : V} (hx : x ∈ O) :
    homFixedPointMap G O hdeg2 g u x = g ⟨x, hx⟩ := by
  unfold homFixedPointMap
  simp only [hx, ↓reduceDIte]

theorem homFixedPointMap_of_notMem (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hdeg2 : ∀ x ∉ O, 2 ≤ (G.neighborFinset x).card) (g : O → ℝ)
    (u : V → ℝ) {x : V} (hx : x ∉ O) :
    homFixedPointMap G O hdeg2 g u x = orderStatAvg G 1 le_rfl x (hdeg2 x hx) u := by
  unfold homFixedPointMap
  simp only [hx, ↓reduceDIte]

/-- One step of the damped homogeneous scheme `\eqref{eq:num-hom-scheme}`:
$u^{m+1}(x) = (1 - \omega) u^m(x) + \omega H_1[u^m](x)$ on $\mathcal{U}$ and $g(x)$ on
$\mathcal{O}$. -/
noncomputable def homSchemeStep (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hdeg2 : ∀ x ∉ O, 2 ≤ (G.neighborFinset x).card) (g : O → ℝ)
    (ω : ℝ) (u : V → ℝ) (x : V) : ℝ := by
  classical
  exact if hx : x ∈ O then g ⟨x, hx⟩
  else (1 - ω) * u x + ω * homFixedPointMap G O hdeg2 g u x

/-- The `m`-th iterate of the homogeneous numerical scheme `\eqref{eq:num-hom-scheme}`. -/
noncomputable def homSchemeIter (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hdeg2 : ∀ x ∉ O, 2 ≤ (G.neighborFinset x).card) (g : O → ℝ)
    (ω : ℝ) (u₀ : V → ℝ) (m : ℕ) : V → ℝ :=
  (homSchemeStep G O hdeg2 g ω)^[m] u₀

end GraphSchemesAndRemark

section BarrierNormAndContraction

variable {V : Type*}

/-- The maximum barrier value $B = \max_{x \in \mathcal{U}} b(x)$ (defaulting to `1` if
$\mathcal{U} = \emptyset$). -/
noncomputable def barrierMax [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hpluck : PluckingCondition G O) : ℝ :=
  if hU : (unlabeledFinset O).Nonempty then
    (unlabeledFinset O).sup' hU (peelingBarrier G O hpluck)
  else 1

theorem one_le_barrierMax [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hpluck : PluckingCondition G O) :
    1 ≤ barrierMax G O hpluck := by
  unfold barrierMax
  split_ifs with hU
  · obtain ⟨x₀, hx₀⟩ := hU
    exact (one_le_peelingBarrier_of_notMem G O hpluck (mem_unlabeledFinset.mp hx₀)).trans
      (Finset.le_sup' (peelingBarrier G O hpluck) hx₀)
  · exact le_rfl

theorem peelingBarrier_le_barrierMax [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hpluck : PluckingCondition G O) {x : V} (hx : x ∉ O) :
    peelingBarrier G O hpluck x ≤ barrierMax G O hpluck := by
  have hxU : x ∈ unlabeledFinset O := mem_unlabeledFinset.mpr hx
  have hne : (unlabeledFinset O).Nonempty := ⟨x, hxU⟩
  unfold barrierMax
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (peelingBarrier G O hpluck) hxU

/-- The barrier-weighted norm $\|w\|_b = \max_{x \in \mathcal{U}} \frac{|w(x)|}{b(x)}$ defined
in Subsection 6.2 (defaulting to `0` if $\mathcal{U} = \emptyset$). -/
noncomputable def barrierNorm [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hpluck : PluckingCondition G O) (w : V → ℝ) : ℝ :=
  if hU : (unlabeledFinset O).Nonempty then
    (unlabeledFinset O).sup' hU (fun x ↦ |w x| / peelingBarrier G O hpluck x)
  else 0

theorem barrierNorm_nonneg [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hpluck : PluckingCondition G O) (w : V → ℝ) :
    0 ≤ barrierNorm G O hpluck w := by
  unfold barrierNorm
  split_ifs with hU
  · obtain ⟨x₀, hx₀⟩ := hU
    have hb_pos : 0 < peelingBarrier G O hpluck x₀ :=
      lt_of_lt_of_le zero_lt_one
        (one_le_peelingBarrier_of_notMem G O hpluck (mem_unlabeledFinset.mp hx₀))
    exact (div_nonneg (abs_nonneg _) hb_pos.le).trans
      (Finset.le_sup' (fun x ↦ |w x| / peelingBarrier G O hpluck x) hx₀)
  · exact le_rfl

theorem div_peelingBarrier_le_barrierNorm [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hpluck : PluckingCondition G O) (w : V → ℝ) {x : V} (hx : x ∉ O) :
    |w x| / peelingBarrier G O hpluck x ≤ barrierNorm G O hpluck w := by
  have hxU : x ∈ unlabeledFinset O := mem_unlabeledFinset.mpr hx
  have hne : (unlabeledFinset O).Nonempty := ⟨x, hxU⟩
  unfold barrierNorm
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun y ↦ |w y| / peelingBarrier G O hpluck y) hxU

theorem abs_le_barrierNorm_mul_peelingBarrier [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hpluck : PluckingCondition G O) {w : V → ℝ} (hwO : ∀ x ∈ O, w x = 0) (x : V) :
    |w x| ≤ barrierNorm G O hpluck w * peelingBarrier G O hpluck x := by
  by_cases hx : x ∈ O
  · simp [hwO x hx, peelingBarrier_eq_zero_of_mem G O hpluck hx]
  · have hb_pos : 0 < peelingBarrier G O hpluck x :=
      lt_of_lt_of_le zero_lt_one (one_le_peelingBarrier_of_notMem G O hpluck hx)
    exact (div_le_iff₀ hb_pos).mp (div_peelingBarrier_le_barrierNorm G O hpluck w hx)

theorem barrierNorm_le_of_abs_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hpluck : PluckingCondition G O) {w : V → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x ∉ O, |w x| ≤ C * peelingBarrier G O hpluck x) :
    barrierNorm G O hpluck w ≤ C := by
  unfold barrierNorm
  split_ifs with hU
  · refine Finset.sup'_le _ _ fun x hxU ↦ ?_
    have hx : x ∉ O := mem_unlabeledFinset.mp hxU
    have hb_pos : 0 < peelingBarrier G O hpluck x :=
      lt_of_lt_of_le zero_lt_one (one_le_peelingBarrier_of_notMem G O hpluck hx)
    exact (div_le_iff₀ hb_pos).mpr (hbound x hx)
  · exact hC

/-- Definite property of the barrier norm on functions vanishing on $\mathcal{O}$. -/
theorem barrierNorm_eq_zero_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hpluck : PluckingCondition G O) {w : V → ℝ} (hwO : ∀ x ∈ O, w x = 0) :
    barrierNorm G O hpluck w = 0 ↔ w = 0 := by
  constructor
  · intro h0
    ext x
    have hle := abs_le_barrierNorm_mul_peelingBarrier G O hpluck hwO x
    rw [h0, zero_mul] at hle
    exact abs_nonpos_iff.mp hle
  · rintro rfl
    apply le_antisymm _ (barrierNorm_nonneg G O hpluck 0)
    exact barrierNorm_le_of_abs_le G O hpluck le_rfl fun _ _ ↦ by simp

/-- Homogeneity of the barrier norm: `‖c • w‖_b = |c| * ‖w‖_b`. -/
theorem barrierNorm_smul [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hpluck : PluckingCondition G O) (c : ℝ) (w : V → ℝ) :
    barrierNorm G O hpluck (fun x ↦ c * w x) = |c| * barrierNorm G O hpluck w := by
  unfold barrierNorm
  split_ifs with hU
  · apply le_antisymm
    · refine Finset.sup'_le _ _ fun x hxU ↦ ?_
      rw [abs_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun y ↦ |w y| / peelingBarrier G O hpluck y) hxU) (abs_nonneg c)
    · by_cases hc : c = 0
      · simp [hc]
      · have habs_pos : 0 < |c| := abs_pos.mpr hc
        rw [← le_div_iff₀' habs_pos]
        refine Finset.sup'_le _ _ fun x hxU ↦ ?_
        rw [le_div_iff₀' habs_pos, ← mul_div_assoc, ← abs_mul]
        exact Finset.le_sup' (fun y ↦ |c * w y| / peelingBarrier G O hpluck y) hxU
  · simp

/-- Triangle inequality for the barrier norm: `‖w₁ + w₂‖_b ≤ ‖w₁‖_b + ‖w₂‖_b`. -/
theorem barrierNorm_add_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hpluck : PluckingCondition G O) (w₁ w₂ : V → ℝ) :
    barrierNorm G O hpluck (fun x ↦ w₁ x + w₂ x) ≤
      barrierNorm G O hpluck w₁ + barrierNorm G O hpluck w₂ := by
  unfold barrierNorm
  split_ifs with hU
  · refine Finset.sup'_le _ _ fun x hxU ↦ ?_
    have hb_pos : 0 < peelingBarrier G O hpluck x :=
      lt_of_lt_of_le zero_lt_one
        (one_le_peelingBarrier_of_notMem G O hpluck (mem_unlabeledFinset.mp hxU))
    have h1 : |w₁ x| / peelingBarrier G O hpluck x ≤
        (unlabeledFinset O).sup' hU (fun y ↦ |w₁ y| / peelingBarrier G O hpluck y) :=
      Finset.le_sup' (fun y ↦ |w₁ y| / peelingBarrier G O hpluck y) hxU
    have h2 : |w₂ x| / peelingBarrier G O hpluck x ≤
        (unlabeledFinset O).sup' hU (fun y ↦ |w₂ y| / peelingBarrier G O hpluck y) :=
      Finset.le_sup' (fun y ↦ |w₂ y| / peelingBarrier G O hpluck y) hxU
    calc
      |w₁ x + w₂ x| / peelingBarrier G O hpluck x
          ≤ (|w₁ x| + |w₂ x|) / peelingBarrier G O hpluck x :=
            div_le_div_of_nonneg_right (abs_add_le _ _) hb_pos.le
      _ = |w₁ x| / peelingBarrier G O hpluck x + |w₂ x| / peelingBarrier G O hpluck x :=
            add_div _ _ _
      _ ≤ _ := add_le_add h1 h2
  · simp

/-- Lemma 6.3 (`\label{lem:num-H-contraction}`, `\eqref{eq:num-H-estimate}`): for
$u, v : \mathcal{X} \to \mathbb{R}$ agreeing on $\mathcal{O}$ and $\mu = \|u - v\|_b$,
$$|H_i[u](x) - H_i[v](x)| \le \mu (b(x) - 1)$$
for every $x \in \mathcal{U}$ and $1 \le i \le d$. -/
theorem orderStatAvg_sub_abs_le_barrierNorm [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hpluck : PluckingCondition G O)
    {u v : V → ℝ} (huvO : ∀ y ∈ O, u y = v y)
    {i : ℕ} (hi : 1 ≤ i) {x : V} (hx : x ∉ O)
    (hdeg : 2 * i ≤ (G.neighborFinset x).card) :
    |orderStatAvg G i hi x hdeg u - orderStatAvg G i hi x hdeg v| ≤
      barrierNorm G O hpluck (fun y ↦ u y - v y) * (peelingBarrier G O hpluck x - 1) := by
  set b : V → ℝ := peelingBarrier G O hpluck
  set μ : ℝ := barrierNorm G O hpluck (fun y ↦ u y - v y)
  have hμ_nonneg : 0 ≤ μ := barrierNorm_nonneg G O hpluck _
  have hwO : ∀ y ∈ O, u y - v y = 0 := fun y hy ↦ sub_eq_zero.mpr (huvO y hy)
  have hdeg2 : 2 ≤ (G.neighborFinset x).card := by omega
  have hb_step : pairAvgMax b (G.neighborFinset x) hdeg2 + 1 ≤ b x :=
    peelingBarrier_pairAvgMax_add_one_le G O hpluck hx hdeg2
  have hone_side : ∀ (p q : V → ℝ), (∀ y : V, p y ≤ q y + μ * b y) →
      orderStatAvg G i hi x hdeg p ≤ orderStatAvg G i hi x hdeg q + μ * (b x - 1) := by
    intro p q hpq
    have hmono : orderStatAvg G i hi x hdeg p ≤
        orderStatAvg G i hi x hdeg (fun y ↦ q y + μ * b y) :=
      orderStatAvg_mono G hi x hdeg fun y _ ↦ hpq y
    refine hmono.trans ?_
    rw [← sub_le_iff_le_add]
    refine le_orderStatAvg G hi x hdeg q fun S hS_sub hS_card ↦ ?_
    have hS2 : 2 ≤ S.card := by omega
    rw [sub_le_iff_le_add]
    refine (orderStatAvg_le_pairAvgMax G hi x hdeg (fun y ↦ q y + μ * b y) hS_sub hS_card).trans ?_
    refine pairAvgMax_le hS2 fun y₁ hy₁ y₂ hy₂ hy₁₂ ↦ ?_
    have hq_le : (q y₁ + q y₂) / 2 ≤ pairAvgMax q S hS2 :=
      le_pairAvgMax hS2 hy₁ hy₂ hy₁₂
    have hb_le : (b y₁ + b y₂) / 2 ≤ pairAvgMax b (G.neighborFinset x) hdeg2 :=
      le_pairAvgMax hdeg2 (hS_sub hy₁) (hS_sub hy₂) hy₁₂
    have hlin : (q y₁ + μ * b y₁ + (q y₂ + μ * b y₂)) / 2 =
        (q y₁ + q y₂) / 2 + μ * ((b y₁ + b y₂) / 2) := by ring
    rw [hlin]
    nlinarith
  have huv_le : ∀ y : V, u y ≤ v y + μ * b y := by
    intro y
    have habs := abs_le_barrierNorm_mul_peelingBarrier G O hpluck hwO y
    linarith [(abs_le.mp habs).2]
  have hvu_le : ∀ y : V, v y ≤ u y + μ * b y := by
    intro y
    have habs := abs_le_barrierNorm_mul_peelingBarrier G O hpluck hwO y
    linarith [(abs_le.mp habs).1]
  rw [abs_le]
  constructor
  · linarith [hone_side v u hvu_le]
  · linarith [hone_side u v huv_le]

/-- Lemma 6.4 (`\label{lem:num-T-monotone}`, first part): for fixed $F > 0$ and $1 \le d$,
the scalar Bellman root $T_F(h_1, \dots, h_d)$ is monotone nondecreasing in $h$. -/
theorem scalarBellmanRoot_mono {d : ℕ} (hd : 1 ≤ d) {F : ℝ} (hF : 0 < F)
    {h₁ h₂ : Fin d → ℝ} (hh : ∀ i : Fin d, h₁ i ≤ h₂ i) :
    scalarBellmanRoot d hd F hF h₁ ≤ scalarBellmanRoot d hd F hF h₂ := by
  by_contra! hgt
  set t₁ : ℝ := scalarBellmanRoot d hd F hF h₁
  set t₂ : ℝ := scalarBellmanRoot d hd F hF h₂
  have ht₁_lt₁ : ∀ i : Fin d, t₁ < h₁ i := scalarBellmanRoot_lt hd F hF h₁
  have ht₁_lt₂ : ∀ i : Fin d, t₁ < h₂ i := fun i ↦ lt_of_lt_of_le (ht₁_lt₁ i) (hh i)
  have ht₁_mem : t₁ ∈ Set.Iio (minFinVal d hd h₂) := by
    change t₁ < minFinVal d hd h₂
    rw [lt_minFinVal_iff]
    exact ht₁_lt₂
  have ht₂_mem : t₂ ∈ Set.Iio (minFinVal d hd h₂) := scalarBellmanRoot_lt_min hd F hF h₂
  have hprod_le : ∏ i : Fin d, (h₁ i - t₁) ≤ ∏ i : Fin d, (h₂ i - t₁) := by
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (sub_le_sub_right (hh a) t₁) ih
        (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (ht₁_lt₁ i).le)
        (sub_nonneg.mpr (ht₁_lt₂ a).le)
  have hprod_lt : ∏ i : Fin d, (h₂ i - t₁) < ∏ i : Fin d, (h₂ i - t₂) :=
    prodDiff_strictAntiOn hd h₂ ht₂_mem ht₁_mem hgt
  have hF₁ := prod_sub_scalarBellmanRoot hd F hF h₁
  have hF₂ := prod_sub_scalarBellmanRoot hd F hF h₂
  linarith

/-- Lemma 6.4 (`\label{lem:num-T-monotone}`, second part): for fixed $F > 0$, $1 \le d$, and
$c \in \mathbb{R}$,
$$T_F(h_1 + c, \dots, h_d + c) = T_F(h_1, \dots, h_d) + c.$$ -/
@[simp]
theorem scalarBellmanRoot_add_const {d : ℕ} (hd : 1 ≤ d) {F : ℝ} (hF : 0 < F)
    (h : Fin d → ℝ) (c : ℝ) :
    scalarBellmanRoot d hd F hF (fun i ↦ h i + c) = scalarBellmanRoot d hd F hF h + c := by
  refine scalarBellmanRoot_eq_of_prod_eq hd F hF ?_ ?_
  · rw [lt_minFinVal_iff]
    intro i
    linarith [scalarBellmanRoot_lt hd F hF h i]
  · simp only [add_sub_add_right_eq_sub]
    exact prod_sub_scalarBellmanRoot hd F hF h

/-- Lemma 6.4 (`\label{lem:num-T-monotone}`, homogeneous case $T_0(h) = h_1$). -/
theorem homScalarMap_mono {d : ℕ} (hd : 1 ≤ d) {h₁ h₂ : Fin d → ℝ}
    (hh : ∀ i : Fin d, h₁ i ≤ h₂ i) :
    h₁ ⟨0, by omega⟩ ≤ h₂ ⟨0, by omega⟩ :=
  hh ⟨0, by omega⟩

/-- Lemma 6.4 (`\label{lem:num-T-monotone}`, translation equivariance for $T_0$). -/
theorem homScalarMap_add_const {d : ℕ} (hd : 1 ≤ d) (h : Fin d → ℝ) (c : ℝ) :
    (fun i : Fin d ↦ h i + c) ⟨0, by omega⟩ = h ⟨0, by omega⟩ + c :=
  rfl

/-- Theorem 6.5 (`\label{thm:num-inhom-convergence}`, contraction of $T_f$): under the plucking
condition `\eqref{eq:plucking-condition}`, uniform interior degree $2d$ ($d \ge 1$), and $f > 0$,
$$\|T_f[u] - T_f[v]\|_b \le \left(1 - \frac{1}{B}\right) \|u - v\|_b$$
for all $u, v$ agreeing with $g$ on $\mathcal{O}$. -/
theorem inhomFixedPointMap_contraction [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ x ∉ O, (G.neighborFinset x).card = 2 * d)
    (f : V → ℝ) (hf : ∀ x ∉ O, 0 < f x) (g : O → ℝ)
    (hpluck : PluckingCondition G O)
    {u v : V → ℝ} (huO : ∀ x (hx : x ∈ O), u x = g ⟨x, hx⟩)
    (hvO : ∀ x (hx : x ∈ O), v x = g ⟨x, hx⟩) :
    barrierNorm G O hpluck
      (fun x ↦ inhomFixedPointMap G O hd hdeg f hf g u x -
        inhomFixedPointMap G O hd hdeg f hf g v x) ≤
      (1 - 1 / barrierMax G O hpluck) * barrierNorm G O hpluck (fun x ↦ u x - v x) := by
  set b : V → ℝ := peelingBarrier G O hpluck
  set B : ℝ := barrierMax G O hpluck
  set μ : ℝ := barrierNorm G O hpluck (fun x ↦ u x - v x)
  have hB_ge : 1 ≤ B := one_le_barrierMax G O hpluck
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge
  have hμ_nonneg : 0 ≤ μ := barrierNorm_nonneg G O hpluck _
  have huvO : ∀ x ∈ O, u x = v x := fun x hx ↦ (huO x hx).trans (hvO x hx).symm
  refine barrierNorm_le_of_abs_le G O hpluck
    (mul_nonneg (sub_nonneg.mpr ((div_le_one hB_pos).mpr hB_ge)) hμ_nonneg) fun x hx ↦ ?_
  have hb_ge1 : 1 ≤ b x := one_le_peelingBarrier_of_notMem G O hpluck hx
  have hb_leB : b x ≤ B := peelingBarrier_le_barrierMax G O hpluck hx
  have hb_pos : 0 < b x := lt_of_lt_of_le zero_lt_one hb_ge1
  have hH_est : ∀ i : Fin d,
      |orderStatAvg G (i.1 + 1) (by omega) x (by have := hdeg x hx; omega) u -
       orderStatAvg G (i.1 + 1) (by omega) x (by have := hdeg x hx; omega) v| ≤
        μ * (b x - 1) := fun i ↦
    orderStatAvg_sub_abs_le_barrierNorm G O hpluck huvO (by omega) hx (by have := hdeg x hx; omega)
  have hT_le :
      inhomFixedPointMap G O hd hdeg f hf g u x ≤
        inhomFixedPointMap G O hd hdeg f hf g v x + μ * (b x - 1) := by
    rw [inhomFixedPointMap_of_notMem _ _ _ _ _ _ _ _ hx,
      inhomFixedPointMap_of_notMem _ _ _ _ _ _ _ _ hx,
      ← scalarBellmanRoot_add_const hd (hf x hx)]
    refine scalarBellmanRoot_mono hd (hf x hx) fun i ↦ ?_
    linarith [(abs_le.mp (hH_est i)).2]
  have hT_ge :
      inhomFixedPointMap G O hd hdeg f hf g v x ≤
        inhomFixedPointMap G O hd hdeg f hf g u x + μ * (b x - 1) := by
    rw [inhomFixedPointMap_of_notMem _ _ _ _ _ _ _ _ hx,
      inhomFixedPointMap_of_notMem _ _ _ _ _ _ _ _ hx,
      ← scalarBellmanRoot_add_const hd (hf x hx)]
    refine scalarBellmanRoot_mono hd (hf x hx) fun i ↦ ?_
    linarith [(abs_le.mp (hH_est i)).1]
  have habs_T :
      |inhomFixedPointMap G O hd hdeg f hf g u x -
        inhomFixedPointMap G O hd hdeg f hf g v x| ≤ μ * (b x - 1) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hfrac : (b x - 1) / b x ≤ 1 - 1 / B := by
    rw [sub_div, div_self hb_pos.ne']
    exact sub_le_sub_left (div_le_div_of_nonneg_left zero_le_one hb_pos hb_leB) 1
  have hmul : b x - 1 ≤ (1 - 1 / B) * b x := (div_le_iff₀ hb_pos).mp hfrac
  calc
    |inhomFixedPointMap G O hd hdeg f hf g u x -
      inhomFixedPointMap G O hd hdeg f hf g v x|
        ≤ μ * (b x - 1) := habs_T
    _ ≤ μ * ((1 - 1 / B) * b x) := mul_le_mul_of_nonneg_left hmul hμ_nonneg
    _ = (1 - 1 / B) * μ * b x := by ring

/-- One-step contraction of the damped inhomogeneous scheme $S_{\omega, f}$ (`Theorem 6.5`):
for $0 < \omega \le 1$,
$$\|S_{\omega, f}[u] - S_{\omega, f}[v]\|_b \le \left(1 - \frac{\omega}{B}\right) \|u - v\|_b.$$ -/
theorem inhomSchemeStep_contraction [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ x ∉ O, (G.neighborFinset x).card = 2 * d)
    (f : V → ℝ) (hf : ∀ x ∉ O, 0 < f x) (g : O → ℝ)
    (hpluck : PluckingCondition G O)
    {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    {u v : V → ℝ} (huO : ∀ x (hx : x ∈ O), u x = g ⟨x, hx⟩)
    (hvO : ∀ x (hx : x ∈ O), v x = g ⟨x, hx⟩) :
    barrierNorm G O hpluck
      (fun x ↦ inhomSchemeStep G O hd hdeg f hf g ω u x -
        inhomSchemeStep G O hd hdeg f hf g ω v x) ≤
      (1 - ω / barrierMax G O hpluck) * barrierNorm G O hpluck (fun x ↦ u x - v x) := by
  set B : ℝ := barrierMax G O hpluck
  set μ : ℝ := barrierNorm G O hpluck (fun x ↦ u x - v x)
  have hT := inhomFixedPointMap_contraction G O hd hdeg f hf g hpluck huO hvO
  have hdecomp : (fun x ↦ inhomSchemeStep G O hd hdeg f hf g ω u x -
      inhomSchemeStep G O hd hdeg f hf g ω v x) =
      fun x ↦ (1 - ω) * (u x - v x) +
        ω * (inhomFixedPointMap G O hd hdeg f hf g u x -
          inhomFixedPointMap G O hd hdeg f hf g v x) := by
    ext x
    unfold inhomSchemeStep
    by_cases hx : x ∈ O
    · simp only [hx, ↓reduceDIte, huO x hx, hvO x hx,
        inhomFixedPointMap_of_mem _ _ _ _ _ _ _ _ hx]
      ring
    · simp only [hx, ↓reduceDIte]
      ring
  rw [hdecomp]
  have htri := barrierNorm_add_le G O hpluck
    (fun x ↦ (1 - ω) * (u x - v x))
    (fun x ↦ ω * (inhomFixedPointMap G O hd hdeg f hf g u x -
      inhomFixedPointMap G O hd hdeg f hf g v x))
  rw [barrierNorm_smul, barrierNorm_smul, abs_of_nonneg (sub_nonneg.mpr hω1),
    abs_of_nonneg hω0] at htri
  have hμ_nonneg : 0 ≤ μ := barrierNorm_nonneg G O hpluck _
  have hcalc : (1 - ω) * μ + ω * ((1 - 1 / B) * μ) = (1 - ω / B) * μ := by ring
  nlinarith

theorem inhomSchemeIter_of_mem (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ x ∉ O, (G.neighborFinset x).card = 2 * d)
    (f : V → ℝ) (hf : ∀ x ∉ O, 0 < f x) (g : O → ℝ)
    (ω : ℝ) (u₀ : V → ℝ) (hu₀O : ∀ x (hx : x ∈ O), u₀ x = g ⟨x, hx⟩)
    (m : ℕ) {x : V} (hx : x ∈ O) :
    inhomSchemeIter G O hd hdeg f hf g ω u₀ m x = g ⟨x, hx⟩ := by
  induction m with
  | zero => exact hu₀O x hx
  | succ m _ =>
    rw [inhomSchemeIter, Function.iterate_succ_apply']
    unfold inhomSchemeStep
    simp only [hx, ↓reduceDIte]

/-- Theorem 6.5 (`\label{thm:num-inhom-convergence}`, `\eqref{eq:num-inhom-rate}`): on a finite
1-degenerate graph with uniform interior degree $2d$ ($d \ge 1$) and $f > 0$, for every
$0 < \omega \le 1$ and every initial datum $u^0$ satisfying $u^0 = g$ on $\mathcal{O}$, the
iteration `\eqref{eq:num-inhom-scheme}` converges to the unique strictly graph-convex solution
$u^*$ of `\eqref{eq:M-A}` with geometric rate
$$\|u^m - u^*\|_b \le \left(1 - \frac{\omega}{B}\right)^m \|u^0 - u^*\|_b.$$ -/
theorem inhomSchemeIter_converges [Finite V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ x ∉ O, (G.neighborFinset x).card = 2 * d)
    (f : V → ℝ) (hf : ∀ x ∉ O, 0 < f x) (g : O → ℝ)
    (hpluck : PluckingCondition G O)
    {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≤ 1)
    (u₀ : V → ℝ) (hu₀O : ∀ x (hx : x ∈ O), u₀ x = g ⟨x, hx⟩) :
    ∃! uStar : V → ℝ,
      IsStrictlyGraphConvexOn G Oᶜ uStar ∧
      (∀ x (hx : x ∉ O), graphMongeAmpere G d x (hdeg x hx) uStar = f x) ∧
      (∀ x (hx : x ∈ O), uStar x = g ⟨x, hx⟩) ∧
      (∀ m : ℕ,
        let _ := Fintype.ofFinite V
        barrierNorm G O hpluck (fun x ↦ inhomSchemeIter G O hd hdeg f hf g ω u₀ m x - uStar x) ≤
          (1 - ω / barrierMax G O hpluck) ^ m *
            barrierNorm G O hpluck (fun x ↦ u₀ x - uStar x)) ∧
      (∀ x : V,
        Filter.Tendsto (fun m ↦ inhomSchemeIter G O hd hdeg f hf g ω u₀ m x)
          Filter.atTop (nhds (uStar x))) := by
  let _ := Fintype.ofFinite V
  obtain ⟨uStar, ⟨hconv, hma, hbdry⟩, huStar_uniq⟩ :=
    existsUnique_mongeAmpere_solution_of_pluckingCondition G O hd hdeg f hf g hpluck
  have huStar_fix : uStar = inhomFixedPointMap G O hd hdeg f hf g uStar :=
    (inhomFixedPointMap_fixed_iff G O hd hdeg f hf g uStar).mpr ⟨hconv, hma, hbdry⟩
  have huStar_step : inhomSchemeStep G O hd hdeg f hf g ω uStar = uStar := by
    ext x
    unfold inhomSchemeStep
    by_cases hx : x ∈ O
    · simp only [hx, ↓reduceDIte, hbdry x hx]
    · simp only [hx, ↓reduceDIte]
      have hfx : inhomFixedPointMap G O hd hdeg f hf g uStar x = uStar x :=
        (congrFun huStar_fix x).symm
      rw [hfx]
      ring
  set B : ℝ := barrierMax G O hpluck
  have hB_ge : 1 ≤ B := one_le_barrierMax G O hpluck
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge
  set q : ℝ := 1 - ω / B
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]
    have hdiv : ω / B ≤ 1 := (div_le_one hB_pos).mpr (hω1.trans hB_ge)
    linarith
  have hq_lt_one : q < 1 := by
    dsimp [q]
    have hdiv : 0 < ω / B := div_pos hω0 hB_pos
    linarith
  have hrate : ∀ m : ℕ,
      barrierNorm G O hpluck (fun x ↦ inhomSchemeIter G O hd hdeg f hf g ω u₀ m x - uStar x) ≤
        q ^ m * barrierNorm G O hpluck (fun x ↦ u₀ x - uStar x) := by
    intro m
    induction m with
    | zero => simp [inhomSchemeIter]
    | succ m ih =>
      have hstep_eq :
          (fun x ↦ inhomSchemeIter G O hd hdeg f hf g ω u₀ (m + 1) x - uStar x) =
          fun x ↦ inhomSchemeStep G O hd hdeg f hf g ω
              (inhomSchemeIter G O hd hdeg f hf g ω u₀ m) x -
            inhomSchemeStep G O hd hdeg f hf g ω uStar x := by
        ext x
        rw [inhomSchemeIter, Function.iterate_succ_apply', huStar_step]
        rfl
      rw [hstep_eq]
      have hcon := inhomSchemeStep_contraction G O hd hdeg f hf g hpluck hω0.le hω1
        (fun x hx ↦ inhomSchemeIter_of_mem G O hd hdeg f hf g ω u₀ hu₀O m hx) hbdry
      calc
        barrierNorm G O hpluck
            (fun x ↦ inhomSchemeStep G O hd hdeg f hf g ω
                (inhomSchemeIter G O hd hdeg f hf g ω u₀ m) x -
              inhomSchemeStep G O hd hdeg f hf g ω uStar x)
            ≤ q * barrierNorm G O hpluck
                (fun x ↦ inhomSchemeIter G O hd hdeg f hf g ω u₀ m x - uStar x) := hcon
        _ ≤ q * (q ^ m * barrierNorm G O hpluck (fun x ↦ u₀ x - uStar x)) :=
              mul_le_mul_of_nonneg_left ih hq_nonneg
        _ = q ^ (m + 1) * barrierNorm G O hpluck (fun x ↦ u₀ x - uStar x) := by
              rw [pow_succ']
              ring
  have htendsto : ∀ x : V,
      Filter.Tendsto (fun m ↦ inhomSchemeIter G O hd hdeg f hf g ω u₀ m x)
        Filter.atTop (nhds (uStar x)) := by
    intro x
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [Real.norm_eq_abs]
    set C : ℝ := barrierNorm G O hpluck (fun y ↦ u₀ y - uStar y) * peelingBarrier G O hpluck x
    have h_upper : ∀ m : ℕ,
        |inhomSchemeIter G O hd hdeg f hf g ω u₀ m x - uStar x| ≤ C * q ^ m := by
      intro m
      have hwO : ∀ y ∈ O,
          inhomSchemeIter G O hd hdeg f hf g ω u₀ m y - uStar y = 0 := fun y hy ↦ by
        rw [inhomSchemeIter_of_mem G O hd hdeg f hf g ω u₀ hu₀O m hy, hbdry y hy, sub_self]
      have habs := abs_le_barrierNorm_mul_peelingBarrier G O hpluck hwO x
      have hb_nonneg : 0 ≤ peelingBarrier G O hpluck x := by
        by_cases hx : x ∈ O
        · simp [peelingBarrier_eq_zero_of_mem G O hpluck hx]
        · linarith [one_le_peelingBarrier_of_notMem G O hpluck hx]
      calc
        |inhomSchemeIter G O hd hdeg f hf g ω u₀ m x - uStar x|
            ≤ barrierNorm G O hpluck
                (fun y ↦ inhomSchemeIter G O hd hdeg f hf g ω u₀ m y - uStar y) *
              peelingBarrier G O hpluck x := habs
        _ ≤ (q ^ m * barrierNorm G O hpluck (fun y ↦ u₀ y - uStar y)) *
              peelingBarrier G O hpluck x :=
            mul_le_mul_of_nonneg_right (hrate m) hb_nonneg
        _ = C * q ^ m := by dsimp [C]; ring
    have h_lim : Filter.Tendsto (fun m : ℕ ↦ C * q ^ m) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).const_mul C
    exact squeeze_zero (fun _ ↦ abs_nonneg _) h_upper h_lim
  refine ⟨uStar, ⟨hconv, hma, hbdry, hrate, htendsto⟩, ?_⟩
  rintro v ⟨hv_conv, hv_ma, hv_bdry, _, _⟩
  exact huStar_uniq v ⟨hv_conv, hv_ma, hv_bdry⟩

/-- Theorem 6.6 (`\label{thm:num-hom-convergence}`, contraction of $T_0$): under the plucking
condition `\eqref{eq:plucking-condition}`,
$$\|T_0[u] - T_0[v]\|_b \le \left(1 - \frac{1}{B}\right) \|u - v\|_b$$
for all $u, v$ agreeing with $g$ on $\mathcal{O}$. -/
theorem homFixedPointMap_contraction [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hdeg2 : ∀ x ∉ O, 2 ≤ (G.neighborFinset x).card) (g : O → ℝ)
    (hpluck : PluckingCondition G O)
    {u v : V → ℝ} (huO : ∀ x (hx : x ∈ O), u x = g ⟨x, hx⟩)
    (hvO : ∀ x (hx : x ∈ O), v x = g ⟨x, hx⟩) :
    barrierNorm G O hpluck
      (fun x ↦ homFixedPointMap G O hdeg2 g u x - homFixedPointMap G O hdeg2 g v x) ≤
      (1 - 1 / barrierMax G O hpluck) * barrierNorm G O hpluck (fun x ↦ u x - v x) := by
  set b : V → ℝ := peelingBarrier G O hpluck
  set B : ℝ := barrierMax G O hpluck
  set μ : ℝ := barrierNorm G O hpluck (fun x ↦ u x - v x)
  have hB_ge : 1 ≤ B := one_le_barrierMax G O hpluck
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge
  have hμ_nonneg : 0 ≤ μ := barrierNorm_nonneg G O hpluck _
  have huvO : ∀ x ∈ O, u x = v x := fun x hx ↦ (huO x hx).trans (hvO x hx).symm
  refine barrierNorm_le_of_abs_le G O hpluck
    (mul_nonneg (sub_nonneg.mpr ((div_le_one hB_pos).mpr hB_ge)) hμ_nonneg) fun x hx ↦ ?_
  have hb_ge1 : 1 ≤ b x := one_le_peelingBarrier_of_notMem G O hpluck hx
  have hb_leB : b x ≤ B := peelingBarrier_le_barrierMax G O hpluck hx
  have hb_pos : 0 < b x := lt_of_lt_of_le zero_lt_one hb_ge1
  rw [homFixedPointMap_of_notMem _ _ _ _ _ hx, homFixedPointMap_of_notMem _ _ _ _ _ hx]
  have hH1 := orderStatAvg_sub_abs_le_barrierNorm G O hpluck huvO le_rfl hx (hdeg2 x hx)
  have hfrac : (b x - 1) / b x ≤ 1 - 1 / B := by
    rw [sub_div, div_self hb_pos.ne']
    exact sub_le_sub_left (div_le_div_of_nonneg_left zero_le_one hb_pos hb_leB) 1
  have hmul : b x - 1 ≤ (1 - 1 / B) * b x := (div_le_iff₀ hb_pos).mp hfrac
  calc
    |orderStatAvg G 1 le_rfl x (hdeg2 x hx) u - orderStatAvg G 1 le_rfl x (hdeg2 x hx) v|
        ≤ μ * (b x - 1) := hH1
    _ ≤ μ * ((1 - 1 / B) * b x) := mul_le_mul_of_nonneg_left hmul hμ_nonneg
    _ = (1 - 1 / B) * μ * b x := by ring

/-- One-step contraction of the damped homogeneous scheme $S_{\omega, 0}$ (`Theorem 6.6`):
for $0 < \omega \le 1$,
$$\|S_{\omega, 0}[u] - S_{\omega, 0}[v]\|_b \le \left(1 - \frac{\omega}{B}\right) \|u - v\|_b.$$ -/
theorem homSchemeStep_contraction [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hdeg2 : ∀ x ∉ O, 2 ≤ (G.neighborFinset x).card) (g : O → ℝ)
    (hpluck : PluckingCondition G O)
    {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    {u v : V → ℝ} (huO : ∀ x (hx : x ∈ O), u x = g ⟨x, hx⟩)
    (hvO : ∀ x (hx : x ∈ O), v x = g ⟨x, hx⟩) :
    barrierNorm G O hpluck
      (fun x ↦ homSchemeStep G O hdeg2 g ω u x - homSchemeStep G O hdeg2 g ω v x) ≤
      (1 - ω / barrierMax G O hpluck) * barrierNorm G O hpluck (fun x ↦ u x - v x) := by
  set B : ℝ := barrierMax G O hpluck
  set μ : ℝ := barrierNorm G O hpluck (fun x ↦ u x - v x)
  have hT := homFixedPointMap_contraction G O hdeg2 g hpluck huO hvO
  have hdecomp : (fun x ↦ homSchemeStep G O hdeg2 g ω u x - homSchemeStep G O hdeg2 g ω v x) =
      fun x ↦ (1 - ω) * (u x - v x) +
        ω * (homFixedPointMap G O hdeg2 g u x - homFixedPointMap G O hdeg2 g v x) := by
    ext x
    unfold homSchemeStep
    by_cases hx : x ∈ O
    · simp only [hx, ↓reduceDIte, huO x hx, hvO x hx, homFixedPointMap_of_mem _ _ _ _ _ hx]
      ring
    · simp only [hx, ↓reduceDIte]
      ring
  rw [hdecomp]
  have htri := barrierNorm_add_le G O hpluck
    (fun x ↦ (1 - ω) * (u x - v x))
    (fun x ↦ ω * (homFixedPointMap G O hdeg2 g u x - homFixedPointMap G O hdeg2 g v x))
  rw [barrierNorm_smul, barrierNorm_smul, abs_of_nonneg (sub_nonneg.mpr hω1),
    abs_of_nonneg hω0] at htri
  have hμ_nonneg : 0 ≤ μ := barrierNorm_nonneg G O hpluck _
  have hcalc : (1 - ω) * μ + ω * ((1 - 1 / B) * μ) = (1 - ω / B) * μ := by ring
  nlinarith

theorem homSchemeIter_of_mem (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hdeg2 : ∀ x ∉ O, 2 ≤ (G.neighborFinset x).card) (g : O → ℝ)
    (ω : ℝ) (u₀ : V → ℝ) (hu₀O : ∀ x (hx : x ∈ O), u₀ x = g ⟨x, hx⟩)
    (m : ℕ) {x : V} (hx : x ∈ O) :
    homSchemeIter G O hdeg2 g ω u₀ m x = g ⟨x, hx⟩ := by
  induction m with
  | zero => exact hu₀O x hx
  | succ m _ =>
    rw [homSchemeIter, Function.iterate_succ_apply']
    unfold homSchemeStep
    simp only [hx, ↓reduceDIte]

private lemma existsUnique_hom_solution_of_pluckingCondition [Finite V] [DecidableEq V]
    (G : SimpleGraph V) [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hdeg2 : ∀ x ∉ O, 2 ≤ (G.neighborFinset x).card) (g : O → ℝ)
    (hpluck : PluckingCondition G O) (u₀ : V → ℝ) (hu₀O : ∀ x (hx : x ∈ O), u₀ x = g ⟨x, hx⟩) :
    ∃! uStar : V → ℝ,
      (∀ x (hx : x ∉ O), uStar x = orderStatAvg G 1 le_rfl x (hdeg2 x hx) uStar) ∧
      (∀ x (hx : x ∈ O), uStar x = g ⟨x, hx⟩) := by
  let _ := Fintype.ofFinite V
  by_cases hU : (unlabeledFinset O).Nonempty
  · have hO_ne : O.Nonempty := by
      obtain ⟨x₀, hx₀_mem, hx₀_le⟩ := hpluck (unlabeledFinset O) hU fun x hx ↦
        mem_unlabeledFinset.mp hx
      have hx₀_O : x₀ ∉ O := mem_unlabeledFinset.mp hx₀_mem
      have hcard2 := hdeg2 x₀ hx₀_O
      by_contra hO_empty
      rw [Set.not_nonempty_iff_eq_empty] at hO_empty
      have hsub : G.neighborFinset x₀ ⊆ unlabeledFinset O := fun y _ ↦
        mem_unlabeledFinset.mpr (by simp [hO_empty])
      have hinter : G.neighborFinset x₀ ∩ unlabeledFinset O = G.neighborFinset x₀ :=
        Finset.inter_eq_left.mpr hsub
      rw [hinter] at hx₀_le
      omega
    obtain ⟨hint, hbdry, huniq⟩ :=
      homo_perron_existence_uniqueness G O hpluck hdeg2 g hO_ne
    exact ⟨perronSup (subsolutionsHom G O hdeg2 g), ⟨hint, hbdry⟩,
      fun v ⟨hv1, hv2⟩ ↦ huniq v hv1 hv2⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hU
    have hallO : ∀ x : V, x ∈ O := by
      intro x
      by_contra hx
      have hmem : x ∈ unlabeledFinset O := mem_unlabeledFinset.mpr hx
      rw [hU] at hmem
      exact Finset.notMem_empty x hmem
    refine ⟨u₀, ⟨fun x hx ↦ absurd (hallO x) hx, hu₀O⟩, ?_⟩
    rintro v ⟨_, hv_bdry⟩
    ext x
    exact (hv_bdry x (hallO x)).trans (hu₀O x (hallO x)).symm

/-- Theorem 6.6: on a finite 1-degenerate graph, for every
$0 < \omega \le 1$ and every initial datum $u^0$ satisfying $u^0 = g$ on $\mathcal{O}$, the
homogeneous iteration `\eqref{eq:num-hom-scheme}` converges to the unique solution $u^*$ of
`\eqref{eq:H-M-A}` with geometric rate
$$\|u^m - u^*\|_b \le \left(1 - \frac{\omega}{B}\right)^m \|u^0 - u^*\|_b.$$ -/
theorem homSchemeIter_converges [Finite V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hdeg2 : ∀ x ∉ O, 2 ≤ (G.neighborFinset x).card) (g : O → ℝ)
    (hpluck : PluckingCondition G O)
    {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≤ 1)
    (u₀ : V → ℝ) (hu₀O : ∀ x (hx : x ∈ O), u₀ x = g ⟨x, hx⟩) :
    ∃! uStar : V → ℝ,
      (∀ x (hx : x ∉ O), uStar x = orderStatAvg G 1 le_rfl x (hdeg2 x hx) uStar) ∧
      (∀ x (hx : x ∈ O), uStar x = g ⟨x, hx⟩) ∧
      (∀ m : ℕ,
        let _ := Fintype.ofFinite V
        barrierNorm G O hpluck (fun x ↦ homSchemeIter G O hdeg2 g ω u₀ m x - uStar x) ≤
          (1 - ω / barrierMax G O hpluck) ^ m *
            barrierNorm G O hpluck (fun x ↦ u₀ x - uStar x)) ∧
      (∀ x : V,
        Filter.Tendsto (fun m ↦ homSchemeIter G O hdeg2 g ω u₀ m x)
          Filter.atTop (nhds (uStar x))) := by
  let _ := Fintype.ofFinite V
  obtain ⟨uStar, ⟨hint, hbdry⟩, huStar_uniq⟩ :=
    existsUnique_hom_solution_of_pluckingCondition G O hdeg2 g hpluck u₀ hu₀O
  have huStar_step : homSchemeStep G O hdeg2 g ω uStar = uStar := by
    ext x
    unfold homSchemeStep
    by_cases hx : x ∈ O
    · simp only [hx, ↓reduceDIte, hbdry x hx]
    · simp only [hx, ↓reduceDIte, homFixedPointMap_of_notMem _ _ _ _ _ hx, ← hint x hx]
      ring
  set B : ℝ := barrierMax G O hpluck
  have hB_ge : 1 ≤ B := one_le_barrierMax G O hpluck
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge
  set q : ℝ := 1 - ω / B
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]
    have hdiv : ω / B ≤ 1 := (div_le_one hB_pos).mpr (hω1.trans hB_ge)
    linarith
  have hq_lt_one : q < 1 := by
    dsimp [q]
    have hdiv : 0 < ω / B := div_pos hω0 hB_pos
    linarith
  have hrate : ∀ m : ℕ,
      barrierNorm G O hpluck (fun x ↦ homSchemeIter G O hdeg2 g ω u₀ m x - uStar x) ≤
        q ^ m * barrierNorm G O hpluck (fun x ↦ u₀ x - uStar x) := by
    intro m
    induction m with
    | zero => simp [homSchemeIter]
    | succ m ih =>
      have hstep_eq :
          (fun x ↦ homSchemeIter G O hdeg2 g ω u₀ (m + 1) x - uStar x) =
          fun x ↦ homSchemeStep G O hdeg2 g ω (homSchemeIter G O hdeg2 g ω u₀ m) x -
            homSchemeStep G O hdeg2 g ω uStar x := by
        ext x
        rw [homSchemeIter, Function.iterate_succ_apply', huStar_step]
        rfl
      rw [hstep_eq]
      have hcon := homSchemeStep_contraction G O hdeg2 g hpluck hω0.le hω1
        (fun x hx ↦ homSchemeIter_of_mem G O hdeg2 g ω u₀ hu₀O m hx) hbdry
      calc
        barrierNorm G O hpluck
            (fun x ↦ homSchemeStep G O hdeg2 g ω (homSchemeIter G O hdeg2 g ω u₀ m) x -
              homSchemeStep G O hdeg2 g ω uStar x)
            ≤ q * barrierNorm G O hpluck
                (fun x ↦ homSchemeIter G O hdeg2 g ω u₀ m x - uStar x) := hcon
        _ ≤ q * (q ^ m * barrierNorm G O hpluck (fun x ↦ u₀ x - uStar x)) :=
              mul_le_mul_of_nonneg_left ih hq_nonneg
        _ = q ^ (m + 1) * barrierNorm G O hpluck (fun x ↦ u₀ x - uStar x) := by
              rw [pow_succ']
              ring
  have htendsto : ∀ x : V,
      Filter.Tendsto (fun m ↦ homSchemeIter G O hdeg2 g ω u₀ m x)
        Filter.atTop (nhds (uStar x)) := by
    intro x
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [Real.norm_eq_abs]
    set C : ℝ := barrierNorm G O hpluck (fun y ↦ u₀ y - uStar y) * peelingBarrier G O hpluck x
    have h_upper : ∀ m : ℕ,
        |homSchemeIter G O hdeg2 g ω u₀ m x - uStar x| ≤ C * q ^ m := by
      intro m
      have hwO : ∀ y ∈ O,
          homSchemeIter G O hdeg2 g ω u₀ m y - uStar y = 0 := fun y hy ↦ by
        rw [homSchemeIter_of_mem G O hdeg2 g ω u₀ hu₀O m hy, hbdry y hy, sub_self]
      have habs := abs_le_barrierNorm_mul_peelingBarrier G O hpluck hwO x
      have hb_nonneg : 0 ≤ peelingBarrier G O hpluck x := by
        by_cases hx : x ∈ O
        · simp [peelingBarrier_eq_zero_of_mem G O hpluck hx]
        · linarith [one_le_peelingBarrier_of_notMem G O hpluck hx]
      calc
        |homSchemeIter G O hdeg2 g ω u₀ m x - uStar x|
            ≤ barrierNorm G O hpluck
                (fun y ↦ homSchemeIter G O hdeg2 g ω u₀ m y - uStar y) *
              peelingBarrier G O hpluck x := habs
        _ ≤ (q ^ m * barrierNorm G O hpluck (fun y ↦ u₀ y - uStar y)) *
              peelingBarrier G O hpluck x :=
            mul_le_mul_of_nonneg_right (hrate m) hb_nonneg
        _ = C * q ^ m := by dsimp [C]; ring
    have h_lim : Filter.Tendsto (fun m : ℕ ↦ C * q ^ m) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).const_mul C
    exact squeeze_zero (fun _ ↦ abs_nonneg _) h_upper h_lim
  refine ⟨uStar, ⟨hint, hbdry, hrate, htendsto⟩, ?_⟩
  rintro v ⟨hv_int, hv_bdry, _, _⟩
  exact huStar_uniq v ⟨hv_int, hv_bdry⟩

end BarrierNormAndContraction

section NonVacuityWitness

/-- Concrete 6-vertex woven path tree (`Oᶜ = {0, 1, 2}` with edges `0—1—2`, boundary
`O = {3, 4, 5}`, and uniform interior degree `4 = 2 * 2`) witnessing joint non-vacuity of the
main existence, uniqueness, and numerical convergence theorems for $d = 2$. -/
def wovenPathWitnessGraph : SimpleGraph (Fin 6) where
  Adj i j :=
    (i.1 < 3 ∧ j.1 < 3 ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) ∨
    (i.1 < 3 ∧ 3 ≤ j.1 ∧ ¬(i.1 = 1 ∧ j.1 = 5)) ∨
    (j.1 < 3 ∧ 3 ≤ i.1 ∧ ¬(j.1 = 1 ∧ i.1 = 5))
  symm := ⟨fun i j h ↦ by
    rcases h with ⟨hi, hj, hadj⟩ | ⟨hi, hj, hne⟩ | ⟨hj, hi, hne⟩
    · exact Or.inl ⟨hj, hi, hadj.symm⟩
    · exact Or.inr (Or.inr ⟨hi, hj, hne⟩)
    · exact Or.inr (Or.inl ⟨hj, hi, hne⟩)⟩
  loopless := ⟨fun i h ↦ by
    rcases h with ⟨_, _, hadj⟩ | ⟨hi, hj, _⟩ | ⟨hj, hi, _⟩ <;> omega⟩

instance : DecidableRel wovenPathWitnessGraph.Adj := fun i j ↦
  decidable_of_iff
    ((i.1 < 3 ∧ j.1 < 3 ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) ∨
     (i.1 < 3 ∧ 3 ≤ j.1 ∧ ¬(i.1 = 1 ∧ j.1 = 5)) ∨
     (j.1 < 3 ∧ 3 ≤ i.1 ∧ ¬(j.1 = 1 ∧ i.1 = 5))) Iff.rfl

/-- The 6-vertex woven path tree satisfies `PluckingCondition`, uniform interior degree
`2 * 2`, and admits a unique strictly graph-convex Monge–Ampère solution to which the
inhomogeneous scheme (`\eqref{eq:num-inhom-scheme}`) converges geometrically. -/
theorem wovenPathWitness_joint_nonvacuity :
    let O : Set (Fin 6) := {x | 3 ≤ x.1}
    PluckingCondition wovenPathWitnessGraph O ∧
    ∃ (hdeg : ∀ x ∉ O, (wovenPathWitnessGraph.neighborFinset x).card = 2 * 2),
      ∃! uStar : Fin 6 → ℝ,
        IsStrictlyGraphConvexOn wovenPathWitnessGraph Oᶜ uStar ∧
        (∀ x (hx : x ∉ O),
          graphMongeAmpere wovenPathWitnessGraph 2 x (hdeg x hx) uStar = 1) ∧
        (∀ x ∈ O, uStar x = 0) ∧
        (∀ x : Fin 6,
          Filter.Tendsto
            (fun m ↦ inhomSchemeIter wovenPathWitnessGraph O (by omega) hdeg
              (fun _ ↦ 1) (fun _ _ ↦ zero_lt_one) (fun _ ↦ 0) 1 (fun _ ↦ 0) m x)
            Filter.atTop (nhds (uStar x))) := by
  intro O
  have hpluck : PluckingCondition wovenPathWitnessGraph O := by
    intro S hSne hSO
    refine ⟨S.min' hSne, Finset.min'_mem S hSne, ?_⟩
    set x₀ := S.min' hSne
    have hx₀_lt3 : x₀.1 < 3 := by
      have := hSO x₀ (Finset.min'_mem S hSne)
      dsimp [O] at this
      omega
    have hsub : wovenPathWitnessGraph.neighborFinset x₀ ∩ S ⊆
        Finset.univ.filter (fun y : Fin 6 ↦ y.1 = x₀.1 + 1) := by
      intro y hy
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
      have hy_ge : x₀ ≤ y := Finset.min'_le S y hy.2
      have hy_lt3 : y.1 < 3 := by
        have := hSO y hy.2
        dsimp [O] at this
        omega
      have hadj0 : wovenPathWitnessGraph.Adj x₀ y := hy.1
      rcases hadj0 with ⟨_, _, hstep⟩ | ⟨_, hj3, _⟩ | ⟨_, hi3, _⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have : x₀.1 ≤ y.1 := hy_ge
        omega
      · omega
      · omega
    have hcard_le : (wovenPathWitnessGraph.neighborFinset x₀ ∩ S).card ≤
        (Finset.univ.filter (fun y : Fin 6 ↦ y.1 = x₀.1 + 1)).card :=
      Finset.card_le_card hsub
    have hfilter_le1 : ∀ z : Fin 6,
        (Finset.univ.filter (fun y : Fin 6 ↦ y.1 = z.1 + 1)).card ≤ 1 := by
      intro z
      fin_cases z <;> decide
    exact hcard_le.trans (hfilter_le1 x₀)
  have hdeg : ∀ x ∉ O, (wovenPathWitnessGraph.neighborFinset x).card = 2 * 2 := by
    intro x hx
    dsimp [O] at hx
    have hfilter : ∀ z : Fin 6, (wovenPathWitnessGraph.neighborFinset z).card =
        (Finset.univ.filter (fun y : Fin 6 ↦ wovenPathWitnessGraph.Adj z y)).card := by
      intro z
      congr 1
      ext y
      simp
    rw [hfilter]
    fin_cases x <;> simp at hx <;> decide
  refine ⟨hpluck, hdeg, ?_⟩
  obtain ⟨uStar, ⟨hconv, hma, hbdry, _, htendsto⟩, _⟩ :=
    inhomSchemeIter_converges wovenPathWitnessGraph O (by omega) hdeg
      (fun _ ↦ 1) (fun _ _ ↦ zero_lt_one) (fun _ ↦ 0) hpluck
      zero_lt_one le_rfl (fun _ ↦ 0) (fun _ _ ↦ rfl)
  refine ⟨uStar, ⟨hconv, hma, hbdry, htendsto⟩, ?_⟩
  rintro v ⟨hv1, hv2, hv3, _⟩
  exact unique_strictlyGraphConvex_mongeAmpere_solution wovenPathWitnessGraph O (by omega) hdeg
    (fun _ ↦ 1) (fun _ _ ↦ zero_lt_one) (fun _ ↦ 0) hv1 hv2 hv3 hconv hma hbdry

end NonVacuityWitness

end Papers.arxiv_2608_22580
