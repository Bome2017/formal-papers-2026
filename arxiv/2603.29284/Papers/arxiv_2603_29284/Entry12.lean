module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shruthi C. Bhat, B. R. Srivatsa Kumar, "On
   new identities connecting Ramanujan-Göllnitz-Gordon continued fraction and Ramanujan's
   continued fraction of order four", arXiv:2603.29284, https://arxiv.org/abs/2603.29284.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.QGauss
public import Mathlib.Algebra.ContinuedFractions.Basic

import PaperLib.Analysis.QCalculus.Summation
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.Tannery
/-!
# Ramanujan's Notebook Entry 12: General Three-Parameter Continued Fraction

Formalization of Entry 12 `\eqref{gcf}` of Ramanujan's Second Notebook (Ch. 16;
`arXiv:2603.29284v2`, Sec. 1) under standard Lean axioms:
$$\frac{(k^2 q^3; q^4)_\infty (l^2 q^3; q^4)_\infty}{(k^2 q; q^4)_\infty (l^2 q; q^4)_\infty}
= \cfrac{1}{1 - kl + \cfrac{(k - lq)(l - kq)}{(1 - kl)(q^2 + 1)
  + \cfrac{(k - lq^3)(l - kq^3)}{(1 - kl)(q^4 + 1) + \cdots}}}.$$

## Main declarations & source correspondence (`arXiv:2603.29284v2`, Sec. 1, `\eqref{gcf}`)

* `entry12GCF`, `entry12GCF_def`, `entry12GCF_symm`, `entry12GCF_nums_recurrence`,
  `entry12GCF_dens_recurrence`: generalized continued-fraction carrier and continuant recurrences.
* `tendsto_entry12GCF_nums`, `tendsto_entry12GCF_dens`, `tendsto_entry12GCF`: convergence for
  $\lVert k l \rVert < 1$ and $\lVert q \rVert < 1$ away from poles
  $(k^2 q; q^4)_\infty (l^2 q; q^4)_\infty = 0$ (omitted in `\eqref{gcf}`; see
  `Papers.arxiv_2603_29284.Entry12Terminating` for formal counterexamples and terminating
  specializations lifted from `entry12GCF_terminating_of_norm_lt_half`).
-/

public section

namespace Papers.arxiv_2603_29284

open Filter Metric TauCeti QCalculus GenContFract
open scoped Topology
section Definition
private noncomputable def e12A (k l q : ℂ) (i : ℕ) : ℂ :=
  (k - l * q ^ (2 * i + 1)) * (l - k * q ^ (2 * i + 1))
private noncomputable def e12B (k l q : ℂ) (i : ℕ) : ℂ := (1 - k * l) * (q ^ (2 * i + 2) + 1)
/-- Ramanujan's Entry 12 generalized continued fraction:
`0 + 1 / ((1 - k l) + (k - l q)(l - k q) / ((1 - k l)(q^2 + 1) + ...))`. -/
noncomputable def entry12GCF (k l q : ℂ) : GenContFract ℂ where
  h := 0
  s := Stream'.Seq.nats.map fun n ↦ match n with
    | 0 => ⟨1, 1 - k * l⟩
    | i + 1 => ⟨(k - l * q ^ (2 * i + 1)) * (l - k * q ^ (2 * i + 1)),
        (1 - k * l) * (q ^ (2 * i + 2) + 1)⟩
/-- Defining formula for `entry12GCF`. -/
theorem entry12GCF_def (k l q : ℂ) :
    entry12GCF k l q = { h := 0, s := Stream'.Seq.nats.map fun n ↦ match n with
      | 0 => ⟨1, 1 - k * l⟩
      | i + 1 => ⟨(k - l * q ^ (2 * i + 1)) * (l - k * q ^ (2 * i + 1)),
          (1 - k * l) * (q ^ (2 * i + 2) + 1)⟩ } := by rfl
/-- The head term of `entry12GCF k l q` is `0`. -/
@[simp, grind =] theorem entry12GCF_h (k l q : ℂ) : (entry12GCF k l q).h = 0 := by rfl
/-- The initial partial numerator-denominator pair of `entry12GCF k l q`. -/
theorem entry12GCF_s_get?_zero (k l q : ℂ) :
    (entry12GCF k l q).s.get? 0 = some ⟨1, 1 - k * l⟩ := by rfl
/-- The `(i + 1)`-st partial numerator-denominator pair of `entry12GCF k l q`. -/
theorem entry12GCF_s_get?_succ (k l q : ℂ) (i : ℕ) : (entry12GCF k l q).s.get? (i + 1) =
    some ⟨(k - l * q ^ (2 * i + 1)) * (l - k * q ^ (2 * i + 1)),
      (1 - k * l) * (q ^ (2 * i + 2) + 1)⟩ := by rfl
/-- Symmetry of `entry12GCF` under swapping `k` and `l`. -/
theorem entry12GCF_symm (k l q : ℂ) : entry12GCF k l q = entry12GCF l k q := by
  ext n; · rfl
  · cases n <;> simp [entry12GCF_s_get?_zero, entry12GCF_s_get?_succ, mul_comm k l,
      mul_comm (k - _)]
/-- Zeroth numerator continuant of `entry12GCF k l q`. -/
@[grind =] theorem entry12GCF_nums_zero (k l q : ℂ) : (entry12GCF k l q).nums 0 = 0 := by rfl
/-- First numerator continuant of `entry12GCF k l q`. -/
@[simp, grind =] theorem entry12GCF_nums_one (k l q : ℂ) : (entry12GCF k l q).nums 1 = 1 := by
  rw [first_num_eq (entry12GCF_s_get?_zero k l q)]; simp
/-- Zeroth denominator continuant of `entry12GCF k l q`. -/
@[simp, grind =] theorem entry12GCF_dens_zero (k l q : ℂ) : (entry12GCF k l q).dens 0 = 1 := by rfl
/-- First denominator continuant of `entry12GCF k l q`. -/
@[simp, grind =] theorem entry12GCF_dens_one (k l q : ℂ) :
    (entry12GCF k l q).dens 1 = 1 - k * l := by exact first_den_eq (entry12GCF_s_get?_zero k l q)
/-- First convergent of `entry12GCF k l q`. -/
@[simp, grind =] theorem entry12GCF_convs_one (k l q : ℂ) :
    (entry12GCF k l q).convs 1 = (1 - k * l)⁻¹ := by
  rw [conv_eq_num_div_den, entry12GCF_nums_one, entry12GCF_dens_one, one_div]
/-- Second-order recurrence for the numerator continuants of `entry12GCF k l q`. -/
theorem entry12GCF_nums_recurrence (k l q : ℂ) (n : ℕ) : (entry12GCF k l q).nums (n + 2) =
    (1 - k * l) * (q ^ (2 * n + 2) + 1) * (entry12GCF k l q).nums (n + 1) +
      (k - l * q ^ (2 * n + 1)) * (l - k * q ^ (2 * n + 1)) * (entry12GCF k l q).nums n := by
  exact nums_recurrence (entry12GCF_s_get?_succ k l q n) rfl rfl
/-- Second-order recurrence for the denominator continuants of `entry12GCF k l q`. -/
theorem entry12GCF_dens_recurrence (k l q : ℂ) (n : ℕ) : (entry12GCF k l q).dens (n + 2) =
    (1 - k * l) * (q ^ (2 * n + 2) + 1) * (entry12GCF k l q).dens (n + 1) +
      (k - l * q ^ (2 * n + 1)) * (l - k * q ^ (2 * n + 1)) * (entry12GCF k l q).dens n := by
  exact dens_recurrence (entry12GCF_s_get?_succ k l q n) rfl rfl
private lemma differentiable_entry12Rec {k l q : ℂ → ℂ} {X : ℕ → ℂ → ℂ}
    (hk : Differentiable ℂ k) (hl : Differentiable ℂ l) (hq : Differentiable ℂ q)
    (h0 : Differentiable ℂ (X 0)) (h1 : Differentiable ℂ (X 1))
    (hrec : ∀ n z, X (n + 2) z = e12B (k z) (l z) (q z) n * X (n + 1) z +
      e12A (k z) (l z) (q z) n * X n z) : ∀ n : ℕ, Differentiable ℂ (X n) := fun n ↦ by
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more n ih0 ih1 =>
    rw [show X (n + 2) = fun z ↦ e12B (k z) (l z) (q z) n * X (n + 1) z +
        e12A (k z) (l z) (q z) n * X n z from funext (hrec n)]
    exact ((by dsimp only [e12B]; fun_prop : Differentiable ℂ _).mul ih1).add
      ((by dsimp only [e12A]; fun_prop : Differentiable ℂ _).mul ih0)
end Definition
/-! ### Step A: Poincaré--Perron locally uniform convergence on `Metric.ball 0 1` -/
section PoincarePerron
private noncomputable def ppV (k l : ℂ) (X : ℕ → ℂ → ℂ) (n : ℕ) (q : ℂ) : ℂ :=
  X (n + 1) q + k * l * X n q
private noncomputable def ppU (X : ℕ → ℂ → ℂ) (n : ℕ) (q : ℂ) : ℂ := X (n + 1) q - X n q
private noncomputable def ppErr (k l : ℂ) (X : ℕ → ℂ → ℂ) (n : ℕ) (q : ℂ) : ℂ :=
  (e12B k l q n - (1 - k * l)) * X (n + 1) q + (e12A k l q n - k * l) * X n q
private noncomputable def ppVInf (k l : ℂ) (X : ℕ → ℂ → ℂ) (q : ℂ) : ℂ :=
  ppV k l X 0 q + ∑' n : ℕ, (ppV k l X (n + 1) q - ppV k l X n q)
private noncomputable def ppLim (k l : ℂ) (X : ℕ → ℂ → ℂ) (q : ℂ) : ℂ :=
  ppVInf k l X q / (1 + k * l)
private lemma norm_one_add_ge_sub {z : ℂ} : 1 - ‖z‖ ≤ ‖1 + z‖ := by
  have h := norm_le_norm_sub_add (1 : ℂ) (-z)
  rw [norm_one, norm_neg, sub_neg_eq_add] at h; linarith
private lemma one_add_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1 + z ≠ 0 :=
  norm_pos_iff.mp ((sub_pos.mpr hz).trans_le norm_one_add_ge_sub)
private lemma pp_div_bound {k l : ℂ} (hkl : ‖k * l‖ < 1) {z : ℂ} {B : ℝ}
    (hz : ‖(1 + k * l) * z‖ ≤ B) : ‖z‖ ≤ B / (1 - ‖k * l‖) := by
  rw [norm_mul] at hz; exact (le_div_iff₀ (sub_pos.mpr hkl)).mpr
    (((mul_le_mul_of_nonneg_right norm_one_add_ge_sub (norm_nonneg z)).trans hz).trans_eq'
      (mul_comm _ _))
private lemma ppErr_norm_le {k l : ℂ} (hkl : ‖k * l‖ < 1) {X : ℕ → ℂ → ℂ}
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {q : ℂ} (hq : ‖q‖ ≤ r) (n : ℕ) :
    ‖ppErr k l X n q‖ ≤ ((‖k‖ ^ 2 + ‖l‖ ^ 2 + 3) / (1 - ‖k * l‖)) * r ^ (2 * n + 1) *
      (‖ppV k l X n q‖ + ‖ppU X n q‖) := by
  have hXn : ‖X n q‖ ≤ (‖ppV k l X n q‖ + ‖ppU X n q‖) / (1 - ‖k * l‖) := pp_div_bound hkl (by
    rw [show (1 + k * l) * X n q = ppV k l X n q - ppU X n q by dsimp only [ppV, ppU]; ring]
    exact norm_sub_le _ _)
  have hXn1 : ‖X (n + 1) q‖ ≤ (‖ppV k l X n q‖ + ‖ppU X n q‖) / (1 - ‖k * l‖) := pp_div_bound hkl
    (by rw [show (1 + k * l) * X (n + 1) q = ppV k l X n q + k * l * ppU X n q by
          dsimp only [ppV, ppU]; ring]
        exact (norm_add_le _ _).trans (by
          rw [norm_mul]; gcongr; exact mul_le_of_le_one_left (norm_nonneg _) hkl.le))
  have hr21 : r ^ (2 * n + 2) ≤ r ^ (2 * n + 1) := pow_le_pow_of_le_one hr0 hr1 (by omega)
  have hr41 : r ^ (4 * n + 2) ≤ r ^ (2 * n + 1) := pow_le_pow_of_le_one hr0 hr1 (by omega)
  have hdb : ‖e12B k l q n - (1 - k * l)‖ ≤ 2 * r ^ (2 * n + 1) := by
    rw [show e12B k l q n - (1 - k * l) = (1 - k * l) * q ^ (2 * n + 2) by
      dsimp only [e12B]; ring, norm_mul, norm_pow]
    have h1kl : ‖(1 : ℂ) - k * l‖ ≤ 2 :=
      (norm_sub_le (1 : ℂ) (k * l)).trans (by rw [norm_one]; linarith)
    exact (mul_le_mul h1kl (pow_le_pow_left₀ (norm_nonneg _) hq _)
      (by positivity) (by norm_num)).trans (by gcongr)
  have hda : ‖e12A k l q n - k * l‖ ≤ (‖k‖ ^ 2 + ‖l‖ ^ 2 + 1) * r ^ (2 * n + 1) := by
    rw [show e12A k l q n - k * l =
      -(k ^ 2 + l ^ 2) * q ^ (2 * n + 1) + k * l * q ^ (4 * n + 2) by dsimp only [e12A]; ring]
    have : ‖k ^ 2 + l ^ 2‖ ≤ ‖k‖ ^ 2 + ‖l‖ ^ 2 :=
      (norm_add_le _ _).trans (by simp only [norm_pow]; rfl)
    have h1 : ‖-(k ^ 2 + l ^ 2) * q ^ (2 * n + 1)‖ ≤ (‖k‖ ^ 2 + ‖l‖ ^ 2) * r ^ (2 * n + 1) := by
      rw [norm_mul, norm_neg, norm_pow]; gcongr
    have h2 : ‖k * l * q ^ (4 * n + 2)‖ ≤ 1 * r ^ (2 * n + 1) := by
      rw [norm_mul, norm_pow]; exact (mul_le_mul hkl.le (pow_le_pow_left₀ (norm_nonneg _) hq _)
        (by positivity) zero_le_one).trans (by gcongr)
    exact (norm_add_le _ _).trans (by linarith)
  dsimp only [ppErr]; exact ((norm_add_le _ _).trans_eq (by simp only [norm_mul])).trans
    ((add_le_add (mul_le_mul hdb hXn1 (norm_nonneg _) (by positivity))
      (mul_le_mul hda hXn (norm_nonneg _) (by positivity))).trans_eq (by ring))
private lemma pp_uniform_bounds {k l x₀ x₁ : ℂ} (hkl : ‖k * l‖ < 1)
    {X : ℕ → ℂ → ℂ} (hx0 : ∀ q, X 0 q = x₀) (hx1 : ∀ q, X 1 q = x₁)
    (hrec : ∀ n q, X (n + 2) q = e12B k l q n * X (n + 1) q + e12A k l q n * X n q)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ (B K ρ : ℝ), 0 ≤ B ∧ 0 ≤ K ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ q ∈ closedBall (0 : ℂ) r, ∀ n : ℕ, ‖ppV k l X n q‖ + ‖ppU X n q‖ ≤ B ∧
        ‖ppV k l X (n + 1) q - ppV k l X n q‖ ≤
          ((‖k‖ ^ 2 + ‖l‖ ^ 2 + 3) / (1 - ‖k * l‖)) * B * r * (r ^ 2) ^ n ∧
        ‖ppU X n q‖ ≤ K * ρ ^ n := by
  let C₂ : ℝ := (‖k‖ ^ 2 + ‖l‖ ^ 2 + 3) / (1 - ‖k * l‖)
  have hC₂ : 0 ≤ C₂ := div_nonneg (by positivity) (sub_pos.mpr hkl).le
  let M0 : ℝ := ‖x₁ + k * l * x₀‖ + ‖x₁ - x₀‖; have hr2 : r ^ 2 < 1 := by nlinarith
  let B : ℝ := Real.exp (2 * C₂ * r / (1 - r ^ 2)) * M0
  have hB0 : 0 ≤ B := mul_nonneg (Real.exp_pos _).le (by dsimp only [M0]; positivity)
  have hv_step : ∀ n q, ppV k l X (n + 1) q - ppV k l X n q = ppErr k l X n q :=
    fun n q ↦ by dsimp only [ppV, ppErr]; rw [hrec]; ring
  have hu_step : ∀ n q, ppU X (n + 1) q = -(k * l) * ppU X n q + ppErr k l X n q :=
    fun n q ↦ by dsimp only [ppU, ppErr]; rw [hrec]; ring
  have hboundM : ∀ q ∈ closedBall (0 : ℂ) r, ∀ n : ℕ, ‖ppV k l X n q‖ + ‖ppU X n q‖ ≤ B :=
    fun q hq n ↦ by
      rw [mem_closedBall, dist_zero_right] at hq
      have hind : ∀ m : ℕ, ‖ppV k l X m q‖ + ‖ppU X m q‖ ≤
          Real.exp (∑ j ∈ Finset.range m, 2 * C₂ * r ^ (2 * j + 1)) * M0 := fun m ↦ by
        induction m with
        | zero => simp [ppV, ppU, hx0, hx1, M0]
        | succ m ih =>
          have herr := ppErr_norm_le hkl hr0 hr1.le hq (X := X) m
          have hv : ‖ppV k l X (m + 1) q‖ ≤ ‖ppV k l X m q‖ + ‖ppErr k l X m q‖ := by
            rw [show ppV k l X (m + 1) q = ppV k l X m q + ppErr k l X m q by rw [← hv_step]; ring]
            exact norm_add_le _ _
          have hu : ‖ppU X (m + 1) q‖ ≤ ‖ppU X m q‖ + ‖ppErr k l X m q‖ := by
            rw [hu_step]; refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_neg]; gcongr
            exact mul_le_of_le_one_left (norm_nonneg _) hkl.le
          have hstep : ‖ppV k l X (m + 1) q‖ + ‖ppU X (m + 1) q‖ ≤
              Real.exp (2 * C₂ * r ^ (2 * m + 1)) * (‖ppV k l X m q‖ + ‖ppU X m q‖) :=
            (by linarith : ‖ppV k l X (m + 1) q‖ + ‖ppU X (m + 1) q‖ ≤
              (1 + 2 * C₂ * r ^ (2 * m + 1)) * (‖ppV k l X m q‖ + ‖ppU X m q‖)).trans
              (mul_le_mul_of_nonneg_right
                (by linarith [Real.add_one_le_exp (2 * C₂ * r ^ (2 * m + 1))]) (by positivity))
          exact (hstep.trans (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)).trans_eq (by
            rw [Finset.sum_range_succ, add_comm (∑ j ∈ Finset.range m, _), Real.exp_add]; ring)
      have hgeom : ∑ j ∈ Finset.range n, (r ^ 2) ^ j ≤ 1 / (1 - r ^ 2) :=
        ((summable_geometric_of_lt_one (by positivity) hr2).sum_le_tsum (Finset.range n)
          fun _ _ ↦ by positivity).trans_eq
          ((tsum_geometric_of_lt_one (by positivity) hr2).trans (one_div _).symm)
      refine (hind n).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((by
        rw [show ∑ j ∈ Finset.range n, 2 * C₂ * r ^ (2 * j + 1) =
            (2 * C₂ * r) * ∑ j ∈ Finset.range n, (r ^ 2) ^ j by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [← pow_mul, pow_succ']; ring]
        exact (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by ring))))
        (by dsimp only [M0]; positivity))
  let s : ℝ := max ‖k * l‖ r; have hs0 : 0 ≤ s := le_max_of_le_left (norm_nonneg _)
  let ρ : ℝ := (s + 1) / 2; have hρ0 : 0 < ρ := by dsimp only [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith [max_lt hkl hr1]
  have hsρ : s < ρ := by dsimp only [ρ]; linarith [max_lt hkl hr1]
  let K : ℝ := max B (C₂ * B / (ρ - s))
  refine ⟨B, K, ρ, hB0, le_max_of_le_left hB0, hρ0, hρ1, fun q hq n ↦ ?_⟩
  have hq_norm : ‖q‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hq
  refine ⟨hboundM q hq n, ?_, ?_⟩
  · rw [hv_step]; exact ((ppErr_norm_le hkl hr0 hr1.le hq_norm n).trans
      (mul_le_mul_of_nonneg_left (hboundM q hq n) (by positivity))).trans_eq
      (by rw [pow_succ', ← pow_mul]; ring)
  · induction n with
    | zero => exact (le_add_of_nonneg_left (norm_nonneg _)).trans (by
        exact (hboundM q hq 0).trans (by simp [K]))
    | succ m ih =>
      have herr_m : ‖ppErr k l X m q‖ ≤ C₂ * B * r ^ (2 * m + 1) :=
        ((ppErr_norm_le hkl hr0 hr1.le hq_norm m).trans
          (mul_le_mul_of_nonneg_left (hboundM q hq m) (by positivity))).trans_eq (by ring)
      have hr_pow : r ^ (2 * m + 1) ≤ ρ ^ m := (pow_le_pow_of_le_one hr0 hr1.le (by omega)).trans
        ((pow_le_pow_left₀ hr0 (le_max_right _ _) m).trans (pow_le_pow_left₀ hs0 hsρ.le m))
      have hCK : C₂ * B ≤ (ρ - s) * K := by
        dsimp only [K]; rw [mul_comm (ρ - s)]
        exact (div_le_iff₀ (sub_pos.mpr hsρ)).mp (le_max_right _ _)
      rw [hu_step]; refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_neg]
      linarith [mul_le_mul (le_max_left ‖k * l‖ r) ih (norm_nonneg _) hs0,
        herr_m.trans (mul_le_mul_of_nonneg_left hr_pow (mul_nonneg hC₂ hB0)),
        mul_le_mul_of_nonneg_right hCK (pow_nonneg hρ0.le m),
        show K * ρ ^ (m + 1) = (s * K + (ρ - s) * K) * ρ ^ m by rw [pow_succ]; ring]
private lemma pp_tendstoUniformlyOn_closedBall {k l x₀ x₁ : ℂ} (hkl : ‖k * l‖ < 1)
    {X : ℕ → ℂ → ℂ} (hx0 : ∀ q, X 0 q = x₀) (hx1 : ∀ q, X 1 q = x₁)
    (hrec : ∀ n q, X (n + 2) q = e12B k l q n * X (n + 1) q + e12A k l q n * X n q)
    {r : ℝ} (hr1 : r < 1) : TendstoUniformlyOn X (ppLim k l X) atTop (closedBall 0 r) := by
  rcases lt_or_ge r 0 with hr0 | hr0
  · simp [closedBall_eq_empty.mpr hr0, tendstoUniformlyOn_empty]
  obtain ⟨B, K, ρ, _, _, hρ0, hρ1, hbounds⟩ := pp_uniform_bounds hkl hx0 hx1 hrec hr0 hr1
  let C₂ : ℝ := (‖k‖ ^ 2 + ‖l‖ ^ 2 + 3) / (1 - ‖k * l‖); have hr2 : r ^ 2 < 1 := by nlinarith
  have hM_lim : Tendsto (fun N : ℕ ↦ (C₂ * B * r / (1 - r ^ 2) * (r ^ 2) ^ N + K * ρ ^ N) /
      (1 - ‖k * l‖)) atTop (nhds 0) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr2).const_mul _).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul _)).div_const (1 - ‖k * l‖)
  rw [tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [hM_lim.eventually (gt_mem_nhds hε)] with N hN q hq
  rw [dist_comm, dist_eq_norm]
  have hsumm : Summable fun n : ℕ ↦ ppV k l X (n + 1) q - ppV k l X n q :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity) hr2).mul_left
      (C₂ * B * r)) fun n ↦ (hbounds q hq n).2.1
  have hv_norm : ‖ppV k l X N q - ppVInf k l X q‖ ≤ C₂ * B * r / (1 - r ^ 2) * (r ^ 2) ^ N := by
    rw [show ppV k l X N q - ppVInf k l X q =
        -(∑' n : ℕ, (ppV k l X (n + N + 1) q - ppV k l X (n + N) q)) by
      rw [ppVInf, ← hsumm.sum_add_tsum_nat_add N, Finset.sum_range_sub (fun n ↦ ppV k l X n q) N]
      ring, norm_neg]
    exact (tsum_of_norm_bounded ((summable_geometric_of_lt_one (by positivity) hr2).mul_left
      (C₂ * B * r * (r ^ 2) ^ N)).hasSum fun n ↦ ((hbounds q hq (n + N)).2.1).trans_eq
        (by rw [pow_add]; ring)).trans_eq
      (by rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr2]; ring)
  exact (pp_div_bound hkl (by
    rw [show (1 + k * l) * (X N q - ppLim k l X q) = (ppV k l X N q - ppVInf k l X q) - ppU X N q by
      rw [ppLim, mul_sub, mul_div_cancel₀ _ (one_add_ne_zero_of_norm_lt_one hkl)]
      dsimp only [ppV, ppU]; ring]
    exact (norm_sub_le _ _).trans (add_le_add hv_norm (hbounds q hq N).2.2))).trans_lt hN
private lemma pp_tendsto_at {k l x₀ x₁ : ℂ} (hkl : ‖k * l‖ < 1)
    {X : ℕ → ℂ → ℂ} (hx0 : ∀ q, X 0 q = x₀) (hx1 : ∀ q, X 1 q = x₁)
    (hrec : ∀ n q, X (n + 2) q = e12B k l q n * X (n + 1) q + e12A k l q n * X n q)
    {q : ℂ} (hq : ‖q‖ < 1) : Tendsto (fun n ↦ X n q) atTop (nhds (ppLim k l X q)) :=
  (pp_tendstoUniformlyOn_closedBall hkl hx0 hx1 hrec hq).tendsto_at
    (mem_closedBall.mpr (by rw [dist_zero_right]))
private lemma pp_analyticOnNhd {k l x₀ x₁ : ℂ} (hkl : ‖k * l‖ < 1)
    {X : ℕ → ℂ → ℂ} (hx0 : ∀ q, X 0 q = x₀) (hx1 : ∀ q, X 1 q = x₁)
    (hrec : ∀ n q, X (n + 2) q = e12B k l q n * X (n + 1) q + e12A k l q n * X n q)
    (hdiff : ∀ n : ℕ, Differentiable ℂ (X n)) : AnalyticOnNhd ℂ (ppLim k l X) (ball 0 1) := by
  refine DifferentiableOn.analyticOnNhd (fun q₀ hq₀ ↦ ?_) isOpen_ball
  rw [mem_ball, dist_zero_right] at hq₀; let r : ℝ := (‖q₀‖ + 1) / 2
  exact ((((pp_tendstoUniformlyOn_closedBall hkl hx0 hx1 hrec
    (r := r) (by dsimp only [r]; linarith)).mono
    ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n ↦ (hdiff n).differentiableOn) isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds (by rw [mem_ball, dist_zero_right]; dsimp only [r]; linarith)))
    |>.differentiableWithinAt
end PoincarePerron
/-! ### Step B: `q`-hypergeometric auxiliary series and Casoratian -/
section AuxiliarySeries
private noncomputable def e12C (k l q z : ℂ) (n : ℕ) : ℂ :=
  (∏ j ∈ Finset.range n, (k + l * q ^ (2 * j + 1)) * (k * q - l * z * q ^ (2 * j))) /
    qPochhammer (q ^ 2) (q ^ 2) n
private noncomputable def e12S (k l q z : ℂ) : ℂ :=
  ∑' n : ℕ, e12C k l q z n * qPochhammerInf (-z * (q ^ 2) ^ n) (q ^ 2)
private noncomputable def e12G (k l q z : ℂ) : ℂ :=
  qPochhammerInf (k ^ 2 * q) (q ^ 2) * e12S k l q z
private noncomputable def e12GSeq (k l q : ℂ) : ℕ → ℂ
  | 0 => (1 - k * l) * e12G k l q (q ^ 2) + (k - l * q) * (l - k * q) * e12G k l q (q ^ 4)
  | n + 1 => e12G k l q (q ^ (2 * (n + 1)))
private noncomputable def e12P (k l q : ℂ) (m : ℕ) : ℂ :=
  ∏ j ∈ Finset.range m, q * (k ^ 2 - l ^ 2 * q ^ 2 * (q ^ 4) ^ j)
private lemma norm_sq_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 :=
  norm_pow q 2 ▸ pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
private lemma norm_pow4_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 4‖ < 1 :=
  norm_pow q 4 ▸ pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
private lemma norm_mul_pow_lt_one {a q : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (n : ℕ) :
    ‖a * q ^ n‖ < 1 := by
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt ha
private lemma qPochhammer_ne_zero_of_norm_lt_one {a q : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1)
    (n : ℕ) : qPochhammer a q n ≠ 0 := by
  rw [qPochhammer_ne_zero_iff]; intro j _ hj
  exact lt_irrefl 1 (by simpa [hj] using norm_mul_pow_lt_one hq ha j)
private lemma one_sub_pow_succ_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (c : ℕ) : 1 - q ^ (c + 1) ≠ 0 := by
  intro h; have hlt : ‖q ^ (c + 1)‖ < 1 :=
    norm_pow q (c + 1) ▸ pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero c)
  rw [← sub_eq_zero.mp h, norm_one] at hlt; exact lt_irrefl 1 hlt
private lemma tendsto_pow_mul_nat {q : ℂ} (hq : ‖q‖ < 1) (a b : ℕ) (ha : 0 < a := by omega) :
    Tendsto (fun j : ℕ ↦ ‖q‖ ^ (a * j + b)) atTop (nhds 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hq).comp
    (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by nlinarith) fun M ↦ ⟨M, by nlinarith⟩)
private lemma qPochhammerInf_split4 {a q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf a (q ^ 2) = qPochhammerInf a (q ^ 4) * qPochhammerInf (a * q ^ 2) (q ^ 4) := by
  have h := qPochhammerInf_eq_mul_even_odd a (norm_sq_lt_one hq)
  rwa [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h
private lemma e12P_eq_zero_left (l q : ℂ) (m : ℕ) :
    e12P 0 l q m = (-1 : ℂ) ^ m * (q ^ 4) ^ (m.choose 2) * (l ^ 2 * q ^ 3) ^ m := by
  dsimp only [e12P]; induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, show (m + 1).choose 2 = m.choose 2 + m by
      rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right, add_comm], pow_add (q ^ 4),
      pow_succ (-1 : ℂ) m, pow_succ (l ^ 2 * q ^ 3) m]; ring
private lemma e12P_eq_qPochhammer {k l q : ℂ} (hk0 : k ≠ 0) (m : ℕ) :
    e12P k l q m = (k ^ 2 * q) ^ m * qPochhammer (l ^ 2 * q ^ 2 / k ^ 2) (q ^ 4) m := by
  dsimp only [e12P]; induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, qPochhammer_succ, pow_succ (k ^ 2 * q) m]; field_simp [hk0]
private lemma prod_le_prod_range {f g : ℕ → ℝ} (h0 : ∀ i, 0 ≤ f i) (hle : ∀ i, f i ≤ g i) (n : ℕ) :
    ∏ i ∈ Finset.range n, f i ≤ ∏ i ∈ Finset.range n, g i := by
  induction n with | zero => simp | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact mul_le_mul ih (hle n) (h0 n) (Finset.prod_nonneg fun i _ ↦ (h0 i).trans (hle i))
private lemma prod_range_mono_of_one_le {g : ℕ → ℝ} (h1 : ∀ i, 1 ≤ g i) {m n : ℕ}
    (hmn : m ≤ n) : ∏ i ∈ Finset.range m, g i ≤ ∏ i ∈ Finset.range n, g i := by
  induction hmn with | refl => exact le_rfl | step _ ih =>
    rw [Finset.prod_range_succ]
    exact ih.trans (le_mul_of_one_le_right (Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (h1 i))
      (h1 _))
private lemma norm_inv_qPochhammer_sq_le {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖(qPochhammer (q ^ 2) (q ^ 2) n)⁻¹‖ ≤ C := by
  have hq2 := norm_sq_lt_one hq; have hne := qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  refine ⟨2 * Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) / ‖qPochhammerInf (q ^ 2) (q ^ 2)‖,
    by positivity, fun n ↦ ?_⟩
  have hfac := qPochhammerInf_eq_qPochhammer_mul hq2 (q ^ 2) n
  rw [show (qPochhammer (q ^ 2) (q ^ 2) n)⁻¹ = qPochhammerInf (q ^ 2 * (q ^ 2) ^ n) (q ^ 2) /
      qPochhammerInf (q ^ 2) (q ^ 2) by
    rw [hfac]; field_simp [left_ne_zero_of_mul (hfac ▸ hne), right_ne_zero_of_mul (hfac ▸ hne)],
    norm_div]
  have h1 : ‖1 - q ^ 2 * (q ^ 2) ^ n‖ ≤ 2 := (norm_sub_le (1 : ℂ) _).trans
    (by rw [norm_one]; linarith [(norm_mul_pow_lt_one hq2 hq2 n).le])
  have h2 : ‖q ^ 2‖ * ‖q ^ 2 * (q ^ 2) ^ n‖ / (1 - ‖q ^ 2‖) ≤ ‖q ^ 2‖ / (1 - ‖q ^ 2‖) :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _)
      (norm_mul_pow_lt_one hq2 hq2 n).le) (sub_pos.mpr hq2).le
  exact div_le_div_of_nonneg_right ((norm_qPochhammerInf_le hq2 _).trans
    (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) (by norm_num))) (norm_nonneg _)
private lemma summable_norm_e12S_term_of_bound {k l q : ℂ} (hq : ‖q‖ < 1)
    (hk2q : ‖k ^ 2 * q‖ < 1) (R : ℝ) (hR : 0 ≤ R) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ {z : ℂ}, ‖z‖ ≤ R → ∀ n : ℕ,
      ‖e12C k l q z n * qPochhammerInf (-z * (q ^ 2) ^ n) (q ^ 2)‖ ≤ M n := by
  have hq2 := norm_sq_lt_one hq; let r : ℝ := (‖k ^ 2 * q‖ + 1) / 2
  have hr0 : 0 < r := by dsimp only [r]; positivity
  have hr1 : r < 1 := by dsimp only [r]; linarith
  let err : ℕ → ℝ := fun j ↦
    ‖k * l‖ * ‖q‖ ^ (2 * j + 2) + ‖k * l‖ * R * ‖q‖ ^ (2 * j) + ‖l‖ ^ 2 * R * ‖q‖ ^ (4 * j + 1)
  have herr_lim : Tendsto err atTop (nhds 0) := by
    simpa [err] using (((tendsto_pow_mul_nat hq 2 2).const_mul _).add
      ((tendsto_pow_mul_nat hq 2 0).const_mul _)).add ((tendsto_pow_mul_nat hq 4 1).const_mul _)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp
    (herr_lim.eventually (gt_mem_nhds (by dsimp only [r]; linarith : 0 < r - ‖k ^ 2 * q‖)))
  let F : ℂ → ℕ → ℂ := fun z j ↦ (k + l * q ^ (2 * j + 1)) * (k * q - l * z * q ^ (2 * j))
  have hF_le : ∀ {z : ℂ}, ‖z‖ ≤ R → ∀ j : ℕ, ‖F z j‖ ≤ ‖k ^ 2 * q‖ + err j := fun {z} hz j ↦ by
    rw [show F z j = k ^ 2 * q + (k * l * q ^ (2 * j + 2) - k * l * z * q ^ (2 * j) -
        l ^ 2 * z * q ^ (4 * j + 1)) by dsimp only [F]; ring]
    have htri : ‖k * l * q ^ (2 * j + 2) - k * l * z * q ^ (2 * j) -
        l ^ 2 * z * q ^ (4 * j + 1)‖ ≤ err j := by
      have h0 : ‖(k * l * q ^ (2 * j + 2) - k * l * z * q ^ (2 * j)) -
          l ^ 2 * z * q ^ (4 * j + 1)‖ ≤
          ‖k * l * q ^ (2 * j + 2) - k * l * z * q ^ (2 * j)‖ + ‖l ^ 2 * z * q ^ (4 * j + 1)‖ :=
        norm_sub_le _ _
      have h0' := norm_sub_le (k * l * q ^ (2 * j + 2)) (k * l * z * q ^ (2 * j))
      have h1 : ‖k * l * q ^ (2 * j + 2)‖ ≤ ‖k * l‖ * ‖q‖ ^ (2 * j + 2) := by
        rw [norm_mul, norm_pow]
      have h2 : ‖k * l * z * q ^ (2 * j)‖ ≤ ‖k * l‖ * R * ‖q‖ ^ (2 * j) := by
        rw [norm_mul, norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
          (by positivity)
      have h3 : ‖l ^ 2 * z * q ^ (4 * j + 1)‖ ≤ ‖l‖ ^ 2 * R * ‖q‖ ^ (4 * j + 1) := by
        rw [norm_mul, norm_mul, norm_pow, norm_pow]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (sq_nonneg _))
          (by positivity)
      dsimp only [err]; linarith
    exact (norm_add_le _ _).trans (by linarith)
  let C_J : ℝ := ∏ j ∈ Finset.range J, max ((‖k ^ 2 * q‖ + err j) / r) 1
  have hprod_le : ∀ {z : ℂ}, ‖z‖ ≤ R → ∀ n : ℕ, ‖∏ j ∈ Finset.range n, F z j‖ ≤ C_J * r ^ n := by
    intro z hz n; induction n with
    | zero =>
      rw [Finset.prod_range_zero, norm_one, pow_zero, mul_one]
      exact (Finset.prod_range_zero _).symm.trans_le
        (prod_range_mono_of_one_le (fun _ ↦ le_max_right _ _) (Nat.zero_le J))
    | succ n ih =>
      rw [Finset.prod_range_succ, norm_mul]; by_cases hn : J ≤ n
      · have hFn : ‖F z n‖ ≤ r := (hF_le hz n).trans (by linarith [hJ n hn])
        exact (mul_le_mul ih hFn (norm_nonneg _) (by positivity)).trans_eq (by rw [pow_succ]; ring)
      · calc ‖∏ j ∈ Finset.range n, F z j‖ * ‖F z n‖
            = (∏ j ∈ Finset.range (n + 1), (‖F z j‖ / r)) * r ^ (n + 1) := by
              rw [norm_prod, ← Finset.prod_range_succ, Finset.prod_div_distrib, Finset.prod_const,
                Finset.card_range, div_mul_cancel₀ _ (pow_ne_zero _ hr0.ne')]
          _ ≤ C_J * r ^ (n + 1) := mul_le_mul_of_nonneg_right ((prod_le_prod_range
              (fun _ ↦ by positivity) (fun j ↦ ((div_le_div_iff_of_pos_right hr0).mpr
                (hF_le hz j)).trans (le_max_left _ _)) (n + 1)).trans (prod_range_mono_of_one_le
              (fun _ ↦ le_max_right _ _) (Nat.succ_le_of_lt (lt_of_not_ge hn)))) (by positivity)
  obtain ⟨Cq, _, hCq⟩ := norm_inv_qPochhammer_sq_le hq
  let C_inf : ℝ := (1 + R) * Real.exp (‖q ^ 2‖ * R / (1 - ‖q ^ 2‖))
  have hinf_le : ∀ {z : ℂ}, ‖z‖ ≤ R → ∀ n : ℕ,
      ‖qPochhammerInf (-z * (q ^ 2) ^ n) (q ^ 2)‖ ≤ C_inf := fun {z} hz n ↦
    (norm_qPochhammerInf_le hq2 _).trans (mul_le_mul ((norm_sub_le (1 : ℂ) _).trans
      (by rw [norm_one]; linarith [(by rw [norm_mul, norm_neg, norm_pow]; exact
        (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq2.le)).trans hz :
          ‖-z * (q ^ 2) ^ n‖ ≤ R)]))
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by rw [norm_mul, norm_neg, norm_pow]; exact (mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) hq2.le)).trans hz) (norm_nonneg _)) (sub_pos.mpr hq2).le))
      (Real.exp_nonneg _) (by positivity))
  refine ⟨fun n ↦ (C_J * Cq * C_inf) * r ^ n,
    (summable_geometric_of_lt_one hr0.le hr1).mul_left _, fun {z} hz n ↦ ?_⟩
  rw [norm_mul, e12C, div_eq_mul_inv, norm_mul]
  exact ((mul_le_mul (mul_le_mul (hprod_le hz n) (hCq n) (norm_nonneg _) (by positivity))
    (hinf_le hz n) (norm_nonneg _) (by positivity)).trans_eq (by ring))
private lemma summable_e12S_term {k l q : ℂ} (hq : ‖q‖ < 1) (hk2q : ‖k ^ 2 * q‖ < 1) (z : ℂ) :
    Summable fun n : ℕ ↦ e12C k l q z n * qPochhammerInf (-z * (q ^ 2) ^ n) (q ^ 2) := by
  obtain ⟨M, hM, hle⟩ := summable_norm_e12S_term_of_bound hq hk2q ‖z‖ (norm_nonneg z)
  exact (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hle (z := z) le_rfl) hM).of_norm
private lemma prod_shift_step (k l q z : ℂ) (m : ℕ) :
    (∏ j ∈ Finset.range m, (k * q - l * z * q ^ (2 * j + 2))) * (k - l * z * q ^ (2 * m + 1)) =
      (k - l * z * q) * ∏ j ∈ Finset.range m, (k * q - l * (z * q ^ 4) * q ^ (2 * j)) := by
  cases m with | zero => simp | succ r =>
    rw [Finset.prod_range_succ', Finset.prod_range_succ,
      show (∏ j ∈ Finset.range r, (k * q - l * z * q ^ (2 * (j + 1) + 2))) =
        ∏ j ∈ Finset.range r, (k * q - l * (z * q ^ 4) * q ^ (2 * j)) from
        Finset.prod_congr rfl fun j _ ↦ by
          rw [show 2 * (j + 1) + 2 = 4 + 2 * j by omega, pow_add]; ring,
      show k * q - l * z * q ^ (2 * 0 + 2) = q * (k - l * z * q) by ring,
      ← show q * (k - l * z * q ^ (2 * (r + 1) + 1)) = k * q - l * (z * q ^ 4) * q ^ (2 * r) by
        rw [show 2 * (r + 1) + 1 = 3 + 2 * r by omega, pow_add]; ring]; ring
private lemma e12S_funcEq {k l q : ℂ} (hq : ‖q‖ < 1) (hk2q : ‖k ^ 2 * q‖ < 1) (z : ℂ) :
    e12S k l q z = (1 - k * l) * (1 + z) * e12S k l q (z * q ^ 2) +
      (k - l * z * q) * (l - k * z * q) * e12S k l q (z * q ^ 4) := by
  have hq2 := norm_sq_lt_one hq
  let T : ℂ → ℕ → ℂ := fun w n ↦ e12C k l q w n * qPochhammerInf (-w * (q ^ 2) ^ n) (q ^ 2)
  have hs0 := summable_e12S_term (l := l) hq hk2q z
  have hs2 := summable_e12S_term (l := l) hq hk2q (z * q ^ 2)
  have h0 : T z 0 = (1 + z) * T (z * q ^ 2) 0 := by
    simp [T, e12C, qPochhammerInf_eq_mul_shift hq2 (-z), neg_mul, sub_neg_eq_add]
  have hD : e12S k l q z - (1 + z) * e12S k l q (z * q ^ 2) =
      ∑' m : ℕ, (T z (m + 1) - (1 + z) * T (z * q ^ 2) (m + 1)) := by
    change (∑' n : ℕ, T z n) - (1 + z) * (∑' n : ℕ, T (z * q ^ 2) n) = _
    rw [← tsum_mul_left, hs0.tsum_eq_zero_add, (hs2.mul_left (1 + z)).tsum_eq_zero_add,
      show e12C k l q z 0 * qPochhammerInf (-z * (q ^ 2) ^ 0) (q ^ 2) =
        (1 + z) * (e12C k l q (z * q ^ 2) 0 *
          qPochhammerInf (-(z * q ^ 2) * (q ^ 2) ^ 0) (q ^ 2)) from h0,
      add_sub_add_left_eq_sub, ← ((summable_nat_add_iff 1).mpr hs0).tsum_sub
        ((summable_nat_add_iff 1).mpr (hs2.mul_left (1 + z)))]
  have hdiff_m : ∀ m : ℕ, T z (m + 1) - (1 + z) * T (z * q ^ 2) (m + 1) +
      k * l * (1 + z) * T (z * q ^ 2) m = (k - l * z * q) * (l - k * z * q) * T (z * q ^ 4) m := by
    intro m; have h1q := one_sub_pow_succ_ne_zero hq (2 * m + 1)
    have hqp_ne := qPochhammer_ne_zero_of_norm_lt_one hq2 hq2 m
    have hinf_m1 : qPochhammerInf (-z * (q ^ 2) ^ (m + 1)) (q ^ 2) =
        (1 + z * (q ^ 2) ^ (m + 1)) * qPochhammerInf (-z * (q ^ 2) ^ (m + 2)) (q ^ 2) := by
      have hs := qPochhammerInf_eq_mul_shift hq2 (-z * (q ^ 2) ^ (m + 1))
      rw [neg_mul, sub_neg_eq_add, neg_mul, mul_assoc z, ← pow_succ (q ^ 2) (m + 1),
        show m + 1 + 1 = m + 2 by omega, (neg_mul z ((q ^ 2) ^ (m + 2))).symm,
        (neg_mul z ((q ^ 2) ^ (m + 1))).symm] at hs; exact hs
    have hprod_sq_m : (∏ j ∈ Finset.range m,
          (k + l * q ^ (2 * j + 1)) * (k * q - l * (z * q ^ 2) * q ^ (2 * j))) =
        (∏ j ∈ Finset.range m, (k + l * q ^ (2 * j + 1))) *
          ∏ j ∈ Finset.range m, (k * q - l * z * q ^ (2 * j + 2)) := by
      rw [Finset.prod_mul_distrib]; congr 1
      exact Finset.prod_congr rfl fun j _ ↦ by rw [pow_add]; ring
    let A_m := ∏ j ∈ Finset.range m, (k + l * q ^ (2 * j + 1))
    let B_m := ∏ j ∈ Finset.range m, (k * q - l * z * q ^ (2 * j + 2))
    let P_m := qPochhammerInf (-z * (q ^ 2) ^ (m + 2)) (q ^ 2)
    let Q_m := qPochhammer (q ^ 2) (q ^ 2) m
    have hpow2 : (q ^ 2) ^ (m + 1) = q ^ (2 * m + 2) := by rw [← pow_mul]; ring_nf
    dsimp only [T, e12C]
    rw [show (∏ j ∈ Finset.range (m + 1),
          (k + l * q ^ (2 * j + 1)) * (k * q - l * z * q ^ (2 * j))) =
        A_m * (k + l * q ^ (2 * m + 1)) * ((k * q - l * z) * B_m) by
        rw [Finset.prod_mul_distrib, Finset.prod_range_succ, Finset.prod_range_succ']
        simp only [mul_zero, pow_zero, mul_one]; dsimp only [A_m, B_m]
        rw [show (∏ j ∈ Finset.range m, (k * q - l * z * q ^ (2 * (j + 1)))) =
          ∏ j ∈ Finset.range m, (k * q - l * z * q ^ (2 * j + 2)) from
          Finset.prod_congr rfl fun j _ ↦ by ring_nf]; ring,
      show (∏ j ∈ Finset.range (m + 1),
          (k + l * q ^ (2 * j + 1)) * (k * q - l * (z * q ^ 2) * q ^ (2 * j))) =
        A_m * (k + l * q ^ (2 * m + 1)) * (B_m * (k * q - l * z * q ^ (2 * m + 2))) by
        rw [Finset.prod_range_succ, hprod_sq_m,
          show l * (z * q ^ 2) * q ^ (2 * m) = l * z * q ^ (2 * m + 2) by rw [pow_add]; ring]; ring,
      hprod_sq_m, Finset.prod_mul_distrib, qPochhammer_succ,
      show -(z * q ^ 2) * (q ^ 2) ^ m = -z * (q ^ 2) ^ (m + 1) by rw [pow_succ]; ring,
      show -(z * q ^ 2) * (q ^ 2) ^ (m + 1) = -z * (q ^ 2) ^ (m + 2) by rw [pow_succ']; ring,
      show -(z * q ^ 4) * (q ^ 2) ^ m = -z * (q ^ 2) ^ (m + 2) by
        rw [show q ^ 4 = (q ^ 2) ^ 2 by ring, pow_add]; ring,
      hinf_m1, show q ^ 2 * (q ^ 2) ^ m = q ^ (2 * m + 2) by rw [← pow_succ', hpow2], hpow2]
    rw [show A_m * (k + l * q ^ (2 * m + 1)) * ((k * q - l * z) * B_m) /
          (Q_m * (1 - q ^ (2 * m + 2))) * ((1 + z * q ^ (2 * m + 2)) * P_m) -
        (1 + z) * (A_m * (k + l * q ^ (2 * m + 1)) * (B_m * (k * q - l * z * q ^ (2 * m + 2))) /
          (Q_m * (1 - q ^ (2 * m + 2))) * P_m) +
        k * l * (1 + z) * (A_m * B_m / Q_m * ((1 + z * q ^ (2 * m + 2)) * P_m)) =
        A_m * (B_m * (k - l * z * q ^ (2 * m + 1))) * (l - k * z * q) * P_m / Q_m by
      field_simp [hqp_ne, h1q]; ring, prod_shift_step k l q z m]; ring
  linear_combination (by
    rw [hD, show k * l * (1 + z) * e12S k l q (z * q ^ 2) =
        ∑' m : ℕ, k * l * (1 + z) * T (z * q ^ 2) m from tsum_mul_left.symm,
      ← (((summable_nat_add_iff 1).mpr hs0).sub ((summable_nat_add_iff 1).mpr
        (hs2.mul_left (1 + z)))).tsum_add (hs2.mul_left (k * l * (1 + z))),
      tsum_congr hdiff_m, tsum_mul_left]; rfl :
    (e12S k l q z - (1 + z) * e12S k l q (z * q ^ 2)) + k * l * (1 + z) * e12S k l q (z * q ^ 2) =
      (k - l * z * q) * (l - k * z * q) * e12S k l q (z * q ^ 4))
private lemma e12G_funcEq {k l q : ℂ} (hq : ‖q‖ < 1) (hk2q : ‖k ^ 2 * q‖ < 1) (z : ℂ) :
    e12G k l q z = (1 - k * l) * (1 + z) * e12G k l q (z * q ^ 2) +
      (k - l * z * q) * (l - k * z * q) * e12G k l q (z * q ^ 4) := by
  dsimp only [e12G]; rw [e12S_funcEq hq hk2q z]; ring
private lemma e12S_tendsto_zero {k l q : ℂ} (hq : ‖q‖ < 1) (hk2q : ‖k ^ 2 * q‖ < 1) :
    Tendsto (fun n : ℕ ↦ e12S k l q (q ^ (2 * n))) atTop (nhds (e12S k l q 0)) := by
  have hq2 := norm_sq_lt_one hq
  obtain ⟨M, hM_sum, hM_le⟩ := summable_norm_e12S_term_of_bound hq hk2q 1 zero_le_one
  refine tendsto_tsum_of_dominated_convergence hM_sum (fun m ↦ ?_) (Eventually.of_forall
    fun n m ↦ hM_le (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le) m)
  have hqn : Tendsto (fun n : ℕ ↦ q ^ (2 * n)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp
      (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun b ↦ ⟨b, by omega⟩)
  have hprod_lim : Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range m,
        (k + l * q ^ (2 * j + 1)) * (k * q - l * q ^ (2 * n) * q ^ (2 * j))) atTop
      (nhds (∏ j ∈ Finset.range m,
        (k + l * q ^ (2 * j + 1)) * (k * q - l * 0 * q ^ (2 * j)))) := by
    induction m with
    | zero => simp only [Finset.prod_range_zero]; exact tendsto_const_nhds
    | succ m ih => simp only [Finset.prod_range_succ]; exact ih.mul (tendsto_const_nhds.mul
        (tendsto_const_nhds.sub ((tendsto_const_nhds.mul hqn).mul_const _)))
  exact (hprod_lim.div_const _).mul
    (((continuous_qPochhammerInf_left hq2).tendsto _).comp ((hqn.neg).mul_const _))
private lemma e12G_zero {k l q : ℂ} (hq : ‖q‖ < 1) (hk2q : ‖k ^ 2 * q‖ < 1) :
    e12G k l q 0 = qPochhammerInf (-k * l * q ^ 2) (q ^ 2) := by
  have hq2 := norm_sq_lt_one hq; dsimp only [e12G, e12S]; by_cases hk0 : k = 0
  · subst hk0; rw [show (∑' n : ℕ, e12C 0 l q 0 n * qPochhammerInf (-(0 : ℂ) * (q ^ 2) ^ n)
        (q ^ 2)) = 1 by
      rw [tsum_eq_single 0]
      · simp [e12C]
      · intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; simp [e12C]]; simp
  · have hterm : ∀ n : ℕ, e12C k l q 0 n * qPochhammerInf (-(0 : ℂ) * (q ^ 2) ^ n) (q ^ 2) =
        qPochhammer (-l * q / k) (q ^ 2) n / qPochhammer (q ^ 2) (q ^ 2) n * (k ^ 2 * q) ^ n := by
      intro n; simp only [neg_zero, zero_mul, qPochhammerInf_zero_left, mul_one, e12C]
      have hprod : (∏ j ∈ Finset.range n,
            (k + l * q ^ (2 * j + 1)) * (k * q - l * 0 * q ^ (2 * j))) =
          (k ^ 2 * q) ^ n * qPochhammer (-l * q / k) (q ^ 2) n := by
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.prod_range_succ, ih, qPochhammer_succ, pow_succ (k ^ 2 * q) n]
                       field_simp [hk0]; rw [pow_succ', ← pow_mul]; ring
      rw [hprod]; field_simp [qPochhammer_ne_zero_of_norm_lt_one hq2 hq2 n]
    simp_rw [hterm, tsum_qBinomial (-l * q / k) hq2 hk2q]
    rw [show -l * q / k * (k ^ 2 * q) = -k * l * q ^ 2 by field_simp [hk0],
      mul_div_cancel₀ _ (qPochhammerInf_ne_zero_of_norm_lt_one hq2 hk2q)]
private lemma e12GSeq_recurrence {k l q : ℂ} (hq : ‖q‖ < 1) (hk2q : ‖k ^ 2 * q‖ < 1) (n : ℕ) :
    e12GSeq k l q (n + 1) = e12B k l q n * e12GSeq k l q (n + 2) +
      e12A k l q (n + 1) * e12GSeq k l q (n + 3) := by
  dsimp only [e12GSeq]; have h := e12G_funcEq (l := l) hq hk2q (q ^ (2 * (n + 1)))
  rw [show q ^ (2 * (n + 1)) * q ^ 2 = q ^ (2 * (n + 2)) by rw [← pow_add]; ring_nf,
    show q ^ (2 * (n + 1)) * q ^ 4 = q ^ (2 * (n + 3)) by rw [← pow_add]; ring_nf] at h
  rw [h]; dsimp only [e12B, e12A]
  rw [mul_assoc l (q ^ (2 * (n + 1))) q, mul_assoc k (q ^ (2 * (n + 1))) q, ← pow_succ]; ring_nf
private lemma e12GSeq_casoratian {k l q : ℂ} (hq : ‖q‖ < 1) (hk2q : ‖k ^ 2 * q‖ < 1)
    {X : ℕ → ℂ} (hrec : ∀ n, X (n + 2) = e12B k l q n * X (n + 1) + e12A k l q n * X n) :
    ∀ n : ℕ, X (n + 1) * e12GSeq k l q (n + 1) + e12A k l q n * X n * e12GSeq k l q (n + 2) =
      X 1 * e12GSeq k l q 1 + e12A k l q 0 * X 0 * e12GSeq k l q 2 := fun n ↦ by
  induction n with | zero => rfl | succ n ih =>
    rw [hrec, e12GSeq_recurrence hq hk2q n] at *; linear_combination ih
private lemma e12_limit_of_casoratian {k l q x₀ x₁ : ℂ} (hkl : ‖k * l‖ < 1)
    (hq : ‖q‖ < 1) (hk2q : ‖k ^ 2 * q‖ < 1)
    (X : ℕ → ℂ → ℂ) (hx0 : ∀ q', X 0 q' = x₀) (hx1 : ∀ q', X 1 q' = x₁)
    (hrec : ∀ n q', X (n + 2) q' = e12B k l q' n * X (n + 1) q' + e12A k l q' n * X n q') :
    ppLim k l X q = (x₁ * e12GSeq k l q 1 + e12A k l q 0 * x₀ * e12GSeq k l q 2) /
      ((1 + k * l) * qPochhammerInf (-k * l * q ^ 2) (q ^ 2)) := by
  have hX := pp_tendsto_at hkl hx0 hx1 hrec hq
  have hG : Tendsto (e12GSeq k l q) atTop (nhds (qPochhammerInf (-k * l * q ^ 2) (q ^ 2))) := by
    rw [← e12G_zero hq hk2q, ← tendsto_add_atTop_iff_nat 1]
    exact (tendsto_const_nhds.mul (e12S_tendsto_zero hq hk2q)).comp (tendsto_add_atTop_nat 1)
  have h21 : Tendsto (fun n : ℕ ↦ q ^ (2 * n + 1)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp
      (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun b ↦ ⟨b, by omega⟩)
  have hA : Tendsto (fun n : ℕ ↦ e12A k l q n) atTop (nhds (k * l)) := by
    simpa [e12A] using (tendsto_const_nhds.sub (tendsto_const_nhds.mul h21)).mul
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul h21))
  have hCas_lim : Tendsto (fun n : ℕ ↦
      X (n + 1) q * e12GSeq k l q (n + 1) + e12A k l q n * X n q * e12GSeq k l q (n + 2)) atTop
      (nhds (ppLim k l X q * ((1 + k * l) * qPochhammerInf (-k * l * q ^ 2) (q ^ 2)))) :=
    (((((hX.comp (tendsto_add_atTop_nat 1)).mul (hG.comp (tendsto_add_atTop_nat 1))).add
      ((hA.mul hX).mul (hG.comp (tendsto_add_atTop_nat 2))))).congr'
        (Eventually.of_forall fun _ ↦ rfl)).trans_eq (by congr 1; ring)
  have hCas_const : (fun n : ℕ ↦ X (n + 1) q * e12GSeq k l q (n + 1) +
      e12A k l q n * X n q * e12GSeq k l q (n + 2)) =
      fun _ ↦ x₁ * e12GSeq k l q 1 + e12A k l q 0 * x₀ * e12GSeq k l q 2 := funext fun n ↦ by
    simpa only [hx0 q, hx1 q] using e12GSeq_casoratian (l := l) hq hk2q (X := (X · q))
      (fun m ↦ hrec m q) n
  exact eq_div_of_mul_eq (mul_ne_zero (one_add_ne_zero_of_norm_lt_one hkl)
    (qPochhammerInf_ne_zero_of_norm_lt_one (a := -k * l * q ^ 2) (norm_sq_lt_one hq) (by
      rw [show -k * l * q ^ 2 = (-(k * l)) * q ^ 2 by ring]
      exact norm_mul_pow_lt_one hq (by simpa only [norm_neg] using hkl) 2)))
    (tendsto_nhds_unique (hCas_const ▸ tendsto_const_nhds) hCas_lim).symm
private lemma e12G_q_sq_term {k l q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    e12C k l q (q ^ 2) n * qPochhammerInf (-(q ^ 2) * (q ^ 2) ^ n) (q ^ 2) =
      qPochhammerInf (-(q ^ 2)) (q ^ 2) * (e12P k l q n / qPochhammer (q ^ 4) (q ^ 4) n) := by
  have hq2 := norm_sq_lt_one hq
  have hsq := (qPochhammer_sq_sq (q ^ 2) (q ^ 2) n).symm
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hsq
  rw [e12C, qPochhammerInf_eq_qPochhammer_mul hq2 (-(q ^ 2)) n,
    show (∏ j ∈ Finset.range n, (k + l * q ^ (2 * j + 1)) * (k * q - l * q ^ 2 * q ^ (2 * j))) =
      e12P k l q n from Finset.prod_congr rfl fun j _ ↦ by
        rw [show (q ^ 4) ^ j = (q ^ (2 * j)) ^ 2 by rw [← pow_mul, ← pow_mul]; ring_nf]; ring,
    ← hsq]; field_simp [qPochhammer_ne_zero_of_norm_lt_one (a := -(q ^ 2)) hq2
      (by simpa only [norm_neg] using hq2) n]
private lemma e12P_div_summable {k l q : ℂ} (hq : ‖q‖ < 1) (hk2q : ‖k ^ 2 * q‖ < 1) :
    Summable fun m : ℕ ↦ e12P k l q m / qPochhammer (q ^ 4) (q ^ 4) m := by
  have hq4 := norm_pow4_lt_one hq; by_cases hk0 : k = 0
  · subst hk0; simp_rw [e12P_eq_zero_left]
    exact (summable_norm_euler_qPochhammerInf hq4 (l ^ 2 * q ^ 3)).of_norm
  · exact (summable_norm_qBinomial_term (l ^ 2 * q ^ 2 / k ^ 2) hq4 hk2q).of_norm.congr
      fun m ↦ by rw [e12P_eq_qPochhammer hk0 m]; ring
private lemma e12P_div_tsum {k l q : ℂ} (hq : ‖q‖ < 1) (hk2q : ‖k ^ 2 * q‖ < 1) :
    qPochhammerInf (k ^ 2 * q) (q ^ 2) * (∑' m : ℕ, e12P k l q m / qPochhammer (q ^ 4) (q ^ 4) m) =
      qPochhammerInf (k ^ 2 * q ^ 3) (q ^ 4) * qPochhammerInf (l ^ 2 * q ^ 3) (q ^ 4) := by
  have hq4 := norm_pow4_lt_one hq; by_cases hk0 : k = 0
  · subst hk0; simp_rw [e12P_eq_zero_left]; rw [tsum_euler_qPochhammerInf hq4 (l ^ 2 * q ^ 3)]; simp
  · simp_rw [fun n : ℕ ↦ show e12P k l q n / qPochhammer (q ^ 4) (q ^ 4) n =
        qPochhammer (l ^ 2 * q ^ 2 / k ^ 2) (q ^ 4) n / qPochhammer (q ^ 4) (q ^ 4) n *
          (k ^ 2 * q) ^ n by rw [e12P_eq_qPochhammer hk0 n]; ring,
      tsum_qBinomial (l ^ 2 * q ^ 2 / k ^ 2) hq4 hk2q]
    rw [show l ^ 2 * q ^ 2 / k ^ 2 * (k ^ 2 * q) = l ^ 2 * q ^ 3 by field_simp [hk0],
      qPochhammerInf_split4 hq, show k ^ 2 * q * q ^ 2 = k ^ 2 * q ^ 3 by ring]
    field_simp [qPochhammerInf_ne_zero_of_norm_lt_one hq4 hk2q]
private lemma e12G_q_sq {k l q : ℂ} (hq : ‖q‖ < 1) (hk2q : ‖k ^ 2 * q‖ < 1) :
    e12G k l q (q ^ 2) = qPochhammerInf (-(q ^ 2)) (q ^ 2) *
      qPochhammerInf (k ^ 2 * q ^ 3) (q ^ 4) * qPochhammerInf (l ^ 2 * q ^ 3) (q ^ 4) := by
  dsimp only [e12G, e12S]; simp_rw [e12G_q_sq_term hq, tsum_mul_left]
  linear_combination (qPochhammerInf (-(q ^ 2)) (q ^ 2)) * e12P_div_tsum (l := l) hq hk2q
private lemma e12S_one_term_eq {k l q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    e12C k l q 1 (m + 1) * qPochhammerInf (-(1 : ℂ) * (q ^ 2) ^ (m + 1)) (q ^ 2) =
      qPochhammerInf (-(q ^ 2)) (q ^ 2) *
        (e12P k l q m * ((k ^ 2 * q - l ^ 2 * q ^ (2 * m + 1)) - k * l * (1 - q ^ (2 * m + 2))) /
          (qPochhammer (q ^ 4) (q ^ 4) m * (1 - q ^ (2 * m + 2)))) := by
  have hq2 := norm_sq_lt_one hq
  have hne_q2 := qPochhammer_ne_zero_of_norm_lt_one (a := -(q ^ 2)) hq2
    (by simpa only [norm_neg] using hq2) m
  have hinf : qPochhammerInf (-(1 : ℂ) * (q ^ 2) ^ (m + 1)) (q ^ 2) =
      qPochhammerInf (-(q ^ 2)) (q ^ 2) / qPochhammer (-(q ^ 2)) (q ^ 2) m :=
    eq_div_of_mul_eq hne_q2 (by
      have h := qPochhammerInf_eq_qPochhammer_mul hq2 (-(q ^ 2)) m
      rw [show -(q ^ 2) * (q ^ 2) ^ m = -(1 : ℂ) * (q ^ 2) ^ (m + 1) by rw [pow_succ]; ring] at h
      rw [mul_comm]; exact h.symm)
  have hden_split : qPochhammer (q ^ 2) (q ^ 2) (m + 1) * qPochhammer (-(q ^ 2)) (q ^ 2) m =
      qPochhammer (q ^ 4) (q ^ 4) m * (1 - q ^ (2 * m + 2)) := by
    have hsq := (qPochhammer_sq_sq (q ^ 2) (q ^ 2) m).symm
    rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hsq
    rw [qPochhammer_succ, mul_right_comm, hsq,
      show q ^ 2 * (q ^ 2) ^ m = q ^ (2 * m + 2) by rw [← pow_succ', ← pow_mul]; ring_nf]
  have hP' : (∏ j ∈ Finset.range m, (k + l * q ^ (2 * j + 1))) *
      (∏ j ∈ Finset.range m, (k * q - l * q ^ (2 * (j + 1)))) = e12P k l q m := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ ↦ by
      rw [show (q ^ 4) ^ j = (q ^ (2 * j)) ^ 2 by rw [← pow_mul, ← pow_mul]; ring_nf,
        show 2 * (j + 1) = 2 * j + 2 by omega]; ring
  rw [e12C, hinf, Finset.prod_mul_distrib, Finset.prod_range_succ, Finset.prod_range_succ']
  simp only [mul_one, mul_zero, pow_zero]
  rw [show ((∏ j ∈ Finset.range m, (k + l * q ^ (2 * j + 1))) * (k + l * q ^ (2 * m + 1))) *
        ((∏ j ∈ Finset.range m, (k * q - l * q ^ (2 * (j + 1)))) * (k * q - l)) =
      e12P k l q m * ((k ^ 2 * q - l ^ 2 * q ^ (2 * m + 1)) - k * l * (1 - q ^ (2 * m + 2))) by
      rw [← hP']; ring, div_mul_div_comm, hden_split]; ring
private lemma e12GSeq_zero_eq_heine {k l q : ℂ} (hq : ‖q‖ < 1) (hk2q : ‖k ^ 2 * q‖ < 1)
    (hl2q : ‖l ^ 2 * q‖ < 1) (hq0 : q ≠ 0) (hk0 : k ≠ 0) (hl0 : l ≠ 0)
    (hkkll : k ^ 2 * q ^ 2 ≠ l ^ 2) :
    1 + ∑' m : ℕ, e12P k l q m * q ^ (2 * m + 1) * (k ^ 2 * q ^ 2 - l ^ 2) /
        (qPochhammer (q ^ 4) (q ^ 4) m * (1 - q ^ (4 * m + 4))) =
      qPochhammerInf (k ^ 2 * q) (q ^ 4) * qPochhammerInf (l ^ 2 * q) (q ^ 4) /
        qPochhammerInf (k ^ 2 * q) (q ^ 2) := by
  have hq4 := norm_pow4_lt_one hq; have hne_q4 := qPochhammer_self_ne_zero_of_norm_lt_one hq4
  have hq8_lt : ‖q ^ 8‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have h1q4_ne0 : 1 - q ^ 4 ≠ 0 := one_sub_pow_succ_ne_zero hq 3
  have hk2q3 : ‖k ^ 2 * q ^ 3‖ < 1 := by
    rw [show k ^ 2 * q ^ 3 = (k ^ 2 * q) * q ^ 2 by ring]; exact norm_mul_pow_lt_one hq hk2q 2
  have hl2q5 : ‖l ^ 2 * q ^ 5‖ < 1 := by
    rw [show l ^ 2 * q ^ 5 = (l ^ 2 * q) * q ^ 4 by ring]; exact norm_mul_pow_lt_one hq hl2q 4
  have hq4m : ∀ m : ℕ, qPochhammer (q ^ 4) (q ^ 4) m * (1 - q ^ (4 * m + 4)) =
      (1 - q ^ 4) * qPochhammer (q ^ 8) (q ^ 4) m := fun m ↦ by
    rw [show q ^ (4 * m + 4) = q ^ 4 * (q ^ 4) ^ m by rw [← pow_succ', ← pow_mul]; ring_nf,
      ← qPochhammer_succ, qPochhammer_succ_left, show q ^ 4 * q ^ 4 = q ^ 8 by ring]
  simp_rw [fun m : ℕ ↦ show e12P k l q m * q ^ (2 * m + 1) * (k ^ 2 * q ^ 2 - l ^ 2) /
        (qPochhammer (q ^ 4) (q ^ 4) m * (1 - q ^ (4 * m + 4))) =
      ((k ^ 2 * q ^ 2 - l ^ 2) * q / (1 - q ^ 4)) *
        ((qPochhammer (l ^ 2 * q ^ 2 / k ^ 2) (q ^ 4) m * qPochhammer (q ^ 4) (q ^ 4) m /
          (qPochhammer (q ^ 4) (q ^ 4) m * qPochhammer (q ^ 8) (q ^ 4) m)) *
          (k ^ 2 * q ^ 3) ^ m) by
      rw [e12P_eq_qPochhammer hk0, hq4m m]
      field_simp [hne_q4 m, qPochhammer_ne_zero_of_norm_lt_one hq4 hq8_lt m, h1q4_ne0]
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show 2 * m + 1 = 1 + 2 * m by omega,
        pow_add, pow_one]; ring, tsum_mul_left, ← phi21_eq_tsum]
  have hc_ne : ∀ j : ℕ, q ^ 8 * (q ^ 4) ^ j ≠ 1 := fun j h ↦
    lt_irrefl 1 (by simpa [h] using norm_mul_pow_lt_one hq4 hq8_lt j)
  have hheine := heine_first_transform (l ^ 2 * q ^ 2 / k ^ 2) (b := q ^ 4) (c := q ^ 8)
    (q := q ^ 4) (z := k ^ 2 * q ^ 3) hq4 hk2q3 hq4 (pow_ne_zero 4 hq0) hc_ne fun j h ↦ by
      rw [show (l ^ 2 * q ^ 2 / k ^ 2) * (k ^ 2 * q ^ 3) = l ^ 2 * q ^ 5 by field_simp [hk0]] at h
      exact lt_irrefl 1 (by simpa [h] using norm_mul_pow_lt_one hq4 hl2q5 j)
  rw [show q ^ 8 / q ^ 4 = q ^ 4 by field_simp [hq0],
    show (l ^ 2 * q ^ 2 / k ^ 2) * (k ^ 2 * q ^ 3) = l ^ 2 * q ^ 5 by field_simp [hk0]] at hheine
  have hb0 : l ^ 2 * q ^ 5 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hl0) (pow_ne_zero 5 hq0)
  have hab : (k ^ 2 * q ^ 3) * q ^ 4 ≠ l ^ 2 * q ^ 5 := fun h ↦ hkkll <|
    mul_left_cancel₀ (pow_ne_zero 5 hq0) (by linear_combination h)
  have hbinf := qPochhammerInf_ne_zero_of_norm_lt_one hq4 hl2q5
  rw [hheine, (phi21_eq_tsum (q ^ 4) (k ^ 2 * q ^ 3) (l ^ 2 * q ^ 5) (q ^ 4) (q ^ 4)).trans
      (tsum_congr fun n ↦ by rw [mul_div_mul_left _ _ (hne_q4 n)]),
    tsum_andrewsSubbaraoVidyasagar hq4 hb0 hab hbinf,
    div_mul_eq_mul_div, ← div_mul_div_comm,
    show qPochhammerInf (q ^ 4) (q ^ 4) / qPochhammerInf (q ^ 8) (q ^ 4) = 1 - q ^ 4 by
      have h := qPochhammerInf_eq_mul_shift hq4 (q ^ 4)
      rw [show q ^ 4 * q ^ 4 = q ^ 8 by ring] at h
      rw [h, mul_div_cancel_right₀ _ (qPochhammerInf_ne_zero hq4 hc_ne)],
    qPochhammerInf_split4 hq, show k ^ 2 * q * q ^ 2 = k ^ 2 * q ^ 3 by ring,
    show qPochhammerInf (l ^ 2 * q) (q ^ 4) =
        (1 - l ^ 2 * q) * qPochhammerInf (l ^ 2 * q ^ 5) (q ^ 4) by
      have h := qPochhammerInf_eq_mul_shift hq4 (l ^ 2 * q)
      rwa [show l ^ 2 * q * q ^ 4 = l ^ 2 * q ^ 5 by ring] at h]
  field_simp [qPochhammerInf_ne_zero_of_norm_lt_one hq4 hk2q,
    qPochhammerInf_ne_zero_of_norm_lt_one hq4 hk2q3, hbinf,
    show qPochhammerInf (q ^ 5 * l ^ 2) (q ^ 4) ≠ 0 by rwa [mul_comm], h1q4_ne0, hb0,
    show 1 - k ^ 2 * q ^ 3 * q ^ 4 / (l ^ 2 * q ^ 5) ≠ 0 by
      rw [one_sub_div hb0]; exact div_ne_zero (sub_ne_zero.mpr hab.symm) hb0,
    hq0, sub_ne_zero.mpr hkkll.symm]; ring
private lemma e12GSeq_zero_eq {k l q : ℂ} (hq : ‖q‖ < 1) (hk2q : ‖k ^ 2 * q‖ < 1)
    (hl2q : ‖l ^ 2 * q‖ < 1) (hq0 : q ≠ 0) (hkll : k ≠ 0 → l ≠ 0 → k ^ 2 * q ^ 2 ≠ l ^ 2) :
    e12GSeq k l q 0 = qPochhammerInf (-(q ^ 2)) (q ^ 2) * qPochhammerInf (k ^ 2 * q) (q ^ 4) *
      qPochhammerInf (l ^ 2 * q) (q ^ 4) := by
  have hq2 := norm_sq_lt_one hq; have hq4 := norm_pow4_lt_one hq
  have hne_q4 := qPochhammer_self_ne_zero_of_norm_lt_one hq4
  have hP_summ := e12P_div_summable (k := k) (l := l) hq hk2q
  have hS1_sum := summable_e12S_term (k := k) (l := l) hq hk2q (1 : ℂ)
  have hne_inf := qPochhammerInf_ne_zero_of_norm_lt_one (a := -(q ^ 2)) hq2
    (by simpa only [norm_neg] using hq2)
  let Eterm : ℕ → ℂ := fun m ↦ e12P k l q m * (k ^ 2 * q - l ^ 2 * q ^ (2 * m + 1)) /
    (qPochhammer (q ^ 4) (q ^ 4) m * (1 - q ^ (2 * m + 2)))
  let Pterm : ℕ → ℂ := fun m ↦ e12P k l q m / qPochhammer (q ^ 4) (q ^ 4) m
  have hterm_split : ∀ m : ℕ, e12P k l q m * ((k ^ 2 * q - l ^ 2 * q ^ (2 * m + 1)) -
        k * l * (1 - q ^ (2 * m + 2))) / (qPochhammer (q ^ 4) (q ^ 4) m * (1 - q ^ (2 * m + 2))) =
      Eterm m - k * l * Pterm m := fun m ↦ by
    dsimp only [Eterm, Pterm]; field_simp [hne_q4 m, one_sub_pow_succ_ne_zero hq (2 * m + 1)]
  have hsum_even : Summable Eterm := by
    have hm := (summable_nat_add_iff 1).mpr hS1_sum; simp_rw [e12S_one_term_eq hq] at hm
    exact (((hm.mul_left (qPochhammerInf (-(q ^ 2)) (q ^ 2))⁻¹).congr
      fun i ↦ inv_mul_cancel_left₀ hne_inf _).add (hP_summ.mul_left (k * l))).congr
      fun m ↦ by rw [hterm_split]; ring
  have hS1_split : e12S k l q 1 = qPochhammerInf (-(q ^ 2)) (q ^ 2) *
      (2 + (∑' m : ℕ, Eterm m - k * l * ∑' m : ℕ, Pterm m)) := by
    rw [e12S, hS1_sum.tsum_eq_zero_add]; simp_rw [e12S_one_term_eq hq, tsum_mul_left]
    rw [show e12C k l q 1 0 * qPochhammerInf (-(1 : ℂ) * (q ^ 2) ^ 0) (q ^ 2) =
        qPochhammerInf (-(q ^ 2)) (q ^ 2) * 2 by
      simp only [e12C, Finset.prod_range_zero, qPochhammer_zero, div_one, one_mul, pow_zero,
        mul_one, qPochhammerInf_eq_mul_shift hq2 (-1), neg_one_mul, sub_neg_eq_add]; ring,
      ← mul_add, ← tsum_mul_left, ← hsum_even.tsum_sub (hP_summ.mul_left (k * l)),
      tsum_congr fun m ↦ (hterm_split m).symm]
  have hq4m : ∀ m : ℕ, qPochhammer (q ^ 4) (q ^ 4) (m + 1) = qPochhammer (q ^ 4) (q ^ 4) m *
      (1 - q ^ (4 * m + 4)) := fun m ↦ by
    rw [qPochhammer_succ,
      show q ^ 4 * (q ^ 4) ^ m = q ^ (4 * m + 4) by rw [← pow_succ', ← pow_mul]; ring_nf]
  have hdiff_E_P1 : qPochhammerInf (k ^ 2 * q) (q ^ 2) *
      (2 + ∑' m : ℕ, Eterm m - ∑' m : ℕ, Pterm m) =
      qPochhammerInf (k ^ 2 * q) (q ^ 4) * qPochhammerInf (l ^ 2 * q) (q ^ 4) := by
    have hterm_diff : ∀ m : ℕ, Eterm m - Pterm (m + 1) = e12P k l q m * q ^ (2 * m + 1) *
        (k ^ 2 * q ^ 2 - l ^ 2) / (qPochhammer (q ^ 4) (q ^ 4) m * (1 - q ^ (4 * m + 4))) :=
      fun m ↦ by
        dsimp only [Eterm, Pterm]
        rw [show e12P k l q (m + 1) = e12P k l q m * (q * (k ^ 2 - l ^ 2 * q ^ 2 * (q ^ 4) ^ m))
          from Finset.prod_range_succ _ m, hq4m m]
        field_simp [hne_q4 m, one_sub_pow_succ_ne_zero hq (4 * m + 3),
          one_sub_pow_succ_ne_zero hq (2 * m + 1)]
        rw [show 1 - q ^ (4 * m + 4) = (1 - q ^ (2 * m + 2)) * (1 + q ^ (2 * m + 2)) by
            rw [show q ^ (4 * m + 4) = (q ^ (2 * m + 2)) ^ 2 by rw [← pow_mul]; ring_nf]; ring,
          show (q ^ 4) ^ m = (q ^ (2 * m)) ^ 2 by rw [← pow_mul, ← pow_mul]; ring_nf,
          show q ^ (2 * m + 2) = q ^ (2 * m) * q ^ 2 by rw [pow_add],
          show q ^ (2 * m + 1) = q ^ (2 * m) * q by rw [pow_succ]]; ring
    rw [show ∑' m : ℕ, Pterm m = 1 + ∑' m : ℕ, Pterm (m + 1) by
        rw [hP_summ.tsum_eq_zero_add]; simp [Pterm, e12P],
      show 2 + ∑' m, Eterm m - (1 + ∑' m, Pterm (m + 1)) =
        1 + (∑' m, Eterm m - ∑' m, Pterm (m + 1)) by ring,
      ← hsum_even.tsum_sub ((summable_nat_add_iff 1).mpr hP_summ), tsum_congr hterm_diff]
    by_cases hl0 : l = 0
    · subst hl0; have hk2q3 : ‖k ^ 2 * q ^ 3‖ < 1 := by
        rw [show k ^ 2 * q ^ 3 = (k ^ 2 * q) * q ^ 2 by ring]; exact norm_mul_pow_lt_one hq hk2q 2
      simp_rw [fun m : ℕ ↦ show e12P k 0 q m * q ^ (2 * m + 1) * (k ^ 2 * q ^ 2 - 0 ^ 2) /
          (qPochhammer (q ^ 4) (q ^ 4) m * (1 - q ^ (4 * m + 4))) =
          (k ^ 2 * q ^ 3) ^ (m + 1) / qPochhammer (q ^ 4) (q ^ 4) (m + 1) by
        rw [show e12P k 0 q m = (k ^ 2 * q) ^ m by
          dsimp only [e12P]; simp [Finset.prod_const, Finset.card_range]; ring, hq4m m]; congr 1
        ring]
      have hs_inv : Summable fun n : ℕ ↦ (k ^ 2 * q ^ 3) ^ n / qPochhammer (q ^ 4) (q ^ 4) n :=
        (summable_norm_qBinomial_term (0 : ℂ) hq4 hk2q3).of_norm.congr
          fun n ↦ by rw [qPochhammer_zero_left, one_div, mul_comm]; rfl
      have hqb := tsum_qBinomial (0 : ℂ) hq4 hk2q3
      simp only [qPochhammer_zero_left, zero_mul, qPochhammerInf_zero_left, one_div] at hqb
      rw [show 1 + ∑' m : ℕ, (k ^ 2 * q ^ 3) ^ (m + 1) / qPochhammer (q ^ 4) (q ^ 4) (m + 1) =
          (qPochhammerInf (k ^ 2 * q ^ 3) (q ^ 4))⁻¹ by
        rw [show (qPochhammerInf (k ^ 2 * q ^ 3) (q ^ 4))⁻¹ = ∑' n : ℕ, (k ^ 2 * q ^ 3) ^ n /
            qPochhammer (q ^ 4) (q ^ 4) n by simpa [div_eq_mul_inv, mul_comm] using hqb.symm,
          hs_inv.tsum_eq_zero_add]; simp,
        qPochhammerInf_split4 hq, show k ^ 2 * q * q ^ 2 = k ^ 2 * q ^ 3 by ring]
      simp [mul_assoc, mul_inv_cancel₀ (qPochhammerInf_ne_zero_of_norm_lt_one hq4 hk2q3)]
    · by_cases hk0 : k = 0
      · subst hk0; simp_rw [fun m : ℕ ↦ show e12P 0 l q m * q ^ (2 * m + 1) *
            (0 ^ 2 * q ^ 2 - l ^ 2) / (qPochhammer (q ^ 4) (q ^ 4) m * (1 - q ^ (4 * m + 4))) =
            (-1 : ℂ) ^ (m + 1) * (q ^ 4) ^ ((m + 1).choose 2) * (l ^ 2 * q) ^ (m + 1) /
              qPochhammer (q ^ 4) (q ^ 4) (m + 1) by
          rw [e12P_eq_zero_left, hq4m m, show (m + 1).choose 2 = m.choose 2 + m by
            rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right, add_comm],
            pow_add (q ^ 4), pow_succ (-1 : ℂ) m, pow_succ (l ^ 2 * q) m]; congr 1; ring]
        rw [show 1 + ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * (q ^ 4) ^ ((m + 1).choose 2) *
            (l ^ 2 * q) ^ (m + 1) / qPochhammer (q ^ 4) (q ^ 4) (m + 1) =
            qPochhammerInf (l ^ 2 * q) (q ^ 4) by
          rw [← tsum_euler_qPochhammerInf hq4 (l ^ 2 * q),
            ((summable_norm_euler_qPochhammerInf hq4 (l ^ 2 * q)).of_norm).tsum_eq_zero_add]; simp]
        simp
      · rw [e12GSeq_zero_eq_heine hq hk2q hl2q hq0 hk0 hl0 (hkll hk0 hl0),
          mul_div_cancel₀ _ (qPochhammerInf_ne_zero_of_norm_lt_one hq2 hk2q)]
  rw [show e12GSeq k l q 0 = e12G k l q 1 - (1 - k * l) * e12G k l q (q ^ 2) by
    have h := e12G_funcEq (l := l) hq hk2q (1 : ℂ)
    simp only [one_mul, mul_one, show (1 : ℂ) + 1 = 2 by ring] at h
    dsimp only [e12GSeq]; rw [h]; ring, show e12G k l q 1 = qPochhammerInf (-(q ^ 2)) (q ^ 2) *
      (qPochhammerInf (k ^ 2 * q) (q ^ 4) * qPochhammerInf (l ^ 2 * q) (q ^ 4) +
        (1 - k * l) * (qPochhammerInf (k ^ 2 * q ^ 3) (q ^ 4) *
          qPochhammerInf (l ^ 2 * q ^ 3) (q ^ 4))) by
    dsimp only [e12G]; rw [hS1_split, mul_left_comm (qPochhammerInf (k ^ 2 * q) (q ^ 2))]
    congr 1; linear_combination hdiff_E_P1 + (1 - k * l) * e12P_div_tsum (l := l) hq hk2q,
    e12G_q_sq hq hk2q]; ring
end AuxiliarySeries
/-! ### Step C: Analytic continuation to `‖k * l‖ < 1` and `‖q‖ < 1` -/
section AnalyticConvergence
private lemma analyticOnNhd_qPochhammerInf_ball {a p : ℂ → ℂ}
    (ha : DifferentiableOn ℂ a (ball 0 1)) (hp : DifferentiableOn ℂ p (ball 0 1))
    (hp1 : ∀ q ∈ ball (0 : ℂ) 1, ‖p q‖ < 1) :
    AnalyticOnNhd ℂ (fun q ↦ qPochhammerInf (a q) (p q)) (ball 0 1) :=
  (((differentiableOn_const 1).sub ha).mul
    (differentiableOn_tprod_one_sub_pow_mul isOpen_ball hp hp1 ha)).analyticOnNhd isOpen_ball
private lemma analyticOnNhd_e12RHS {k l : ℂ} (hkl : ‖k * l‖ < 1) (m n : ℕ) :
    AnalyticOnNhd ℂ (fun q ↦ qPochhammerInf (-(q ^ 2)) (q ^ 2) *
      qPochhammerInf (k ^ 2 * q ^ m) (q ^ 4) * qPochhammerInf (l ^ 2 * q ^ n) (q ^ 4) /
      ((1 + k * l) * qPochhammerInf (-k * l * q ^ 2) (q ^ 2))) (ball 0 1) := by
  have hp2 : ∀ q ∈ ball (0 : ℂ) 1, ‖q ^ 2‖ < 1 :=
    fun q hq ↦ norm_sq_lt_one (by simpa [mem_ball, dist_zero_right] using hq)
  have hp4 : ∀ q ∈ ball (0 : ℂ) 1, ‖q ^ 4‖ < 1 :=
    fun q hq ↦ norm_pow4_lt_one (by simpa [mem_ball, dist_zero_right] using hq)
  exact (((analyticOnNhd_qPochhammerInf_ball (by fun_prop) (by fun_prop) hp2).mul
    (analyticOnNhd_qPochhammerInf_ball (by fun_prop) (by fun_prop) hp4)).mul
    (analyticOnNhd_qPochhammerInf_ball (by fun_prop) (by fun_prop) hp4)).div
    (analyticOnNhd_const.mul (analyticOnNhd_qPochhammerInf_ball (by fun_prop) (by fun_prop) hp2))
    fun q hq ↦ by
      rw [mem_ball, dist_zero_right] at hq
      exact mul_ne_zero (one_add_ne_zero_of_norm_lt_one hkl)
        (qPochhammerInf_ne_zero_of_norm_lt_one (norm_sq_lt_one hq)
          (by rw [show -k * l * q ^ 2 = (-(k * l)) * q ^ 2 by ring]
              exact norm_mul_pow_lt_one hq (by simpa only [norm_neg] using hkl) 2))
private lemma norm_sq_mul_lt_half {a b q : ℂ} (hq : ‖q‖ < 1 / (2 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + 1))) :
    ‖a ^ 2 * q‖ < 1 := by
  rw [norm_mul, norm_pow]; have hpos : 0 < ‖a‖ ^ 2 + ‖b‖ ^ 2 + 1 := by positivity
  calc ‖a‖ ^ 2 * ‖q‖ ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2 + 1) * ‖q‖ := by gcongr; linarith [sq_nonneg ‖b‖]
    _ < (‖a‖ ^ 2 + ‖b‖ ^ 2 + 1) * (1 / (2 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + 1))) := by gcongr
    _ = 1 / 2 := by field_simp
    _ < 1 := by norm_num
private lemma e12_tendsto_nums_dens_aux {k l : ℂ} (hkl : ‖k * l‖ < 1) :
    (∀ {q : ℂ}, ‖q‖ < 1 → ppLim k l (fun n q' ↦ (entry12GCF k l q').nums n) q =
      qPochhammerInf (-(q ^ 2)) (q ^ 2) * qPochhammerInf (k ^ 2 * q ^ 3) (q ^ 4) *
        qPochhammerInf (l ^ 2 * q ^ 3) (q ^ 4) /
        ((1 + k * l) * qPochhammerInf (-k * l * q ^ 2) (q ^ 2))) ∧
    (∀ {q : ℂ}, ‖q‖ < 1 → ppLim k l (fun n q' ↦ (entry12GCF k l q').dens n) q =
      qPochhammerInf (-(q ^ 2)) (q ^ 2) * qPochhammerInf (k ^ 2 * q) (q ^ 4) *
        qPochhammerInf (l ^ 2 * q) (q ^ 4) /
        ((1 + k * l) * qPochhammerInf (-k * l * q ^ 2) (q ^ 2))) := by
  let A_seq : ℕ → ℂ → ℂ := fun n q' ↦ (entry12GCF k l q').nums n
  let B_seq : ℕ → ℂ → ℂ := fun n q' ↦ (entry12GCF k l q').dens n
  have hA_rec : ∀ n q', A_seq (n + 2) q' = e12B k l q' n * A_seq (n + 1) q' +
      e12A k l q' n * A_seq n q' := fun n q' ↦ entry12GCF_nums_recurrence k l q' n
  have hB_rec : ∀ n q', B_seq (n + 2) q' = e12B k l q' n * B_seq (n + 1) q' +
      e12A k l q' n * B_seq n q' := fun n q' ↦ entry12GCF_dens_recurrence k l q' n
  have hA_an := pp_analyticOnNhd hkl (fun _ ↦ entry12GCF_nums_zero k l _)
    (fun _ ↦ entry12GCF_nums_one k l _) hA_rec (differentiable_entry12Rec (differentiable_const k)
      (differentiable_const l) differentiable_id (by simp [A_seq]) (by simp [A_seq]) hA_rec)
  have hB_an := pp_analyticOnNhd hkl (fun _ ↦ entry12GCF_dens_zero k l _)
    (fun _ ↦ entry12GCF_dens_one k l _) hB_rec (differentiable_entry12Rec (differentiable_const k)
      (differentiable_const l) differentiable_id (by simp [B_seq]) (by simp [B_seq]) hB_rec)
  let δ₀ : ℝ := min (1 / 2) (1 / (2 * (‖k‖ ^ 2 + ‖l‖ ^ 2 + 1)))
  have hδ₀ : 0 < δ₀ := by dsimp only [δ₀]; positivity
  let δ : ℝ := if k = 0 ∨ l = 0 then δ₀ else min δ₀ ‖l / k‖; have hδ : 0 < δ := by
    dsimp only [δ]; split_ifs with h; · exact hδ₀
    · push Not at h; exact lt_min hδ₀ (norm_pos_iff.mpr (div_ne_zero h.2 h.1))
  have hev : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ppLim k l A_seq q =
      (qPochhammerInf (-(q ^ 2)) (q ^ 2) * qPochhammerInf (k ^ 2 * q ^ 3) (q ^ 4) *
        qPochhammerInf (l ^ 2 * q ^ 3) (q ^ 4) /
        ((1 + k * l) * qPochhammerInf (-k * l * q ^ 2) (q ^ 2))) ∧
      ppLim k l B_seq q =
      (qPochhammerInf (-(q ^ 2)) (q ^ 2) * qPochhammerInf (k ^ 2 * q) (q ^ 4) *
        qPochhammerInf (l ^ 2 * q) (q ^ 4) /
        ((1 + k * l) * qPochhammerInf (-k * l * q ^ 2) (q ^ 2))) := by
    rw [eventually_nhdsWithin_iff]; filter_upwards [ball_mem_nhds (0 : ℂ) hδ] with q hq hq0
    rw [mem_ball, dist_zero_right] at hq
    have hqδ₀ : ‖q‖ < δ₀ := by dsimp only [δ] at hq; split_ifs at hq <;>
      first | exact hq | exact hq.trans_le (min_le_left _ _)
    have hq1 : ‖q‖ < 1 := hqδ₀.trans_le ((min_le_left _ _).trans (by norm_num))
    have hsum_le : ‖q‖ < 1 / (2 * (‖k‖ ^ 2 + ‖l‖ ^ 2 + 1)) := hqδ₀.trans_le (min_le_right _ _)
    have hk2q : ‖k ^ 2 * q‖ < 1 := norm_sq_mul_lt_half hsum_le
    have hl2q : ‖l ^ 2 * q‖ < 1 := norm_sq_mul_lt_half
      (by simpa only [add_comm (‖k‖ ^ 2) (‖l‖ ^ 2)] using hsum_le)
    have hkll : k ≠ 0 → l ≠ 0 → k ^ 2 * q ^ 2 ≠ l ^ 2 := fun hk0 hl0 heq ↦ by
      have hq_lk : ‖q‖ < ‖l / k‖ := by
        dsimp only [δ] at hq; split_ifs at hq with h
        · rcases h with rfl | rfl <;> contradiction
        · exact hq.trans_le (min_le_right _ _)
      have hnorm : ‖q ^ 2‖ < ‖(l / k) ^ 2‖ := by
        rw [norm_pow, norm_pow]; exact pow_lt_pow_left₀ hq_lk (norm_nonneg _) two_ne_zero
      rw [show q ^ 2 = (l / k) ^ 2 by field_simp [hk0]; linear_combination heq] at hnorm
      exact lt_irrefl _ hnorm
    refine ⟨?_, ?_⟩
    · rw [e12_limit_of_casoratian hkl hq1 hk2q A_seq (fun q' ↦ entry12GCF_nums_zero k l q')
        (fun q' ↦ entry12GCF_nums_one k l q') hA_rec, one_mul, mul_zero, zero_mul, add_zero]
      dsimp only [e12GSeq]; exact congrArg (· / _) (e12G_q_sq hq1 hk2q)
    · rw [e12_limit_of_casoratian hkl hq1 hk2q B_seq (fun q' ↦ entry12GCF_dens_zero k l q')
        (fun q' ↦ entry12GCF_dens_one k l q') hB_rec, show (1 - k * l) * e12GSeq k l q 1 +
          e12A k l q 0 * 1 * e12GSeq k l q 2 = e12GSeq k l q 0 by dsimp only [e12GSeq, e12A]; simp,
        e12GSeq_zero_eq hq1 hk2q hl2q hq0 hkll]
  have hconv : IsPreconnected (ball (0 : ℂ) 1) := (convex_ball 0 1).isPreconnected
  exact ⟨fun {q} hq ↦ (hA_an.eqOn_of_preconnected_of_frequently_eq (analyticOnNhd_e12RHS hkl 3 3)
      hconv (mem_ball_self one_pos) ((hev.mono fun _ h ↦ h.1).frequently))
      (mem_ball.mpr (by simpa [dist_zero_right] using hq)),
    fun {q} hq ↦ (hB_an.eqOn_of_preconnected_of_frequently_eq
      (by simpa using analyticOnNhd_e12RHS hkl 1 1) hconv (mem_ball_self one_pos)
      ((hev.mono fun _ h ↦ h.2).frequently)) (mem_ball.mpr (by simpa [dist_zero_right] using hq))⟩

/-- Convergence of the numerator continuants `(entry12GCF k l q).nums` for `‖k * l‖ < 1` and
`‖q‖ < 1`. -/
theorem tendsto_entry12GCF_nums {k l q : ℂ} (hkl : ‖k * l‖ < 1) (hq : ‖q‖ < 1) :
    Tendsto (entry12GCF k l q).nums atTop
      (nhds (TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) *
        TauCeti.qPochhammerInf (k ^ 2 * q ^ 3) (q ^ 4) *
          TauCeti.qPochhammerInf (l ^ 2 * q ^ 3) (q ^ 4) /
        ((1 + k * l) * TauCeti.qPochhammerInf (-k * l * q ^ 2) (q ^ 2)))) := by
  simpa [(e12_tendsto_nums_dens_aux hkl).1 hq] using pp_tendsto_at hkl
    (X := fun n q' ↦ (entry12GCF k l q').nums n) (fun q' ↦ entry12GCF_nums_zero k l q')
    (fun q' ↦ entry12GCF_nums_one k l q') (fun n q' ↦ entry12GCF_nums_recurrence k l q' n) hq

/-- Convergence of the denominator continuants `(entry12GCF k l q).dens` for `‖k * l‖ < 1` and
`‖q‖ < 1`. -/
theorem tendsto_entry12GCF_dens {k l q : ℂ} (hkl : ‖k * l‖ < 1) (hq : ‖q‖ < 1) :
    Tendsto (entry12GCF k l q).dens atTop
      (nhds (TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) *
        TauCeti.qPochhammerInf (k ^ 2 * q) (q ^ 4) *
          TauCeti.qPochhammerInf (l ^ 2 * q) (q ^ 4) /
        ((1 + k * l) * TauCeti.qPochhammerInf (-k * l * q ^ 2) (q ^ 2)))) := by
  simpa [(e12_tendsto_nums_dens_aux hkl).2 hq] using pp_tendsto_at hkl
    (X := fun n q' ↦ (entry12GCF k l q').dens n) (fun q' ↦ entry12GCF_dens_zero k l q')
    (fun q' ↦ entry12GCF_dens_one k l q') (fun n q' ↦ entry12GCF_dens_recurrence k l q' n) hq

/-- Convergence of Ramanujan's Entry 12 continued fraction `entry12GCF k l q` on the analytic
domain `‖k * l‖ < 1` and `‖q‖ < 1`, away from poles
`(k ^ 2 * q; q ^ 4)_∞ = 0` or `(l ^ 2 * q; q ^ 4)_∞ = 0`. -/
theorem tendsto_entry12GCF {k l q : ℂ} (hkl : ‖k * l‖ < 1) (hq : ‖q‖ < 1)
    (hk : TauCeti.qPochhammerInf (k ^ 2 * q) (q ^ 4) ≠ 0)
    (hl : TauCeti.qPochhammerInf (l ^ 2 * q) (q ^ 4) ≠ 0) :
    Tendsto (entry12GCF k l q).convs atTop
      (nhds ((TauCeti.qPochhammerInf (k ^ 2 * q ^ 3) (q ^ 4) *
          TauCeti.qPochhammerInf (l ^ 2 * q ^ 3) (q ^ 4)) /
        (TauCeti.qPochhammerInf (k ^ 2 * q) (q ^ 4) *
          TauCeti.qPochhammerInf (l ^ 2 * q) (q ^ 4)))) := by
  have hq2 := norm_sq_lt_one hq; have h1kl := one_add_ne_zero_of_norm_lt_one hkl
  have hc1 := qPochhammerInf_ne_zero_of_norm_lt_one (a := -(q ^ 2)) hq2
    (by simpa only [norm_neg] using hq2)
  have hc2 := qPochhammerInf_ne_zero_of_norm_lt_one (a := -k * l * q ^ 2) hq2 (by
    rw [show -k * l * q ^ 2 = (-(k * l)) * q ^ 2 by ring]
    exact norm_mul_pow_lt_one hq (by simpa only [norm_neg] using hkl) 2)
  have hdiv := (tendsto_entry12GCF_nums hkl hq).div (tendsto_entry12GCF_dens hkl hq)
    (div_ne_zero (mul_ne_zero (mul_ne_zero hc1 hk) hl) (mul_ne_zero h1kl hc2))
  set C₁ := qPochhammerInf (-(q ^ 2)) (q ^ 2); set C₂ := qPochhammerInf (-k * l * q ^ 2) (q ^ 2)
  set A₁ := qPochhammerInf (k ^ 2 * q ^ 3) (q ^ 4); set A₂ := qPochhammerInf (l ^ 2 * q ^ 3) (q ^ 4)
  set B₁ := qPochhammerInf (k ^ 2 * q) (q ^ 4); set B₂ := qPochhammerInf (l ^ 2 * q) (q ^ 4)
  rw [show (C₁ * A₁ * A₂ / ((1 + k * l) * C₂)) / (C₁ * B₁ * B₂ / ((1 + k * l) * C₂)) =
    (A₁ * A₂) / (B₁ * B₂) by field_simp [hc1, h1kl, hc2, hk, hl]] at hdiv
  exact hdiv.congr fun n ↦ conv_eq_num_div_den.symm
/-- Finite $q$-Pochhammer evaluation of `(entry12GCF (l * q ^ (2 * m + 1)) l q).nums (m + 1)` and
`dens (m + 1)` on the small-parameter polydisc $\lVert l \rVert < 1 / 2$,
$\lVert q \rVert < 1 / 2$. -/
theorem entry12GCF_terminating_of_norm_lt_half (m : ℕ) {l q : ℂ}
    (hl : ‖l‖ < 1 / 2) (hq : ‖q‖ < 1 / 2) :
    (entry12GCF (l * q ^ (2 * m + 1)) l q).nums (m + 1) =
        TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m *
          TauCeti.qPochhammer (l ^ 2 * q ^ 3) (q ^ 4) m ∧
    (entry12GCF (l * q ^ (2 * m + 1)) l q).dens (m + 1) =
        TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m *
          TauCeti.qPochhammer (l ^ 2 * q) (q ^ 4) (m + 1) := by
  let k := l * q ^ (2 * m + 1); have hq1 : ‖q‖ < 1 := hq.trans (by norm_num)
  have hq2 := norm_sq_lt_one hq1; have hq4 := norm_pow4_lt_one hq1; have hkl : ‖k * l‖ < 1 := by
    rw [show k * l = l ^ 2 * q ^ (2 * m + 1) by dsimp only [k]; ring, norm_mul, norm_pow, norm_pow]
    nlinarith [norm_nonneg l, pow_le_one₀ (norm_nonneg q) hq1.le (n := 2 * m + 1)]
  have hk2q : ‖k ^ 2 * q‖ < 1 := by
    rw [show k ^ 2 * q = l ^ 2 * q ^ (4 * m + 3) by dsimp only [k]; ring, norm_mul, norm_pow,
      norm_pow]
    nlinarith [norm_nonneg l, pow_le_one₀ (norm_nonneg q) hq1.le (n := 4 * m + 3)]
  have hG_m1 : e12GSeq k l q (m + 1) = qPochhammerInf (l ^ 2 * q ^ (4 * m + 3)) (q ^ 2) *
      qPochhammerInf (-(q ^ (2 * m + 2))) (q ^ 2) := by
    dsimp only [e12GSeq, e12G, e12S]
    rw [show (∑' n : ℕ, e12C k l q (q ^ (2 * (m + 1))) n *
        qPochhammerInf (-(q ^ (2 * (m + 1))) * (q ^ 2) ^ n) (q ^ 2)) =
        qPochhammerInf (-(q ^ (2 * m + 2))) (q ^ 2) by
      rw [tsum_eq_single 0]
      · simp [e12C, show 2 * (m + 1) = 2 * m + 2 by omega]
      · intro n hn; obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        have h0 : (∏ j ∈ Finset.range (r + 1),
            (k + l * q ^ (2 * j + 1)) * (k * q - l * q ^ (2 * (m + 1)) * q ^ (2 * j))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos r)) (by
            dsimp only [k]; rw [mul_zero, pow_zero, mul_one,
              show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ]; ring)
        simp [e12C, h0], show k ^ 2 * q = l ^ 2 * q ^ (4 * m + 3) by dsimp only [k]; ring]
  have hGm1_ne : e12GSeq k l q (m + 1) ≠ 0 := by
    rw [hG_m1]; exact mul_ne_zero (qPochhammerInf_ne_zero_of_norm_lt_one hq2
      (by rwa [show l ^ 2 * q ^ (4 * m + 3) = k ^ 2 * q by dsimp only [k]; ring]))
      (qPochhammerInf_ne_zero_of_norm_lt_one hq2
        (by rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq1 (by omega)))
  have hAm_zero : e12A k l q m = 0 := by dsimp only [e12A, k]; ring
  have hA_cas := e12GSeq_casoratian (l := l) hq1 hk2q (fun n ↦ entry12GCF_nums_recurrence k l q n) m
  have hB_cas := e12GSeq_casoratian (l := l) hq1 hk2q (fun n ↦ entry12GCF_dens_recurrence k l q n) m
  rw [hAm_zero, zero_mul, zero_mul, add_zero, entry12GCF_nums_one, entry12GCF_nums_zero] at hA_cas
  rw [hAm_zero, zero_mul, zero_mul, add_zero, entry12GCF_dens_one, entry12GCF_dens_zero] at hB_cas
  have hG0_eq : e12GSeq k l q 0 = qPochhammerInf (-(q ^ 2)) (q ^ 2) *
      qPochhammerInf (k ^ 2 * q) (q ^ 4) * qPochhammerInf (l ^ 2 * q) (q ^ 4) := by
    have h1 := e12_limit_of_casoratian hkl hq1 hk2q (fun n q' ↦ (entry12GCF k l q').dens n)
      (fun q' ↦ entry12GCF_dens_zero k l q') (fun q' ↦ entry12GCF_dens_one k l q')
      (fun n q' ↦ entry12GCF_dens_recurrence k l q' n)
    have h2 := (e12_tendsto_nums_dens_aux hkl).2 hq1
    rw [h1, show (1 - k * l) * e12GSeq k l q 1 + e12A k l q 0 * 1 * e12GSeq k l q 2 =
      e12GSeq k l q 0 by dsimp only [e12GSeq, e12A]; simp] at h2
    exact (div_left_inj₀ (mul_ne_zero (one_add_ne_zero_of_norm_lt_one hkl)
      (qPochhammerInf_ne_zero_of_norm_lt_one (a := -k * l * q ^ 2) hq2 (by
        rw [show -k * l * q ^ 2 = (-(k * l)) * q ^ 2 by ring]
        exact norm_mul_pow_lt_one hq1 (by simpa only [norm_neg] using hkl) 2)))).mp h2
  have hsn := qPochhammerInf_eq_qPochhammer_mul hq2 (-(q ^ 2)) m
  rw [show -(q ^ 2) * (q ^ 2) ^ m = -(q ^ (2 * m + 2)) by
    rw [← pow_mul, neg_mul, ← pow_add, show 2 + 2 * m = 2 * m + 2 by omega]] at hsn
  have hs1 := qPochhammerInf_eq_qPochhammer_mul hq4 (l ^ 2 * q ^ 3) m
  rw [show l ^ 2 * q ^ 3 * (q ^ 4) ^ m = l ^ 2 * q ^ (4 * m + 3) by rw [← pow_mul]; ring_nf] at hs1
  have hs2 := qPochhammerInf_eq_qPochhammer_mul hq4 (l ^ 2 * q) (m + 1)
  rw [show l ^ 2 * q * (q ^ 4) ^ (m + 1) = l ^ 2 * q ^ (4 * m + 5) by
    rw [← pow_mul]; ring_nf] at hs2
  have hst := qPochhammerInf_split4 (a := l ^ 2 * q ^ (4 * m + 3)) hq1
  rw [show l ^ 2 * q ^ (4 * m + 3) * q ^ 2 = l ^ 2 * q ^ (4 * m + 5) by ring] at hst
  refine ⟨mul_right_cancel₀ hGm1_ne ?_, mul_right_cancel₀ hGm1_ne ?_⟩
  · rw [show (entry12GCF k l q).nums (m + 1) * e12GSeq k l q (m + 1) = e12GSeq k l q 1 by
        linear_combination hA_cas, show e12GSeq k l q 1 = e12G k l q (q ^ 2) from rfl,
      e12G_q_sq hq1 hk2q, hG_m1, hsn, hs1, hst,
      show k ^ 2 * q ^ 3 = l ^ 2 * q ^ (4 * m + 5) by dsimp only [k]; ring]; ring
  · rw [show (entry12GCF k l q).dens (m + 1) * e12GSeq k l q (m + 1) = e12GSeq k l q 0 by
        rw [hB_cas]; dsimp only [e12GSeq, e12A]; simp, hG0_eq, hG_m1, hsn, hs2, hst,
      show k ^ 2 * q = l ^ 2 * q ^ (4 * m + 3) by dsimp only [k]; ring]; ring
end AnalyticConvergence
end Papers.arxiv_2603_29284

