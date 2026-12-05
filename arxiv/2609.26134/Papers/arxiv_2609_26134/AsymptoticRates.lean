module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anish Gupta, "Edges of the uniform random
   forest of $K_n$ are pairwise negatively correlated for every $n$", arXiv:2609.26134 (v1),
   https://arxiv.org/abs/2609.26134. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26134.Defs
public import Papers.arxiv_2609_26134.MomentsAndDelta
public import Papers.arxiv_2609_26134.ForestEgf
import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Remark 5.5 Component/Degree Limits and Observation 1.4 Asymptotic Rates

This module establishes the asymptotic expansions and limits in **Remark 5.5**
(`rem:tight`) and **Observation 1.4** (`obs:rate`) of `arXiv:2609.26134v1`
via the elementary $(X \frac{d}{dX})^6$ even-`1 - T` remainder engine on `ℝ⟦X⟧`, strictly under
standard Lean axioms:

* **Component and degree-square limits (`\label{rem:tight}`)**:
  $a_n = \sqrt{e}(1 + \frac{5}{2n} + \frac{11}{8n^2}) + O(n^{-3}) \to \sqrt{e}$,
  $\mathbf{E}[c_n] = \frac{3}{2} + \frac{5}{2n} - \frac{1}{2n^2} + O(n^{-3}) \to \frac{3}{2}$,
  $\mathbf{E}[c_n^2] = \frac{11}{4} + O(n^{-1}) \to \frac{11}{4}$,
  $\mathrm{Var}(c_n) \to \frac{1}{2}$, limiting PGF $u \exp((u - 1) / 2)$, tail-elimination
  identity, $\mathbf{E}[D_n] = 5n - 14 + O(n^{-1})$, and $\Delta(n) = 1 + O(n^{-1}) \to 1$.
* **Edge and pair inclusion rates (`\label{obs:rate}`)**:
  $\mathbf{P}(e \in F_n) = \frac{2}{n} - \frac{1}{n^2} - \frac{6}{n^3} + O(n^{-4})$,
  $\mathbf{P}(e_1 \in F_n)\mathbf{P}(e_2 \in F_n) = 4n^{-2} - 4n^{-3} - 23n^{-4} + O(n^{-5})$,
  $\mathbf{P}_{\mathrm{dis}}(e_1, e_2 \in F_n) = 4n^{-2} - 4n^{-3} - 27n^{-4} + O(n^{-5})$,
  disjoint ratio $1 - n^{-2} + O(n^{-3}) \to 1$, $\mathbf{P}_{\mathrm{adj}}(e_1, e_2 \in F_n) =
  3n^{-2} + O(n^{-3})$, and adjacent ratio $\frac{3}{4} + O(n^{-1}) \to \frac{3}{4}$.
-/

public section

namespace Papers.arxiv_2609_26134

open Filter Topology
open scoped BigOperators PowerSeries

private theorem real_exp_eq_tsum (x : ℝ) :
    Real.exp x = ∑' n : ℕ, x ^ n / (n.factorial : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private theorem exp_neg_natCast (n : ℕ) : (Real.exp (-1)) ^ n = Real.exp (-(n : ℝ)) := by
  rw [← Real.exp_nat_mul]; congr 1; ring

private theorem sqrt_exp_one : Real.sqrt (Real.exp 1) = Real.exp (1 / 2) := by
  rw [Real.sqrt_eq_rpow, Real.exp_one_rpow]

private theorem tsum_comm_of_summable_norm {f : ℕ → ℕ → ℝ}
    (hf1 : ∀ m, Summable fun n ↦ ‖f m n‖) (hf2 : Summable fun m ↦ ∑' n, ‖f m n‖) :
    (∑' m, ∑' n, f m n) = ∑' n, ∑' m, f m n := by
  have hp_norm : Summable (fun p : ℕ × ℕ ↦ ‖f p.1 p.2‖) :=
    (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨hf1, hf2⟩
  have hp : Summable (fun p : ℕ × ℕ ↦ f p.1 p.2) := hp_norm.of_norm
  have hrow : ∀ m, Summable (f m) := fun m ↦ (hf1 m).of_norm
  have hcol : ∀ n, Summable fun m ↦ f m n := fun n ↦
    (((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp hp_norm.prod_symm).1 n).of_norm
  exact (Summable.tsum_comm' hp hrow hcol).symm

/-! ### Part 3: The $(X \frac{d}{dX})^6$ Remainder Engine and Component/Degree Limits -/

private noncomputable def thetaOp (P : ℝ⟦X⟧) : ℝ⟦X⟧ := PowerSeries.X * d⁄dX P

private theorem coeff_thetaOp (n : ℕ) (P : ℝ⟦X⟧) :
    PowerSeries.coeff n (thetaOp P) = (n : ℝ) * PowerSeries.coeff n P := by
  cases n with
  | zero => simp [thetaOp]
  | succ k =>
    rw [thetaOp, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_comm]
    push_cast; rfl

private theorem coeff_thetaOp_iterate (d n : ℕ) (P : ℝ⟦X⟧) :
    PowerSeries.coeff n (thetaOp^[d] P) = (n : ℝ) ^ d * PowerSeries.coeff n P := by
  induction d with
  | zero => simp
  | succ d ih => rw [Function.iterate_succ_apply', coeff_thetaOp, ih, pow_succ', mul_assoc]

private theorem thetaOp_iterate_sub (d : ℕ) (P Q : ℝ⟦X⟧) :
    thetaOp^[d] (P - Q) = thetaOp^[d] P - thetaOp^[d] Q := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [Function.iterate_succ_apply', ih]; ext n; simp [coeff_thetaOp, mul_sub]

private theorem thetaOp_iterate_smul (d : ℕ) (c : ℝ) (P : ℝ⟦X⟧) :
    thetaOp^[d] (c • P) = c • thetaOp^[d] P := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [Function.iterate_succ_apply', ih]; ext n; simp [coeff_thetaOp, mul_left_comm]

private theorem thetaOp_mul (P Q : ℝ⟦X⟧) :
    thetaOp (P * Q) = thetaOp P * Q + P * thetaOp Q := by
  ext n; simp only [coeff_thetaOp, map_add, PowerSeries.coeff_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have h : (n : ℝ) = (ij.1 : ℝ) + (ij.2 : ℝ) := by
    exact_mod_cast (Finset.mem_antidiagonal.mp hij).symm
  rw [h]; ring

private theorem thetaOp_pow (P : ℝ⟦X⟧) (k : ℕ) :
    thetaOp (P ^ k) = (k : ℝ) • (P ^ (k - 1) * thetaOp P) := by
  induction k with
  | zero => ext n; simp [coeff_thetaOp]
  | succ k ih =>
    rcases k with _ | m
    · simp
    · rw [pow_succ, thetaOp_mul, ih, Nat.add_sub_cancel, Nat.add_sub_cancel]
      simp only [Algebra.smul_def, map_natCast]; rw [pow_succ P m]; push_cast; ring

private noncomputable def ySeries : ℝ⟦X⟧ := 1 - rootedTreeEgf

private theorem isWNorm_ySeries : IsWNorm ySeries :=
  isWNorm_sub isWNorm_one isWNorm_rootedTreeEgf

private theorem wNorm_ySeries_le : wNorm ySeries ≤ 2 :=
  (wNorm_sub_le isWNorm_one isWNorm_rootedTreeEgf).trans
    (by rw [wNorm_one, wNorm_rootedTreeEgf]; norm_num)

private theorem ySeries_mul_thetaOp_ySeries : ySeries * thetaOp ySeries = -rootedTreeEgf := by
  have hθy : thetaOp ySeries = -thetaOp rootedTreeEgf := by
    ext n
    rw [map_neg, coeff_thetaOp, coeff_thetaOp, ySeries, map_sub]
    rcases n with _ | k <;> simp [PowerSeries.coeff_one]
  rw [hθy, mul_neg, ySeries, thetaOp, one_sub_rootedTreeEgf_mul_X_deriv]

private theorem thetaOp_rootedTreeEgf_pow_mul_ySeries_pow (a b : ℕ) (hb : 2 ≤ b) :
    thetaOp (rootedTreeEgf ^ a * ySeries ^ b) =
      (a : ℝ) • (rootedTreeEgf ^ a * ySeries ^ (b - 1)) -
        (b : ℝ) • (rootedTreeEgf ^ (a + 1) * ySeries ^ (b - 2)) := by
  rw [thetaOp_mul, thetaOp_pow, thetaOp_pow]
  simp only [Algebra.smul_def, map_natCast]
  have hb1 : b = (b - 1) + 1 := by omega
  have hb2 : b - 1 = (b - 2) + 1 := by omega
  have hyT : ySeries * thetaOp rootedTreeEgf = rootedTreeEgf := one_sub_rootedTreeEgf_mul_X_deriv
  have hT : (a : ℝ⟦X⟧) * (rootedTreeEgf ^ (a - 1) * thetaOp rootedTreeEgf) * ySeries ^ b =
      (a : ℝ⟦X⟧) * (rootedTreeEgf ^ a * ySeries ^ (b - 1)) := by
    cases a with
    | zero => simp
    | succ a' =>
      rw [Nat.add_sub_cancel]; conv_lhs => rw [hb1, pow_succ]
      calc ((a' + 1 : ℕ) : ℝ⟦X⟧) * (rootedTreeEgf ^ a' * thetaOp rootedTreeEgf) *
            (ySeries ^ (b - 1) * ySeries)
          = ((a' + 1 : ℕ) : ℝ⟦X⟧) * (rootedTreeEgf ^ a' * (ySeries * thetaOp rootedTreeEgf) *
              ySeries ^ (b - 1)) := by ring
        _ = ((a' + 1 : ℕ) : ℝ⟦X⟧) * (rootedTreeEgf ^ (a' + 1) * ySeries ^ (b - 1)) := by
            rw [hyT, pow_succ]
  have hy : rootedTreeEgf ^ a * ((b : ℝ⟦X⟧) * (ySeries ^ (b - 1) * thetaOp ySeries)) =
      -((b : ℝ⟦X⟧) * (rootedTreeEgf ^ (a + 1) * ySeries ^ (b - 2))) := by
    conv_lhs => rw [hb2, pow_succ]
    calc rootedTreeEgf ^ a * ((b : ℝ⟦X⟧) * (ySeries ^ (b - 2) * ySeries * thetaOp ySeries))
        = (b : ℝ⟦X⟧) * (rootedTreeEgf ^ a * ySeries ^ (b - 2) * (ySeries * thetaOp ySeries)) := by
            ring
      _ = -((b : ℝ⟦X⟧) * (rootedTreeEgf ^ (a + 1) * ySeries ^ (b - 2))) := by
            rw [ySeries_mul_thetaOp_ySeries, pow_succ]; ring
  rw [hT, hy]; ring

private theorem isWNorm_thetaOp_iterate_mul (d : ℕ) :
    ∀ a b : ℕ, 2 * d ≤ b →
      IsWNorm (thetaOp^[d] (rootedTreeEgf ^ a * ySeries ^ b)) ∧
        wNorm (thetaOp^[d] (rootedTreeEgf ^ a * ySeries ^ b)) ≤
          ((a + b : ℝ) ^ d) * (2 : ℝ) ^ b := by
  induction d with
  | zero =>
    intro a b _
    refine ⟨isWNorm_mul (isWNorm_pow isWNorm_rootedTreeEgf a) (isWNorm_pow isWNorm_ySeries b), ?_⟩
    have hw_a :=
      (wNorm_pow_le isWNorm_rootedTreeEgf a).trans (by rw [wNorm_rootedTreeEgf, one_pow])
    have hw_b := (wNorm_pow_le isWNorm_ySeries b).trans
      (pow_le_pow_left₀ (wNorm_nonneg _) wNorm_ySeries_le b)
    exact (wNorm_mul_le (isWNorm_pow isWNorm_rootedTreeEgf a)
      (isWNorm_pow isWNorm_ySeries b)).trans
      ((mul_le_mul hw_a hw_b (wNorm_nonneg _) (by norm_num)).trans_eq
        (by simp))
  | succ d ih =>
    intro a b hbd
    rw [Function.iterate_succ_apply, thetaOp_rootedTreeEgf_pow_mul_ySeries_pow a b (by omega),
      thetaOp_iterate_sub, thetaOp_iterate_smul, thetaOp_iterate_smul]
    obtain ⟨h1_is, h1_w⟩ := ih a (b - 1) (by omega)
    obtain ⟨h2_is, h2_w⟩ := ih (a + 1) (b - 2) (by omega)
    refine ⟨isWNorm_sub (isWNorm_smul _ h1_is) (isWNorm_smul _ h2_is), ?_⟩
    have hsub := wNorm_sub_le (isWNorm_smul (a : ℝ) h1_is) (isWNorm_smul (b : ℝ) h2_is)
    rw [wNorm_smul, wNorm_smul, abs_of_nonneg (Nat.cast_nonneg a),
      abs_of_nonneg (Nat.cast_nonneg b)] at hsub
    have hle1 : (a : ℝ) + ((b - 1 : ℕ) : ℝ) ≤ (a : ℝ) + (b : ℝ) := by
      exact_mod_cast (by omega : a + (b - 1) ≤ a + b)
    have hle2 : ((a + 1 : ℕ) : ℝ) + ((b - 2 : ℕ) : ℝ) ≤ (a : ℝ) + (b : ℝ) := by
      exact_mod_cast (by omega : a + 1 + (b - 2) ≤ a + b)
    have hpow1 : ((a : ℝ) + ((b - 1 : ℕ) : ℝ)) ^ d ≤ ((a : ℝ) + (b : ℝ)) ^ d :=
      pow_le_pow_left₀ (by positivity) hle1 d
    have hpow2 : (((a + 1 : ℕ) : ℝ) + ((b - 2 : ℕ) : ℝ)) ^ d ≤ ((a : ℝ) + (b : ℝ)) ^ d :=
      pow_le_pow_left₀ (by positivity) hle2 d
    have h2_1 : (2 : ℝ) ^ (b - 1) ≤ (2 : ℝ) ^ b :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le b 1)
    have h2_2 : (2 : ℝ) ^ (b - 2) ≤ (2 : ℝ) ^ b :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le b 2)
    calc wNorm ((a : ℝ) • thetaOp^[d] (rootedTreeEgf ^ a * ySeries ^ (b - 1)) -
          (b : ℝ) • thetaOp^[d] (rootedTreeEgf ^ (a + 1) * ySeries ^ (b - 2)))
        ≤ (a : ℝ) * wNorm (thetaOp^[d] (rootedTreeEgf ^ a * ySeries ^ (b - 1))) +
            (b : ℝ) * wNorm (thetaOp^[d] (rootedTreeEgf ^ (a + 1) * ySeries ^ (b - 2))) := hsub
      _ ≤ (a : ℝ) * (((a : ℝ) + (b : ℝ)) ^ d * (2 : ℝ) ^ b) +
            (b : ℝ) * (((a : ℝ) + (b : ℝ)) ^ d * (2 : ℝ) ^ b) :=
          add_le_add
            (mul_le_mul_of_nonneg_left
              (h1_w.trans (mul_le_mul hpow1 h2_1 (by positivity) (by positivity)))
              (by positivity))
            (mul_le_mul_of_nonneg_left
              (h2_w.trans (mul_le_mul hpow2 h2_2 (by positivity) (by positivity)))
              (by positivity))
      _ = ((a + b : ℝ) ^ (d + 1)) * (2 : ℝ) ^ b := by rw [pow_succ']; ring

private theorem summable_pow_mul_of_le {d : ℕ → ℝ} {r z : ℝ} (hz0 : 0 ≤ z) (hzr : z ≤ r)
    (hd : Summable fun n ↦ |d n| * r ^ n) : Summable fun n ↦ d n * z ^ n :=
  (hd.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hz0]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0 hzr n) (abs_nonneg _)).of_norm

private theorem eq_of_tsum_pow_eq_Ioo {a b : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : Summable fun n ↦ |a n| * r ^ n) (hb : Summable fun n ↦ |b n| * r ^ n)
    (heq : ∀ z ∈ Set.Ioo 0 r, (∑' n, a n * z ^ n) = ∑' n, b n * z ^ n) :
    ∀ n : ℕ, a n = b n := by
  let d : ℕ → ℝ := fun n ↦ a n - b n
  have hd_sum : Summable fun n ↦ |d n| * r ^ n :=
    (ha.add hb).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right (abs_sub _ _) (pow_nonneg hr.le _)
  intro n; suffices h : d n = 0 from sub_eq_zero.mp h
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    have hshift : Summable fun k ↦ |d (k + m)| * r ^ k := by
      refine (((summable_nat_add_iff m).mpr hd_sum).mul_left (r ^ m)⁻¹).congr fun k ↦ ?_
      rw [pow_add]; field_simp [pow_ne_zero m hr.ne']
    let φ : ℝ → ℝ := fun z ↦ min r (max 0 z)
    let h : ℝ → ℝ := fun z ↦ ∑' k, d (k + m) * (φ z) ^ k
    have hcont : Continuous h := continuous_tsum
      (fun k ↦ continuous_const.mul
        ((continuous_const.min (continuous_const.max continuous_id)).pow k))
      hshift fun k z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (le_min hr.le (le_max_left 0 z))]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_min hr.le (le_max_left 0 z))
          (min_le_left _ _) k) (abs_nonneg _)
    have hzero : ∀ z ∈ Set.Ioo 0 r, h z = 0 := fun z hz ↦ by
      have hφ : φ z = z := by simp [φ, hz.1.le, hz.2.le]
      have hza := summable_pow_mul_of_le hz.1.le hz.2.le ha
      have hzb := summable_pow_mul_of_le hz.1.le hz.2.le hb
      have hd_z := (summable_pow_mul_of_le hz.1.le hz.2.le hd_sum).sum_add_tsum_nat_add m
      rw [Finset.sum_eq_zero (fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi), zero_mul]),
        zero_add, show (∑' n, d n * z ^ n) = (∑' n, a n * z ^ n) - ∑' n, b n * z ^ n by
          rw [← hza.tsum_sub hzb]; congr 1; funext k; simp [d, sub_mul],
        heq z hz, sub_self] at hd_z
      have hpow : ∑' k, d (k + m) * z ^ (k + m) = z ^ m * h z := by
        rw [← tsum_mul_left]; congr 1; funext k; rw [hφ, pow_add]; ring
      rw [hpow] at hd_z; exact (mul_eq_zero.mp hd_z).resolve_left (pow_ne_zero m hz.1.ne')
    have htend : Tendsto (fun k : ℕ ↦ r / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim : Tendsto (fun k : ℕ ↦ h (r / ((k : ℝ) + 2))) atTop (𝓝 (h 0)) :=
      hcont.continuousAt.tendsto.comp htend
    have hev0 : (fun k : ℕ ↦ h (r / ((k : ℝ) + 2))) = fun _ ↦ 0 := funext fun k ↦
      hzero _ ⟨div_pos hr (by positivity), div_lt_self hr (by linarith)⟩
    rw [hev0] at hlim
    have h0_eq : h 0 = d m := by
      have hφ0 : φ 0 = 0 := by simp [φ, hr.le]
      simp only [h, hφ0]; rw [tsum_eq_single 0] <;> simp +contextual [pow_zero]
    rw [← h0_eq]; exact (tendsto_const_nhds_iff.mp hlim).symm

private noncomputable def normScale (n : ℕ) : ℝ :=
  (n.factorial : ℝ) / (n : ℝ) ^ ((n : ℤ) - 2)

private theorem normScale_mul_real_exp_le {n : ℕ} (hn : 1 ≤ n) :
    normScale n * Real.exp (n : ℝ) ≤ 9 * (n : ℝ) ^ 3 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpi : Real.sqrt (2 * Real.pi * (n : ℝ)) ≤ 3 * (n : ℝ) := by
    rw [Real.sqrt_mul (by positivity)]
    have h1 : Real.sqrt (2 * Real.pi) ≤ 3 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
    have h2 : Real.sqrt (n : ℝ) ≤ (n : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ (by exact_mod_cast hn) (by omega)⟩
    exact mul_le_mul h1 h2 (by positivity) (by norm_num)
  have hexp_12 : Real.exp (1 / (12 * (n : ℝ))) ≤ 3 :=
    (Real.exp_le_exp.mpr ((div_le_one (by positivity)).mpr
      (by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]))).trans
      (by linarith [Real.exp_one_lt_d9])
  have hpow_div : ((n : ℝ) / Real.exp 1) ^ n * Real.exp (n : ℝ) = (n : ℝ) ^ n := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one]; field_simp [(Real.exp_pos (n : ℝ)).ne']
  have hn_zpow : (n : ℝ) ^ n / (n : ℝ) ^ ((n : ℤ) - 2) = (n : ℝ) ^ 2 := by
    rw [← zpow_natCast, ← zpow_sub₀ hn_pos.ne']
    have he : (n : ℤ) - ((n : ℤ) - 2) = (2 : ℕ) := by omega
    rw [he, zpow_natCast]
  calc normScale n * Real.exp (n : ℝ)
      = ((n.factorial : ℝ) * Real.exp (n : ℝ)) / (n : ℝ) ^ ((n : ℤ) - 2) := by
        rw [normScale, div_mul_eq_mul_div]
    _ ≤ ((Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n *
          Real.exp (1 / (12 * (n : ℝ)))) * Real.exp (n : ℝ)) / (n : ℝ) ^ ((n : ℤ) - 2) := by
        gcongr; exact (Real.factorial_lt_stirling_robbins hn).le
    _ = Real.sqrt (2 * Real.pi * (n : ℝ)) * Real.exp (1 / (12 * (n : ℝ))) *
          (((n : ℝ) / Real.exp 1) ^ n * Real.exp (n : ℝ) / (n : ℝ) ^ ((n : ℤ) - 2)) := by ring
    _ = Real.sqrt (2 * Real.pi * (n : ℝ)) * Real.exp (1 / (12 * (n : ℝ))) * (n : ℝ) ^ 2 := by
        rw [hpow_div, hn_zpow]
    _ ≤ (3 * (n : ℝ)) * 3 * (n : ℝ) ^ 2 := by gcongr
    _ = 9 * (n : ℝ) ^ 3 := by ring

private theorem isBigO_inv_pow_of_le (k N : ℕ) {C : ℝ} {f : ℕ → ℝ}
    (hf : ∀ n ≥ N, |f n| ≤ C / (n : ℝ) ^ k) :
    f =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ k) :=
  Asymptotics.isBigO_iff.mpr ⟨C, eventually_atTop.mpr ⟨max N 1, fun n hn ↦ by
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (n : ℝ) ^ k),
      mul_one_div]
    exact hf n (by omega)⟩⟩

private theorem isBigO_inv_pow_mono {j k : ℕ} (hjk : j ≤ k) :
    (fun n : ℕ ↦ 1 / (n : ℝ) ^ k) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ j) :=
  isBigO_inv_pow_of_le j 1 (C := 1) fun n hn ↦ by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [abs_of_pos (by positivity : 0 < 1 / (n : ℝ) ^ k)]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ hn1 hjk)

private theorem isBigO_inv_pow_single (a : ℝ) {j k : ℕ} (hjk : j ≤ k) :
    (fun n : ℕ ↦ a / (n : ℝ) ^ k) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ j) :=
  ((isBigO_inv_pow_mono hjk).const_mul_left a).congr'
    (eventually_atTop.mpr ⟨1, fun _ _ ↦ by ring⟩) EventuallyEq.rfl

private theorem isBigO_inv_of_eq2 {f : ℕ → ℝ} (j k₁ k₂ : ℕ) (h₁ : j ≤ k₁) (h₂ : j ≤ k₂)
    (a b : ℝ) (hf : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≠ 0 → f n = a / (n : ℝ) ^ k₁ + b / (n : ℝ) ^ k₂) :
    f =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ j) :=
  ((isBigO_inv_pow_single a h₁).add (isBigO_inv_pow_single b h₂)).congr'
    (eventually_atTop.mpr ⟨1, fun n hn ↦ (hf n hn (by positivity)).symm⟩) EventuallyEq.rfl

private theorem isBigO_inv_of_eq3 {f : ℕ → ℝ} (j k₁ k₂ k₃ : ℕ)
    (h₁ : j ≤ k₁) (h₂ : j ≤ k₂) (h₃ : j ≤ k₃) (a b c : ℝ)
    (hf : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≠ 0 →
      f n = a / (n : ℝ) ^ k₁ + b / (n : ℝ) ^ k₂ + c / (n : ℝ) ^ k₃) :
    f =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ j) :=
  (((isBigO_inv_pow_single a h₁).add (isBigO_inv_pow_single b h₂)).add
    (isBigO_inv_pow_single c h₃)).congr'
    (eventually_atTop.mpr ⟨1, fun n hn ↦ (hf n hn (by positivity)).symm⟩) EventuallyEq.rfl

private theorem isBigO_one_of_eq3 {f : ℕ → ℝ} (a b c : ℝ)
    (hf : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≠ 0 → f n = a + b / (n : ℝ) + c / (n : ℝ) ^ 2) :
    f =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  (isBigO_inv_of_eq3 0 0 1 2 le_rfl (by omega) (by omega) a b c
    fun n hn hn0 ↦ by rw [pow_zero, div_one, pow_one]; exact hf n hn hn0).congr'
    EventuallyEq.rfl (eventually_atTop.mpr ⟨1, fun _ _ ↦ by simp⟩)

private theorem isBigO_div_of_ge {f : ℕ → ℝ} (g : ℕ → ℝ) {k m : ℕ} {c : ℝ} (hc : 0 < c)
    (hm : m ≤ k) (hf : f =O[atTop] fun n : ℕ ↦ 1 / (n : ℝ) ^ k)
    (hg : ∀ᶠ (n : ℕ) in atTop, c / (n : ℝ) ^ m ≤ |g n|) :
    (fun n : ℕ ↦ f n / g n) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ (k - m)) := by
  rcases Asymptotics.isBigO_iff.mp hf with ⟨C, hC⟩
  refine Asymptotics.isBigO_iff.mpr ⟨|C| / c, ?_⟩
  filter_upwards [hC, hg, eventually_ge_atTop 1] with n hfn hgn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 1 / (n : ℝ) ^ k)] at hfn
  rw [Real.norm_eq_abs, abs_div, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 1 / (n : ℝ) ^ (k - m))]
  have hfn' : |f n| ≤ |C| * (1 / (n : ℝ) ^ k) :=
    hfn.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  calc |f n| / |g n| ≤ (|C| * (1 / (n : ℝ) ^ k)) / (c / (n : ℝ) ^ m) :=
        div_le_div₀ (by positivity) hfn' (by positivity) hgn
    _ = (|C| / c) * (1 / (n : ℝ) ^ (k - m)) := by
        conv_lhs => rw [(Nat.sub_add_cancel hm).symm, pow_add]
        field_simp

private theorem tendsto_of_sub_isBigO_inv_pow {f : ℕ → ℝ} {L : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (h : (fun n : ℕ ↦ f n - L) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ k)) :
    Tendsto f atTop (𝓝 L) := by
  have h0 : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ k) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by omega : k ≠ 0) |>.comp tendsto_natCast_atTop_atTop).const_div_atTop 1
  simpa using (h.trans_tendsto h0).add_const L

/-! ### Part 3b: Master `(X d/dX)^6` Coefficient Remainder Engine and Remark 5.5 Limits -/

private theorem abs_coeff_thetaOp_ySeries_pow_le {d k n : ℕ} (hd : 2 * d ≤ k) :
    |(n : ℝ) ^ d * PowerSeries.coeff n (ySeries ^ k)| ≤
      Real.exp (n : ℝ) * ((k : ℝ) ^ d * (2 : ℝ) ^ k) := by
  have h := isWNorm_thetaOp_iterate_mul d 0 k hd
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_add] at h
  rw [← coeff_thetaOp_iterate]
  calc |PowerSeries.coeff n (thetaOp^[d] (ySeries ^ k))|
      = Real.exp (n : ℝ) *
          (|PowerSeries.coeff n (thetaOp^[d] (ySeries ^ k))| * Real.exp (-(n : ℝ))) := by
        rw [Real.exp_neg]; field_simp
    _ ≤ Real.exp (n : ℝ) * wNorm (thetaOp^[d] (ySeries ^ k)) :=
        mul_le_mul_of_nonneg_left (isWNorm_le_tsum h.1 n) (Real.exp_pos _).le
    _ ≤ Real.exp (n : ℝ) * ((k : ℝ) ^ d * (2 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left h.2 (Real.exp_pos _).le

private theorem coeff_eq_tsum_even_ySeries {P : ℝ⟦X⟧} (hP : IsWNorm P) (c : ℕ → ℝ)
    (hc : Summable (fun m : ℕ ↦ |c m| * (4 : ℝ) ^ m))
    (heval : ∀ z ∈ Set.Ioo 0 (Real.exp (-1)),
      evalSeries P z = ∑' m : ℕ, c m * (evalSeries ySeries z) ^ (2 * m)) :
    ∀ n : ℕ, PowerSeries.coeff n P = ∑' m : ℕ, c m * PowerSeries.coeff n (ySeries ^ (2 * m)) := by
  have hz_half_le : |Real.exp (-1) / 2| ≤ Real.exp (-1) := by
    rw [abs_of_pos (by positivity)]; linarith [Real.exp_pos (-1 : ℝ)]
  have hs_row : ∀ m : ℕ, Summable fun n : ℕ ↦
      ‖c m * PowerSeries.coeff n (ySeries ^ (2 * m)) * (Real.exp (-1) / 2) ^ n‖ := fun m ↦
    ((summable_norm_eval_of_isWNorm (isWNorm_pow isWNorm_ySeries (2 * m)) hz_half_le).mul_left
      |c m|).congr fun n ↦ by simp [Real.norm_eq_abs, mul_assoc]
  have hcoeff_prod : Summable (fun p : ℕ × ℕ ↦
      ‖c p.1 * PowerSeries.coeff p.2 (ySeries ^ (2 * p.1)) * (Real.exp (-1) / 2) ^ p.2‖) := by
    refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨hs_row, ?_⟩
    have hgeom : ∀ m : ℕ, (∑' n : ℕ,
        ‖c m * PowerSeries.coeff n (ySeries ^ (2 * m)) * (Real.exp (-1) / 2) ^ n‖) ≤
        |c m| * (4 : ℝ) ^ m * 2 := fun m ↦ by
      have hg : Summable fun n : ℕ ↦ (|c m| * (4 : ℝ) ^ m) * (1 / 2 : ℝ) ^ n :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hts : (∑' n : ℕ, (|c m| * (4 : ℝ) ^ m) * (1 / 2 : ℝ) ^ n) = |c m| * (4 : ℝ) ^ m * 2 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      rw [← hts]
      refine (hs_row m).tsum_le_tsum (fun n ↦ ?_) hg
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
        abs_of_pos (by positivity : 0 < Real.exp (-1) / 2), div_pow, exp_neg_natCast]
      calc |c m| * |PowerSeries.coeff n (ySeries ^ (2 * m))| *
            (Real.exp (-(n : ℝ)) / (2 : ℝ) ^ n)
          ≤ |c m| * (Real.exp (n : ℝ) * (2 : ℝ) ^ (2 * m)) *
              (Real.exp (-(n : ℝ)) / (2 : ℝ) ^ n) := by
            gcongr; simpa using abs_coeff_thetaOp_ySeries_pow_le (d := 0) (k := 2 * m) (n := n)
              (by omega)
        _ = (|c m| * (4 : ℝ) ^ m) * (1 / 2 : ℝ) ^ n := by
              rw [Real.exp_neg, show (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m by rw [pow_mul]; norm_num,
                one_div, inv_pow]
              field_simp [(Real.exp_pos (n : ℝ)).ne']
    exact (hc.mul_right 2).of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hgeom
  have hP_rad : Summable fun n : ℕ ↦ |PowerSeries.coeff n P| * (Real.exp (-1) / 2) ^ n :=
    isWNorm_summable_mul_pow_le hP (by positivity) (by linarith [Real.exp_pos (-1 : ℝ)])
  let b : ℕ → ℝ := fun n ↦ ∑' m : ℕ, c m * PowerSeries.coeff n (ySeries ^ (2 * m))
  have hb_rad : Summable fun n : ℕ ↦ |b n| * (Real.exp (-1) / 2) ^ n := by
    have hp := (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp hcoeff_prod.prod_symm
    refine hp.2.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    calc |b n| * (Real.exp (-1) / 2) ^ n
        = ‖(∑' m : ℕ, c m * PowerSeries.coeff n (ySeries ^ (2 * m))) *
            (Real.exp (-1) / 2) ^ n‖ := by
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_pos (pow_pos (by positivity : 0 < Real.exp (-1) / 2) n)]
      _ = ‖∑' m : ℕ, c m * PowerSeries.coeff n (ySeries ^ (2 * m)) *
            (Real.exp (-1) / 2) ^ n‖ := by rw [tsum_mul_right]
      _ ≤ ∑' m : ℕ, ‖c m * PowerSeries.coeff n (ySeries ^ (2 * m)) *
            (Real.exp (-1) / 2) ^ n‖ := norm_tsum_le_tsum_norm (hp.1 n)
  refine eq_of_tsum_pow_eq_Ioo (by positivity) hP_rad hb_rad fun z hz ↦ ?_
  have hz_abs : |z| ≤ Real.exp (-1) := by
    rw [abs_of_pos hz.1]; exact hz.2.le.trans (by linarith [Real.exp_pos (-1 : ℝ)])
  have hz_Ioo : z ∈ Set.Ioo 0 (Real.exp (-1)) :=
    ⟨hz.1, hz.2.trans (by linarith [Real.exp_pos (-1 : ℝ)])⟩
  have hf1 : ∀ m : ℕ, Summable fun n : ℕ ↦
      ‖c m * PowerSeries.coeff n (ySeries ^ (2 * m)) * z ^ n‖ := fun m ↦
    ((summable_norm_eval_of_isWNorm (isWNorm_pow isWNorm_ySeries (2 * m)) hz_abs).mul_left
      |c m|).congr fun n ↦ by simp [Real.norm_eq_abs, mul_assoc]
  have hf2 : Summable fun m : ℕ ↦
      ∑' n : ℕ, ‖c m * PowerSeries.coeff n (ySeries ^ (2 * m)) * z ^ n‖ := by
    refine ((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp hcoeff_prod).2.of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun m ↦ (hf1 m).tsum_le_tsum (fun n ↦ ?_)
      (hs_row m)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow,
      abs_of_pos hz.1, abs_of_pos (by positivity : 0 < Real.exp (-1) / 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1.le hz.2.le n) (by positivity)
  calc ∑' n, PowerSeries.coeff n P * z ^ n
      = evalSeries P z := (evalSeries_def P z).symm
    _ = ∑' m, c m * (evalSeries ySeries z) ^ (2 * m) := heval z hz_Ioo
    _ = ∑' m, ∑' n, c m * PowerSeries.coeff n (ySeries ^ (2 * m)) * z ^ n := by
        congr 1; funext m
        simp only [mul_assoc, tsum_mul_left, ← evalSeries_def,
          evalSeries_pow isWNorm_ySeries (2 * m) hz_abs]
    _ = ∑' n, ∑' m, c m * PowerSeries.coeff n (ySeries ^ (2 * m)) * z ^ n :=
        tsum_comm_of_summable_norm hf1 hf2
    _ = ∑' n, b n * z ^ n := by congr 1; funext n; exact tsum_mul_right

private theorem summable_abs_mul_four_of_theta6 (c : ℕ → ℝ)
    (hc : Summable (fun m : ℕ ↦ |c m| * ((2 * (m : ℝ)) ^ 6 * (4 : ℝ) ^ m))) :
    Summable (fun m : ℕ ↦ |c m| * (4 : ℝ) ^ m) := by
  rw [← summable_nat_add_iff 1]
  refine ((summable_nat_add_iff 1).mpr hc).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
  have hm1 : (1 : ℝ) ≤ (2 * ((m + 1 : ℕ) : ℝ)) ^ 6 :=
    one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 2 * (m + 1)))
  calc |c (m + 1)| * (4 : ℝ) ^ (m + 1)
      = (|c (m + 1)| * 1) * (4 : ℝ) ^ (m + 1) := by ring
    _ ≤ (|c (m + 1)| * (2 * ((m + 1 : ℕ) : ℝ)) ^ 6) * (4 : ℝ) ^ (m + 1) := by gcongr
    _ = |c (m + 1)| * ((2 * ((m + 1 : ℕ) : ℝ)) ^ 6 * (4 : ℝ) ^ (m + 1)) := by ring

private theorem normScale_sub_trunc_isBigO {P : ℝ⟦X⟧} (hP : IsWNorm P) (c : ℕ → ℝ)
    (hc : Summable (fun m : ℕ ↦ |c m| * ((2 * (m : ℝ)) ^ 6 * (4 : ℝ) ^ m)))
    (heval : ∀ z ∈ Set.Ioo 0 (Real.exp (-1)),
      evalSeries P z = ∑' m : ℕ, c m * (evalSeries ySeries z) ^ (2 * m)) :
    (fun n : ℕ ↦ normScale n * (PowerSeries.coeff n P -
        ∑ m ∈ Finset.Ico 1 6, c m * PowerSeries.coeff n (ySeries ^ (2 * m)))) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) := by
  have hc4 := summable_abs_mul_four_of_theta6 c hc
  have hcoeff := coeff_eq_tsum_even_ySeries hP c hc4 heval
  let K : ℝ := ∑' m : ℕ, |c (m + 6)| * ((2 * ((m + 6 : ℕ) : ℝ)) ^ 6 * (4 : ℝ) ^ (m + 6))
  have hK0 : 0 ≤ K := tsum_nonneg fun _ ↦ by positivity
  refine isBigO_inv_pow_of_le 3 1 (C := 9 * K) fun n hn ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc_n : Summable (fun m : ℕ ↦ c m * PowerSeries.coeff n (ySeries ^ (2 * m))) :=
    (hc4.mul_left (Real.exp (n : ℝ))).of_norm_bounded fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      calc |c m| * |PowerSeries.coeff n (ySeries ^ (2 * m))|
          ≤ |c m| * (Real.exp (n : ℝ) * (2 : ℝ) ^ (2 * m)) :=
            mul_le_mul_of_nonneg_left (by simpa using
              abs_coeff_thetaOp_ySeries_pow_le (d := 0) (k := 2 * m) (n := n) (by omega))
              (abs_nonneg _)
        _ = Real.exp (n : ℝ) * (|c m| * (4 : ℝ) ^ m) := by
            rw [show (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m by rw [pow_mul]; norm_num]; ring
  have hdiff : PowerSeries.coeff n P -
      ∑ m ∈ Finset.Ico 1 6, c m * PowerSeries.coeff n (ySeries ^ (2 * m)) =
      ∑' m : ℕ, c (m + 6) * PowerSeries.coeff n (ySeries ^ (2 * (m + 6))) := by
    rw [hcoeff, ← hc_n.sum_add_tsum_nat_add 6]
    have hset : Finset.range 6 = insert 0 (Finset.Ico 1 6) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hy0 : PowerSeries.coeff n (ySeries ^ 0) = 0 := by
      rw [pow_zero, PowerSeries.coeff_one]; exact ite_eq_right_iff.mpr fun h ↦ by omega
    rw [hset, Finset.sum_insert (by simp), mul_zero, hy0, mul_zero, zero_add]; ring
  have hbd : ∀ m : ℕ,
      ‖(n : ℝ) ^ 6 * (c (m + 6) * PowerSeries.coeff n (ySeries ^ (2 * (m + 6))))‖ ≤
        Real.exp (n : ℝ) * (|c (m + 6)| * ((2 * ((m + 6 : ℕ) : ℝ)) ^ 6 * (4 : ℝ) ^ (m + 6))) :=
    fun m ↦ by
      rw [Real.norm_eq_abs, show (n : ℝ) ^ 6 *
          (c (m + 6) * PowerSeries.coeff n (ySeries ^ (2 * (m + 6)))) =
          c (m + 6) * ((n : ℝ) ^ 6 * PowerSeries.coeff n (ySeries ^ (2 * (m + 6)))) by ring,
        abs_mul]
      calc |c (m + 6)| * |(n : ℝ) ^ 6 * PowerSeries.coeff n (ySeries ^ (2 * (m + 6)))|
          ≤ |c (m + 6)| *
              (Real.exp (n : ℝ) * ((2 * ((m + 6 : ℕ) : ℝ)) ^ 6 * (4 : ℝ) ^ (m + 6))) := by
            refine mul_le_mul_of_nonneg_left ((abs_coeff_thetaOp_ySeries_pow_le
              (d := 6) (k := 2 * (m + 6)) (n := n) (by omega)).trans_eq ?_) (abs_nonneg _)
            rw [Nat.cast_mul, Nat.cast_ofNat,
              show (2 : ℝ) ^ (2 * (m + 6)) = (4 : ℝ) ^ (m + 6) by rw [pow_mul]; norm_num]
        _ = Real.exp (n : ℝ) *
              (|c (m + 6)| * ((2 * ((m + 6 : ℕ) : ℝ)) ^ 6 * (4 : ℝ) ^ (m + 6))) := by ring
  have htail_norm : Summable (fun m : ℕ ↦
      ‖(n : ℝ) ^ 6 * (c (m + 6) * PowerSeries.coeff n (ySeries ^ (2 * (m + 6))))‖) :=
    ((summable_nat_add_iff 6).mpr hc |>.mul_left (Real.exp (n : ℝ))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hbd
  have hn6_tail : (n : ℝ) ^ 6 * |PowerSeries.coeff n P -
      ∑ m ∈ Finset.Ico 1 6, c m * PowerSeries.coeff n (ySeries ^ (2 * m))| ≤
      Real.exp (n : ℝ) * K := by
    rw [hdiff, ← abs_of_pos (pow_pos hn_pos 6), ← abs_mul, ← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm htail_norm).trans
      ((htail_norm.tsum_le_tsum hbd ((summable_nat_add_iff 6).mpr hc |>.mul_left _)).trans_eq
        tsum_mul_left)
  have hns_nn : 0 ≤ normScale n := by rw [normScale]; positivity
  rw [abs_mul, abs_of_nonneg hns_nn]
  calc normScale n * |PowerSeries.coeff n P -
        ∑ m ∈ Finset.Ico 1 6, c m * PowerSeries.coeff n (ySeries ^ (2 * m))|
      ≤ normScale n * (Real.exp (n : ℝ) * K / (n : ℝ) ^ 6) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ (pow_pos hn_pos 6)).mpr (by linarith)) hns_nn
    _ = (normScale n * Real.exp (n : ℝ)) * K / (n : ℝ) ^ 6 := by ring
    _ ≤ (9 * (n : ℝ) ^ 3) * K / (n : ℝ) ^ 6 := by
        have := normScale_mul_real_exp_le hn; gcongr
    _ = 9 * K / (n : ℝ) ^ 3 := by field_simp

private noncomputable def pProd : ℕ → ℝ → ℝ
  | 0, _ => 1
  | r + 1, x => pProd r x * (1 - (r : ℝ) * x)

private theorem pProd_eq_prod_range (r : ℕ) (x : ℝ) :
    pProd r x = ∏ j ∈ Finset.range r, (1 - (j : ℝ) * x) := by
  induction r with
  | zero => simp [pProd]
  | succ r ih => rw [pProd, Finset.prod_range_succ, ih]

private theorem normScale_mul_coeff_rootedTreeEgf_pow {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    normScale n * PowerSeries.coeff n (rootedTreeEgf ^ r) =
      (n : ℝ) * ((r : ℝ) * pProd r (1 / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod : ∏ j ∈ Finset.range r, ((n : ℝ) - (j : ℝ)) =
      (n : ℝ) ^ r * pProd r (1 / (n : ℝ)) := by
    rw [pProd_eq_prod_range, ← Finset.card_range r, ← Finset.prod_const (b := (n : ℝ)),
      Finset.card_range, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    field_simp [hn_pos.ne']
  have hzn : (n : ℝ) ^ r * (n : ℝ) ^ ((n : ℤ) - (r : ℤ) - 1) / (n : ℝ) ^ ((n : ℤ) - 2) =
      (n : ℝ) := by
    rw [← zpow_natCast, ← zpow_add₀ hn_pos.ne', ← zpow_sub₀ hn_pos.ne']
    have he : ((r : ℤ) + ((n : ℤ) - (r : ℤ) - 1) - ((n : ℤ) - 2)) = 1 := by omega
    rw [he, zpow_one]
  rw [normScale, div_mul_eq_mul_div, factorial_mul_coeff_rootedTreeEgf_pow_of_le hr hrn, hprod]
  calc (r : ℝ) * ((n : ℝ) ^ r * pProd r (1 / (n : ℝ))) *
        (n : ℝ) ^ ((n : ℤ) - (r : ℤ) - 1) / (n : ℝ) ^ ((n : ℤ) - 2)
      = ((n : ℝ) ^ r * (n : ℝ) ^ ((n : ℤ) - (r : ℤ) - 1) / (n : ℝ) ^ ((n : ℤ) - 2)) *
          ((r : ℝ) * pProd r (1 / (n : ℝ))) := by ring
    _ = (n : ℝ) * ((r : ℝ) * pProd r (1 / (n : ℝ))) := by rw [hzn]

private noncomputable def yPoly (k : ℕ) (x : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 k, (-1 : ℝ) ^ r * (k.choose r : ℝ) * (r : ℝ) * pProd r x

private theorem normScale_mul_coeff_ySeries_pow {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    normScale n * PowerSeries.coeff n (ySeries ^ k) = (n : ℝ) * yPoly k (1 / (n : ℝ)) := by
  have hy_pow : ySeries ^ k =
      ∑ r ∈ Finset.range (k + 1),
        PowerSeries.C ((-1 : ℝ) ^ r * (k.choose r : ℝ)) * rootedTreeEgf ^ r := by
    rw [ySeries, sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [one_pow, mul_one, neg_pow, map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [hy_pow, map_sum, Finset.mul_sum, yPoly, Finset.mul_sum]
  have h0 : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [h0, Finset.sum_insert (by simp)]
  have hzero : normScale n * PowerSeries.coeff n
      (PowerSeries.C ((-1 : ℝ) ^ 0 * (k.choose 0 : ℝ)) * rootedTreeEgf ^ 0) = 0 := by
    have hn0 : n ≠ 0 := by omega
    simp [PowerSeries.coeff_one, hn0]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  obtain ⟨hr1, hrk⟩ := Finset.mem_Icc.mp hr
  rw [PowerSeries.coeff_C_mul, mul_left_comm,
    normScale_mul_coeff_rootedTreeEgf_pow hr1 (hrk.trans hkn)]
  ring

private theorem yPoly_two (x : ℝ) : yPoly 2 x = -2 * x := by
  simp [yPoly, Finset.sum_Icc_succ_top, pProd]; ring

private theorem yPoly_four (x : ℝ) : yPoly 4 x = 20 * x ^ 2 - 24 * x ^ 3 := by
  simp [yPoly, Finset.sum_Icc_succ_top, pProd]; norm_num [Nat.choose]; ring

private theorem yPoly_six (x : ℝ) :
    yPoly 6 x = -210 * x ^ 3 + 924 * x ^ 4 - 720 * x ^ 5 := by
  simp [yPoly, Finset.sum_Icc_succ_top, pProd]; norm_num [Nat.choose]; ring

private theorem yPoly_eight (x : ℝ) :
    yPoly 8 x = 2520 * x ^ 4 - 26432 * x ^ 5 + 64224 * x ^ 6 - 40320 * x ^ 7 := by
  simp [yPoly, Finset.sum_Icc_succ_top, pProd]; norm_num [Nat.choose]; ring

private theorem yPoly_ten (x : ℝ) :
    yPoly 10 x =
      -34650 * x ^ 5 + 705320 * x ^ 6 - 3678840 * x ^ 7 + 6636960 * x ^ 8 - 3628800 * x ^ 9 := by
  simp [yPoly, Finset.sum_Icc_succ_top, pProd]; norm_num [Nat.choose]; ring

private theorem evalSeries_unrootedTreeEgf_eq_ySeries {z : ℝ} (hz : |z| ≤ Real.exp (-1)) :
    evalSeries unrootedTreeEgf z = (1 - (evalSeries ySeries z) ^ 2) / 2 := by
  rw [unrootedTreeEgf_def, evalSeries_sub isWNorm_rootedTreeEgf
      (isWNorm_mul (isWNorm_C _) (isWNorm_pow isWNorm_rootedTreeEgf 2)) hz,
    evalSeries_mul (isWNorm_C _) (isWNorm_pow isWNorm_rootedTreeEgf 2) hz, evalSeries_C,
    evalSeries_pow isWNorm_rootedTreeEgf 2 hz, ySeries,
    evalSeries_sub isWNorm_one isWNorm_rootedTreeEgf hz, evalSeries_one]
  ring

private theorem summable_theta6_pow_div_factorial (A r : ℝ) :
    Summable (fun m : ℕ ↦ |A * r ^ m / (m.factorial : ℝ)| * ((2 * (m : ℝ)) ^ 6 * (4 : ℝ) ^ m)) := by
  have hs := (Real.summable_pow_div_factorial (256 * |r|)).mul_left (64 * |A|)
  refine hs.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
  have hm2 : (m : ℝ) ^ 6 ≤ (64 : ℝ) ^ m := by
    have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    calc (m : ℝ) ^ 6 ≤ ((2 : ℝ) ^ m) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 6
      _ = (64 : ℝ) ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg m.factorial : (0 : ℝ) ≤ _)]
  calc |A| * |r| ^ m / (m.factorial : ℝ) * ((2 * (m : ℝ)) ^ 6 * (4 : ℝ) ^ m)
      = 64 * |A| * ((m : ℝ) ^ 6 * (4 : ℝ) ^ m * |r| ^ m / (m.factorial : ℝ)) := by ring
    _ ≤ 64 * |A| * ((64 : ℝ) ^ m * (4 : ℝ) ^ m * |r| ^ m / (m.factorial : ℝ)) := by gcongr
    _ = 64 * |A| * ((256 * |r|) ^ m / (m.factorial : ℝ)) := by
        rw [show (256 * |r|) ^ m = (64 : ℝ) ^ m * (4 : ℝ) ^ m * |r| ^ m by
          rw [← mul_pow, ← mul_pow]; norm_num]

private noncomputable def stepCoeff (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  f m / 2 - if 1 ≤ m then f (m - 1) / 2 else 0

private theorem summable_theta6_stepCoeff {f : ℕ → ℝ}
    (hf : Summable (fun m : ℕ ↦ |f m| * ((2 * (m : ℝ)) ^ 6 * (4 : ℝ) ^ m))) :
    Summable (fun m : ℕ ↦ |stepCoeff f m| * ((2 * (m : ℝ)) ^ 6 * (4 : ℝ) ^ m)) := by
  rw [← summable_nat_add_iff 2]
  refine (((summable_nat_add_iff 2).mpr hf).add
    (((summable_nat_add_iff 1).mpr hf).mul_left 128)).of_nonneg_of_le (fun _ ↦ by positivity)
    fun k ↦ ?_
  have h1 : (2 * ((k + 2 : ℕ) : ℝ)) ≤ 2 * (2 * ((k + 1 : ℕ) : ℝ)) := by push_cast; linarith
  have hp : (2 * ((k + 2 : ℕ) : ℝ)) ^ 6 ≤ 64 * (2 * ((k + 1 : ℕ) : ℝ)) ^ 6 :=
    (pow_le_pow_left₀ (by positivity) h1 6).trans_eq (by rw [mul_pow]; norm_num)
  have h4 : (4 : ℝ) ^ (k + 2) = 4 * (4 : ℝ) ^ (k + 1) := by rw [pow_succ']
  have habs : |stepCoeff f (k + 2)| ≤ |f (k + 2)| / 2 + |f (k + 1)| / 2 := by
    simp only [stepCoeff, show 1 ≤ k + 2 by omega, ↓reduceIte, show k + 2 - 1 = k + 1 by omega]
    exact (abs_sub _ _).trans_eq (by rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
  have hw : (2 * ((k + 2 : ℕ) : ℝ)) ^ 6 * (4 : ℝ) ^ (k + 2) ≤
      256 * ((2 * ((k + 1 : ℕ) : ℝ)) ^ 6 * (4 : ℝ) ^ (k + 1)) := by
    rw [h4]; calc _ ≤ 64 * (2 * ((k + 1 : ℕ) : ℝ)) ^ 6 * (4 * (4 : ℝ) ^ (k + 1)) := by gcongr
      _ = _ := by ring
  calc _ ≤ (|f (k + 2)| / 2 + |f (k + 1)| / 2) *
          ((2 * ((k + 2 : ℕ) : ℝ)) ^ 6 * (4 : ℝ) ^ (k + 2)) :=
        mul_le_mul_of_nonneg_right habs (by positivity)
    _ ≤ |f (k + 2)| * ((2 * ((k + 2 : ℕ) : ℝ)) ^ 6 * (4 : ℝ) ^ (k + 2)) +
          (|f (k + 1)| / 2) * (256 * ((2 * ((k + 1 : ℕ) : ℝ)) ^ 6 * (4 : ℝ) ^ (k + 1))) := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (half_le_self (abs_nonneg _)) (by positivity))
          (mul_le_mul_of_nonneg_left hw (by positivity))
    _ = _ := by ring

private theorem isBigO_inv_poly6 (a3 a4 a5 a6 a7 a8 : ℝ) :
    (fun n : ℕ ↦ a3 / (n : ℝ) ^ 3 + a4 / (n : ℝ) ^ 4 + a5 / (n : ℝ) ^ 5 +
        a6 / (n : ℝ) ^ 6 + a7 / (n : ℝ) ^ 7 + a8 / (n : ℝ) ^ 8) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) :=
  (((((isBigO_inv_pow_single a3 (by omega)).add (isBigO_inv_pow_single a4 (by omega))).add
    (isBigO_inv_pow_single a5 (by omega))).add (isBigO_inv_pow_single a6 (by omega))).add
    (isBigO_inv_pow_single a7 (by omega))).add (isBigO_inv_pow_single a8 (by omega))

private theorem normScale_sub_lead_isBigO {P : ℝ⟦X⟧} (hP : IsWNorm P) (c : ℕ → ℝ)
    (hc : Summable (fun m : ℕ ↦ |c m| * ((2 * (m : ℝ)) ^ 6 * (4 : ℝ) ^ m)))
    (heval : ∀ z ∈ Set.Ioo 0 (Real.exp (-1)),
      evalSeries P z = ∑' m : ℕ, c m * (evalSeries ySeries z) ^ (2 * m)) :
    (fun n : ℕ ↦ normScale n * PowerSeries.coeff n P -
        ((-2 * c 1) + (20 * c 2) / (n : ℝ) + (-24 * c 2 - 210 * c 3) / (n : ℝ) ^ 2)) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) := by
  have hbase := normScale_sub_trunc_isBigO hP c hc heval
  have h1 : (fun n : ℕ ↦ normScale n * PowerSeries.coeff n P -
      (c 1 * (-2) + c 2 * (20 / (n : ℝ) - 24 / (n : ℝ) ^ 2) +
        c 3 * (-210 / (n : ℝ) ^ 2 + 924 / (n : ℝ) ^ 3 - 720 / (n : ℝ) ^ 4) +
        c 4 * (2520 / (n : ℝ) ^ 3 - 26432 / (n : ℝ) ^ 4 + 64224 / (n : ℝ) ^ 5 -
          40320 / (n : ℝ) ^ 6) +
        c 5 * (-34650 / (n : ℝ) ^ 4 + 705320 / (n : ℝ) ^ 5 - 3678840 / (n : ℝ) ^ 6 +
          6636960 / (n : ℝ) ^ 7 - 3628800 / (n : ℝ) ^ 8))) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) := by
    refine hbase.congr' (eventually_atTop.mpr ⟨10, fun n hn ↦ ?_⟩) EventuallyEq.rfl
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    dsimp only
    rw [mul_sub, Finset.mul_sum]
    simp only [Finset.sum_Ico_succ_top (by decide : 1 ≤ 1),
      Finset.sum_Ico_succ_top (by decide : 1 ≤ 2), Finset.sum_Ico_succ_top (by decide : 1 ≤ 3),
      Finset.sum_Ico_succ_top (by decide : 1 ≤ 4), Finset.sum_Ico_succ_top (by decide : 1 ≤ 5),
      Finset.Ico_self, Finset.sum_empty, zero_add]
    have hp2 : normScale n * PowerSeries.coeff n (ySeries ^ 2) = -2 := by
      rw [normScale_mul_coeff_ySeries_pow (by omega) (by omega), yPoly_two]; field_simp
    have hp4 : normScale n * PowerSeries.coeff n (ySeries ^ 4) =
        20 / (n : ℝ) - 24 / (n : ℝ) ^ 2 := by
      rw [normScale_mul_coeff_ySeries_pow (by omega) (by omega), yPoly_four]; field_simp
    have hp6 : normScale n * PowerSeries.coeff n (ySeries ^ 6) =
        -210 / (n : ℝ) ^ 2 + 924 / (n : ℝ) ^ 3 - 720 / (n : ℝ) ^ 4 := by
      rw [normScale_mul_coeff_ySeries_pow (by omega) (by omega), yPoly_six]; field_simp
    have hp8 : normScale n * PowerSeries.coeff n (ySeries ^ 8) =
        2520 / (n : ℝ) ^ 3 - 26432 / (n : ℝ) ^ 4 + 64224 / (n : ℝ) ^ 5 -
          40320 / (n : ℝ) ^ 6 := by
      rw [normScale_mul_coeff_ySeries_pow (by omega) (by omega), yPoly_eight]; field_simp
    have hp10 : normScale n * PowerSeries.coeff n (ySeries ^ 10) =
        -34650 / (n : ℝ) ^ 4 + 705320 / (n : ℝ) ^ 5 - 3678840 / (n : ℝ) ^ 6 +
          6636960 / (n : ℝ) ^ 7 - 3628800 / (n : ℝ) ^ 8 := by
      rw [normScale_mul_coeff_ySeries_pow (by omega) (by omega), yPoly_ten]; field_simp
    rw [mul_left_comm _ (c 1), mul_left_comm _ (c 2), mul_left_comm _ (c 3),
      mul_left_comm _ (c 4), mul_left_comm _ (c 5), hp2, hp4, hp6, hp8, hp10]
  have h2 : (fun n : ℕ ↦
      (c 1 * (-2) + c 2 * (20 / (n : ℝ) - 24 / (n : ℝ) ^ 2) +
        c 3 * (-210 / (n : ℝ) ^ 2 + 924 / (n : ℝ) ^ 3 - 720 / (n : ℝ) ^ 4) +
        c 4 * (2520 / (n : ℝ) ^ 3 - 26432 / (n : ℝ) ^ 4 + 64224 / (n : ℝ) ^ 5 -
          40320 / (n : ℝ) ^ 6) +
        c 5 * (-34650 / (n : ℝ) ^ 4 + 705320 / (n : ℝ) ^ 5 - 3678840 / (n : ℝ) ^ 6 +
          6636960 / (n : ℝ) ^ 7 - 3628800 / (n : ℝ) ^ 8)) -
      ((-2 * c 1) + (20 * c 2) / (n : ℝ) + (-24 * c 2 - 210 * c 3) / (n : ℝ) ^ 2)) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) := by
    refine (isBigO_inv_poly6 (924 * c 3 + 2520 * c 4) (-720 * c 3 - 26432 * c 4 - 34650 * c 5)
      (64224 * c 4 + 705320 * c 5) (-40320 * c 4 - 3678840 * c 5) (6636960 * c 5)
      (-3628800 * c 5)).congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) EventuallyEq.rfl
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp; ring
  simpa only [sub_add_sub_cancel] using h1.add h2

private theorem normScale_mul_coeff_forestEgf (n : ℕ) :
    normScale n * PowerSeries.coeff n forestEgf = normForestCount n := by
  rw [normScale, coeff_forestEgf, normForestCount_def]
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

private theorem evalSeries_evalY_bivariateForestEgf_eq_tsum (u : ℝ) {z : ℝ}
    (hz : z ∈ Set.Ioo 0 (Real.exp (-1))) :
    evalSeries (PowerSeries.evalY u bivariateForestEgf) z =
      ∑' m : ℕ, (Real.exp (u / 2) * (-u / 2) ^ m / (m.factorial : ℝ)) *
        (evalSeries ySeries z) ^ (2 * m) := by
  have hz_abs : |z| ≤ Real.exp (-1) := by rw [abs_of_pos hz.1]; exact hz.2.le
  rw [evalY_bivariateForestEgf, evalSeries_exp_subst (by simp)
      (isWNorm_mul (isWNorm_C u) isWNorm_unrootedTreeEgf) hz_abs,
    evalSeries_mul (isWNorm_C u) isWNorm_unrootedTreeEgf hz_abs, evalSeries_C,
    evalSeries_unrootedTreeEgf_eq_ySeries hz_abs]
  have hexp_split : Real.exp (u * ((1 - (evalSeries ySeries z) ^ 2) / 2)) =
      Real.exp (u / 2) * Real.exp (-(u / 2) * (evalSeries ySeries z) ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split]; conv_lhs => arg 2; rw [real_exp_eq_tsum]
  rw [← tsum_mul_left]
  congr 1; funext m
  rw [mul_pow, pow_mul, show -(u / 2) = -u / 2 by ring]; ring

private theorem isWNorm_evalY_bivariateForestEgf (u : ℝ) :
    IsWNorm (PowerSeries.evalY u bivariateForestEgf) := by
  rw [evalY_bivariateForestEgf]
  exact isWNorm_exp_subst (by simp) (isWNorm_mul (isWNorm_C u) isWNorm_unrootedTreeEgf)

private theorem tsum_half_one_sub_sq_mul (d : ℕ → ℝ) (y : ℝ)
    (hd : Summable fun m : ℕ ↦ d m * y ^ (2 * m)) :
    Summable (fun m : ℕ ↦ stepCoeff d m * y ^ (2 * m)) ∧
      ((1 - y ^ 2) / 2) * ∑' m : ℕ, d m * y ^ (2 * m) =
        ∑' m : ℕ, stepCoeff d m * y ^ (2 * m) := by
  have hs0 : Summable fun m : ℕ ↦ (d m / 2) * y ^ (2 * m) :=
    (hd.mul_left (1 / 2 : ℝ)).congr fun m ↦ by ring
  have hs1 : Summable fun m : ℕ ↦ (if 1 ≤ m then d (m - 1) / 2 else 0) * y ^ (2 * m) := by
    rw [← summable_nat_add_iff 1]
    refine (hd.mul_left (y ^ 2 / 2)).congr fun m ↦ ?_
    simp only [show 1 ≤ m + 1 by omega, ↓reduceIte, Nat.add_sub_cancel, mul_add, pow_add]; ring
  refine ⟨(hs0.sub hs1).congr fun m ↦ by simp [stepCoeff, sub_mul], ?_⟩
  have hts1 : (∑' m : ℕ, (if 1 ≤ m then d (m - 1) / 2 else 0) * y ^ (2 * m)) =
      (y ^ 2 / 2) * ∑' m : ℕ, d m * y ^ (2 * m) := by
    rw [hs1.tsum_eq_zero_add]
    simp only [show ¬ 1 ≤ 0 by omega, ↓reduceIte, zero_mul, zero_add,
      show ∀ m, 1 ≤ m + 1 by omega, Nat.add_sub_cancel, ← tsum_mul_left]
    congr 1; funext m; rw [mul_add, pow_add]; ring
  have hhalf : (∑' m : ℕ, (d m / 2) * y ^ (2 * m)) = (1 / 2 : ℝ) * ∑' m : ℕ, d m * y ^ (2 * m) := by
    rw [← tsum_mul_left]; congr 1; funext m; ring
  rw [show ((1 - y ^ 2) / 2) * ∑' m : ℕ, d m * y ^ (2 * m) =
      (1 / 2 : ℝ) * (∑' m : ℕ, d m * y ^ (2 * m)) -
      (y ^ 2 / 2) * ∑' m : ℕ, d m * y ^ (2 * m) by ring,
    ← hhalf, ← hts1, ← hs0.tsum_sub hs1]
  congr 1; funext m; simp only [stepCoeff]; ring

private theorem isBigO_div_asymptotic {f g P Q R : ℕ → ℝ} {k m : ℕ} {c : ℝ}
    (hc : 0 < c) (hm : m ≤ k)
    (hf : (fun n ↦ f n - P n) =O[atTop] fun n ↦ 1 / (n : ℝ) ^ k)
    (hg : (fun n ↦ g n - Q n) =O[atTop] fun n ↦ 1 / (n : ℝ) ^ k)
    (hR : R =O[atTop] fun _ : ℕ ↦ (1 : ℝ))
    (halg : (fun n ↦ P n - R n * Q n) =O[atTop] fun n ↦ 1 / (n : ℝ) ^ k)
    (hg_ge : ∀ᶠ n : ℕ in atTop, c / (n : ℝ) ^ m ≤ |g n|) :
    (fun n ↦ f n / g n - R n) =O[atTop] (fun n ↦ 1 / (n : ℝ) ^ (k - m)) := by
  have hnum : (fun n ↦ f n - R n * g n) =O[atTop] fun n ↦ 1 / (n : ℝ) ^ k := by
    have hRg := (hR.mul hg).congr' EventuallyEq.rfl (eventually_atTop.mpr ⟨1, fun _ _ ↦ one_mul _⟩)
    exact ((hf.sub hRg).add halg).congr' (eventually_atTop.mpr ⟨1, fun _ _ ↦ by ring⟩)
      EventuallyEq.rfl
  refine (isBigO_div_of_ge g hc hm hnum hg_ge).congr' ?_ EventuallyEq.rfl
  filter_upwards [hg_ge, eventually_ge_atTop 1] with n hgn hn1
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hg0 : g n ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hgn)
  field_simp

/-- Asymptotic expansion $a_n = \sqrt{e}\bigl(1 + \frac{5}{2n} + \frac{11}{8n^2}\bigr) +
O(n^{-3})$ of the normalised forest count $a_n = A(n) / n^{n-2}$ (`\label{rem:tight}`). -/
theorem normForestCount_asymptotic :
    (fun n : ℕ ↦ normForestCount n -
        Real.sqrt (Real.exp 1) * (1 + 5 / (2 * (n : ℝ)) + 11 / (8 * (n : ℝ) ^ 2))) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) := by
  let c : ℕ → ℝ := fun m ↦ Real.sqrt (Real.exp 1) * (-1 / 2 : ℝ) ^ m / (m.factorial : ℝ)
  have hlead := normScale_sub_lead_isBigO isWNorm_forestEgf c
    (summable_theta6_pow_div_factorial (Real.sqrt (Real.exp 1)) (-1 / 2)) fun z hz ↦ by
    rw [← evalY_one_bivariateForestEgf]
    simpa [c, ← sqrt_exp_one] using (evalSeries_evalY_bivariateForestEgf_eq_tsum 1 hz).trans
      (by congr 1; funext m; rw [← sqrt_exp_one])
  refine hlead.congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩) EventuallyEq.rfl
  have hc1 : c 1 = -Real.sqrt (Real.exp 1) / 2 := by simp [c]; ring
  have hc2 : c 2 = Real.sqrt (Real.exp 1) / 8 := by simp [c]; norm_num; ring
  have hc3 : c 3 = -Real.sqrt (Real.exp 1) / 48 := by simp [c]; norm_num; ring
  dsimp only; rw [normScale_mul_coeff_forestEgf, hc1, hc2, hc3]; ring

/-- Limit $a_n \to \sqrt{e}$ as $n \to \infty$ (`\label{rem:tight}`). -/
theorem tendsto_normForestCount : Tendsto normForestCount atTop (𝓝 (Real.sqrt (Real.exp 1))) := by
  refine tendsto_of_sub_isBigO_inv_pow (k := 1) le_rfl ?_
  have h1 := normForestCount_asymptotic.trans (isBigO_inv_pow_mono (j := 1) (k := 3) (by omega))
  have h2 := ((isBigO_inv_pow_single (5 / 2 * Real.sqrt (Real.exp 1)) (j := 1) (k := 1) le_rfl).add
    (isBigO_inv_pow_single (11 / 8 * Real.sqrt (Real.exp 1)) (j := 1) (k := 2) (by omega)))
  refine (h1.add h2).congr' (eventually_atTop.mpr ⟨1, fun _ _ ↦ by ring⟩)
    (eventually_atTop.mpr ⟨1, fun _ _ ↦ by simp⟩)

private theorem normForestCount_eventually_ge_one :
    ∀ᶠ n in atTop, (1 : ℝ) ≤ |normForestCount n| := by
  have ht := tendsto_normForestCount.eventually (Ioi_mem_nhds
    (show (1 : ℝ) < Real.sqrt (Real.exp 1) by
    rw [Real.lt_sqrt (by norm_num)]; norm_num))
  filter_upwards [ht] with n hn
  rw [abs_of_pos (by linarith)]; exact hn.le

private theorem normScale_unrootedTreeEgf_mul_forestEgf_asymptotic :
    (fun n : ℕ ↦ normForestCount n * meanComp n -
        Real.sqrt (Real.exp 1) * (3 / 2 + 25 / (4 * (n : ℝ)) + 125 / (16 * (n : ℝ) ^ 2))) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) := by
  let d : ℕ → ℝ := fun m ↦ Real.sqrt (Real.exp 1) * (-1 / 2 : ℝ) ^ m / (m.factorial : ℝ)
  have hd_t := summable_theta6_pow_div_factorial (Real.sqrt (Real.exp 1)) (-1 / 2)
  have heval : ∀ z ∈ Set.Ioo 0 (Real.exp (-1)),
      evalSeries (unrootedTreeEgf * forestEgf) z =
        ∑' m : ℕ, stepCoeff d m * (evalSeries ySeries z) ^ (2 * m) := fun z hz ↦ by
    have hz_abs : |z| ≤ Real.exp (-1) := by rw [abs_of_pos hz.1]; exact hz.2.le
    rw [evalSeries_mul isWNorm_unrootedTreeEgf isWNorm_forestEgf hz_abs,
      evalSeries_unrootedTreeEgf_eq_ySeries hz_abs, ← evalY_one_bivariateForestEgf,
      evalSeries_evalY_bivariateForestEgf_eq_tsum 1 hz]
    have hF : (∑' m : ℕ, Real.exp (1 / 2) * (-1 / 2 : ℝ) ^ m / (m.factorial : ℝ) *
        (evalSeries ySeries z) ^ (2 * m)) = ∑' m : ℕ, d m * (evalSeries ySeries z) ^ (2 * m) := by
      congr 1; funext m; rw [← sqrt_exp_one]
    rw [hF]
    exact (tsum_half_one_sub_sq_mul d _ <|
      (Real.summable_pow_div_factorial ((-1 / 2 : ℝ) * (evalSeries ySeries z) ^ 2) |>.mul_left
        (Real.sqrt (Real.exp 1))).congr fun m ↦ by simp [d, mul_pow, pow_mul]; ring).2
  have hlead := normScale_sub_lead_isBigO isWNorm_unrootedTreeEgf_mul_forestEgf (stepCoeff d)
    (summable_theta6_stepCoeff hd_t) heval
  refine hlead.congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩) EventuallyEq.rfl
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hA : (forestCount n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (forestCount_ne_zero n)
  have hlhs : normScale n * PowerSeries.coeff n (unrootedTreeEgf * forestEgf) =
      normForestCount n * meanComp n := by
    rw [normScale, coeff_unrootedTreeEgf_mul_forestEgf, normForestCount_def, meanComp_eq_div]
    field_simp
  have hc1 : stepCoeff d 1 = -3 / 4 * Real.sqrt (Real.exp 1) := by
    simp [stepCoeff, d]; norm_num; ring
  have hc2 : stepCoeff d 2 = 5 / 16 * Real.sqrt (Real.exp 1) := by
    simp [stepCoeff, d]; norm_num; ring
  have hc3 : stepCoeff d 3 = -7 / 96 * Real.sqrt (Real.exp 1) := by
    simp [stepCoeff, d]; norm_num; ring
  dsimp only; rw [hlhs, hc1, hc2, hc3]; ring

/-- Three-term asymptotic expansion
$\mathbf{E}[c_n] = \frac{3}{2} + \frac{5}{2n} - \frac{1}{2n^2} + O(n^{-3})$. -/
theorem meanComp_asymptotic_three :
    (fun n : ℕ ↦ meanComp n - (3 / 2 + 5 / (2 * (n : ℝ)) - 1 / (2 * (n : ℝ) ^ 2))) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) := by
  have hR := isBigO_one_of_eq3 (3 / 2) (5 / 2) (-1 / 2)
    (f := fun n : ℕ ↦ 3 / 2 + 5 / (2 * (n : ℝ)) - 1 / (2 * (n : ℝ) ^ 2))
    fun n _ hn0 ↦ by field_simp; ring
  have halg := isBigO_inv_of_eq2 3 3 4 le_rfl (by omega)
    (-35 / 16 * Real.sqrt (Real.exp 1)) (11 / 16 * Real.sqrt (Real.exp 1))
    (f := fun n : ℕ ↦
      Real.sqrt (Real.exp 1) * (3 / 2 + 25 / (4 * (n : ℝ)) + 125 / (16 * (n : ℝ) ^ 2)) -
      (3 / 2 + 5 / (2 * (n : ℝ)) - 1 / (2 * (n : ℝ) ^ 2)) *
        (Real.sqrt (Real.exp 1) * (1 + 5 / (2 * (n : ℝ)) + 11 / (8 * (n : ℝ) ^ 2))))
    fun n _ hn0 ↦ by field_simp; ring
  refine (isBigO_div_asymptotic (k := 3) (m := 0) one_pos (by omega)
    normScale_unrootedTreeEgf_mul_forestEgf_asymptotic normForestCount_asymptotic hR halg
    (by simpa using normForestCount_eventually_ge_one)).congr' ?_
    (eventually_atTop.mpr ⟨1, fun _ _ ↦ by simp⟩)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [mul_div_cancel_left₀ _ (normForestCount_pos hn).ne']

/-- Two-term asymptotic expansion $\mathbf{E}[c_n] = \frac{3}{2} + \frac{5}{2n} + O(n^{-2})$. -/
theorem meanComp_asymptotic :
    (fun n : ℕ ↦ meanComp n - (3 / 2 + 5 / (2 * (n : ℝ)))) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
  ((meanComp_asymptotic_three.trans (isBigO_inv_pow_mono (j := 2) (k := 3) (by omega))).add
    (isBigO_inv_pow_single (-1 / 2) (j := 2) (k := 2) le_rfl)).congr'
    (eventually_atTop.mpr ⟨1, fun _ _ ↦ by ring⟩) EventuallyEq.rfl

/-- Limit $\mathbf{E}[c_n] \to \frac{3}{2}$ as $n \to \infty$ (`\label{rem:tight}`). -/
private theorem meanComp_sub_three_halves_isBigO :
    (fun n : ℕ ↦ meanComp n - 3 / 2) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) :=
  ((meanComp_asymptotic.trans (isBigO_inv_pow_mono (j := 1) (k := 2) (by omega))).add
    (isBigO_inv_pow_single (5 / 2) (j := 1) (k := 1) le_rfl)).congr'
    (eventually_atTop.mpr ⟨1, fun _ _ ↦ by ring⟩)
    (eventually_atTop.mpr ⟨1, fun _ _ ↦ by simp⟩)

/-- Limit $\mathbf{E}[c_n] \to \frac{3}{2}$ as $n \to \infty$ (`\label{rem:tight}`). -/
theorem tendsto_meanComp : Tendsto meanComp atTop (𝓝 (3 / 2)) :=
  tendsto_of_sub_isBigO_inv_pow (k := 1) le_rfl (by simpa using meanComp_sub_three_halves_isBigO)

private theorem normScale_unrootedTreeEgf_sq_mul_forestEgf_asymptotic :
    (fun n : ℕ ↦ normForestCount n * (secondMomentComp n - meanComp n) -
        Real.sqrt (Real.exp 1) * (5 / 4 + 85 / (8 * (n : ℝ)))) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) := by
  let d0 : ℕ → ℝ := fun m ↦ Real.sqrt (Real.exp 1) * (-1 / 2 : ℝ) ^ m / (m.factorial : ℝ)
  let c1 := stepCoeff d0
  let c := stepCoeff c1
  have hd0_t := summable_theta6_pow_div_factorial (Real.sqrt (Real.exp 1)) (-1 / 2)
  have heval : ∀ z ∈ Set.Ioo 0 (Real.exp (-1)),
      evalSeries (unrootedTreeEgf ^ 2 * forestEgf) z =
        ∑' m : ℕ, c m * (evalSeries ySeries z) ^ (2 * m) := fun z hz ↦ by
    have hz_abs : |z| ≤ Real.exp (-1) := by rw [abs_of_pos hz.1]; exact hz.2.le
    rw [evalSeries_mul (isWNorm_pow isWNorm_unrootedTreeEgf 2) isWNorm_forestEgf hz_abs,
      evalSeries_pow isWNorm_unrootedTreeEgf 2 hz_abs, evalSeries_unrootedTreeEgf_eq_ySeries hz_abs,
      ← evalY_one_bivariateForestEgf, evalSeries_evalY_bivariateForestEgf_eq_tsum 1 hz]
    have hF : (∑' m : ℕ, Real.exp (1 / 2) * (-1 / 2 : ℝ) ^ m / (m.factorial : ℝ) *
        (evalSeries ySeries z) ^ (2 * m)) = ∑' m : ℕ, d0 m * (evalSeries ySeries z) ^ (2 * m) := by
      congr 1; funext m; rw [← sqrt_exp_one]
    have hd0 : Summable fun m ↦ d0 m * (evalSeries ySeries z) ^ (2 * m) :=
      (Real.summable_pow_div_factorial ((-1 / 2 : ℝ) * (evalSeries ySeries z) ^ 2) |>.mul_left
        (Real.sqrt (Real.exp 1))).congr fun m ↦ by simp [d0, mul_pow, pow_mul]; ring
    have h1 := tsum_half_one_sub_sq_mul d0 (evalSeries ySeries z) hd0
    have h2 := tsum_half_one_sub_sq_mul c1 (evalSeries ySeries z) h1.1
    rw [hF, pow_two, mul_assoc, h1.2, h2.2]
  have hlead := (normScale_sub_lead_isBigO isWNorm_unrootedTreeEgf_sq_mul_forestEgf c
    (summable_theta6_stepCoeff (summable_theta6_stepCoeff hd0_t)) heval).trans
    (isBigO_inv_pow_mono (j := 2) (k := 3) (by omega))
  refine (hlead.add (isBigO_inv_pow_single (-24 * c 2 - 210 * c 3) (j := 2) (k := 2) le_rfl)).congr'
    (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩) EventuallyEq.rfl
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hA : (forestCount n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (forestCount_ne_zero n)
  have hlhs : normScale n * PowerSeries.coeff n (unrootedTreeEgf ^ 2 * forestEgf) =
      normForestCount n * (secondMomentComp n - meanComp n) := by
    rw [normScale, coeff_unrootedTreeEgf_sq_mul_forestEgf, normForestCount_def,
      secondMomentComp_eq_div, meanComp_eq_div]
    field_simp; ring
  have hc1' : c 1 = -5 / 8 * Real.sqrt (Real.exp 1) := by
    simp [c, c1, stepCoeff, d0]; norm_num; ring
  have hc2' : c 2 = 17 / 32 * Real.sqrt (Real.exp 1) := by
    simp [c, c1, stepCoeff, d0]; norm_num; ring
  dsimp only; rw [hlhs, hc1', hc2']; ring

/-- Asymptotic expansion $\mathbf{E}[c_n^2] = \frac{11}{4} + O(n^{-1})$. -/
theorem secondMomentComp_asymptotic :
    (fun n : ℕ ↦ secondMomentComp n - 11 / 4) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  have hR := isBigO_one_of_eq3 (5 / 4) 0 0 (f := fun _ : ℕ ↦ (5 / 4 : ℝ))
    fun _ _ _ ↦ by simp
  have halg1 := isBigO_inv_of_eq2 1 1 2 le_rfl (by omega)
    (15 / 2 * Real.sqrt (Real.exp 1)) (-55 / 32 * Real.sqrt (Real.exp 1))
    (f := fun n : ℕ ↦ Real.sqrt (Real.exp 1) * (5 / 4 + 85 / (8 * (n : ℝ))) - (5 / 4) *
      (Real.sqrt (Real.exp 1) * (1 + 5 / (2 * (n : ℝ)) + 11 / (8 * (n : ℝ) ^ 2))))
    fun n _ hn0 ↦ by field_simp; ring
  have hsub : (fun n : ℕ ↦ secondMomentComp n - meanComp n - 5 / 4) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ)) :=
    (isBigO_div_asymptotic (k := 1) (m := 0) one_pos (by omega)
      (normScale_unrootedTreeEgf_sq_mul_forestEgf_asymptotic.trans
        (isBigO_inv_pow_mono (j := 1) (k := 2) (by omega)))
      (normForestCount_asymptotic.trans (isBigO_inv_pow_mono (j := 1) (k := 3) (by omega)))
      hR halg1 (by simpa using normForestCount_eventually_ge_one)).congr'
      (eventually_atTop.mpr ⟨1, fun n hn ↦ by
        dsimp only; rw [mul_div_cancel_left₀ _ (normForestCount_pos hn).ne']⟩)
      (eventually_atTop.mpr ⟨1, fun _ _ ↦ by simp⟩)
  exact (hsub.add meanComp_sub_three_halves_isBigO).congr'
    (eventually_atTop.mpr ⟨1, fun _ _ ↦ by ring⟩) EventuallyEq.rfl

/-- Limit $\mathbf{E}[c_n^2] \to \frac{11}{4}$ as $n \to \infty$ (`\label{rem:tight}`). -/
theorem tendsto_secondMomentComp : Tendsto secondMomentComp atTop (𝓝 (11 / 4)) :=
  tendsto_of_sub_isBigO_inv_pow (k := 1) le_rfl (by simpa using secondMomentComp_asymptotic)

/-- Limit $\mathrm{Var}(c_n) \to \frac{1}{2}$ as $n \to \infty$ (`\label{rem:tight}`). -/
theorem tendsto_forestVar_compCount :
    Tendsto (fun n ↦ forestVar n (fun F ↦ (compCount F : ℝ))) atTop (𝓝 (1 / 2)) := by
  simp_rw [forestVar_compCount_eq]
  convert tendsto_secondMomentComp.sub (tendsto_meanComp.pow 2) using 1
  norm_num

/-- Limiting probability generating function $\mathbf{E}[u^{c_n}] =
\frac{[X^n]\exp(u U(X))}{[X^n]\exp(U(X))} \to u \exp\bigl(\frac{u - 1}{2}\bigr)$ for every
real parameter $u$ (`\label{rem:tight}`). -/
theorem tendsto_evalY_bivariateForestEgf_div (u : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        PowerSeries.coeff n (PowerSeries.evalY u bivariateForestEgf) /
          PowerSeries.coeff n forestEgf)
      atTop (𝓝 (u * Real.exp ((u - 1) / 2))) := by
  let c : ℕ → ℝ := fun m ↦ Real.exp (u / 2) * (-u / 2) ^ m / (m.factorial : ℝ)
  have hlead := (normScale_sub_lead_isBigO (isWNorm_evalY_bivariateForestEgf u) c
    (summable_theta6_pow_div_factorial (Real.exp (u / 2)) (-u / 2))
    (fun z hz ↦ evalSeries_evalY_bivariateForestEgf_eq_tsum u hz)).trans
    (isBigO_inv_pow_mono (j := 1) (k := 3) (by omega))
  have hdrop := (isBigO_inv_pow_single (20 * c 2) (j := 1) (k := 1) le_rfl).add
    (isBigO_inv_pow_single (-24 * c 2 - 210 * c 3) (j := 1) (k := 2) (by omega))
  have hc1 : -2 * c 1 = u * Real.exp (u / 2) := by simp [c]; ring
  have hnum : Tendsto (fun n : ℕ ↦
      normScale n * PowerSeries.coeff n (PowerSeries.evalY u bivariateForestEgf))
      atTop (𝓝 (u * Real.exp (u / 2))) := by
    refine tendsto_of_sub_isBigO_inv_pow (k := 1) le_rfl ?_
    refine (hlead.add hdrop).congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
      (eventually_atTop.mpr ⟨1, fun _ _ ↦ by simp⟩)
    rw [← hc1]; ring
  have hratio : Tendsto (fun n : ℕ ↦
      (normScale n * PowerSeries.coeff n (PowerSeries.evalY u bivariateForestEgf)) /
        normForestCount n)
      atTop (𝓝 ((u * Real.exp (u / 2)) / Real.sqrt (Real.exp 1))) :=
    hnum.div tendsto_normForestCount (Real.sqrt_ne_zero'.mpr (Real.exp_pos 1))
  have hlim : (u * Real.exp (u / 2)) / Real.sqrt (Real.exp 1) = u * Real.exp ((u - 1) / 2) := by
    rw [sqrt_exp_one, mul_div_assoc, ← Real.exp_sub]; congr 2; ring
  rw [hlim] at hratio
  refine hratio.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  rw [← normScale_mul_coeff_forestEgf n]
  have hns : normScale n ≠ 0 := by
    rw [normScale]; exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      (zpow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
  field_simp

/-- Tail-elimination limiting calculation in Remark 5.5 (`\label{rem:tight}`). -/
theorem remark_tight_tail_elimination (M' : ℝ) :
    ((1 / Real.sqrt (Real.exp 1)) *
        (∑' j : ℕ, (if 1 ≤ j then forestEgfTerm j * (meanComp j - M') else 0) - M') +
        (M' + 1) * (3 / 2) = 2 + M' / 2) ∧
      (2 + M' / 2 ≤ 299 / 100 ↔ M' ≤ 198 / 100) := by
  have hsum1 := hasSum_forestEgfTerm_mul_meanComp.sub (hasSum_forestEgfTerm.mul_right M')
  have h0 := (hasSum_nat_add_iff' (f := fun j ↦
    forestEgfTerm j * meanComp j - forestEgfTerm j * M') 1).mpr hsum1
  simp only [Finset.sum_range_one, forestEgfTerm_zero, meanComp_zero, mul_zero, one_mul,
    zero_sub] at h0
  have h0' : HasSum (fun n : ℕ ↦
      if 1 ≤ n + 1 then forestEgfTerm (n + 1) * (meanComp (n + 1) - M') else 0)
      (Real.sqrt (Real.exp 1) / 2 - Real.sqrt (Real.exp 1) * M' - -M') :=
    h0.congr_fun fun m ↦ by simp [mul_sub]
  have hsum_pos : HasSum (fun j : ℕ ↦ if 1 ≤ j then forestEgfTerm j * (meanComp j - M') else 0)
      (Real.sqrt (Real.exp 1) / 2 - Real.sqrt (Real.exp 1) * M' + M') := by
    have h := (hasSum_nat_add_iff' 1 (f := fun j ↦
      if 1 ≤ j then forestEgfTerm j * (meanComp j - M') else 0)).mp (by
      simpa [Finset.sum_range_one] using h0')
    convert h using 1
  have hsq : Real.sqrt (Real.exp 1) ≠ 0 := (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne'
  rw [hsum_pos.tsum_eq]
  refine ⟨by field_simp; ring, by constructor <;> intro h <;> linarith⟩

/-- Asymptotic expansion $\mathbf{E}[D_n] = 5n - 14 + O(n^{-1})$. -/
theorem meanDegSq_asymptotic :
    (fun n : ℕ ↦ meanDegSq n - (5 * (n : ℝ) - 14)) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  have hlin : (fun n : ℕ ↦ -(2 * (n : ℝ) + 6)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
    Asymptotics.isBigO_iff.mpr ⟨8, eventually_atTop.mpr ⟨1, fun n hn ↦ by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : 0 < 2 * (n : ℝ) + 6),
        Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (n : ℝ))]
      linarith⟩⟩
  have hmul : (fun n : ℕ ↦ -(2 * (n : ℝ) + 6) *
      (meanComp n - (3 / 2 + 5 / (2 * (n : ℝ)) - 1 / (2 * (n : ℝ) ^ 2)))) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ)) :=
    ((hlin.mul meanComp_asymptotic_three).congr' EventuallyEq.rfl
      (eventually_atTop.mpr ⟨1, fun n hn ↦ by
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        change (n : ℝ) * (1 / (n : ℝ) ^ 3) = 1 / (n : ℝ) ^ 2
        field_simp⟩)).trans ((isBigO_inv_pow_mono (j := 1) (k := 2) (by omega)).congr'
        EventuallyEq.rfl (eventually_atTop.mpr ⟨1, fun _ _ ↦ by simp⟩))
  have hrest : (fun n : ℕ ↦
      (8 * (n : ℝ) - (2 * (n : ℝ) + 6) * (3 / 2 + 5 / (2 * (n : ℝ)) - 1 / (2 * (n : ℝ) ^ 2))) -
      (5 * (n : ℝ) - 14)) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) :=
    ((isBigO_inv_pow_single (-14 : ℝ) (j := 1) (k := 1) le_rfl).add
      (isBigO_inv_pow_single (3 : ℝ) (j := 1) (k := 2) (by omega))).congr'
      (eventually_atTop.mpr ⟨1, fun n hn ↦ by
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        dsimp only; field_simp; ring⟩) (eventually_atTop.mpr ⟨1, fun _ _ ↦ by simp⟩)
  refine (hmul.add hrest).congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    (eventually_atTop.mpr ⟨1, fun _ _ ↦ by simp⟩)
  dsimp only; rw [meanDegSq_eq_of_meanComp hn]; ring

/-- Asymptotic expansion $\Delta(n) = 1 + O(n^{-1})$. -/
theorem disjointDelta_asymptotic :
    (fun n : ℕ ↦ disjointDelta n - 1) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  have hmean_sq : (fun n : ℕ ↦ (meanComp n) ^ 2 - 9 / 4) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) :=
    (meanComp_sub_three_halves_isBigO.mul
      ((tendsto_meanComp.add_const (3 / 2)).isBigO_one ℝ)).congr'
      (eventually_atTop.mpr ⟨1, fun _ _ ↦ by ring⟩) (eventually_atTop.mpr ⟨1, fun _ _ ↦ by simp⟩)
  have hrem : (fun n : ℕ ↦ deltaRem n (meanComp n)) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) := by
    have hbd := (tendsto_meanComp.eventually (Icc_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2)
      (by norm_num : (3 / 2 : ℝ) < 2))).and (eventually_ge_atTop 2)
    refine Asymptotics.isBigO_iff.mpr ⟨44, ?_⟩
    filter_upwards [hbd] with n ⟨⟨h1, h2⟩, hn2⟩
    have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (deltaRem_pos hn2 h1),
      abs_of_pos (by positivity : 0 < 1 / (n : ℝ))]
    refine (deltaRem_le hn2 h1 h2).trans ?_
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) - 1)]
    nlinarith [show (n : ℝ) * (1 / (n : ℝ)) = 1 by field_simp]
  refine ((((meanDegSq_asymptotic.add
    (meanComp_sub_three_halves_isBigO.const_mul_left 9)).add hmean_sq).sub
    secondMomentComp_asymptotic).sub hrem).congr' ?_ (eventually_atTop.mpr ⟨1, fun _ _ ↦ by ring⟩)
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [disjointDelta_eq_comp_moments hn]; ring

/-- Limit $\Delta(n) \to 1$ as $n \to \infty$. -/
theorem tendsto_disjointDelta : Tendsto disjointDelta atTop (𝓝 1) :=
  tendsto_of_sub_isBigO_inv_pow (k := 1) le_rfl (by simpa using disjointDelta_asymptotic)

/-! ### Part 4: Observation 1.4 (`obs:rate`) Asymptotic Inclusion and Pair Rates -/

private theorem cast_choose_two (n : ℕ) :
    (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rcases n with _ | k
  · simp
  · have h := congrArg (Nat.cast (R := ℝ)) (two_mul_edgeCount_top (k + 1))
    rw [edgeCount_top, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.add_sub_cancel] at h
    push_cast at h ⊢; linarith

/-- Asymptotic expansion of the single-edge inclusion probability
$\mathbf{P}(e \in F_n) = \frac{2}{n} - \frac{1}{n^2} - \frac{6}{n^3} + O(n^{-4})$. -/
theorem edgeProb_asymptotic :
    (fun n : ℕ ↦ (edgeForestCount n : ℝ) / (forestCount n : ℝ) -
        (2 / (n : ℝ) - 1 / (n : ℝ) ^ 2 - 6 / (n : ℝ) ^ 3)) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 4) := by
  have hf : (fun n : ℕ ↦ ((n : ℝ) - meanComp n) / (n : ℝ) ^ 2 -
      (1 / (n : ℝ) - 3 / (2 * (n : ℝ) ^ 2) - 5 / (2 * (n : ℝ) ^ 3) +
        1 / (2 * (n : ℝ) ^ 4))) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 5) := by
    have hm := meanComp_asymptotic_three.neg_left.mul
      (isBigO_inv_pow_single (1 : ℝ) (j := 2) (k := 2) le_rfl)
    refine hm.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    · have hn0 : (n : ℝ) ≠ 0 := by positivity
      dsimp only; field_simp; ring
    · have hn0 : (n : ℝ) ≠ 0 := by positivity
      dsimp only; field_simp
  have hg : (fun n : ℕ ↦ (n.choose 2 : ℝ) / (n : ℝ) ^ 2 - (1 / 2 - 1 / (2 * (n : ℝ)))) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 5) := by
    refine (Asymptotics.isBigO_zero _ atTop).congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      EventuallyEq.rfl
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    dsimp only; rw [cast_choose_two]; field_simp; ring
  have hR : (fun n : ℕ ↦ 2 / (n : ℝ) - 1 / (n : ℝ) ^ 2 - 6 / (n : ℝ) ^ 3) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) :=
    (isBigO_inv_of_eq3 0 1 2 3 (by omega) (by omega) (by omega) 2 (-1) (-6)
      fun _ _ _ ↦ by ring).congr' EventuallyEq.rfl (eventually_atTop.mpr ⟨1, fun _ _ ↦ by simp⟩)
  have halg : (fun n : ℕ ↦
      (1 / (n : ℝ) - 3 / (2 * (n : ℝ) ^ 2) - 5 / (2 * (n : ℝ) ^ 3) + 1 / (2 * (n : ℝ) ^ 4)) -
      (2 / (n : ℝ) - 1 / (n : ℝ) ^ 2 - 6 / (n : ℝ) ^ 3) *
        (1 / 2 - 1 / (2 * (n : ℝ)))) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 4) :=
    (isBigO_inv_pow_single (-5 / 2 : ℝ) (j := 4) (k := 4) le_rfl).congr'
      (eventually_atTop.mpr ⟨1, fun n hn ↦ by
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        dsimp only; field_simp; ring⟩) EventuallyEq.rfl
  have hg_ge : ∀ᶠ n : ℕ in atTop, (1 / 4 : ℝ) / (n : ℝ) ^ 0 ≤ |(n.choose 2 : ℝ) / (n : ℝ) ^ 2| := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [pow_zero, div_one, abs_div, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_pos (by positivity : 0 < (n : ℝ) ^ 2), cast_choose_two,
      le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
    nlinarith
  have hdiv := isBigO_div_asymptotic (k := 4) (m := 0) (by norm_num) (by omega)
    (hf.trans (isBigO_inv_pow_mono (j := 4) (k := 5) (by omega)))
    (hg.trans (isBigO_inv_pow_mono (j := 4) (k := 5) (by omega))) hR halg hg_ge
  refine hdiv.congr' ?_ (eventually_atTop.mpr ⟨1, fun _ _ ↦ by simp⟩)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [edgeForestCount_div_forestCount_eq hn]; field_simp

/-- Asymptotic expansion of the product of marginal edge probabilities
$\mathbf{P}(e_1 \in F_n)\mathbf{P}(e_2 \in F_n) = 4n^{-2} - 4n^{-3} - 23n^{-4} + O(n^{-5})$. -/
theorem edgeProb_mul_asymptotic :
    (fun n : ℕ ↦ ((edgeForestCount n : ℝ) / (forestCount n : ℝ)) ^ 2 -
        (4 / (n : ℝ) ^ 2 - 4 / (n : ℝ) ^ 3 - 23 / (n : ℝ) ^ 4)) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 5) := by
  let p1 : ℕ → ℝ := fun n ↦ 2 / (n : ℝ) - 1 / (n : ℝ) ^ 2 - 6 / (n : ℝ) ^ 3
  have hp1 : p1 =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) :=
    (isBigO_inv_of_eq3 1 1 2 3 le_rfl (by omega) (by omega) 2 (-1) (-6)
      fun _ _ _ ↦ by simp [p1]; ring).congr' EventuallyEq.rfl
      (eventually_atTop.mpr ⟨1, fun _ _ ↦ by simp⟩)
  have hfac : (fun n : ℕ ↦ (edgeForestCount n : ℝ) / (forestCount n : ℝ) + p1 n) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ)) :=
    ((edgeProb_asymptotic.trans ((isBigO_inv_pow_mono (j := 1) (k := 4) (by omega)).congr'
      EventuallyEq.rfl (eventually_atTop.mpr ⟨1, fun _ _ ↦ by simp⟩))).add
      (hp1.const_mul_left 2)).congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ by
        dsimp only [p1]; ring⟩) EventuallyEq.rfl
  have hsq : (fun n : ℕ ↦
      ((edgeForestCount n : ℝ) / (forestCount n : ℝ)) ^ 2 - (p1 n) ^ 2) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 5) :=
    (edgeProb_asymptotic.mul hfac).congr' (eventually_atTop.mpr ⟨1, fun _ _ ↦ by ring⟩)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ by
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp⟩)
  have hpoly := isBigO_inv_of_eq2 5 5 6 le_rfl (by omega) (12 : ℝ) 36
    (f := fun n : ℕ ↦ (p1 n) ^ 2 - (4 / (n : ℝ) ^ 2 - 4 / (n : ℝ) ^ 3 - 23 / (n : ℝ) ^ 4))
    fun n _ hn0 ↦ by simp only [p1]; field_simp; ring
  exact (hsq.add hpoly).congr' (eventually_atTop.mpr ⟨1, fun _ _ ↦ by ring⟩) EventuallyEq.rfl

/-- Asymptotic expansion on any two non-diagonal edges $e_1, e_2 \in E(K_n)$
(`Observation 1.4`). -/
theorem forestProb_edge_mul_asymptotic (e₁ e₂ : ∀ n : ℕ, Sym2 (Fin n))
    (he₁ : ∀ᶠ n in atTop, e₁ n ∈ (⊤ : SimpleGraph (Fin n)).edgeSet)
    (he₂ : ∀ᶠ n in atTop, e₂ n ∈ (⊤ : SimpleGraph (Fin n)).edgeSet) :
    (fun n : ℕ ↦ forestProb n (fun F ↦ e₁ n ∈ F.edgeSet) *
        forestProb n (fun F ↦ e₂ n ∈ F.edgeSet) -
        (4 / (n : ℝ) ^ 2 - 4 / (n : ℝ) ^ 3 - 23 / (n : ℝ) ^ 4)) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 5) := by
  refine edgeProb_mul_asymptotic.congr' ?_ EventuallyEq.rfl
  filter_upwards [he₁, he₂] with n h1 h2
  rw [forestProb_mem_edgeSet, forestProb_mem_edgeSet,
    forestsWithEdge_eq_edgeForestCount h1, forestsWithEdge_eq_edgeForestCount h2, sq]

/-- Asymptotic expansion of the disjoint-pair joint inclusion probability
$\mathbf{P}_{\mathrm{dis}}(e_1, e_2 \in F_n) = 4n^{-2} - 4n^{-3} - 27n^{-4} + O(n^{-5})$. -/
theorem disjointProb_asymptotic :
    (fun n : ℕ ↦ (disForestCount n : ℝ) / (forestCount n : ℝ) -
        (4 / (n : ℝ) ^ 2 - 4 / (n : ℝ) ^ 3 - 27 / (n : ℝ) ^ 4)) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 5) := by
  have hfall_ge : ∀ᶠ n : ℕ in atTop,
      (1 / 8 : ℝ) / (n : ℝ) ^ 0 ≤
        |((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / (n : ℝ) ^ 3| := by
    filter_upwards [eventually_ge_atTop 6] with n hn
    have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [pow_zero, div_one, abs_of_pos (by
      have : 0 < (n : ℝ) - 1 := by linarith
      have : 0 < (n : ℝ) - 2 := by linarith
      have : 0 < (n : ℝ) - 3 := by linarith
      positivity), le_div_iff₀ (by positivity)]
    nlinarith [show 0 ≤ ((n : ℝ) - 6) * (n : ℝ) ^ 2 by positivity]
  have hgap : (fun n : ℕ ↦
      ((edgeForestCount n : ℝ) / (forestCount n : ℝ)) ^ 2 -
        (disForestCount n : ℝ) / (forestCount n : ℝ) - 4 / (n : ℝ) ^ 4) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 5) := by
    have hnum : (fun n : ℕ ↦ 4 * disjointDelta n / (n : ℝ) ^ 4 - 4 / (n : ℝ) ^ 4) =O[atTop]
        (fun n : ℕ ↦ 1 / (n : ℝ) ^ 5) :=
      ((disjointDelta_asymptotic.const_mul_left 4).mul
        (isBigO_inv_pow_single (1 : ℝ) (j := 4) (k := 4) le_rfl)).congr'
        (eventually_atTop.mpr ⟨1, fun n hn ↦ by
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          dsimp only; field_simp⟩)
        (eventually_atTop.mpr ⟨1, fun n hn ↦ by
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          field_simp⟩)
    have hR4' : (fun n : ℕ ↦ 4 / (n : ℝ) ^ 4) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 4) :=
      isBigO_inv_pow_single 4 (j := 4) (k := 4) le_rfl
    have hg1 : (fun n : ℕ ↦
        ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / (n : ℝ) ^ 3 - 1) =O[atTop]
        (fun n : ℕ ↦ 1 / (n : ℝ)) :=
      (isBigO_inv_of_eq3 1 1 2 3 le_rfl (by omega) (by omega) (-6 : ℝ) 11 (-6)
        fun n _ hn0 ↦ by field_simp; ring).congr' EventuallyEq.rfl
        (eventually_atTop.mpr ⟨1, fun _ _ ↦ by simp⟩)
    have hR_hg1 : (fun n : ℕ ↦ (4 / (n : ℝ) ^ 4) *
        (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / (n : ℝ) ^ 3 - 1)) =O[atTop]
        (fun n : ℕ ↦ 1 / (n : ℝ) ^ 5) :=
      (hR4'.mul hg1).congr' EventuallyEq.rfl (eventually_atTop.mpr ⟨1, fun n hn ↦ by
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp⟩)
    have hnum_full : (fun n : ℕ ↦ (4 * disjointDelta n / (n : ℝ) ^ 4) -
        (4 / (n : ℝ) ^ 4) * (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / (n : ℝ) ^ 3)) =O[atTop]
        (fun n : ℕ ↦ 1 / (n : ℝ) ^ 5) :=
      (hnum.sub hR_hg1).congr' (eventually_atTop.mpr ⟨1, fun _ _ ↦ by ring⟩) EventuallyEq.rfl
    refine (isBigO_div_of_ge (fun n ↦ ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / (n : ℝ) ^ 3)
      (k := 5) (m := 0) (by norm_num) (by omega) hnum_full hfall_ge).congr' ?_
      (eventually_atTop.mpr ⟨1, fun _ _ ↦ by simp⟩)
    filter_upwards [eventually_ge_atTop 4] with n hn
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hA : (forestCount n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (forestCount_ne_zero n)
    have hfg : disjointDelta n = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
        (((edgeForestCount n : ℝ) / (forestCount n : ℝ)) ^ 2 -
          (disForestCount n : ℝ) / (forestCount n : ℝ)) / 4 := by
      have h := four_mul_disjointDelta_mul_sq hn
      field_simp at h ⊢; linarith
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
    have hn3 : (n : ℝ) - 3 ≠ 0 := by linarith
    rw [hfg]; field_simp
  refine (edgeProb_mul_asymptotic.sub hgap).congr'
    (eventually_atTop.mpr ⟨1, fun _ _ ↦ by ring⟩) EventuallyEq.rfl

/-- Joint inclusion asymptotic on any vertex-disjoint edge pair `e₁, e₂` of $K_n$. -/
theorem forestProb_disjoint_asymptotic (e₁ e₂ : ∀ n : ℕ, Sym2 (Fin n))
    (hdis : ∀ᶠ n in atTop, IsDisjointEdgePair (e₁ n) (e₂ n)) :
    (fun n : ℕ ↦ forestProb n (fun F ↦ e₁ n ∈ F.edgeSet ∧ e₂ n ∈ F.edgeSet) -
        (4 / (n : ℝ) ^ 2 - 4 / (n : ℝ) ^ 3 - 27 / (n : ℝ) ^ 4)) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 5) := by
  refine disjointProb_asymptotic.congr' ?_ EventuallyEq.rfl
  filter_upwards [hdis] with n h
  rw [forestProb_mem_edgeSet_pair, h.forestsWithPair_eq]

private theorem edgeProb_sq_eventually_ge :
    ∀ᶠ n : ℕ in atTop, (1 : ℝ) / (n : ℝ) ^ 2 ≤
      |((edgeForestCount n : ℝ) / (forestCount n : ℝ)) ^ 2| := by
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) * ((edgeForestCount n : ℝ) / (forestCount n : ℝ)))
      atTop (𝓝 2) := by
    have hdiff : (fun n : ℕ ↦
        (n : ℝ) * ((edgeForestCount n : ℝ) / (forestCount n : ℝ)) - 2) =O[atTop]
        (fun n : ℕ ↦ 1 / (n : ℝ)) := by
      have hm : (fun n : ℕ ↦ (n : ℝ) * ((edgeForestCount n : ℝ) / (forestCount n : ℝ) -
          (2 / (n : ℝ) - 1 / (n : ℝ) ^ 2 - 6 / (n : ℝ) ^ 3))) =O[atTop]
          (fun n : ℕ ↦ 1 / (n : ℝ)) :=
        ((edgeProb_asymptotic.trans (isBigO_inv_pow_mono (j := 2) (k := 4) (by omega))).mul
          (Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop)).congr'
          (eventually_atTop.mpr ⟨1, fun _ _ ↦ by dsimp only; ring⟩)
          (eventually_atTop.mpr ⟨1, fun n hn ↦ by
            have hn0 : (n : ℝ) ≠ 0 := by positivity
            change (1 / (n : ℝ) ^ 2) * (n : ℝ) = 1 / (n : ℝ)
            field_simp⟩)
      have hp :
          (fun n : ℕ ↦ (n : ℝ) * (2 / (n : ℝ) - 1 / (n : ℝ) ^ 2 - 6 / (n : ℝ) ^ 3) - 2) =O[atTop]
          (fun n : ℕ ↦ 1 / (n : ℝ)) :=
        ((isBigO_inv_pow_single (-1 : ℝ) (j := 1) (k := 1) le_rfl).add
          (isBigO_inv_pow_single (-6 : ℝ) (j := 1) (k := 2) (by omega))).congr'
          (eventually_atTop.mpr ⟨1, fun n hn ↦ by
            have hn0 : (n : ℝ) ≠ 0 := by positivity
            dsimp only; field_simp; ring⟩) (eventually_atTop.mpr ⟨1, fun _ _ ↦ by simp⟩)
      exact (hm.add hp).congr' (eventually_atTop.mpr ⟨1, fun _ _ ↦ by dsimp only; ring⟩)
        EventuallyEq.rfl
    exact tendsto_of_sub_isBigO_inv_pow (k := 1) le_rfl (by simpa using hdiff)
  filter_upwards [ht.eventually (Ici_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hpos : 0 ≤ (edgeForestCount n : ℝ) / (forestCount n : ℝ) := by positivity
  rw [abs_of_nonneg (sq_nonneg _), show (1 : ℝ) / (n : ℝ) ^ 2 = (1 / (n : ℝ)) ^ 2 by ring]
  exact sq_le_sq' (by nlinarith [div_pos one_pos hn0]) ((div_le_iff₀ hn0).mpr (by linarith))

/-- Disjoint-pair correlation ratio
$\frac{\mathbf{P}_{\mathrm{dis}}(e_1, e_2 \in F_n)}{\mathbf{P}(e \in F_n)^2} =
1 - n^{-2} + O(n^{-3})$. -/
theorem disjointRatio_asymptotic :
    (fun n : ℕ ↦ ((disForestCount n : ℝ) / (forestCount n : ℝ)) /
        (((edgeForestCount n : ℝ) / (forestCount n : ℝ)) ^ 2) - (1 - 1 / (n : ℝ) ^ 2)) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) := by
  have hR := isBigO_one_of_eq3 1 0 (-1) (f := fun n : ℕ ↦ 1 - 1 / (n : ℝ) ^ 2)
    fun _ _ _ ↦ by ring
  have halg := isBigO_inv_of_eq2 5 5 6 le_rfl (by omega) (-4 : ℝ) (-23)
    (f := fun n : ℕ ↦ (4 / (n : ℝ) ^ 2 - 4 / (n : ℝ) ^ 3 - 27 / (n : ℝ) ^ 4) -
      (1 - 1 / (n : ℝ) ^ 2) * (4 / (n : ℝ) ^ 2 - 4 / (n : ℝ) ^ 3 - 23 / (n : ℝ) ^ 4))
    fun n _ hn0 ↦ by field_simp; ring
  exact (isBigO_div_asymptotic (k := 5) (m := 2) one_pos (by omega)
    disjointProb_asymptotic edgeProb_mul_asymptotic hR halg edgeProb_sq_eventually_ge).congr'
    EventuallyEq.rfl (eventually_atTop.mpr ⟨1, fun _ _ ↦ rfl⟩)

/-- Limit of the disjoint-pair correlation ratio $\to 1$ as $n \to \infty$. -/
theorem tendsto_disjointRatio :
    Tendsto (fun n : ℕ ↦ ((disForestCount n : ℝ) / (forestCount n : ℝ)) /
      (((edgeForestCount n : ℝ) / (forestCount n : ℝ)) ^ 2)) atTop (𝓝 1) :=
  tendsto_of_sub_isBigO_inv_pow (k := 2) (by omega)
    (((disjointRatio_asymptotic.trans (isBigO_inv_pow_mono (j := 2) (k := 3) (by omega))).add
      (isBigO_inv_pow_single (-1 : ℝ) (j := 2) (k := 2) le_rfl)).congr'
      (eventually_atTop.mpr ⟨1, fun _ _ ↦ by ring⟩) EventuallyEq.rfl)

/-- Asymptotic expansion of the adjacent-pair joint inclusion probability
$\mathbf{P}_{\mathrm{adj}}(e_1, e_2 \in F_n) = 3n^{-2} + O(n^{-3})$. -/
theorem adjacentProb_asymptotic :
    (fun n : ℕ ↦ (adjForestCount n : ℝ) / (forestCount n : ℝ) - 3 / (n : ℝ) ^ 2) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) := by
  have hD1 := meanDegSq_asymptotic.trans
    ((isBigO_inv_pow_mono (j := 0) (k := 1) (by omega)).congr'
      (eventually_atTop.mpr ⟨1, fun _ _ ↦ by simp⟩) EventuallyEq.rfl)
  have hm1 := (meanComp_sub_three_halves_isBigO.const_mul_left 2).trans
    ((isBigO_inv_pow_mono (j := 0) (k := 1) (by omega)).congr'
      (eventually_atTop.mpr ⟨1, fun _ _ ↦ by simp⟩) EventuallyEq.rfl)
  have hrest := isBigO_one_of_eq3 (-2 : ℝ) (-6) 0 (f := fun n : ℕ ↦ -2 + (-6 : ℝ) / (n : ℝ))
    fun _ _ _ ↦ by ring
  have h_O1 : (fun n : ℕ ↦ (meanDegSq n - 2 * meanEdge n) -
      ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) * (3 / (n : ℝ) ^ 2)) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) :=
    ((hD1.add hm1).add (hrest.congr' EventuallyEq.rfl
      (eventually_atTop.mpr ⟨1, fun _ _ ↦ by simp⟩))).congr'
      (eventually_atTop.mpr ⟨1, fun n hn ↦ by
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        dsimp only; rw [meanEdge_eq]; field_simp; ring⟩)
      (eventually_atTop.mpr ⟨1, fun _ _ ↦ by simp⟩)
  have hnum : (fun n : ℕ ↦
      (meanDegSq n - 2 * meanEdge n) / (n : ℝ) ^ 3 -
        (((n : ℝ) - 1) * ((n : ℝ) - 2) / (n : ℝ) ^ 2) * (3 / (n : ℝ) ^ 2)) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) :=
    (h_O1.mul (isBigO_inv_pow_single (1 : ℝ) (j := 3) (k := 3) le_rfl)).congr'
      (eventually_atTop.mpr ⟨1, fun n hn ↦ by
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        dsimp only; field_simp⟩)
      (eventually_atTop.mpr ⟨1, fun _ _ ↦ by simp⟩)
  have hden_ge : ∀ᶠ n : ℕ in atTop,
      (1 / 4 : ℝ) / (n : ℝ) ^ 0 ≤ |((n : ℝ) - 1) * ((n : ℝ) - 2) / (n : ℝ) ^ 2| := by
    filter_upwards [eventually_ge_atTop 4] with n hn
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [pow_zero, div_one, abs_of_pos (by
      have : 0 < (n : ℝ) - 1 := by linarith
      have : 0 < (n : ℝ) - 2 := by linarith
      positivity), le_div_iff₀ (by positivity)]
    nlinarith [show 0 ≤ ((n : ℝ) - 4) * (n : ℝ) by positivity]
  refine (isBigO_div_of_ge (fun n ↦ ((n : ℝ) - 1) * ((n : ℝ) - 2) / (n : ℝ) ^ 2)
    (k := 3) (m := 0) (by norm_num) (by omega) hnum hden_ge).congr' ?_
    (eventually_atTop.mpr ⟨1, fun _ _ ↦ by simp⟩)
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  rw [← moment_adj hn]; field_simp

/-- Adjacent-pair asymptotic on any adjacent edge pair `e₁, e₂` of $K_n$. -/
theorem forestProb_adjacent_asymptotic (e₁ e₂ : ∀ n : ℕ, Sym2 (Fin n))
    (hadj : ∀ᶠ n in atTop, IsAdjacentEdgePair (e₁ n) (e₂ n)) :
    (fun n : ℕ ↦ forestProb n (fun F ↦ e₁ n ∈ F.edgeSet ∧ e₂ n ∈ F.edgeSet) -
        3 / (n : ℝ) ^ 2) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) := by
  refine adjacentProb_asymptotic.congr' ?_ EventuallyEq.rfl
  filter_upwards [hadj] with n h
  rw [forestProb_mem_edgeSet_pair, h.forestsWithPair_eq]

/-- Adjacent-pair correlation ratio
$\frac{\mathbf{P}_{\mathrm{adj}}(e_1, e_2 \in F_n)}{\mathbf{P}(e \in F_n)^2} =
\frac{3}{4} + O(n^{-1})$. -/
theorem adjacentRatio_asymptotic :
    (fun n : ℕ ↦ ((adjForestCount n : ℝ) / (forestCount n : ℝ)) /
        (((edgeForestCount n : ℝ) / (forestCount n : ℝ)) ^ 2) - 3 / 4) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  have hR := isBigO_one_of_eq3 (3 / 4 : ℝ) 0 0 (f := fun _ : ℕ ↦ (3 / 4 : ℝ))
    fun _ _ _ ↦ by simp
  have halg := isBigO_inv_of_eq2 3 3 4 le_rfl (by omega) (3 : ℝ) (69 / 4)
    (f := fun n : ℕ ↦ (3 / (n : ℝ) ^ 2) -
      (3 / 4) * (4 / (n : ℝ) ^ 2 - 4 / (n : ℝ) ^ 3 - 23 / (n : ℝ) ^ 4))
    fun n _ hn0 ↦ by field_simp; ring
  exact (isBigO_div_asymptotic (k := 3) (m := 2) one_pos (by omega)
    adjacentProb_asymptotic
    (edgeProb_mul_asymptotic.trans (isBigO_inv_pow_mono (j := 3) (k := 5) (by omega)))
    hR halg edgeProb_sq_eventually_ge).congr'
    EventuallyEq.rfl (eventually_atTop.mpr ⟨1, fun _ _ ↦ by simp⟩)

/-- Limit of the adjacent-pair correlation ratio $\to \frac{3}{4}$ as $n \to \infty$
(`\label{obs:rate}`). -/
theorem tendsto_adjacentRatio :
    Tendsto (fun n : ℕ ↦ ((adjForestCount n : ℝ) / (forestCount n : ℝ)) /
      (((edgeForestCount n : ℝ) / (forestCount n : ℝ)) ^ 2)) atTop (𝓝 (3 / 4)) :=
  tendsto_of_sub_isBigO_inv_pow (k := 1) le_rfl (by simpa using adjacentRatio_asymptotic)

end Papers.arxiv_2609_26134
