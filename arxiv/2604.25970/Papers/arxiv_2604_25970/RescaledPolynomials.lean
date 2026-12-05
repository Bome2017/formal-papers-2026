module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Ramsès Talla Waffo, "Right edge rates
   of the zeros of $\widetildeΞ_n$ and $\widetildeΛ_n$", arXiv:2604.25970 (v1),
   https://arxiv.org/abs/2604.25970. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25970.EulerianPolynomials
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Möbius Transformation, Smallest-Root Bounds, and Rescaled Polynomials

This module formalizes:
1. The Möbius transformation $z = -(1 - \sqrt{x}) / (1 + \sqrt{x})$ and its inverse
   $x = ((1 - a)/(1 + a))^2$, together with Lemma 1.1 (Eq. (1.1)) showing
   $1 - x = 4a / (1 + a)^2 \sim 4a$ as $a \to 0^+$.
2. Lemma 1.2 (Eq. (1.2)), bounding the smallest-magnitude negative zero $-a_1$ of a
   real polynomial $P(z) = 1 + c_1 z + \cdots + c_d z^d$ with all negative real zeros via
   $1 / c_1 \le a_1 \le d / c_1$ and $\log a_1 = -\log c_1 + O(\log d)$.
3. The polynomial families $\Xi_n, \Lambda_n, \widetilde{\Xi}_n, \widetilde{\Lambda}_n$ in
   $\mathbb{R}[X]$ and their explicit Eulerian representations Eqs. (0.1), (0.2), and (0.3).

## Main declarations

* `Papers.arxiv_2604_25970.mobiusTransform`, `Papers.arxiv_2604_25970.invMobiusTransform`:
  forward and inverse Möbius maps between $(0, 1)$ and $(-\infty, 0)$.
* `Papers.arxiv_2604_25970.mobiusTransform_spec`,
  `Papers.arxiv_2604_25970.one_sub_invMobiusTransform`,
  `Papers.arxiv_2604_25970.one_sub_invMobiusTransform_isEquivalent`: Lemma 1.1 (Eq. (1.1)).
* `Papers.arxiv_2604_25970.first_coeff_root_bounds`,
  `Papers.arxiv_2604_25970.first_coeff_root_log_bounds`,
  `Papers.arxiv_2604_25970.first_coeff_root_log_isBigO`: Lemma 1.2 (Eq. (1.2)).
* `Papers.arxiv_2604_25970.xiPoly`, `Papers.arxiv_2604_25970.lambdaPoly`,
  `Papers.arxiv_2604_25970.xiTildePoly`, `Papers.arxiv_2604_25970.lambdaTildePoly`:
  the polynomial families $\Xi_n, \Lambda_n, \widetilde{\Xi}_n, \widetilde{\Lambda}_n$.
* `Papers.arxiv_2604_25970.xiPoly_eval`, `Papers.arxiv_2604_25970.lambdaPoly_eval`,
  `Papers.arxiv_2604_25970.xiTildePoly_eval`, `Papers.arxiv_2604_25970.lambdaTildePoly_eval`:
  the defining identities Eqs. (0.1), (0.2), and (0.3).

## Source correspondence

- `article5.tex` (`arXiv:2604.25970v1`):
  - Introduction, Eqs. (0.1)–(0.3):
    `xiPoly`, `lambdaPoly`, `xiTildePoly`, `lambdaTildePoly`, `xiPoly_eval`, `lambdaPoly_eval`,
    `xiTildePoly_eval`, `lambdaTildePoly_eval`.
  - Section 1, Lemma 1.1 (Eq. (1.1)): `mobiusTransform_spec`,
    `one_sub_invMobiusTransform`, `one_sub_invMobiusTransform_isEquivalent`.
  - Section 1, Lemma 1.2 (Eq. (1.2)): `first_coeff_root_bounds`,
    `first_coeff_root_log_bounds`, `first_coeff_root_log_isBigO`.
-/

public section

open scoped Polynomial Asymptotics Topology
open Filter

namespace Papers.arxiv_2604_25970

/-! ### Lemma 1.1: Möbius transformation -/

section Mobius

/-- The Möbius map $z = -(1 - \sqrt{x}) / (1 + \sqrt{x})$ mapping $(0, 1)$ onto $(-\infty, 0)$. -/
noncomputable def mobiusTransform (x : ℝ) : ℝ :=
  -(1 - Real.sqrt x) / (1 + Real.sqrt x)

/-- Definitional formula for `mobiusTransform`. -/
theorem mobiusTransform_def (x : ℝ) :
    mobiusTransform x = -(1 - Real.sqrt x) / (1 + Real.sqrt x) :=
  mobiusTransform.eq_1 x

/-- The inverse Möbius map $x = ((1 - a) / (1 + a))^2$ mapping $(0, \infty)$ onto $(0, 1)$ (and
$(0, 1)$ onto $(0, 1)$). -/
noncomputable def invMobiusTransform (a : ℝ) : ℝ :=
  ((1 - a) / (1 + a)) ^ 2

/-- Definitional formula for `invMobiusTransform`. -/
theorem invMobiusTransform_def (a : ℝ) :
    invMobiusTransform a = ((1 - a) / (1 + a)) ^ 2 :=
  invMobiusTransform.eq_1 a

/-- Identity $1 - ((1 - a)/(1 + a))^2 = 4a / (1 + a)^2$ for all $a \ne -1$. -/
theorem one_sub_invMobiusTransform {a : ℝ} (ha : a ≠ -1) :
    1 - invMobiusTransform a = 4 * a / (1 + a) ^ 2 := by
  have h1a : 1 + a ≠ 0 := by intro h; apply ha; linarith
  rw [invMobiusTransform_def]
  field_simp [h1a]
  ring

/-- For every $x \in (0, 1)$, setting $a = (1 - \sqrt{x})/(1 + \sqrt{x})$ gives $a \in (0, 1)$,
$z = -a$, $x = ((1 - a)/(1 + a))^2$, and $1 - x = 4a / (1 + a)^2$. -/
theorem mobiusTransform_spec {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    let a := (1 - Real.sqrt x) / (1 + Real.sqrt x)
    0 < a ∧ a < 1 ∧ mobiusTransform x = -a ∧ invMobiusTransform a = x ∧
      1 - x = 4 * a / (1 + a) ^ 2 := by
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsq_lt : Real.sqrt x < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hx0.le hx1
  have hden : 0 < 1 + Real.sqrt x := by linarith
  set a := (1 - Real.sqrt x) / (1 + Real.sqrt x)
  have ha0 : 0 < a := div_pos (by linarith) hden
  have ha1 : a < 1 := by
    rw [div_lt_one hden]
    linarith
  have hmob : mobiusTransform x = -a := by
    rw [mobiusTransform_def]
    ring
  have hsqrt_eq : (1 - a) / (1 + a) = Real.sqrt x := by
    have h1a : 1 + a ≠ 0 := by linarith
    dsimp only [a]
    field_simp [hden.ne', h1a]
    ring
  have hinv : invMobiusTransform a = x := by
    rw [invMobiusTransform_def, hsqrt_eq, Real.sq_sqrt hx0.le]
  have hone_sub : 1 - x = 4 * a / (1 + a) ^ 2 := by
    rw [← hinv]
    exact one_sub_invMobiusTransform (by linarith)
  exact ⟨ha0, ha1, hmob, hinv, hone_sub⟩

/-- For any $a > 0$ with $a \ne 1$, `invMobiusTransform a ∈ (0, 1)`. -/
theorem invMobiusTransform_mem_Ioo {a : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1) :
    invMobiusTransform a ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1a : 0 < 1 + a := by linarith
  refine ⟨?_, ?_⟩
  · rw [invMobiusTransform_def]
    exact sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr (Ne.symm ha1)) h1a.ne')
  · rw [← sub_pos, one_sub_invMobiusTransform (by linarith)]
    exact div_pos (by linarith) (sq_pos_of_pos h1a)

/-- For $a \in (0, 1)$, `mobiusTransform (invMobiusTransform a) = -a`. -/
theorem mobiusTransform_invMobiusTransform {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    mobiusTransform (invMobiusTransform a) = -a := by
  have h1a : 0 < 1 + a := by linarith
  have hsqrt : Real.sqrt (invMobiusTransform a) = (1 - a) / (1 + a) := by
    rw [invMobiusTransform_def, Real.sqrt_sq (div_nonneg (by linarith) h1a.le)]
  rw [mobiusTransform_def, hsqrt]
  field_simp [h1a.ne']
  ring

/-- Strict monotonicity of `mobiusTransform` on `(0, 1)`: as $x \to 1^-$, $z \to 0^-$. -/
theorem strictMonoOn_mobiusTransform : StrictMonoOn mobiusTransform (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy.1
  have hsxy : Real.sqrt x < Real.sqrt y := Real.sqrt_lt_sqrt hx.1.le hxy
  have hdx : 0 < 1 + Real.sqrt x := by linarith
  have hdy : 0 < 1 + Real.sqrt y := by linarith
  rw [mobiusTransform_def, mobiusTransform_def, div_lt_div_iff₀ hdx hdy]
  have h_id1 : -(1 - Real.sqrt x) * (1 + Real.sqrt y) =
      -1 + Real.sqrt x - Real.sqrt y + Real.sqrt x * Real.sqrt y := by ring
  have h_id2 : -(1 - Real.sqrt y) * (1 + Real.sqrt x) =
      -1 + Real.sqrt y - Real.sqrt x + Real.sqrt x * Real.sqrt y := by ring
  rw [h_id1, h_id2]
  linarith

/-- **Lemma 1.1 (asymptotic part)** (Section 1):
$1 - ((1 - a)/(1 + a))^2 \sim 4a$ as $a \to 0^+$. -/
theorem one_sub_invMobiusTransform_isEquivalent :
    (fun a : ℝ ↦ 1 - invMobiusTransform a) ~[nhdsWithin 0 (Set.Ioi 0)] (fun a : ℝ ↦ 4 * a) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hcont : ContinuousAt (fun a : ℝ ↦ (1 + a)⁻¹ ^ 2) 0 := by
      refine ContinuousAt.pow ?_ 2
      exact (continuousAt_const.add continuousAt_id).inv₀ (by norm_num)
    have ht : Tendsto (fun a : ℝ ↦ (1 + a)⁻¹ ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha_pos : (0 : ℝ) < a := ha
    have ha0 : a ≠ 0 := ne_of_gt ha_pos
    have ha1 : a ≠ -1 := by linarith
    rw [Pi.div_apply, one_sub_invMobiusTransform ha1]
    field_simp [ha0]
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact mul_ne_zero (by norm_num) (ne_of_gt (ha : (0 : ℝ) < a))

end Mobius

/-! ### Lemma 1.2: Smallest negative root vs first coefficient -/

section FirstCoeffRoot

private lemma coeff_one_prod_one_add_C_mul_X {ι : Type*} (s : Finset ι) (b : ι → ℝ) :
    (∏ i ∈ s, (1 + Polynomial.C (b i) * Polynomial.X)).coeff 1 = ∑ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [Nat.sub_zero, Nat.sub_self, zero_add, Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, ite_true, ite_false, one_ne_zero,
      mul_one, mul_zero, add_zero, zero_add]
    have h0 : (∏ i ∈ s, (1 + Polynomial.C (b i) * Polynomial.X)).coeff 0 = 1 := by
      simp [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    rw [h0, ih]
    ring

private lemma poly_eq_prod_one_add_inv_mul_X {d : ℕ} {P : ℝ[X]} {a : Fin d → ℝ}
    (ha_pos : ∀ i, 0 < a i) (hP0 : P.coeff 0 = 1) (hPsplits : P.Splits)
    (hProots : P.roots = (Finset.univ.val.map a).map Neg.neg) :
    P = ∏ i : Fin d, (1 + Polynomial.C (a i)⁻¹ * Polynomial.X) := by
  have hprod_roots :
      ((P.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod) =
        ∏ i : Fin d, (Polynomial.X + Polynomial.C (a i)) := by
    rw [hProots, Multiset.map_map]
    have hmap :
        ((Finset.univ.val.map a).map ((fun r ↦ Polynomial.X - Polynomial.C r) ∘ Neg.neg)) =
          Finset.univ.val.map (fun i : Fin d ↦ Polynomial.X + Polynomial.C (a i)) := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun i _ ↦ ?_
      simp [sub_eq_add_neg]
    rw [hmap, Finset.prod_eq_multiset_prod]
  have heval0 : P.leadingCoeff * ∏ i : Fin d, a i = 1 := by
    have h0 := congrArg (Polynomial.eval 0) hPsplits.eq_prod_roots
    rw [← Polynomial.coeff_zero_eq_eval_zero, hP0, Polynomial.eval_mul, Polynomial.eval_C,
      hprod_roots, Polynomial.eval_prod] at h0
    simpa [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] using h0.symm
  have hlc : P.leadingCoeff = ∏ i : Fin d, (a i)⁻¹ := by
    rw [Finset.prod_inv_distrib]
    exact eq_inv_of_mul_eq_one_left heval0
  calc
    P = Polynomial.C P.leadingCoeff * (P.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod :=
      hPsplits.eq_prod_roots
    _ = Polynomial.C (∏ i : Fin d, (a i)⁻¹) *
          ∏ i : Fin d, (Polynomial.X + Polynomial.C (a i)) := by
        rw [hlc, hprod_roots]
    _ = (∏ i : Fin d, Polynomial.C (a i)⁻¹) *
          ∏ i : Fin d, (Polynomial.X + Polynomial.C (a i)) := by
        rw [map_prod]
    _ = ∏ i : Fin d, (Polynomial.C (a i)⁻¹ * (Polynomial.X + Polynomial.C (a i))) := by
        rw [← Finset.prod_mul_distrib]
    _ = ∏ i : Fin d, (1 + Polynomial.C (a i)⁻¹ * Polynomial.X) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hai : a i ≠ 0 := (ha_pos i).ne'
        rw [mul_add, ← map_mul, inv_mul_cancel₀ hai, map_one, add_comm]

/-- **Lemma 1.2** (Section 1, Eq. (1.2)):
Let $P(z) = 1 + c_1 z + \cdots + c_d z^d \in \mathbb{R}[X]$ ($d \ge 1$) split over $\mathbb{R}$
with negative zeros $-a_1, \dots, -a_d$, where $0 < a_1 \le a_2 \le \cdots \le a_d$. Then
$c_1 = \sum_{j=1}^d 1/a_j > 0$ and
$$
  \frac{1}{c_1} \le a_1 \le \frac{d}{c_1}.
$$ -/
theorem first_coeff_root_bounds {d : ℕ} (hd : 1 ≤ d) {P : ℝ[X]} {a : Fin d → ℝ}
    (ha_pos : ∀ i, 0 < a i) (ha_mono : Monotone a)
    (hP0 : P.coeff 0 = 1) (hPsplits : P.Splits)
    (hProots : P.roots = (Finset.univ.val.map a).map Neg.neg) :
    P.coeff 1 = ∑ i : Fin d, (a i)⁻¹ ∧
      0 < P.coeff 1 ∧
      (P.coeff 1)⁻¹ ≤ a ⟨0, hd⟩ ∧
      a ⟨0, hd⟩ ≤ (d : ℝ) / P.coeff 1 := by
  have hPeq := poly_eq_prod_one_add_inv_mul_X ha_pos hP0 hPsplits hProots
  have hc1 : P.coeff 1 = ∑ i : Fin d, (a i)⁻¹ := by
    rw [hPeq, coeff_one_prod_one_add_C_mul_X]
  let _ : NeZero d := ⟨by omega⟩
  let i0 : Fin d := ⟨0, hd⟩
  have hc1_pos : 0 < P.coeff 1 := by
    rw [hc1]
    exact Finset.sum_pos (fun i _ ↦ inv_pos.mpr (ha_pos i))
      ⟨i0, Finset.mem_univ i0⟩
  have h_lower_c1 : (a i0)⁻¹ ≤ P.coeff 1 := by
    rw [hc1]
    exact Finset.single_le_sum (fun i _ ↦ (inv_pos.mpr (ha_pos i)).le) (Finset.mem_univ i0)
  have h_upper_c1 : P.coeff 1 ≤ (d : ℝ) * (a i0)⁻¹ := by
    rw [hc1]
    calc
      ∑ i : Fin d, (a i)⁻¹ ≤ ∑ _i : Fin d, (a i0)⁻¹ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact inv_anti₀ (ha_pos i0) (ha_mono (Fin.zero_le i))
      _ = (d : ℝ) * (a i0)⁻¹ := by
        simp [Finset.sum_const]
  have h_lower : (P.coeff 1)⁻¹ ≤ a i0 := by
    have h1 := inv_anti₀ (inv_pos.mpr (ha_pos i0)) h_lower_c1
    rwa [inv_inv] at h1
  have h_upper : a i0 ≤ (d : ℝ) / P.coeff 1 := by
    rw [le_div_iff₀ hc1_pos]
    calc
      a i0 * P.coeff 1 ≤ a i0 * ((d : ℝ) * (a i0)⁻¹) :=
        mul_le_mul_of_nonneg_left h_upper_c1 (ha_pos i0).le
      _ = (d : ℝ) * (a i0 * (a i0)⁻¹) := by ring
      _ = d := by rw [mul_inv_cancel₀ (ha_pos i0).ne', mul_one]
  exact ⟨hc1, hc1_pos, h_lower, h_upper⟩

/-- Logarithmic form of **Lemma 1.2** (Section 1):
$-\log c_1 \le \log a_1 \le -\log c_1 + \log d$. -/
theorem first_coeff_root_log_bounds {d : ℕ} (hd : 1 ≤ d) {P : ℝ[X]} {a : Fin d → ℝ}
    (ha_pos : ∀ i, 0 < a i) (ha_mono : Monotone a)
    (hP0 : P.coeff 0 = 1) (hPsplits : P.Splits)
    (hProots : P.roots = (Finset.univ.val.map a).map Neg.neg) :
    -Real.log (P.coeff 1) ≤ Real.log (a ⟨0, hd⟩) ∧
      Real.log (a ⟨0, hd⟩) ≤ -Real.log (P.coeff 1) + Real.log d := by
  obtain ⟨_, hc1_pos, h_lower, h_upper⟩ :=
    first_coeff_root_bounds hd ha_pos ha_mono hP0 hPsplits hProots
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨?_, ?_⟩
  · have h1 := Real.log_le_log (inv_pos.mpr hc1_pos) h_lower
    rwa [Real.log_inv] at h1
  · have h2 := Real.log_le_log (ha_pos ⟨0, hd⟩) h_upper
    rwa [Real.log_div hd_pos.ne' hc1_pos.ne', sub_eq_neg_add] at h2

/-- Big-O asymptotic form of **Lemma 1.2** (Section 1):
$\log a_{1,n} = -\log c_{1,n} + O(\log d_n)$ as $n \to \infty$. -/
theorem first_coeff_root_log_isBigO {d : ℕ → ℕ} {P : ℕ → ℝ[X]}
    {a : ∀ n, Fin (d n) → ℝ}
    (hd1 : ∀ n, 1 ≤ d n)
    (hd2 : ∀ᶠ n in atTop, 2 ≤ d n)
    (ha_pos : ∀ᶠ n in atTop, ∀ i, 0 < a n i)
    (ha_mono : ∀ᶠ n in atTop, Monotone (a n))
    (hP0 : ∀ᶠ n in atTop, (P n).coeff 0 = 1)
    (hPsplits : ∀ᶠ n in atTop, (P n).Splits)
    (hProots : ∀ᶠ n in atTop, (P n).roots = (Finset.univ.val.map (a n)).map Neg.neg) :
    (fun n ↦ Real.log (a n ⟨0, hd1 n⟩) + Real.log ((P n).coeff 1)) =O[atTop]
      (fun n ↦ Real.log (d n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [hd2, ha_pos, ha_mono, hP0, hPsplits, hProots] with n hdn hap ham hp0 hps hpr
  obtain ⟨hlo, hhi⟩ := first_coeff_root_log_bounds (hd1 n) hap ham hp0 hps hpr
  have hd_gt1 : (1 : ℝ) < d n := by exact_mod_cast (by omega : 1 < d n)
  have hlogd : 0 ≤ Real.log (d n : ℝ) := (Real.log_pos hd_gt1).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlogd, one_mul, abs_le]
  refine ⟨by linarith, by linarith⟩

end FirstCoeffRoot

/-! ### Polynomials $\Xi_n, \Lambda_n, \widetilde{\Xi}_n, \widetilde{\Lambda}_n$ -/

section XiLambdaPolynomials

/-- Möbius-homogenized numerator polynomial
$\sum_{k=0}^m c_k (X - 1)^k (X + 1)^{m - k}$ associated to a polynomial $P$ of degree $\le m$. -/
noncomputable def mobiusNumer (m : ℕ) (P : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (m + 1),
    Polynomial.C (P.coeff k) * (Polynomial.X - 1) ^ k * (Polynomial.X + 1) ^ (m - k)

/-- Evaluation of `mobiusNumer m P` at $t \ne -1$ equals
$(1 + t)^m P(-(1 - t)/(1 + t))$ whenever `P.natDegree ≤ m`. -/
theorem eval_mobiusNumer {m : ℕ} {P : ℝ[X]} (hdeg : P.natDegree ≤ m) {t : ℝ} (ht : t ≠ -1) :
    (mobiusNumer m P).eval t = (1 + t) ^ m * P.eval (-(1 - t) / (1 + t)) := by
  have h1t : 1 + t ≠ 0 := by intro h; apply ht; linarith
  rw [mobiusNumer]
  change (Polynomial.evalRingHom t)
    (∑ k ∈ Finset.range (m + 1),
      Polynomial.C (P.coeff k) * (Polynomial.X - 1) ^ k * (Polynomial.X + 1) ^ (m - k)) = _
  rw [map_sum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_one]
  have hquot : -(1 - t) / (1 + t) = (t - 1) / (t + 1) := by ring
  rw [hquot, div_pow]
  have hpow : (1 + t) ^ m = (t + 1) ^ k * (t + 1) ^ (m - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkm, add_comm]
  rw [hpow]
  have htk : (t + 1) ^ k ≠ 0 := pow_ne_zero k (by intro h; apply ht; linarith)
  field_simp [htk]

/-- Palindromic symmetry of $P$ of odd degree $m = 2n - 1$ makes `mobiusNumer (2 * n - 1) P` odd:
`eval (-t) = -eval t`. -/
theorem eval_neg_mobiusNumer_of_palindromic {n : ℕ} (hn : 1 ≤ n) {P : ℝ[X]}
    (hpal : ∀ k ≤ 2 * n - 1, P.coeff (2 * n - 1 - k) = P.coeff k) (t : ℝ) :
    (mobiusNumer (2 * n - 1) P).eval (-t) = -(mobiusNumer (2 * n - 1) P).eval t := by
  set m := 2 * n - 1
  have hm_odd : Odd m := ⟨n - 1, by omega⟩
  rw [mobiusNumer]
  change (Polynomial.evalRingHom (-t))
      (∑ k ∈ Finset.range (m + 1),
        Polynomial.C (P.coeff k) * (Polynomial.X - 1) ^ k * (Polynomial.X + 1) ^ (m - k)) =
    -(Polynomial.evalRingHom t)
      (∑ k ∈ Finset.range (m + 1),
        Polynomial.C (P.coeff k) * (Polynomial.X - 1) ^ k * (Polynomial.X + 1) ^ (m - k))
  rw [map_sum, map_sum, ← Finset.sum_neg_distrib]
  symm
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hsub : m + 1 - 1 - k = m - k := by omega
  have hsub2 : m - (m - k) = k := by omega
  rw [hsub, hsub2, hpal k hkm]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_one]
  have h1 : -t - 1 = -(t + 1) := by ring
  have h2 : -t + 1 = -(t - 1) := by ring
  rw [h1, h2, neg_pow (t + 1) k, neg_pow (t - 1) (m - k)]
  calc
    -(P.coeff k * (t - 1) ^ (m - k) * (t + 1) ^ k)
      = (-1 : ℝ) ^ m * (P.coeff k * (t - 1) ^ (m - k) * (t + 1) ^ k) := by
        rw [hm_odd.neg_one_pow, neg_one_mul]
    _ = (-1 : ℝ) ^ (k + (m - k)) * (P.coeff k * (t - 1) ^ (m - k) * (t + 1) ^ k) := by
        rw [Nat.add_sub_of_le hkm]
    _ = P.coeff k * ((-1 : ℝ) ^ k * (t + 1) ^ k) *
          ((-1 : ℝ) ^ (m - k) * (t - 1) ^ (m - k)) := by
        rw [pow_add]
        ring

/-- Every even-index coefficient of `mobiusNumer (2 * n - 1) P` vanishes when $P$ is palindromic
of degree $2n - 1$. -/
theorem coeff_even_mobiusNumer_eq_zero {n : ℕ} (hn : 1 ≤ n) {P : ℝ[X]}
    (hpal : ∀ k ≤ 2 * n - 1, P.coeff (2 * n - 1 - k) = P.coeff k) (j : ℕ) :
    (mobiusNumer (2 * n - 1) P).coeff (2 * j) = 0 := by
  set Q := mobiusNumer (2 * n - 1) P
  have hcomp : Q.comp (-Polynomial.X) = -Q := by
    apply Polynomial.funext
    intro t
    simp only [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
    exact eval_neg_mobiusNumer_of_palindromic hn hpal t
  have hcoeff_comp : (Q.comp (-Polynomial.X)).coeff (2 * j) = Q.coeff (2 * j) := by
    conv_lhs => rw [Polynomial.as_sum_range Q]
    rw [Polynomial.sum_comp]
    change (Polynomial.lcoeff ℝ (2 * j))
      (∑ i ∈ Finset.range (Q.natDegree + 1),
        (Polynomial.monomial i (Q.coeff i)).comp (-Polynomial.X)) = Q.coeff (2 * j)
    rw [map_sum]
    have hterm :
        ∀ i ∈ Finset.range (Q.natDegree + 1),
          (Polynomial.lcoeff ℝ (2 * j))
              ((Polynomial.monomial i (Q.coeff i)).comp (-Polynomial.X)) =
            if i = 2 * j then Q.coeff (2 * j) else 0 := by
      intro i _
      simp only [Polynomial.lcoeff_apply]
      rw [Polynomial.monomial_comp, Polynomial.coeff_C_mul]
      have hnegX : (-Polynomial.X : ℝ[X]) ^ i =
          Polynomial.C ((-1 : ℝ) ^ i) * Polynomial.X ^ i := by
        rw [neg_eq_neg_one_mul, mul_pow]
        simp
      rw [hnegX, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with h1 h2
      · rw [h2, pow_mul]
        norm_num
      · omega
      · omega
      · ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp only [Finset.mem_range]
    split_ifs with hlt
    · rfl
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hcoeff := congrArg (fun f : ℝ[X] ↦ f.coeff (2 * j)) hcomp
  rw [hcoeff_comp, Polynomial.coeff_neg] at hcoeff
  linarith

/-- Even-index coefficient compression `∑ j, C (Q.coeff (2 * j)) * X ^ j` of a polynomial `Q`. -/
noncomputable def evenCompress (Q : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ Finset.range (Q.natDegree / 2 + 1), Polynomial.C (Q.coeff (2 * j)) * Polynomial.X ^ j

/-- For any even polynomial $Q$ (all odd coefficients zero), `(evenCompress Q).eval x` equals
`Q.eval (Real.sqrt x)` for all $x \ge 0$. -/
theorem eval_evenCompress_eq_eval_sqrt {Q : ℝ[X]}
    (hodd : ∀ j : ℕ, Q.coeff (2 * j + 1) = 0) {x : ℝ} (hx : 0 ≤ x) :
    (evenCompress Q).eval x = Q.eval (Real.sqrt x) := by
  rw [evenCompress]
  change (Polynomial.evalRingHom x)
    (∑ j ∈ Finset.range (Q.natDegree / 2 + 1),
      Polynomial.C (Q.coeff (2 * j)) * Polynomial.X ^ j) = _
  rw [map_sum]
  have hQ :
      Q.eval (Real.sqrt x) =
        ∑ k ∈ Finset.range (2 * (Q.natDegree / 2 + 1)), Q.coeff k * (Real.sqrt x) ^ k := by
    rw [Polynomial.eval_eq_sum_range']
    omega
  rw [hQ]
  generalize Q.natDegree / 2 + 1 = N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (N + 1) = 2 * N + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, hodd N, zero_mul, add_zero, pow_mul,
      Real.sq_sqrt hx]

/-- The polynomial $\Xi_n(t) \in \mathbb{R}[X]$ (Eq. (0.1)), defined for $n \ge 1$ by
$$
  \Xi_n(t) = \frac{(-1)^{n+1}}{2^{4n-1}(2n-1)!} \frac{(1+t)^{2n-1}}{t}
    B_{2n-1}\!\left(-\frac{1-t}{1+t}\right)
$$
(and $0$ for $n = 0$). -/
noncomputable def xiPoly (n : ℕ) : ℝ[X] :=
  if n = 0 then 0
  else
    Polynomial.C ((-1 : ℝ) ^ (n + 1) / (2 ^ (4 * n - 1) * ((2 * n - 1).factorial : ℝ))) *
      (mobiusNumer (2 * n - 1) (typeBEulerianPoly ℝ (2 * n - 1))).divX

/-- The polynomial $\Lambda_n(t) \in \mathbb{R}[X]$ (Eq. (0.2)), defined for
$n \ge 1$ by
$$
  \Lambda_n(t) = \frac{(-1)^{n+1}}{(2^{2n+1}-1)(2n)!} \frac{(1+t)^{2n-1}}{t}
    A_{2n}\!\left(-\frac{1-t}{1+t}\right)
$$
(and $0$ for $n = 0$). -/
noncomputable def lambdaPoly (n : ℕ) : ℝ[X] :=
  if n = 0 then 0
  else
    Polynomial.C ((-1 : ℝ) ^ (n + 1) / ((2 ^ (2 * n + 1) - 1) * ((2 * n).factorial : ℝ))) *
      (mobiusNumer (2 * n - 1) (Polynomial.hirzebruchEulerianPoly ℝ (2 * n))).divX

/-- The rescaled polynomial $\widetilde{\Xi}_n(x) \in \mathbb{R}[X]$ (Eq. (0.3)),
satisfying $\widetilde{\Xi}_n(x) = \Xi_n(\sqrt{x})$ for all $x \ge 0$. -/
noncomputable def xiTildePoly (n : ℕ) : ℝ[X] :=
  evenCompress (xiPoly n)

/-- The rescaled polynomial $\widetilde{\Lambda}_n(x) \in \mathbb{R}[X]$ (Eq. (0.3)),
satisfying $\widetilde{\Lambda}_n(x) = \Lambda_n(\sqrt{x})$ for all $x \ge 0$. -/
noncomputable def lambdaTildePoly (n : ℕ) : ℝ[X] :=
  evenCompress (lambdaPoly n)

/-- Explicit Eulerian representation Eq. (0.1) for $\Xi_n(t)$ at $n \ge 1$,
$t \ne 0, -1$. -/
theorem xiPoly_eval {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ -1) :
    (xiPoly n).eval t =
      (-1 : ℝ) ^ (n + 1) / (2 ^ (4 * n - 1) * ((2 * n - 1).factorial : ℝ)) *
        ((1 + t) ^ (2 * n - 1) / t) *
        (typeBEulerianPoly ℝ (2 * n - 1)).eval (-(1 - t) / (1 + t)) := by
  have hn0 : n ≠ 0 := by omega
  rw [xiPoly, ite_eq_right]
  · have hdiv :
        (mobiusNumer (2 * n - 1) (typeBEulerianPoly ℝ (2 * n - 1))).divX.eval t * t =
          (mobiusNumer (2 * n - 1) (typeBEulerianPoly ℝ (2 * n - 1))).eval t := by
      have h0 := coeff_even_mobiusNumer_eq_zero hn
        (fun k hk ↦ coeff_typeBEulerianPoly_sub (R := ℝ) hk) 0
      simp only [mul_zero] at h0
      have hX := Polynomial.X_mul_divX_add
        (mobiusNumer (2 * n - 1) (typeBEulerianPoly ℝ (2 * n - 1)))
      rw [h0, map_zero, add_zero] at hX
      have hev := congrArg (Polynomial.eval t) hX
      simp only [Polynomial.eval_mul, Polynomial.eval_X] at hev
      linarith
    have hdiv' :
        (mobiusNumer (2 * n - 1) (typeBEulerianPoly ℝ (2 * n - 1))).divX.eval t =
          (mobiusNumer (2 * n - 1) (typeBEulerianPoly ℝ (2 * n - 1))).eval t / t :=
      eq_div_of_mul_eq ht0 hdiv
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    rw [hdiv', eval_mobiusNumer (natDegree_typeBEulerianPoly_le (2 * n - 1)) ht1]
    ring
  · intro h
    exact absurd h hn0

/-- Explicit Eulerian representation Eq. (0.2) for $\Lambda_n(t)$ at $n \ge 1$,
$t \ne 0, -1$. -/
theorem lambdaPoly_eval {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ -1) :
    (lambdaPoly n).eval t =
      (-1 : ℝ) ^ (n + 1) / ((2 ^ (2 * n + 1) - 1) * ((2 * n).factorial : ℝ)) *
        ((1 + t) ^ (2 * n - 1) / t) *
        (Polynomial.hirzebruchEulerianPoly ℝ (2 * n)).eval (-(1 - t) / (1 + t)) := by
  have hn0 : n ≠ 0 := by omega
  have h2n1 : 1 ≤ 2 * n := by omega
  rw [lambdaPoly, ite_eq_right]
  · have hpal : ∀ k ≤ 2 * n - 1,
        (Polynomial.hirzebruchEulerianPoly ℝ (2 * n)).coeff (2 * n - 1 - k) =
          (Polynomial.hirzebruchEulerianPoly ℝ (2 * n)).coeff k := by
      intro k hk
      have hk' : k < 2 * n := by omega
      rw [Polynomial.coeff_hirzebruchEulerianPoly_of_pos ℝ h2n1,
        Polynomial.coeff_hirzebruchEulerianPoly_of_pos ℝ h2n1,
        Nat.eulerianNumber_sub h2n1 hk']
    have hdiv :
        (mobiusNumer (2 * n - 1) (Polynomial.hirzebruchEulerianPoly ℝ (2 * n))).divX.eval t * t =
          (mobiusNumer (2 * n - 1) (Polynomial.hirzebruchEulerianPoly ℝ (2 * n))).eval t := by
      have h0 := coeff_even_mobiusNumer_eq_zero hn hpal 0
      simp only [mul_zero] at h0
      have hX := Polynomial.X_mul_divX_add
        (mobiusNumer (2 * n - 1) (Polynomial.hirzebruchEulerianPoly ℝ (2 * n)))
      rw [h0, map_zero, add_zero] at hX
      have hev := congrArg (Polynomial.eval t) hX
      simp only [Polynomial.eval_mul, Polynomial.eval_X] at hev
      linarith
    have hdiv' :
        (mobiusNumer (2 * n - 1) (Polynomial.hirzebruchEulerianPoly ℝ (2 * n))).divX.eval t =
          (mobiusNumer (2 * n - 1) (Polynomial.hirzebruchEulerianPoly ℝ (2 * n))).eval t / t :=
      eq_div_of_mul_eq ht0 hdiv
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    rw [hdiv', eval_mobiusNumer (Polynomial.natDegree_hirzebruchEulerianPoly_le ℝ (2 * n)) ht1]
    ring
  · intro h
    exact absurd h hn0

/-- Rescaling identity Eq. (0.3): $\widetilde{\Xi}_n(x) = \Xi_n(\sqrt{x})$ for
all $x \ge 0$. -/
theorem xiTildePoly_eval (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (xiTildePoly n).eval x = (xiPoly n).eval (Real.sqrt x) := by
  refine eval_evenCompress_eq_eval_sqrt ?_ hx
  intro j
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [xiPoly]
  · rw [xiPoly, ite_eq_right]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_divX]
      have h0 := coeff_even_mobiusNumer_eq_zero hn
        (fun k hk ↦ coeff_typeBEulerianPoly_sub (R := ℝ) hk) (j + 1)
      have hidx : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
      rw [← hidx, h0, mul_zero]
    · intro h
      omega

/-- Rescaling identity Eq. (0.3): $\widetilde{\Lambda}_n(x) = \Lambda_n(\sqrt{x})$ for
all $x \ge 0$. -/
theorem lambdaTildePoly_eval (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (lambdaTildePoly n).eval x = (lambdaPoly n).eval (Real.sqrt x) := by
  refine eval_evenCompress_eq_eval_sqrt ?_ hx
  intro j
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [lambdaPoly]
  · have h2n1 : 1 ≤ 2 * n := by omega
    have hpal : ∀ k ≤ 2 * n - 1,
        (Polynomial.hirzebruchEulerianPoly ℝ (2 * n)).coeff (2 * n - 1 - k) =
          (Polynomial.hirzebruchEulerianPoly ℝ (2 * n)).coeff k := by
      intro k hk
      have hk' : k < 2 * n := by omega
      rw [Polynomial.coeff_hirzebruchEulerianPoly_of_pos ℝ h2n1,
        Polynomial.coeff_hirzebruchEulerianPoly_of_pos ℝ h2n1,
        Nat.eulerianNumber_sub h2n1 hk']
    rw [lambdaPoly, ite_eq_right]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_divX]
      have h0 := coeff_even_mobiusNumer_eq_zero hn hpal (j + 1)
      have hidx : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
      rw [← hidx, h0, mul_zero]
    · intro h
      omega

/-- Root equivalence on $(0, 1)$ between $\widetilde{\Xi}_n$ and $B_{2n-1}$ under the Möbius map. -/
theorem xiTildePoly_eval_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (xiTildePoly n).eval x = 0 ↔
      (typeBEulerianPoly ℝ (2 * n - 1)).eval (mobiusTransform x) = 0 := by
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  rw [xiTildePoly_eval n hx0.le, xiPoly_eval hn hsq_pos.ne' (by linarith), mobiusTransform_def]
  have hc_ne : (-1 : ℝ) ^ (n + 1) / (2 ^ (4 * n - 1) * ((2 * n - 1).factorial : ℝ)) ≠ 0 := by
    refine div_ne_zero (pow_ne_zero _ (by norm_num))
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_)
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf_ne : (1 + Real.sqrt x) ^ (2 * n - 1) / Real.sqrt x ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (by linarith)) hsq_pos.ne'
  simp [hc_ne, hf_ne]

/-- Root equivalence on $(0, 1)$ between $\widetilde{\Lambda}_n$ and $A_{2n}$ under the Möbius
map. -/
theorem lambdaTildePoly_eval_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (lambdaTildePoly n).eval x = 0 ↔
      (Polynomial.hirzebruchEulerianPoly ℝ (2 * n)).eval (mobiusTransform x) = 0 := by
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  rw [lambdaTildePoly_eval n hx0.le, lambdaPoly_eval hn hsq_pos.ne' (by linarith),
    mobiusTransform_def]
  have hden2 : (2 : ℝ) ^ (2 * n + 1) - 1 ≠ 0 := by
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (2 * n + 1) :=
      one_lt_pow₀ (by norm_num) (by omega)
    linarith
  have hc_ne :
      (-1 : ℝ) ^ (n + 1) / ((2 ^ (2 * n + 1) - 1) * ((2 * n).factorial : ℝ)) ≠ 0 := by
    refine div_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero hden2 ?_)
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf_ne : (1 + Real.sqrt x) ^ (2 * n - 1) / Real.sqrt x ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (by linarith)) hsq_pos.ne'
  simp [hc_ne, hf_ne]

/-- Upper bound `(evenCompress Q).natDegree ≤ Q.natDegree / 2`. -/
theorem natDegree_evenCompress_le (Q : ℝ[X]) :
    (evenCompress Q).natDegree ≤ Q.natDegree / 2 := by
  rw [evenCompress]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j hj ↦ ?_⟩
  have hjlt : j < Q.natDegree / 2 + 1 := Finset.mem_range.mp hj
  exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega)

private lemma natDegree_divX_le_of_natDegree_le_succ {Q : ℝ[X]} {d : ℕ}
    (hQd : Q.natDegree ≤ d + 1) : Q.divX.natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [Polynomial.coeff_divX]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Upper bound `(xiTildePoly n).natDegree ≤ n - 1` for $n \ge 1$. -/
theorem natDegree_xiTildePoly_le {n : ℕ} (hn : 1 ≤ n) :
    (xiTildePoly n).natDegree ≤ n - 1 := by
  have hnum :
      (mobiusNumer (2 * n - 1) (typeBEulerianPoly ℝ (2 * n - 1))).natDegree ≤ 2 * n - 1 := by
    rw [mobiusNumer]
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
    have hkle : k ≤ 2 * n - 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    calc
      (Polynomial.C ((typeBEulerianPoly ℝ (2 * n - 1)).coeff k) *
          (Polynomial.X - 1 : ℝ[X]) ^ k *
          (Polynomial.X + 1 : ℝ[X]) ^ (2 * n - 1 - k)).natDegree
        ≤ (Polynomial.C ((typeBEulerianPoly ℝ (2 * n - 1)).coeff k) *
            (Polynomial.X - 1 : ℝ[X]) ^ k).natDegree +
          ((Polynomial.X + 1 : ℝ[X]) ^ (2 * n - 1 - k)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ ((Polynomial.X - 1 : ℝ[X]) ^ k).natDegree +
            ((Polynomial.X + 1 : ℝ[X]) ^ (2 * n - 1 - k)).natDegree :=
          Nat.add_le_add_right (Polynomial.natDegree_C_mul_le _ _) _
      _ ≤ k * (Polynomial.X - 1 : ℝ[X]).natDegree +
            (2 * n - 1 - k) * (Polynomial.X + 1 : ℝ[X]).natDegree :=
          Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le
      _ ≤ k + (2 * n - 1 - k) := by
          have h1 : (Polynomial.X - 1 : ℝ[X]).natDegree ≤ 1 :=
            le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
          have h2 : (Polynomial.X + 1 : ℝ[X]).natDegree ≤ 1 :=
            le_trans (Polynomial.natDegree_add_le _ _) (by simp)
          nlinarith
      _ = 2 * n - 1 := Nat.add_sub_of_le hkle
  have hxi : (xiPoly n).natDegree ≤ 2 * n - 2 := by
    rw [xiPoly, ite_eq_right]
    · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      exact natDegree_divX_le_of_natDegree_le_succ (by omega)
    · intro h
      omega
  rw [xiTildePoly]
  have h1 := natDegree_evenCompress_le (xiPoly n)
  omega

/-- Upper bound `(lambdaTildePoly n).natDegree ≤ n - 1` for $n \ge 1$. -/
theorem natDegree_lambdaTildePoly_le {n : ℕ} (hn : 1 ≤ n) :
    (lambdaTildePoly n).natDegree ≤ n - 1 := by
  have hnum :
      (mobiusNumer (2 * n - 1) (Polynomial.hirzebruchEulerianPoly ℝ (2 * n))).natDegree ≤
        2 * n - 1 := by
    rw [mobiusNumer]
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
    have hkle : k ≤ 2 * n - 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    calc
      (Polynomial.C ((Polynomial.hirzebruchEulerianPoly ℝ (2 * n)).coeff k) *
          (Polynomial.X - 1 : ℝ[X]) ^ k *
          (Polynomial.X + 1 : ℝ[X]) ^ (2 * n - 1 - k)).natDegree
        ≤ (Polynomial.C ((Polynomial.hirzebruchEulerianPoly ℝ (2 * n)).coeff k) *
            (Polynomial.X - 1 : ℝ[X]) ^ k).natDegree +
          ((Polynomial.X + 1 : ℝ[X]) ^ (2 * n - 1 - k)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ ((Polynomial.X - 1 : ℝ[X]) ^ k).natDegree +
            ((Polynomial.X + 1 : ℝ[X]) ^ (2 * n - 1 - k)).natDegree :=
          Nat.add_le_add_right (Polynomial.natDegree_C_mul_le _ _) _
      _ ≤ k * (Polynomial.X - 1 : ℝ[X]).natDegree +
            (2 * n - 1 - k) * (Polynomial.X + 1 : ℝ[X]).natDegree :=
          Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le
      _ ≤ k + (2 * n - 1 - k) := by
          have h1 : (Polynomial.X - 1 : ℝ[X]).natDegree ≤ 1 :=
            le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
          have h2 : (Polynomial.X + 1 : ℝ[X]).natDegree ≤ 1 :=
            le_trans (Polynomial.natDegree_add_le _ _) (by simp)
          nlinarith
      _ = 2 * n - 1 := Nat.add_sub_of_le hkle
  have hlam : (lambdaPoly n).natDegree ≤ 2 * n - 2 := by
    rw [lambdaPoly, ite_eq_right]
    · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      exact natDegree_divX_le_of_natDegree_le_succ (by omega)
    · intro h
      omega
  rw [lambdaTildePoly]
  have h1 := natDegree_evenCompress_le (lambdaPoly n)
  omega

end XiLambdaPolynomials

end Papers.arxiv_2604_25970
