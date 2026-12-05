module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Lemmermeyer, "Vieta jumping and small
   norms in quadratic number fields", arXiv:2601.15229, https://arxiv.org/abs/2601.15229.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra
public import TauCeti.NumberTheory.QuadraticOrder.Basic

import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import TauCeti.NumberTheory.NumberField.Quadratic.EmbeddingBound

/-!
# Elements of Small Norm in Real Quadratic Number Fields

Formalization under standard Lean axioms of the small-norm theorems (Propositions `\label{th2}`,
and `\label{th4b}`) in Section 4 of Franz Lemmermeyer, *Vieta jumping and small
norms in quadratic number fields* (`arXiv:2601.15229v1`,
`vieta-buq.tex`, lines 732–845).

We prove Cassels's sum-of-two-variables inequality, the sharp non-strict coordinate bound for
unit multiples of elements of nonzero norm in real quadratic number fields (together with
counterexamples showing that strict inequality can fail when equality is attained), and the
small-norm classifications for the families $m = n^2 - 1$ and $m = n^2 - 4$ ($n$ odd).

## Main declarations

- `Papers.arxiv_2601_15229.lemma_th1`: Cassels's lemma $x + y \le s + t / s$ for real numbers
  with $0 < s$, $x \le s$, $y \le s$, and $x y \le t$.
- `Papers.arxiv_2601_15229.realEmbedPos`, `Papers.arxiv_2601_15229.realEmbedNeg`,
  `Papers.arxiv_2601_15229.prop_th2`, `Papers.arxiv_2601_15229.prop_th2_nonvacuous`,
  `Papers.arxiv_2601_15229.prop_th2_strict_counterexample_re`,
  `Papers.arxiv_2601_15229.prop_th2_strict_counterexample_im`,
  `Papers.arxiv_2601_15229.prop_th2_strict_counterexample_ringOfIntegers`: real embeddings of
  $\mathbb{Q}(\sqrt{m})$, the sharp non-strict small-norm unit-multiple coordinate bounds, a
  ring-of-integers non-vacuity witness, and concrete equality witnesses in $\mathbb{Q}(\sqrt{3})$.
- `Papers.arxiv_2601_15229.prop_th4`, `Papers.arxiv_2601_15229.prop_th4_extended`:
  small-norm classification for $m = n^2 - 1$ ($n \ge 2$) and its extension to $0 < \nu < 2n + 1$
  for $n \ge 3$.
- `Papers.arxiv_2601_15229.prop_th4b_order`, `Papers.arxiv_2601_15229.prop_th4b`,
  `Papers.arxiv_2601_15229.prop_th4b_small_norm_table`: small-norm classification in the
  quadratic order $\mathbb{Z}[(1 + \sqrt{m})/2]$ and in $\mathbb{Z}[\sqrt{m}]$ for $m = n^2 - 4$
  ($n \ge 7$ odd), plus the small-norm table for $\varepsilon \pm 1$ and $2\varepsilon \pm 1$.

## Source correspondence

- Proposition `\label{th2}` & Lemma `\label{th1}` (`vieta-buq.tex`, lines 746–803):
  `realEmbedPos`, `realEmbedNeg`, `lemma_th1`, `prop_th2_of_unit`, `prop_th2`,
  `prop_th2_nonvacuous`, `prop_th2_strict_counterexample_re`,
  `prop_th2_strict_counterexample_im`, `prop_th2_strict_counterexample_ringOfIntegers`.
- Proposition `\label{th4}` (`vieta-buq.tex`, lines 805–830): `prop_th4`, `prop_th4_extended`.
- Proposition `\label{th4b}` & small-norm table (`vieta-buq.tex`, lines 832–844):
  `prop_th4b_order`, `prop_th4b`, `prop_th4b_small_norm_table`.

## Formalization Notes

- Proposition `\label{th2}` (`vieta-buq.tex`, lines 751–753, `arXiv:2601.15229v1`): states strict
  inequalities $|a| < (\sqrt{\nu} / 2) B$ and $|b| < (\sqrt{\nu} / (2 \sqrt{m})) B$, where
  $B = \sqrt{\varepsilon} + 1 / \sqrt{\varepsilon}$. Equality can hold when
  $c = \sqrt{\nu / \varepsilon}$ is attained by $|\xi \eta|$: in $\mathbb{Q}(\sqrt{3})$ with
  $\varepsilon = 2 + \sqrt{3}$ ($B = \sqrt{6}$), $\xi = 3 - \sqrt{3}$ ($\nu = 6$) has
  $|a_j| \ge 3 = (\sqrt{6}/2) B$ for every $j \in \mathbb{Z}$
  (`prop_th2_strict_counterexample_re`), and $\xi = 3 + 3\sqrt{3}$ ($\nu = 18$) has
  $|b_j| \ge 3 = (\sqrt{18}/(2\sqrt{3})) B$ for every $j \in \mathbb{Z}$
  (`prop_th2_strict_counterexample_im`). Replacing $<$ by $\le$ gives the sharp statement
  (`prop_th2`).
- Proposition `\label{th4b}` (`vieta-buq.tex`, line 834, `arXiv:2601.15229v1`): prints `$N < n + 2$`
  for `$\nu < n + 2$`.
-/

@[expose] public section

namespace Papers.arxiv_2601_15229

/-! ### Cassels's lemma and real embeddings of `ℚ(√m)` -/

/-- Cassels's lemma: if reals $x, y, s, t$ satisfy $0 < s$, $x \le s$, $y \le s$, and $x y \le t$,
then $x + y \le s + t / s$ (in particular, positive reals $x, y$ with $x \le s$ automatically
satisfy $0 < s$). -/
lemma lemma_th1 {x y s t : ℝ} (hs : 0 < s)
    (hxs : x ≤ s) (hys : y ≤ s) (hxy : x * y ≤ t) :
    x + y ≤ s + t / s := by
  have hprod : 0 ≤ (s - x) * (s - y) := mul_nonneg (sub_nonneg.mpr hxs) (sub_nonneg.mpr hys)
  rw [← sub_le_iff_le_add', div_eq_mul_inv]
  have h1 : x + y - s ≤ s⁻¹ * (x * y) := by
    have hs_inv : 0 < s⁻¹ := inv_pos.mpr hs
    have hmul : s * (x + y - s) ≤ x * y := by linarith
    calc
      x + y - s = s⁻¹ * (s * (x + y - s)) := by rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
      _ ≤ s⁻¹ * (x * y) := mul_le_mul_of_nonneg_left hmul hs_inv.le
  exact h1.trans (by
    calc
      s⁻¹ * (x * y) ≤ s⁻¹ * t := mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr hs.le)
      _ = t * s⁻¹ := mul_comm _ _)

/-- Positive real embedding $\sigma_+ : \mathbb{Q}(\sqrt{m}) \to \mathbb{R}$ sending $\omega$ to
$\sqrt{m}$ for $m \ge 0$. -/
noncomputable def realEmbedPos (m : ℚ) (hm : 0 ≤ m) : QuadraticAlgebra ℚ m 0 →ₐ[ℚ] ℝ :=
  QuadraticAlgebra.lift ⟨Real.sqrt (m : ℝ), by
    have hmR : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [Real.mul_self_sqrt hmR]
    simp [Algebra.smul_def]⟩

/-- Negative real embedding $\sigma_- : \mathbb{Q}(\sqrt{m}) \to \mathbb{R}$ sending $\omega$ to
$-\sqrt{m}$ for $m \ge 0$. -/
noncomputable def realEmbedNeg (m : ℚ) (hm : 0 ≤ m) : QuadraticAlgebra ℚ m 0 →ₐ[ℚ] ℝ :=
  QuadraticAlgebra.lift ⟨-Real.sqrt (m : ℝ), by
    have hmR : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [neg_mul_neg, Real.mul_self_sqrt hmR]
    simp [Algebra.smul_def]⟩

@[simp]
lemma realEmbedPos_omega (m : ℚ) (hm : 0 ≤ m) :
    realEmbedPos m hm QuadraticAlgebra.omega = Real.sqrt (m : ℝ) := by
  simp [realEmbedPos]

@[simp]
lemma realEmbedNeg_omega (m : ℚ) (hm : 0 ≤ m) :
    realEmbedNeg m hm QuadraticAlgebra.omega = -Real.sqrt (m : ℝ) := by
  simp [realEmbedNeg]

lemma realEmbedPos_apply (m : ℚ) (hm : 0 ≤ m) (z : QuadraticAlgebra ℚ m 0) :
    realEmbedPos m hm z = (z.re : ℝ) + (z.im : ℝ) * Real.sqrt (m : ℝ) := by
  simp [realEmbedPos, Rat.smul_def]

lemma realEmbedNeg_apply (m : ℚ) (hm : 0 ≤ m) (z : QuadraticAlgebra ℚ m 0) :
    realEmbedNeg m hm z = (z.re : ℝ) - (z.im : ℝ) * Real.sqrt (m : ℝ) := by
  simp [realEmbedNeg, Rat.smul_def, sub_eq_add_neg]

/-- Algebra norm of an element in $\mathbb{Q}(\sqrt{m})$ equals $a^2 - m b^2$. -/
lemma algebraNorm_quadraticAlgebra_eq (m : ℚ) (z : QuadraticAlgebra ℚ m 0) :
    Algebra.norm ℚ z = z.re ^ 2 - m * z.im ^ 2 := by
  have h1 :
      QuadraticAlgebra.sqrtEmbedding m z * QuadraticAlgebra.negSqrtEmbedding m z =
        (Algebra.norm ℚ z : ℂ) :=
    QuadraticAlgebra.sqrtEmbedding_mul_negSqrtEmbedding_eq_algebraNorm m z
  have h2 :
      QuadraticAlgebra.sqrtEmbedding m z * QuadraticAlgebra.negSqrtEmbedding m z =
        ((QuadraticAlgebra.norm z : ℚ) : ℂ) :=
    QuadraticAlgebra.sqrtEmbedding_mul_negSqrtEmbedding m z
  rw [h2] at h1
  have h3 : QuadraticAlgebra.norm z = Algebra.norm ℚ z := by exact_mod_cast h1
  rw [← h3, QuadraticAlgebra.norm_def]
  ring

/-- Product of the two real embeddings $\sigma_+(z) \sigma_-(z)$ equals the norm $N(z)$. -/
lemma realEmbedPos_mul_realEmbedNeg (m : ℚ) (hm : 0 ≤ m) (z : QuadraticAlgebra ℚ m 0) :
    realEmbedPos m hm z * realEmbedNeg m hm z = ((Algebra.norm ℚ z : ℚ) : ℝ) := by
  have hmR : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [realEmbedPos_apply, realEmbedNeg_apply, algebraNorm_quadraticAlgebra_eq]
  push_cast
  calc
    ((z.re : ℝ) + (z.im : ℝ) * Real.sqrt (m : ℝ)) *
        ((z.re : ℝ) - (z.im : ℝ) * Real.sqrt (m : ℝ))
      = (z.re : ℝ) ^ 2 - (z.im : ℝ) ^ 2 * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by ring
    _ = (z.re : ℝ) ^ 2 - (m : ℝ) * (z.im : ℝ) ^ 2 := by rw [Real.mul_self_sqrt hmR]; ring

/-- Compatibility of a ring homomorphism with integer powers of units. -/
lemma algHom_units_zpow {R S : Type*} [Ring R] [DivisionRing S]
    (f : R →+* S) (u : Rˣ) (j : ℤ) :
    f ((u ^ j : Rˣ) : R) = (f (u : R)) ^ j := by
  rcases j with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, map_pow]
  · rw [zpow_negSucc, zpow_negSucc]
    let v : Rˣ := u ^ (n + 1)
    have hmul : ((v⁻¹ : Rˣ) : R) * (v : R) = 1 := by simp
    have hf := congrArg f hmul
    rw [map_mul, map_one] at hf
    have hv : (v : R) = (u : R) ^ (n + 1) := Units.val_pow_eq_pow_val u (n + 1)
    rw [hv, map_pow] at hf
    exact eq_inv_of_mul_eq_one_left hf

private lemma abs_norm_unit_zpow {m : ℚ} (u : (QuadraticAlgebra ℚ m 0)ˣ)
    (hu_norm : |Algebra.norm ℚ (u : QuadraticAlgebra ℚ m 0)| = 1) (j : ℤ) :
    |Algebra.norm ℚ ((u ^ j : (QuadraticAlgebra ℚ m 0)ˣ) : QuadraticAlgebra ℚ m 0)| = 1 := by
  rcases j with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, map_pow, abs_pow, hu_norm,
      one_pow]
  · rw [zpow_negSucc]
    let v : (QuadraticAlgebra ℚ m 0)ˣ := u ^ (n + 1)
    have hmul : ((v⁻¹ : (QuadraticAlgebra ℚ m 0)ˣ) : QuadraticAlgebra ℚ m 0) * (v : _) = 1 := by
      simp
    have hn := congrArg (Algebra.norm ℚ) hmul
    rw [map_mul, map_one] at hn
    have hv : (v : QuadraticAlgebra ℚ m 0) = (u : QuadraticAlgebra ℚ m 0) ^ (n + 1) :=
      Units.val_pow_eq_pow_val u (n + 1)
    rw [hv, map_pow] at hn
    have habs := congrArg abs hn
    rw [abs_mul, abs_pow, hu_norm, one_pow, mul_one, abs_one] at habs
    exact habs

/-- Existence of an integer power shift scaling $A$ into $[C, C E)$ when $E > 1$. -/
lemma exists_zpow_between {E A C : ℝ} (hE : 1 < E) (hA : 0 < A) (hC : 0 < C) :
    ∃ j : ℤ, C ≤ A * E ^ j ∧ A * E ^ j < C * E := by
  have hE0 : 0 < E := zero_lt_one.trans hE
  have hlogE : 0 < Real.log E := Real.log_pos hE
  let k : ℤ := ⌊Real.log (A / C) / Real.log E⌋
  refine ⟨-k, ?_⟩
  have hk_le : (k : ℝ) ≤ Real.log (A / C) / Real.log E := Int.floor_le _
  have hlt_k : Real.log (A / C) / Real.log E < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have h1 : (k : ℝ) * Real.log E ≤ Real.log (A / C) := (le_div_iff₀ hlogE).mp hk_le
  have h2 : Real.log (A / C) < ((k : ℝ) + 1) * Real.log E := (div_lt_iff₀ hlogE).mp hlt_k
  have hexp1 := Real.exp_le_exp.mpr h1
  have hexp2 := Real.exp_lt_exp.mpr h2
  rw [Real.exp_log (div_pos hA hC)] at hexp1 hexp2
  have hek : Real.exp ((k : ℝ) * Real.log E) = E ^ k := by
    rw [mul_comm, ← Real.rpow_def_of_pos hE0, Real.rpow_intCast]
  have hek1 : Real.exp (((k : ℝ) + 1) * Real.log E) = E ^ k * E := by
    rw [mul_comm, ← Real.rpow_def_of_pos hE0, ← Int.cast_one, ← Int.cast_add,
      Real.rpow_intCast, zpow_add_one₀ hE0.ne']
  rw [hek] at hexp1
  rw [hek1] at hexp2
  have hEk_pos : 0 < E ^ k := zpow_pos hE0 k
  have hEk_inv_pos : 0 < (E ^ k)⁻¹ := inv_pos.mpr hEk_pos
  rw [zpow_neg]
  constructor
  · have hmul : C * E ^ k ≤ A := by
      have h := (le_div_iff₀ hC).mp hexp1
      linarith
    calc
      C = C * (E ^ k * (E ^ k)⁻¹) := by rw [mul_inv_cancel₀ hEk_pos.ne', mul_one]
      _ = (C * E ^ k) * (E ^ k)⁻¹ := by ring
      _ ≤ A * (E ^ k)⁻¹ := mul_le_mul_of_nonneg_right hmul hEk_inv_pos.le
  · have hmul : A < C * (E ^ k * E) := by
      have h := (div_lt_iff₀ hC).mp hexp2
      linarith
    calc
      A * (E ^ k)⁻¹ < (C * (E ^ k * E)) * (E ^ k)⁻¹ :=
        mul_lt_mul_of_pos_right hmul hEk_inv_pos
      _ = (C * E) * (E ^ k * (E ^ k)⁻¹) := by ring
      _ = C * E := by rw [mul_inv_cancel₀ hEk_pos.ne', mul_one]

/-- Coordinate bounds deduced from Cassels's lemma for $z \in \mathbb{Q}(\sqrt{m})$. -/
lemma cassels_coord_bounds {m : ℚ} (hm : 0 < m) (z : QuadraticAlgebra ℚ m 0)
    {νR r : ℝ} (hν : 0 < νR) (hr : 0 < r)
    (hlo : Real.sqrt νR / r ≤ |realEmbedPos m hm.le z|)
    (hhi : |realEmbedPos m hm.le z| ≤ Real.sqrt νR * r)
    (hprod : |realEmbedPos m hm.le z| * |realEmbedNeg m hm.le z| = νR) :
    |(z.re : ℝ)| ≤ Real.sqrt νR / 2 * (r + 1 / r) ∧
      |(z.im : ℝ)| ≤ Real.sqrt νR / (2 * Real.sqrt (m : ℝ)) * (r + 1 / r) ∧
      4 * (m : ℝ) * (z.im : ℝ) ^ 2 ≤ νR * (r + 1 / r) ^ 2 := by
  have hpos_abs : 0 < |realEmbedPos m hm.le z| :=
    lt_of_lt_of_le (div_pos (Real.sqrt_pos.mpr hν) hr) hlo
  have hy_le : |realEmbedNeg m hm.le z| ≤ Real.sqrt νR * r := by
    have hdiv : |realEmbedNeg m hm.le z| = νR / |realEmbedPos m hm.le z| :=
      eq_div_of_mul_eq hpos_abs.ne' (by linarith)
    rw [hdiv]
    calc
      νR / |realEmbedPos m hm.le z| ≤ νR / (Real.sqrt νR / r) :=
        div_le_div_of_nonneg_left hν.le (div_pos (Real.sqrt_pos.mpr hν) hr) hlo
      _ = (νR / Real.sqrt νR) * r := by rw [div_div_eq_mul_div, div_mul_eq_mul_div]
      _ = Real.sqrt νR * r := by rw [Real.div_sqrt]
  have hcassels := lemma_th1 (lt_of_lt_of_le hpos_abs hhi) hhi hy_le hprod.le
  have hrhs_eq :
      Real.sqrt νR * r + νR / (Real.sqrt νR * r) = Real.sqrt νR * (r + 1 / r) := by
    rw [← div_div, Real.div_sqrt, mul_add, mul_one_div]
  have hsum_le :
      |realEmbedPos m hm.le z| + |realEmbedNeg m hm.le z| ≤ Real.sqrt νR * (r + 1 / r) := by
    linarith [hcassels, hrhs_eq]
  have hre : 2 * |(z.re : ℝ)| ≤ Real.sqrt νR * (r + 1 / r) := by
    have h2a : (2 : ℝ) * (z.re : ℝ) = realEmbedPos m hm.le z + realEmbedNeg m hm.le z := by
      rw [realEmbedPos_apply, realEmbedNeg_apply]; ring
    have habs2a : |(2 : ℝ) * (z.re : ℝ)| ≤ |realEmbedPos m hm.le z| + |realEmbedNeg m hm.le z| := by
      rw [h2a]; exact abs_add_le _ _
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs2a
    linarith
  have hmR_pos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hsqrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR_pos
  have him : 2 * Real.sqrt (m : ℝ) * |(z.im : ℝ)| ≤ Real.sqrt νR * (r + 1 / r) := by
    have h2b :
        (2 : ℝ) * Real.sqrt (m : ℝ) * (z.im : ℝ) =
          realEmbedPos m hm.le z - realEmbedNeg m hm.le z := by
      rw [realEmbedPos_apply, realEmbedNeg_apply]; ring
    have habs2b :
        |(2 : ℝ) * Real.sqrt (m : ℝ) * (z.im : ℝ)| ≤
          |realEmbedPos m hm.le z| + |realEmbedNeg m hm.le z| := by
      rw [h2b]; exact abs_sub _ _
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.sqrt (m : ℝ))] at habs2b
    linarith
  have hsq := mul_self_le_mul_self (by positivity) him
  have hsq_lhs :
      (2 * Real.sqrt (m : ℝ) * |(z.im : ℝ)|) * (2 * Real.sqrt (m : ℝ) * |(z.im : ℝ)|) =
        4 * (m : ℝ) * ((z.im : ℝ) ^ 2) := by
    calc
      (2 * Real.sqrt (m : ℝ) * |(z.im : ℝ)|) * (2 * Real.sqrt (m : ℝ) * |(z.im : ℝ)|)
        = 4 * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) * (|(z.im : ℝ)| * |(z.im : ℝ)|) := by ring
      _ = 4 * (m : ℝ) * ((z.im : ℝ) ^ 2) := by
        rw [Real.mul_self_sqrt hmR_pos.le, abs_mul_abs_self, sq]
  have hsq_rhs :
      (Real.sqrt νR * (r + 1 / r)) * (Real.sqrt νR * (r + 1 / r)) = νR * (r + 1 / r) ^ 2 := by
    calc
      (Real.sqrt νR * (r + 1 / r)) * (Real.sqrt νR * (r + 1 / r))
        = (Real.sqrt νR * Real.sqrt νR) * (r + 1 / r) ^ 2 := by ring
      _ = νR * (r + 1 / r) ^ 2 := by rw [Real.mul_self_sqrt hν.le]
  rw [hsq_lhs, hsq_rhs] at hsq
  refine ⟨?_, ?_, hsq⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]; linarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt (m : ℝ))]; linarith

/-- Small-norm unit-multiple coordinate bound for any unit `u` of `QuadraticAlgebra ℚ m 0` with
`|N(u)| = 1` and `σ₊(u) > 1`. -/
theorem prop_th2_of_unit {m : ℚ} (hm : 0 < m) (u : (QuadraticAlgebra ℚ m 0)ˣ)
    (hu_norm : |Algebra.norm ℚ (u : QuadraticAlgebra ℚ m 0)| = 1)
    (hu_gt : 1 < realEmbedPos m hm.le (u : QuadraticAlgebra ℚ m 0))
    (ξ : QuadraticAlgebra ℚ m 0) (hν : |Algebra.norm ℚ ξ| ≠ 0) :
    ∃ j : ℤ,
      let α := ξ * ((u ^ j : (QuadraticAlgebra ℚ m 0)ˣ) : QuadraticAlgebra ℚ m 0)
      let νR : ℝ := |(Algebra.norm ℚ ξ : ℝ)|
      let epsR : ℝ := realEmbedPos m hm.le (u : QuadraticAlgebra ℚ m 0)
      let B : ℝ := Real.sqrt epsR + 1 / Real.sqrt epsR
      |(α.re : ℝ)| ≤ Real.sqrt νR / 2 * B ∧
        |(α.im : ℝ)| ≤ Real.sqrt νR / (2 * Real.sqrt (m : ℝ)) * B := by
  set epsR : ℝ := realEmbedPos m hm.le (u : QuadraticAlgebra ℚ m 0)
  set νR : ℝ := |(Algebra.norm ℚ ξ : ℝ)|
  have heps_pos : 0 < epsR := zero_lt_one.trans hu_gt
  have hν_pos : 0 < νR := by
    have hq : 0 < |Algebra.norm ℚ ξ| := lt_of_le_of_ne (abs_nonneg _) hν.symm
    have hqR : (0 : ℝ) < ((|Algebra.norm ℚ ξ| : ℚ) : ℝ) := by exact_mod_cast hq
    simpa [νR, Rat.cast_abs] using hqR
  have hξ_pos : 0 < |realEmbedPos m hm.le ξ| := by
    rw [abs_pos]
    intro h0
    have hprod := realEmbedPos_mul_realEmbedNeg m hm.le ξ
    rw [h0, zero_mul] at hprod
    have hnorm0 : (Algebra.norm ℚ ξ : ℝ) = 0 := hprod.symm
    have hν0 : νR = 0 := by rw [show νR = |(Algebra.norm ℚ ξ : ℝ)| from rfl, hnorm0, abs_zero]
    exact hν_pos.ne' hν0
  set c : ℝ := Real.sqrt (νR / epsR)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hν_pos heps_pos)
  obtain ⟨j, hcj_lo, hcj_hi⟩ := exists_zpow_between hu_gt hξ_pos hc_pos
  refine ⟨j, ?_⟩
  dsimp only
  set α : QuadraticAlgebra ℚ m 0 :=
    ξ * ((u ^ j : (QuadraticAlgebra ℚ m 0)ˣ) : QuadraticAlgebra ℚ m 0)
  have habs_pos_α : |realEmbedPos m hm.le α| = |realEmbedPos m hm.le ξ| * epsR ^ j := by
    simp only [α, map_mul]
    have hcoe :
        realEmbedPos m hm.le ((u ^ j : (QuadraticAlgebra ℚ m 0)ˣ) : QuadraticAlgebra ℚ m 0) =
          epsR ^ j :=
      algHom_units_zpow (realEmbedPos m hm.le).toRingHom u j
    rw [hcoe, abs_mul, abs_of_pos (zpow_pos heps_pos j)]
  have hnorm_α : |(Algebra.norm ℚ α : ℝ)| = νR := by
    have hq : |Algebra.norm ℚ α| = |Algebra.norm ℚ ξ| := by
      simp only [α, map_mul, abs_mul, abs_norm_unit_zpow u hu_norm j, mul_one]
    have hqR : ((|Algebra.norm ℚ α| : ℚ) : ℝ) = ((|Algebra.norm ℚ ξ| : ℚ) : ℝ) :=
      congrArg Rat.cast hq
    simpa [νR, Rat.cast_abs] using hqR
  have hprod_α : |realEmbedPos m hm.le α| * |realEmbedNeg m hm.le α| = νR := by
    rw [← abs_mul, realEmbedPos_mul_realEmbedNeg, hnorm_α]
  have hlo : Real.sqrt νR / Real.sqrt epsR ≤ |realEmbedPos m hm.le α| := by
    rw [habs_pos_α, ← Real.sqrt_div hν_pos.le]
    exact hcj_lo
  have hhi : |realEmbedPos m hm.le α| ≤ Real.sqrt νR * Real.sqrt epsR := by
    rw [habs_pos_α]
    have hs_eq : c * epsR = Real.sqrt νR * Real.sqrt epsR := by
      dsimp [c]
      rw [Real.sqrt_div hν_pos.le]
      calc
        Real.sqrt νR / Real.sqrt epsR * epsR
          = Real.sqrt νR * (Real.sqrt epsR * Real.sqrt epsR) / Real.sqrt epsR := by
            rw [Real.mul_self_sqrt heps_pos.le]; ring
        _ = Real.sqrt νR * Real.sqrt epsR * (Real.sqrt epsR / Real.sqrt epsR) := by ring
        _ = Real.sqrt νR * Real.sqrt epsR := by
            rw [div_self (Real.sqrt_pos.mpr heps_pos).ne', mul_one]
    rw [← hs_eq]
    exact hcj_hi.le
  obtain ⟨h1, h2, _⟩ :=
    cassels_coord_bounds hm α hν_pos (Real.sqrt_pos.mpr heps_pos) hlo hhi hprod_α
  exact ⟨h1, h2⟩

private lemma prop_th2_of_unit_im_sq {m : ℚ} (hm : 0 < m) (u : (QuadraticAlgebra ℚ m 0)ˣ)
    (hu_norm : Algebra.norm ℚ (u : QuadraticAlgebra ℚ m 0) = 1)
    (hu_gt : 1 < realEmbedPos m hm.le (u : QuadraticAlgebra ℚ m 0))
    (ξ : QuadraticAlgebra ℚ m 0) (hν : |Algebra.norm ℚ ξ| ≠ 0) :
    ∃ j : ℤ,
      let α := ξ * ((u ^ j : (QuadraticAlgebra ℚ m 0)ˣ) : QuadraticAlgebra ℚ m 0)
      4 * (m : ℝ) * (α.im : ℝ) ^ 2 ≤
        |(Algebra.norm ℚ ξ : ℝ)| * (2 * ((u : QuadraticAlgebra ℚ m 0).re : ℝ) + 2) := by
  have hu_abs : |Algebra.norm ℚ (u : QuadraticAlgebra ℚ m 0)| = 1 := by rw [hu_norm, abs_one]
  obtain ⟨j, hj⟩ := prop_th2_of_unit hm u hu_abs hu_gt ξ hν
  refine ⟨j, ?_⟩
  dsimp only
  set α : QuadraticAlgebra ℚ m 0 :=
    ξ * ((u ^ j : (QuadraticAlgebra ℚ m 0)ˣ) : QuadraticAlgebra ℚ m 0)
  set epsR : ℝ := realEmbedPos m hm.le (u : QuadraticAlgebra ℚ m 0)
  set νR : ℝ := |(Algebra.norm ℚ ξ : ℝ)|
  set B : ℝ := Real.sqrt epsR + 1 / Real.sqrt epsR
  have heps_pos : 0 < epsR := zero_lt_one.trans hu_gt
  have hmR_pos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hsqrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR_pos
  have hinv : 1 / epsR = realEmbedNeg m hm.le (u : QuadraticAlgebra ℚ m 0) := by
    have hp := realEmbedPos_mul_realEmbedNeg m hm.le (u : QuadraticAlgebra ℚ m 0)
    rw [hu_norm] at hp
    exact (eq_one_div_of_mul_eq_one_right (by simpa [epsR] using hp)).symm
  have hsum : epsR + 1 / epsR = 2 * ((u : QuadraticAlgebra ℚ m 0).re : ℝ) := by
    rw [hinv]; dsimp [epsR]; rw [realEmbedPos_apply, realEmbedNeg_apply]; ring
  have hB_sq : B ^ 2 = 2 * ((u : QuadraticAlgebra ℚ m 0).re : ℝ) + 2 := by
    dsimp [B]
    have hsqrt_cancel : Real.sqrt epsR * (1 / Real.sqrt epsR) = 1 :=
      mul_one_div_cancel (Real.sqrt_pos.mpr heps_pos).ne'
    calc
      (Real.sqrt epsR + 1 / Real.sqrt epsR) ^ 2
        = Real.sqrt epsR * Real.sqrt epsR + 2 * (Real.sqrt epsR * (1 / Real.sqrt epsR)) +
            1 / (Real.sqrt epsR * Real.sqrt epsR) := by ring
      _ = epsR + 2 + 1 / epsR := by
        rw [Real.mul_self_sqrt heps_pos.le, hsqrt_cancel]; ring
      _ = 2 * ((u : QuadraticAlgebra ℚ m 0).re : ℝ) + 2 := by linarith
  have him2 : 2 * Real.sqrt (m : ℝ) * |(α.im : ℝ)| ≤ Real.sqrt νR * B := by
    have h2 := hj.2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h2
    linarith
  have hsq := mul_self_le_mul_self (by positivity) him2
  have hsq_eq :
      (2 * Real.sqrt (m : ℝ) * |(α.im : ℝ)|) * (2 * Real.sqrt (m : ℝ) * |(α.im : ℝ)|) =
        4 * (m : ℝ) * ((α.im : ℝ) ^ 2) := by
    calc
      (2 * Real.sqrt (m : ℝ) * |(α.im : ℝ)|) * (2 * Real.sqrt (m : ℝ) * |(α.im : ℝ)|)
        = 4 * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) * (|(α.im : ℝ)| * |(α.im : ℝ)|) := by ring
      _ = 4 * (m : ℝ) * ((α.im : ℝ) ^ 2) := by
        rw [Real.mul_self_sqrt hmR_pos.le, abs_mul_abs_self, sq]
  have hrhs_sq :
      (Real.sqrt νR * B) * (Real.sqrt νR * B) =
        νR * (2 * ((u : QuadraticAlgebra ℚ m 0).re : ℝ) + 2) := by
    calc
      (Real.sqrt νR * B) * (Real.sqrt νR * B)
        = (Real.sqrt νR * Real.sqrt νR) * (B ^ 2) := by ring
      _ = νR * (2 * ((u : QuadraticAlgebra ℚ m 0).re : ℝ) + 2) := by
        rw [Real.mul_self_sqrt (abs_nonneg _), hB_sq]
  linarith

/-- Sharp repaired small-norm unit-multiple coordinate bound in a real quadratic number field
$k = \mathbb{Q}(\sqrt{m})$ for a unit $\varepsilon \in \mathcal{O}_k^\times$ with
$\sigma_+(\varepsilon) > 1$ and $\xi \in k$ of nonzero norm. -/
theorem prop_th2 {m : ℚ} (hm : 0 < m) [Fact (¬ IsSquare m)]
    (ε : (NumberField.RingOfIntegers (QuadraticAlgebra ℚ m 0))ˣ)
    (hε : 1 < realEmbedPos m hm.le
      ((ε : NumberField.RingOfIntegers (QuadraticAlgebra ℚ m 0)) : QuadraticAlgebra ℚ m 0))
    (ξ : QuadraticAlgebra ℚ m 0) (hν : |Algebra.norm ℚ ξ| ≠ 0) :
    ∃ j : ℤ,
      let η : QuadraticAlgebra ℚ m 0 :=
        (((ε ^ j : (NumberField.RingOfIntegers (QuadraticAlgebra ℚ m 0))ˣ) :
          NumberField.RingOfIntegers (QuadraticAlgebra ℚ m 0)) : QuadraticAlgebra ℚ m 0)
      let α := ξ * η
      let νR : ℝ := |(Algebra.norm ℚ ξ : ℝ)|
      let epsR : ℝ := realEmbedPos m hm.le
        ((ε : NumberField.RingOfIntegers (QuadraticAlgebra ℚ m 0)) : QuadraticAlgebra ℚ m 0)
      let B : ℝ := Real.sqrt epsR + 1 / Real.sqrt epsR
      |(α.re : ℝ)| ≤ Real.sqrt νR / 2 * B ∧
        |(α.im : ℝ)| ≤ Real.sqrt νR / (2 * Real.sqrt (m : ℝ)) * B := by
  let algHom : NumberField.RingOfIntegers (QuadraticAlgebra ℚ m 0) →+* QuadraticAlgebra ℚ m 0 :=
    algebraMap _ _
  let u : (QuadraticAlgebra ℚ m 0)ˣ := Units.map algHom.toMonoidHom ε
  have hu_norm : |Algebra.norm ℚ (u : QuadraticAlgebra ℚ m 0)| = 1 := by
    have hmul : Algebra.norm ℤ (ε : NumberField.RingOfIntegers (QuadraticAlgebra ℚ m 0)) *
        Algebra.norm ℤ ((ε⁻¹ : (NumberField.RingOfIntegers (QuadraticAlgebra ℚ m 0))ˣ) :
          NumberField.RingOfIntegers (QuadraticAlgebra ℚ m 0)) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have habsZ :
        |Algebra.norm ℤ (ε : NumberField.RingOfIntegers (QuadraticAlgebra ℚ m 0))| = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hmul with h | h <;> simp [h]
    have hcoe :
        ((Algebra.norm ℤ (ε : NumberField.RingOfIntegers (QuadraticAlgebra ℚ m 0)) : ℤ) : ℚ) =
          Algebra.norm ℚ (u : QuadraticAlgebra ℚ m 0) :=
      Algebra.coe_norm_int _
    rw [← hcoe]
    exact_mod_cast habsZ
  obtain ⟨j, hj⟩ := prop_th2_of_unit hm u hu_norm hε ξ hν
  refine ⟨j, ?_⟩
  have hmap :
      (((ε ^ j : (NumberField.RingOfIntegers (QuadraticAlgebra ℚ m 0))ˣ) :
        NumberField.RingOfIntegers (QuadraticAlgebra ℚ m 0)) : QuadraticAlgebra ℚ m 0) =
      ((u ^ j : (QuadraticAlgebra ℚ m 0)ˣ) : QuadraticAlgebra ℚ m 0) := by
    change algHom ((ε ^ j : _) : _) = ((Units.map algHom.toMonoidHom ε ^ j : _) : _)
    rw [← map_zpow]
    rfl
  have hu_val : (u : QuadraticAlgebra ℚ m 0) =
      ((ε : NumberField.RingOfIntegers (QuadraticAlgebra ℚ m 0)) : QuadraticAlgebra ℚ m 0) := rfl
  dsimp only
  simpa only [hmap, hu_val] using hj

/-! ### Counterexamples to strict `<` in Proposition `\label{th2}` -/

private lemma pellThree_unit_pow_coords (j : ℤ) :
    let u : (QuadraticAlgebra ℚ 3 0)ˣ :=
      ⟨⟨2, 1⟩, ⟨2, -1⟩,
        by ext
           · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]; dsimp; norm_num
           · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]; dsimp; norm_num,
        by ext
           · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]; dsimp; norm_num
           · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]; dsimp; norm_num⟩
    ∃ a b : ℤ, ((u ^ j : (QuadraticAlgebra ℚ 3 0)ˣ) : QuadraticAlgebra ℚ 3 0) = ⟨a, b⟩ ∧
      a ^ 2 - 3 * b ^ 2 = 1 := by
  intro u
  have hstep : ∀ n : ℕ, ∃ a b : ℤ,
      ((u ^ n : (QuadraticAlgebra ℚ 3 0)ˣ) : QuadraticAlgebra ℚ 3 0) = ⟨a, b⟩ ∧
        a ^ 2 - 3 * b ^ 2 = 1 := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, 0, ?_, by norm_num⟩
      rw [pow_zero, Units.val_one]
      ext
      · rw [QuadraticAlgebra.re_one]; simp
      · rw [QuadraticAlgebra.im_one]; simp
    | succ n ih =>
      obtain ⟨a, b, hab, hnorm⟩ := ih
      refine ⟨2 * a + 3 * b, a + 2 * b, ?_, by linear_combination hnorm⟩
      rw [pow_succ, Units.val_mul, hab]
      ext
      · rw [QuadraticAlgebra.re_mul]; dsimp [u]; push_cast; ring
      · rw [QuadraticAlgebra.im_mul]; dsimp [u]; push_cast; ring
  rcases j with n | n
  · simpa using hstep n
  · obtain ⟨a, b, hab, hnorm⟩ := hstep (n + 1)
    refine ⟨a, -b, ?_, by linear_combination hnorm⟩
    rw [zpow_negSucc]
    let v : (QuadraticAlgebra ℚ 3 0)ˣ := u ^ (n + 1)
    have hmul : (⟨(a : ℚ), ((-b : ℤ) : ℚ)⟩ : QuadraticAlgebra ℚ 3 0) * (v : _) = 1 := by
      have hv : (v : QuadraticAlgebra ℚ 3 0) = ⟨a, b⟩ := hab
      have hnormQ : (a : ℚ) ^ 2 - 3 * (b : ℚ) ^ 2 = 1 := by exact_mod_cast hnorm
      rw [hv]
      ext
      · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]; dsimp
        linear_combination hnormQ
      · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]; dsimp; ring
    have hinv :
        ((v⁻¹ : (QuadraticAlgebra ℚ 3 0)ˣ) : QuadraticAlgebra ℚ 3 0) =
          ⟨(a : ℚ), ((-b : ℤ) : ℚ)⟩ := by
      calc
        ((v⁻¹ : (QuadraticAlgebra ℚ 3 0)ˣ) : QuadraticAlgebra ℚ 3 0)
          = ((v⁻¹ : (QuadraticAlgebra ℚ 3 0)ˣ) : QuadraticAlgebra ℚ 3 0) * 1 := (mul_one _).symm
        _ = ((v⁻¹ : (QuadraticAlgebra ℚ 3 0)ˣ) : QuadraticAlgebra ℚ 3 0) *
              ((v : QuadraticAlgebra ℚ 3 0) * ⟨(a : ℚ), ((-b : ℤ) : ℚ)⟩) := by
            rw [mul_comm (v : QuadraticAlgebra ℚ 3 0), hmul]
        _ = (((v⁻¹ : (QuadraticAlgebra ℚ 3 0)ˣ) : QuadraticAlgebra ℚ 3 0) *
              (v : QuadraticAlgebra ℚ 3 0)) * ⟨(a : ℚ), ((-b : ℤ) : ℚ)⟩ := (mul_assoc _ _ _).symm
        _ = 1 * ⟨(a : ℚ), ((-b : ℤ) : ℚ)⟩ := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        _ = ⟨(a : ℚ), ((-b : ℤ) : ℚ)⟩ := one_mul _
    have hvp : (v⁻¹ : (QuadraticAlgebra ℚ 3 0)ˣ) = u⁻¹ ^ (n + 1) := by
      dsimp [v]; rw [inv_pow]
    change ((u⁻¹ ^ (n + 1) : (QuadraticAlgebra ℚ 3 0)ˣ) : QuadraticAlgebra ℚ 3 0) = _
    rw [← hvp, hinv]

private lemma pellThree_B_eq_sqrt_six :
    let u : (QuadraticAlgebra ℚ 3 0)ˣ :=
      ⟨⟨2, 1⟩, ⟨2, -1⟩,
        by ext
           · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]; dsimp; norm_num
           · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]; dsimp; norm_num,
        by ext
           · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]; dsimp; norm_num
           · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]; dsimp; norm_num⟩
    let epsR : ℝ := realEmbedPos 3 (by norm_num) (u : QuadraticAlgebra ℚ 3 0)
    Real.sqrt epsR + 1 / Real.sqrt epsR = Real.sqrt 6 := by
  intro u epsR
  have heps_pos : 0 < epsR := by dsimp [epsR, u]; rw [realEmbedPos_apply]; positivity
  have hinv : 1 / epsR = realEmbedNeg 3 (by norm_num) (u : QuadraticAlgebra ℚ 3 0) := by
    have hp := realEmbedPos_mul_realEmbedNeg 3 (by norm_num) (u : QuadraticAlgebra ℚ 3 0)
    have hun : Algebra.norm ℚ (u : QuadraticAlgebra ℚ 3 0) = 1 := by
      rw [algebraNorm_quadraticAlgebra_eq]; dsimp [u]; norm_num
    rw [hun] at hp
    exact (eq_one_div_of_mul_eq_one_right (by simpa [epsR] using hp)).symm
  have hsum : epsR + 1 / epsR = 4 := by
    rw [hinv]; dsimp [epsR, u]; rw [realEmbedPos_apply, realEmbedNeg_apply]; dsimp; ring
  have hB_sq : (Real.sqrt epsR + 1 / Real.sqrt epsR) ^ 2 = 6 := by
    have hsqrt_cancel : Real.sqrt epsR * (1 / Real.sqrt epsR) = 1 :=
      mul_one_div_cancel (Real.sqrt_pos.mpr heps_pos).ne'
    calc
      (Real.sqrt epsR + 1 / Real.sqrt epsR) ^ 2
        = Real.sqrt epsR * Real.sqrt epsR + 2 * (Real.sqrt epsR * (1 / Real.sqrt epsR)) +
            1 / (Real.sqrt epsR * Real.sqrt epsR) := by ring
      _ = epsR + 2 + 1 / epsR := by
        rw [Real.mul_self_sqrt heps_pos.le, hsqrt_cancel]; ring
      _ = 6 := by linarith
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt epsR + 1 / Real.sqrt epsR), hB_sq]

/-- Counterexample to the strict real-part bound in Proposition `\label{th2}`: in
$\mathbb{Q}(\sqrt{3})$ with $\varepsilon = 2 + \sqrt{3}$ ($B = \sqrt{6}$), $\xi = 3 - \sqrt{3}$
has $|N(\xi)| = 6 \ne 0$ and $(\sqrt{\nu} / 2) B = 3$, yet every power
$\xi \varepsilon^j = a + b\sqrt{3}$ has $|a| \ge 3$ (attaining $|a| = 3$ at $j = 0$). -/
theorem prop_th2_strict_counterexample_re :
    let u : (QuadraticAlgebra ℚ 3 0)ˣ :=
      ⟨⟨2, 1⟩, ⟨2, -1⟩,
        by ext
           · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]; dsimp; norm_num
           · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]; dsimp; norm_num,
        by ext
           · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]; dsimp; norm_num
           · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]; dsimp; norm_num⟩
    let ξ : QuadraticAlgebra ℚ 3 0 := ⟨3, -1⟩
    let epsR : ℝ := realEmbedPos 3 (by norm_num) (u : QuadraticAlgebra ℚ 3 0)
    let νR : ℝ := |(Algebra.norm ℚ ξ : ℝ)|
    let B : ℝ := Real.sqrt epsR + 1 / Real.sqrt epsR
    |Algebra.norm ℚ ξ| = 6 ∧
      Real.sqrt νR / 2 * B = 3 ∧
      ∀ j : ℤ,
        let α := ξ * ((u ^ j : (QuadraticAlgebra ℚ 3 0)ˣ) : QuadraticAlgebra ℚ 3 0)
        3 ≤ |(α.re : ℝ)| := by
  intro u ξ epsR νR B
  have hnorm_ξ : Algebra.norm ℚ ξ = 6 := by
    rw [algebraNorm_quadraticAlgebra_eq]; dsimp [ξ]; norm_num
  have hνR : νR = 6 := by dsimp [νR]; rw [hnorm_ξ]; norm_num
  refine ⟨by rw [hnorm_ξ]; norm_num, ?_, ?_⟩
  · rw [hνR, show B = Real.sqrt 6 from pellThree_B_eq_sqrt_six, div_mul_eq_mul_div,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num
  · intro j α
    obtain ⟨a, b, huj, hpell⟩ := pellThree_unit_pow_coords j
    have hα_re : α.re = ((3 * a - 3 * b : ℤ) : ℚ) := by
      dsimp [α, ξ]
      rw [huj]
      change (({ re := (3 : ℚ), im := (-1 : ℚ) } : QuadraticAlgebra ℚ 3 0) * ⟨a, b⟩).re = _
      rw [QuadraticAlgebra.re_mul]; dsimp; push_cast; ring
    have hnorm_α : (3 * a - 3 * b) ^ 2 - 3 * (3 * b - a) ^ 2 = 6 := by
      linear_combination 6 * hpell
    have hb_ne : 3 * b - a ≠ 0 := by
      intro h0; rw [h0] at hnorm_α
      have hsq : (3 * a - 3 * b) ^ 2 = 6 := by linarith
      have hdvd9 : 9 ∣ (3 * a - 3 * b) ^ 2 := ⟨(a - b) ^ 2, by ring⟩
      rw [hsq] at hdvd9
      norm_num at hdvd9
    have hsq_ge : 9 ≤ (3 * a - 3 * b) ^ 2 := by
      have : 1 ≤ (3 * b - a) ^ 2 := sq_pos_of_ne_zero hb_ne
      linarith
    have habs_ge : (3 : ℤ) ≤ |3 * a - 3 * b| := by
      nlinarith [sq_abs (3 * a - 3 * b), abs_nonneg (3 * a - 3 * b)]
    rw [hα_re, Rat.cast_intCast]
    exact_mod_cast habs_ge

/-- Counterexample to the strict imaginary-part bound in Proposition `\label{th2}`: in
$\mathbb{Q}(\sqrt{3})$ with $\varepsilon = 2 + \sqrt{3}$ ($B = \sqrt{6}$), $\xi = 3 + 3\sqrt{3}$ has
$|N(\xi)| = 18 \ne 0$ and $(\sqrt{\nu} / (2 \sqrt{3})) B = 3$, yet every power
$\xi \varepsilon^j = a + b\sqrt{3}$ has $|b| \ge 3$ (attaining $|b| = 3$ at $j = 0$). -/
theorem prop_th2_strict_counterexample_im :
    let u : (QuadraticAlgebra ℚ 3 0)ˣ :=
      ⟨⟨2, 1⟩, ⟨2, -1⟩,
        by ext
           · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]; dsimp; norm_num
           · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]; dsimp; norm_num,
        by ext
           · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]; dsimp; norm_num
           · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]; dsimp; norm_num⟩
    let ξ : QuadraticAlgebra ℚ 3 0 := ⟨3, 3⟩
    let epsR : ℝ := realEmbedPos 3 (by norm_num) (u : QuadraticAlgebra ℚ 3 0)
    let νR : ℝ := |(Algebra.norm ℚ ξ : ℝ)|
    let B : ℝ := Real.sqrt epsR + 1 / Real.sqrt epsR
    |Algebra.norm ℚ ξ| = 18 ∧
      Real.sqrt νR / (2 * Real.sqrt 3) * B = 3 ∧
      ∀ j : ℤ,
        let α := ξ * ((u ^ j : (QuadraticAlgebra ℚ 3 0)ˣ) : QuadraticAlgebra ℚ 3 0)
        3 ≤ |(α.im : ℝ)| := by
  intro u ξ epsR νR B
  have hnorm_ξ : Algebra.norm ℚ ξ = -18 := by
    rw [algebraNorm_quadraticAlgebra_eq]; dsimp [ξ]; norm_num
  have hνR : νR = 18 := by dsimp [νR]; rw [hnorm_ξ]; norm_num
  refine ⟨by rw [hnorm_ξ]; norm_num, ?_, ?_⟩
  · rw [hνR, show B = Real.sqrt 6 from pellThree_B_eq_sqrt_six,
      show (18 : ℝ) = 3 * 6 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    calc
      Real.sqrt 3 * Real.sqrt 6 / (2 * Real.sqrt 3) * Real.sqrt 6
        = (Real.sqrt 3 / Real.sqrt 3) * ((Real.sqrt 6 * Real.sqrt 6) / 2) := by ring
      _ = 1 * (6 / 2) := by rw [div_self hs3, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      _ = 3 := by norm_num
  · intro j α
    obtain ⟨a, b, huj, hpell⟩ := pellThree_unit_pow_coords j
    have hα_im : α.im = ((3 * (a + b) : ℤ) : ℚ) := by
      dsimp [α, ξ]
      rw [huj]
      change (({ re := (3 : ℚ), im := (3 : ℚ) } : QuadraticAlgebra ℚ 3 0) * ⟨a, b⟩).im = _
      rw [QuadraticAlgebra.im_mul]; dsimp; push_cast; ring
    have hab_ne : a + b ≠ 0 := by
      intro h0
      have ha : a = -b := by linarith
      rw [ha] at hpell
      nlinarith [sq_nonneg b]
    have habs_ge : (3 : ℤ) ≤ |3 * (a + b)| := by
      have : 1 ≤ |a + b| := Int.one_le_abs hab_ne
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 3)]
      omega
    rw [hα_im, Rat.cast_intCast]
    exact_mod_cast habs_ge

private lemma not_isSquare_three_rat : ¬ IsSquare (3 : ℚ) := by
  have : Fact (¬ IsSquare (3 : ℤ)) := ⟨by
    rintro ⟨r, hr⟩
    have h1 : r ^ 2 = 3 := by rw [sq, ← hr]
    have h2 : |r| ≤ 1 ∨ 2 ≤ |r| := by omega
    rcases h2 with h | h <;> nlinarith [sq_abs r, abs_nonneg r]⟩
  simpa using (Rat.instFactNotIsSquareIntCast 3).out

private lemma isIntegral_omega_three :
    IsIntegral ℤ (QuadraticAlgebra.omega : QuadraticAlgebra ℚ 3 0) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C 3,
    Polynomial.monic_X_pow_sub_C (3 : ℤ) (by norm_num), ?_⟩
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, sq]
  have hsq :
      (QuadraticAlgebra.omega : QuadraticAlgebra ℚ 3 0) * QuadraticAlgebra.omega =
        algebraMap ℤ (QuadraticAlgebra ℚ 3 0) 3 := by
    ext
    · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
        Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_one,
        zsmul_eq_mul]
      norm_num
    · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
        Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.im_smul, QuadraticAlgebra.im_one,
        zsmul_eq_mul]
      norm_num
  rw [hsq, sub_self]

private lemma isIntegral_two_add_omega_three :
    IsIntegral ℤ (⟨2, 1⟩ : QuadraticAlgebra ℚ 3 0) := by
  have h :
      (⟨2, 1⟩ : QuadraticAlgebra ℚ 3 0) =
        algebraMap ℤ (QuadraticAlgebra ℚ 3 0) 2 + QuadraticAlgebra.omega := by
    ext
    · rw [QuadraticAlgebra.re_add, Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_smul,
        QuadraticAlgebra.re_one, QuadraticAlgebra.re_omega, zsmul_eq_mul]
      norm_num
    · rw [QuadraticAlgebra.im_add, Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.im_smul,
        QuadraticAlgebra.im_one, QuadraticAlgebra.im_omega, zsmul_eq_mul]
      norm_num
  rw [h]
  exact isIntegral_algebraMap.add isIntegral_omega_three

private lemma isIntegral_two_sub_omega_three :
    IsIntegral ℤ (⟨2, -1⟩ : QuadraticAlgebra ℚ 3 0) := by
  have h :
      (⟨2, -1⟩ : QuadraticAlgebra ℚ 3 0) =
        algebraMap ℤ (QuadraticAlgebra ℚ 3 0) 2 - QuadraticAlgebra.omega := by
    ext
    · rw [QuadraticAlgebra.re_sub, Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_smul,
        QuadraticAlgebra.re_one, QuadraticAlgebra.re_omega, zsmul_eq_mul]
      norm_num
    · rw [QuadraticAlgebra.im_sub, Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.im_smul,
        QuadraticAlgebra.im_one, QuadraticAlgebra.im_omega, zsmul_eq_mul]
      norm_num
  rw [h]
  exact isIntegral_algebraMap.sub isIntegral_omega_three

private noncomputable def pellThreeRingOfIntegersUnit (hns : Fact (¬ IsSquare (3 : ℚ))) :
    (NumberField.RingOfIntegers (QuadraticAlgebra ℚ 3 0))ˣ :=
  ⟨⟨⟨2, 1⟩, isIntegral_two_add_omega_three⟩,
   ⟨⟨2, -1⟩, isIntegral_two_sub_omega_three⟩,
    by
      apply NumberField.RingOfIntegers.ext
      change (⟨2, 1⟩ : QuadraticAlgebra ℚ 3 0) * ⟨2, -1⟩ = 1
      ext
      · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]; dsimp; norm_num
      · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]; dsimp; norm_num,
    by
      apply NumberField.RingOfIntegers.ext
      change (⟨2, -1⟩ : QuadraticAlgebra ℚ 3 0) * ⟨2, 1⟩ = 1
      ext
      · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]; dsimp; norm_num
      · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]; dsimp; norm_num⟩

/-- Non-vacuity witness for `prop_th2`: in $\mathbb{Q}(\sqrt{3})$, the element
$\varepsilon = 2 + \sqrt{3}$ is a genuine unit of the ring of integers $\mathcal{O}_k^\times$ with
$\sigma_+(\varepsilon) > 1$, and $\xi = 3 - \sqrt{3}$ has nonzero norm. -/
theorem prop_th2_nonvacuous :
    ∃ (m : ℚ) (hm : 0 < m) (_ : Fact (¬ IsSquare m))
      (ε : (NumberField.RingOfIntegers (QuadraticAlgebra ℚ m 0))ˣ)
      (ξ : QuadraticAlgebra ℚ m 0),
      1 < realEmbedPos m hm.le
        ((ε : NumberField.RingOfIntegers (QuadraticAlgebra ℚ m 0)) : QuadraticAlgebra ℚ m 0) ∧
      |Algebra.norm ℚ ξ| ≠ 0 := by
  have hns : Fact (¬ IsSquare (3 : ℚ)) := ⟨not_isSquare_three_rat⟩
  refine ⟨3, by norm_num, hns, pellThreeRingOfIntegersUnit hns, ⟨3, -1⟩, ?_, ?_⟩
  · change 1 < realEmbedPos 3 (by norm_num) ⟨2, 1⟩
    rw [realEmbedPos_apply]
    dsimp
    push_cast
    linarith [Real.sqrt_nonneg (3 : ℝ)]
  · rw [algebraNorm_quadraticAlgebra_eq]
    dsimp
    norm_num

/-- Ring-of-integers-typed counterexample to strict `<` in `prop_th2`: in
$k = \mathbb{Q}(\sqrt{3})$, the unit $\varepsilon = 2 + \sqrt{3} \in \mathcal{O}_k^\times$
satisfies $\sigma_+(\varepsilon) > 1$, while $\xi_1 = 3 - \sqrt{3}$ ($|N(\xi_1)| = 6$) and
$\xi_2 = 3 + 3\sqrt{3}$ ($|N(\xi_2)| = 18$) violate the strict real-part and imaginary-part
inequalities for every power $\varepsilon^j$ ($j \in \mathbb{Z}$). -/
theorem prop_th2_strict_counterexample_ringOfIntegers :
    ∃ (_ : Fact (¬ IsSquare (3 : ℚ)))
      (ε : (NumberField.RingOfIntegers (QuadraticAlgebra ℚ 3 0))ˣ)
      (ξ₁ ξ₂ : QuadraticAlgebra ℚ 3 0),
      let epsR : ℝ := realEmbedPos 3 (by norm_num)
        ((ε : NumberField.RingOfIntegers (QuadraticAlgebra ℚ 3 0)) : QuadraticAlgebra ℚ 3 0)
      let B : ℝ := Real.sqrt epsR + 1 / Real.sqrt epsR
      1 < epsR ∧
        |Algebra.norm ℚ ξ₁| = 6 ∧
        |Algebra.norm ℚ ξ₂| = 18 ∧
        (∀ j : ℤ,
          let α₁ := ξ₁ *
            (((ε ^ j : (NumberField.RingOfIntegers (QuadraticAlgebra ℚ 3 0))ˣ) :
              NumberField.RingOfIntegers (QuadraticAlgebra ℚ 3 0)) : QuadraticAlgebra ℚ 3 0)
          Real.sqrt |(Algebra.norm ℚ ξ₁ : ℝ)| / 2 * B ≤ |(α₁.re : ℝ)|) ∧
        (∀ j : ℤ,
          let α₂ := ξ₂ *
            (((ε ^ j : (NumberField.RingOfIntegers (QuadraticAlgebra ℚ 3 0))ˣ) :
              NumberField.RingOfIntegers (QuadraticAlgebra ℚ 3 0)) : QuadraticAlgebra ℚ 3 0)
          Real.sqrt |(Algebra.norm ℚ ξ₂ : ℝ)| / (2 * Real.sqrt 3) * B ≤ |(α₂.im : ℝ)|) := by
  have hns : Fact (¬ IsSquare (3 : ℚ)) := ⟨not_isSquare_three_rat⟩
  let ε : (NumberField.RingOfIntegers (QuadraticAlgebra ℚ 3 0))ˣ :=
    pellThreeRingOfIntegersUnit hns
  let u : (QuadraticAlgebra ℚ 3 0)ˣ :=
    ⟨⟨2, 1⟩, ⟨2, -1⟩,
      by ext
         · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]; dsimp; norm_num
         · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]; dsimp; norm_num,
      by ext
         · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]; dsimp; norm_num
         · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]; dsimp; norm_num⟩
  have hpow : ∀ j : ℤ,
      (((ε ^ j : (NumberField.RingOfIntegers (QuadraticAlgebra ℚ 3 0))ˣ) :
        NumberField.RingOfIntegers (QuadraticAlgebra ℚ 3 0)) : QuadraticAlgebra ℚ 3 0) =
      ((u ^ j : (QuadraticAlgebra ℚ 3 0)ˣ) : QuadraticAlgebra ℚ 3 0) := by
    intro j
    let algHom :
        NumberField.RingOfIntegers (QuadraticAlgebra ℚ 3 0) →+* QuadraticAlgebra ℚ 3 0 :=
      algebraMap _ _
    have hu_eq : Units.map algHom.toMonoidHom ε = u := Units.ext rfl
    change algHom ((ε ^ j : _) : _) = _
    rw [← hu_eq, ← map_zpow]
    rfl
  obtain ⟨hν1, hB1, hre⟩ := prop_th2_strict_counterexample_re
  obtain ⟨hν2, hB2, him⟩ := prop_th2_strict_counterexample_im
  refine ⟨hns, ε, ⟨3, -1⟩, ⟨3, 3⟩, ?_, hν1, hν2, ?_, ?_⟩
  · change 1 < realEmbedPos 3 (by norm_num) ⟨2, 1⟩
    rw [realEmbedPos_apply]
    dsimp
    push_cast
    linarith [Real.sqrt_nonneg (3 : ℝ)]
  · intro j
    dsimp only
    rw [hpow j]
    have hval :
        realEmbedPos 3 (by norm_num)
          ((ε : NumberField.RingOfIntegers (QuadraticAlgebra ℚ 3 0)) : QuadraticAlgebra ℚ 3 0) =
        realEmbedPos 3 (by norm_num) (u : QuadraticAlgebra ℚ 3 0) := rfl
    rw [hval, hB1]
    exact hre j
  · intro j
    dsimp only
    rw [hpow j]
    have hval :
        realEmbedPos 3 (by norm_num)
          ((ε : NumberField.RingOfIntegers (QuadraticAlgebra ℚ 3 0)) : QuadraticAlgebra ℚ 3 0) =
        realEmbedPos 3 (by norm_num) (u : QuadraticAlgebra ℚ 3 0) := rfl
    rw [hval, hB2]
    exact him j

/-! ### Integer coordinate-bound corollary for `QuadraticAlgebra ℤ m 0` -/

/-- Canonical $\mathbb{Z}$-algebra inclusion $\mathbb{Z}[\sqrt{m}] \to \mathbb{Q}(\sqrt{m})$. -/
noncomputable def zsqrtdToRatAlg (m : ℤ) :
    QuadraticAlgebra ℤ m 0 →ₐ[ℤ] QuadraticAlgebra ℚ (m : ℚ) 0 :=
  QuadraticAlgebra.lift ⟨QuadraticAlgebra.omega, by
    simp [QuadraticAlgebra.omega_mul_omega_eq_algebraMap, Algebra.smul_def]⟩

/-- Real part of `zsqrtdToRatAlg m z`. -/
lemma zsqrtdToRatAlg_re (m : ℤ) (z : QuadraticAlgebra ℤ m 0) :
    (zsqrtdToRatAlg m z).re = (z.re : ℚ) := by
  simp [zsqrtdToRatAlg, QuadraticAlgebra.lift_apply_apply, zsmul_eq_mul]

/-- Imaginary part of `zsqrtdToRatAlg m z`. -/
lemma zsqrtdToRatAlg_im (m : ℤ) (z : QuadraticAlgebra ℤ m 0) :
    (zsqrtdToRatAlg m z).im = (z.im : ℚ) := by
  simp [zsqrtdToRatAlg, QuadraticAlgebra.lift_apply_apply, zsmul_eq_mul]

/-- Algebra norm compatibility for `zsqrtdToRatAlg m z`. -/
lemma zsqrtdToRatAlg_norm (m : ℤ) (z : QuadraticAlgebra ℤ m 0) :
    Algebra.norm ℚ (zsqrtdToRatAlg m z) = ((z.norm : ℤ) : ℚ) := by
  rw [algebraNorm_quadraticAlgebra_eq, zsqrtdToRatAlg_re, zsqrtdToRatAlg_im,
    QuadraticAlgebra.norm_def]
  push_cast; ring

/-- Compatibility of integer unit powers with `zsqrtdToRatAlg m`. -/
lemma zsqrtd_to_rat_zpow {m : ℤ}
    (u : (QuadraticAlgebra ℤ m 0)ˣ) (hu_norm : u.val.norm = 1) (j : ℤ) :
    let ι := zsqrtdToRatAlg m
    let uQ : (QuadraticAlgebra ℚ (m : ℚ) 0)ˣ :=
      ⟨ι u.val, ι u.inv, by rw [← map_mul, u.val_inv, map_one],
        by rw [← map_mul, u.inv_val, map_one]⟩
    ι ((u ^ j : (QuadraticAlgebra ℤ m 0)ˣ).val) =
        ((uQ ^ j : (QuadraticAlgebra ℚ (m : ℚ) 0)ˣ) : QuadraticAlgebra ℚ (m : ℚ) 0) ∧
      (u ^ j : (QuadraticAlgebra ℤ m 0)ˣ).val.norm = 1 := by
  intro ι uQ
  rcases j with n | n
  · refine ⟨by simp [uQ, map_pow], by simp [hu_norm]⟩
  · rw [zpow_negSucc, zpow_negSucc]
    let v : (QuadraticAlgebra ℤ m 0)ˣ := u ^ (n + 1)
    let vQ : (QuadraticAlgebra ℚ (m : ℚ) 0)ˣ := uQ ^ (n + 1)
    have hvQ : (vQ : QuadraticAlgebra ℚ (m : ℚ) 0) = ι (v : QuadraticAlgebra ℤ m 0) := by
      dsimp [vQ, v, uQ]; simp [map_pow]
    have h1 : ((v⁻¹ : (QuadraticAlgebra ℤ m 0)ˣ) : QuadraticAlgebra ℤ m 0) * (v : _) = 1 := by
      simp
    refine ⟨?_, ?_⟩
    · have hmulQ :
          ι ((v⁻¹ : (QuadraticAlgebra ℤ m 0)ˣ) : QuadraticAlgebra ℤ m 0) *
            (vQ : QuadraticAlgebra ℚ (m : ℚ) 0) = 1 := by
        rw [hvQ, ← map_mul, h1, map_one]
      calc
        ι ((v⁻¹ : (QuadraticAlgebra ℤ m 0)ˣ) : QuadraticAlgebra ℤ m 0)
          = ι ((v⁻¹ : (QuadraticAlgebra ℤ m 0)ˣ) : QuadraticAlgebra ℤ m 0) * 1 := (mul_one _).symm
        _ = ι ((v⁻¹ : (QuadraticAlgebra ℤ m 0)ˣ) : QuadraticAlgebra ℤ m 0) *
              ((vQ : QuadraticAlgebra ℚ (m : ℚ) 0) *
                ((vQ⁻¹ : (QuadraticAlgebra ℚ (m : ℚ) 0)ˣ) : QuadraticAlgebra ℚ (m : ℚ) 0)) := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        _ = (ι ((v⁻¹ : (QuadraticAlgebra ℤ m 0)ˣ) : QuadraticAlgebra ℤ m 0) *
              (vQ : QuadraticAlgebra ℚ (m : ℚ) 0)) *
              ((vQ⁻¹ : (QuadraticAlgebra ℚ (m : ℚ) 0)ˣ) : QuadraticAlgebra ℚ (m : ℚ) 0) :=
            (mul_assoc _ _ _).symm
        _ = 1 * ((vQ⁻¹ : (QuadraticAlgebra ℚ (m : ℚ) 0)ˣ) : QuadraticAlgebra ℚ (m : ℚ) 0) := by
            rw [hmulQ]
        _ = ((vQ⁻¹ : (QuadraticAlgebra ℚ (m : ℚ) 0)ˣ) : QuadraticAlgebra ℚ (m : ℚ) 0) :=
            one_mul _
    · have hmul : ((v⁻¹ : (QuadraticAlgebra ℤ m 0)ˣ) : QuadraticAlgebra ℤ m 0).norm *
          (v : QuadraticAlgebra ℤ m 0).norm = 1 := by
        rw [← map_mul, h1, QuadraticAlgebra.norm_one]
      have hv_norm : (v : QuadraticAlgebra ℤ m 0).norm = 1 := by
        dsimp [v]; simp [hu_norm]
      rwa [hv_norm, mul_one] at hmul

private lemma prop_th2_zsqrtd_im_bound {m : ℤ} (hm : 0 < m)
    (u : (QuadraticAlgebra ℤ m 0)ˣ) (hu_norm : u.val.norm = 1)
    (hu_gt : 1 < (u.val.re : ℝ) + (u.val.im : ℝ) * Real.sqrt (m : ℝ))
    (ξ : QuadraticAlgebra ℤ m 0) (hν : ξ.norm ≠ 0) :
    ∃ a b : ℤ, |a ^ 2 - m * b ^ 2| = |ξ.norm| ∧
      4 * m * b ^ 2 ≤ |ξ.norm| * (2 * u.val.re + 2) := by
  let ι := zsqrtdToRatAlg m
  let uQ : (QuadraticAlgebra ℚ (m : ℚ) 0)ˣ :=
    ⟨ι u.val, ι u.inv, by rw [← map_mul, u.val_inv, map_one], by rw [← map_mul, u.inv_val, map_one]⟩
  have huQ_norm : Algebra.norm ℚ (uQ : QuadraticAlgebra ℚ (m : ℚ) 0) = 1 := by
    change Algebra.norm ℚ (ι u.val) = 1
    rw [zsqrtdToRatAlg_norm, hu_norm]; norm_num
  have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have huQ_gt : 1 < realEmbedPos (m : ℚ) hmQ.le (uQ : QuadraticAlgebra ℚ (m : ℚ) 0) := by
    change 1 < realEmbedPos (m : ℚ) hmQ.le (ι u.val)
    rw [realEmbedPos_apply, zsqrtdToRatAlg_re, zsqrtdToRatAlg_im]; simpa using hu_gt
  have hνQ : |Algebra.norm ℚ (ι ξ)| ≠ 0 := by
    rw [zsqrtdToRatAlg_norm]; exact_mod_cast abs_ne_zero.mpr hν
  obtain ⟨j, hj⟩ := prop_th2_of_unit_im_sq hmQ uQ huQ_norm huQ_gt (ι ξ) hνQ
  let αZ : QuadraticAlgebra ℤ m 0 := ξ * (u ^ j : (QuadraticAlgebra ℤ m 0)ˣ).val
  obtain ⟨hpow_coe, hu_pow_norm⟩ := zsqrtd_to_rat_zpow u hu_norm j
  have hα_eq : ι αZ = ι ξ * ((uQ ^ j : (QuadraticAlgebra ℚ (m : ℚ) 0)ˣ) :
      QuadraticAlgebra ℚ (m : ℚ) 0) := by
    dsimp [αZ]; rw [map_mul, hpow_coe]
  refine ⟨αZ.re, αZ.im, ?_, ?_⟩
  · have hnormZ : αZ.norm = ξ.norm := by
      dsimp [αZ]; rw [map_mul, hu_pow_norm, mul_one]
    rw [← hnormZ, QuadraticAlgebra.norm_def]
    ring_nf
  · dsimp only at hj
    rw [← hα_eq, zsqrtdToRatAlg_im, zsqrtdToRatAlg_norm] at hj
    have huQ_re : ((uQ : QuadraticAlgebra ℚ (m : ℚ) 0).re : ℝ) = (u.val.re : ℝ) := by
      change ((ι u.val).re : ℝ) = _; rw [zsqrtdToRatAlg_re]; norm_cast
    rw [huQ_re] at hj
    have hcast : |(((ξ.norm : ℤ) : ℚ) : ℝ)| = ((|ξ.norm| : ℤ) : ℝ) := by
      rw [Rat.cast_intCast, ← Int.cast_abs]
    rw [hcast] at hj
    exact_mod_cast hj

/-! ### Proposition `\label{th4}`: small norms for `m = n^2 - 1` -/

private lemma prop_th4_im_bound {n : ℕ} (hn : 2 ≤ n) {x y ν : ℤ}
    (hν_pos : 0 < ν) (heq : |x ^ 2 - ((n : ℤ) ^ 2 - 1) * y ^ 2| = ν) :
    ∃ a b : ℤ, |a ^ 2 - ((n : ℤ) ^ 2 - 1) * b ^ 2| = ν ∧ 2 * ((n : ℤ) - 1) * b ^ 2 ≤ ν := by
  let m : ℤ := (n : ℤ) ^ 2 - 1
  have hnZ : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hm_pos : 0 < m := by dsimp [m]; nlinarith
  let u : (QuadraticAlgebra ℤ m 0)ˣ :=
    ⟨⟨n, 1⟩, ⟨n, -1⟩,
      by ext
         · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]; dsimp [m]; ring
         · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]; dsimp [m]; ring,
      by ext
         · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]; dsimp [m]; ring
         · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]; dsimp [m]; ring⟩
  have hu_norm : u.val.norm = 1 := by
    rw [QuadraticAlgebra.norm_def]; dsimp [u, m]; ring
  have hu_gt : 1 < (u.val.re : ℝ) + (u.val.im : ℝ) * Real.sqrt (m : ℝ) := by
    simp only [u, Int.cast_natCast, Int.cast_one, one_mul]
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Real.sqrt_nonneg (m : ℝ)]
  let ξ : QuadraticAlgebra ℤ m 0 := ⟨x, y⟩
  have hξ_norm : |ξ.norm| = ν := by
    rw [QuadraticAlgebra.norm_def]
    have hpow : ξ.re * ξ.re + 0 * ξ.re * ξ.im - m * ξ.im * ξ.im = x ^ 2 - m * y ^ 2 := by
      dsimp [ξ]; ring
    rw [hpow]; exact heq
  have hξ_ne : ξ.norm ≠ 0 := by intro h0; rw [h0, abs_zero] at hξ_norm; omega
  obtain ⟨a, b, hab_eq, hb_bound⟩ := prop_th2_zsqrtd_im_bound hm_pos u hu_norm hu_gt ξ hξ_ne
  rw [hξ_norm] at hab_eq hb_bound
  refine ⟨a, b, hab_eq, ?_⟩
  have h1 : 4 * ((n : ℤ) ^ 2 - 1) * b ^ 2 ≤ ν * (2 * (n : ℤ) + 2) := by
    simpa [m, u] using hb_bound
  nlinarith

/-- Extended small-norm classification for $m = n^2 - 1$ with $n \ge 3$: if
$|x^2 - (n^2 - 1) y^2| = \nu$ has an integral solution with $0 < \nu < 2n + 1$, then either
$\nu$ is a square or $\nu = 2n - 2$. -/
theorem prop_th4_extended {n : ℕ} (hn : 3 ≤ n) {x y ν : ℤ}
    (hν_pos : 0 < ν) (hν_lt : ν < 2 * (n : ℤ) + 1)
    (heq : |x ^ 2 - ((n : ℤ) ^ 2 - 1) * y ^ 2| = ν) :
    IsSquare ν ∨ ν = 2 * (n : ℤ) - 2 := by
  have hnZ : (3 : ℤ) ≤ n := by exact_mod_cast hn
  obtain ⟨a, b, hab_eq, hmul⟩ := prop_th4_im_bound (by omega : 2 ≤ n) hν_pos heq
  rcases eq_or_ne b 0 with rfl | hb_ne
  · left
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
      abs_sq] at hab_eq
    exact ⟨|a|, by rw [← hab_eq, sq, abs_mul_abs_self]⟩
  · have hb_sq_eq1 : b ^ 2 = 1 := by
      have hb_sq_lt : b ^ 2 < 4 := by nlinarith [sq_nonneg b]
      have : |b| < 2 := by nlinarith [sq_abs b, abs_nonneg b]
      have hba := abs_lt.mp this
      have : b = 1 ∨ b = -1 := by omega
      rcases this with rfl | rfl <;> ring
    have hab_one : |a ^ 2 - ((n : ℤ) ^ 2 - 1)| = ν := by simpa [hb_sq_eq1] using hab_eq
    let k : ℕ := a.natAbs
    have ha_sq : a ^ 2 = (k : ℤ) ^ 2 := (Int.natAbs_sq a).symm
    rcases lt_trichotomy k (n - 1) with hk_lt | hk_eq0 | hk_gt
    · exfalso
      have hk_le : (k : ℤ) ≤ (n : ℤ) - 2 := by omega
      have hsq_le : a ^ 2 ≤ ((n : ℤ) - 2) ^ 2 := by
        rw [ha_sq]; nlinarith [Nat.cast_nonneg (α := ℤ) k]
      have hdiff : 4 * (n : ℤ) - 5 ≤ ((n : ℤ) ^ 2 - 1) - a ^ 2 := by nlinarith
      have habs : ((n : ℤ) ^ 2 - 1) - a ^ 2 = ν := by
        rw [← hab_one, abs_of_nonpos (by linarith)]; ring
      omega
    · right
      have hk_cast : (k : ℤ) = (n : ℤ) - 1 := by omega
      rw [ha_sq, hk_cast] at hab_one
      have hneg : ((n : ℤ) - 1) ^ 2 - ((n : ℤ) ^ 2 - 1) < 0 := by nlinarith
      rw [abs_of_neg hneg] at hab_one
      linarith
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_gt) with hk_eq | hk_gt2
      · left
        have hk_n : k = n := by omega
        rw [ha_sq, hk_n] at hab_one
        have : ((n : ℤ) ^ 2 - ((n : ℤ) ^ 2 - 1)) = 1 := by ring
        rw [this, abs_one] at hab_one
        exact ⟨1, by omega⟩
      · exfalso
        have hk_ge : (n : ℤ) + 1 ≤ (k : ℤ) := by omega
        have hsq_ge : ((n : ℤ) + 1) ^ 2 ≤ a ^ 2 := by
          rw [ha_sq]; nlinarith [Nat.cast_nonneg (α := ℤ) k]
        have hdiff : 2 * (n : ℤ) + 2 ≤ a ^ 2 - ((n : ℤ) ^ 2 - 1) := by nlinarith
        have habs : a ^ 2 - ((n : ℤ) ^ 2 - 1) = ν := by
          rw [← hab_one, abs_of_nonneg (by linarith)]
        omega

/-- Small-norm classification for $m = n^2 - 1$ with $n \ge 2$: if $|x^2 - (n^2 - 1) y^2| = \nu$
has an integral solution with $0 < \nu < 2n - 2$, then $\nu$ is a perfect square. -/
theorem prop_th4 {n : ℕ} (hn : 2 ≤ n) {x y ν : ℤ}
    (hν_pos : 0 < ν) (hν_lt : ν < 2 * (n : ℤ) - 2)
    (heq : |x ^ 2 - ((n : ℤ) ^ 2 - 1) * y ^ 2| = ν) :
    IsSquare ν := by
  have hnZ : (2 : ℤ) ≤ n := by exact_mod_cast hn
  obtain ⟨a, b, hab_eq, hmul⟩ := prop_th4_im_bound hn hν_pos heq
  have hb0 : b = 0 := by
    by_contra hne
    have h1 : 1 ≤ b ^ 2 := sq_pos_of_ne_zero hne
    have h2 : 2 * ((n : ℤ) - 1) ≤ 2 * ((n : ℤ) - 1) * b ^ 2 := by nlinarith
    omega
  subst hb0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
    abs_sq] at hab_eq
  exact ⟨|a|, by rw [← hab_eq, sq, abs_mul_abs_self]⟩

/-! ### Proposition `\label{th4b}`: small norms for `m = n^2 - 4` (`n` odd) -/

/-- Small-norm table for $m = n^2 - 4$ with $\varepsilon = (n + \sqrt{m}) / 2$ in
$\mathbb{Q}(\sqrt{m})$: $N(\varepsilon + 1) = 2 + n$, $N(\varepsilon - 1) = 2 - n$,
$N(2\varepsilon + 1) = 5 + 2n$, and $N(2\varepsilon - 1) = 5 - 2n$. -/
theorem prop_th4b_small_norm_table (n : ℤ) :
    let m : ℚ := (n : ℚ) ^ 2 - 4
    let ε : QuadraticAlgebra ℚ m 0 := ⟨(n : ℚ) / 2, 1 / 2⟩
    Algebra.norm ℚ (ε + 1) = 2 + n ∧
      Algebra.norm ℚ (ε - 1) = 2 - n ∧
      Algebra.norm ℚ (2 * ε + 1) = 5 + 2 * n ∧
      Algebra.norm ℚ (2 * ε - 1) = 5 - 2 * n := by
  intro m ε
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [algebraNorm_quadraticAlgebra_eq, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    dsimp [ε, m]; ring
  · rw [algebraNorm_quadraticAlgebra_eq, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    dsimp [ε, m]; ring
  · rw [algebraNorm_quadraticAlgebra_eq, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_one,
      QuadraticAlgebra.im_one, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
    dsimp [ε, m]; ring
  · rw [algebraNorm_quadraticAlgebra_eq, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_one,
      QuadraticAlgebra.im_one, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
    dsimp [ε, m]; ring

private lemma mem_toSubalgebra_mod_four_eq_one_iff {m : ℤ} (hm4 : m % 4 = 1)
    (z : QuadraticAlgebra ℚ (m : ℚ) 0) :
    z ∈ TauCeti.QuadraticOrder.toSubalgebra m (Or.inr hm4) ↔
      ∃ u v : ℤ, u % 2 = v % 2 ∧ z = ⟨(u : ℚ) / 2, (v : ℚ) / 2⟩ := by
  rw [TauCeti.QuadraticOrder.mem_toSubalgebra_iff]
  constructor
  · rintro ⟨r, s, rfl⟩
    refine ⟨2 * r + m * s, s, ?_, ?_⟩
    · have : (2 * r + m * s) % 2 = (m * s) % 2 := by omega
      rw [this, Int.mul_emod]
      have hm2 : m % 2 = 1 := by omega
      rw [hm2, one_mul, Int.emod_emod]
    · ext
      · rw [QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_one,
          QuadraticAlgebra.re_smul, TauCeti.QuadraticOrder.generator_re, zsmul_eq_mul,
          zsmul_eq_mul]
        push_cast; ring
      · rw [QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul, QuadraticAlgebra.im_one,
          QuadraticAlgebra.im_smul, TauCeti.QuadraticOrder.generator_im, zsmul_eq_mul,
          zsmul_eq_mul]
        push_cast; ring
  · rintro ⟨u, v, huv, rfl⟩
    refine ⟨(u - m * v) / 2, v, ?_⟩
    have hm2 : m % 2 = 1 := by omega
    have hpar_prod : (m * v) % 2 = v % 2 := by rw [Int.mul_emod, hm2, one_mul, Int.emod_emod]
    have hdiv : 2 * ((u - m * v) / 2) + m * v = u := by omega
    ext
    · rw [QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_one,
        QuadraticAlgebra.re_smul, TauCeti.QuadraticOrder.generator_re, zsmul_eq_mul,
        zsmul_eq_mul]
      have hcast : ((2 * ((u - m * v) / 2) + m * v : ℤ) : ℚ) = (u : ℚ) := by exact_mod_cast hdiv
      push_cast at hcast; linarith
    · rw [QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul, QuadraticAlgebra.im_one,
        QuadraticAlgebra.im_smul, TauCeti.QuadraticOrder.generator_im, zsmul_eq_mul,
        zsmul_eq_mul]
      ring

/-- Small-norm classification in the quadratic order $\mathcal{O}_k = \mathbb{Z}[(1 + \sqrt{m})/2]$
for $m = n^2 - 4$ with $n \ge 7$ odd: if an element $\frac{1}{2}(u + v\sqrt{m}) \in \mathcal{O}_k$
($u \equiv v \pmod 2$) satisfies $|u^2 - m v^2| = 4\nu$ with $\nu < n + 2$, then either
$\nu = n - 2$ or $\nu$ is a perfect square. -/
theorem prop_th4b_order {n : ℕ} (hn : 7 ≤ n) (hn_odd : Odd n) {u v ν : ℤ}
    (hpar : u % 2 = v % 2) (hν_lt : ν < (n : ℤ) + 2)
    (heq : |u ^ 2 - ((n : ℤ) ^ 2 - 4) * v ^ 2| = 4 * ν) :
    ν = (n : ℤ) - 2 ∨ IsSquare ν := by
  have hν_nonneg : 0 ≤ ν := by
    have : 0 ≤ |u ^ 2 - ((n : ℤ) ^ 2 - 4) * v ^ 2| := abs_nonneg _; omega
  rcases eq_or_lt_of_le hν_nonneg with rfl | hν_pos
  · exact Or.inr ⟨0, by norm_num⟩
  let m : ℤ := (n : ℤ) ^ 2 - 4
  have hnZ : (7 : ℤ) ≤ n := by exact_mod_cast hn
  have hn_mod : (n : ℤ) % 2 = 1 := by obtain ⟨k, hk⟩ := hn_odd; omega
  have hm4 : m % 4 = 1 := by
    dsimp [m]
    obtain ⟨k, hk⟩ := hn_odd
    have hkZ : (n : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
    have hsq : (n : ℤ) ^ 2 - 4 = 4 * ((k : ℤ) ^ 2 + (k : ℤ) - 1) + 1 := by
      rw [hkZ]; ring
    omega
  have hm_pos : 0 < m := by dsimp [m]; nlinarith
  have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm_pos
  let O := TauCeti.QuadraticOrder.toSubalgebra m (Or.inr hm4)
  have hε_mem : (⟨(n : ℚ) / 2, 1 / 2⟩ : QuadraticAlgebra ℚ (m : ℚ) 0) ∈ O :=
    (mem_toSubalgebra_mod_four_eq_one_iff hm4 _).mpr ⟨n, 1, by omega, rfl⟩
  have hε_inv_mem : (⟨(n : ℚ) / 2, -(1 : ℚ) / 2⟩ : QuadraticAlgebra ℚ (m : ℚ) 0) ∈ O :=
    (mem_toSubalgebra_mod_four_eq_one_iff hm4 _).mpr ⟨n, -1, by omega, rfl⟩
  let ε : Oˣ :=
    ⟨⟨⟨(n : ℚ) / 2, 1 / 2⟩, hε_mem⟩, ⟨⟨(n : ℚ) / 2, -(1 : ℚ) / 2⟩, hε_inv_mem⟩,
      by ext : 1
         change (⟨(n : ℚ) / 2, 1 / 2⟩ : QuadraticAlgebra ℚ (m : ℚ) 0) *
           ⟨(n : ℚ) / 2, -(1 : ℚ) / 2⟩ = 1
         ext
         · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]; dsimp [m]; push_cast; ring
         · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]; dsimp [m]; ring,
      by ext : 1
         change (⟨(n : ℚ) / 2, -(1 : ℚ) / 2⟩ : QuadraticAlgebra ℚ (m : ℚ) 0) *
           ⟨(n : ℚ) / 2, 1 / 2⟩ = 1
         ext
         · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]; dsimp [m]; push_cast; ring
         · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]; dsimp [m]; ring⟩
  let uQ : (QuadraticAlgebra ℚ (m : ℚ) 0)ˣ := Units.map O.val.toMonoidHom ε
  have huQ_norm : Algebra.norm ℚ (uQ : QuadraticAlgebra ℚ (m : ℚ) 0) = 1 := by
    change Algebra.norm ℚ (⟨(n : ℚ) / 2, 1 / 2⟩ : QuadraticAlgebra ℚ (m : ℚ) 0) = 1
    rw [algebraNorm_quadraticAlgebra_eq]; dsimp [m]; push_cast; ring
  have huQ_gt : 1 < realEmbedPos (m : ℚ) hmQ.le (uQ : QuadraticAlgebra ℚ (m : ℚ) 0) := by
    change 1 < realEmbedPos (m : ℚ) hmQ.le ⟨(n : ℚ) / 2, 1 / 2⟩
    rw [realEmbedPos_apply]; dsimp
    have hnR : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsqrt_nonneg : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
    push_cast; nlinarith
  have hξ_mem : (⟨(u : ℚ) / 2, (v : ℚ) / 2⟩ : QuadraticAlgebra ℚ (m : ℚ) 0) ∈ O :=
    (mem_toSubalgebra_mod_four_eq_one_iff hm4 _).mpr ⟨u, v, hpar, rfl⟩
  let ξ : O := ⟨⟨(u : ℚ) / 2, (v : ℚ) / 2⟩, hξ_mem⟩
  have hξ_norm : |Algebra.norm ℚ (ξ : QuadraticAlgebra ℚ (m : ℚ) 0)| = (ν : ℚ) := by
    change |Algebra.norm ℚ (⟨(u : ℚ) / 2, (v : ℚ) / 2⟩ : QuadraticAlgebra ℚ (m : ℚ) 0)| = (ν : ℚ)
    rw [algebraNorm_quadraticAlgebra_eq]; dsimp
    have h4 : |((u : ℚ) ^ 2 - (m : ℚ) * (v : ℚ) ^ 2)| = 4 * (ν : ℚ) := by
      have : |u ^ 2 - m * v ^ 2| = 4 * ν := heq
      exact_mod_cast this
    calc
      |((u : ℚ) / 2) ^ 2 - (m : ℚ) * ((v : ℚ) / 2) ^ 2|
        = |((u : ℚ) ^ 2 - (m : ℚ) * (v : ℚ) ^ 2) / 4| := by ring_nf
      _ = |((u : ℚ) ^ 2 - (m : ℚ) * (v : ℚ) ^ 2)| / 4 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 4)]
      _ = (4 * (ν : ℚ)) / 4 := by rw [h4]
      _ = (ν : ℚ) := by ring
  have hνQ_ne : |Algebra.norm ℚ (ξ : QuadraticAlgebra ℚ (m : ℚ) 0)| ≠ 0 := by
    rw [hξ_norm]; exact_mod_cast hν_pos.ne'
  obtain ⟨j, hj⟩ :=
    prop_th2_of_unit_im_sq hmQ uQ huQ_norm huQ_gt (ξ : QuadraticAlgebra ℚ (m : ℚ) 0) hνQ_ne
  let α : O := ξ * (ε ^ j : Oˣ).val
  have hα_coe :
      (α : QuadraticAlgebra ℚ (m : ℚ) 0) =
        (ξ : QuadraticAlgebra ℚ (m : ℚ) 0) *
          ((uQ ^ j : (QuadraticAlgebra ℚ (m : ℚ) 0)ˣ) : QuadraticAlgebra ℚ (m : ℚ) 0) := by
    dsimp [α, uQ]
    change O.val (ξ * (ε ^ j : Oˣ).val) =
      O.val ξ * ((Units.map O.val.toMonoidHom ε ^ j : _) : _)
    rw [map_mul]
    congr 1
    have hcoe : (Units.map O.val.toMonoidHom ε ^ j : (QuadraticAlgebra ℚ (m : ℚ) 0)ˣ) =
        Units.map O.val.toMonoidHom (ε ^ j) := (map_zpow (Units.map O.val.toMonoidHom) ε j).symm
    rw [hcoe]
    rfl
  obtain ⟨U, V, hUV_par, hUV_eq⟩ := (mem_toSubalgebra_mod_four_eq_one_iff hm4 _).mp α.prop
  have hα_norm_eq : |U ^ 2 - m * V ^ 2| = 4 * ν := by
    have h1 : |Algebra.norm ℚ (α : QuadraticAlgebra ℚ (m : ℚ) 0)| = (ν : ℚ) := by
      rw [hα_coe, map_mul, abs_mul, abs_norm_unit_zpow uQ (by rw [huQ_norm, abs_one]) j,
        mul_one, hξ_norm]
    rw [hUV_eq, algebraNorm_quadraticAlgebra_eq] at h1; dsimp at h1
    have h2 : |((U : ℚ) ^ 2 - (m : ℚ) * (V : ℚ) ^ 2)| / 4 = (ν : ℚ) := by
      have : ((U : ℚ) / 2) ^ 2 - (m : ℚ) * ((V : ℚ) / 2) ^ 2 =
          ((U : ℚ) ^ 2 - (m : ℚ) * (V : ℚ) ^ 2) / 4 := by ring
      rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 4)] at h1; exact h1
    have h3 : |((U : ℚ) ^ 2 - (m : ℚ) * (V : ℚ) ^ 2)| = 4 * (ν : ℚ) := by linarith
    exact_mod_cast h3
  have hV_sq_le : m * V ^ 2 ≤ ν * ((n : ℤ) + 2) := by
    dsimp only at hj
    rw [← hα_coe, hUV_eq] at hj
    have huQ_re : ((uQ : QuadraticAlgebra ℚ (m : ℚ) 0).re : ℝ) = (n : ℝ) / 2 := by
      change ((⟨(n : ℚ) / 2, 1 / 2⟩ : QuadraticAlgebra ℚ (m : ℚ) 0).re : ℝ) = _
      simp
    have hξ_normR : |(Algebra.norm ℚ (ξ : QuadraticAlgebra ℚ (m : ℚ) 0) : ℝ)| = (ν : ℝ) := by
      rw [← Rat.cast_abs, hξ_norm]; norm_cast
    rw [huQ_re, hξ_normR] at hj
    dsimp at hj
    have hm_cast : (((m : ℚ) : ℝ)) = (m : ℝ) := by simp
    have hV_cast : (((((V : ℚ) / 2 : ℚ)) : ℝ)) = (V : ℝ) / 2 := by push_cast; ring
    rw [hm_cast, hV_cast] at hj
    have hj' : (m : ℝ) * (V : ℝ) ^ 2 ≤ (ν : ℝ) * ((n : ℝ) + 2) := by linarith
    exact_mod_cast hj'
  rcases eq_or_ne V 0 with rfl | hV_ne
  · right
    have hU_even : U % 2 = 0 := by omega
    let w : ℤ := U / 2
    have hU_eq : U = 2 * w := by omega
    rw [hU_eq] at hα_norm_eq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero] at hα_norm_eq
    have habs : |(2 * w) ^ 2| = 4 * w ^ 2 := by rw [abs_of_nonneg (sq_nonneg _)]; ring
    rw [habs] at hα_norm_eq
    exact ⟨|w|, by rw [← sq, sq_abs]; omega⟩
  · have hV_sq_eq1 : V ^ 2 = 1 := by
      have hmul : ((n : ℤ) - 2) * V ^ 2 ≤ ν := by
        have : ((n : ℤ) - 2) * ((n : ℤ) + 2) * V ^ 2 ≤ ν * ((n : ℤ) + 2) := by
          simpa [m, show ((n : ℤ) ^ 2 - 4) = ((n : ℤ) - 2) * ((n : ℤ) + 2) by ring] using hV_sq_le
        nlinarith
      have hV2 : V ^ 2 < 2 := by nlinarith [sq_nonneg V]
      have : |V| < 2 := by nlinarith [sq_abs V, abs_nonneg V]
      have hVa := abs_lt.mp this
      have : V = 1 ∨ V = -1 := by omega
      rcases this with rfl | rfl <;> ring
    have hU_odd : U % 2 = 1 := by
      have : V = 1 ∨ V = -1 := by
        have : V ^ 2 - 1 = 0 := by linarith
        rcases mul_eq_zero.mp (show (V - 1) * (V + 1) = 0 by linear_combination this) with h | h <;>
          omega
      rcases this with rfl | rfl <;> omega
    have hU_eq : |U ^ 2 - ((n : ℤ) ^ 2 - 4)| = 4 * ν := by simpa [m, hV_sq_eq1] using hα_norm_eq
    let k : ℕ := U.natAbs
    have hU_sq : U ^ 2 = (k : ℤ) ^ 2 := (Int.natAbs_sq U).symm
    have hk_odd : (k : ℤ) % 2 = 1 := by
      have : (k : ℤ) = |U| := (Int.abs_eq_natAbs U).symm
      rcases abs_choice U with h | h <;> omega
    rcases lt_trichotomy k (n - 2) with hk_lt | hk_eq0 | hk_gt
    · exfalso
      have hk_le : (k : ℤ) ≤ (n : ℤ) - 4 := by omega
      have hsq_le : U ^ 2 ≤ ((n : ℤ) - 4) ^ 2 := by
        rw [hU_sq]; nlinarith [Nat.cast_nonneg (α := ℤ) k]
      have hdiff : 8 * (n : ℤ) - 20 ≤ ((n : ℤ) ^ 2 - 4) - U ^ 2 := by nlinarith
      have habs : ((n : ℤ) ^ 2 - 4) - U ^ 2 = 4 * ν := by
        rw [← hU_eq, abs_of_nonpos (by linarith)]; ring
      omega
    · left
      have hk_cast : (k : ℤ) = (n : ℤ) - 2 := by omega
      rw [hU_sq, hk_cast] at hU_eq
      have hneg : ((n : ℤ) - 2) ^ 2 - ((n : ℤ) ^ 2 - 4) < 0 := by nlinarith
      rw [abs_of_neg hneg] at hU_eq
      have hval : ((n : ℤ) ^ 2 - 4) - ((n : ℤ) - 2) ^ 2 = 4 * ν := by linarith
      have h4 : 4 * ((n : ℤ) - 2) = 4 * ν := by linarith
      linarith
    · rcases lt_trichotomy k n with hk_lt2 | hk_eq2 | hk_gt2
      · exfalso; omega
      · right
        have hk_n : (k : ℤ) = (n : ℤ) := by omega
        rw [hU_sq, hk_n] at hU_eq
        have h4 : (n : ℤ) ^ 2 - ((n : ℤ) ^ 2 - 4) = 4 := by ring
        rw [h4, abs_of_pos (by norm_num)] at hU_eq
        exact ⟨1, by omega⟩
      · exfalso
        have hk_ge : (n : ℤ) + 2 ≤ (k : ℤ) := by omega
        have hsq_ge : ((n : ℤ) + 2) ^ 2 ≤ U ^ 2 := by
          rw [hU_sq]; nlinarith [Nat.cast_nonneg (α := ℤ) k]
        have hdiff : 4 * (n : ℤ) + 8 ≤ U ^ 2 - ((n : ℤ) ^ 2 - 4) := by nlinarith
        have habs : U ^ 2 - ((n : ℤ) ^ 2 - 4) = 4 * ν := by
          rw [← hU_eq, abs_of_nonneg (by linarith)]
        omega

/-- Small-norm classification in $\mathbb{Z}[\sqrt{m}]$ for $m = n^2 - 4$ with $n \ge 7$ odd:
if $|x^2 - (n^2 - 4) y^2| = \nu$ has a solution in $\mathbb{Z}$ with $\nu < n + 2$, then either
$\nu = n - 2$ or $\nu$ is a perfect square. -/
theorem prop_th4b {n : ℕ} (hn : 7 ≤ n) (hn_odd : Odd n) {x y ν : ℤ}
    (hν_lt : ν < (n : ℤ) + 2)
    (heq : |x ^ 2 - ((n : ℤ) ^ 2 - 4) * y ^ 2| = ν) :
    ν = (n : ℤ) - 2 ∨ IsSquare ν := by
  apply prop_th4b_order hn hn_odd (u := 2 * x) (v := 2 * y) (by omega) hν_lt
  have h4 :
      (2 * x) ^ 2 - ((n : ℤ) ^ 2 - 4) * (2 * y) ^ 2 =
        4 * (x ^ 2 - ((n : ℤ) ^ 2 - 4) * y ^ 2) := by ring
  rw [h4, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 4), heq]

end Papers.arxiv_2601_15229
