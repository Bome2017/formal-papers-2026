module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyuan Qu, Chengliang Tian, Guangwu Xu,
   "A Note on Banaszczyk's Inequality", arXiv:2605.10461 (v1), https://arxiv.org/abs/2605.10461.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Pi.Bounds
public import Papers.arxiv_2605_10461.Preliminaries

/-!
# Section 3 (Part 1): Banaszczyk's Inequality and the Distinguishing Inequality

This module formalizes the first part of Section 3 (`\label{section3}`, lines 148–200) of
Hongyuan Qu, Chengliang Tian, and Guangwu Xu, *"A Note on Banaszczyk's Inequality"*
(`arXiv:2605.10461v1`):

1. **Banaszczyk threshold radius $\tau = s\sqrt{n/(2\pi)}$ and decay factor
   $c\sqrt{e}\,e^{-c^2/2}$**:
   `banaszczykRadius`, `banaszczykFactor`, `banaszczykEpsilon`,
   `strictAntiOn_banaszczykFactor`, `antitoneOn_banaszczykFactor`,
   `banaszczykFactor_lt_one`, `banaszczykFactor_le_one`.
2. **Lemma 2 (`\label{lemma2.2}`, Banaszczyk's inequality, refined version, lines 152–170)**:
   `gaussianVec_le_exp_mul_gaussianVec_mul`, `summable_gaussianVec_latticeCoset`,
   `gaussianSetSum_mono_subset_latticeCoset`,
   `gaussianSetSum_latticeCoset_diff_ball_le_mul_gaussianSetSum`,
   `banaszczyk_inequality_coset_mul`, `banaszczyk_inequality_coset`,
   `banaszczyk_inequality_lattice`.
3. **Corollary 1 (`\label{corollary_more_tight_bound}`, Distinguishing inequality, lines 174–200)
   and errata counterexample for the literal denominator $\rho_s(\bm{x})$**:
   `distinguishing_inequality_lower`, `latticeCoset_diff_ball_eq_self`,
   `distinguishingUpperBound`, `distinguishingUpperBound_eq_banaszczykFactor_pow`,
   `distinguishing_inequality_upper`, `distinguishing_inequality`,
   `strictAntiOn_distinguishingUpperBound`, `antitoneOn_distinguishingUpperBound`,
   `exists_counterexample_distinguishing_inequality_literal_denom`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_10461

open Complex MeasureTheory Metric Module Set Submodule
open scoped Matrix Pointwise Real RealInnerProductSpace Topology

/-! ### 1. Banaszczyk threshold radius and decay factor -/

/-- The Banaszczyk threshold radius $\tau = s \sqrt{n / (2\pi)}$ (Section 3, line 175). -/
def banaszczykRadius (n : ℕ) (s : ℝ) : ℝ :=
  s * Real.sqrt ((n : ℝ) / (2 * Real.pi))

/-- Unfolding identity for `banaszczykRadius`. -/
theorem banaszczykRadius_def (n : ℕ) (s : ℝ) :
    banaszczykRadius n s = s * Real.sqrt ((n : ℝ) / (2 * Real.pi)) := by rfl

/-- For $n > 0$ and $s > 0$, $\tau = s\sqrt{n/(2\pi)} > 0$. -/
theorem banaszczykRadius_pos {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
    0 < banaszczykRadius n s := by
  rw [banaszczykRadius_def]
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  positivity

/-- For $s \ge 0$, $\tau = s\sqrt{n/(2\pi)} \ge 0$. -/
theorem banaszczykRadius_nonneg (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ banaszczykRadius n s := by
  rw [banaszczykRadius_def]; positivity

/-- Square of the Banaszczyk threshold radius: $\tau^2 = s^2 n / (2\pi)$. -/
theorem banaszczykRadius_sq (n : ℕ) (s : ℝ) :
    (banaszczykRadius n s) ^ 2 = s ^ 2 * (n : ℝ) / (2 * Real.pi) := by
  have hnn : 0 ≤ (n : ℝ) / (2 * Real.pi) := by positivity
  rw [banaszczykRadius_def, mul_pow, Real.sq_sqrt hnn, mul_div_assoc]

/-- The Banaszczyk per-dimension decay factor $c\sqrt{e}\,e^{-c^2/2}$ (Section 3, line 155). -/
def banaszczykFactor (c : ℝ) : ℝ :=
  c * Real.sqrt (Real.exp 1) * Real.exp (-c ^ 2 / 2)

/-- Unfolding identity for `banaszczykFactor`. -/
theorem banaszczykFactor_def (c : ℝ) :
    banaszczykFactor c = c * Real.sqrt (Real.exp 1) * Real.exp (-c ^ 2 / 2) := by rfl

/-- Combined exponential form $c\sqrt{e}\,e^{-c^2/2} = c\,e^{(1 - c^2)/2}$. -/
theorem banaszczykFactor_eq_mul_exp (c : ℝ) :
    banaszczykFactor c = c * Real.exp ((1 - c ^ 2) / 2) := by
  have hsqrt : Real.sqrt (Real.exp 1) = Real.exp (1 / 2) := by
    have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
  rw [banaszczykFactor_def, hsqrt, mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- For $c > 0$, `banaszczykFactor c > 0`. -/
theorem banaszczykFactor_pos {c : ℝ} (hc : 0 < c) : 0 < banaszczykFactor c := by
  rw [banaszczykFactor_eq_mul_exp]; positivity

/-- For $c \ge 0$, `banaszczykFactor c ≥ 0`. -/
theorem banaszczykFactor_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ banaszczykFactor c := by
  rw [banaszczykFactor_eq_mul_exp]; positivity

/-- At $c = 1$, the Banaszczyk factor equals $1$. -/
@[simp] theorem banaszczykFactor_one : banaszczykFactor 1 = 1 := by
  rw [banaszczykFactor_eq_mul_exp]; norm_num

/-- Power identity $\left(c\sqrt{e}\,e^{-c^2/2}\right)^n = c^n e^{-\frac{c^2-1}{2}n}$
(Section 3, lines 155 and 166). -/
theorem banaszczykFactor_pow_eq (n : ℕ) (c : ℝ) :
    (banaszczykFactor c) ^ n = c ^ n * Real.exp (-((c ^ 2 - 1) / 2) * (n : ℝ)) := by
  rw [banaszczykFactor_eq_mul_exp, mul_pow, ← Real.exp_nat_mul]
  congr 2; ring

/-- Power identity $\left(c\sqrt{e}\,e^{-c^2/2}\right)^n = c^n (e^{1-c^2})^{n/2}$
(Section 3, line 265). -/
theorem banaszczykFactor_pow_eq_rpow (n : ℕ) (c : ℝ) :
    (banaszczykFactor c) ^ n = c ^ n * (Real.exp (1 - c ^ 2)) ^ ((n : ℝ) / 2) := by
  rw [banaszczykFactor_pow_eq, ← Real.exp_mul]
  congr 2; ring

/-- The Banaszczyk factor $c \mapsto c\sqrt{e}\,e^{-c^2/2}$ is strictly decreasing on $[1, \infty)$
(Section 3, line 198). -/
theorem strictAntiOn_banaszczykFactor : StrictAntiOn banaszczykFactor (Set.Ici 1) := by
  intro a ha b hb hab
  have ha1 : 1 ≤ a := ha
  have ha0 : 0 < a := zero_lt_one.trans_le ha1
  have hle_exp : b / a ≤ Real.exp ((b - a) / a) := by
    have h := Real.add_one_le_exp ((b - a) / a)
    have hdiv : (b - a) / a + 1 = b / a := by field_simp [ha0.ne']; ring
    rwa [hdiv] at h
  have hlt_arg : (b - a) / a < (b ^ 2 - a ^ 2) / 2 := by
    rw [div_lt_div_iff₀ ha0 zero_lt_two]
    have hba : 0 < b - a := sub_pos.mpr hab
    have hab2 : 2 < (a + b) * a := by nlinarith
    nlinarith
  have hlt_exp : b / a < Real.exp ((1 - a ^ 2) / 2) / Real.exp ((1 - b ^ 2) / 2) := by
    refine hle_exp.trans_lt ?_
    rw [← Real.exp_sub]
    have hsub : (1 - a ^ 2) / 2 - (1 - b ^ 2) / 2 = (b ^ 2 - a ^ 2) / 2 := by ring
    rw [hsub]
    exact Real.exp_lt_exp.mpr hlt_arg
  rw [banaszczykFactor_eq_mul_exp, banaszczykFactor_eq_mul_exp]
  rw [div_lt_div_iff₀ ha0 (Real.exp_pos _)] at hlt_exp
  linarith [mul_comm (Real.exp ((1 - a ^ 2) / 2)) a]

/-- The Banaszczyk factor $c \mapsto c\sqrt{e}\,e^{-c^2/2}$ is antitone on $[1, \infty)$. -/
theorem antitoneOn_banaszczykFactor : AntitoneOn banaszczykFactor (Set.Ici 1) :=
  strictAntiOn_banaszczykFactor.antitoneOn

/-- For $c > 1$, $c\sqrt{e}\,e^{-c^2/2} < 1$ (Section 3, line 221). -/
theorem banaszczykFactor_lt_one {c : ℝ} (hc : 1 < c) : banaszczykFactor c < 1 := by
  rw [← banaszczykFactor_one]
  exact strictAntiOn_banaszczykFactor (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hc.le) hc

/-- For $c \ge 1$, $c\sqrt{e}\,e^{-c^2/2} \le 1$. -/
theorem banaszczykFactor_le_one {c : ℝ} (hc : 1 ≤ c) : banaszczykFactor c ≤ 1 := by
  rw [← banaszczykFactor_one]
  exact antitoneOn_banaszczykFactor (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hc) hc

/-- The parameter $\epsilon = \left(k\sqrt{e}\,e^{-k^2/2}\right)^n$ in Lemma 3 and Corollary 2
(Section 3, lines 209 and 232). -/
def banaszczykEpsilon (n : ℕ) (k : ℝ) : ℝ :=
  (banaszczykFactor k) ^ n

/-- Unfolding identity for `banaszczykEpsilon`. -/
theorem banaszczykEpsilon_def (n : ℕ) (k : ℝ) :
    banaszczykEpsilon n k = (banaszczykFactor k) ^ n := by rfl

/-- For $k > 0$, $\epsilon > 0$. -/
theorem banaszczykEpsilon_pos (n : ℕ) {k : ℝ} (hk : 0 < k) : 0 < banaszczykEpsilon n k :=
  pow_pos (banaszczykFactor_pos hk) n

/-- For $k \ge 0$, $\epsilon \ge 0$. -/
theorem banaszczykEpsilon_nonneg (n : ℕ) {k : ℝ} (hk : 0 ≤ k) : 0 ≤ banaszczykEpsilon n k :=
  pow_nonneg (banaszczykFactor_nonneg hk) n

/-- For $n > 0$ and $k > 1$, $\epsilon = (k\sqrt{e}\,e^{-k^2/2})^n < 1$ (Section 3, line 221). -/
theorem banaszczykEpsilon_lt_one {n : ℕ} (hn : 0 < n) {k : ℝ} (hk : 1 < k) :
    banaszczykEpsilon n k < 1 :=
  pow_lt_one₀ (banaszczykFactor_nonneg (zero_le_one.trans hk.le)) (banaszczykFactor_lt_one hk)
    hn.ne'

/-! ### 2. Lemma 2: Banaszczyk's inequality (refined version) -/

/-- Pointwise Gaussian splitting bound (Section 3, Proof of Lemma 2, line 162):
for $\|\bm{u}\| \ge c s \sqrt{n / (2\pi)}$ with $s > 0$ and $c \ge 1$,
$\rho_s(\bm{u}) \le e^{-\frac{c^2 - 1}{2}n} \rho_{sc}(\bm{u})$. -/
theorem gaussianVec_le_exp_mul_gaussianVec_mul {n : ℕ} {s c : ℝ} (hs : 0 < s) (hc : 1 ≤ c)
    {u : EuclideanSpace ℝ (Fin n)}
    (hu : c * s * Real.sqrt ((n : ℝ) / (2 * Real.pi)) ≤ ‖u‖) :
    gaussianVec s u ≤ Real.exp (-((c ^ 2 - 1) / 2) * (n : ℝ)) * gaussianVec (s * c) u := by
  rw [gaussianVec_def, gaussianVec_def, ← Real.exp_add, Real.exp_le_exp]
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
  have hnn : 0 ≤ (n : ℝ) / (2 * Real.pi) := by positivity
  have hrad_nn : 0 ≤ c * s * Real.sqrt ((n : ℝ) / (2 * Real.pi)) := by positivity
  have hsq : (c * s * Real.sqrt ((n : ℝ) / (2 * Real.pi))) ^ 2 ≤ ‖u‖ ^ 2 :=
    pow_le_pow_left₀ hrad_nn hu 2
  have hsq_eq : (c * s * Real.sqrt ((n : ℝ) / (2 * Real.pi))) ^ 2 =
      c ^ 2 * s ^ 2 * (n : ℝ) / (2 * Real.pi) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hnn, mul_div_assoc]
  rw [hsq_eq] at hsq
  have hfactor : 0 ≤ Real.pi * (c ^ 2 - 1) / (s ^ 2 * c ^ 2) := by
    have hc2 : 0 ≤ c ^ 2 - 1 := by nlinarith
    positivity
  have hmul := mul_le_mul_of_nonneg_left hsq hfactor
  have hleft : Real.pi * (c ^ 2 - 1) / (s ^ 2 * c ^ 2) *
      (c ^ 2 * s ^ 2 * (n : ℝ) / (2 * Real.pi)) = ((c ^ 2 - 1) / 2) * (n : ℝ) := by
    field_simp [hs.ne', hc0.ne', hpi0.ne']
  have hright : Real.pi * (c ^ 2 - 1) / (s ^ 2 * c ^ 2) * ‖u‖ ^ 2 =
      Real.pi * ‖u‖ ^ 2 / s ^ 2 - Real.pi * ‖u‖ ^ 2 / (s * c) ^ 2 := by
    field_simp [hs.ne', hc0.ne']
  rw [hleft, hright] at hmul
  ring_nf at hmul ⊢
  linarith

/-- Summability of $\rho_s$ over a lattice coset $L + \bm{t}$. -/
theorem summable_gaussianVec_latticeCoset {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
    {s : ℝ} (hs : 0 < s) (t : EuclideanSpace ℝ (Fin n)) :
    Summable (fun u : latticeCoset L t ↦ gaussianVec s (u : EuclideanSpace ℝ (Fin n))) := by
  rw [latticeCoset_def]
  let e : (L : Set (EuclideanSpace ℝ (Fin n))) ≃
      ((· + t) '' (L : Set (EuclideanSpace ℝ (Fin n)))) :=
    Equiv.Set.image (· + t) (L : Set (EuclideanSpace ℝ (Fin n))) (add_left_injective t)
  rw [← e.summable_iff]
  exact summable_gaussianVec_add L hs t

/-- Summability of $\rho_s$ over any subset $S \subseteq L + \bm{t}$. -/
theorem summable_gaussianVec_of_subset_latticeCoset {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
    {s : ℝ} (hs : 0 < s) {t : EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : S ⊆ latticeCoset L t) :
    Summable (fun u : S ↦ gaussianVec s (u : EuclideanSpace ℝ (Fin n))) :=
  (summable_gaussianVec_latticeCoset L hs t).comp_injective (Set.inclusion_injective hS)

/-- Subset monotonicity of discrete Gaussian sums inside a lattice coset:
for $S \subseteq L + \bm{t}$ and $s > 0$, $\rho_s(S) \le \rho_s(L + \bm{t})$. -/
theorem gaussianSetSum_mono_subset_latticeCoset {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
    {s : ℝ} (hs : 0 < s) {t : EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : S ⊆ latticeCoset L t) :
    gaussianSetSum s S ≤ gaussianSetSum s (latticeCoset L t) := by
  rw [gaussianSetSum_def, gaussianSetSum_def]
  exact tsum_comp_le_tsum_of_inj (summable_gaussianVec_latticeCoset L hs t)
    (fun u ↦ gaussianVec_nonneg s _) (Set.inclusion_injective hS)

/-- Intermediate tail-splitting inequality in Lemma 2 (line 162) and Lemma 3 (line 215):
$\rho_s\left((L + \bm{t}) \setminus \mathcal{B}(0, c s \sqrt{n/(2\pi)})\right)
  \le e^{-\frac{c^2-1}{2}n} \rho_{sc}(L + \bm{t})$. -/
theorem gaussianSetSum_latticeCoset_diff_ball_le_mul_gaussianSetSum {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
    {s c : ℝ} (hs : 0 < s) (hc : 1 ≤ c) (t : EuclideanSpace ℝ (Fin n)) :
    gaussianSetSum s
      (latticeCoset L t \ Metric.ball 0 (c * s * Real.sqrt ((n : ℝ) / (2 * Real.pi)))) ≤
    Real.exp (-((c ^ 2 - 1) / 2) * (n : ℝ)) * gaussianSetSum (s * c) (latticeCoset L t) := by
  set r := c * s * Real.sqrt ((n : ℝ) / (2 * Real.pi))
  set S := latticeCoset L t \ Metric.ball 0 r
  have hsc : 0 < s * c := mul_pos hs (zero_lt_one.trans_le hc)
  have hsum_s : Summable (fun u : S ↦ gaussianVec s (u : EuclideanSpace ℝ (Fin n))) :=
    summable_gaussianVec_of_subset_latticeCoset L hs Set.sdiff_subset
  have hsum_sc : Summable (fun u : S ↦ gaussianVec (s * c) (u : EuclideanSpace ℝ (Fin n))) :=
    summable_gaussianVec_of_subset_latticeCoset L hsc Set.sdiff_subset
  calc gaussianSetSum s S
      ≤ ∑' u : S, Real.exp (-((c ^ 2 - 1) / 2) * (n : ℝ)) *
          gaussianVec (s * c) (u : EuclideanSpace ℝ (Fin n)) := by
        rw [gaussianSetSum_def]
        refine hsum_s.tsum_le_tsum (fun u ↦ ?_) (hsum_sc.mul_left _)
        have hu_norm : r ≤ ‖(u : EuclideanSpace ℝ (Fin n))‖ := by
          have hu_not_ball := u.2.2
          rw [Metric.mem_ball, dist_zero_right, not_lt] at hu_not_ball
          exact hu_not_ball
        exact gaussianVec_le_exp_mul_gaussianVec_mul hs hc hu_norm
    _ = Real.exp (-((c ^ 2 - 1) / 2) * (n : ℝ)) * gaussianSetSum (s * c) S := by
        rw [tsum_mul_left, gaussianSetSum_def]
    _ ≤ Real.exp (-((c ^ 2 - 1) / 2) * (n : ℝ)) * gaussianSetSum (s * c) (latticeCoset L t) :=
        mul_le_mul_of_nonneg_left
          (gaussianSetSum_mono_subset_latticeCoset L hsc Set.sdiff_subset)
          (Real.exp_pos _).le

/-- **Lemma 2, multiplicative form (`\label{lemma2.2}`, lines 161–167)**:
$\rho_s\left((L + \bm{t}) \setminus \mathcal{B}(0, c s \sqrt{n/(2\pi)})\right)
  \le \left(c\sqrt{e}\,e^{-c^2/2}\right)^n \rho_s(L)$. -/
theorem banaszczyk_inequality_coset_mul {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    {s c : ℝ} (hs : 0 < s) (hc : 1 ≤ c) (t : EuclideanSpace ℝ (Fin n)) :
    gaussianSetSum s
      (latticeCoset L t \ Metric.ball 0 (c * s * Real.sqrt ((n : ℝ) / (2 * Real.pi)))) ≤
    (c * Real.sqrt (Real.exp 1) * Real.exp (-c ^ 2 / 2)) ^ n *
      gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) := by
  calc gaussianSetSum s
        (latticeCoset L t \ Metric.ball 0 (c * s * Real.sqrt ((n : ℝ) / (2 * Real.pi))))
      ≤ Real.exp (-((c ^ 2 - 1) / 2) * (n : ℝ)) *
          gaussianSetSum (s * c) (latticeCoset L t) :=
        gaussianSetSum_latticeCoset_diff_ball_le_mul_gaussianSetSum L hs hc t
    _ ≤ Real.exp (-((c ^ 2 - 1) / 2) * (n : ℝ)) *
          (c ^ n * gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n)))) :=
        mul_le_mul_of_nonneg_left (gaussianSetSum_latticeCoset_mul_le L hs hc t)
          (Real.exp_pos _).le
    _ = (banaszczykFactor c) ^ n * gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [banaszczykFactor_pow_eq]; ring
    _ = (c * Real.sqrt (Real.exp 1) * Real.exp (-c ^ 2 / 2)) ^ n *
          gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) := by rfl

/-- **Lemma 2 (`\label{lemma2.2}`, Banaszczyk's inequality, refined version, lines 152–170)**:
for any full discrete lattice $L \subset \mathbb{R}^n$, $s > 0$, $c \ge 1$, and
$\bm{t} \in \mathbb{R}^n$,
$$\frac{\rho_s\left((L + \bm{t}) \setminus \mathcal{B}(0, c s \sqrt{n/(2\pi)})\right)}{\rho_s(L)}
  \le \left(c\sqrt{e}\,e^{-c^2/2}\right)^n.$$ -/
theorem banaszczyk_inequality_coset {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    {s c : ℝ} (hs : 0 < s) (hc : 1 ≤ c) (t : EuclideanSpace ℝ (Fin n)) :
    gaussianSetSum s
      (latticeCoset L t \ Metric.ball 0 (c * s * Real.sqrt ((n : ℝ) / (2 * Real.pi)))) /
      gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) ≤
    (c * Real.sqrt (Real.exp 1) * Real.exp (-c ^ 2 / 2)) ^ n := by
  rw [div_le_iff₀ (gaussianSetSum_lattice_pos L hs)]
  exact banaszczyk_inequality_coset_mul L hs hc t

/-- Specialization of Lemma 2 at $\bm{t} = \bm{0}$:
$$\frac{\rho_s\left(L \setminus \mathcal{B}(0, c s \sqrt{n/(2\pi)})\right)}{\rho_s(L)}
  \le \left(c\sqrt{e}\,e^{-c^2/2}\right)^n.$$ -/
theorem banaszczyk_inequality_lattice {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    {s c : ℝ} (hs : 0 < s) (hc : 1 ≤ c) :
    gaussianSetSum s
      ((L : Set (EuclideanSpace ℝ (Fin n))) \
        Metric.ball 0 (c * s * Real.sqrt ((n : ℝ) / (2 * Real.pi)))) /
      gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) ≤
    (c * Real.sqrt (Real.exp 1) * Real.exp (-c ^ 2 / 2)) ^ n := by
  simpa only [latticeCoset_zero] using banaszczyk_inequality_coset L hs hc 0

/-! ### 3. Corollary 1: Distinguishing inequality and errata counterexample -/

/-- Pointwise symmetric pairing bound for Gaussians (Section 3, Proof of Corollary 1, line 189):
$\rho_s(\bm{v} + \bm{y}) + \rho_s(-\bm{v} + \bm{y}) \ge 2 \rho_s(\|\bm{y}\|) \rho_s(\bm{v})$. -/
theorem two_mul_gaussianScalar_mul_gaussianVec_le_add {n : ℕ} (s : ℝ)
    (v y : EuclideanSpace ℝ (Fin n)) :
    2 * (gaussianScalar s ‖y‖ * gaussianVec s v) ≤
      gaussianVec s (v + y) + gaussianVec s (-v + y) := by
  rw [gaussianScalar_def, gaussianVec_def, gaussianVec_def, gaussianVec_def]
  have hnorm_pos : ‖v + y‖ ^ 2 = ‖v‖ ^ 2 + 2 * ⟪v, y⟫ + ‖y‖ ^ 2 := norm_add_sq_real v y
  have hnorm_neg : ‖-v + y‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪v, y⟫ + ‖y‖ ^ 2 := by
    have h := norm_add_sq_real (-v) y
    rw [norm_neg, inner_neg_left] at h
    linarith
  set a := 2 * Real.pi * ⟪v, y⟫ / s ^ 2
  have hexp1 : Real.exp (-Real.pi * ‖v + y‖ ^ 2 / s ^ 2) =
      Real.exp (-Real.pi * ‖y‖ ^ 2 / s ^ 2) * Real.exp (-Real.pi * ‖v‖ ^ 2 / s ^ 2) *
        Real.exp (-a) := by
    rw [← Real.exp_add, ← Real.exp_add, hnorm_pos]
    congr 1; simp only [a]; ring
  have hexp2 : Real.exp (-Real.pi * ‖-v + y‖ ^ 2 / s ^ 2) =
      Real.exp (-Real.pi * ‖y‖ ^ 2 / s ^ 2) * Real.exp (-Real.pi * ‖v‖ ^ 2 / s ^ 2) *
        Real.exp a := by
    rw [← Real.exp_add, ← Real.exp_add, hnorm_neg]
    congr 1; simp only [a]; ring
  rw [hexp1, hexp2, ← mul_add]
  have htwo : 2 ≤ Real.exp (-a) + Real.exp a := by
    have h1 := Real.add_one_le_exp a
    have h2 := Real.add_one_le_exp (-a)
    linarith
  have hprod_pos : 0 ≤ Real.exp (-Real.pi * ‖y‖ ^ 2 / s ^ 2) *
      Real.exp (-Real.pi * ‖v‖ ^ 2 / s ^ 2) := by positivity
  nlinarith

/-- Lower bound of Corollary 1 via lattice symmetry (Section 3, lines 183–190):
for any discrete lattice $L \subset \mathbb{R}^n$, $s > 0$, and $\bm{x} \in \mathbb{R}^n$,
$\rho_s(\mathrm{dist}(\bm{x}, L)) \le \rho_s(L + \bm{x}) / \rho_s(L)$. -/
theorem distinguishing_inequality_lower {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
    {s : ℝ} (hs : 0 < s) (x : EuclideanSpace ℝ (Fin n)) :
    gaussianScalar s (latticeDist L x) ≤
      gaussianSetSum s (latticeCoset L x) /
        gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [le_div_iff₀ (gaussianSetSum_lattice_pos L hs)]
  obtain ⟨v₀, hv₀, hnorm⟩ := exists_mem_norm_sub_eq_latticeDist L x
  set y := x - v₀
  have hcoset : latticeCoset L x = latticeCoset L y := by
    have hx : x = y + v₀ := (sub_add_cancel x v₀).symm
    rw [hx, latticeCoset_add_mem L y hv₀]
  rw [hcoset, ← hnorm, gaussianSetSum_latticeCoset_eq_tsum, gaussianSetSum_lattice_eq_tsum]
  have hsum_y : Summable (fun v : L ↦ gaussianVec s ((v : EuclideanSpace ℝ (Fin n)) + y)) :=
    summable_gaussianVec_add L hs y
  have hsum_neg : Summable (fun v : L ↦
      gaussianVec s (-((v : L) : EuclideanSpace ℝ (Fin n)) + y)) := by
    have h := (Equiv.neg L).summable_iff.mpr hsum_y
    exact h.congr fun v ↦ by simp
  have hsum_L : Summable (fun v : L ↦ gaussianVec s (v : EuclideanSpace ℝ (Fin n))) := by
    simpa using summable_gaussianVec_add L hs 0
  have htsum_neg : (∑' v : L, gaussianVec s (-((v : L) : EuclideanSpace ℝ (Fin n)) + y)) =
      ∑' v : L, gaussianVec s ((v : EuclideanSpace ℝ (Fin n)) + y) := by
    simpa using (Equiv.neg L).tsum_eq
      (fun v : L ↦ gaussianVec s ((v : EuclideanSpace ℝ (Fin n)) + y))
  have h2 : 2 * (gaussianScalar s ‖y‖ *
      ∑' v : L, gaussianVec s (v : EuclideanSpace ℝ (Fin n))) ≤
      2 * ∑' v : L, gaussianVec s ((v : EuclideanSpace ℝ (Fin n)) + y) := by
    calc 2 * (gaussianScalar s ‖y‖ *
          ∑' v : L, gaussianVec s (v : EuclideanSpace ℝ (Fin n)))
        = ∑' v : L, 2 * (gaussianScalar s ‖y‖ *
            gaussianVec s (v : EuclideanSpace ℝ (Fin n))) := by
          rw [tsum_mul_left, tsum_mul_left]
      _ ≤ ∑' v : L, (gaussianVec s ((v : EuclideanSpace ℝ (Fin n)) + y) +
            gaussianVec s (-((v : L) : EuclideanSpace ℝ (Fin n)) + y)) :=
          ((hsum_L.mul_left _).mul_left 2).tsum_le_tsum
            (fun v ↦ two_mul_gaussianScalar_mul_gaussianVec_le_add s _ y)
            (hsum_y.add hsum_neg)
      _ = (∑' v : L, gaussianVec s ((v : EuclideanSpace ℝ (Fin n)) + y)) +
            ∑' v : L, gaussianVec s (-((v : L) : EuclideanSpace ℝ (Fin n)) + y) :=
          hsum_y.tsum_add hsum_neg
      _ = 2 * ∑' v : L, gaussianVec s ((v : EuclideanSpace ℝ (Fin n)) + y) := by
          rw [htsum_neg, two_mul]
  linarith

/-- When $r \le \mathrm{dist}(\bm{x}, L)$, the open ball $\mathcal{B}(\bm{0}, r)$ is disjoint from
$L + \bm{x}$, so $(L + \bm{x}) \setminus \mathcal{B}(\bm{0}, r) = L + \bm{x}$
(Section 3, line 235). -/
theorem latticeCoset_diff_ball_eq_self {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : r ≤ latticeDist L x) :
    latticeCoset L x \ Metric.ball 0 r = latticeCoset L x := by
  rw [sdiff_eq_left, Set.disjoint_left]
  intro u hu_coset hu_ball
  obtain ⟨v, hvL, rfl⟩ := (mem_latticeCoset_iff L x u).mp hu_coset
  rw [Metric.mem_ball, dist_zero_right] at hu_ball
  exact (hu_ball.trans_le hr).not_ge (latticeDist_le_norm_add L hvL)

/-- The upper bound function $(r / \tau)^n e^{n/2} \rho_s(r)$ of Corollary 1
(Section 3, lines 178 and 198). -/
def distinguishingUpperBound (n : ℕ) (s r : ℝ) : ℝ :=
  (r / banaszczykRadius n s) ^ n * Real.exp ((n : ℝ) / 2) * gaussianScalar s r

/-- Unfolding identity for `distinguishingUpperBound`. -/
theorem distinguishingUpperBound_def (n : ℕ) (s r : ℝ) :
    distinguishingUpperBound n s r =
      (r / banaszczykRadius n s) ^ n * Real.exp ((n : ℝ) / 2) * gaussianScalar s r := by rfl

/-- Algebraic equivalence of the Banaszczyk factor power and the Corollary 1 upper bound
(Section 3, lines 194–196): for $n > 0$ and $s > 0$,
$\left(\frac{r}{\tau}\sqrt{e}\,e^{-(r/\tau)^2/2}\right)^n =
  \left(\frac{r}{\tau}\right)^n e^{n/2} \rho_s(r)$. -/
theorem distinguishingUpperBound_eq_banaszczykFactor_pow {n : ℕ} (hn : 0 < n)
    {s : ℝ} (hs : 0 < s) (r : ℝ) :
    distinguishingUpperBound n s r = (banaszczykFactor (r / banaszczykRadius n s)) ^ n := by
  rw [distinguishingUpperBound_def, gaussianScalar_def, banaszczykFactor_pow_eq,
    mul_assoc, ← Real.exp_add]
  congr 2
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpi0 : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have htau2 : (banaszczykRadius n s) ^ 2 = s ^ 2 * (n : ℝ) / (2 * Real.pi) :=
    banaszczykRadius_sq n s
  have htau0 : banaszczykRadius n s ≠ 0 := (banaszczykRadius_pos hn hs).ne'
  rw [div_pow, htau2]
  field_simp [hs.ne', hn0, hpi0]
  ring

/-- Upper bound of Corollary 1 (Section 3, lines 192–197):
for $n > 0$, $s > 0$, and $r_{\bm{x}} = \mathrm{dist}(\bm{x}, L) \ge \tau = s\sqrt{n/(2\pi)}$,
$\frac{\rho_s(L + \bm{x})}{\rho_s(L)} \le \left(\frac{r_{\bm{x}}}{\tau}\right)^n e^{n/2}
  \rho_s(r_{\bm{x}})$. -/
theorem distinguishing_inequality_upper {n : ℕ} (hn : 0 < n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    {s : ℝ} (hs : 0 < s) (x : EuclideanSpace ℝ (Fin n))
    (hr : banaszczykRadius n s ≤ latticeDist L x) :
    gaussianSetSum s (latticeCoset L x) /
      gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) ≤
    (latticeDist L x / banaszczykRadius n s) ^ n *
      Real.exp ((n : ℝ) / 2) * gaussianScalar s (latticeDist L x) := by
  set τ := banaszczykRadius n s
  set r_x := latticeDist L x
  have hτ : 0 < τ := banaszczykRadius_pos hn hs
  set c := r_x / τ
  have hc : 1 ≤ c := (one_le_div hτ).mpr hr
  have hcr : c * s * Real.sqrt ((n : ℝ) / (2 * Real.pi)) = r_x := by
    rw [mul_assoc]
    exact div_mul_cancel₀ r_x hτ.ne'
  have hban := banaszczyk_inequality_coset L hs hc x
  rw [hcr, latticeCoset_diff_ball_eq_self L x le_rfl] at hban
  refine hban.trans_eq ?_
  exact (distinguishingUpperBound_eq_banaszczykFactor_pow hn hs r_x).symm

/-- **Corollary 1 (`\label{corollary_more_tight_bound}`, Distinguishing inequality,
lines 174–200)**:
for any full discrete lattice $L \subset \mathbb{R}^n$ ($n > 0$), $s > 0$, and
$\bm{x} \in \mathbb{R}^n$ with $r_{\bm{x}} = \mathrm{dist}(\bm{x}, L) \ge \tau = s\sqrt{n/(2\pi)}$,
$$\rho_s(r_{\bm{x}}) \le \frac{\rho_s(L + \bm{x})}{\rho_s(L)}
  \le \left(\frac{r_{\bm{x}}}{\tau}\right)^n e^{n/2} \rho_s(r_{\bm{x}}).$$ -/
theorem distinguishing_inequality {n : ℕ} (hn : 0 < n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    {s : ℝ} (hs : 0 < s) (x : EuclideanSpace ℝ (Fin n))
    (hr : banaszczykRadius n s ≤ latticeDist L x) :
    gaussianScalar s (latticeDist L x) ≤
      gaussianSetSum s (latticeCoset L x) /
        gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) ∧
    gaussianSetSum s (latticeCoset L x) /
      gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) ≤
    (latticeDist L x / banaszczykRadius n s) ^ n *
      Real.exp ((n : ℝ) / 2) * gaussianScalar s (latticeDist L x) :=
  ⟨distinguishing_inequality_lower L hs x, distinguishing_inequality_upper hn L hs x hr⟩

/-- **Corollary 1, monotonicity of the right-hand side (`\label{corollary_more_tight_bound}`,
lines 180 and 198–199)**:
$r \mapsto (r/\tau)^n e^{n/2} \rho_s(r)$ is strictly decreasing on $[\tau, \infty)$. -/
theorem strictAntiOn_distinguishingUpperBound {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
    StrictAntiOn (distinguishingUpperBound n s) (Set.Ici (banaszczykRadius n s)) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  have hτ : 0 < banaszczykRadius n s := banaszczykRadius_pos hn hs
  rw [distinguishingUpperBound_eq_banaszczykFactor_pow hn hs r₁,
    distinguishingUpperBound_eq_banaszczykFactor_pow hn hs r₂]
  have hc₁ : 1 ≤ r₁ / banaszczykRadius n s := (one_le_div hτ).mpr hr₁
  have hc₂ : 1 ≤ r₂ / banaszczykRadius n s := (one_le_div hτ).mpr hr₂
  have hc₁₂ : r₁ / banaszczykRadius n s < r₂ / banaszczykRadius n s :=
    div_lt_div_of_pos_right hr₁₂ hτ
  have hbf : banaszczykFactor (r₂ / banaszczykRadius n s) <
      banaszczykFactor (r₁ / banaszczykRadius n s) :=
    strictAntiOn_banaszczykFactor hc₁ hc₂ hc₁₂
  exact pow_lt_pow_left₀ hbf (banaszczykFactor_nonneg (zero_le_one.trans hc₂)) hn.ne'

/-- Antitonicity of the Corollary 1 upper bound on $[\tau, \infty)$. -/
theorem antitoneOn_distinguishingUpperBound {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
    AntitoneOn (distinguishingUpperBound n s) (Set.Ici (banaszczykRadius n s)) :=
  (strictAntiOn_distinguishingUpperBound hn hs).antitoneOn

/-- Distance from $\bm{x} = (m + 1/2)\bm{e}_0$ ($m \in \mathbb{Z}$) to the standard integer lattice
$\mathbb{Z}^n \subset \mathbb{R}^n$ ($n > 0$) is $1/2$. -/
theorem latticeDist_euclideanColLattice_one_single_half_add_int {n : ℕ} (hn : 0 < n) (m : ℤ) :
    latticeDist (1 : Matrix (Fin n) (Fin n) ℝ).euclideanColLattice
      (EuclideanSpace.single ⟨0, hn⟩ ((1 / 2 : ℝ) + (m : ℝ))) = 1 / 2 := by
  set L := (1 : Matrix (Fin n) (Fin n) ℝ).euclideanColLattice
  set i₀ : Fin n := ⟨0, hn⟩
  set x : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ ((1 / 2 : ℝ) + (m : ℝ))
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).det ≠ 0 := by simp
  have : DiscreteTopology L := Matrix.discreteTopology_euclideanColLattice h1
  refine le_antisymm ?_ ?_
  · let z₀ : Fin n → ℤ := fun j ↦ if j = i₀ then m else 0
    let v₀ : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ fun j ↦ (z₀ j : ℝ))
    have hv₀ : v₀ ∈ L := (Matrix.mem_euclideanColLattice_iff _ _).mpr ⟨z₀, rfl⟩
    have hsub : x - v₀ = EuclideanSpace.single i₀ (1 / 2 : ℝ) := by
      ext j
      change (x - v₀) j = (EuclideanSpace.single i₀ (1 / 2 : ℝ)) j
      simp only [x, v₀, z₀, EuclideanSpace.single, PiLp.sub_apply, PiLp.single_apply,
        Matrix.one_mulVec]
      split_ifs <;> ring
    refine (latticeDist_le_norm_sub L hv₀).trans_eq ?_
    rw [hsub, EuclideanSpace.single, PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
  · obtain ⟨v, hvL, hdist⟩ := exists_mem_norm_sub_eq_latticeDist L x
    rw [← hdist]
    obtain ⟨z, rfl⟩ := (Matrix.mem_euclideanColLattice_iff _ _).mp hvL
    have hne : 1 + 2 * (m - z i₀) ≠ 0 := by omega
    have habs : (1 : ℝ) ≤ |(1 : ℝ) + 2 * ((m : ℝ) - (z i₀ : ℝ))| := by
      exact_mod_cast Int.one_le_abs hne
    have hcoord : (1 / 2 : ℝ) ≤ ‖(x - WithLp.toLp 2
        ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ fun j ↦ (z j : ℝ))) i₀‖ := by
      have happly : (x - WithLp.toLp 2
          ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ fun j ↦ (z j : ℝ))) i₀ =
          (1 / 2 : ℝ) + (m : ℝ) - (z i₀ : ℝ) := by
        simp [x, EuclideanSpace.single, Matrix.one_mulVec]
      rw [happly, Real.norm_eq_abs]
      have heq : (1 / 2 : ℝ) + (m : ℝ) - (z i₀ : ℝ) =
          ((1 : ℝ) + 2 * ((m : ℝ) - (z i₀ : ℝ))) / 2 := by ring
      have habs2 : |(2 : ℝ)| = 2 := abs_of_pos zero_lt_two
      rw [heq, abs_div, habs2]
      linarith
    exact hcoord.trans (PiLp.norm_apply_le _ i₀)

/-- **Errata Counterexample for the literal denominator $\rho_s(\bm{x})$ in Corollary 1
(Section 3, line 178)**:
on $n = 1$, $L = \mathbb{Z} \subset \mathbb{R}^1$, $s = 1$, and $\bm{x} = (3/2) \in \mathbb{R}^1$,
all hypotheses of Corollary 1 hold ($s > 0$ and $r_{\bm{x}} = 1/2 \ge \tau = 1/\sqrt{2\pi}$),
yet the literal quotient $\rho_s(L + \bm{x}) / \rho_s(\bm{x})$ printed in the display of
Corollary 1 (line 178) strictly exceeds the right-hand side
$(r_{\bm{x}}/\tau)^1 e^{1/2} \rho_s(r_{\bm{x}})$ (whereas the proof on line 194 and Corollaries
2–3 on lines 230 and 245 divide by $\rho_s(L)$). -/
theorem exists_counterexample_distinguishing_inequality_literal_denom :
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 1))) (_ : DiscreteTopology L)
      (_ : IsZLattice ℝ L) (s : ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      0 < s ∧ banaszczykRadius 1 s ≤ latticeDist L x ∧
      (latticeDist L x / banaszczykRadius 1 s) ^ (1 : ℕ) *
        Real.exp ((1 : ℕ) / (2 : ℝ)) * gaussianScalar s (latticeDist L x) <
      gaussianSetSum s (latticeCoset L x) / gaussianVec s x := by
  set L := (1 : Matrix (Fin 1) (Fin 1) ℝ).euclideanColLattice
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).det ≠ 0 := by simp
  have : DiscreteTopology L := Matrix.discreteTopology_euclideanColLattice h1
  have : IsZLattice ℝ L := Matrix.isZLattice_euclideanColLattice h1
  set x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (3 / 2 : ℝ)
  have hx_eq : x = EuclideanSpace.single ⟨0, Nat.one_pos⟩ ((1 / 2 : ℝ) + ((1 : ℤ) : ℝ)) := by
    ext i; fin_cases i; norm_num [x]
  have hdist : latticeDist L x = 1 / 2 := by
    rw [hx_eq]
    exact latticeDist_euclideanColLattice_one_single_half_add_int Nat.one_pos 1
  have htau : banaszczykRadius 1 1 ≤ latticeDist L x := by
    rw [hdist, banaszczykRadius_def, one_mul, Nat.cast_one]
    have hle : (1 : ℝ) / (2 * Real.pi) ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [Real.pi_gt_three]
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by norm_num))
  refine ⟨L, inferInstance, inferInstance, 1, x, zero_lt_one, htau, ?_⟩
  have hrhs_le_one : (latticeDist L x / banaszczykRadius 1 1) ^ (1 : ℕ) *
      Real.exp ((1 : ℕ) / (2 : ℝ)) * gaussianScalar 1 (latticeDist L x) ≤ 1 := by
    change distinguishingUpperBound 1 1 (latticeDist L x) ≤ 1
    rw [distinguishingUpperBound_eq_banaszczykFactor_pow Nat.one_pos zero_lt_one, pow_one]
    exact banaszczykFactor_le_one ((one_le_div (banaszczykRadius_pos Nat.one_pos zero_lt_one)).mpr
      htau)
  let z₁ : Fin 1 → ℤ := fun _ ↦ -1
  let v₁ : EuclideanSpace ℝ (Fin 1) :=
    WithLp.toLp 2 ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ fun j ↦ (z₁ j : ℝ))
  have hv₁ : v₁ ∈ L := (Matrix.mem_euclideanColLattice_iff _ _).mpr ⟨z₁, rfl⟩
  have hu_mem : v₁ + x ∈ latticeCoset L x := (mem_latticeCoset_iff L x (v₁ + x)).mpr ⟨v₁, hv₁, rfl⟩
  have hu_eq : v₁ + x = EuclideanSpace.single 0 (1 / 2 : ℝ) := by
    ext i; fin_cases i
    change (v₁ + x) 0 = (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)) 0
    simp [v₁, z₁, x, EuclideanSpace.single]; ring
  have hsum_coset := summable_gaussianVec_latticeCoset L zero_lt_one x
  have hge_term : gaussianVec 1 (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)) ≤
      gaussianSetSum 1 (latticeCoset L x) := by
    rw [gaussianSetSum_def, ← hu_eq]
    exact hsum_coset.le_tsum ⟨v₁ + x, hu_mem⟩ fun u _ ↦ gaussianVec_nonneg 1 _
  have hnorm_half : ‖EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)‖ = 1 / 2 := by
    rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
  have hnorm_x : ‖x‖ = 3 / 2 := by
    rw [show x = PiLp.single 2 (0 : Fin 1) (3 / 2 : ℝ) from rfl,
      PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
  have hgt_one : 1 < gaussianSetSum 1 (latticeCoset L x) / gaussianVec 1 x := by
    rw [one_lt_div (gaussianVec_pos 1 x)]
    refine lt_of_lt_of_le ?_ hge_term
    rw [gaussianVec_def, gaussianVec_def, hnorm_x, hnorm_half, Real.exp_lt_exp]
    nlinarith [Real.pi_pos]
  exact hrhs_le_one.trans_lt hgt_one

end Papers.arxiv_2605_10461
