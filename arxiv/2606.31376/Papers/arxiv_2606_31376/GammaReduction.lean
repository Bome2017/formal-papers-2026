module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, Guorui Ma, Yangrui Xiang, Zhifei
   Yan, "The sharp threshold for rainbow stackings of random edge‐colourings", arXiv:2606.31376,
   https://arxiv.org/abs/2606.31376v1, DOI: https://doi.org/10.1112/blms.70522. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2606_31376.NearEndpoint

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Non-Endpoint Cutoff, Continuous Inverse-Binomial Map, and Gamma Counting Reduction

Formalization of the first half of Section 5.4 (The hard case II: the non-endpoint Gamma bound)
of *The sharp threshold for rainbow stackings of random edge-colourings* by Hong Liu, Guorui Ma,
Yangrui Xiang, and Zhifei Yan (`rainbow_stacking.tex`,
lines 747–814).

## Main declarations

- **Non-endpoint cutoff & inverse-binomial map**: `nonEndpointCutoffZ`,
  `two_le_nonEndpointCutoffZ`, `invChooseTwo`, `invChooseTwo_zero`,
  `one_le_invChooseTwo`, `invChooseTwo_pos`, `invChooseTwo_mono`,
  `monotoneOn_invChooseTwo`, `strictMonoOn_invChooseTwo`,
  `invChooseTwo_mul_sub_one_div_two`, `invChooseTwo_mul_sub_one_div_two_eq`,
  `invChooseTwo_natCast_choose_two`, `invChooseTwo_le_iff`, `lt_invChooseTwo_iff`,
  `invChooseTwo_natCast_le_iff`, `natCast_lt_invChooseTwo_iff`.
- **Single-edge defect fiber & Gamma counting bound**: `defectWeightFiber`,
  `mem_defectWeightFiber_iff`, `gammaCountingSum`, `gammaCountingSum_nonneg`,
  `unconstrainedFiberTerm`, `unconstrainedFiberTerm_pos`,
  `gammaCountingSum_le_four_mul_unconstrainedFiberTerm`,
  `unconstrainedFiberTerm_floor_le_div_gamma`,
  `gammaCountingSum_le_six_div_gamma`.
- **Non-endpoint defect reduction & witnesses**: `choose_add_le_choose_nonEndpointCutoffZ`,
  `invChooseTwo_add_le_nonEndpointCutoffZ`, `nonEndpointDefects`,
  `mem_nonEndpointDefects_iff`, `nonEndpointDefects_eq_filter_not_forall`,
  `sum_admissibleTreeDefects_eq_nearEndpoint_add_nonEndpoint`,
  `nonEndpointWeightProfiles`, `mem_nonEndpointWeightProfiles_iff`,
  `gammaSumTerm`, `gammaSumTerm_pos`, `nonendpoint_treeDefectSum_le_gammaSum`,
  `nonEndpointDefects_treeDefectSum_le_gammaSum`,
  `exists_mem_nonEndpointWeightProfiles`, `exists_notMem_nonEndpointWeightProfiles`.

## Source correspondence

- Section 5.4 (`\label{subsec:hard_regime_non}`, lines 747–814):
  - Parameters $z = n - y + 2$ and $h(K) = \frac{1 + \sqrt{1 + 8 K}}{2}$ (lines 750–755):
    `nonEndpointCutoffZ`, `invChooseTwo`, `invChooseTwo_mul_sub_one_div_two`,
    `invChooseTwo_natCast_choose_two`, `invChooseTwo_le_iff`.
  - `\label{eq:Af-ratio}` and `\label{eq:B-by-As}` (lines 767–792): `defectWeightFiber`,
    `gammaCountingSum`, `unconstrainedFiberTerm`,
    `gammaCountingSum_le_four_mul_unconstrainedFiberTerm`.
  - `\label{eq:gamma-counting-bound}` (lines 773–805):
    `unconstrainedFiberTerm_floor_le_div_gamma`, `gammaCountingSum_le_six_div_gamma`.
  - Cutoff bound $\binom{f}{2} + t \le \binom{z}{2}$ for $f < n - y$ (lines 806–812):
    `choose_add_le_choose_nonEndpointCutoffZ`, `invChooseTwo_add_le_nonEndpointCutoffZ`.
  - `\label{lem:nonendpoint-gamma-reduction}` and `\label{eq:nonendpoint-gamma-sum}`
    (lines 757–764, 812–813): `nonEndpointWeightProfiles`, `gammaSumTerm`,
    `nonendpoint_treeDefectSum_le_gammaSum`, `nonEndpointDefects_treeDefectSum_le_gammaSum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_31376

/-! ### 1. Non-Endpoint Cutoff $z(n)$ and Continuous Inverse-Binomial Map $h(K)$ -/

section InverseChooseTwo

/-- Non-endpoint fixed-vertex cutoff $z(n) := n - y(n) + 2$, where $y(n)$ is `movedCutoffY n`. -/
noncomputable def nonEndpointCutoffZ (n : ℕ) : ℕ :=
  n - movedCutoffY n + 2

theorem nonEndpointCutoffZ_def (n : ℕ) :
    nonEndpointCutoffZ n = n - movedCutoffY n + 2 := by rfl

/-- `nonEndpointCutoffZ n` is always at least `2`. -/
theorem two_le_nonEndpointCutoffZ (n : ℕ) : 2 ≤ nonEndpointCutoffZ n := by
  rw [nonEndpointCutoffZ_def]; omega

/-- `nonEndpointCutoffZ n` is always at least `1`. -/
theorem one_le_nonEndpointCutoffZ (n : ℕ) : 1 ≤ nonEndpointCutoffZ n :=
  le_trans (by decide : 1 ≤ 2) (two_le_nonEndpointCutoffZ n)

/-- Continuous positive inverse $h(K) := \frac{1 + \sqrt{1 + 8 K}}{2}$ of $x \mapsto \binom{x}{2}$
on $[1, \infty)$. -/
noncomputable def invChooseTwo (K : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + 8 * K)) / 2

theorem invChooseTwo_def (K : ℝ) :
    invChooseTwo K = (1 + Real.sqrt (1 + 8 * K)) / 2 := by rfl

@[simp, grind =]
theorem invChooseTwo_zero : invChooseTwo 0 = 1 := by
  rw [invChooseTwo_def]; norm_num

/-- For every $K \ge 0$, `1 ≤ invChooseTwo K`. -/
theorem one_le_invChooseTwo {K : ℝ} (hK : 0 ≤ K) : 1 ≤ invChooseTwo K := by
  rw [invChooseTwo_def]
  have hsq : (1 : ℝ) ≤ Real.sqrt (1 + 8 * K) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  linarith

/-- For every $K \ge 0$, `0 < invChooseTwo K`. -/
theorem invChooseTwo_pos {K : ℝ} (hK : 0 ≤ K) : 0 < invChooseTwo K :=
  lt_of_lt_of_le zero_lt_one (one_le_invChooseTwo hK)

/-- `invChooseTwo` is strictly monotone on `Set.Ici 0`. -/
theorem strictMonoOn_invChooseTwo : StrictMonoOn invChooseTwo (Set.Ici 0) := by
  intro K₁ h₁ K₂ _ hlt
  rw [Set.mem_Ici] at h₁
  rw [invChooseTwo_def, invChooseTwo_def]
  have hsq : Real.sqrt (1 + 8 * K₁) < Real.sqrt (1 + 8 * K₂) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  linarith

/-- `invChooseTwo` is monotone on `Set.Ici 0`. -/
theorem monotoneOn_invChooseTwo : MonotoneOn invChooseTwo (Set.Ici 0) :=
  strictMonoOn_invChooseTwo.monotoneOn

/-- Monotonicity of `invChooseTwo` on $[0, \infty)$. -/
theorem invChooseTwo_mono {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (h : K₁ ≤ K₂) :
    invChooseTwo K₁ ≤ invChooseTwo K₂ :=
  monotoneOn_invChooseTwo hK₁ (hK₁.trans h) h

/-- Defining quadratic identity $\frac{h(K)(h(K) - 1)}{2} = K$ for all $K \ge 0$. -/
theorem invChooseTwo_mul_sub_one_div_two {K : ℝ} (hK : 0 ≤ K) :
    invChooseTwo K * (invChooseTwo K - 1) / 2 = K := by
  rw [invChooseTwo_def]
  set s := Real.sqrt (1 + 8 * K)
  have hs : s ^ 2 = 1 + 8 * K := Real.sq_sqrt (by linarith)
  linear_combination (1 / 8 : ℝ) * hs

/-- Left-inverse identity $h(x(x - 1)/2) = x$ for all $x \ge 1$. -/
theorem invChooseTwo_mul_sub_one_div_two_eq {x : ℝ} (hx : 1 ≤ x) :
    invChooseTwo (x * (x - 1) / 2) = x := by
  rw [invChooseTwo_def]
  have hrad : 1 + 8 * (x * (x - 1) / 2) = (2 * x - 1) ^ 2 := by ring
  rw [hrad, Real.sqrt_sq (by linarith)]
  ring

private lemma choose_two_real (m : ℕ) :
    (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih, Nat.cast_succ]
    ring

/-- On positive integers $m \ge 1$, $h\left(\binom{m}{2}\right) = m$. -/
theorem invChooseTwo_natCast_choose_two {m : ℕ} (hm : 1 ≤ m) :
    invChooseTwo (m.choose 2 : ℝ) = (m : ℝ) := by
  rw [choose_two_real, invChooseTwo_mul_sub_one_div_two_eq (by exact_mod_cast hm)]

/-- Order equivalence $h(K) \le x \iff K \le \frac{x(x - 1)}{2}$ for $K \ge 0$ and $x \ge 1$. -/
theorem invChooseTwo_le_iff {K x : ℝ} (hK : 0 ≤ K) (hx : 1 ≤ x) :
    invChooseTwo K ≤ x ↔ K ≤ x * (x - 1) / 2 := by
  constructor
  · intro hle
    have h1 : 1 ≤ invChooseTwo K := one_le_invChooseTwo hK
    have hmul : invChooseTwo K * (invChooseTwo K - 1) ≤ x * (x - 1) :=
      mul_le_mul hle (by linarith) (by linarith) (by linarith)
    linarith [invChooseTwo_mul_sub_one_div_two hK]
  · intro hle
    exact (invChooseTwo_mono hK hle).trans_eq (invChooseTwo_mul_sub_one_div_two_eq hx)

/-- Strict order equivalence $x < h(K) \iff \frac{x(x - 1)}{2} < K$ for $K \ge 0$ and $x \ge 1$. -/
theorem lt_invChooseTwo_iff {K x : ℝ} (hK : 0 ≤ K) (hx : 1 ≤ x) :
    x < invChooseTwo K ↔ x * (x - 1) / 2 < K := by
  rw [← not_le, invChooseTwo_le_iff hK hx, not_le]

/-- Natural-number binomial threshold characterization $h(K) \le m \iff K \le \binom{m}{2}$ for
$K : \mathbb{N}$ and $m \ge 1$. -/
theorem invChooseTwo_natCast_le_iff {K m : ℕ} (hm : 1 ≤ m) :
    invChooseTwo (K : ℝ) ≤ (m : ℝ) ↔ K ≤ m.choose 2 := by
  rw [invChooseTwo_le_iff (Nat.cast_nonneg K) (by exact_mod_cast hm), ← choose_two_real]
  exact_mod_cast Iff.rfl

/-- Strict natural-number threshold characterization $m < h(K) \iff \binom{m}{2} < K$ for
$K : \mathbb{N}$ and $m \ge 1$. -/
theorem natCast_lt_invChooseTwo_iff {K m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) < invChooseTwo (K : ℝ) ↔ m.choose 2 < K := by
  rw [← not_le, invChooseTwo_natCast_le_iff hm, not_le]

end InverseChooseTwo

/-! ### 2. Single-Edge Defect Fiber and Gamma Counting Bound -/

section GammaCountingBound

/-- Single-edge defect fiber $\{(f, t) \in \{0, \dots, n\}^2 : f + 2t \le n \text{ and }
\binom{f}{2} + t = K\}$. -/
def defectWeightFiber (n K : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Iic (n, n)).filter fun ft ↦ ft.1 + 2 * ft.2 ≤ n ∧ ft.1.choose 2 + ft.2 = K

theorem defectWeightFiber_def (n K : ℕ) :
    defectWeightFiber n K =
      (Finset.Iic (n, n)).filter fun ft ↦ ft.1 + 2 * ft.2 ≤ n ∧ ft.1.choose 2 + ft.2 = K := by rfl

/-- Membership characterization of `defectWeightFiber n K`. -/
@[simp, grind =]
theorem mem_defectWeightFiber_iff {n K : ℕ} {ft : ℕ × ℕ} :
    ft ∈ defectWeightFiber n K ↔ ft.1 + 2 * ft.2 ≤ n ∧ ft.1.choose 2 + ft.2 = K := by
  rw [defectWeightFiber_def, Finset.mem_filter, Finset.mem_Iic, Prod.le_def]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, by omega⟩, h⟩⟩

/-- Fiber sum $B(K) := \sum_{(f, t) \in \mathrm{defectWeightFiber}(n, K)}
\frac{1}{f! \, 2^t \, t!}$. -/
noncomputable def gammaCountingSum (n K : ℕ) : ℝ :=
  ∑ ft ∈ defectWeightFiber n K,
    1 / ((ft.1.factorial : ℝ) * (2 : ℝ) ^ ft.2 * (ft.2.factorial : ℝ))

theorem gammaCountingSum_def (n K : ℕ) :
    gammaCountingSum n K =
      ∑ ft ∈ defectWeightFiber n K,
        1 / ((ft.1.factorial : ℝ) * (2 : ℝ) ^ ft.2 * (ft.2.factorial : ℝ)) := by rfl

/-- `gammaCountingSum n K` is nonnegative for all `n K : ℕ`. -/
theorem gammaCountingSum_nonneg (n K : ℕ) : 0 ≤ gammaCountingSum n K := by
  rw [gammaCountingSum_def]
  refine Finset.sum_nonneg fun ft _ ↦ ?_
  have hf : (0 : ℝ) < ft.1.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ht : (0 : ℝ) < ft.2.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

/-- Unconstrained single-coordinate term
$A_f(K) := \frac{1}{f! \, 2^{K - \binom{f}{2}} \, (K - \binom{f}{2})!}$. -/
noncomputable def unconstrainedFiberTerm (K f : ℕ) : ℝ :=
  1 / ((f.factorial : ℝ) * (2 : ℝ) ^ (K - f.choose 2) * ((K - f.choose 2).factorial : ℝ))

theorem unconstrainedFiberTerm_def (K f : ℕ) :
    unconstrainedFiberTerm K f =
      1 / ((f.factorial : ℝ) * (2 : ℝ) ^ (K - f.choose 2) *
        ((K - f.choose 2).factorial : ℝ)) := by rfl

/-- `unconstrainedFiberTerm K f` is strictly positive for all `K f : ℕ`. -/
theorem unconstrainedFiberTerm_pos (K f : ℕ) : 0 < unconstrainedFiberTerm K f := by
  rw [unconstrainedFiberTerm_def]
  have hf : (0 : ℝ) < f.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ht : (0 : ℝ) < (K - f.choose 2).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

/-- `unconstrainedFiberTerm K f` is nonnegative for all `K f : ℕ`. -/
theorem unconstrainedFiberTerm_nonneg (K f : ℕ) : 0 ≤ unconstrainedFiberTerm K f :=
  (unconstrainedFiberTerm_pos K f).le

private lemma one_le_floor_invChooseTwo (K : ℕ) :
    1 ≤ ⌊invChooseTwo (K : ℝ)⌋₊ :=
  Nat.le_floor (by exact_mod_cast one_le_invChooseTwo (Nat.cast_nonneg K))

private lemma choose_floor_invChooseTwo_le (K : ℕ) :
    (⌊invChooseTwo (K : ℝ)⌋₊).choose 2 ≤ K := by
  set s := ⌊invChooseTwo (K : ℝ)⌋₊
  have hs1 : 1 ≤ s := one_le_floor_invChooseTwo K
  have hs_le : (s : ℝ) ≤ invChooseTwo (K : ℝ) :=
    Nat.floor_le (invChooseTwo_pos (Nat.cast_nonneg K)).le
  have hmul : (s : ℝ) * ((s : ℝ) - 1) / 2 ≤ K := by
    have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    have hp : (s : ℝ) * ((s : ℝ) - 1) ≤ invChooseTwo (K : ℝ) * (invChooseTwo (K : ℝ) - 1) :=
      mul_le_mul hs_le (by linarith) (by linarith) (by linarith)
    linarith [invChooseTwo_mul_sub_one_div_two (Nat.cast_nonneg K)]
  rw [← choose_two_real] at hmul
  exact_mod_cast hmul

private lemma lt_choose_floor_invChooseTwo_succ (K : ℕ) :
    K < (⌊invChooseTwo (K : ℝ)⌋₊ + 1).choose 2 := by
  set s := ⌊invChooseTwo (K : ℝ)⌋₊
  by_contra hnot
  push Not at hnot
  have hle : ((s + 1 : ℕ) : ℝ) ≤ invChooseTwo (K : ℝ) := by
    calc
      ((s + 1 : ℕ) : ℝ) = invChooseTwo (((s + 1).choose 2 : ℕ) : ℝ) :=
        (invChooseTwo_natCast_choose_two (by omega : 1 ≤ s + 1)).symm
      _ ≤ invChooseTwo (K : ℝ) :=
        invChooseTwo_mono (Nat.cast_nonneg _) (by exact_mod_cast hnot)
  linarith [Nat.lt_floor_add_one (invChooseTwo (K : ℝ)), show ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 by
    push_cast; ring]

private lemma factorial_mul_factorial_le_add (u f : ℕ) :
    u.factorial * f.factorial ≤ (u + f).factorial := by
  induction f with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, show u + (k + 1) = (u + k) + 1 by omega, Nat.factorial_succ]
    calc
      u.factorial * ((k + 1) * k.factorial) = (u.factorial * k.factorial) * (k + 1) := by ring
      _ ≤ (u + k).factorial * (u + k + 1) := Nat.mul_le_mul ih (by omega)
      _ = (u + k + 1) * (u + k).factorial := by ring

private lemma two_mul_add_one_le_two_pow_mul_factorial {f : ℕ} (hf : 2 ≤ f) :
    2 * (f + 1) ≤ 2 ^ f * f.factorial := by
  induction f, hf using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ, Nat.factorial_succ]
    calc
      2 * (k + 1 + 1) ≤ 2 * (k + 1) * 2 := by omega
      _ ≤ (2 ^ k * k.factorial) * (2 * (k + 1)) := Nat.mul_le_mul ih (by omega)
      _ = 2 ^ k * 2 * ((k + 1) * k.factorial) := by ring

private lemma unconstrainedFiberTerm_zero_eq_one (K : ℕ) :
    unconstrainedFiberTerm K 0 = unconstrainedFiberTerm K 1 := by
  simp [unconstrainedFiberTerm_def]

private lemma unconstrainedFiberTerm_one_le_two {K : ℕ} (hK : 1 ≤ K) :
    unconstrainedFiberTerm K 1 ≤ unconstrainedFiberTerm K 2 := by
  rw [unconstrainedFiberTerm_def, unconstrainedFiberTerm_def]
  have hc1 : (1 : ℕ).choose 2 = 0 := by decide
  have hc2 : (2 : ℕ).choose 2 = 1 := by decide
  rw [hc1, hc2, Nat.sub_zero]
  set u := K - 1
  have hKu : K = u + 1 := by omega
  rw [hKu]
  have hfac : u.factorial ≤ (u + 1).factorial := Nat.factorial_le (by omega)
  have hfacR : (u.factorial : ℝ) ≤ ((u + 1).factorial : ℝ) := by exact_mod_cast hfac
  have hu_pos : (0 : ℝ) < u.factorial := Nat.cast_pos.mpr (Nat.factorial_pos u)
  have hden : ((2 : ℕ).factorial : ℝ) * (2 : ℝ) ^ u * (u.factorial : ℝ) ≤
      ((1 : ℕ).factorial : ℝ) * (2 : ℝ) ^ (u + 1) * ((u + 1).factorial : ℝ) := by
    rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num,
      show ((1 : ℕ).factorial : ℝ) = 1 by norm_num, pow_succ]
    have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ u := by positivity
    nlinarith
  exact one_div_le_one_div_of_le (by
    rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num]; positivity) hden

private lemma unconstrainedFiberTerm_le_half_succ {K f : ℕ} (hf : 2 ≤ f)
    (hK : (f + 1).choose 2 ≤ K) :
    unconstrainedFiberTerm K f ≤ (1 / 2 : ℝ) * unconstrainedFiberTerm K (f + 1) := by
  rw [unconstrainedFiberTerm_def, unconstrainedFiberTerm_def]
  have hch : (f + 1).choose 2 = f.choose 2 + f := by
    rw [Nat.choose_succ_succ f 1, Nat.choose_one_right, add_comm]
  set u := K - (f + 1).choose 2
  have hsub : K - f.choose 2 = u + f := by omega
  rw [hsub]
  have hnat : 2 * ((f + 1).factorial * 2 ^ u * u.factorial) ≤
      f.factorial * 2 ^ (u + f) * (u + f).factorial := by
    have h1 := two_mul_add_one_le_two_pow_mul_factorial hf
    have h2 := factorial_mul_factorial_le_add u f
    calc
      2 * ((f + 1).factorial * 2 ^ u * u.factorial)
        = (2 * (f + 1)) * (f.factorial * 2 ^ u * u.factorial) := by
          rw [Nat.factorial_succ]; ring
      _ ≤ (2 ^ f * f.factorial) * (f.factorial * 2 ^ u * u.factorial) :=
          Nat.mul_le_mul_right _ h1
      _ = f.factorial * 2 ^ (u + f) * (u.factorial * f.factorial) := by
          rw [pow_add]; ring
      _ ≤ f.factorial * 2 ^ (u + f) * (u + f).factorial :=
          Nat.mul_le_mul_left _ h2
  have hreal : 2 * (((f + 1).factorial : ℝ) * (2 : ℝ) ^ u * (u.factorial : ℝ)) ≤
      (f.factorial : ℝ) * (2 : ℝ) ^ (u + f) * ((u + f).factorial : ℝ) := by
    exact_mod_cast hnat
  have hpos1 : (0 : ℝ) < ((f + 1).factorial : ℝ) * (2 : ℝ) ^ u * (u.factorial : ℝ) := by
    have : (0 : ℝ) < (f + 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have : (0 : ℝ) < u.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have hpos2 : (0 : ℝ) < (f.factorial : ℝ) * (2 : ℝ) ^ (u + f) * ((u + f).factorial : ℝ) := by
    linarith
  rw [show (1 / 2 : ℝ) * (1 / (((f + 1).factorial : ℝ) * (2 : ℝ) ^ u * (u.factorial : ℝ))) =
    1 / (2 * (((f + 1).factorial : ℝ) * (2 : ℝ) ^ u * (u.factorial : ℝ))) by ring]
  exact one_div_le_one_div_of_le (by positivity) hreal

private lemma sum_range_unconstrainedFiberTerm_le_three (K : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (hKm : m.choose 2 ≤ K) :
    ∑ f ∈ Finset.range (m + 1), unconstrainedFiberTerm K f ≤
      3 * unconstrainedFiberTerm K m := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_succ, Finset.sum_range_one, unconstrainedFiberTerm_zero_eq_one]
    linarith [unconstrainedFiberTerm_pos K 1]
  | succ k hk ih =>
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have hK1 : 1 ≤ K := by simpa using hKm
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        unconstrainedFiberTerm_zero_eq_one]
      linarith [unconstrainedFiberTerm_one_le_two hK1, unconstrainedFiberTerm_pos K 2]
    · have hk_ch : k.choose 2 ≤ K := (Nat.choose_le_choose 2 (by omega)).trans hKm
      rw [Finset.sum_range_succ]
      have hprev := ih hk_ch
      have hstep := unconstrainedFiberTerm_le_half_succ (by omega : 2 ≤ k) hKm
      linarith [unconstrainedFiberTerm_pos K (k + 1)]

/-- Geometric-ratio upper bound $B(K) \le 4 \, A_{\lfloor h(K) \rfloor}(K)$ valid for all
`n K : ℕ`. -/
theorem gammaCountingSum_le_four_mul_unconstrainedFiberTerm (n K : ℕ) :
    gammaCountingSum n K ≤ 4 * unconstrainedFiberTerm K ⌊invChooseTwo (K : ℝ)⌋₊ := by
  set s := ⌊invChooseTwo (K : ℝ)⌋₊
  have hs1 : 1 ≤ s := one_le_floor_invChooseTwo K
  have hs_ch : s.choose 2 ≤ K := choose_floor_invChooseTwo_le K
  have hlt_ch : K < (s + 1).choose 2 := lt_choose_floor_invChooseTwo_succ K
  have hmaps :
      Set.MapsTo Prod.fst (defectWeightFiber n K : Set (ℕ × ℕ))
        (Finset.range (s + 1) : Set ℕ) := by
    intro ft hft
    obtain ⟨-, hsum⟩ := mem_defectWeightFiber_iff.mp (Finset.mem_coe.mp hft)
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    push Not at hge
    have hch_ge : (s + 1).choose 2 ≤ ft.1.choose 2 := Nat.choose_le_choose 2 hge
    omega
  have hinj : Set.InjOn Prod.fst (defectWeightFiber n K : Set (ℕ × ℕ)) := by
    intro ft₁ h₁ ft₂ h₂ hf
    obtain ⟨-, hsum₁⟩ := mem_defectWeightFiber_iff.mp (Finset.mem_coe.mp h₁)
    obtain ⟨-, hsum₂⟩ := mem_defectWeightFiber_iff.mp (Finset.mem_coe.mp h₂)
    rw [hf] at hsum₁
    exact Prod.ext hf (by omega)
  have hterm_eq : ∀ ft ∈ defectWeightFiber n K,
      1 / ((ft.1.factorial : ℝ) * (2 : ℝ) ^ ft.2 * (ft.2.factorial : ℝ)) =
        unconstrainedFiberTerm K ft.1 := by
    intro ft hft
    obtain ⟨-, hsum⟩ := mem_defectWeightFiber_iff.mp hft
    have ht : ft.2 = K - ft.1.choose 2 := by omega
    rw [unconstrainedFiberTerm_def, ht]
  calc
    gammaCountingSum n K
      = ∑ ft ∈ defectWeightFiber n K, unconstrainedFiberTerm K ft.1 := by
        rw [gammaCountingSum_def]
        exact Finset.sum_congr rfl hterm_eq
    _ = ∑ f ∈ (defectWeightFiber n K).image Prod.fst, unconstrainedFiberTerm K f :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ f ∈ Finset.range (s + 1), unconstrainedFiberTerm K f :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          fun f _ _ ↦ unconstrainedFiberTerm_nonneg K f
    _ ≤ 3 * unconstrainedFiberTerm K s :=
        sum_range_unconstrainedFiberTerm_le_three K hs1 hs_ch
    _ ≤ 4 * unconstrainedFiberTerm K s := by
        linarith [unconstrainedFiberTerm_pos K s]

private lemma sq_add_one_le_two_pow {s : ℕ} (hs : 3 ≤ s) :
    (s + 1) ^ 2 ≤ 2 ^ (2 * s - 1) := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hquad : (k + 2) ^ 2 ≤ 4 * (k + 1) ^ 2 := by nlinarith
    have hpow : 4 * 2 ^ (2 * k - 1) = 2 ^ (2 * (k + 1) - 1) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
      congr 1
      omega
    exact hquad.trans ((Nat.mul_le_mul_left 4 ih).trans_eq hpow)

/-- Log-convexity comparison $A_{\lfloor h(K) \rfloor}(K) \le \frac{3 / 2}{\Gamma(h(K) + 1)}$
holding for every `K : ℕ`. -/
theorem unconstrainedFiberTerm_floor_le_div_gamma (K : ℕ) :
    unconstrainedFiberTerm K ⌊invChooseTwo (K : ℝ)⌋₊ ≤
      (3 / 2 : ℝ) / Real.Gamma (invChooseTwo (K : ℝ) + 1) := by
  set h := invChooseTwo (K : ℝ)
  set s := ⌊h⌋₊
  have hs1 : 1 ≤ s := one_le_floor_invChooseTwo K
  have hs_ch : s.choose 2 ≤ K := choose_floor_invChooseTwo_le K
  have hlt_ch : K < (s + 1).choose 2 := lt_choose_floor_invChooseTwo_succ K
  have hh_pos : 0 < h + 1 := by linarith [invChooseTwo_pos (Nat.cast_nonneg K)]
  have hgam_pos : 0 < Real.Gamma (h + 1) := Real.Gamma_pos_of_pos hh_pos
  set u := K - s.choose 2
  rcases eq_or_ne u 0 with hu0 | hu_ne
  · have hK_eq : K = s.choose 2 := by omega
    have hh_eq : h = (s : ℝ) := by
      dsimp only [h]
      rw [hK_eq, invChooseTwo_natCast_choose_two hs1]
    rw [unconstrainedFiberTerm_def, show K - s.choose 2 = 0 from hu0, pow_zero,
      Nat.factorial_zero, Nat.cast_one, mul_one, mul_one, hh_eq, Real.Gamma_nat_eq_factorial]
    have hs_pos : (0 : ℝ) < s.factorial := Nat.cast_pos.mpr (Nat.factorial_pos s)
    exact div_le_div_of_nonneg_right (by norm_num) hs_pos.le
  · have hu1 : 1 ≤ u := by omega
    have hs2 : 2 ≤ s := by
      by_contra hlt2
      have hs_eq1 : s = 1 := by omega
      rw [hs_eq1] at hlt_ch
      have hK0 : K = 0 := by
        have : (1 + 1).choose 2 = 1 := by decide
        omega
      omega
    set θ := h - (s : ℝ)
    have hθ_nn : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (invChooseTwo_pos (Nat.cast_nonneg K)).le)
    have hθ_lt1 : θ < 1 := by
      dsimp only [θ]
      linarith [Nat.lt_floor_add_one h]
    have hu_cast : (u : ℝ) = θ * (2 * (s : ℝ) + θ - 1) / 2 := by
      have hKu : (u : ℝ) = (K : ℝ) - (s.choose 2 : ℝ) := Nat.cast_sub hs_ch
      have hK_quad : (K : ℝ) = ((s : ℝ) + θ) * ((s : ℝ) + θ - 1) / 2 := by
        have hsum : (s : ℝ) + θ = h := by dsimp only [θ]; ring
        rw [hsum, invChooseTwo_mul_sub_one_div_two (Nat.cast_nonneg K)]
      rw [hKu, hK_quad, choose_two_real]
      ring
    have hθ_pos : 0 < θ := by
      by_contra hle0
      have hθ0 : θ = 0 := le_antisymm (not_lt.mp hle0) hθ_nn
      rw [hθ0] at hu_cast
      have hu0' : (u : ℝ) = 0 := by linarith
      have : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
      linarith
    have hfeq : ∀ {y : ℝ}, 0 < y →
        (Real.log ∘ Real.Gamma) (y + 1) = (Real.log ∘ Real.Gamma) y + Real.log y := by
      intro y hy
      simp only [Function.comp_apply, Real.Gamma_add_one hy.ne',
        Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne', add_comm]
    have hbm := Real.BohrMollerup.f_add_nat_le Real.convexOn_log_Gamma hfeq
      (Nat.succ_ne_zero s) hθ_pos hθ_lt1.le
    simp only [Function.comp_apply] at hbm
    have harg : ((s + 1 : ℕ) : ℝ) + θ = h + 1 := by push_cast; dsimp only [θ]; ring
    have hgam_nat : Real.Gamma ((s + 1 : ℕ) : ℝ) = (s.factorial : ℝ) := by
      rw [Nat.cast_succ, Real.Gamma_nat_eq_factorial]
    rw [harg, hgam_nat] at hbm
    have hs_fac_pos : (0 : ℝ) < s.factorial := Nat.cast_pos.mpr (Nat.factorial_pos s)
    have hgam_le : Real.Gamma (h + 1) ≤
        (s.factorial : ℝ) * Real.exp (θ * Real.log ((s + 1 : ℕ) : ℝ)) := by
      have hexp := Real.exp_le_exp.mpr hbm
      rwa [Real.exp_log hgam_pos, Real.exp_add, Real.exp_log hs_fac_pos] at hexp
    have hexp_bound : Real.exp (θ * Real.log ((s + 1 : ℕ) : ℝ)) ≤
        (3 / 2 : ℝ) * ((2 : ℝ) ^ u * (u.factorial : ℝ)) := by
      rcases eq_or_lt_of_le hs2 with hs_eq2 | hs3
      · rw [← hs_eq2]
        have h1 : Real.exp (θ * Real.log (((2 : ℕ) + 1 : ℕ) : ℝ)) ≤ 3 := by
          calc
            Real.exp (θ * Real.log (((2 : ℕ) + 1 : ℕ) : ℝ))
              ≤ Real.exp (1 * Real.log (3 : ℝ)) := by
                rw [show (((2 : ℕ) + 1 : ℕ) : ℝ) = 3 by norm_num]
                exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hθ_lt1.le
                  (Real.log_nonneg (by norm_num)))
            _ = 3 := by rw [one_mul, Real.exp_log (by norm_num)]
        have h2u : (2 : ℝ) ≤ (2 : ℝ) ^ u * (u.factorial : ℝ) := by
          have hp : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ u :=
            pow_le_pow_right₀ (by norm_num) hu1
          have hf1 : (1 : ℝ) ≤ u.factorial := by exact_mod_cast Nat.factorial_pos u
          nlinarith
        exact h1.trans (by linarith)
      · have hs3' : 3 ≤ s := hs3
        have h2s_pos : (0 : ℝ) < 2 * (s : ℝ) - 1 := by
          have : (3 : ℝ) ≤ s := by exact_mod_cast hs3'
          linarith
        have hθ_le : θ ≤ 2 * (u : ℝ) / (2 * (s : ℝ) - 1) := by
          rw [le_div_iff₀ h2s_pos]
          nlinarith [hu_cast, sq_nonneg θ]
        have hpow_nat : (((s + 1 : ℕ) : ℝ) ^ 2) ≤ (2 : ℝ) ^ (2 * s - 1) := by
          exact_mod_cast sq_add_one_le_two_pow hs3'
        have hlog_ineq : 2 * Real.log ((s + 1 : ℕ) : ℝ) ≤ (2 * (s : ℝ) - 1) * Real.log 2 := by
          have hpos_sq : 0 < ((s + 1 : ℕ) : ℝ) ^ 2 := by positivity
          have hlog := Real.log_le_log hpos_sq hpow_nat
          rw [Real.log_pow, Real.log_pow, Nat.cast_sub (by omega : 1 ≤ 2 * s),
            Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hlog
          linarith
        have hlog_s1_nn : 0 ≤ Real.log ((s + 1 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ s + 1))
        have hθ_log : θ * Real.log ((s + 1 : ℕ) : ℝ) ≤ (u : ℝ) * Real.log 2 := by
          calc
            θ * Real.log ((s + 1 : ℕ) : ℝ)
              ≤ (2 * (u : ℝ) / (2 * (s : ℝ) - 1)) * Real.log ((s + 1 : ℝ)) := by
                rw [Nat.cast_succ]
                exact mul_le_mul_of_nonneg_right hθ_le (by rw [← Nat.cast_succ]; exact hlog_s1_nn)
            _ = (u : ℝ) * (2 * Real.log ((s + 1 : ℕ) : ℝ)) / (2 * (s : ℝ) - 1) := by
                rw [Nat.cast_succ]; ring
            _ ≤ (u : ℝ) * ((2 * (s : ℝ) - 1) * Real.log 2) / (2 * (s : ℝ) - 1) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hlog_ineq (Nat.cast_nonneg u)) h2s_pos.le
            _ = (u : ℝ) * Real.log 2 := by field_simp [h2s_pos.ne']
        calc
          Real.exp (θ * Real.log ((s + 1 : ℕ) : ℝ))
            ≤ Real.exp ((u : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hθ_log
          _ = (2 : ℝ) ^ u := by
              rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          _ ≤ (3 / 2 : ℝ) * ((2 : ℝ) ^ u * (u.factorial : ℝ)) := by
              have h2_pos : (0 : ℝ) < (2 : ℝ) ^ u := by positivity
              have hf1 : (1 : ℝ) ≤ u.factorial := by exact_mod_cast Nat.factorial_pos u
              nlinarith
    rw [unconstrainedFiberTerm_def]
    change 1 / ((s.factorial : ℝ) * (2 : ℝ) ^ u * (u.factorial : ℝ)) ≤
      (3 / 2 : ℝ) / Real.Gamma (h + 1)
    have hden_pos : (0 : ℝ) < (s.factorial : ℝ) * (2 : ℝ) ^ u * (u.factorial : ℝ) := by
      have : (0 : ℝ) < u.factorial := Nat.cast_pos.mpr (Nat.factorial_pos u)
      positivity
    rw [div_le_div_iff₀ hden_pos hgam_pos]
    calc
      1 * Real.Gamma (h + 1)
        ≤ (s.factorial : ℝ) * Real.exp (θ * Real.log ((s + 1 : ℕ) : ℝ)) := by linarith
      _ ≤ (s.factorial : ℝ) * ((3 / 2 : ℝ) * ((2 : ℝ) ^ u * (u.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_bound hs_fac_pos.le
      _ = 3 / 2 * ((s.factorial : ℝ) * (2 : ℝ) ^ u * (u.factorial : ℝ)) := by ring

/-- **Gamma Counting Bound**: for all `n K : ℕ`,
$B(K) \le \frac{6}{\Gamma(h(K) + 1)}$. -/
theorem gammaCountingSum_le_six_div_gamma (n K : ℕ) :
    gammaCountingSum n K ≤ 6 / Real.Gamma (invChooseTwo (K : ℝ) + 1) := by
  calc
    gammaCountingSum n K
      ≤ 4 * unconstrainedFiberTerm K ⌊invChooseTwo (K : ℝ)⌋₊ :=
        gammaCountingSum_le_four_mul_unconstrainedFiberTerm n K
    _ ≤ 4 * ((3 / 2 : ℝ) / Real.Gamma (invChooseTwo (K : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (unconstrainedFiberTerm_floor_le_div_gamma K) (by norm_num)
    _ = 6 / Real.Gamma (invChooseTwo (K : ℝ) + 1) := by ring

end GammaCountingBound

/-! ### 3. Non-Endpoint Weight Cutoff and Gamma Reduction -/

section NonEndpointReduction

private lemma choose_two_add_le_choose_two_add_two_mul_local (f t : ℕ) :
    f.choose 2 + t ≤ (f + 2 * t).choose 2 := by
  induction t with
  | zero => simp
  | succ k ih =>
    have h1 : (f + 2 * k + 1).choose 2 = (f + 2 * k).choose 2 + (f + 2 * k) := by
      rw [Nat.choose_succ_succ (f + 2 * k) 1, Nat.choose_one_right, add_comm]
    have h2 : (f + 2 * k + 2).choose 2 = (f + 2 * k + 1).choose 2 + (f + 2 * k + 1) := by
      rw [show f + 2 * k + 2 = (f + 2 * k + 1) + 1 from rfl,
        Nat.choose_succ_succ (f + 2 * k + 1) 1, Nat.choose_one_right, add_comm]
    rw [show f + 2 * (k + 1) = f + 2 * k + 2 by omega]
    omega

private lemma two_div_three_lt_log_two : (2 / 3 : ℝ) < Real.log 2 := by
  have hstep : (14 / 15 : ℝ) < Real.exp (-1 / 15 : ℝ) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 15 : ℝ) ≠ 0)]
  have hpow : (14 / 15 : ℝ) ^ 10 < (Real.exp (-1 / 15 : ℝ)) ^ 10 :=
    pow_lt_pow_left₀ hstep (by norm_num) (by decide)
  rw [← Real.exp_nat_mul] at hpow
  have hexp : Real.exp ((10 : ℕ) * (-1 / 15 : ℝ)) = Real.exp (-2 / 3 : ℝ) := by
    congr 1; norm_num
  rw [hexp] at hpow
  have hhalf : (1 / 2 : ℝ) < Real.exp (-2 / 3 : ℝ) :=
    lt_trans (by norm_num : (1 / 2 : ℝ) < (14 / 15 : ℝ) ^ 10) hpow
  have hexp_lt : Real.exp (2 / 3 : ℝ) < 2 := by
    have hprod : Real.exp (-2 / 3 : ℝ) * Real.exp (2 / 3 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hmul := mul_lt_mul_of_pos_right hhalf (Real.exp_pos (2 / 3 : ℝ))
    linarith
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_lt

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  have hstep : (5 / 6 : ℝ) < Real.exp (-1 / 6 : ℝ) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 6 : ℝ) ≠ 0)]
  have hpow : (5 / 6 : ℝ) ^ 6 < (Real.exp (-1 / 6 : ℝ)) ^ 6 :=
    pow_lt_pow_left₀ hstep (by norm_num) (by decide)
  rw [← Real.exp_nat_mul] at hpow
  have hexp : Real.exp ((6 : ℕ) * (-1 / 6 : ℝ)) = Real.exp (-1 : ℝ) := by
    congr 1; norm_num
  rw [hexp] at hpow
  have h13 : (1 / 3 : ℝ) < Real.exp (-1 : ℝ) :=
    lt_trans (by norm_num : (1 / 3 : ℝ) < (5 / 6 : ℝ) ^ 6) hpow
  have hexp1 : Real.exp 1 < 3 := by
    have hprod : Real.exp (-1 : ℝ) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
    have hmul := mul_lt_mul_of_pos_right h13 (Real.exp_pos 1)
    linarith
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp1

private lemma three_div_two_lt_log_five : (3 / 2 : ℝ) < Real.log 5 := by
  have hstep : (7 / 8 : ℝ) < Real.exp (-1 / 8 : ℝ) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 8 : ℝ) ≠ 0)]
  have hpow : (7 / 8 : ℝ) ^ 12 < (Real.exp (-1 / 8 : ℝ)) ^ 12 :=
    pow_lt_pow_left₀ hstep (by norm_num) (by decide)
  rw [← Real.exp_nat_mul] at hpow
  have hexp : Real.exp ((12 : ℕ) * (-1 / 8 : ℝ)) = Real.exp (-3 / 2 : ℝ) := by
    congr 1; norm_num
  rw [hexp] at hpow
  have h15 : (1 / 5 : ℝ) < Real.exp (-3 / 2 : ℝ) :=
    lt_trans (by norm_num : (1 / 5 : ℝ) < (7 / 8 : ℝ) ^ 12) hpow
  have hexp32 : Real.exp (3 / 2 : ℝ) < 5 := by
    have hprod : Real.exp (-3 / 2 : ℝ) * Real.exp (3 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hmul := mul_lt_mul_of_pos_right h15 (Real.exp_pos (3 / 2 : ℝ))
    linarith
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp32

private lemma movedCutoffY_le_two_of_le_four {n : ℕ} (hn : n ≤ 4) :
    movedCutoffY n ≤ 2 := by
  rw [movedCutoffY_def]
  interval_cases n
  · simp
  · simp
  · have hlt : ((2 : ℕ) : ℝ) / Real.log ((2 : ℕ) : ℝ) < 3 := by
      norm_num
      rw [div_lt_iff₀ (Real.log_pos (by norm_num))]
      linarith [two_div_three_lt_log_two]
    have hfl : ⌊((2 : ℕ) : ℝ) / Real.log ((2 : ℕ) : ℝ)⌋₊ < 3 :=
      (Nat.floor_lt (by positivity)).mpr hlt
    omega
  · have hlt : ((3 : ℕ) : ℝ) / Real.log ((3 : ℕ) : ℝ) < 3 := by
      norm_num
      rw [div_lt_iff₀ (Real.log_pos (by norm_num))]
      linarith [one_lt_log_three]
    have hfl : ⌊((3 : ℕ) : ℝ) / Real.log ((3 : ℕ) : ℝ)⌋₊ < 3 :=
      (Nat.floor_lt (by positivity)).mpr hlt
    omega
  · have hlog4 : (4 / 3 : ℝ) < Real.log 4 := by
      have : Real.log (4 : ℝ) = Real.log ((2 : ℝ) ^ 2) := by norm_num
      rw [this, Real.log_pow]
      push_cast
      linarith [two_div_three_lt_log_two]
    have hlt : ((4 : ℕ) : ℝ) / Real.log ((4 : ℕ) : ℝ) < 3 := by
      norm_num
      rw [div_lt_iff₀ (by linarith)]
      linarith
    have hfl : ⌊((4 : ℕ) : ℝ) / Real.log ((4 : ℕ) : ℝ)⌋₊ < 3 :=
      (Nat.floor_lt (by positivity)).mpr hlt
    omega

private lemma two_mul_choose_two_int (k : ℕ) :
    2 * (k.choose 2 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, mul_add, ih, Nat.cast_succ]
    ring

/-- Every single-edge defect $(f, t)$ with $f + 2 t \le n$ and $f < n - y(n)$ satisfies
$\binom{f}{2} + t \le \binom{z(n)}{2}$. -/
theorem choose_add_le_choose_nonEndpointCutoffZ {n f t : ℕ} (hft : f + 2 * t ≤ n)
    (hf : f < n - movedCutoffY n) :
    f.choose 2 + t ≤ (nonEndpointCutoffZ n).choose 2 := by
  set y := movedCutoffY n
  have hyn : y < n := by omega
  rcases le_or_gt y 2 with hy2 | hy3
  · have hnz : n ≤ nonEndpointCutoffZ n := by
      rw [nonEndpointCutoffZ_def]; omega
    exact (choose_two_add_le_choose_two_add_two_mul_local f t).trans
      ((Nat.choose_le_choose 2 hft).trans (Nat.choose_le_choose 2 hnz))
  · have hn5 : 5 ≤ n := by
      by_contra hlt5
      have hy_le : y ≤ 2 := movedCutoffY_le_two_of_le_four (by omega)
      omega
    have hlog_n : (3 / 2 : ℝ) < Real.log (n : ℝ) :=
      lt_of_lt_of_le three_div_two_lt_log_five
        (Real.log_le_log (by norm_num) (by exact_mod_cast hn5))
    have hy_div : (y : ℝ) < 2 * (n : ℝ) / 3 := by
      calc
        (y : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := movedCutoffY_le_div_log (by omega)
        _ < (n : ℝ) / (3 / 2 : ℝ) :=
            div_lt_div_of_pos_left (Nat.cast_pos.mpr (by omega)) (by norm_num) hlog_n
        _ = 2 * (n : ℝ) / 3 := by ring
    have h3y : 3 * y < 2 * n := by
      have hreal : 3 * (y : ℝ) < 2 * (n : ℝ) := by linarith
      exact_mod_cast hreal
    set a : ℕ := n - y
    have hna : n = a + y := by omega
    have hy_le_2a : y + 1 ≤ 2 * a := by omega
    have hf_le_a : f + 1 ≤ a := by omega
    have hz_eq : nonEndpointCutoffZ n = a + 2 := by rw [nonEndpointCutoffZ_def]
    rw [hz_eq]
    suffices h2 : 2 * ((f.choose 2 : ℤ) + (t : ℤ)) ≤ 2 * (((a + 2).choose 2 : ℤ)) by omega
    rw [mul_add, two_mul_choose_two_int, two_mul_choose_two_int]
    have hftZ : (f : ℤ) + 2 * (t : ℤ) ≤ (a : ℤ) + (y : ℤ) := by exact_mod_cast hna ▸ hft
    have hyZ : (y : ℤ) + 1 ≤ 2 * (a : ℤ) := by exact_mod_cast hy_le_2a
    have hfZ : (f : ℤ) + 1 ≤ (a : ℤ) := by exact_mod_cast hf_le_a
    have hf0 : (0 : ℤ) ≤ (f : ℤ) := Nat.cast_nonneg f
    push_cast
    nlinarith [sq_nonneg ((a : ℤ) - ((f : ℤ) + 1))]

/-- Continuous-inverse form of `choose_add_le_choose_nonEndpointCutoffZ`: whenever
$f + 2 t \le n$ and $f < n - y(n)$, $h\left(\binom{f}{2} + t\right) \le z(n)$. -/
theorem invChooseTwo_add_le_nonEndpointCutoffZ {n f t : ℕ} (hft : f + 2 * t ≤ n)
    (hf : f < n - movedCutoffY n) :
    invChooseTwo ((f.choose 2 + t : ℕ) : ℝ) ≤ (nonEndpointCutoffZ n : ℝ) :=
  (invChooseTwo_natCast_le_iff (one_le_nonEndpointCutoffZ n)).mpr
    (choose_add_le_choose_nonEndpointCutoffZ hft hf)

/-- Finite set of non-endpoint admissible tree defect profiles $(f_j, t_j)_{j \in \mathrm{Fin}\,d}$
in which at least one tree edge fixes fewer than $n - y(n)$ vertices. -/
noncomputable def nonEndpointDefects (d n : ℕ) : Finset (Fin d → ℕ × ℕ) :=
  (admissibleTreeDefects d n).filter fun ft ↦ ∃ j : Fin d, (ft j).1 < n - movedCutoffY n

theorem nonEndpointDefects_def (d n : ℕ) :
    nonEndpointDefects d n =
      (admissibleTreeDefects d n).filter fun ft ↦
        ∃ j : Fin d, (ft j).1 < n - movedCutoffY n := by rfl

/-- Membership characterization of `nonEndpointDefects d n`. -/
@[simp, grind =]
theorem mem_nonEndpointDefects_iff {d n : ℕ} {ft : Fin d → ℕ × ℕ} :
    ft ∈ nonEndpointDefects d n ↔
      ft ∈ admissibleTreeDefects d n ∧ ∃ j : Fin d, (ft j).1 < n - movedCutoffY n := by
  rw [nonEndpointDefects_def, Finset.mem_filter]

/-- Equivalent negated-universal filter characterization of `nonEndpointDefects d n`. -/
theorem nonEndpointDefects_eq_filter_not_forall (d n : ℕ) :
    nonEndpointDefects d n =
      (admissibleTreeDefects d n).filter
        (fun ft ↦ ¬ ∀ j : Fin d, n - movedCutoffY n ≤ (ft j).1) := by
  rw [nonEndpointDefects_def]
  ext ft
  simp only [Finset.mem_filter, not_forall, not_le]

/-- Exact decomposition of any sum over `admissibleTreeDefects d n` into `nearEndpointDefects d n`
and `nonEndpointDefects d n`. -/
theorem sum_admissibleTreeDefects_eq_nearEndpoint_add_nonEndpoint {d n : ℕ}
    (g : (Fin d → ℕ × ℕ) → ℝ) :
    ∑ ft ∈ admissibleTreeDefects d n, g ft =
      (∑ ft ∈ nearEndpointDefects d n, g ft) + ∑ ft ∈ nonEndpointDefects d n, g ft := by
  rw [nonEndpointDefects_def, sum_admissibleTreeDefects_eq_nearEndpoint_add_filter]

/-- Finite set of non-endpoint collision-weight profiles $K : \mathrm{Fin}\,d \to \mathbb{N}$
satisfying $N \ge K_1 \ge \cdots \ge K_d \ge 0$, $K_1 > K_0(n)$, and $h(K_d) \le z(n)$. -/
noncomputable def nonEndpointWeightProfiles (d n : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Iic (edgeCount n)).filter fun K ↦
    Antitone K ∧
      (∀ h : 0 < d, smallWeightK0 n < K ⟨0, h⟩) ∧
      (∀ h : 0 < d, K ⟨d - 1, Nat.sub_lt h zero_lt_one⟩ ≤ (nonEndpointCutoffZ n).choose 2)

theorem nonEndpointWeightProfiles_def (d n : ℕ) :
    nonEndpointWeightProfiles d n =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.Iic (edgeCount n)).filter fun K ↦
        Antitone K ∧
          (∀ h : 0 < d, smallWeightK0 n < K ⟨0, h⟩) ∧
          (∀ h : 0 < d,
            K ⟨d - 1, Nat.sub_lt h zero_lt_one⟩ ≤ (nonEndpointCutoffZ n).choose 2) := by rfl

/-- Membership characterization of `nonEndpointWeightProfiles d n` via `invChooseTwo`. -/
@[simp, grind =]
theorem mem_nonEndpointWeightProfiles_iff {d n : ℕ} {K : Fin d → ℕ} :
    K ∈ nonEndpointWeightProfiles d n ↔
      (∀ j : Fin d, K j ≤ edgeCount n) ∧
        Antitone K ∧
        (∀ h : 0 < d, smallWeightK0 n < K ⟨0, h⟩) ∧
        (∀ h : 0 < d,
          invChooseTwo (K ⟨d - 1, Nat.sub_lt h zero_lt_one⟩ : ℝ) ≤ (nonEndpointCutoffZ n : ℝ)) := by
  rw [nonEndpointWeightProfiles_def, Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_Iic, invChooseTwo_natCast_le_iff (one_le_nonEndpointCutoffZ n)]

/-- Binomial-form membership characterization of `nonEndpointWeightProfiles d n`. -/
theorem mem_nonEndpointWeightProfiles_iff_choose {d n : ℕ} {K : Fin d → ℕ} :
    K ∈ nonEndpointWeightProfiles d n ↔
      (∀ j : Fin d, K j ≤ edgeCount n) ∧
        Antitone K ∧
        (∀ h : 0 < d, smallWeightK0 n < K ⟨0, h⟩) ∧
        (∀ h : 0 < d,
          K ⟨d - 1, Nat.sub_lt h zero_lt_one⟩ ≤ (nonEndpointCutoffZ n).choose 2) := by
  rw [nonEndpointWeightProfiles_def, Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_Iic]

/-- Summand $\exp\left(\sum_{j=0}^{d-1} \left(\frac{(j + 1) K_j}{\rho} -
\log \Gamma(h(K_j) + 1)\right)\right)$ of the non-endpoint Gamma majorant. -/
noncomputable def gammaSumTerm {d : ℕ} (ρ : ℝ) (K : Fin d → ℕ) : ℝ :=
  Real.exp (∑ j : Fin d,
    (((j.val + 1 : ℕ) : ℝ) * (K j : ℝ) / ρ -
      Real.log (Real.Gamma (invChooseTwo (K j : ℝ) + 1))))

theorem gammaSumTerm_def {d : ℕ} (ρ : ℝ) (K : Fin d → ℕ) :
    gammaSumTerm ρ K =
      Real.exp (∑ j : Fin d,
        (((j.val + 1 : ℕ) : ℝ) * (K j : ℝ) / ρ -
          Real.log (Real.Gamma (invChooseTwo (K j : ℝ) + 1)))) := by rfl

/-- `gammaSumTerm ρ K` is strictly positive for all `ρ : ℝ` and `K : Fin d → ℕ`. -/
theorem gammaSumTerm_pos {d : ℕ} (ρ : ℝ) (K : Fin d → ℕ) : 0 < gammaSumTerm ρ K :=
  Real.exp_pos _

/-- `gammaSumTerm ρ K` is nonnegative for all `ρ : ℝ` and `K : Fin d → ℕ`. -/
theorem gammaSumTerm_nonneg {d : ℕ} (ρ : ℝ) (K : Fin d → ℕ) : 0 ≤ gammaSumTerm ρ K :=
  (gammaSumTerm_pos ρ K).le

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have ha0 := hf a (Finset.mem_cons_self a s)
    have hale := hfg a (Finset.mem_cons_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    exact mul_le_mul hale (ih hs0 fun i hi ↦ hfg i (Finset.mem_cons_of_mem hi))
      (Finset.prod_nonneg hs0) (ha0.trans hale)

/-- **Non-Endpoint Gamma Reduction**: the sum of `treeDefectTerm ρ ft` over admissible tree
defects having at least one edge with fewer than $n - y(n)$ fixed vertices is bounded above by
$6^d$ times the sum of `gammaSumTerm ρ K` over `nonEndpointWeightProfiles d n`. -/
theorem nonendpoint_treeDefectSum_le_gammaSum (d n : ℕ) (ρ : ℝ) :
    ∑ ft ∈ (admissibleTreeDefects d n).filter
        (fun ft ↦ ¬ ∀ j : Fin d, n - movedCutoffY n ≤ (ft j).1),
      treeDefectTerm ρ ft ≤
    (6 : ℝ) ^ d * ∑ K ∈ nonEndpointWeightProfiles d n, gammaSumTerm ρ K := by
  let S := (admissibleTreeDefects d n).filter
    (fun ft ↦ ¬ ∀ j : Fin d, n - movedCutoffY n ≤ (ft j).1)
  have hmaps :
      Set.MapsTo treeDefectWeight (S : Set (Fin d → ℕ × ℕ))
        (nonEndpointWeightProfiles d n : Set (Fin d → ℕ)) := by
    intro ft hft
    obtain ⟨hadm, hnot⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hft)
    obtain ⟨hle, hanti, hK0⟩ := mem_admissibleTreeDefects_iff.mp hadm
    push Not at hnot
    obtain ⟨j₀, hj₀⟩ := hnot
    rw [Finset.mem_coe, mem_nonEndpointWeightProfiles_iff]
    refine ⟨fun j ↦ treeDefectWeight_le_edgeCount (hle j), hanti, hK0, fun hd ↦ ?_⟩
    have hj₀_le : j₀ ≤ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
      rw [Fin.le_iff_val_le_val]
      exact Nat.le_sub_one_of_lt j₀.isLt
    have hK_le : treeDefectWeight ft ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ ≤
        (nonEndpointCutoffZ n).choose 2 :=
      (hanti hj₀_le).trans (by
        rw [treeDefectWeight_apply]
        exact choose_add_le_choose_nonEndpointCutoffZ (hle j₀) hj₀)
    exact (invChooseTwo_natCast_le_iff (one_le_nonEndpointCutoffZ n)).mpr hK_le
  have hfiber : ∀ K ∈ nonEndpointWeightProfiles d n,
      ∑ ft ∈ S.filter (fun ft ↦ treeDefectWeight ft = K), treeDefectTerm ρ ft ≤
        (6 : ℝ) ^ d * gammaSumTerm ρ K := by
    intro K _
    let Fib := Fintype.piFinset fun j : Fin d ↦ defectWeightFiber n (K j)
    have hsub : S.filter (fun ft ↦ treeDefectWeight ft = K) ⊆ Fib := by
      intro ft hft
      obtain ⟨hS, hK_eq⟩ := Finset.mem_filter.mp hft
      obtain ⟨hle, -, -⟩ := mem_admissibleTreeDefects_iff.mp (Finset.mem_filter.mp hS).1
      rw [Fintype.mem_piFinset]
      intro j
      rw [mem_defectWeightFiber_iff]
      exact ⟨hle j, by simpa only [treeDefectWeight_apply] using congr_fun hK_eq j⟩
    let factor : Fin d → ℕ × ℕ → ℝ := fun j p ↦
      Real.exp (((j.val + 1 : ℕ) : ℝ) * (K j : ℝ) / ρ) *
        (1 / ((p.1.factorial : ℝ) * (2 : ℝ) ^ p.2 * (p.2.factorial : ℝ)))
    have hterm_eq : ∀ ft ∈ S.filter (fun ft ↦ treeDefectWeight ft = K),
        treeDefectTerm ρ ft = ∏ j : Fin d, factor j (ft j) := by
      intro ft hft
      have hK_eq := (Finset.mem_filter.mp hft).2
      rw [treeDefectTerm_def, hK_eq]
      exact Finset.prod_congr rfl fun j _ ↦ by dsimp only [factor]; ring
    have hfactor_nn : ∀ (j : Fin d) (p : ℕ × ℕ), 0 ≤ factor j p := fun j p ↦ by
      dsimp only [factor]
      have hf : (0 : ℝ) < p.1.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have ht : (0 : ℝ) < p.2.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
      positivity
    calc
      ∑ ft ∈ S.filter (fun ft ↦ treeDefectWeight ft = K), treeDefectTerm ρ ft
        = ∑ ft ∈ S.filter (fun ft ↦ treeDefectWeight ft = K), ∏ j : Fin d, factor j (ft j) :=
          Finset.sum_congr rfl hterm_eq
      _ ≤ ∑ ft ∈ Fib, ∏ j : Fin d, factor j (ft j) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun ft _ _ ↦ Finset.prod_nonneg fun j _ ↦ hfactor_nn j (ft j)
      _ = ∏ j : Fin d, ∑ p ∈ defectWeightFiber n (K j), factor j p :=
          (Finset.prod_univ_sum (fun j : Fin d ↦ defectWeightFiber n (K j))
            (fun j p ↦ factor j p)).symm
      _ = ∏ j : Fin d,
            Real.exp (((j.val + 1 : ℕ) : ℝ) * (K j : ℝ) / ρ) * gammaCountingSum n (K j) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          dsimp only [factor]
          rw [← Finset.mul_sum, ← gammaCountingSum_def]
      _ ≤ ∏ j : Fin d,
            Real.exp (((j.val + 1 : ℕ) : ℝ) * (K j : ℝ) / ρ) *
              (6 / Real.Gamma (invChooseTwo (K j : ℝ) + 1)) := by
          refine prod_le_prod_nonneg Finset.univ
            (fun j _ ↦ mul_nonneg (Real.exp_nonneg _) (gammaCountingSum_nonneg n (K j)))
            fun j _ ↦ mul_le_mul_of_nonneg_left (gammaCountingSum_le_six_div_gamma n (K j))
              (Real.exp_nonneg _)
      _ = (6 : ℝ) ^ d * gammaSumTerm ρ K := by
          have hrew : ∀ j : Fin d,
              Real.exp (((j.val + 1 : ℕ) : ℝ) * (K j : ℝ) / ρ) *
                  (6 / Real.Gamma (invChooseTwo (K j : ℝ) + 1)) =
                6 * Real.exp (((j.val + 1 : ℕ) : ℝ) * (K j : ℝ) / ρ -
                  Real.log (Real.Gamma (invChooseTwo (K j : ℝ) + 1))) := fun j ↦ by
            have hg : 0 < Real.Gamma (invChooseTwo (K j : ℝ) + 1) :=
              Real.Gamma_pos_of_pos (by linarith [invChooseTwo_pos (Nat.cast_nonneg (K j))])
            rw [Real.exp_sub, Real.exp_log hg]
            ring
          simp_rw [hrew]
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Real.exp_sum, ← gammaSumTerm_def]
  calc
    ∑ ft ∈ S, treeDefectTerm ρ ft
      = ∑ K ∈ nonEndpointWeightProfiles d n,
          ∑ ft ∈ S.filter (fun ft ↦ treeDefectWeight ft = K), treeDefectTerm ρ ft := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    _ ≤ ∑ K ∈ nonEndpointWeightProfiles d n, (6 : ℝ) ^ d * gammaSumTerm ρ K :=
        Finset.sum_le_sum hfiber
    _ = (6 : ℝ) ^ d * ∑ K ∈ nonEndpointWeightProfiles d n, gammaSumTerm ρ K := by
        rw [← Finset.mul_sum]

/-- `nonEndpointDefects`-indexed form of `nonendpoint_treeDefectSum_le_gammaSum`. -/
theorem nonEndpointDefects_treeDefectSum_le_gammaSum (d n : ℕ) (ρ : ℝ) :
    ∑ ft ∈ nonEndpointDefects d n, treeDefectTerm ρ ft ≤
      (6 : ℝ) ^ d * ∑ K ∈ nonEndpointWeightProfiles d n, gammaSumTerm ρ K := by
  rw [nonEndpointDefects_eq_filter_not_forall]
  exact nonendpoint_treeDefectSum_le_gammaSum d n ρ

/-! ### 4. Non-Vacuity and Non-Tautology Witnesses -/

/-- Non-vacuity witness on the `[Nontrivial]` space `Fin 2 → ℕ` ($m = 3$ layers, $n = 4$ vertices):
the decreasing profile sending `0 ↦ 6` and `1 ↦ 0` belongs to `nonEndpointWeightProfiles 2 4`. -/
theorem exists_mem_nonEndpointWeightProfiles :
    ∃ K : Fin 2 → ℕ, K ∈ nonEndpointWeightProfiles 2 4 := by
  let K : Fin 2 → ℕ := fun j ↦ if j.val = 0 then 6 else 0
  refine ⟨K, ?_⟩
  rw [mem_nonEndpointWeightProfiles_iff]
  refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · dsimp only [K]
    have hN : edgeCount 4 = 6 := by rw [edgeCount_def]; decide
    rw [hN]; split_ifs <;> decide
  · dsimp only [K]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · simp [hi, hj]
    · simp [hi, hj]
    · exact False.elim (hi (Nat.eq_zero_of_le_zero
        ((Fin.le_iff_val_le_val.mp hij).trans (Nat.le_zero.mpr hj))))
    · simp [hi, hj]
  · have hlog4 : Real.log (4 : ℝ) < 2 := by
      have h2 : (2 : ℝ) < Real.exp 1 := by
        simpa [one_add_one_eq_two] using Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      have hpos : 0 < Real.exp 1 := Real.exp_pos 1
      have hsq : (4 : ℝ) < Real.exp 1 * Real.exp 1 := by
        linarith [mul_lt_mul h2 h2.le (by norm_num) hpos.le]
      rw [← Real.exp_add, one_add_one_eq_two] at hsq
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hsq
    have hx0 : smallWeightX0 4 ≤ 2 := by
      rw [smallWeightX0_def]; push_cast; exact Nat.ceil_le.mpr hlog4.le
    have hK0 : smallWeightK0 4 ≤ 1 := by
      rw [smallWeightK0_def]
      exact (Nat.choose_le_choose 2 hx0).trans (by decide)
    have hK0_val : K ⟨0, by decide⟩ = 6 := rfl
    omega
  · have hK1_val : K ⟨2 - 1, by decide⟩ = 0 := rfl
    rw [hK1_val, Nat.cast_zero, invChooseTwo_zero]
    exact_mod_cast one_le_nonEndpointCutoffZ 4

/-- Non-tautology witness on the `[Nontrivial]` space `Fin 2 → ℕ`: the constant zero profile does
not belong to `nonEndpointWeightProfiles 2 4`. -/
theorem exists_notMem_nonEndpointWeightProfiles :
    ∃ K : Fin 2 → ℕ, K ∉ nonEndpointWeightProfiles 2 4 := by
  refine ⟨fun _ ↦ 0, ?_⟩
  rw [mem_nonEndpointWeightProfiles_iff]
  rintro ⟨-, -, hpos, -⟩
  exact Nat.not_lt_zero _ (hpos (by decide))

end NonEndpointReduction

end Papers.arxiv_2606_31376

end
