module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Geller, Michal Misiurewicz, "Sparse
   metric spaces and sparse ends", arXiv:2606.12202, https://arxiv.org/abs/2606.12202. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12202.Defs
public import PaperLib.NumberTheory.BoundedPrimeGaps.MaynardTao
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section 2 Concrete Examples, Primes, Asymptotic Dimension Zero, and Products

This module formalizes the concrete sequence and subshift examples, the prime number results,
the asymptotic dimension zero property of quasi-sparse metric spaces, and the non-quasi-sparsity
of products of sparse spaces from Section 2 of William Geller and Michał Misiurewicz,
*Sparse metric spaces and sparse ends* (`arXiv:2606.12202v1`):

* **Examples 2.1–2.4 (`\label{n^q}`, `sparse.tex:176–248`)**:
  * `seqSpace`, `powerSpace`, `expTwoSpace`.
  * `isSparseAtInfinity_expTwoSpace`, `hasSparsityOrder_expTwoSpace`,
    `example_2_2_limit_lower`, `example_2_2_limit_upper`.
  * Limit calculations `example_2_1_rpow_limit`, `example_2_1_log_ratio_limit`,
    `example_2_3_log_one_add_limit`, `example_2_3_log_log_ratio_limit`,
    `example_2_4_lower_limit`, `example_2_4_upper_limit`.
* **Examples 2.10–2.11 (`\label{2shift}`, `sparse.tex:384–405`)**:
  * `shiftSupport`, `leftShift`, and `example_2_11_isSparseAtInfinity_shiftSupport`.
* **Example 2.14 and Proposition 2.15 (`\label{Pnotqs}`,
  `sparse.tex:425–454`)**:
  * `primeSpace`, `primeNatSpace`.
  * `not_isSparseAtInfinity_primeSpace` (via Zhang's bounded prime gaps).
  * `proposition_2_15_primes_not_quasiSparse` and `primes_nat_not_quasiSparse` (via Maynard's
    bounded prime clusters).
* **Proposition 2.17 (`\label{qs-ad0}`, `sparse.tex:469–481`)**:
  * `IsSparseAtInfinity.hasAsymptoticDimZero`,
    `proposition_2_17_quasiSparse_hasAsymptoticDimZero`, and bridges to
    `CoarseSpace.HasAsymptoticDimLE` and `CoarseSpace.asymptoticDim`.
* **Proposition 2.18 (`\label{prod}`, `sparse.tex:488–503`)**:
  * `proposition_2_18_prod_not_quasiSparse`: if $X$ and $Y$ are sparse at infinity, then
    $X \times Y$ is not quasi-sparse.
-/

public section

namespace Papers.arxiv_2606_12202

open Set Filter Topology

/-! ### General Helpers for Sparsity Function Bounds -/

private theorem bddBelow_sparsityDistSet {X : Type*} [PseudoMetricSpace X] (x₀ : X) (R : ℝ) :
    BddBelow (sparsityDistSet x₀ R) := by
  refine ⟨0, fun d hd ↦ ?_⟩
  rcases mem_sparsityDistSet_iff.mp hd with ⟨x, y, _, _, _, rfl⟩
  exact dist_nonneg

private theorem sparsityFunc_le_of_mem {X : Type*} [PseudoMetricSpace X] {x₀ : X} {R d : ℝ}
    (hd : d ∈ sparsityDistSet x₀ R) :
    sparsityFunc x₀ R ≤ d := by
  rw [sparsityFunc_def]
  exact csInf_le (bddBelow_sparsityDistSet x₀ R) hd

private theorem le_sparsityFunc_of_forall_le {X : Type*} [PseudoMetricSpace X] {x₀ : X} {R c : ℝ}
    (hne : (sparsityDistSet x₀ R).Nonempty)
    (h : ∀ x y : X, x ∉ Metric.ball x₀ R → y ∉ Metric.ball x₀ R → x ≠ y → c ≤ dist x y) :
    c ≤ sparsityFunc x₀ R := by
  rw [sparsityFunc_def]
  refine le_csInf hne fun d hd ↦ ?_
  rcases mem_sparsityDistSet_iff.mp hd with ⟨x, y, hx, hy, hxy, rfl⟩
  exact h x y hx hy hxy

private theorem not_tendsto_atTop_of_forall_le {f : ℝ → ℝ} {M : ℝ} (hM : ∀ R : ℝ, f R ≤ M) :
    ¬Tendsto f atTop atTop := by
  intro ht
  have h1 : ∀ᶠ R in atTop, M + 1 ≤ f R := ht.eventually_ge_atTop (M + 1)
  rcases h1.exists with ⟨R, hR⟩
  linarith [hM R]

/-! ### Concrete Sequence Spaces and Examples 2.1–2.4 -/

/-- The subset $X = \{0\} \cup \{a_n : n = 1, 2, 3, \dots\} \subset \mathbb{R}$ associated to a
sequence $a : \mathbb{N} \to \mathbb{R}$ (`sparse.tex`, line 177). -/
def seqSpace (a : ℕ → ℝ) : Set ℝ :=
  {0} ∪ {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = a n}

theorem seqSpace_def (a : ℕ → ℝ) :
    seqSpace a = {0} ∪ {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = a n} := by
  rfl

@[simp]
theorem mem_seqSpace_iff {a : ℕ → ℝ} {x : ℝ} :
    x ∈ seqSpace a ↔ x = 0 ∨ ∃ n : ℕ, 1 ≤ n ∧ x = a n := by
  rfl

/-- The power subspace $X_q = \{0\} \cup \{n^q : n \ge 1\} \subset \mathbb{R}$ of Example 2.1
(`\label{n^q}`, `sparse.tex`, lines 179–205). -/
def powerSpace (q : ℝ) : Set ℝ :=
  {0} ∪ {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (n : ℝ) ^ q}

theorem powerSpace_def (q : ℝ) :
    powerSpace q = {0} ∪ {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (n : ℝ) ^ q} := by
  rfl

@[simp]
theorem mem_powerSpace_iff {q : ℝ} {x : ℝ} :
    x ∈ powerSpace q ↔ x = 0 ∨ ∃ n : ℕ, 1 ≤ n ∧ x = (n : ℝ) ^ q := by
  rfl

/-- The dyadic exponential subspace $X = \{0\} \cup \{2^{n+1} : n \in \mathbb{N}\} =
\{0\} \cup \{2^n : n \ge 1\} \subset \mathbb{R}$ of Example 2.2
(`\label{2^n}`, `sparse.tex`, lines 207–217). -/
def expTwoSpace : Set ℝ :=
  {0} ∪ range (fun n : ℕ ↦ (2 : ℝ) ^ (n + 1))

theorem expTwoSpace_def :
    expTwoSpace = {0} ∪ range (fun n : ℕ ↦ (2 : ℝ) ^ (n + 1)) := by
  rfl

@[simp]
theorem mem_expTwoSpace_iff {x : ℝ} :
    x ∈ expTwoSpace ↔ x = 0 ∨ ∃ n : ℕ, (2 : ℝ) ^ (n + 1) = x := by
  rfl

/-- Example 2.1 (`\label{n^q}`, `sparse.tex:188–189`):
$\lim_{y \to 0^+} \frac{(1 + y)^q - 1}{y} = q$. -/
theorem example_2_1_rpow_limit (q : ℝ) :
    Tendsto (fun y : ℝ ↦ ((1 + y) ^ q - 1) / y) (𝓝[>] 0) (𝓝 q) := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ q) (1 * q * (1 + 0) ^ (q - 1)) 0 := by
    have h_add : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    exact h_add.rpow_const (Or.inl (by norm_num))
  rw [add_zero, Real.one_rpow, one_mul, mul_one] at h1
  have h2 := h1.tendsto_slope_zero_right
  simpa [div_eq_inv_mul] using h2

/-- Example 2.1 (`\label{n^q}`, `sparse.tex:193`): for $q > 1$,
$\lim_{n \to \infty} \frac{\log(q n^{q-1})}{\log(n^q)} = \frac{q - 1}{q}$. -/
theorem example_2_1_log_ratio_limit {q : ℝ} (hq : 1 < q) :
    Tendsto (fun n : ℕ ↦ Real.log (q * (n : ℝ) ^ (q - 1)) / Real.log ((n : ℝ) ^ q))
      atTop (𝓝 ((q - 1) / q)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq_ne : q ≠ 0 := hq0.ne'
  have h_log_tendsto : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h_inv : Tendsto (fun n : ℕ ↦ Real.log q / (q * Real.log (n : ℝ))) atTop (𝓝 0) := by
    have h_denom : Tendsto (fun n : ℕ ↦ q * Real.log (n : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hq0 h_log_tendsto
    exact tendsto_const_nhds.div_atTop h_denom
  have h_sum :
      Tendsto (fun n : ℕ ↦ Real.log q / (q * Real.log (n : ℝ)) + (q - 1) / q)
        atTop (𝓝 ((q - 1) / q)) := by
    simpa using h_inv.add (tendsto_const_nhds (x := (q - 1) / q))
  refine h_sum.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlogn : Real.log (n : ℝ) ≠ 0 := (Real.log_pos hn1).ne'
  have hpow_pos : 0 < (n : ℝ) ^ (q - 1) := Real.rpow_pos_of_pos hn_pos (q - 1)
  rw [Real.log_mul hq_ne hpow_pos.ne', Real.log_rpow hn_pos, Real.log_rpow hn_pos, add_div,
    mul_div_mul_right _ _ hlogn]

/-- Example 2.2 (`\label{2^n}`, `sparse.tex:210`):
$\lim_{n \to \infty} \frac{\log(2^{n+1} - 2^n)}{\log(2^n)} = 1$. -/
theorem example_2_2_limit_lower :
    Tendsto (fun n : ℕ ↦ Real.log ((2 : ℝ) ^ (n + 1) - (2 : ℝ) ^ n) / Real.log ((2 : ℝ) ^ n))
      atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsub : (2 : ℝ) ^ (n + 1) - (2 : ℝ) ^ n = (2 : ℝ) ^ n := by ring
  rw [hsub, div_self]
  rw [Real.log_pow]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  exact mul_ne_zero hn0 hlog2

/-- Example 2.2 (`\label{2^n}`, `sparse.tex:214`):
$\lim_{n \to \infty} \frac{\log(2^{n+2} - 2^{n+1})}{\log(2^n)} = 1$. -/
theorem example_2_2_limit_upper :
    Tendsto (fun n : ℕ ↦ Real.log ((2 : ℝ) ^ (n + 2) - (2 : ℝ) ^ (n + 1)) / Real.log ((2 : ℝ) ^ n))
      atTop (𝓝 1) := by
  have h_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine h_inv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsub : (2 : ℝ) ^ (n + 2) - (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (n + 1) := by ring
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [hsub, Real.log_pow, Real.log_pow, mul_div_mul_right _ _ hlog2]
  push_cast
  rw [add_div, div_self hn0]

/-- Example 2.3 (`\label{nlogn}`, `sparse.tex:226`):
$\lim_{y \to 0^+} \frac{\log(1 + y)}{y} = 1$. -/
theorem example_2_3_log_one_add_limit :
    Tendsto (fun y : ℝ ↦ Real.log (1 + y) / y) (𝓝[>] 0) (𝓝 1) := by
  have h1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + 0)) 0 := by
    have h_add : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    exact h_add.log (by norm_num)
  rw [add_zero, div_one] at h1
  have h2 := h1.tendsto_slope_zero_right
  simpa [div_eq_inv_mul] using h2

private theorem tendsto_log_div_self_atTop :
    Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
  have h_upper : Tendsto (fun u : ℝ ↦ 2 / Real.exp (Real.log u / 2)) atTop (𝓝 0) := by
    have h_exp : Tendsto (fun u : ℝ ↦ Real.exp (Real.log u / 2)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (Real.tendsto_log_atTop.atTop_div_const two_pos)
    exact tendsto_const_nhds.div_atTop h_exp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with u hu
    exact div_nonneg (Real.log_nonneg hu) (zero_lt_one.trans_le hu).le
  · filter_upwards [eventually_ge_atTop 1] with u hu
    have hu_pos : 0 < u := zero_lt_one.trans_le hu
    have h_exp_half : Real.log u / 2 ≤ Real.exp (Real.log u / 2) := by
      linarith [Real.add_one_le_exp (Real.log u / 2)]
    have h_log_le : Real.log u ≤ 2 * Real.exp (Real.log u / 2) := by linarith
    have h_sq : Real.exp (Real.log u / 2) * Real.exp (Real.log u / 2) = u := by
      rw [← Real.exp_add, add_halves, Real.exp_log hu_pos]
    have hexp_pos : 0 < Real.exp (Real.log u / 2) := Real.exp_pos _
    calc
      Real.log u / u ≤ (2 * Real.exp (Real.log u / 2)) /
          (Real.exp (Real.log u / 2) * Real.exp (Real.log u / 2)) := by
        rw [h_sq]
        exact div_le_div_of_nonneg_right h_log_le hu_pos.le
      _ = 2 / Real.exp (Real.log u / 2) := by
        exact mul_div_mul_right 2 (Real.exp (Real.log u / 2)) hexp_pos.ne'

/-- Example 2.3 (`\label{nlogn}`, `sparse.tex:232`):
$\lim_{n \to \infty} \frac{\log \log(n + 1)}{\log(n \log n)} = 0$. -/
theorem example_2_3_log_log_ratio_limit :
    Tendsto
      (fun n : ℕ ↦ Real.log (Real.log ((n : ℝ) + 1)) / Real.log ((n : ℝ) * Real.log (n : ℝ)))
      atTop (𝓝 0) := by
  have h_u_tendsto : Tendsto (fun n : ℕ ↦ 2 * Real.log (n : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop two_pos (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h_upper :
      Tendsto (fun n : ℕ ↦ 2 * (Real.log (2 * Real.log (n : ℝ)) / (2 * Real.log (n : ℝ))))
        atTop (𝓝 0) := by
    simpa using (tendsto_log_div_self_atTop.comp h_u_tendsto).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp 1) + 3)] with n hn
    have he : Real.exp 1 ≤ (n : ℝ) := by
      calc
        Real.exp 1 ≤ (Nat.ceil (Real.exp 1) : ℝ) := Nat.le_ceil _
        _ ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil (Real.exp 1) ≤ n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := (Real.exp_pos 1).trans_le he
    have hlog_ge_one : 1 ≤ Real.log (n : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) he
    have hlog_np1_ge_one : 1 ≤ Real.log ((n : ℝ) + 1) :=
      hlog_ge_one.trans (Real.log_le_log hn_pos (by linarith))
    have hprod_ge_one : 1 ≤ (n : ℝ) * Real.log (n : ℝ) := by
      have hn_ge_one : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith
    exact div_nonneg (Real.log_nonneg hlog_np1_ge_one) (Real.log_nonneg hprod_ge_one)
  · filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp 1) + 3)] with n hn
    have he : Real.exp 1 ≤ (n : ℝ) := by
      calc
        Real.exp 1 ≤ (Nat.ceil (Real.exp 1) : ℝ) := Nat.le_ceil _
        _ ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil (Real.exp 1) ≤ n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := (Real.exp_pos 1).trans_le he
    have hn_ge_two : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    have hlog_ge_one : 1 ≤ Real.log (n : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) he
    have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog_ge_one
    have h_np1_le_sq : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith
    have h_log_np1_le : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log (n : ℝ) := by
      calc
        Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ 2) :=
          Real.log_le_log (by positivity) h_np1_le_sq
        _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
    have h_log_np1_pos : 0 < Real.log ((n : ℝ) + 1) :=
      Real.log_pos (by linarith)
    have h_num : Real.log (Real.log ((n : ℝ) + 1)) ≤ Real.log (2 * Real.log (n : ℝ)) :=
      Real.log_le_log h_log_np1_pos h_log_np1_le
    have h_num_nonneg : 0 ≤ Real.log (2 * Real.log (n : ℝ)) :=
      Real.log_nonneg (by linarith)
    have h_den : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) * Real.log (n : ℝ)) :=
      Real.log_le_log hn_pos (le_mul_of_one_le_right hn_pos.le hlog_ge_one)
    calc
      Real.log (Real.log ((n : ℝ) + 1)) / Real.log ((n : ℝ) * Real.log (n : ℝ))
          ≤ Real.log (2 * Real.log (n : ℝ)) / Real.log ((n : ℝ) * Real.log (n : ℝ)) :=
        div_le_div_of_nonneg_right h_num (hlog_pos.trans_le h_den).le
      _ ≤ Real.log (2 * Real.log (n : ℝ)) / Real.log (n : ℝ) :=
        div_le_div_of_nonneg_left h_num_nonneg hlog_pos h_den
      _ = 2 * (Real.log (2 * Real.log (n : ℝ)) / (2 * Real.log (n : ℝ))) := by
        ring

/-- Example 2.4 (`sparse.tex:241`): for $b > 1$,
$\lim_{n \to \infty} \frac{b^{n+1}}{b^n} = b$. -/
theorem example_2_4_lower_limit {b : ℝ} (hb : 1 < b) :
    Tendsto (fun n : ℕ ↦ b ^ (n + 1) / b ^ n) atTop (𝓝 b) := by
  have hb0 : b ≠ 0 := (zero_lt_one.trans hb).ne'
  refine tendsto_const_nhds.congr fun n ↦ ?_
  rw [pow_succ', mul_div_cancel_right₀ b (pow_ne_zero n hb0)]

/-- Example 2.4 (`sparse.tex:246`): for $b > 1$,
$\lim_{n \to \infty} \frac{b^{n+2}}{b^n} = b^2$. -/
theorem example_2_4_upper_limit {b : ℝ} (hb : 1 < b) :
    Tendsto (fun n : ℕ ↦ b ^ (n + 2) / b ^ n) atTop (𝓝 (b ^ 2)) := by
  have hb0 : b ≠ 0 := (zero_lt_one.trans hb).ne'
  refine tendsto_const_nhds.congr fun n ↦ ?_
  rw [pow_add b n 2, mul_div_cancel_left₀ (b ^ 2) (pow_ne_zero n hb0)]

/-! ### Complete Proof of Example 2.2 (`expTwoSpace` is Sparse with Sparsity Order $1$) -/

private theorem expTwoSpace_nonneg {x : ℝ} (hx : x ∈ expTwoSpace) : 0 ≤ x := by
  rcases mem_expTwoSpace_iff.mp hx with rfl | ⟨n, rfl⟩
  · exact le_rfl
  · positivity

private theorem expTwoSpace_half_le_sub_of_lt {x y : ℝ} (hx : x ∈ expTwoSpace)
    (hy : y ∈ expTwoSpace) (hxy : x < y) :
    y / 2 ≤ y - x := by
  have hx0 : 0 ≤ x := expTwoSpace_nonneg hx
  rcases mem_expTwoSpace_iff.mp hy with rfl | ⟨k, rfl⟩
  · linarith
  · have h_x_le : x ≤ (2 : ℝ) ^ k := by
      rcases mem_expTwoSpace_iff.mp hx with rfl | ⟨m, rfl⟩
      · positivity
      · have hmk : m + 1 < k + 1 := by
          by_contra h_not
          have h_le : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (m + 1) :=
            pow_le_pow_right₀ one_le_two (not_lt.mp h_not)
          linarith
        exact pow_le_pow_right₀ one_le_two (Nat.le_of_lt_succ hmk)
    have hpow : (2 : ℝ) ^ (k + 1) / 2 = (2 : ℝ) ^ k := by ring
    linarith

private theorem expTwoSpace_max_half_le_dist {x y : expTwoSpace} (hxy : x ≠ y) :
    max (x : ℝ) (y : ℝ) / 2 ≤ dist x y := by
  have hne : (x : ℝ) ≠ (y : ℝ) := Subtype.ext_iff.not.mp hxy
  rcases hne.lt_or_gt with hlt | hgt
  · rw [max_eq_right hlt.le, Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hlt), neg_sub]
    exact expTwoSpace_half_le_sub_of_lt x.2 y.2 hlt
  · rw [max_eq_left hgt.le, Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
    exact expTwoSpace_half_le_sub_of_lt y.2 x.2 hgt

private theorem exists_pow_two_sandwich {M : ℝ} (hM : 1 ≤ M) :
    ∃ n : ℕ, M ≤ (2 : ℝ) ^ (n + 1) ∧ (2 : ℝ) ^ (n + 1) ≤ 2 * M := by
  classical
  have hex : ∃ n : ℕ, M ≤ (2 : ℝ) ^ (n + 1) := by
    refine ⟨Nat.ceil M, ?_⟩
    calc
      M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
      _ ≤ (2 : ℝ) ^ (Nat.ceil M + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := Nat.ceil M)).le.trans
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases eq_or_ne (Nat.find hex) 0 with h0 | hne0
  · rw [h0]
    norm_num
    linarith
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne0
    have hmin : ¬(M ≤ (2 : ℝ) ^ (m + 1)) := by
      refine Nat.find_min hex ?_
      omega
    have hlt : (2 : ℝ) ^ (m + 1) < M := not_le.mp hmin
    rw [hm]
    change (2 : ℝ) ^ (m + 1 + 1) ≤ 2 * M
    have hpow : (2 : ℝ) ^ (m + 1 + 1) = 2 * (2 : ℝ) ^ (m + 1) := by ring
    linarith

private theorem expTwoSpace_sparsityDistSet_nonempty_and_le (x₀ : expTwoSpace) (R : ℝ) :
    (sparsityDistSet x₀ R).Nonempty ∧ sparsityFunc x₀ R ≤ 2 * (max R 1 + (x₀ : ℝ)) := by
  have hx₀ : 0 ≤ (x₀ : ℝ) := expTwoSpace_nonneg x₀.2
  have hM : 1 ≤ max R 1 + (x₀ : ℝ) := by linarith [le_max_right R 1]
  obtain ⟨n, hn_ge, hn_le⟩ := exists_pow_two_sandwich hM
  let u : expTwoSpace := ⟨(2 : ℝ) ^ (n + 1), Or.inr ⟨n, rfl⟩⟩
  let v : expTwoSpace := ⟨(2 : ℝ) ^ (n + 2), Or.inr ⟨n + 1, rfl⟩⟩
  have hu_val : (u : ℝ) = (2 : ℝ) ^ (n + 1) := rfl
  have hv_val : (v : ℝ) = (2 : ℝ) ^ (n + 2) := rfl
  have hu_ge : R + (x₀ : ℝ) ≤ (u : ℝ) := by
    rw [hu_val]
    linarith [le_max_left R 1]
  have huv_lt : (u : ℝ) < (v : ℝ) := by
    rw [hu_val, hv_val]
    exact pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self (n + 1))
  have hu_ball : u ∉ Metric.ball x₀ R := by
    rw [Metric.mem_ball, not_lt, Subtype.dist_eq, Real.dist_eq]
    have hsub : 0 ≤ (u : ℝ) - (x₀ : ℝ) := by linarith [le_max_right R 1]
    rw [abs_of_nonneg hsub]
    linarith
  have hv_ball : v ∉ Metric.ball x₀ R := by
    rw [Metric.mem_ball, not_lt, Subtype.dist_eq, Real.dist_eq]
    have hsub : 0 ≤ (v : ℝ) - (x₀ : ℝ) := by linarith [le_max_right R 1]
    rw [abs_of_nonneg hsub]
    linarith
  have huv_ne : u ≠ v := fun h ↦ huv_lt.ne (congrArg Subtype.val h)
  have hdist : dist u v = (2 : ℝ) ^ (n + 1) := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr huv_lt), neg_sub, hu_val, hv_val]
    ring
  have hmem : dist u v ∈ sparsityDistSet x₀ R :=
    mem_sparsityDistSet_iff.mpr ⟨u, v, hu_ball, hv_ball, huv_ne, rfl⟩
  refine ⟨⟨dist u v, hmem⟩, (sparsityFunc_le_of_mem hmem).trans ?_⟩
  rw [hdist]
  exact hn_le

private theorem expTwoSpace_le_sparsityFunc (x₀ : expTwoSpace) (R : ℝ) :
    (R - (x₀ : ℝ)) / 2 ≤ sparsityFunc x₀ R := by
  refine le_sparsityFunc_of_forall_le (expTwoSpace_sparsityDistSet_nonempty_and_le x₀ R).1 ?_
  intro x y hx hy hxy
  have hx_ge : R - (x₀ : ℝ) ≤ (x : ℝ) := by
    rw [Metric.mem_ball, not_lt, Subtype.dist_eq, Real.dist_eq] at hx
    have hx0 : 0 ≤ (x : ℝ) := expTwoSpace_nonneg x.2
    have hx₀0 : 0 ≤ (x₀ : ℝ) := expTwoSpace_nonneg x₀.2
    rcases le_total (x : ℝ) (x₀ : ℝ) with hle | hge
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hx
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hx
      linarith
  calc
    (R - (x₀ : ℝ)) / 2 ≤ (x : ℝ) / 2 := by linarith
    _ ≤ max (x : ℝ) (y : ℝ) / 2 := div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)
    _ ≤ dist x y := expTwoSpace_max_half_le_dist hxy

/-- The dyadic exponential space $X = \{0\} \cup \{2^{n+1} : n \in \mathbb{N}\}$ of Example 2.2
(`\label{2^n}`, `sparse.tex:207–217`) is sparse at infinity relative to every base point. -/
theorem isSparseAtInfinityAt_expTwoSpace (x₀ : expTwoSpace) :
    IsSparseAtInfinityAt x₀ := by
  rw [isSparseAtInfinityAt_iff]
  refine ⟨fun R ↦ (expTwoSpace_sparsityDistSet_nonempty_and_le x₀ R).1, ?_⟩
  have h_lower : Tendsto (fun R : ℝ ↦ (R - (x₀ : ℝ)) / 2) atTop atTop :=
    (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const two_pos
  exact tendsto_atTop_mono (expTwoSpace_le_sparsityFunc x₀) h_lower

/-- The dyadic exponential space $X = \{0\} \cup \{2^{n+1} : n \in \mathbb{N}\}$ of Example 2.2
(`\label{2^n}`, `sparse.tex:207–217`) is sparse at infinity. -/
theorem isSparseAtInfinity_expTwoSpace :
    IsSparseAtInfinity expTwoSpace := by
  rw [isSparseAtInfinity_iff]
  exact ⟨⟨0, Or.inl rfl⟩, isSparseAtInfinityAt_expTwoSpace ⟨0, Or.inl rfl⟩⟩

private theorem tendsto_log_linear_ratio_one (a b : ℝ) (ha : 0 < a) :
    Tendsto (fun R : ℝ ↦ Real.log (a * R + b) / Real.log R) atTop (𝓝 1) := by
  have h_num_diff :
      Tendsto (fun R : ℝ ↦ Real.log (a + b / R) / Real.log R) atTop (𝓝 0) := by
    have h_inner : Tendsto (fun R : ℝ ↦ a + b / R) atTop (𝓝 a) := by
      simpa using (tendsto_const_nhds (x := a)).add (tendsto_const_nhds.div_atTop tendsto_id)
    have h_log_inner : Tendsto (fun R : ℝ ↦ Real.log (a + b / R)) atTop (𝓝 (Real.log a)) :=
      (Real.continuousAt_log ha.ne').tendsto.comp h_inner
    exact h_log_inner.div_atTop Real.tendsto_log_atTop
  have h_main :
      Tendsto (fun R : ℝ ↦ (1 : ℝ) + Real.log (a + b / R) / Real.log R) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h_num_diff
  refine h_main.congr' ?_
  filter_upwards [eventually_ge_atTop (max (2 * |b| / a) 2)] with R hR
  have hR2 : (2 : ℝ) ≤ R := (le_max_right _ _).trans hR
  have hR_pos : 0 < R := by linarith
  have hlogR : Real.log R ≠ 0 := (Real.log_pos (by linarith)).ne'
  have habR_pos : 0 < a + b / R := by
    have h1 : 2 * |b| / a ≤ R := (le_max_left _ _).trans hR
    have h2 : 2 * |b| ≤ R * a := (div_le_iff₀ ha).mp h1
    have h3 : -|b| ≤ b := neg_abs_le b
    have h4 : |b| / R ≤ a / 2 := by
      rw [div_le_iff₀ hR_pos]
      linarith
    have h5 : -(a / 2) ≤ b / R := by
      calc
        -(a / 2) ≤ -(|b| / R) := neg_le_neg h4
        _ = -|b| / R := (neg_div R |b|).symm
        _ ≤ b / R := div_le_div_of_nonneg_right h3 hR_pos.le
    linarith
  have h_eq1 : a * R + b = R * (a + b / R) := by
    rw [mul_add, mul_comm R a, mul_div_cancel₀ b hR_pos.ne']
  rw [h_eq1, Real.log_mul hR_pos.ne' habR_pos.ne', add_div, div_self hlogR]

/-- Example 2.2 (`\label{2^n}`, `sparse.tex:207–217`): the dyadic exponential space
`expTwoSpace` has sparsity order $1$ at infinity. -/
theorem hasSparsityOrder_expTwoSpace :
    HasSparsityOrder expTwoSpace 1 := by
  rw [hasSparsityOrder_iff]
  refine ⟨isSparseAtInfinity_expTwoSpace, fun x₀ ↦ ?_⟩
  rw [hasSparsityOrderAt_iff]
  have h_low :
      Tendsto (fun R : ℝ ↦ Real.log ((1 / 2 : ℝ) * R + -(x₀ : ℝ) / 2) / Real.log R)
        atTop (𝓝 1) :=
    tendsto_log_linear_ratio_one (1 / 2) (-(x₀ : ℝ) / 2) (by norm_num)
  have h_high :
      Tendsto (fun R : ℝ ↦ Real.log (2 * R + 2 * (x₀ : ℝ)) / Real.log R)
        atTop (𝓝 1) :=
    tendsto_log_linear_ratio_one 2 (2 * (x₀ : ℝ)) two_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low h_high ?_ ?_
  · filter_upwards [eventually_ge_atTop (max ((x₀ : ℝ) + 4) 2)] with R hR
    have hR2 : 2 ≤ R := (le_max_right _ _).trans hR
    have hRx : (x₀ : ℝ) + 4 ≤ R := (le_max_left _ _).trans hR
    have hlogR_pos : 0 < Real.log R := Real.log_pos (by linarith)
    have h_s_ge : (R - (x₀ : ℝ)) / 2 ≤ sparsityFunc x₀ R := expTwoSpace_le_sparsityFunc x₀ R
    have h_pos : 0 < (R - (x₀ : ℝ)) / 2 := by linarith
    rw [sparsityRatio_def]
    have h_eq : (1 / 2 : ℝ) * R + -(x₀ : ℝ) / 2 = (R - (x₀ : ℝ)) / 2 := by ring
    rw [h_eq]
    exact div_le_div_of_nonneg_right (Real.log_le_log h_pos h_s_ge) hlogR_pos.le
  · filter_upwards [eventually_ge_atTop (max ((x₀ : ℝ) + 4) 2)] with R hR
    have hR2 : 2 ≤ R := (le_max_right _ _).trans hR
    have hRx : (x₀ : ℝ) + 4 ≤ R := (le_max_left _ _).trans hR
    have hlogR_pos : 0 < Real.log R := Real.log_pos (by linarith)
    have h_s_ge : (R - (x₀ : ℝ)) / 2 ≤ sparsityFunc x₀ R := expTwoSpace_le_sparsityFunc x₀ R
    have h_s_pos : 0 < sparsityFunc x₀ R := by linarith
    have h_s_le : sparsityFunc x₀ R ≤ 2 * R + 2 * (x₀ : ℝ) := by
      have h1 := (expTwoSpace_sparsityDistSet_nonempty_and_le x₀ R).2
      rw [max_eq_left (by linarith : (1 : ℝ) ≤ R)] at h1
      linarith
    rw [sparsityRatio_def]
    exact div_le_div_of_nonneg_right (Real.log_le_log h_s_pos h_s_le) hlogR_pos.le

/-! ### Subshift Support and Examples 2.10–2.11 -/

/-- The subset of $\mathbb{N}$ determined by the locations of the $1$'s (`true`) in a one-sided
binary sequence $x \in \{0, 1\}^{\mathbb{N}}$ (`sparse.tex`, Example 2.10, lines 384–390). -/
def shiftSupport (x : ℕ → Bool) : Set ℕ :=
  {n : ℕ | x n = true}

theorem shiftSupport_def (x : ℕ → Bool) :
    shiftSupport x = {n : ℕ | x n = true} := by
  rfl

@[simp]
theorem mem_shiftSupport_iff {x : ℕ → Bool} {n : ℕ} :
    n ∈ shiftSupport x ↔ x n = true := by
  rfl

/-- The one-sided left shift $\sigma : \{0, 1\}^{\mathbb{N}} \to \{0, 1\}^{\mathbb{N}}$ defined by
$\sigma(x)_n = x_{n+1}$ (`sparse.tex`, Example 2.10, lines 390–394). -/
def leftShift (x : ℕ → Bool) (n : ℕ) : Bool :=
  x (n + 1)

theorem leftShift_def (x : ℕ → Bool) :
    leftShift x = fun n ↦ x (n + 1) := by
  rfl

@[simp]
theorem leftShift_apply (x : ℕ → Bool) (n : ℕ) :
    leftShift x n = x (n + 1) := by
  rfl

theorem mem_shiftSupport_leftShift_iff {x : ℕ → Bool} {n : ℕ} :
    n ∈ shiftSupport (leftShift x) ↔ n + 1 ∈ shiftSupport x := by
  rfl

/-- Example 2.11 (`\label{sparseshift}`, `sparse.tex:400–405`): if $x \in \{0, 1\}^{\mathbb{N}}$
has infinitely many $1$'s enumerated by a strictly increasing sequence `pos : ℕ → ℕ` whose
consecutive gaps `pos (k + 1) - pos k` are strictly increasing, then `shiftSupport x` is sparse
at infinity. -/
theorem example_2_11_isSparseAtInfinity_shiftSupport {x : ℕ → Bool} {pos : ℕ → ℕ}
    (hsupp : shiftSupport x = range pos) (hmono : StrictMono pos)
    (hgap : StrictMono fun k : ℕ ↦ pos (k + 1) - pos k) :
    IsSparseAtInfinity (shiftSupport x) := by
  have h0_mem : pos 0 ∈ shiftSupport x := by
    rw [hsupp]
    exact mem_range_self 0
  let x₀ : shiftSupport x := ⟨pos 0, h0_mem⟩
  rw [isSparseAtInfinity_iff]
  refine ⟨x₀, ?_⟩
  rw [isSparseAtInfinityAt_iff]
  have h_gap_ge : ∀ k : ℕ, k + 1 ≤ pos (k + 1) - pos k := by
    intro k
    induction k with
    | zero =>
      have h0 : pos 0 < pos (0 + 1) := hmono Nat.zero_lt_one
      omega
    | succ k ih =>
      have hk : pos (k + 1) - pos k < pos (k + 1 + 1) - pos (k + 1) :=
        hgap (Nat.lt_succ_self k)
      omega
  have h_sub_ge : ∀ {a b : ℕ}, a < b → a + 1 ≤ pos b - pos a := by
    intro a b hab
    have h1 : pos (a + 1) ≤ pos b := hmono.monotone hab
    have h2 : pos a ≤ pos (a + 1) := (hmono (Nat.lt_succ_self a)).le
    have h3 : a + 1 ≤ pos (a + 1) - pos a := h_gap_ge a
    omega
  have h_nonempty : ∀ R : ℝ, (sparsityDistSet x₀ R).Nonempty := by
    intro R
    let K : ℕ := Nat.ceil (max R 0) + pos 0 + 1
    have hK_mem : pos K ∈ shiftSupport x := hsupp ▸ mem_range_self K
    have hK1_mem : pos (K + 1) ∈ shiftSupport x := hsupp ▸ mem_range_self (K + 1)
    let u : shiftSupport x := ⟨pos K, hK_mem⟩
    let v : shiftSupport x := ⟨pos (K + 1), hK1_mem⟩
    have hposK : K ≤ pos K := hmono.id_le K
    have hposK1 : K + 1 ≤ pos (K + 1) := hmono.id_le (K + 1)
    have hR_le : R + (pos 0 : ℝ) ≤ (K : ℝ) := by
      have h1 : max R 0 ≤ (Nat.ceil (max R 0) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (max R 0) : ℝ) + (pos 0 : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (max R 0) + pos 0 ≤ K)
      linarith [le_max_left R 0]
    have hu_ball : u ∉ Metric.ball x₀ R := by
      rw [Metric.mem_ball, not_lt, Subtype.dist_eq, Nat.dist_eq]
      have hK_real : (K : ℝ) ≤ (pos K : ℝ) := by exact_mod_cast hposK
      have h0_le : (pos 0 : ℝ) ≤ (pos K : ℝ) := by
        exact_mod_cast hmono.monotone (Nat.zero_le K)
      change R ≤ |(pos K : ℝ) - (pos 0 : ℝ)|
      rw [abs_of_nonneg (sub_nonneg.mpr h0_le)]
      linarith
    have hv_ball : v ∉ Metric.ball x₀ R := by
      rw [Metric.mem_ball, not_lt, Subtype.dist_eq, Nat.dist_eq]
      have hK1_real : (K : ℝ) ≤ (pos (K + 1) : ℝ) := by
        exact_mod_cast (Nat.le_succ K).trans hposK1
      have h0_le : (pos 0 : ℝ) ≤ (pos (K + 1) : ℝ) := by
        exact_mod_cast hmono.monotone (Nat.zero_le (K + 1))
      change R ≤ |(pos (K + 1) : ℝ) - (pos 0 : ℝ)|
      rw [abs_of_nonneg (sub_nonneg.mpr h0_le)]
      linarith
    have huv : u ≠ v := by
      intro h
      have : pos K = pos (K + 1) := congrArg Subtype.val h
      exact (hmono (Nat.lt_succ_self K)).ne this
    exact ⟨dist u v, mem_sparsityDistSet_iff.mpr ⟨u, v, hu_ball, hv_ball, huv, rfl⟩⟩
  refine ⟨h_nonempty, ?_⟩
  rw [Filter.tendsto_atTop_atTop]
  intro b
  let K : ℕ := Nat.ceil (max b 0) + 1
  refine ⟨(pos K : ℝ) + 1, fun R hR ↦ ?_⟩
  have hb_le : b ≤ (K : ℝ) := by
    calc
      b ≤ max b 0 := le_max_left b 0
      _ ≤ (Nat.ceil (max b 0) : ℝ) := Nat.le_ceil _
      _ ≤ (K : ℝ) := by exact_mod_cast (Nat.le_succ _)
  refine hb_le.trans (le_sparsityFunc_of_forall_le (h_nonempty R) ?_)
  intro u v hu hv huv
  obtain ⟨a, ha⟩ : ∃ a : ℕ, pos a = u.1 := by
    have : u.1 ∈ range pos := hsupp ▸ u.2
    exact mem_range.mp this
  obtain ⟨c, hc⟩ : ∃ c : ℕ, pos c = v.1 := by
    have : v.1 ∈ range pos := hsupp ▸ v.2
    exact mem_range.mp this
  have hac_ne : a ≠ c := by
    intro h
    apply huv
    ext
    rw [← ha, ← hc, h]
  have ha_gt : K < a := by
    rw [Metric.mem_ball, not_lt, Subtype.dist_eq, Nat.dist_eq, ← ha] at hu
    have h0 : (pos 0 : ℝ) ≤ (pos a : ℝ) := by
      exact_mod_cast hmono.monotone (Nat.zero_le a)
    have h0_nonneg : (0 : ℝ) ≤ (pos 0 : ℝ) := Nat.cast_nonneg _
    have h_abs : |(pos a : ℝ) - (x₀.1 : ℝ)| = (pos a : ℝ) - (pos 0 : ℝ) :=
      abs_of_nonneg (sub_nonneg.mpr h0)
    rw [h_abs] at hu
    have h1 : (pos K : ℝ) < (pos a : ℝ) := by linarith
    have h2 : pos K < pos a := by exact_mod_cast h1
    exact hmono.lt_iff_lt.mp h2
  have hc_gt : K < c := by
    rw [Metric.mem_ball, not_lt, Subtype.dist_eq, Nat.dist_eq, ← hc] at hv
    have h0 : (pos 0 : ℝ) ≤ (pos c : ℝ) := by
      exact_mod_cast hmono.monotone (Nat.zero_le c)
    have h0_nonneg : (0 : ℝ) ≤ (pos 0 : ℝ) := Nat.cast_nonneg _
    have h_abs : |(pos c : ℝ) - (x₀.1 : ℝ)| = (pos c : ℝ) - (pos 0 : ℝ) :=
      abs_of_nonneg (sub_nonneg.mpr h0)
    rw [h_abs] at hv
    have h1 : (pos K : ℝ) < (pos c : ℝ) := by linarith
    have h2 : pos K < pos c := by exact_mod_cast h1
    exact hmono.lt_iff_lt.mp h2
  rw [Subtype.dist_eq, Nat.dist_eq, ← ha, ← hc]
  rcases hac_ne.lt_or_gt with hlt | hgt
  · have h_le : (pos a : ℝ) ≤ (pos c : ℝ) := by exact_mod_cast (hmono hlt).le
    rw [abs_of_nonpos (sub_nonpos.mpr h_le), neg_sub]
    have h_diff : pos a + K ≤ pos c := by
      have := h_sub_ge hlt
      have := (hmono hlt).le
      omega
    have h_real : (pos a : ℝ) + (K : ℝ) ≤ (pos c : ℝ) := by exact_mod_cast h_diff
    linarith
  · have h_le : (pos c : ℝ) ≤ (pos a : ℝ) := by exact_mod_cast (hmono hgt).le
    rw [abs_of_nonneg (sub_nonneg.mpr h_le)]
    have h_diff : pos c + K ≤ pos a := by
      have := h_sub_ge hgt
      have := (hmono hgt).le
      omega
    have h_real : (pos c : ℝ) + (K : ℝ) ≤ (pos a : ℝ) := by exact_mod_cast h_diff
    linarith

/-! ### Example 2.14 and Proposition 2.15 -/

/-- The metric subspace $P \subset \mathbb{R}$ of prime numbers (`sparse.tex`, Example 2.14 and
Proposition 2.15, lines 425–454). -/
def primeSpace : Set ℝ :=
  {x : ℝ | ∃ p : ℕ, p.Prime ∧ x = (p : ℝ)}

theorem primeSpace_def :
    primeSpace = {x : ℝ | ∃ p : ℕ, p.Prime ∧ x = (p : ℝ)} := by
  rfl

@[simp]
theorem mem_primeSpace_iff {x : ℝ} :
    x ∈ primeSpace ↔ ∃ p : ℕ, p.Prime ∧ x = (p : ℝ) := by
  rfl

/-- The metric subspace $P \subset \mathbb{N}$ of prime numbers (`sparse.tex`, lines 425–454). -/
def primeNatSpace : Set ℕ :=
  {p : ℕ | p.Prime}

theorem primeNatSpace_def :
    primeNatSpace = {p : ℕ | p.Prime} := by
  rfl

@[simp]
theorem mem_primeNatSpace_iff {p : ℕ} :
    p ∈ primeNatSpace ↔ p.Prime := by
  rfl

/-- Example 2.14 (`\label{primes}`, `sparse.tex:425–427`): by Zhang's bounded prime gaps theorem
(`Nat.exists_bounded_prime_gap`), the set of prime numbers `primeSpace` is not sparse at
infinity. -/
theorem not_isSparseAtInfinity_primeSpace :
    ¬IsSparseAtInfinity primeSpace := by
  rw [isSparseAtInfinity_iff]
  rintro ⟨x₀, hx₀⟩
  rw [isSparseAtInfinityAt_iff] at hx₀
  rcases hx₀ with ⟨_, htend⟩
  obtain ⟨B, _, hgap⟩ := Nat.exists_bounded_prime_gap
  refine not_tendsto_atTop_of_forall_le (M := (B : ℝ)) (fun R ↦ ?_) htend
  let N : ℕ := Nat.ceil (|(x₀ : ℝ)| + max R 0) + 1
  obtain ⟨p, q, hNp, hpq, hqB, hp, hq⟩ := hgap N
  let u : primeSpace := ⟨(p : ℝ), p, hp, rfl⟩
  let v : primeSpace := ⟨(q : ℝ), q, hq, rfl⟩
  have hN_ge : |(x₀ : ℝ)| + max R 0 ≤ (N : ℝ) := by
    calc
      |(x₀ : ℝ)| + max R 0 ≤ (Nat.ceil (|(x₀ : ℝ)| + max R 0) : ℝ) := Nat.le_ceil _
      _ ≤ (N : ℝ) := by exact_mod_cast (Nat.le_succ _)
  have hp_ge : |(x₀ : ℝ)| + max R 0 ≤ (p : ℝ) :=
    hN_ge.trans (by exact_mod_cast hNp)
  have hq_ge : |(x₀ : ℝ)| + max R 0 ≤ (q : ℝ) :=
    hp_ge.trans (by exact_mod_cast hpq.le)
  have hx₀_le : (x₀ : ℝ) ≤ |(x₀ : ℝ)| := le_abs_self _
  have hu_ball : u ∉ Metric.ball x₀ R := by
    rw [Metric.mem_ball, not_lt, Subtype.dist_eq, Real.dist_eq]
    have hu_val : (u : ℝ) = (p : ℝ) := rfl
    rw [hu_val]
    have hsub : 0 ≤ (p : ℝ) - (x₀ : ℝ) := by linarith [le_max_right R 0]
    rw [abs_of_nonneg hsub]
    linarith [le_max_left R 0]
  have hv_ball : v ∉ Metric.ball x₀ R := by
    rw [Metric.mem_ball, not_lt, Subtype.dist_eq, Real.dist_eq]
    have hv_val : (v : ℝ) = (q : ℝ) := rfl
    rw [hv_val]
    have hsub : 0 ≤ (q : ℝ) - (x₀ : ℝ) := by linarith [le_max_right R 0]
    rw [abs_of_nonneg hsub]
    linarith [le_max_left R 0]
  have huv : u ≠ v := by
    intro h
    have : (p : ℝ) = (q : ℝ) := congrArg Subtype.val h
    exact hpq.ne (Nat.cast_injective this)
  have hmem : dist u v ∈ sparsityDistSet x₀ R :=
    mem_sparsityDistSet_iff.mpr ⟨u, v, hu_ball, hv_ball, huv, rfl⟩
  refine (sparsityFunc_le_of_mem hmem).trans ?_
  rw [Subtype.dist_eq, Real.dist_eq]
  have hpq_real : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
  change |(p : ℝ) - (q : ℝ)| ≤ (B : ℝ)
  rw [abs_of_neg (sub_neg.mpr hpq_real), neg_sub]
  have hqB_real : (q : ℝ) ≤ (p : ℝ) + (B : ℝ) := by exact_mod_cast hqB
  linarith

/-- Proposition 2.15 (`\label{Pnotqs}`, `sparse.tex:434–454`): the space of prime numbers
`primeSpace` is not quasi-sparse (proved via Maynard's theorem
`Nat.exists_bounded_prime_cluster`). -/
theorem proposition_2_15_primes_not_quasiSparse :
    ¬IsQuasiSparse primeSpace := by
  rw [isQuasiSparse_iff]
  rintro ⟨S, hS⟩
  rw [isSparseSkeleton_iff, isSparseAtInfinity_iff] at hS
  rcases hS with ⟨⟨s₀, hs₀⟩, A, hA0, hAdense⟩
  rw [isSparseAtInfinityAt_iff] at hs₀
  rcases hs₀ with ⟨_, hStend⟩
  let m : ℕ := Nat.floor (2 * A) + 2
  have hm1 : 1 ≤ m := by omega
  have hm_gt : 2 * A < (m : ℝ) - 1 := by
    have hlt : 2 * A < (Nat.floor (2 * A) : ℝ) + 1 := Nat.lt_floor_add_one (2 * A)
    have hm_cast : (m : ℝ) = (Nat.floor (2 * A) : ℝ) + 2 := by
      change ((Nat.floor (2 * A) + 2 : ℕ) : ℝ) = (Nat.floor (2 * A) : ℝ) + 2
      push_cast
      rfl
    linarith
  obtain ⟨B, _, hcluster⟩ := Nat.exists_bounded_prime_cluster hm1
  refine not_tendsto_atTop_of_forall_le (M := (B : ℝ) + 2 * A) (fun R ↦ ?_) hStend
  let N : ℕ := Nat.ceil (|(s₀.1 : ℝ)| + max R 0 + A) + 1
  obtain ⟨n, hNn, hcard⟩ := hcluster N
  let F : Finset ℕ := (Finset.Icc n (n + B)).filter Nat.Prime
  have hF_card : m ≤ F.card := hcard
  have hF_ne : F.Nonempty := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by omega : 0 < m) hF_card)
  let p₁ : ℕ := F.min' hF_ne
  let p₂ : ℕ := F.max' hF_ne
  have hp₁_mem : p₁ ∈ F := Finset.min'_mem F hF_ne
  have hp₂_mem : p₂ ∈ F := Finset.max'_mem F hF_ne
  have hp₁_prime : p₁.Prime := (Finset.mem_filter.mp hp₁_mem).2
  have hp₂_prime : p₂.Prime := (Finset.mem_filter.mp hp₂_mem).2
  have hp₁_Icc : n ≤ p₁ ∧ p₁ ≤ n + B := Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁_mem).1
  have hp₂_Icc : n ≤ p₂ ∧ p₂ ≤ n + B := Finset.mem_Icc.mp (Finset.mem_filter.mp hp₂_mem).1
  have hF_sub : F ⊆ Finset.Icc p₁ p₂ := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le F x hx, Finset.le_max' F x hx⟩
  have h_card_le : m ≤ p₂ + 1 - p₁ := by
    have h1 : F.card ≤ (Finset.Icc p₁ p₂).card := Finset.card_le_card hF_sub
    rw [Nat.card_Icc] at h1
    exact hF_card.trans h1
  have hp₁_le_p₂ : p₁ ≤ p₂ := Finset.min'_le F p₂ hp₂_mem
  have h_diff_lower : (m : ℝ) - 1 ≤ (p₂ : ℝ) - (p₁ : ℝ) := by
    have h_nat : p₁ + m ≤ p₂ + 1 := by omega
    have h_real : (p₁ : ℝ) + (m : ℝ) ≤ (p₂ : ℝ) + 1 := by exact_mod_cast h_nat
    linarith
  have h_diff_upper : (p₂ : ℝ) - (p₁ : ℝ) ≤ (B : ℝ) := by
    have h_nat : p₂ ≤ p₁ + B := by omega
    have h_real : (p₂ : ℝ) ≤ (p₁ : ℝ) + (B : ℝ) := by exact_mod_cast h_nat
    linarith
  let x₁ : primeSpace := ⟨(p₁ : ℝ), p₁, hp₁_prime, rfl⟩
  let x₂ : primeSpace := ⟨(p₂ : ℝ), p₂, hp₂_prime, rfl⟩
  obtain ⟨s₁, hs₁S, hs₁A⟩ := hAdense x₁
  obtain ⟨s₂, hs₂S, hs₂A⟩ := hAdense x₂
  let u₁ : S := ⟨s₁, hs₁S⟩
  let u₂ : S := ⟨s₂, hs₂S⟩
  have hdist_x : dist x₁ x₂ = (p₂ : ℝ) - (p₁ : ℝ) := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have hle : (p₁ : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hp₁_le_p₂
    change |(p₁ : ℝ) - (p₂ : ℝ)| = (p₂ : ℝ) - (p₁ : ℝ)
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  have hu_ne : u₁ ≠ u₂ := by
    intro h
    have hs_eq : s₁ = s₂ := congrArg Subtype.val h
    have htri : dist x₁ x₂ ≤ dist x₁ s₁ + dist x₂ s₂ := by
      rw [← hs_eq]
      exact dist_triangle_right x₁ x₂ s₁
    linarith
  have hN_ge : |(s₀.1 : ℝ)| + max R 0 + A ≤ (n : ℝ) := by
    calc
      |(s₀.1 : ℝ)| + max R 0 + A ≤ (Nat.ceil (|(s₀.1 : ℝ)| + max R 0 + A) : ℝ) := Nat.le_ceil _
      _ ≤ (N : ℝ) := by exact_mod_cast (Nat.le_succ _)
      _ ≤ (n : ℝ) := by exact_mod_cast hNn
  have hs₀_le : (s₀.1 : ℝ) ≤ |(s₀.1 : ℝ)| := le_abs_self _
  have hx₁_s₀ : R + A ≤ dist x₁ s₀.1 := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have hp₁_n : (n : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp₁_Icc.1
    change R + A ≤ |(p₁ : ℝ) - (s₀.1 : ℝ)|
    have hsub : 0 ≤ (p₁ : ℝ) - (s₀.1 : ℝ) := by linarith [le_max_right R 0]
    rw [abs_of_nonneg hsub]
    linarith [le_max_left R 0]
  have hx₂_s₀ : R + A ≤ dist x₂ s₀.1 := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have hp₂_n : (n : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hp₂_Icc.1
    change R + A ≤ |(p₂ : ℝ) - (s₀.1 : ℝ)|
    have hsub : 0 ≤ (p₂ : ℝ) - (s₀.1 : ℝ) := by linarith [le_max_right R 0]
    rw [abs_of_nonneg hsub]
    linarith [le_max_left R 0]
  have hu₁_ball : u₁ ∉ Metric.ball s₀ R := by
    rw [Metric.mem_ball, not_lt, Subtype.dist_eq]
    have htri : dist x₁ s₀.1 ≤ dist x₁ s₁ + dist s₁ s₀.1 := dist_triangle x₁ s₁ s₀.1
    linarith
  have hu₂_ball : u₂ ∉ Metric.ball s₀ R := by
    rw [Metric.mem_ball, not_lt, Subtype.dist_eq]
    have htri : dist x₂ s₀.1 ≤ dist x₂ s₂ + dist s₂ s₀.1 := dist_triangle x₂ s₂ s₀.1
    linarith
  have hmem : dist u₁ u₂ ∈ sparsityDistSet s₀ R :=
    mem_sparsityDistSet_iff.mpr ⟨u₁, u₂, hu₁_ball, hu₂_ball, hu_ne, rfl⟩
  refine (sparsityFunc_le_of_mem hmem).trans ?_
  rw [Subtype.dist_eq]
  have htri : dist s₁ s₂ ≤ dist s₁ x₁ + dist x₁ x₂ + dist x₂ s₂ :=
    dist_triangle4 s₁ x₁ x₂ s₂
  rw [dist_comm s₁ x₁] at htri
  linarith

private theorem isSparseAtInfinity_of_bijective_isometry {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y}
    (hbij : Function.Bijective f) (hisom : ∀ x y : X, dist (f x) (f y) = dist x y)
    (hX : IsSparseAtInfinity X) :
    IsSparseAtInfinity Y := by
  rw [isSparseAtInfinity_iff] at hX ⊢
  rcases hX with ⟨x₀, hx₀⟩
  rw [isSparseAtInfinityAt_iff] at hx₀
  refine ⟨f x₀, ?_⟩
  rw [isSparseAtInfinityAt_iff]
  have h_set_eq : ∀ R : ℝ, sparsityDistSet (f x₀) R = sparsityDistSet x₀ R := by
    intro R
    ext d
    simp only [mem_sparsityDistSet_iff, Metric.mem_ball, not_lt]
    constructor
    · rintro ⟨u, v, hu, hv, huv, rfl⟩
      obtain ⟨x, rfl⟩ := hbij.2 u
      obtain ⟨y, rfl⟩ := hbij.2 v
      rw [hisom x x₀] at hu
      rw [hisom y x₀] at hv
      exact ⟨x, y, hu, hv, fun h ↦ huv (congrArg f h), hisom x y⟩
    · rintro ⟨x, y, hx, hy, hxy, rfl⟩
      refine ⟨f x, f y, ?_, ?_, fun h ↦ hxy (hbij.1 h), (hisom x y).symm⟩
      · rwa [hisom x x₀]
      · rwa [hisom y x₀]
  have h_func_eq : sparsityFunc (f x₀) = sparsityFunc x₀ := by
    ext R
    rw [sparsityFunc_def, sparsityFunc_def, h_set_eq R]
  refine ⟨fun R ↦ (h_set_eq R).symm ▸ hx₀.1 R, h_func_eq.symm ▸ hx₀.2⟩

/-- Isometric variant of Proposition 2.15 for `primeNatSpace : Set ℕ`. -/
theorem primes_nat_not_quasiSparse :
    ¬IsQuasiSparse primeNatSpace := by
  rw [isQuasiSparse_iff]
  rintro ⟨S, hS⟩
  rw [isSparseSkeleton_iff] at hS
  rcases hS with ⟨hS_sparse, A, hA0, hAdense⟩
  let f : primeNatSpace → primeSpace := fun p ↦ ⟨(p.1 : ℝ), p.1, p.2, rfl⟩
  have hf_inj : Function.Injective f := by
    intro p q hpq
    ext
    exact Nat.cast_injective (congrArg Subtype.val hpq)
  have hf_surj : Function.Surjective f := by
    rintro ⟨x, p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩
  have hf_isom : ∀ p q : primeNatSpace, dist (f p) (f q) = dist p q := by
    intro p q
    rw [Subtype.dist_eq, Subtype.dist_eq, Nat.dist_cast_real]
  let g : S → f '' S := fun s ↦ ⟨f s.1, mem_image_of_mem f s.2⟩
  have hg_bij : Function.Bijective g := by
    refine ⟨fun u v huv ↦ Subtype.ext (hf_inj (congrArg Subtype.val huv)), ?_⟩
    rintro ⟨y, s, hs, rfl⟩
    exact ⟨⟨s, hs⟩, rfl⟩
  have hg_isom : ∀ u v : S, dist (g u) (g v) = dist u v := fun u v ↦ hf_isom u.1 v.1
  refine proposition_2_15_primes_not_quasiSparse ?_
  rw [isQuasiSparse_iff]
  refine ⟨f '' S, ?_⟩
  rw [isSparseSkeleton_iff]
  refine ⟨isSparseAtInfinity_of_bijective_isometry hg_bij hg_isom hS_sparse, A, hA0, ?_⟩
  intro y
  obtain ⟨p, rfl⟩ := hf_surj y
  obtain ⟨s, hsS, hsA⟩ := hAdense p
  refine ⟨f s, mem_image_of_mem f hsS, ?_⟩
  rwa [hf_isom p s]

/-! ### Proposition 2.17: Quasi-Sparse Spaces Have Asymptotic Dimension Zero -/

/-- First step of Proposition 2.17 (`\label{qs-ad0}`, `sparse.tex:476–477`): every metric space
that is sparse at infinity has asymptotic dimension zero. -/
theorem IsSparseAtInfinity.hasAsymptoticDimZero {X : Type*} [PseudoMetricSpace X]
    (hX : IsSparseAtInfinity X) :
    HasAsymptoticDimZero X := by
  rw [isSparseAtInfinity_iff] at hX
  rcases hX with ⟨x₀, hx₀⟩
  rw [isSparseAtInfinityAt_iff] at hx₀
  rcases hx₀ with ⟨hne, htend⟩
  rw [hasAsymptoticDimZero_def]
  intro r hr
  have h_ev : ∀ᶠ R in atTop, r + 1 ≤ sparsityFunc x₀ R :=
    (htend.eventually_ge_atTop (r + 1)).and (eventually_gt_atTop 0) |>.mono fun _ h ↦ h.1
  obtain ⟨R₀, hR₀_pos, hR₀_s⟩ : ∃ R₀ > 0, r < sparsityFunc x₀ R₀ := by
    rcases ((htend.eventually_gt_atTop r).and (eventually_gt_atTop 0)).exists with
      ⟨R₀, h1, h2⟩
    exact ⟨R₀, h2, h1⟩
  let R : ℝ := R₀ + r + 1
  have hR_pos : 0 < R := by linarith
  have hR₀_lt_R : R₀ < R := by linarith
  let B : Set X := Metric.ball x₀ R
  let P : Set (Set X) := insert B ((fun x : X ↦ ({x} : Set X)) '' Bᶜ)
  refine ⟨P, 2 * R, by positivity, ?_, ?_, ?_⟩
  · intro A hA x hx y hy
    rcases mem_insert_iff.mp hA with rfl | ⟨z, _, rfl⟩
    · have hxB : dist x x₀ < R := Metric.mem_ball.mp hx
      have hyB : dist y x₀ < R := Metric.mem_ball.mp hy
      have htri : dist x y ≤ dist x x₀ + dist y x₀ := dist_triangle_right x y x₀
      linarith
    · rw [mem_singleton_iff.mp hx, mem_singleton_iff.mp hy, dist_self]
      positivity
  · intro A hA C hC hAC x hx y hy
    have h_outside_R₀ :
        ∀ u v : X, u ∉ Metric.ball x₀ R₀ → v ∉ Metric.ball x₀ R₀ → u ≠ v → r < dist u v := by
      intro u v hu hv huv
      have hmem : dist u v ∈ sparsityDistSet x₀ R₀ :=
        mem_sparsityDistSet_iff.mpr ⟨u, v, hu, hv, huv, rfl⟩
      exact hR₀_s.trans_le (sparsityFunc_le_of_mem hmem)
    rcases mem_insert_iff.mp hA with rfl | ⟨a, ha, rfl⟩ <;>
      rcases mem_insert_iff.mp hC with rfl | ⟨c, hc, rfl⟩
    · exact (hAC rfl).elim
    · rw [mem_singleton_iff.mp hy]
      by_cases hx₀ : x ∈ Metric.ball x₀ R₀
      · have hx_lt : dist x x₀ < R₀ := Metric.mem_ball.mp hx₀
        have hc_ge : R ≤ dist c x₀ := not_lt.mp (Metric.mem_ball.not.mp hc)
        have htri : dist c x₀ ≤ dist x c + dist x x₀ := dist_triangle_left c x₀ x
        linarith
      · have hxc_ne : x ≠ c := fun h ↦ hc (h ▸ hx)
        have hc_R₀ : c ∉ Metric.ball x₀ R₀ :=
          fun h ↦ hc (Metric.ball_subset_ball hR₀_lt_R.le h)
        exact h_outside_R₀ x c hx₀ hc_R₀ hxc_ne
    · rw [mem_singleton_iff.mp hx]
      by_cases hy₀ : y ∈ Metric.ball x₀ R₀
      · have hy_lt : dist y x₀ < R₀ := Metric.mem_ball.mp hy₀
        have ha_ge : R ≤ dist a x₀ := not_lt.mp (Metric.mem_ball.not.mp ha)
        have htri : dist a x₀ ≤ dist a y + dist y x₀ := dist_triangle a y x₀
        linarith
      · have hay_ne : a ≠ y := fun h ↦ ha (h ▸ hy)
        have ha_R₀ : a ∉ Metric.ball x₀ R₀ :=
          fun h ↦ ha (Metric.ball_subset_ball hR₀_lt_R.le h)
        exact h_outside_R₀ a y ha_R₀ hy₀ hay_ne
    · rw [mem_singleton_iff.mp hx, mem_singleton_iff.mp hy]
      have hac_ne : a ≠ c := fun h ↦ hAC (by rw [h])
      have ha_R₀ : a ∉ Metric.ball x₀ R₀ :=
        fun h ↦ ha (Metric.ball_subset_ball hR₀_lt_R.le h)
      have hc_R₀ : c ∉ Metric.ball x₀ R₀ :=
        fun h ↦ hc (Metric.ball_subset_ball hR₀_lt_R.le h)
      exact h_outside_R₀ a c ha_R₀ hc_R₀ hac_ne
  · ext x
    simp only [mem_sUnion, mem_univ, iff_true]
    by_cases hx : x ∈ B
    · exact ⟨B, mem_insert B _, hx⟩
    · exact ⟨{x}, Or.inr ⟨x, hx, rfl⟩, mem_singleton x⟩

/-- Proposition 2.17 (`\label{qs-ad0}`, `sparse.tex:469–481`): if a metric space $X$ is
quasi-sparse, then it has asymptotic dimension zero. -/
theorem proposition_2_17_quasiSparse_hasAsymptoticDimZero {X : Type*} [PseudoMetricSpace X]
    (hX : IsQuasiSparse X) :
    HasAsymptoticDimZero X := by
  classical
  rw [isQuasiSparse_iff] at hX
  rcases hX with ⟨S, hS⟩
  rw [isSparseSkeleton_iff] at hS
  rcases hS with ⟨hS_sparse, A, hA0, hAdense⟩
  have hS_dim0 : HasAsymptoticDimZero S := hS_sparse.hasAsymptoticDimZero
  rw [hasAsymptoticDimZero_def] at hS_dim0 ⊢
  let π : X → S := fun x ↦ ⟨Classical.choose (hAdense x), (Classical.choose_spec (hAdense x)).1⟩
  have hπ_dist : ∀ x : X, dist x (π x).1 ≤ A :=
    fun x ↦ (Classical.choose_spec (hAdense x)).2
  intro r hr
  have hr' : 0 < r + 2 * A := by linarith
  obtain ⟨P_S, D_S, hD_S0, hD_S_diam, hD_S_disj, hP_S_cov⟩ := hS_dim0 (r + 2 * A) hr'
  let P : Set (Set X) := (fun U : Set S ↦ π ⁻¹' U) '' P_S
  refine ⟨P, D_S + 2 * A, by linarith, ?_, ?_, ?_⟩
  · rintro _ ⟨U, hU, rfl⟩ x hx y hy
    have hUV : dist (π x).1 (π y).1 ≤ D_S := hD_S_diam U hU (π x) hx (π y) hy
    have htri : dist x y ≤ dist x (π x).1 + dist (π x).1 (π y).1 + dist (π y).1 y :=
      dist_triangle4 x (π x).1 (π y).1 y
    have h1 := hπ_dist x
    have h2 : dist (π y).1 y ≤ A := by rw [dist_comm]; exact hπ_dist y
    linarith
  · rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩ hne x hx y hy
    have hUV_ne : U ≠ V := fun h ↦ hne (by rw [h])
    have h_gt : r + 2 * A < dist (π x).1 (π y).1 := hD_S_disj U hU V hV hUV_ne (π x) hx (π y) hy
    have htri : dist (π x).1 (π y).1 ≤ dist (π x).1 x + dist x y + dist y (π y).1 :=
      dist_triangle4 (π x).1 x y (π y).1
    have h1 : dist (π x).1 x ≤ A := by rw [dist_comm]; exact hπ_dist x
    have h2 := hπ_dist y
    linarith
  · ext x
    simp only [mem_sUnion, mem_univ, iff_true]
    have hπx : π x ∈ ⋃₀ P_S := by rw [hP_S_cov]; exact mem_univ _
    rcases mem_sUnion.mp hπx with ⟨U, hU, hxU⟩
    exact ⟨π ⁻¹' U, ⟨U, hU, rfl⟩, hxU⟩

/-- Bridge from `HasAsymptoticDimZero` to `PaperLib.Topology.Coarse.AsymptoticDimension`:
metric asymptotic dimension zero implies
`@CoarseSpace.asymptoticDim X (ofPseudoMetricSpace X) = 0`. -/
theorem HasAsymptoticDimZero.coarseAsymptoticDim_eq_zero {X : Type*} [PseudoMetricSpace X]
    (hX : HasAsymptoticDimZero X) :
    @CoarseSpace.asymptoticDim X (CoarseSpace.ofPseudoMetricSpace X) = 0 := by
  let _ : CoarseSpace X := CoarseSpace.ofPseudoMetricSpace X
  rw [CoarseSpace.asymptoticDim_eq_zero_iff_scaleDisjoint]
  intro E hE
  rw [CoarseSpace.isControlled_ofPseudoMetricSpace_iff] at hE
  rcases hE with ⟨R, hR0, hER⟩
  rw [hasAsymptoticDimZero_def] at hX
  obtain ⟨P, D, hD0, hDiam, hDisj, hCov⟩ := hX (R + 1) (by linarith)
  refine ⟨P, ?_, ?_, ?_⟩
  · rw [CoarseSpace.isUniformlyBoundedFamily_iff,
      CoarseSpace.isControlled_ofPseudoMetricSpace_iff]
    refine ⟨D, hD0, ?_⟩
    rintro ⟨x, y⟩ hp
    rcases mem_iUnion.mp hp with ⟨⟨A, hA⟩, hxy⟩
    exact hDiam A hA x hxy.1 y hxy.2
  · rw [CoarseSpace.isScaleDisjoint_iff]
    rintro ⟨A, hA⟩ ⟨B, hB⟩ x y hAB hx hy hxyE
    have hAB_val : A ≠ B := fun h ↦ hAB (Subtype.ext h)
    have h_gt : R + 1 < dist x y := hDisj A hA B hB hAB_val x hx y hy
    have h_le : dist x y ≤ R := hER (x, y) hxyE
    linarith
  · intro x _
    have hx : x ∈ ⋃₀ P := by rw [hCov]; exact mem_univ x
    rcases mem_sUnion.mp hx with ⟨A, hA, hxA⟩
    exact mem_iUnion.mpr ⟨⟨A, hA⟩, hxA⟩

/-- Bridge from `HasAsymptoticDimZero` to `@CoarseSpace.HasAsymptoticDimLE 0 X
(CoarseSpace.ofPseudoMetricSpace X)`. -/
theorem HasAsymptoticDimZero.coarseHasAsymptoticDimLE_zero {X : Type*} [PseudoMetricSpace X]
    (hX : HasAsymptoticDimZero X) :
    @CoarseSpace.HasAsymptoticDimLE 0 X (CoarseSpace.ofPseudoMetricSpace X) := by
  let _ : CoarseSpace X := CoarseSpace.ofPseudoMetricSpace X
  exact CoarseSpace.asymptoticDim_eq_zero_iff.mp hX.coarseAsymptoticDim_eq_zero

/-- Corollary of Proposition 2.17 in the `CoarseSpace` hierarchy: if $X$ is
quasi-sparse, then `@CoarseSpace.asymptoticDim X (CoarseSpace.ofPseudoMetricSpace X) = 0`. -/
theorem proposition_2_17_quasiSparse_coarseAsymptoticDim_eq_zero {X : Type*} [PseudoMetricSpace X]
    (hX : IsQuasiSparse X) :
    @CoarseSpace.asymptoticDim X (CoarseSpace.ofPseudoMetricSpace X) = 0 :=
  (proposition_2_17_quasiSparse_hasAsymptoticDimZero hX).coarseAsymptoticDim_eq_zero

/-- Products of metric spaces of asymptotic dimension zero have asymptotic dimension zero
(`sparse.tex:484–486`). -/
theorem HasAsymptoticDimZero.prod {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hX : HasAsymptoticDimZero X) (hY : HasAsymptoticDimZero Y) :
    HasAsymptoticDimZero (X × Y) := by
  rw [hasAsymptoticDimZero_def] at hX hY ⊢
  intro r hr
  obtain ⟨PX, DX, hDX, hDiamX, hDisjX, hCovX⟩ := hX r hr
  obtain ⟨PY, DY, hDY, hDiamY, hDisjY, hCovY⟩ := hY r hr
  refine ⟨{C : Set (X × Y) | ∃ A ∈ PX, ∃ B ∈ PY, C = A ×ˢ B}, max DX DY,
    le_max_of_le_left hDX, ?_, ?_, ?_⟩
  · rintro _ ⟨A, hA, B, hB, rfl⟩ x hx y hy
    rw [Prod.dist_eq]
    exact max_le ((hDiamX A hA x.1 hx.1 y.1 hy.1).trans (le_max_left DX DY))
      ((hDiamY B hB x.2 hx.2 y.2 hy.2).trans (le_max_right DX DY))
  · rintro _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ _ ⟨A₂, hA₂, B₂, hB₂, rfl⟩ hne x hx y hy
    have hAB : A₁ ≠ A₂ ∨ B₁ ≠ B₂ := by
      by_contra h
      push Not at h
      exact hne (by rw [h.1, h.2])
    rw [Prod.dist_eq]
    rcases hAB with hA | hB
    · exact lt_of_lt_of_le (hDisjX A₁ hA₁ A₂ hA₂ hA x.1 hx.1 y.1 hy.1) (le_max_left _ _)
    · exact lt_of_lt_of_le (hDisjY B₁ hB₁ B₂ hB₂ hB x.2 hx.2 y.2 hy.2) (le_max_right _ _)
  · ext p
    refine ⟨fun _ ↦ mem_univ p, fun _ ↦ ?_⟩
    have hx : p.1 ∈ ⋃₀ PX := hCovX.symm ▸ mem_univ p.1
    have hy : p.2 ∈ ⋃₀ PY := hCovY.symm ▸ mem_univ p.2
    rcases mem_sUnion.mp hx with ⟨A, hA, hpA⟩
    rcases mem_sUnion.mp hy with ⟨B, hB, hpB⟩
    exact mem_sUnion.mpr ⟨A ×ˢ B, ⟨A, hA, B, hB, rfl⟩, ⟨hpA, hpB⟩⟩

/-! ### Proposition 2.18: Products of Sparse Spaces Are Not Quasi-Sparse -/

/-- Proposition 2.18 (`\label{prod}`, `sparse.tex:488–503`): if $X$ and $Y$ are sparse metric
spaces, then $X \times Y$ is not quasi-sparse. -/
theorem proposition_2_18_prod_not_quasiSparse {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hX : IsSparseAtInfinity X) (hY : IsSparseAtInfinity Y) :
    ¬IsQuasiSparse (X × Y) := by
  rw [isQuasiSparse_iff]
  rintro ⟨Z, hZ⟩
  rw [isSparseSkeleton_iff, isSparseAtInfinity_iff] at hZ
  rcases hZ with ⟨⟨z₀, hz₀⟩, A, hA0, hAdense⟩
  rw [isSparseAtInfinityAt_iff] at hz₀
  rcases hz₀ with ⟨_, hZtend⟩
  rw [isSparseAtInfinity_iff] at hX hY
  rcases hX with ⟨x₀, hx₀⟩
  rcases hY with ⟨y₀, hy₀⟩
  rw [isSparseAtInfinityAt_iff] at hx₀ hy₀
  -- Step 1: Pick x₁, x₂ : X with dist x₁ x₂ > 2 * A using sparsity of X
  obtain ⟨R_X, hR_X⟩ : ∃ R_X : ℝ, 2 * A + 1 ≤ sparsityFunc x₀ R_X :=
    (hx₀.2.eventually_ge_atTop (2 * A + 1)).exists
  obtain ⟨d_X, hd_X⟩ := hx₀.1 R_X
  have hd_X_ge : 2 * A + 1 ≤ d_X := hR_X.trans (sparsityFunc_le_of_mem hd_X)
  rcases mem_sparsityDistSet_iff.mp hd_X with ⟨x₁, x₂, _, _, _, rfl⟩
  have hx₁₂_gt : 2 * A < dist x₁ x₂ := by linarith
  -- Step 2: Bound sparsityFunc z₀ R ≤ dist x₁ x₂ + 2 * A for every R
  refine not_tendsto_atTop_of_forall_le (M := dist x₁ x₂ + 2 * A) (fun R ↦ ?_) hZtend
  let R_Y : ℝ := max R 0 + A + dist z₀.1.2 y₀
  obtain ⟨d_Y, hd_Y⟩ := hy₀.1 R_Y
  rcases mem_sparsityDistSet_iff.mp hd_Y with ⟨y, _, hy_ball, _, _, _⟩
  have hy_dist : R_Y ≤ dist y y₀ := not_lt.mp (Metric.mem_ball.not.mp hy_ball)
  have hy_z₀ : R + A ≤ dist y z₀.1.2 := by
    have htri : dist y y₀ ≤ dist y z₀.1.2 + dist z₀.1.2 y₀ := dist_triangle y z₀.1.2 y₀
    have hR : R ≤ max R 0 := le_max_left R 0
    linarith
  obtain ⟨w₁, hw₁Z, hw₁A⟩ := hAdense (x₁, y)
  obtain ⟨w₂, hw₂Z, hw₂A⟩ := hAdense (x₂, y)
  let u₁ : Z := ⟨w₁, hw₁Z⟩
  let u₂ : Z := ⟨w₂, hw₂Z⟩
  have hdist_xy : dist (x₁, y) (x₂, y) = dist x₁ x₂ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
  have hu_ne : u₁ ≠ u₂ := by
    intro h
    have hw_eq : w₁ = w₂ := congrArg Subtype.val h
    have htri : dist (x₁, y) (x₂, y) ≤ dist (x₁, y) w₁ + dist w₂ (x₂, y) := by
      rw [← hw_eq]
      exact dist_triangle (x₁, y) w₁ (x₂, y)
    rw [dist_comm w₂ (x₂, y)] at htri
    linarith
  have hu₁_ball : u₁ ∉ Metric.ball z₀ R := by
    rw [Metric.mem_ball, not_lt]
    have hw₁_y : dist y w₁.2 ≤ A := by
      have h1 : dist y w₁.2 ≤ dist (x₁, y) w₁ := le_max_right _ _
      exact h1.trans hw₁A
    have htri : dist y z₀.1.2 ≤ dist y w₁.2 + dist w₁.2 z₀.1.2 := dist_triangle y w₁.2 z₀.1.2
    have h2 : dist w₁.2 z₀.1.2 ≤ dist u₁ z₀ := le_max_right _ _
    linarith
  have hu₂_ball : u₂ ∉ Metric.ball z₀ R := by
    rw [Metric.mem_ball, not_lt]
    have hw₂_y : dist y w₂.2 ≤ A := by
      have h1 : dist y w₂.2 ≤ dist (x₂, y) w₂ := le_max_right _ _
      exact h1.trans hw₂A
    have htri : dist y z₀.1.2 ≤ dist y w₂.2 + dist w₂.2 z₀.1.2 := dist_triangle y w₂.2 z₀.1.2
    have h2 : dist w₂.2 z₀.1.2 ≤ dist u₂ z₀ := le_max_right _ _
    linarith
  have hmem : dist u₁ u₂ ∈ sparsityDistSet z₀ R :=
    mem_sparsityDistSet_iff.mpr ⟨u₁, u₂, hu₁_ball, hu₂_ball, hu_ne, rfl⟩
  refine (sparsityFunc_le_of_mem hmem).trans ?_
  rw [Subtype.dist_eq]
  have htri : dist w₁ w₂ ≤ dist w₁ (x₁, y) + dist (x₁, y) (x₂, y) + dist (x₂, y) w₂ :=
    dist_triangle4 w₁ (x₁, y) (x₂, y) w₂
  rw [dist_comm w₁ (x₁, y), hdist_xy] at htri
  linarith

end Papers.arxiv_2606_12202
