module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaspars Balodis, "An Optimal Separation
   Between Certificate Complexity and Approximate Degree", arXiv:2608.30351,
   https://arxiv.org/abs/2608.30351. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30351.Certifier
public import Papers.arxiv_2608_30351.Totalization
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of the main quartic separation theorem

Formalization of Section 5 (`sec:assembly`), Theorem 1.1 (`thm:main`), and Remark 5.1
(`rem:puzzle`) of `arXiv:2608.30351`.

## Main results

* `optimal_separation_explicit`: for every power of two `n = 2^ℓ` with `ℓ ≥ 5`, constructs a
  total Boolean function `G_n : BooleanFunction N_n` with explicit non-asymptotic bounds:
  - `n³ · ℓ² ≤ N_n ≤ 6 · n³ · ℓ²` (`N_n = Θ̃(n³)`),
  - `n(n - 1)/2 ≤ C₀(G_n) ≤ C(G_n)` (`C(G_n) = Ω(n²)`),
  - `√n / 4 ≤ adeg(G_n) ≤ 270000 · √n · ℓ⁷` (`adeg(G_n) = Θ̃(√n)`),
  - `n / 2 ≤ UC₁(G_n) ≤ 8 · n · ℓ²` (`UC₁(G_n) = Θ̃(n)`),
  - `adeg(G_n)⁴ ≤ C₂ · (log₂ n)²⁸ · C(G_n)` and
    `adeg(G_n)⁴ ≤ C₃ · (log₂(adeg(G_n)) + 2)²⁸ · C(G_n)`.
* `main_optimal_separation`: **Theorem 1.1 (`thm:main`)** — for infinitely many `n` (every power
  of two `n = 2^ℓ ≥ 32`), there is a total Boolean function `G_n : {0, 1}^{N_n} → {0, 1}` with
  `N_n = Θ̃(n³)`, `C(G_n) = Ω(n²)`, `adeg(G_n) = Θ̃(√n)`, and `C(G_n) = Ω̃(adeg(G_n)⁴)`.
* `puzzle_bookkeeping`: **Remark 5.1 (`rem:puzzle`)** — `UC₁(G_n) = Θ̃(n)` and
  `adeg(G_n) ≤ Õ(√(UC₁(G_n)))` (`eq:star`).
* `separation_witness_32`: concrete non-vacuity instantiation at `ℓ = 5` (`n = 32`).
-/

public section

open scoped NNReal

namespace Papers.arxiv_2608_30351

open Cslib Cslib.BitString Cslib.QueryComplexity

/-! ### Elementary growth estimates for `ℓ ≥ 5` -/

/-- Combined approximate-degree upper bound:
`totalizeDegFactor (2 * ℓ) * certifierDegBound ℓ ≤ 270000 * √n * ℓ⁷` for `ℓ ≥ 5`. -/
private theorem totalize_certifierDegBound_le {ℓ : ℕ} (hℓ : 5 ≤ ℓ) :
    ((totalizeDegFactor (2 * ℓ) * certifierDegBound ℓ : ℕ) : ℝ) ≤
      270000 * Real.sqrt (paramN ℓ : ℝ) * (ℓ : ℝ) ^ 7 := by
  have h1 : (totalizeDegFactor (2 * ℓ) : ℝ) ≤ 30000 * (ℓ : ℝ) ^ 3 := by
    exact_mod_cast totalizeDegFactor_two_mul_le hℓ
  have h2 := certifierDegBound_le_real hℓ
  rw [Nat.cast_mul]
  calc (totalizeDegFactor (2 * ℓ) : ℝ) * (certifierDegBound ℓ : ℝ)
      ≤ (30000 * (ℓ : ℝ) ^ 3) * (9 * Real.sqrt (paramN ℓ : ℝ) * (ℓ : ℝ) ^ 4) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 270000 * Real.sqrt (paramN ℓ : ℝ) * (ℓ : ℝ) ^ 7 := by ring

/-- `Real.logb 2 (paramN ℓ) = ℓ`. -/
theorem logb_two_paramN (ℓ : ℕ) : Real.logb 2 (paramN ℓ : ℝ) = (ℓ : ℝ) := by
  change Real.logb 2 ((2 ^ ℓ : ℕ) : ℝ) = (ℓ : ℝ)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- From `C(G) ≥ n² / 4` and `C(G) ≤ 36 · adeg(G)⁴`, deduce `√n / 4 ≤ adeg(G)`. -/
private theorem sqrt_div_four_le_approxDegree {N n : ℕ} {G : BooleanFunction N}
    (hC : (n : ℝ) ^ 2 / 4 ≤ (certificateComplexity G : ℝ)) :
    Real.sqrt (n : ℝ) / 4 ≤ (approxDegree (1 / 3) G : ℝ) := by
  have hceil : (certificateComplexity G : ℝ) ≤ 36 * (approxDegree (1 / 3) G : ℝ) ^ 4 := by
    exact_mod_cast ceiling_certificateComplexity_le G
  have h4 : (Real.sqrt (n : ℝ) / 4) ^ 4 ≤ (approxDegree (1 / 3) G : ℝ) ^ 4 := by
    have hsq : (Real.sqrt (n : ℝ)) ^ 4 = (n : ℝ) ^ 2 := by
      calc (Real.sqrt (n : ℝ)) ^ 4
          = ((Real.sqrt (n : ℝ)) ^ 2) ^ 2 := by ring
        _ = (n : ℝ) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [div_pow, hsq]
    linarith
  have h2 : (Real.sqrt (n : ℝ) / 4) ^ 2 ≤ (approxDegree (1 / 3) G : ℝ) ^ 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc ((Real.sqrt (n : ℝ) / 4) ^ 2) ^ 2
        = (Real.sqrt (n : ℝ) / 4) ^ 4 := by ring
      _ ≤ (approxDegree (1 / 3) G : ℝ) ^ 4 := h4
      _ = ((approxDegree (1 / 3) G : ℝ) ^ 2) ^ 2 := by ring
  exact le_of_sq_le_sq h2 (by positivity)

/-! ### Explicit non-asymptotic separation theorem -/

/-- Input bit-length `N_n = km + Hkℓ'` of the totalized function `G_n` with `k = 2ℓ`, `H = n²`,
`m = 2n²`, and `ℓ' = descLen ℓ`. -/
noncomputable def finalArity (ℓ : ℕ) : ℕ :=
  2 * ℓ * (2 * (paramN ℓ) ^ 2) + 2 ^ (2 * ℓ) * (2 * ℓ) * descLen ℓ

/-- Explicit two-sided arity bound `n³ · ℓ² ≤ N_n ≤ 6 · n³ · ℓ²` for `ℓ ≥ 1`. -/
theorem finalArity_bounds {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (paramN ℓ) ^ 3 * ℓ ^ 2 ≤ finalArity ℓ ∧ finalArity ℓ ≤ 6 * (paramN ℓ) ^ 3 * ℓ ^ 2 := by
  unfold finalArity
  set n := paramN ℓ
  have hH : 2 ^ (2 * ℓ) = n ^ 2 := by
    change 2 ^ (2 * ℓ) = (2 ^ ℓ) ^ 2
    rw [← pow_mul, Nat.mul_comm]
  obtain ⟨hdLo, hdHi⟩ := descLen_bounds hℓ
  have hn1 : 1 ≤ n := Nat.one_le_two_pow
  rw [hH]
  constructor
  · calc n ^ 3 * ℓ ^ 2
        = n ^ 2 * ℓ * (n * ℓ) := by ring
      _ ≤ n ^ 2 * ℓ * (2 * descLen ℓ) := Nat.mul_le_mul_left _ hdLo
      _ = n ^ 2 * (2 * ℓ) * descLen ℓ := by ring
      _ ≤ 2 * ℓ * (2 * n ^ 2) + n ^ 2 * (2 * ℓ) * descLen ℓ := Nat.le_add_left _ _
  · have hterm1 : 2 * ℓ * (2 * n ^ 2) ≤ 4 * n ^ 3 * ℓ ^ 2 := by
      have h1 : ℓ ≤ ℓ ^ 2 := Nat.le_self_pow (by norm_num) ℓ
      have h2 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn1 (by norm_num)
      calc 2 * ℓ * (2 * n ^ 2)
          = 4 * (n ^ 2 * ℓ) := by ring
        _ ≤ 4 * (n ^ 3 * ℓ ^ 2) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul h2 h1)
        _ = 4 * n ^ 3 * ℓ ^ 2 := by ring
    have hterm2 : n ^ 2 * (2 * ℓ) * descLen ℓ ≤ 2 * n ^ 3 * ℓ ^ 2 := by
      calc n ^ 2 * (2 * ℓ) * descLen ℓ
          ≤ n ^ 2 * (2 * ℓ) * (n * ℓ) := Nat.mul_le_mul_left _ hdHi
        _ = 2 * n ^ 3 * ℓ ^ 2 := by ring
    exact (Nat.add_le_add hterm1 hterm2).trans_eq (by ring)

/-- **Explicit non-asymptotic optimal separation**: For every `ℓ ≥ 5` (with `n = 2^ℓ`), there is
a total Boolean function `G` on `finalArity ℓ` bits satisfying all quantitative bounds of
Theorem 1.1 (`thm:main`) and Remark 5.1 (`rem:puzzle`). -/
theorem optimal_separation_explicit (ℓ : ℕ) (hℓ : 5 ≤ ℓ) :
    ∃ G : BooleanFunction (finalArity ℓ),
      (paramN ℓ) ^ 3 * ℓ ^ 2 ≤ finalArity ℓ ∧
      finalArity ℓ ≤ 6 * (paramN ℓ) ^ 3 * ℓ ^ 2 ∧
      paramN ℓ * (paramN ℓ - 1) / 2 ≤ certificateComplexityFor G false ∧
      paramN ℓ * (paramN ℓ - 1) / 2 ≤ certificateComplexity G ∧
      Real.sqrt (paramN ℓ : ℝ) / 4 ≤ (approxDegree (1 / 3) G : ℝ) ∧
      (approxDegree (1 / 3) G : ℝ) ≤ 270000 * Real.sqrt (paramN ℓ : ℝ) * (ℓ : ℝ) ^ 7 ∧
      paramN ℓ / 2 ≤ unambiguousOneCertificateComplexity G ∧
      unambiguousOneCertificateComplexity G ≤ 8 * paramN ℓ * ℓ ^ 2 ∧
      (approxDegree (1 / 3) G : ℝ) ^ 4 ≤
        (4 * (270000 : ℝ) ^ 4) * (Real.logb 2 (paramN ℓ : ℝ)) ^ 28 *
          (certificateComplexity G : ℝ) ∧
      (approxDegree (1 / 3) G : ℝ) ^ 4 ≤
        (4 * (270000 * (2 : ℝ) ^ 7) ^ 4) *
          (Real.logb 2 (approxDegree (1 / 3) G : ℝ) + 2) ^ 28 *
          (certificateComplexity G : ℝ) := by
  set n := paramN ℓ
  have hℓ1 : 1 ≤ ℓ := by omega
  have hn32 : 32 ≤ n := by
    change 2 ^ 5 ≤ 2 ^ ℓ
    exact Nat.pow_le_pow_right (by norm_num) hℓ
  obtain ⟨f, z, φ, I, hz, _, _, hCb1, hCb0, hchar, hIcard, hpersist, hdeg⟩ :=
    base_function_theorem ℓ hℓ
  obtain ⟨G, hC0, hUC1, hadeg⟩ := verifiable_puzzle_totalization (k := 2 * ℓ) (by omega)
    hz hchar I hIcard hpersist hdeg
  obtain ⟨hNlo, hNhi⟩ := finalArity_bounds hℓ1
  -- Lower bound on `C₀(G)` and `C(G)`.
  have hHge : n * (n - 1) / 2 ≤ 2 ^ (2 * ℓ) := by
    have hH : 2 ^ (2 * ℓ) = n ^ 2 := by
      change 2 ^ (2 * ℓ) = (2 ^ ℓ) ^ 2
      rw [← pow_mul, Nat.mul_comm]
    rw [hH]
    have hle : n * (n - 1) ≤ n ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
    exact (Nat.div_le_self _ 2).trans hle
  have hCb0ge : n * (n - 1) / 2 ≤ coCertificateComplexityAt f false z := by
    refine le_trans ?_ hCb0
    have hMlo : n / 2 ≤ paramM ℓ := half_paramN_le_paramM hℓ1
    have heven : 2 * (n / 2) = n := by
      change 2 * (2 ^ ℓ / 2) = 2 ^ ℓ
      cases ℓ with
      | zero => omega
      | succ k => simp [pow_succ, Nat.mul_comm]
    have hmul : n * (n - 1) / 2 ≤ n * (n / 2) := by
      rw [Nat.div_le_iff_le_mul_add_pred (by norm_num)]
      have : n * (n / 2) * 2 = n * n := by
        calc n * (n / 2) * 2 = n * (2 * (n / 2)) := by ring
          _ = n * n := by rw [heven]
      have : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      omega
    exact hmul.trans (Nat.mul_le_mul_left n hMlo)
  have hC0_lo : n * (n - 1) / 2 ≤ certificateComplexityFor G false :=
    (le_min hHge (le_min hCb0ge hCb1)).trans hC0
  have hC_lo : n * (n - 1) / 2 ≤ certificateComplexity G :=
    hC0_lo.trans (certificateComplexityFor_le_certificateComplexity G false)
  have hC_real : (n : ℝ) ^ 2 / 4 ≤ (certificateComplexity G : ℝ) := by
    have hnat : n ^ 2 ≤ 4 * (n * (n - 1) / 2) := by
      have heven : 2 ∣ n * (n - 1) := by
        have h2 : 2 ∣ n := by
          change 2 ∣ 2 ^ ℓ
          exact dvd_pow_self 2 (by omega)
        exact dvd_mul_of_dvd_left h2 _
      have hdiv : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' heven
      have h2n : n ^ 2 ≤ 2 * (n * (n - 1)) := by
        cases hn : n with
        | zero => omega
        | succ m =>
          have hm : 31 ≤ m := by omega
          simp only [Nat.add_sub_cancel]
          nlinarith
      omega
    have hR : (n : ℝ) ^ 2 ≤ 4 * (n * (n - 1) / 2 : ℕ) := by exact_mod_cast hnat
    have hCcast : ((n * (n - 1) / 2 : ℕ) : ℝ) ≤ (certificateComplexity G : ℝ) := by
      exact_mod_cast hC_lo
    linarith
  -- Approximate degree bounds.
  have hadeg_lo : Real.sqrt (n : ℝ) / 4 ≤ (approxDegree (1 / 3) G : ℝ) :=
    sqrt_div_four_le_approxDegree hC_real
  have hadeg_hi : (approxDegree (1 / 3) G : ℝ) ≤ 270000 * Real.sqrt (n : ℝ) * (ℓ : ℝ) ^ 7 := by
    have hcast : (approxDegree (1 / 3) G : ℝ) ≤
        ((totalizeDegFactor (2 * ℓ) * certifierDegBound ℓ : ℕ) : ℝ) := by
      exact_mod_cast hadeg
    exact hcast.trans (totalize_certifierDegBound_le hℓ)
  -- `UC₁` bounds (Remark 5.1).
  have hUC1_lo : n / 2 ≤ unambiguousOneCertificateComplexity G := by
    have hsq := certificateComplexityFor_false_le_unambiguousOneCertificateComplexity_sq G
    have hnat : (n / 2) ^ 2 ≤ n * (n - 1) / 2 := by
      have hdiv2 : 2 * (n / 2) = n := by
        change 2 * (2 ^ ℓ / 2) = 2 ^ ℓ
        cases ℓ with
        | zero => omega
        | succ k => simp [pow_succ, Nat.mul_comm]
      have h2 : 2 ∣ n * (n - 1) := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      have hdiv : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' h2
      have h4 : 4 * (n / 2) ^ 2 = n ^ 2 := by
        calc 4 * (n / 2) ^ 2 = (2 * (n / 2)) ^ 2 := by ring
          _ = n ^ 2 := by rw [hdiv2]
      have h2n : n ^ 2 ≤ 2 * (n * (n - 1)) := by
        cases hn : n with
        | zero => omega
        | succ m =>
          have hm : 31 ≤ m := by omega
          simp only [Nat.add_sub_cancel]
          nlinarith
      omega
    have hle : (n / 2) ^ 2 ≤ unambiguousOneCertificateComplexity G ^ 2 :=
      hnat.trans (hC0_lo.trans hsq)
    nlinarith
  have hUC1_hi : unambiguousOneCertificateComplexity G ≤ 8 * n * ℓ ^ 2 := by
    refine hUC1.trans ?_
    have hdesc : descLen ℓ ≤ n * ℓ := (descLen_bounds hℓ1).2
    have hwid : 2 * n * (ℓ + 2) ≤ 3 * n * ℓ := by nlinarith
    calc 2 * ℓ * (descLen ℓ + 2 * n * (ℓ + 2))
        ≤ 2 * ℓ * (n * ℓ + 3 * n * ℓ) := Nat.mul_le_mul_left _ (Nat.add_le_add hdesc hwid)
      _ = 8 * n * ℓ ^ 2 := by ring
  -- Quartic separation in terms of `log₂ n`.
  have hsep_n : (approxDegree (1 / 3) G : ℝ) ^ 4 ≤
      (4 * (270000 : ℝ) ^ 4) * (Real.logb 2 (n : ℝ)) ^ 28 * (certificateComplexity G : ℝ) := by
    rw [logb_two_paramN]
    have hpow4 : (approxDegree (1 / 3) G : ℝ) ^ 4 ≤
        (270000 * Real.sqrt (n : ℝ) * (ℓ : ℝ) ^ 7) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hadeg_hi 4
    have hsq4 : (Real.sqrt (n : ℝ)) ^ 4 = (n : ℝ) ^ 2 := by
      calc (Real.sqrt (n : ℝ)) ^ 4
          = ((Real.sqrt (n : ℝ)) ^ 2) ^ 2 := by ring
        _ = (n : ℝ) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    have hexpand : (270000 * Real.sqrt (n : ℝ) * (ℓ : ℝ) ^ 7) ^ 4 =
        (270000 : ℝ) ^ 4 * (n : ℝ) ^ 2 * (ℓ : ℝ) ^ 28 := by
      rw [mul_pow, mul_pow, hsq4, ← pow_mul]
    rw [hexpand] at hpow4
    have hC4 : (n : ℝ) ^ 2 ≤ 4 * (certificateComplexity G : ℝ) := by linarith
    have hfac : (0 : ℝ) ≤ (270000 : ℝ) ^ 4 * (ℓ : ℝ) ^ 28 := by positivity
    calc (approxDegree (1 / 3) G : ℝ) ^ 4
        ≤ (270000 : ℝ) ^ 4 * (n : ℝ) ^ 2 * (ℓ : ℝ) ^ 28 := hpow4
      _ = (270000 : ℝ) ^ 4 * (ℓ : ℝ) ^ 28 * (n : ℝ) ^ 2 := by ring
      _ ≤ (270000 : ℝ) ^ 4 * (ℓ : ℝ) ^ 28 * (4 * (certificateComplexity G : ℝ)) :=
          mul_le_mul_of_nonneg_left hC4 hfac
      _ = (4 * (270000 : ℝ) ^ 4) * (ℓ : ℝ) ^ 28 * (certificateComplexity G : ℝ) := by ring
  -- Bound `ℓ ≤ 2 * (log₂(adeg(G)) + 2)` to express the polylog factor in `adeg(G)`.
  have hℓ_le_log : (ℓ : ℝ) ≤ 2 * (Real.logb 2 (approxDegree (1 / 3) G : ℝ) + 2) := by
    have hsqpos : (0 : ℝ) < Real.sqrt (n : ℝ) / 4 := by
      have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      positivity
    have hlog_mono : Real.logb 2 (Real.sqrt (n : ℝ) / 4) ≤
        Real.logb 2 (approxDegree (1 / 3) G : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) hsqpos hadeg_lo
    have hlog_lhs : Real.logb 2 (Real.sqrt (n : ℝ) / 4) = (ℓ : ℝ) / 2 - 2 := by
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hlog_sq : 2 * Real.logb 2 (Real.sqrt (n : ℝ)) = (ℓ : ℝ) := by
        calc 2 * Real.logb 2 (Real.sqrt (n : ℝ))
            = Real.logb 2 ((Real.sqrt (n : ℝ)) ^ (2 : ℕ)) := by rw [Real.logb_pow]; norm_num
          _ = Real.logb 2 (n : ℝ) := by rw [Real.sq_sqrt hnpos.le]
          _ = (ℓ : ℝ) := logb_two_paramN ℓ
      rw [Real.logb_div (Real.sqrt_pos.2 hnpos).ne' (by norm_num),
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      linarith
    linarith
  have hsep_adeg : (approxDegree (1 / 3) G : ℝ) ^ 4 ≤
      (4 * (270000 * (2 : ℝ) ^ 7) ^ 4) *
        (Real.logb 2 (approxDegree (1 / 3) G : ℝ) + 2) ^ 28 *
        (certificateComplexity G : ℝ) := by
    have hpow28 : (Real.logb 2 (n : ℝ)) ^ 28 ≤
        (2 : ℝ) ^ 28 * (Real.logb 2 (approxDegree (1 / 3) G : ℝ) + 2) ^ 28 := by
      rw [logb_two_paramN, ← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg ℓ) hℓ_le_log 28
    have hconst : (4 * (270000 : ℝ) ^ 4) * (2 : ℝ) ^ 28 = 4 * (270000 * (2 : ℝ) ^ 7) ^ 4 := by
      ring
    calc (approxDegree (1 / 3) G : ℝ) ^ 4
        ≤ (4 * (270000 : ℝ) ^ 4) * (Real.logb 2 (n : ℝ)) ^ 28 * (certificateComplexity G : ℝ) :=
          hsep_n
      _ ≤ (4 * (270000 : ℝ) ^ 4) *
            ((2 : ℝ) ^ 28 * (Real.logb 2 (approxDegree (1 / 3) G : ℝ) + 2) ^ 28) *
            (certificateComplexity G : ℝ) := by
          gcongr
      _ = (4 * (270000 * (2 : ℝ) ^ 7) ^ 4) *
            (Real.logb 2 (approxDegree (1 / 3) G : ℝ) + 2) ^ 28 *
            (certificateComplexity G : ℝ) := by rw [← hconst]; ring
  exact ⟨G, hNlo, hNhi, hC0_lo, hC_lo, hadeg_lo, hadeg_hi, hUC1_lo, hUC1_hi, hsep_n, hsep_adeg⟩

/-! ### Theorem 1.1 (`thm:main`) and Remark 5.1 (`rem:puzzle`) -/

/-- **Theorem 1.1 (`thm:main`)**: There exist universal positive constants `c₀, c₁, c₂, c₃, C₁, C₂`
such that for arbitrarily large `n` (specifically, every power of two `n = 2^ℓ ≥ 32`), there is
a total Boolean function `G : {0, 1}^N → {0, 1}` with:
* `N = Θ̃(n³)`: `n³ (log₂ n)² ≤ N ≤ 6 n³ (log₂ n)²`,
* `C(G) = Ω(n²)`: `c₀ n² ≤ C(G)`,
* `adeg(G) = Θ̃(√n)`: `c₁ √n ≤ adeg(G) ≤ C₁ √n (log₂ n)⁷`,
* `C(G) = Ω̃(adeg(G)⁴)`: `adeg(G)⁴ ≤ C₂ (log₂(adeg(G)) + 2)²⁸ · C(G)`. -/
theorem main_optimal_separation :
    ∃ (c₀ c₁ C₁ C₂ : ℝ), 0 < c₀ ∧ 0 < c₁ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ n₀ : ℕ, ∃ (n N : ℕ) (G : BooleanFunction N),
        n₀ ≤ n ∧
        (n : ℝ) ^ 3 * (Real.logb 2 (n : ℝ)) ^ 2 ≤ (N : ℝ) ∧
        (N : ℝ) ≤ 6 * (n : ℝ) ^ 3 * (Real.logb 2 (n : ℝ)) ^ 2 ∧
        c₀ * (n : ℝ) ^ 2 ≤ (certificateComplexity G : ℝ) ∧
        c₁ * Real.sqrt (n : ℝ) ≤ (approxDegree (1 / 3) G : ℝ) ∧
        (approxDegree (1 / 3) G : ℝ) ≤ C₁ * Real.sqrt (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 7 ∧
        (approxDegree (1 / 3) G : ℝ) ^ 4 ≤
          C₂ * (Real.logb 2 (approxDegree (1 / 3) G : ℝ) + 2) ^ 28 *
            (certificateComplexity G : ℝ) := by
  refine ⟨1 / 4, 1 / 4, 270000, 4 * (270000 * (2 : ℝ) ^ 7) ^ 4,
    by norm_num, by norm_num, by norm_num, by positivity, fun n₀ ↦ ?_⟩
  let ℓ : ℕ := max 5 n₀
  have hℓ : 5 ≤ ℓ := le_max_left 5 n₀
  have hn0 : n₀ ≤ paramN ℓ := by
    have h1 : n₀ ≤ ℓ := le_max_right 5 n₀
    have h2 : ℓ ≤ 2 ^ ℓ := Nat.le_of_lt Nat.lt_two_pow_self
    exact h1.trans h2
  obtain ⟨G, hNlo, hNhi, _, hC_lo, hadeg_lo, hadeg_hi, _, _, _, hsep_adeg⟩ :=
    optimal_separation_explicit ℓ hℓ
  refine ⟨paramN ℓ, finalArity ℓ, G, hn0, ?_, ?_, ?_, ?_, ?_, hsep_adeg⟩
  · rw [logb_two_paramN]
    exact_mod_cast hNlo
  · rw [logb_two_paramN]
    exact_mod_cast hNhi
  · have hn32 : 32 ≤ paramN ℓ := by
      change 2 ^ 5 ≤ 2 ^ ℓ
      exact Nat.pow_le_pow_right (by norm_num) hℓ
    have h2 : 2 ∣ paramN ℓ * (paramN ℓ - 1) :=
      dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    have hdiv : 2 * (paramN ℓ * (paramN ℓ - 1) / 2) = paramN ℓ * (paramN ℓ - 1) :=
      Nat.mul_div_cancel' h2
    have hnat : (paramN ℓ) ^ 2 ≤ 4 * (paramN ℓ * (paramN ℓ - 1) / 2) := by
      cases hn : paramN ℓ with
      | zero => omega
      | succ m =>
        rw [hn] at hdiv
        have hm : 31 ≤ m := by omega
        simp only [Nat.add_sub_cancel] at hdiv ⊢
        nlinarith
    have hR : ((paramN ℓ : ℝ) ^ 2) ≤ 4 * ((paramN ℓ * (paramN ℓ - 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hCR : ((paramN ℓ * (paramN ℓ - 1) / 2 : ℕ) : ℝ) ≤ (certificateComplexity G : ℝ) := by
      exact_mod_cast hC_lo
    linarith
  · linarith
  · rwa [logb_two_paramN]

/-- **Remark 5.1 (`rem:puzzle`)**: For every `ℓ ≥ 5` (`n = 2^ℓ`), the constructed function `G`
satisfies `UC₁(G) = Θ̃(n)` (`n / 2 ≤ UC₁(G) ≤ 8 n (log₂ n)²`) and the cheat-sheet degree bound
`adeg(G) ≤ Õ(√(UC₁(G)))` (`eq:star`). -/
theorem puzzle_bookkeeping (ℓ : ℕ) (hℓ : 5 ≤ ℓ) :
    ∃ G : BooleanFunction (finalArity ℓ),
      paramN ℓ / 2 ≤ unambiguousOneCertificateComplexity G ∧
      unambiguousOneCertificateComplexity G ≤ 8 * paramN ℓ * ℓ ^ 2 ∧
      (approxDegree (1 / 3) G : ℝ) ≤
        270000 * Real.sqrt 2 * Real.sqrt (unambiguousOneCertificateComplexity G : ℝ) *
          (Real.logb 2 (paramN ℓ : ℝ)) ^ 7 := by
  obtain ⟨G, _, _, _, _, _, hadeg_hi, hUC1_lo, hUC1_hi, _, _⟩ :=
    optimal_separation_explicit ℓ hℓ
  refine ⟨G, hUC1_lo, hUC1_hi, ?_⟩
  have h2even : 2 * (paramN ℓ / 2) = paramN ℓ := by
    change 2 * (2 ^ ℓ / 2) = 2 ^ ℓ
    cases ℓ with
    | zero => omega
    | succ k => simp [pow_succ, Nat.mul_comm]
  have hn_le : (paramN ℓ : ℝ) ≤ 2 * (unambiguousOneCertificateComplexity G : ℝ) := by
    have hnat : paramN ℓ ≤ 2 * unambiguousOneCertificateComplexity G := by omega
    exact_mod_cast hnat
  have hsq : Real.sqrt (paramN ℓ : ℝ) ≤
      Real.sqrt 2 * Real.sqrt (unambiguousOneCertificateComplexity G : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hn_le
  rw [logb_two_paramN]
  have hfac : (0 : ℝ) ≤ 270000 * (ℓ : ℝ) ^ 7 := by positivity
  calc (approxDegree (1 / 3) G : ℝ)
      ≤ 270000 * Real.sqrt (paramN ℓ : ℝ) * (ℓ : ℝ) ^ 7 := hadeg_hi
    _ = 270000 * (ℓ : ℝ) ^ 7 * Real.sqrt (paramN ℓ : ℝ) := by ring
    _ ≤ 270000 * (ℓ : ℝ) ^ 7 *
          (Real.sqrt 2 * Real.sqrt (unambiguousOneCertificateComplexity G : ℝ)) :=
        mul_le_mul_of_nonneg_left hsq hfac
    _ = 270000 * Real.sqrt 2 * Real.sqrt (unambiguousOneCertificateComplexity G : ℝ) *
          (ℓ : ℝ) ^ 7 := by ring

/-! ### Non-degenerate concrete instantiation (`ℓ = 5`, `n = 32`) -/

/-- Non-vacuity witness on the intended domain at `ℓ = 5` (`n = 32`): exhibits a total Boolean
function `G` with `C(G) ≥ 496`, `adeg(G) ≥ 2`, and `UC₁(G) ≥ 16`. -/
theorem separation_witness_32 :
    ∃ G : BooleanFunction (finalArity 5),
      496 ≤ certificateComplexity G ∧
      2 ≤ approxDegree (1 / 3) G ∧
      16 ≤ unambiguousOneCertificateComplexity G := by
  obtain ⟨G, _, _, _, hC_lo, hadeg_lo, _, hUC1_lo, _, _, _⟩ :=
    optimal_separation_explicit 5 (by norm_num)
  have hN32 : paramN 5 = 32 := by decide
  rw [hN32] at hC_lo hadeg_lo hUC1_lo
  refine ⟨G, by simpa using hC_lo, ?_, by simpa using hUC1_lo⟩
  have hgt1 : (1 : ℝ) < (approxDegree (1 / 3) G : ℝ) := by
    have hsq : (4 : ℝ) < Real.sqrt (32 : ℝ) := by
      have : (4 : ℝ) ^ 2 < 32 := by norm_num
      exact (Real.lt_sqrt (by norm_num)).2 this
    linarith
  have hnat : 1 < approxDegree (1 / 3) G := by exact_mod_cast hgt1
  omega

end Papers.arxiv_2608_30351
