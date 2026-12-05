module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Karpov, Klas Markstrom, Soren
   Riis, Bei Zhou, "Improved lower bounds for the maximum size of Condorcet domains",
   arXiv:2601.07336, https://arxiv.org/abs/2601.07336. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07336.Constructions
public import Papers.arxiv_2601_07336.Counterexamples
public import Papers.arxiv_2601_07336.InductiveExtension
public import Papers.arxiv_2601_07336.TableBounds
public import Papers.arxiv_2601_07336.TableBoundsLarge
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Subadditive
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Asymptotic growth-rate lower bounds (Section 7, Proposition 3 & Theorem 1)

Formalization of the asymptotic lower bounds of Section 7 (`main.tex:749-789`):

1. **Proposition 3** (`\label{1/n}`, `main.tex:751-769`): for any `e ∈ {f, h, g_w}` and any fixed
   `k ≥ 1`,
   `((2 * e(k) : ℕ) : ℝ≥0∞) ^ (1 / (k : ℝ)) ≤ liminf_{n → ∞} (e(n) : ℝ≥0∞) ^ (1 / (n : ℝ))`
   (together with the eventual real lower bound for every `c < (2 * e(k)) ^ (1 / k)`), and the
   numerical peak-pit corollary `2.18902` (`main.tex:771-772`).
2. **Theorem 1** (`main.tex:779-787`): via Fishburn's replacement inequality
   `f(n + m - 1) ≥ f(n) f(m)` (`fishburn_replacement_maxCDSize`), Fekete's lemma
   (`Submultiplicative.tendsto_lim`), and our kernel-verified `n = 20` peak-pit domain
   (`3155366 ≤ 3168833 ≤ h(20) ≤ f(20)`), the limit `L = lim_{n → ∞} f(n)^{1/n} ∈ ℝ≥0∞` exists
   and satisfies `2.198139 ≤ L` (and indeed `2.198632 ≤ L`), whence eventually
   `(2.198139 : ℝ) ≤ (f(n) : ℝ) ^ (1 / (n : ℝ))`.

## Main results

* `liminf_rpow_ge_of_supermult`: generic Proposition 3 in `ℝ≥0∞`.
* `liminf_maxCDSize_rpow_ge`, `liminf_maxPeakPitCDSize_rpow_ge`, `liminf_maxWidthCDSize_rpow_ge`:
  Proposition 3 for `f`, `h`, and `g_w`.
* `liminf_maxPeakPitCDSize_ge_paper`: numerical peak-pit growth-rate bound `2.18902`.
* `exists_tendsto_maxCDSize_rpow`: Fekete existence of `lim_{n → ∞} f(n)^{1/n}` in `ℝ≥0∞` with
  `f(k)^{1/(k-1)} ≤ L` for all `k ≥ 2`.
* `asymptotic_lower_bound_maxCDSize`: **Theorem 1** (`lim_{n → ∞} f(n)^{1/n} ≥ 2.198139`).
* `eventually_asymptotic_lower_bound_maxCDSize_real`: eventual real form of Theorem 1.
* `asymptotic_lower_bound_maxCDSize_sharp`: sharper `2.198632` bound from `h(20) ≥ 3168833`.
-/

public section

namespace Papers.arxiv_2601_07336

open Filter Topology
open scoped ENNReal

/-! ### Proposition 3: `liminf_{n → ∞} e(n)^{1/n} ≥ (2 e(k))^{1/k}` -/

section Proposition3

private theorem pow_le_two_mul_of_supermult {e : ℕ → ℕ}
    (hpos : ∀ n, 1 ≤ n → 1 ≤ e n)
    (hsuper : ∀ n m, 1 ≤ n → 1 ≤ m → 2 * e n * e m ≤ e (n + m))
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ n, k ≤ n → (2 * e k) ^ (n / k) ≤ 2 * e n := by
  have hmul : ∀ a, 1 ≤ a → 2 ^ (a - 1) * (e k) ^ a ≤ e (a * k) := by
    intro a ha
    induction a with
    | zero => omega
    | succ a ih =>
      cases a with
      | zero => simp
      | succ a' =>
        have hstep := ih (by omega)
        have h1 : 1 ≤ (a' + 1) * k := Nat.mul_pos (by omega) hk
        have hsup := hsuper ((a' + 1) * k) k h1 hk
        have heq : (a' + 1) * k + k = (a' + 1 + 1) * k := by ring
        rw [heq] at hsup
        calc 2 ^ (a' + 1) * (e k) ^ (a' + 1 + 1)
            = 2 * (2 ^ a' * (e k) ^ (a' + 1)) * e k := by rw [pow_succ, pow_succ]; ring
          _ ≤ 2 * e ((a' + 1) * k) * e k := by
              have := Nat.mul_le_mul_left 2 hstep
              exact Nat.mul_le_mul_right (e k) this
          _ ≤ e ((a' + 1 + 1) * k) := hsup
  intro n hn
  set a := n / k
  set b := n % k
  have ha : 1 ≤ a := Nat.div_pos hn hk
  have hab : a * k + b = n := by
    rw [mul_comm]
    exact Nat.div_add_mod n k
  have hpow_eq : (2 * e k) ^ a = 2 * (2 ^ (a - 1) * (e k) ^ a) := by
    rw [mul_pow, ← mul_assoc, ← pow_succ']
    congr 2
    omega
  by_cases hb : b = 0
  · have hnak : a * k = n := by omega
    rw [hpow_eq, ← hnak]
    exact Nat.mul_le_mul_left 2 (hmul a ha)
  · have hb1 : 1 ≤ b := by omega
    have hsup := hsuper (a * k) b (Nat.mul_pos ha hk) hb1
    rw [hab] at hsup
    have heb : 1 ≤ e b := hpos b hb1
    have h1 : (2 * e k) ^ a ≤ e n := by
      calc (2 * e k) ^ a
          = 2 * (2 ^ (a - 1) * (e k) ^ a) * 1 := by rw [hpow_eq, mul_one]
        _ ≤ 2 * e (a * k) * e b := by
            have := Nat.mul_le_mul_left 2 (hmul a ha)
            exact Nat.mul_le_mul this heb
        _ ≤ e n := hsup
    omega

private theorem tendsto_div_natCast_div (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ ((n / k : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / (k : ℝ))) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hupper : ∀ᶠ n : ℕ in atTop, ((n / k : ℕ) : ℝ) / (n : ℝ) ≤ 1 / (k : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    rw [div_le_div_iff₀ hnpos hkpos, one_mul]
    have hnat : n / k * k ≤ n := Nat.div_mul_le_self n k
    exact_mod_cast hnat
  have hlower : ∀ᶠ n : ℕ in atTop, 1 / (k : ℝ) - 1 / (n : ℝ) ≤ ((n / k : ℕ) : ℝ) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    have hnat : n ≤ n / k * k + k := by
      have h1 : n / k * k + n % k = n := by
        rw [mul_comm]
        exact Nat.div_add_mod n k
      have h2 := Nat.mod_lt n hk
      omega
    have hreal : (n : ℝ) ≤ ((n / k : ℕ) : ℝ) * (k : ℝ) + (k : ℝ) := by exact_mod_cast hnat
    have hdiv : (n : ℝ) - (k : ℝ) ≤ ((n / k : ℕ) : ℝ) * (k : ℝ) := by linarith
    have hkn : (0 : ℝ) < (k : ℝ) * (n : ℝ) := mul_pos hkpos hnpos
    have hstep : ((n : ℝ) - (k : ℝ)) / ((k : ℝ) * (n : ℝ)) ≤ ((n / k : ℕ) : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ hkn hnpos]
      nlinarith
    have hrew : ((n : ℝ) - (k : ℝ)) / ((k : ℝ) * (n : ℝ)) = 1 / (k : ℝ) - 1 / (n : ℝ) := by
      field_simp
    linarith
  have hlow_lim : Tendsto (fun n : ℕ ↦ 1 / (k : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 / (k : ℝ))) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds hlower hupper

private theorem tendsto_lower_seq_real (c : ℝ) (hc : 0 < c) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ c ^ (((n / k : ℕ) : ℝ) / (n : ℝ)) / (2 : ℝ) ^ (1 / (n : ℝ)))
      atTop (𝓝 (c ^ (1 / (k : ℝ)))) := by
  have h1 : Tendsto (fun n : ℕ ↦ c ^ (((n / k : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 (c ^ (1 / (k : ℝ)))) :=
    (Real.continuousAt_const_rpow hc.ne').tendsto.comp (tendsto_div_natCast_div k hk)
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    have h := (Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp h0
    simpa [Function.comp_def] using h
  simpa [Pi.div_def] using h1.div h2 one_ne_zero

private theorem lower_seq_le_rpow {e : ℕ → ℕ}
    (hpos : ∀ n, 1 ≤ n → 1 ≤ e n)
    (hsuper : ∀ n m, 1 ≤ n → 1 ≤ m → 2 * e n * e m ≤ e (n + m))
    {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : k ≤ n) :
    ((2 * e k : ℕ) : ℝ) ^ (((n / k : ℕ) : ℝ) / (n : ℝ)) / (2 : ℝ) ^ (1 / (n : ℝ)) ≤
      (e n : ℝ) ^ (1 / (n : ℝ)) := by
  have hn1 : 1 ≤ n := le_trans hk hn
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
  have hek : 1 ≤ e k := hpos k hk
  have h2ek_pos : (0 : ℝ) < ((2 * e k : ℕ) : ℝ) := by positivity
  have hen_pos : (0 : ℝ) < (e n : ℝ) := Nat.cast_pos.2 (hpos n hn1)
  have hnat : (2 * e k) ^ (n / k) ≤ 2 * e n := pow_le_two_mul_of_supermult hpos hsuper hk n hn
  have hreal : ((2 * e k : ℕ) : ℝ) ^ (n / k) ≤ (2 : ℝ) * (e n : ℝ) := by exact_mod_cast hnat
  have hdiv : ((2 * e k : ℕ) : ℝ) ^ (n / k) / (2 : ℝ) ≤ (e n : ℝ) := by linarith
  have hpow := Real.rpow_le_rpow (by positivity) hdiv (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
  have hlhs : (((2 * e k : ℕ) : ℝ) ^ (n / k) / (2 : ℝ)) ^ (1 / (n : ℝ)) =
      ((2 * e k : ℕ) : ℝ) ^ (((n / k : ℕ) : ℝ) / (n : ℝ)) / (2 : ℝ) ^ (1 / (n : ℝ)) := by
    rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (le_of_lt h2ek_pos), mul_one_div]
  rwa [hlhs] at hpow

/-- **Generic Proposition 3** (`main.tex`, Proposition `\ref{1/n}`): if `e : ℕ → ℕ` satisfies
`1 ≤ e(n)` and `2 * e(n) * e(m) ≤ e(n + m)` for `n, m ≥ 1`, then for every `k ≥ 1`,
`((2 * e(k) : ℕ) : ℝ≥0∞) ^ (1 / k) ≤ liminf_{n → ∞} (e(n) : ℝ≥0∞) ^ (1 / n)`. -/
theorem liminf_rpow_ge_of_supermult {e : ℕ → ℕ}
    (hpos : ∀ n, 1 ≤ n → 1 ≤ e n)
    (hsuper : ∀ n m, 1 ≤ n → 1 ≤ m → 2 * e n * e m ≤ e (n + m))
    {k : ℕ} (hk : 1 ≤ k) :
    ((2 * e k : ℕ) : ℝ≥0∞) ^ (1 / (k : ℝ)) ≤
      Filter.liminf (fun n : ℕ ↦ (e n : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop := by
  have hek : 1 ≤ e k := hpos k hk
  have hcpos : (0 : ℝ) < ((2 * e k : ℕ) : ℝ) := by positivity
  let g : ℕ → ℝ := fun n ↦
    ((2 * e k : ℕ) : ℝ) ^ (((n / k : ℕ) : ℝ) / (n : ℝ)) / (2 : ℝ) ^ (1 / (n : ℝ))
  have hgtend : Tendsto (fun n ↦ ENNReal.ofReal (g n)) atTop
      (𝓝 (ENNReal.ofReal (((2 * e k : ℕ) : ℝ) ^ (1 / (k : ℝ))))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_lower_seq_real _ hcpos k hk)
  have hle : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (g n) ≤ (e n : ℝ≥0∞) ^ (1 / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop k] with n hn
    have hreal := lower_seq_le_rpow hpos hsuper hk hn
    have hnn : (0 : ℝ) ≤ (e n : ℝ) := Nat.cast_nonneg _
    calc ENNReal.ofReal (g n)
        ≤ ENNReal.ofReal ((e n : ℝ) ^ (1 / (n : ℝ))) := ENNReal.ofReal_le_ofReal hreal
      _ = (ENNReal.ofReal (e n : ℝ)) ^ (1 / (n : ℝ)) :=
          (ENNReal.ofReal_rpow_of_nonneg hnn (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))).symm
      _ = (e n : ℝ≥0∞) ^ (1 / (n : ℝ)) := by rw [ENNReal.ofReal_natCast]
  have hlim_eq : ENNReal.ofReal (((2 * e k : ℕ) : ℝ) ^ (1 / (k : ℝ))) =
      ((2 * e k : ℕ) : ℝ≥0∞) ^ (1 / (k : ℝ)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _)
      (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ)), ENNReal.ofReal_natCast]
  rw [← hlim_eq, ← hgtend.liminf_eq]
  exact Filter.liminf_le_liminf hle

/-- Eventual real form of Proposition 3: for any `c < (2 * e(k)) ^ (1 / k)`, eventually
`c ≤ (e(n) : ℝ) ^ (1 / n)`. -/
theorem eventually_rpow_ge_of_supermult_real {e : ℕ → ℕ}
    (hpos : ∀ n, 1 ≤ n → 1 ≤ e n)
    (hsuper : ∀ n m, 1 ≤ n → 1 ≤ m → 2 * e n * e m ≤ e (n + m))
    {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : c < ((2 * e k : ℕ) : ℝ) ^ (1 / (k : ℝ))) :
    ∀ᶠ n : ℕ in atTop, c ≤ (e n : ℝ) ^ (1 / (n : ℝ)) := by
  have hek : 1 ≤ e k := hpos k hk
  have hcpos : (0 : ℝ) < ((2 * e k : ℕ) : ℝ) := by positivity
  have htend := tendsto_lower_seq_real ((2 * e k : ℕ) : ℝ) hcpos k hk
  have hev := htend.eventually (Ioi_mem_nhds hc)
  filter_upwards [hev, eventually_ge_atTop k] with n hgn hn
  exact le_trans (le_of_lt hgn) (lower_seq_le_rpow hpos hsuper hk hn)

/-- **Proposition 3 for `f`** (`main.tex`, Proposition `\ref{1/n}`):
`((2 * f(k) : ℕ) : ℝ≥0∞) ^ (1 / k) ≤ liminf_{n → ∞} f(n)^{1/n}` for all `k ≥ 1`. -/
theorem liminf_maxCDSize_rpow_ge {k : ℕ} (hk : 1 ≤ k) :
    ((2 * maxCDSize k : ℕ) : ℝ≥0∞) ^ (1 / (k : ℝ)) ≤
      Filter.liminf (fun n : ℕ ↦ (maxCDSize n : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop :=
  liminf_rpow_ge_of_supermult (fun n _ ↦ one_le_maxCDSize n)
    (fun _ _ hn hm ↦ supermult_maxCDSize hn hm) hk

/-- **Proposition 3 for `h`** (`main.tex`, Proposition `\ref{1/n}`):
`((2 * h(k) : ℕ) : ℝ≥0∞) ^ (1 / k) ≤ liminf_{n → ∞} h(n)^{1/n}` for all `k ≥ 1`. -/
theorem liminf_maxPeakPitCDSize_rpow_ge {k : ℕ} (hk : 1 ≤ k) :
    ((2 * maxPeakPitCDSize k : ℕ) : ℝ≥0∞) ^ (1 / (k : ℝ)) ≤
      Filter.liminf (fun n : ℕ ↦ (maxPeakPitCDSize n : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop :=
  liminf_rpow_ge_of_supermult (fun n _ ↦ one_le_maxPeakPitCDSize n)
    (fun _ _ hn hm ↦ supermult_maxPeakPitCDSize hn hm) hk

/-- **Proposition 3 for `g_w`** (maximum-width domains, using repaired `S₂ᵐⁱᵈ`):
`((2 * g_w(k) : ℕ) : ℝ≥0∞) ^ (1 / k) ≤ liminf_{n → ∞} g_w(n)^{1/n}` for all `k ≥ 1`. -/
theorem liminf_maxWidthCDSize_rpow_ge {k : ℕ} (hk : 1 ≤ k) :
    ((2 * maxWidthCDSize k : ℕ) : ℝ≥0∞) ^ (1 / (k : ℝ)) ≤
      Filter.liminf (fun n : ℕ ↦ (maxWidthCDSize n : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop :=
  liminf_rpow_ge_of_supermult (fun n _ ↦ one_le_maxWidthCDSize n)
    (fun _ _ hn hm ↦ supermult_maxWidthCDSize hn hm) hk

/-- **Peak-pit numerical growth-rate lower bound (`main.tex:771-772`)**:
`2.18902 ≤ liminf_{n → ∞} h(n)^{1/n}` (and eventually in `ℝ`), witnessed via our kernel-verified
`n = 22` peak-pit domain (`(2 * 15473752)^{1/22} > 2.190196 > 2.18902`). -/
theorem liminf_maxPeakPitCDSize_ge_paper :
    ENNReal.ofReal (2.18902 : ℝ) ≤
      Filter.liminf (fun n : ℕ ↦ (maxPeakPitCDSize n : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop := by
  have h22 : 2 * 15473752 ≤ 2 * maxPeakPitCDSize 22 :=
    Nat.mul_le_mul_left 2 maxPeakPitCDSize_twentyTwo_ge
  have hpow : (2.18902 : ℝ) ^ (22 : ℕ) ≤ ((2 * 15473752 : ℕ) : ℝ) := by norm_num
  have hreal : (2.18902 : ℝ) ≤ ((2 * maxPeakPitCDSize 22 : ℕ) : ℝ) ^ (1 / (22 : ℝ)) := by
    have hle : (2.18902 : ℝ) ^ (22 : ℕ) ≤ ((2 * maxPeakPitCDSize 22 : ℕ) : ℝ) :=
      hpow.trans (by exact_mod_cast h22)
    have hr := Real.rpow_le_rpow (by positivity) hle (by positivity : (0 : ℝ) ≤ 1 / (22 : ℝ))
    have hlhs : ((2.18902 : ℝ) ^ (22 : ℕ)) ^ (1 / (22 : ℝ)) = (2.18902 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rwa [hlhs] at hr
  calc ENNReal.ofReal (2.18902 : ℝ)
      ≤ ENNReal.ofReal (((2 * maxPeakPitCDSize 22 : ℕ) : ℝ) ^ (1 / (22 : ℝ))) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ((2 * maxPeakPitCDSize 22 : ℕ) : ℝ≥0∞) ^ (1 / (22 : ℝ)) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity),
          ENNReal.ofReal_natCast]
    _ ≤ Filter.liminf (fun n : ℕ ↦ (maxPeakPitCDSize n : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop :=
        liminf_maxPeakPitCDSize_rpow_ge (by decide)

theorem eventually_maxPeakPitCDSize_ge_paper_real :
    ∀ᶠ n : ℕ in atTop, (2.18902 : ℝ) ≤ (maxPeakPitCDSize n : ℝ) ^ (1 / (n : ℝ)) := by
  have h22 : 2 * 15473752 ≤ 2 * maxPeakPitCDSize 22 :=
    Nat.mul_le_mul_left 2 maxPeakPitCDSize_twentyTwo_ge
  have hpow : (2.18902 : ℝ) ^ (22 : ℕ) < ((2 * 15473752 : ℕ) : ℝ) := by norm_num
  have hlt : (2.18902 : ℝ) < ((2 * maxPeakPitCDSize 22 : ℕ) : ℝ) ^ (1 / (22 : ℝ)) := by
    have hle : (2.18902 : ℝ) ^ (22 : ℕ) < ((2 * maxPeakPitCDSize 22 : ℕ) : ℝ) :=
      lt_of_lt_of_le hpow (by exact_mod_cast h22)
    have hr := Real.rpow_lt_rpow (by positivity) hle (by positivity : (0 : ℝ) < 1 / (22 : ℝ))
    have hlhs : ((2.18902 : ℝ) ^ (22 : ℕ)) ^ (1 / (22 : ℝ)) = (2.18902 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rwa [hlhs] at hr
  exact eventually_rpow_ge_of_supermult_real (fun n _ ↦ one_le_maxPeakPitCDSize n)
    (fun _ _ hn hm ↦ supermult_maxPeakPitCDSize hn hm) (by decide) hlt

end Proposition3

/-! ### Theorem 1: Fekete limit of `f(n)^{1/n}` and `lim_{n → ∞} f(n)^{1/n} ≥ 2.198139` -/

section Theorem1

private theorem submultiplicative_inv_maxCDSize :
    Submultiplicative (fun k : ℕ ↦ (maxCDSize (k + 1) : ℝ)⁻¹) := by
  intro a b
  have ha : (0 : ℝ) < (maxCDSize (a + 1) : ℝ) := Nat.cast_pos.2 (one_le_maxCDSize (a + 1))
  have hb : (0 : ℝ) < (maxCDSize (b + 1) : ℝ) := Nat.cast_pos.2 (one_le_maxCDSize (b + 1))
  have hrep : maxCDSize (a + 1) * maxCDSize (b + 1) ≤ maxCDSize (a + b + 1) := by
    have h := fishburn_replacement_maxCDSize (n := a + 1) (m := b + 1) (by omega) (by omega)
    have heq : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
    rwa [heq] at h
  have hreal : (maxCDSize (a + 1) : ℝ) * (maxCDSize (b + 1) : ℝ) ≤ (maxCDSize (a + b + 1) : ℝ) := by
    exact_mod_cast hrep
  rw [← mul_inv]
  exact inv_anti₀ (mul_pos ha hb) hreal

/-- **Fekete existence and replacement lower bound (`main.tex:783-785`)**: the limit
`L = lim_{n → ∞} f(n)^{1/n}` exists in `ℝ≥0∞`, and satisfies `f(k)^{1/(k - 1)} ≤ L` for every
`k ≥ 2`. -/
theorem exists_tendsto_maxCDSize_rpow :
    ∃ L : ℝ≥0∞,
      Tendsto (fun n : ℕ ↦ (maxCDSize n : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop (𝓝 L) ∧
      ∀ k, 2 ≤ k → (maxCDSize k : ℝ≥0∞) ^ (1 / ((k - 1 : ℕ) : ℝ)) ≤ L := by
  let u : ℕ → ℝ := fun k ↦ (maxCDSize (k + 1) : ℝ)⁻¹
  have hsub : Submultiplicative u := submultiplicative_inv_maxCDSize
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦ by positivity
  have hu_le1 : ∀ k, u k ≤ 1 := fun k ↦ by
    have h1 : (1 : ℝ) ≤ (maxCDSize (k + 1) : ℝ) := by exact_mod_cast one_le_maxCDSize (k + 1)
    exact inv_le_one_of_one_le₀ h1
  let ℓ : ℝ := hsub.lim
  have htend_u : Tendsto (fun k : ℕ ↦ u k ^ (k : ℝ)⁻¹) atTop (𝓝 ℓ) := hsub.tendsto_lim hu_nn
  have hℓ_nn : 0 ≤ ℓ := by
    refine ge_of_tendsto htend_u ?_
    filter_upwards with k
    exact Real.rpow_nonneg (hu_nn k) _
  -- Shift index `n ↦ n - 1` and adjust exponent `(n - 1)⁻¹ ↦ n⁻¹`.
  have hshift : Tendsto (fun n : ℕ ↦ u (n - 1) ^ ((n - 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 ℓ) :=
    htend_u.comp (tendsto_sub_atTop_nat 1)
  have hratio : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub h0
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [Nat.cast_sub hn, Nat.cast_one]
    field_simp
  have hinv_tend : Tendsto (fun n : ℕ ↦ (maxCDSize n : ℝ)⁻¹ ^ (1 / (n : ℝ))) atTop (𝓝 ℓ) := by
    have hcongr : ∀ᶠ n : ℕ in atTop,
        (u (n - 1) ^ ((n - 1 : ℕ) : ℝ)⁻¹) ^ (((n - 1 : ℕ) : ℝ) / (n : ℝ)) =
          (maxCDSize n : ℝ)⁻¹ ^ (1 / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn1 : n - 1 + 1 = n := by omega
      have hsub_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      rw [← Real.rpow_mul (hu_nn (n - 1))]
      have hexp : ((n - 1 : ℕ) : ℝ)⁻¹ * (((n - 1 : ℕ) : ℝ) / (n : ℝ)) = 1 / (n : ℝ) := by
        field_simp
      rw [hexp]
      simp [u, hn1]
    rcases eq_or_lt_of_le hℓ_nn with h0 | hpos
    · -- `ℓ = 0`: squeeze `0 ≤ a_n ^ ((n-1)/n) ≤ a_n ^ (1/2) → 0`.
      rw [← h0] at hshift ⊢
      have hsqrt : Tendsto (fun n : ℕ ↦ (u (n - 1) ^ ((n - 1 : ℕ) : ℝ)⁻¹) ^ (1 / 2 : ℝ))
          atTop (𝓝 0) := by
        have hc := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0
        have hcomp := hc.comp hshift
        simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using hcomp
      have hlow : ∀ᶠ n : ℕ in atTop, (0 : ℝ) ≤ (maxCDSize n : ℝ)⁻¹ ^ (1 / (n : ℝ)) := by
        filter_upwards with n; positivity
      have hhigh : ∀ᶠ n : ℕ in atTop,
          (maxCDSize n : ℝ)⁻¹ ^ (1 / (n : ℝ)) ≤
            (u (n - 1) ^ ((n - 1 : ℕ) : ℝ)⁻¹) ^ (1 / 2 : ℝ) := by
        filter_upwards [hcongr, eventually_ge_atTop 2] with n heq hn
        rw [← heq]
        have ha_nn : 0 ≤ u (n - 1) ^ ((n - 1 : ℕ) : ℝ)⁻¹ := Real.rpow_nonneg (hu_nn _) _
        have ha_le1 : u (n - 1) ^ ((n - 1 : ℕ) : ℝ)⁻¹ ≤ 1 :=
          Real.rpow_le_one (hu_nn _) (hu_le1 _) (by positivity)
        have hhalf : (1 / 2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
          have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
          rw [div_le_div_iff₀ (by norm_num) hnpos, one_mul]
          have h2 : n ≤ (n - 1) * 2 := by omega
          exact_mod_cast h2
        rcases eq_or_lt_of_le ha_nn with ha0 | hapos
        · rw [← ha0, Real.zero_rpow (by positivity), Real.zero_rpow (by norm_num)]
        · exact Real.rpow_le_rpow_of_exponent_ge hapos ha_le1 hhalf
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt hlow hhigh
    · -- `0 < ℓ`: apply continuity of `rpow` at `(ℓ, 1)`.
      have hpair : Tendsto (fun n : ℕ ↦
          (u (n - 1) ^ ((n - 1 : ℕ) : ℝ)⁻¹, ((n - 1 : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 (ℓ, 1)) :=
        hshift.prodMk_nhds hratio
      have hcomp := (Real.continuousAt_rpow (ℓ, 1) (Or.inl hpos.ne')).tendsto.comp hpair
      rw [Real.rpow_one] at hcomp
      exact hcomp.congr' hcongr
  -- Invert in `ℝ≥0∞` (continuous everywhere including `0⁻¹ = ⊤`).
  refine ⟨(ENNReal.ofReal ℓ)⁻¹, ?_, ?_⟩
  · have htend_enn : Tendsto
        (fun n : ℕ ↦ (ENNReal.ofReal ((maxCDSize n : ℝ)⁻¹ ^ (1 / (n : ℝ))))⁻¹)
        atTop (𝓝 (ENNReal.ofReal ℓ)⁻¹) :=
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hinv_tend).inv
    refine htend_enn.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hfpos : (0 : ℝ) < (maxCDSize n : ℝ) := Nat.cast_pos.2 (one_le_maxCDSize n)
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ENNReal.ofReal_inv_of_pos hfpos, ENNReal.ofReal_natCast, ENNReal.inv_rpow, inv_inv]
  · intro k hk
    have hkne : k - 1 ≠ 0 := by omega
    have hle : ℓ ≤ u (k - 1) ^ ((k - 1 : ℕ) : ℝ)⁻¹ := hsub.lim_le_rpow hu_nn hkne
    have hk1 : k - 1 + 1 = k := by omega
    have hfkpos : (0 : ℝ) < (maxCDSize k : ℝ) := Nat.cast_pos.2 (one_le_maxCDSize k)
    have hle' : ℓ ≤ (maxCDSize k : ℝ)⁻¹ ^ (1 / ((k - 1 : ℕ) : ℝ)) := by
      simpa [u, hk1, one_div] using hle
    have henn : ENNReal.ofReal ℓ ≤ ENNReal.ofReal ((maxCDSize k : ℝ)⁻¹ ^ (1 / ((k - 1 : ℕ) : ℝ))) :=
      ENNReal.ofReal_le_ofReal hle'
    have hinv_le := ENNReal.inv_le_inv.2 henn
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ENNReal.ofReal_inv_of_pos hfkpos, ENNReal.ofReal_natCast, ENNReal.inv_rpow, inv_inv]
      at hinv_le
    exact hinv_le

/-- **Theorem 1** (`main.tex:779-787`): the limit `L = lim_{n → ∞} f(n)^{1/n}` exists in `ℝ≥0∞`
and satisfies `2.198139 ≤ L`. -/
theorem asymptotic_lower_bound_maxCDSize :
    ∃ L : ℝ≥0∞,
      Tendsto (fun n : ℕ ↦ (maxCDSize n : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop (𝓝 L) ∧
      ENNReal.ofReal (2.198139 : ℝ) ≤ L := by
  obtain ⟨L, hL, hbound⟩ := exists_tendsto_maxCDSize_rpow
  refine ⟨L, hL, ?_⟩
  have h20 : (3155366 : ℝ) ≤ (maxCDSize 20 : ℝ) := by exact_mod_cast maxCDSize_twenty_ge_paper
  have hpow : (2.198139 : ℝ) ^ (19 : ℕ) ≤ (3155366 : ℝ) := by norm_num
  have hreal : (2.198139 : ℝ) ≤ (maxCDSize 20 : ℝ) ^ (1 / (19 : ℝ)) := by
    have hr := Real.rpow_le_rpow (by positivity) (hpow.trans h20)
      (by positivity : (0 : ℝ) ≤ 1 / (19 : ℝ))
    have hlhs : ((2.198139 : ℝ) ^ (19 : ℕ)) ^ (1 / (19 : ℝ)) = (2.198139 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rwa [hlhs] at hr
  calc ENNReal.ofReal (2.198139 : ℝ)
      ≤ ENNReal.ofReal ((maxCDSize 20 : ℝ) ^ (1 / (19 : ℝ))) := ENNReal.ofReal_le_ofReal hreal
    _ = (maxCDSize 20 : ℝ≥0∞) ^ (1 / ((20 - 1 : ℕ) : ℝ)) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity),
          ENNReal.ofReal_natCast]
        norm_num
    _ ≤ L := hbound 20 (by decide)

/-- **Eventual real form of Theorem 1**: eventually `(2.198139 : ℝ) ≤ (f(n) : ℝ) ^ (1 / n)`. -/
theorem eventually_asymptotic_lower_bound_maxCDSize_real :
    ∀ᶠ n : ℕ in atTop, (2.198139 : ℝ) ≤ (maxCDSize n : ℝ) ^ (1 / (n : ℝ)) := by
  obtain ⟨L, hL, hbound⟩ := exists_tendsto_maxCDSize_rpow
  have h20 : (3155366 : ℝ) ≤ (maxCDSize 20 : ℝ) := by exact_mod_cast maxCDSize_twenty_ge_paper
  have hpow : (2.198139 : ℝ) ^ (19 : ℕ) < (3155366 : ℝ) := by norm_num
  have hlt : (2.198139 : ℝ) < (maxCDSize 20 : ℝ) ^ (1 / (19 : ℝ)) := by
    have hr := Real.rpow_lt_rpow (by positivity) (lt_of_lt_of_le hpow h20)
      (by positivity : (0 : ℝ) < 1 / (19 : ℝ))
    have hlhs : ((2.198139 : ℝ) ^ (19 : ℕ)) ^ (1 / (19 : ℝ)) = (2.198139 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rwa [hlhs] at hr
  have hLgt : ENNReal.ofReal (2.198139 : ℝ) < L := by
    have h1 : ENNReal.ofReal (2.198139 : ℝ) <
        ENNReal.ofReal ((maxCDSize 20 : ℝ) ^ (1 / (19 : ℝ))) :=
      ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.2 hlt
    have h2 : ENNReal.ofReal ((maxCDSize 20 : ℝ) ^ (1 / (19 : ℝ))) =
        (maxCDSize 20 : ℝ≥0∞) ^ (1 / ((20 - 1 : ℕ) : ℝ)) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity),
        ENNReal.ofReal_natCast]
      norm_num
    exact lt_of_lt_of_le (h2 ▸ h1) (hbound 20 (by decide))
  have hev := hL.eventually (Ioi_mem_nhds hLgt)
  filter_upwards [hev] with n hn
  have hle : ENNReal.ofReal (2.198139 : ℝ) ≤
      ENNReal.ofReal ((maxCDSize n : ℝ) ^ (1 / (n : ℝ))) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity),
      ENNReal.ofReal_natCast]
    exact le_of_lt hn
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle

/-- **Sharper Theorem 1 bound** using our kernel-verified `n = 20` peak-pit domain of size
`3,168,833` (`3168833^{1/19} = 2.1986323… > 2.198632`). -/
theorem asymptotic_lower_bound_maxCDSize_sharp :
    ∃ L : ℝ≥0∞,
      Tendsto (fun n : ℕ ↦ (maxCDSize n : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop (𝓝 L) ∧
      ENNReal.ofReal (2.198632 : ℝ) ≤ L := by
  obtain ⟨L, hL, hbound⟩ := exists_tendsto_maxCDSize_rpow
  refine ⟨L, hL, ?_⟩
  have h20 : (3168833 : ℝ) ≤ (maxCDSize 20 : ℝ) := by exact_mod_cast maxCDSize_twenty_ge
  have hpow : (2.198632 : ℝ) ^ (19 : ℕ) ≤ (3168833 : ℝ) := by norm_num
  have hreal : (2.198632 : ℝ) ≤ (maxCDSize 20 : ℝ) ^ (1 / (19 : ℝ)) := by
    have hr := Real.rpow_le_rpow (by positivity) (hpow.trans h20)
      (by positivity : (0 : ℝ) ≤ 1 / (19 : ℝ))
    have hlhs : ((2.198632 : ℝ) ^ (19 : ℕ)) ^ (1 / (19 : ℝ)) = (2.198632 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rwa [hlhs] at hr
  calc ENNReal.ofReal (2.198632 : ℝ)
      ≤ ENNReal.ofReal ((maxCDSize 20 : ℝ) ^ (1 / (19 : ℝ))) := ENNReal.ofReal_le_ofReal hreal
    _ = (maxCDSize 20 : ℝ≥0∞) ^ (1 / ((20 - 1 : ℕ) : ℝ)) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity),
          ENNReal.ofReal_natCast]
        norm_num
    _ ≤ L := hbound 20 (by decide)

end Theorem1

/-! ### Non-degenerate joint-hypothesis non-vacuity witnesses -/

section NonVacuity

/-- Non-degenerate witness that the hypotheses of the domain-subclass, abundance, and construction
theorems are jointly satisfiable on `Fin 4` (`|F₄| ≥ 8`, peak-pit, max-width, copious, ample). -/
theorem witness_fishburn4_joint :
    IsPeakPitDomain (fishburnDomain 4) ∧
    HasMaxWidth (fishburnDomain 4) ∧
    IsCopious (fishburnDomain 4) ∧
    IsAmple (fishburnDomain 4) ∧
    (∀ k ≤ 4, IsAbundant (constructionS2Mid (fishburnDomain 4) (fishburnDomain 4))
      k (2 ^ (k - 1))) :=
  ⟨isPeakPitDomain_fishburnDomain 4,
   hasMaxWidth_fishburnDomain 4,
   isCopious_iff.2 (isAbundant_fishburnDomain_four 3 (by decide)),
   isAmple_iff.2 (isAbundant_fishburnDomain_four 2 (by decide)),
   isAbundant_constructionS2Mid isAbundant_fishburnDomain_four isAbundant_fishburnDomain_four⟩

/-- Non-degenerate witness that the inductive-extension compatibility and completion predicates
(`AreCompatibleOmit`, `IsCompletionOf`, `unassignedTriples`) are jointly satisfiable on `Fin 5`. -/
theorem witness_inductiveExtension_joint :
    AreCompatibleOmit (fishburnAssignment 4) (fishburnAssignment 4)
      (1 : Fin 4).castSucc (1 : Fin 4).succ ∧
    (unassignedTriples (mergeCompatibleOmit (fishburnAssignment 4) (fishburnAssignment 4)
      (1 : Fin 4).castSucc (1 : Fin 4).succ)).ncard = 3 :=
  ⟨areCompatibleOmit_adjacent_self (fishburnAssignment 4) 1,
   ncard_unassignedTriples_mergeCompatibleOmit (fishburnAssignment 4) (fishburnAssignment 4)
     (by decide)⟩

end NonVacuity

end Papers.arxiv_2601_07336
