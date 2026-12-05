module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Allagan, "Exact Dominion of the
   Prism Graph: Enumeration by Congruence Class via Cyclic Words", arXiv:2601.03488,
   https://arxiv.org/abs/2601.03488. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2601_03488.Defs
public import Papers.arxiv_2601_03488.DominationAndMod0
public import Papers.arxiv_2601_03488.OddCase
public import Papers.arxiv_2601_03488.FlexibilityDefs
public import Papers.arxiv_2601_03488.SmallCases
public import Papers.arxiv_2601_03488.ModTwoCount

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Flexibility Trichotomy, Asymptotics, Equilibrium, and Decimal Enclosures

Formalizes the prism-graph flexibility trichotomy,
unboundedness of dominion density, the $G_8$ equilibrium point, and the certified 3-decimal
enclosures for $L_3 = P_3 \square P_2$ and $\Pr_3 = C_3 \square P_2$ from Sections 4.1, 4.3, and
5 of Julian Allagan, *"Exact Dominion of the Prism Graph: Enumeration by Congruence Class via
Cyclic Words"* (`arXiv:2601.03488`). Standard Lean axioms only.

## Main declarations

- **Congruence regime filters**: `lMod0`, `lOdd`, `lMod2`, and `NeBot` instances.
- **Part (i) ($n \equiv 0 \pmod 4$) and Erratum 1**: `obs_trichotomy_mod0_counterexample`,
  `obs_trichotomy_mod0_counterexample_four_mul`, exact formulas (`*_prismGraph_of_mod_zero`), and
  limits along `lMod0`.
- **Part (ii) (odd $n \ge 5$) and Erratum 2**: `obs_trichotomy_odd_three_counterexample`, exact
  formulas (`*_prismGraph_of_odd`), asymptotics, and limits along `lOdd`.
- **Part (iii) ($n \equiv 2 \pmod 4$, $n \ge 10$)**: exact formulas (`*_prismGraph_of_mod_two`),
  asymptotics, and limits along `lMod2`.
- **Bundled trichotomy and Section 4–5 results**: `obs_flexibility_trichotomy`,
  `dominionDensity_unbounded`, `prism8_equilibrium_point`, `ladder3_prism3_decimal_bounds`.

## Source correspondence

- `obs_flexibility_trichotomy`: Observation `\label{obs:flexibility-trichotomy}`
  (`0_Main.tex:771-793`).
- `dominionDensity_unbounded`: Section 4.1 (`0_Main.tex:767-769`).
- `ladder3_prism3_decimal_bounds`: Section 4.3 (`\label{subsec:small-cases}`,
  `0_Main.tex:876-907`).
- `prism8_equilibrium_point`: Section 5 (`0_Main.tex:954-955`).

## Formalization Notes

- **Erratum 1 (`0_Main.tex:776`)**: Observation `\label{obs:flexibility-trichotomy}`(i) states
  $\eta(G_n) = 2/n$ for $n \equiv 0 \pmod 4$. Since $\gamma(G_n) = n/2$ and $\zeta(G_n) = 4$,
  $\eta(G_n) = (\log_2 4)/(n/2) = 4/n \neq 2/n$ (`obs_trichotomy_mod0_counterexample`,
  `obs_trichotomy_mod0_counterexample_four_mul`).
- **Erratum 2 (`0_Main.tex:780-784`)**: Observation `\label{obs:flexibility-trichotomy}`(ii)
  omits the lower bound $n \ge 5$ on odd $n$: at $n = 3$, $\gamma(G_3) = 2$ holds, but
  $\zeta(G_3) = 9 \neq 2 \cdot 3$, $\rho(G_3) = 3/2 \neq 1$, $\eta(G_3) = \log_2 3$, and
  $\mathcal{E}(G_3) = 3$ (`obs_trichotomy_odd_three_counterexample`). The stated formulas and
  asymptotics hold for all odd $n \ge 5$.
-/

public section

namespace Papers.arxiv_2601_03488

open SimpleGraph
open scoped Asymptotics

/-! ### 1. Congruence Regime Filters -/

section RegimeFilters

/-- Filter along prism sizes $n \equiv 0 \pmod 4$ with $n \ge 4$. -/
@[expose] def lMod0 : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {n : ℕ | 4 ≤ n ∧ n % 4 = 0}

lemma lMod0_def : lMod0 = Filter.atTop ⊓ Filter.principal {n : ℕ | 4 ≤ n ∧ n % 4 = 0} := rfl

instance instNeBotLMod0 : lMod0.NeBot := by
  rw [lMod0_def, Filter.inf_principal_neBot_iff]
  refine fun s hs ↦ ?_
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hs
  exact ⟨4 * (N + 1), hN _ (by omega), ⟨by omega, by omega⟩⟩

private lemma eventually_lMod0 : ∀ᶠ n in lMod0, 4 ≤ n ∧ n % 4 = 0 :=
  Filter.mem_inf_of_right (Filter.mem_principal_self _)

/-- Filter along odd prism sizes $n \ge 5$. -/
@[expose] def lOdd : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {n : ℕ | 5 ≤ n ∧ n % 2 = 1}

lemma lOdd_def : lOdd = Filter.atTop ⊓ Filter.principal {n : ℕ | 5 ≤ n ∧ n % 2 = 1} := rfl

instance instNeBotLOdd : lOdd.NeBot := by
  rw [lOdd_def, Filter.inf_principal_neBot_iff]
  refine fun s hs ↦ ?_
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hs
  exact ⟨2 * (N + 3) + 1, hN _ (by omega), ⟨by omega, by omega⟩⟩

private lemma eventually_lOdd : ∀ᶠ n in lOdd, 5 ≤ n ∧ n % 2 = 1 :=
  Filter.mem_inf_of_right (Filter.mem_principal_self _)

/-- Filter along prism sizes $n \equiv 2 \pmod 4$ with $n \ge 10$. -/
@[expose] def lMod2 : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {n : ℕ | 10 ≤ n ∧ n % 4 = 2}

lemma lMod2_def : lMod2 = Filter.atTop ⊓ Filter.principal {n : ℕ | 10 ≤ n ∧ n % 4 = 2} := rfl

instance instNeBotLMod2 : lMod2.NeBot := by
  rw [lMod2_def, Filter.inf_principal_neBot_iff]
  refine fun s hs ↦ ?_
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hs
  exact ⟨4 * (N + 3) + 2, hN _ (by omega), ⟨by omega, by omega⟩⟩

private lemma eventually_lMod2 : ∀ᶠ n in lMod2, 10 ≤ n ∧ n % 4 = 2 :=
  Filter.mem_inf_of_right (Filter.mem_principal_self _)

end RegimeFilters

/-! ### 2. Part (i): $n \equiv 0 \pmod 4$ and Erratum 1 -/

section ModZeroTrichotomy

private lemma logb_two_four : Real.logb 2 4 = 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]
  norm_num

/-- Domination number of $G_n$ for $n \ge 4$ with $n \equiv 0 \pmod 4$: $\gamma(G_n) = n / 2$. -/
theorem dominationNumber_prismGraph_of_mod_zero {n : ℕ} (hn : 4 ≤ n) (hmod : n % 4 = 0) :
    (prismGraph n).dominationNumber = n / 2 := by
  rw [dominationNumber_prismGraph (by omega)]
  simp [hmod]

/-- Dominion of $G_n$ for $n \ge 4$ with $n \equiv 0 \pmod 4$: $\zeta(G_n) = 4$. -/
theorem dominion_prismGraph_of_mod_zero {n : ℕ} (hn : 4 ≤ n) (hmod : n % 4 = 0) :
    dominion (prismGraph n) = 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k := ⟨n / 4, by omega⟩
  exact dominion_prismGraph_mod_zero (by omega : 1 ≤ k)

/-- Exact logarithmic flexibility for $n \equiv 0 \pmod 4$ ($n \ge 4$): $\eta(G_n) = 4 / n$
(correcting `2 / n` in `0_Main.tex:776`). -/
theorem eta_prismGraph_of_mod_zero {n : ℕ} (hn : 4 ≤ n) (hmod : n % 4 = 0) :
    eta (prismGraph n) = 4 / (n : ℝ) := by
  have h2 : 2 * (n / 2) = n := by omega
  have h2r : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [eta_def, dominion_prismGraph_of_mod_zero hn hmod,
    dominationNumber_prismGraph_of_mod_zero hn hmod]
  norm_num only
  rw [logb_two_four]
  have hhalf : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by linarith
  rw [hhalf]
  field_simp
  norm_num

/-- Exact multiplicative flexibility base for $n \equiv 0 \pmod 4$ ($n \ge 4$):
$\mathcal{E}(G_n) = 4^{2/n}$. -/
theorem flexibilityBase_prismGraph_of_mod_zero {n : ℕ} (hn : 4 ≤ n) (hmod : n % 4 = 0) :
    flexibilityBase (prismGraph n) = (4 : ℝ) ^ ((2 : ℝ) / (n : ℝ)) := by
  have h2 : 2 * (n / 2) = n := by omega
  have h2r : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h2
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [flexibilityBase_def, dominion_prismGraph_of_mod_zero hn hmod,
    dominationNumber_prismGraph_of_mod_zero hn hmod]
  norm_num only
  have hhalf : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by linarith
  rw [hhalf]
  congr 1
  field_simp

/-- Exact dominion density for $n \equiv 0 \pmod 4$ ($n \ge 4$): $\rho(G_n) = 2 / n$. -/
theorem dominionDensity_prismGraph_of_mod_zero {n : ℕ} (hn : 4 ≤ n) (hmod : n % 4 = 0) :
    dominionDensity (prismGraph n) = 2 / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [dominionDensity_def, dominion_prismGraph_of_mod_zero hn hmod, card_prismGraph_verts]
  push_cast
  field_simp
  norm_num

/-- **Erratum 1 counterexample (`0_Main.tex:776`)** under the standing hypothesis $n \ge 3$ and
$n \equiv 0 \pmod 4$: $\eta(G_n) = 4/n \neq 2/n$. -/
theorem obs_trichotomy_mod0_counterexample {n : ℕ} (hn : 3 ≤ n) (hmod : n % 4 = 0) :
    eta (prismGraph n) ≠ 2 / (n : ℝ) := by
  have hn4 : 4 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [eta_prismGraph_of_mod_zero hn4 hmod]
  intro heq
  have h42 : (4 : ℝ) = 2 := by
    have := congrArg (fun x ↦ x * (n : ℝ)) heq
    field_simp at this
    exact this
  norm_num at h42

/-- **Erratum 1 counterexample (`0_Main.tex:776`)** in parameterized form $n = 4k$ ($k \ge 1$):
$\eta(G_{4k}) \neq 2 / (4k)$. -/
theorem obs_trichotomy_mod0_counterexample_four_mul {k : ℕ} (hk : 1 ≤ k) :
    eta (prismGraph (4 * k)) ≠ 2 / ((4 * k : ℕ) : ℝ) :=
  obs_trichotomy_mod0_counterexample (by omega) (by omega)

/-- Limit of $\eta(G_n)$ along $n \equiv 0 \pmod 4$: $\eta(G_n) \to 0$. -/
theorem tendsto_eta_lMod0 : Filter.Tendsto (fun n ↦ eta (prismGraph n)) lMod0 (nhds 0) := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (4 : ℝ) / (n : ℝ)) lMod0 (nhds 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mono_left inf_le_left
  refine hlim.congr' ?_
  filter_upwards [eventually_lMod0] with n hn
  exact (eta_prismGraph_of_mod_zero hn.1 hn.2).symm

/-- Limit of $\mathcal{E}(G_n)$ along $n \equiv 0 \pmod 4$: $\mathcal{E}(G_n) \to 1$. -/
theorem tendsto_flexibilityBase_lMod0 :
    Filter.Tendsto (fun n ↦ flexibilityBase (prismGraph n)) lMod0 (nhds 1) := by
  have hexp : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) lMod0 (nhds 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mono_left inf_le_left
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (4 : ℝ) ^ ((2 : ℝ) / (n : ℝ))) lMod0 (nhds 1) := by
    have hcont : Filter.Tendsto (fun x : ℝ ↦ (4 : ℝ) ^ x) (nhds 0) (nhds 1) := by
      have h0 := (Real.continuous_const_rpow (a := (4 : ℝ)) (by norm_num)).tendsto 0
      simpa [Real.rpow_zero] using h0
    exact hcont.comp hexp
  refine hpow.congr' ?_
  filter_upwards [eventually_lMod0] with n hn
  exact (flexibilityBase_prismGraph_of_mod_zero hn.1 hn.2).symm

/-- Limit of $\rho(G_n)$ along $n \equiv 0 \pmod 4$: $\rho(G_n) \to 0$. -/
theorem tendsto_dominionDensity_lMod0 :
    Filter.Tendsto (fun n ↦ dominionDensity (prismGraph n)) lMod0 (nhds 0) := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) lMod0 (nhds 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mono_left inf_le_left
  refine hlim.congr' ?_
  filter_upwards [eventually_lMod0] with n hn
  exact (dominionDensity_prismGraph_of_mod_zero hn.1 hn.2).symm

end ModZeroTrichotomy

/-! ### 3. Part (ii): Odd $n \ge 5$ and Erratum 2 at $n = 3$ -/

section OddTrichotomy

/-- **Erratum 2 counterexample (`0_Main.tex:780-784`)**: Observation
`\ref{obs:flexibility-trichotomy}`(ii) omits $n \ge 5$, failing at $n = 3$ where
$\gamma(G_3) = 2$ holds, yet $\zeta(G_3) = 9 \neq 2 \cdot 3$, $\rho(G_3) = 3/2 \neq 1$,
$\eta(G_3) = \log_2 3$, and $\mathcal{E}(G_3) = 3$. -/
theorem obs_trichotomy_odd_three_counterexample :
    (prismGraph 3).dominationNumber = 2 ∧
      dominion (prismGraph 3) = 9 ∧
      dominion (prismGraph 3) ≠ 2 * 3 ∧
      dominionDensity (prismGraph 3) = (3 : ℝ) / 2 ∧
      dominionDensity (prismGraph 3) ≠ 1 ∧
      eta (prismGraph 3) = Real.logb 2 3 ∧
      flexibilityBase (prismGraph 3) = 3 := by
  refine ⟨dominationNumber_prismGraph_three, dominion_prismGraph_three, ?_,
    dominionDensity_prismGraph_three, ?_, eta_prismGraph_three_eq_logb_three,
    flexibilityBase_prismGraph_three⟩
  · rw [dominion_prismGraph_three]; decide
  · rw [dominionDensity_prismGraph_three]; norm_num

/-- Domination number of $G_n$ for odd $n \ge 5$: $\gamma(G_n) = (n + 1) / 2$. -/
theorem dominationNumber_prismGraph_of_odd {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1) :
    (prismGraph n).dominationNumber = (n + 1) / 2 := by
  have hm0 : n % 4 ≠ 0 := by omega
  have hm2 : n % 4 ≠ 2 := by omega
  rw [dominationNumber_prismGraph (by omega)]
  simp [hm0, hm2]

/-- Dominion of $G_n$ for odd $n \ge 5$: $\zeta(G_n) = 2n$. -/
theorem dominion_prismGraph_of_odd {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1) :
    dominion (prismGraph n) = 2 * n :=
  dominion_prismGraph_odd hn hodd

/-- Exact logarithmic flexibility for odd $n \ge 5$:
$\eta(G_n) = 2 \log_2(2n) / (n + 1)$. -/
theorem eta_prismGraph_of_odd {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1) :
    eta (prismGraph n) = 2 * Real.logb 2 (2 * (n : ℝ)) / ((n : ℝ) + 1) := by
  have h2 : 2 * ((n + 1) / 2) = n + 1 := by omega
  have h2r : (2 : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) = (n : ℝ) + 1 := by exact_mod_cast h2
  have hhalf : (((n + 1) / 2 : ℕ) : ℝ) = ((n : ℝ) + 1) / 2 := by linarith
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [eta_def, dominion_prismGraph_of_odd hn hodd, dominationNumber_prismGraph_of_odd hn hodd]
  push_cast
  rw [hhalf]
  field_simp

/-- Exact multiplicative flexibility base for odd $n \ge 5$:
$\mathcal{E}(G_n) = (2n)^{2/(n+1)}$. -/
theorem flexibilityBase_prismGraph_of_odd {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1) :
    flexibilityBase (prismGraph n) = (2 * (n : ℝ)) ^ ((2 : ℝ) / ((n : ℝ) + 1)) := by
  have h2 : 2 * ((n + 1) / 2) = n + 1 := by omega
  have h2r : (2 : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) = (n : ℝ) + 1 := by exact_mod_cast h2
  have hhalf : (((n + 1) / 2 : ℕ) : ℝ) = ((n : ℝ) + 1) / 2 := by linarith
  rw [flexibilityBase_def, dominion_prismGraph_of_odd hn hodd,
    dominationNumber_prismGraph_of_odd hn hodd]
  push_cast
  rw [hhalf, one_div_div]

/-- Exact dominion density for odd $n \ge 5$: $\rho(G_n) = 1$. -/
theorem dominionDensity_prismGraph_of_odd {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1) :
    dominionDensity (prismGraph n) = 1 := by
  have hne : (2 * (n : ℝ)) ≠ 0 := by positivity
  rw [dominionDensity_def, dominion_prismGraph_of_odd hn hodd, card_prismGraph_verts]
  push_cast
  exact div_self hne

/-- Asymptotic equivalence $\eta(G_n) \sim 2 \log_2(n) / n$ along odd $n \ge 5$. -/
theorem eta_isEquivalent_lOdd :
    (fun n ↦ eta (prismGraph n)) ~[lOdd] (fun n ↦ 2 * Real.logb 2 (n : ℝ) / (n : ℝ)) := by
  have hratio : Filter.Tendsto
      (fun x : ℝ ↦ (2 * Real.logb 2 (2 * x) / (x + 1)) / (2 * Real.logb 2 x / x))
      Filter.atTop (nhds 1) := by
    have hlog : Filter.Tendsto (fun x : ℝ ↦ 1 / Real.logb 2 x + 1) Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun x : ℝ ↦ (1 : ℝ) / Real.logb 2 x) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_logb_atTop (b := 2) (by norm_num))
      simpa using h0.add tendsto_const_nhds
    have hrat : Filter.Tendsto (fun x : ℝ ↦ (1 : ℝ) / (1 + 1 / x)) Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun x : ℝ ↦ (1 : ℝ) / x) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop Filter.tendsto_id
      have h1 : Filter.Tendsto (fun x : ℝ ↦ 1 + (1 : ℝ) / x) Filter.atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
      simpa [one_div] using h1.inv₀ one_ne_zero
    have hmul : Filter.Tendsto
        (fun x : ℝ ↦ (1 / Real.logb 2 x + 1) * (1 / (1 + 1 / x))) Filter.atTop (nhds 1) := by
      simpa using hlog.mul hrat
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    have hx_ne : x ≠ 0 := by linarith
    have hx1_ne : x + 1 ≠ 0 := by linarith
    have hlog_ne : Real.logb 2 x ≠ 0 :=
      Real.logb_ne_zero_of_pos_of_ne_one (by norm_num) (by linarith) hx.ne'
    rw [Real.logb_mul (by norm_num) hx_ne, Real.logb_self_eq_one (by norm_num)]
    field_simp
  have hequivR :
      (fun x : ℝ ↦ 2 * Real.logb 2 (2 * x) / (x + 1)) ~[Filter.atTop]
        (fun x : ℝ ↦ 2 * Real.logb 2 x / x) :=
    Asymptotics.isEquivalent_of_tendsto_one hratio
  have hequivN :
      (fun n : ℕ ↦ 2 * Real.logb 2 (2 * (n : ℝ)) / ((n : ℝ) + 1)) ~[lOdd]
        (fun n : ℕ ↦ 2 * Real.logb 2 (n : ℝ) / (n : ℝ)) :=
    (hequivR.comp_tendsto tendsto_natCast_atTop_atTop).mono inf_le_left
  refine hequivN.congr_left ?_
  filter_upwards [eventually_lOdd] with n hn
  exact (eta_prismGraph_of_odd hn.1 hn.2).symm

/-- Limit of $\eta(G_n)$ along odd $n \ge 5$: $\eta(G_n) \to 0$. -/
theorem tendsto_eta_lOdd : Filter.Tendsto (fun n ↦ eta (prismGraph n)) lOdd (nhds 0) := by
  have hlog : Filter.Tendsto (fun x : ℝ ↦ Real.logb 2 x / x) Filter.atTop (nhds 0) :=
    (Real.isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero
  have hlim : Filter.Tendsto (fun n : ℕ ↦ 2 * Real.logb 2 (n : ℝ) / (n : ℝ)) lOdd (nhds 0) := by
    have h2 : Filter.Tendsto (fun x : ℝ ↦ 2 * Real.logb 2 x / x) Filter.atTop (nhds 0) := by
      simpa [mul_div_assoc] using tendsto_const_nhds.mul hlog
    exact (h2.comp tendsto_natCast_atTop_atTop).mono_left inf_le_left
  exact (eta_isEquivalent_lOdd.symm.tendsto_nhds hlim)

private lemma tendsto_rpow_two_div_add_one :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / ((n : ℝ) + 1))) lOdd (nhds 1) := by
  have hr : Filter.Tendsto (fun x : ℝ ↦ x ^ ((2 : ℝ) / (x + 1))) Filter.atTop (nhds 1) := by
    simpa [one_mul] using tendsto_rpow_div_mul_add 2 1 1 (by norm_num)
  exact (hr.comp tendsto_natCast_atTop_atTop).mono_left inf_le_left

/-- Limit of $\mathcal{E}(G_n)$ along odd $n \ge 5$: $\mathcal{E}(G_n) \to 1$. -/
theorem tendsto_flexibilityBase_lOdd :
    Filter.Tendsto (fun n ↦ flexibilityBase (prismGraph n)) lOdd (nhds 1) := by
  have hexp : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 1)) lOdd (nhds 0) :=
    (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mono_left inf_le_left
  have h2pow :
      Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ ((2 : ℝ) / ((n : ℝ) + 1))) lOdd (nhds 1) := by
    have hcont : Filter.Tendsto (fun x : ℝ ↦ (2 : ℝ) ^ x) (nhds 0) (nhds 1) := by
      have h0 := (Real.continuous_const_rpow (a := (2 : ℝ)) (by norm_num)).tendsto 0
      simpa [Real.rpow_zero] using h0
    exact hcont.comp hexp
  have hprod : Filter.Tendsto
      (fun n : ℕ ↦ (2 * (n : ℝ)) ^ ((2 : ℝ) / ((n : ℝ) + 1))) lOdd (nhds 1) := by
    have hm : Filter.Tendsto
        (fun n : ℕ ↦ (2 : ℝ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) * (n : ℝ) ^ ((2 : ℝ) / ((n : ℝ) + 1)))
        lOdd (nhds 1) := by
      simpa using h2pow.mul tendsto_rpow_two_div_add_one
    refine hm.congr' ?_
    filter_upwards [eventually_lOdd] with n _
    exact (Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)).symm
  refine hprod.congr' ?_
  filter_upwards [eventually_lOdd] with n hn
  exact (flexibilityBase_prismGraph_of_odd hn.1 hn.2).symm

/-- Asymptotic equivalence $\mathcal{E}(G_n) \sim n^{2/(n+1)}$ along odd $n \ge 5$. -/
theorem flexibilityBase_isEquivalent_lOdd :
    (fun n ↦ flexibilityBase (prismGraph n)) ~[lOdd]
      (fun n ↦ (n : ℝ) ^ ((2 : ℝ) / ((n : ℝ) + 1))) := by
  have h1 : (fun n ↦ flexibilityBase (prismGraph n)) ~[lOdd] (fun _ ↦ (1 : ℝ)) :=
    (Asymptotics.isEquivalent_const_iff_tendsto one_ne_zero).mpr tendsto_flexibilityBase_lOdd
  have h2 : (fun n ↦ (n : ℝ) ^ ((2 : ℝ) / ((n : ℝ) + 1))) ~[lOdd] (fun _ ↦ (1 : ℝ)) :=
    (Asymptotics.isEquivalent_const_iff_tendsto one_ne_zero).mpr tendsto_rpow_two_div_add_one
  exact h1.trans h2.symm

/-- Limit of $\rho(G_n)$ along odd $n \ge 5$: $\rho(G_n) \to 1$. -/
theorem tendsto_dominionDensity_lOdd :
    Filter.Tendsto (fun n ↦ dominionDensity (prismGraph n)) lOdd (nhds 1) := by
  refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
  filter_upwards [eventually_lOdd] with n hn
  exact (dominionDensity_prismGraph_of_odd hn.1 hn.2).symm

end OddTrichotomy

/-! ### 4. Part (iii): $n \equiv 2 \pmod 4$, $n \ge 10$ -/

section ModTwoTrichotomy

/-- Domination number of $G_n$ for $n \ge 10$ with $n \equiv 2 \pmod 4$:
$\gamma(G_n) = n / 2 + 1$. -/
theorem dominationNumber_prismGraph_of_mod_two {n : ℕ} (hn : 10 ≤ n) (hmod : n % 4 = 2) :
    (prismGraph n).dominationNumber = n / 2 + 1 := by
  rw [dominationNumber_prismGraph (by omega)]
  simp [hmod]

/-- Dominion of $G_n$ for $n \ge 10$ with $n \equiv 2 \pmod 4$: $\zeta(G_n) = n(n + 2)$. -/
theorem dominion_prismGraph_of_mod_two {n : ℕ} (hn : 10 ≤ n) (hmod : n % 4 = 2) :
    dominion (prismGraph n) = n * (n + 2) :=
  dominion_prismGraph_mod_two_of_ge_ten hn hmod

/-- Exact logarithmic flexibility for $n \equiv 2 \pmod 4$ ($n \ge 10$):
$\eta(G_n) = 2 \log_2(n(n + 2)) / (n + 2)$. -/
theorem eta_prismGraph_of_mod_two {n : ℕ} (hn : 10 ≤ n) (hmod : n % 4 = 2) :
    eta (prismGraph n) = 2 * Real.logb 2 ((n : ℝ) * ((n : ℝ) + 2)) / ((n : ℝ) + 2) := by
  have h2 : 2 * (n / 2) = n := by omega
  have h2r : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h2
  have hhalf : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by linarith
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [eta_def, dominion_prismGraph_of_mod_two hn hmod,
    dominationNumber_prismGraph_of_mod_two hn hmod]
  push_cast
  rw [hhalf]
  field_simp

/-- Exact multiplicative flexibility base for $n \equiv 2 \pmod 4$ ($n \ge 10$):
$\mathcal{E}(G_n) = (n(n + 2))^{2/(n+2)}$. -/
theorem flexibilityBase_prismGraph_of_mod_two {n : ℕ} (hn : 10 ≤ n) (hmod : n % 4 = 2) :
    flexibilityBase (prismGraph n) =
      ((n : ℝ) * ((n : ℝ) + 2)) ^ ((2 : ℝ) / ((n : ℝ) + 2)) := by
  have h2 : 2 * (n / 2) = n := by omega
  have h2r : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h2
  have hhalf : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by linarith
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [flexibilityBase_def, dominion_prismGraph_of_mod_two hn hmod,
    dominationNumber_prismGraph_of_mod_two hn hmod]
  push_cast
  rw [hhalf]
  congr 1
  field_simp

/-- Exact dominion density for $n \equiv 2 \pmod 4$ ($n \ge 10$):
$\rho(G_n) = (n + 2) / 2$. -/
theorem dominionDensity_prismGraph_of_mod_two {n : ℕ} (hn : 10 ≤ n) (hmod : n % 4 = 2) :
    dominionDensity (prismGraph n) = ((n : ℝ) + 2) / 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [dominionDensity_def, dominion_prismGraph_of_mod_two hn hmod, card_prismGraph_verts]
  push_cast
  field_simp

/-- Asymptotic equivalence $\eta(G_n) \sim 4 \log_2(n) / n$ along $n \equiv 2 \pmod 4$,
$n \ge 10$. -/
theorem eta_isEquivalent_lMod2 :
    (fun n ↦ eta (prismGraph n)) ~[lMod2] (fun n ↦ 4 * Real.logb 2 (n : ℝ) / (n : ℝ)) := by
  have hratio : Filter.Tendsto
      (fun x : ℝ ↦ (2 * Real.logb 2 (x * (x + 2)) / (x + 2)) / (4 * Real.logb 2 x / x))
      Filter.atTop (nhds 1) := by
    have h2div : Filter.Tendsto (fun x : ℝ ↦ 1 + (2 : ℝ) / x) Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun x : ℝ ↦ (2 : ℝ) / x) Filter.atTop (nhds 0) :=
        (tendsto_const_nhds (x := (2 : ℝ))).div_atTop Filter.tendsto_id
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
    have hlog1 : Filter.Tendsto (fun x : ℝ ↦ Real.logb 2 (1 + (2 : ℝ) / x))
        Filter.atTop (nhds 0) := by
      simpa [Real.logb_one] using h2div.logb (b := 2) one_ne_zero
    have h2log : Filter.Tendsto (fun x : ℝ ↦ 2 * Real.logb 2 x) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num)
        (Real.tendsto_logb_atTop (b := 2) (by norm_num))
    have hquot : Filter.Tendsto
        (fun x : ℝ ↦ 1 + Real.logb 2 (1 + (2 : ℝ) / x) / (2 * Real.logb 2 x))
        Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hlog1.div_atTop h2log)
    have hrat :
        Filter.Tendsto (fun x : ℝ ↦ (1 : ℝ) / (1 + (2 : ℝ) / x)) Filter.atTop (nhds 1) := by
      simpa [one_div] using h2div.inv₀ one_ne_zero
    have hmul : Filter.Tendsto
        (fun x : ℝ ↦ (1 + Real.logb 2 (1 + (2 : ℝ) / x) / (2 * Real.logb 2 x)) *
          (1 / (1 + (2 : ℝ) / x)))
        Filter.atTop (nhds 1) := by
      simpa using hquot.mul hrat
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    have hx_ne : x ≠ 0 := by linarith
    have hx2_ne : x + 2 ≠ 0 := by linarith
    have h12_ne : 1 + (2 : ℝ) / x ≠ 0 := by positivity
    have hlog_ne : Real.logb 2 x ≠ 0 :=
      Real.logb_ne_zero_of_pos_of_ne_one (by norm_num) (by linarith) hx.ne'
    have hmul_eq : x * (x + 2) = x * (x * (1 + 2 / x)) := by field_simp
    rw [hmul_eq, Real.logb_mul hx_ne (mul_ne_zero hx_ne h12_ne),
      Real.logb_mul hx_ne h12_ne]
    field_simp
    ring
  have hequivR :
      (fun x : ℝ ↦ 2 * Real.logb 2 (x * (x + 2)) / (x + 2)) ~[Filter.atTop]
        (fun x : ℝ ↦ 4 * Real.logb 2 x / x) :=
    Asymptotics.isEquivalent_of_tendsto_one hratio
  have hequivN :
      (fun n : ℕ ↦ 2 * Real.logb 2 ((n : ℝ) * ((n : ℝ) + 2)) / ((n : ℝ) + 2)) ~[lMod2]
        (fun n : ℕ ↦ 4 * Real.logb 2 (n : ℝ) / (n : ℝ)) :=
    (hequivR.comp_tendsto tendsto_natCast_atTop_atTop).mono inf_le_left
  refine hequivN.congr_left ?_
  filter_upwards [eventually_lMod2] with n hn
  exact (eta_prismGraph_of_mod_two hn.1 hn.2).symm

/-- Limit of $\eta(G_n)$ along $n \equiv 2 \pmod 4$, $n \ge 10$: $\eta(G_n) \to 0$. -/
theorem tendsto_eta_lMod2 : Filter.Tendsto (fun n ↦ eta (prismGraph n)) lMod2 (nhds 0) := by
  have hlog : Filter.Tendsto (fun x : ℝ ↦ Real.logb 2 x / x) Filter.atTop (nhds 0) :=
    (Real.isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero
  have hlim : Filter.Tendsto (fun n : ℕ ↦ 4 * Real.logb 2 (n : ℝ) / (n : ℝ)) lMod2 (nhds 0) := by
    have h4 : Filter.Tendsto (fun x : ℝ ↦ 4 * Real.logb 2 x / x) Filter.atTop (nhds 0) := by
      simpa [mul_div_assoc] using tendsto_const_nhds.mul hlog
    exact (h4.comp tendsto_natCast_atTop_atTop).mono_left inf_le_left
  exact eta_isEquivalent_lMod2.symm.tendsto_nhds hlim

private lemma tendsto_rpow_two_div_add_two :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / ((n : ℝ) + 2))) lMod2 (nhds 1) := by
  have hr : Filter.Tendsto (fun x : ℝ ↦ x ^ ((2 : ℝ) / (x + 2))) Filter.atTop (nhds 1) := by
    simpa [one_mul] using tendsto_rpow_div_mul_add 2 1 2 (by norm_num)
  exact (hr.comp tendsto_natCast_atTop_atTop).mono_left inf_le_left

/-- Limit of $\mathcal{E}(G_n)$ along $n \equiv 2 \pmod 4$, $n \ge 10$:
$\mathcal{E}(G_n) \to 1$. -/
theorem tendsto_flexibilityBase_lMod2 :
    Filter.Tendsto (fun n ↦ flexibilityBase (prismGraph n)) lMod2 (nhds 1) := by
  have hn2pow :
      Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) ^ ((2 : ℝ) / ((n : ℝ) + 2))) lMod2 (nhds 1) := by
    have hr : Filter.Tendsto (fun x : ℝ ↦ x ^ ((2 : ℝ) / x)) Filter.atTop (nhds 1) := by
      simpa [one_mul, add_zero] using tendsto_rpow_div_mul_add 2 1 0 (by norm_num)
    exact (hr.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mono_left inf_le_left
  have hprod : Filter.Tendsto
      (fun n : ℕ ↦ ((n : ℝ) * ((n : ℝ) + 2)) ^ ((2 : ℝ) / ((n : ℝ) + 2))) lMod2 (nhds 1) := by
    have hm : Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / ((n : ℝ) + 2)) *
          ((n : ℝ) + 2) ^ ((2 : ℝ) / ((n : ℝ) + 2)))
        lMod2 (nhds 1) := by
      simpa using tendsto_rpow_two_div_add_two.mul hn2pow
    refine hm.congr' ?_
    filter_upwards [eventually_lMod2] with n _
    exact (Real.mul_rpow (Nat.cast_nonneg n) (by positivity)).symm
  refine hprod.congr' ?_
  filter_upwards [eventually_lMod2] with n hn
  exact (flexibilityBase_prismGraph_of_mod_two hn.1 hn.2).symm

/-- Asymptotic equivalence $\mathcal{E}(G_n) \sim n^{2/(n+2)}$ along $n \equiv 2 \pmod 4$,
$n \ge 10$. -/
theorem flexibilityBase_isEquivalent_lMod2 :
    (fun n ↦ flexibilityBase (prismGraph n)) ~[lMod2]
      (fun n ↦ (n : ℝ) ^ ((2 : ℝ) / ((n : ℝ) + 2))) := by
  have h1 : (fun n ↦ flexibilityBase (prismGraph n)) ~[lMod2] (fun _ ↦ (1 : ℝ)) :=
    (Asymptotics.isEquivalent_const_iff_tendsto one_ne_zero).mpr tendsto_flexibilityBase_lMod2
  have h2 : (fun n ↦ (n : ℝ) ^ ((2 : ℝ) / ((n : ℝ) + 2))) ~[lMod2] (fun _ ↦ (1 : ℝ)) :=
    (Asymptotics.isEquivalent_const_iff_tendsto one_ne_zero).mpr tendsto_rpow_two_div_add_two
  exact h1.trans h2.symm

/-- Limit of $\rho(G_n)$ along $n \equiv 2 \pmod 4$, $n \ge 10$: $\rho(G_n) \to \infty$. -/
theorem tendsto_dominionDensity_lMod2 :
    Filter.Tendsto (fun n ↦ dominionDensity (prismGraph n)) lMod2 Filter.atTop := by
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) / 2) lMod2 Filter.atTop := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) * (1 / 2 : ℝ))
        Filter.atTop Filter.atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const (by norm_num)
    have h1 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) / 2) Filter.atTop Filter.atTop := by
      simpa [div_eq_mul_inv] using h0
    exact h1.mono_left (by rw [lMod2_def]; exact inf_le_left)
  refine hdiv.congr' ?_
  filter_upwards [eventually_lMod2] with n hn
  exact (dominionDensity_prismGraph_of_mod_two hn.1 hn.2).symm

end ModTwoTrichotomy

/-! ### 5. Bundled Trichotomy, Unboundedness, Equilibrium, and Section 4.3 Bounds -/

section SummaryAndBounds

/-- **Observation `obs:flexibility-trichotomy` (repaired)**: exact formulas, asymptotics, and
limits of $\gamma(G_n)$, $\zeta(G_n)$, $\eta(G_n)$, $\mathcal{E}(G_n)$, and $\rho(G_n)$ across
the three congruence classes $n \equiv 0 \pmod 4$ ($n \ge 4$), odd $n \ge 5$, and
$n \equiv 2 \pmod 4$ ($n \ge 10$). -/
theorem obs_flexibility_trichotomy :
    ((∀ n : ℕ, 4 ≤ n → n % 4 = 0 →
        (prismGraph n).dominationNumber = n / 2 ∧
        dominion (prismGraph n) = 4 ∧
        eta (prismGraph n) = 4 / (n : ℝ) ∧
        flexibilityBase (prismGraph n) = (4 : ℝ) ^ ((2 : ℝ) / (n : ℝ)) ∧
        dominionDensity (prismGraph n) = 2 / (n : ℝ)) ∧
      Filter.Tendsto (fun n ↦ eta (prismGraph n)) lMod0 (nhds 0) ∧
      Filter.Tendsto (fun n ↦ flexibilityBase (prismGraph n)) lMod0 (nhds 1) ∧
      Filter.Tendsto (fun n ↦ dominionDensity (prismGraph n)) lMod0 (nhds 0)) ∧
    ((∀ n : ℕ, 5 ≤ n → n % 2 = 1 →
        (prismGraph n).dominationNumber = (n + 1) / 2 ∧
        dominion (prismGraph n) = 2 * n ∧
        eta (prismGraph n) = 2 * Real.logb 2 (2 * (n : ℝ)) / ((n : ℝ) + 1) ∧
        flexibilityBase (prismGraph n) = (2 * (n : ℝ)) ^ ((2 : ℝ) / ((n : ℝ) + 1)) ∧
        dominionDensity (prismGraph n) = 1) ∧
      (fun n ↦ eta (prismGraph n)) ~[lOdd] (fun n ↦ 2 * Real.logb 2 (n : ℝ) / (n : ℝ)) ∧
      Filter.Tendsto (fun n ↦ eta (prismGraph n)) lOdd (nhds 0) ∧
      (fun n ↦ flexibilityBase (prismGraph n)) ~[lOdd]
        (fun n ↦ (n : ℝ) ^ ((2 : ℝ) / ((n : ℝ) + 1))) ∧
      Filter.Tendsto (fun n ↦ flexibilityBase (prismGraph n)) lOdd (nhds 1) ∧
      Filter.Tendsto (fun n ↦ dominionDensity (prismGraph n)) lOdd (nhds 1)) ∧
    ((∀ n : ℕ, 10 ≤ n → n % 4 = 2 →
        (prismGraph n).dominationNumber = n / 2 + 1 ∧
        dominion (prismGraph n) = n * (n + 2) ∧
        eta (prismGraph n) = 2 * Real.logb 2 ((n : ℝ) * ((n : ℝ) + 2)) / ((n : ℝ) + 2) ∧
        flexibilityBase (prismGraph n) = ((n : ℝ) * ((n : ℝ) + 2)) ^ ((2 : ℝ) / ((n : ℝ) + 2)) ∧
        dominionDensity (prismGraph n) = ((n : ℝ) + 2) / 2) ∧
      (fun n ↦ eta (prismGraph n)) ~[lMod2] (fun n ↦ 4 * Real.logb 2 (n : ℝ) / (n : ℝ)) ∧
      Filter.Tendsto (fun n ↦ eta (prismGraph n)) lMod2 (nhds 0) ∧
      (fun n ↦ flexibilityBase (prismGraph n)) ~[lMod2]
        (fun n ↦ (n : ℝ) ^ ((2 : ℝ) / ((n : ℝ) + 2))) ∧
      Filter.Tendsto (fun n ↦ flexibilityBase (prismGraph n)) lMod2 (nhds 1) ∧
      Filter.Tendsto (fun n ↦ dominionDensity (prismGraph n)) lMod2 Filter.atTop) := by
  refine ⟨⟨fun n hn hmod ↦
      ⟨dominationNumber_prismGraph_of_mod_zero hn hmod, dominion_prismGraph_of_mod_zero hn hmod,
        eta_prismGraph_of_mod_zero hn hmod, flexibilityBase_prismGraph_of_mod_zero hn hmod,
        dominionDensity_prismGraph_of_mod_zero hn hmod⟩,
      tendsto_eta_lMod0, tendsto_flexibilityBase_lMod0, tendsto_dominionDensity_lMod0⟩,
    ⟨fun n hn hodd ↦
      ⟨dominationNumber_prismGraph_of_odd hn hodd, dominion_prismGraph_of_odd hn hodd,
        eta_prismGraph_of_odd hn hodd, flexibilityBase_prismGraph_of_odd hn hodd,
        dominionDensity_prismGraph_of_odd hn hodd⟩,
      eta_isEquivalent_lOdd, tendsto_eta_lOdd, flexibilityBase_isEquivalent_lOdd,
      tendsto_flexibilityBase_lOdd, tendsto_dominionDensity_lOdd⟩,
    ⟨fun n hn hmod ↦
      ⟨dominationNumber_prismGraph_of_mod_two hn hmod, dominion_prismGraph_of_mod_two hn hmod,
        eta_prismGraph_of_mod_two hn hmod, flexibilityBase_prismGraph_of_mod_two hn hmod,
        dominionDensity_prismGraph_of_mod_two hn hmod⟩,
      eta_isEquivalent_lMod2, tendsto_eta_lMod2, flexibilityBase_isEquivalent_lMod2,
      tendsto_flexibilityBase_lMod2, tendsto_dominionDensity_lMod2⟩⟩

/-- Unboundedness of dominion density (`0_Main.tex:767-769`): $\rho(G_n)$ exceeds every real
bound along the prism family. -/
theorem dominionDensity_unbounded :
    ∀ C : ℝ, ∃ n : ℕ, 3 ≤ n ∧ C < dominionDensity (prismGraph n) := by
  intro C
  have hev : ∀ᶠ n in lMod2, 3 ≤ n ∧ C < dominionDensity (prismGraph n) :=
    (eventually_lMod2.mono fun _ hn ↦ by omega).and
      (tendsto_dominionDensity_lMod2.eventually (Filter.eventually_gt_atTop C))
  exact hev.exists

/-- Section 5 equilibrium point (`0_Main.tex:954-955`): $G_8 = C_8 \square P_2$ satisfies
$\gamma(G_8) = 4 = \zeta(G_8)$. -/
theorem prism8_equilibrium_point :
    (prismGraph 8).dominationNumber = 4 ∧ dominion (prismGraph 8) = 4 :=
  ⟨dominationNumber_prismGraph_eight, dominion_prismGraph_eight⟩

/-- Certified 3-decimal enclosures for Section 4.3 (`0_Main.tex:876-907`):
$\eta(L_3) = \mathrm{SFI}(L_3) \approx 0.792$,
$\mathcal{E}(L_3) = \mathrm{RRI}(L_3) \approx 1.732$,
$\eta(\Pr_3) \approx 1.585$, and $\mathrm{SFI}(\Pr_3) \approx 3.170$. -/
theorem ladder3_prism3_decimal_bounds :
    ((792 / 1000 : ℝ) < eta (ladderGraph 3) ∧ eta (ladderGraph 3) < (793 / 1000 : ℝ)) ∧
    ((1732 / 1000 : ℝ) < flexibilityBase (ladderGraph 3) ∧
      flexibilityBase (ladderGraph 3) < (1733 / 1000 : ℝ)) ∧
    ((792 / 1000 : ℝ) < sfi (ladderGraph 3) ∧ sfi (ladderGraph 3) < (793 / 1000 : ℝ)) ∧
    ((1732 / 1000 : ℝ) < rri (ladderGraph 3) ∧ rri (ladderGraph 3) < (1733 / 1000 : ℝ)) ∧
    ((1584 / 1000 : ℝ) < eta (prismGraph 3) ∧ eta (prismGraph 3) < (1586 / 1000 : ℝ)) ∧
    ((3169 / 1000 : ℝ) < sfi (prismGraph 3) ∧ sfi (prismGraph 3) < (3171 / 1000 : ℝ)) := by
  have hpow1 : (2 : ℝ) ^ (84 : ℕ) < (3 : ℝ) ^ (53 : ℕ) := by norm_num
  have hpow2 : (3 : ℝ) ^ (200 : ℕ) < (2 : ℝ) ^ (317 : ℕ) := by
    have hpow2_aux : (3 : ℝ) ^ (200 : ℕ) < 2 * ((2 : ℝ) ^ (158 : ℕ)) ^ 2 := by norm_num
    have hpow2_eq : 2 * ((2 : ℝ) ^ (158 : ℕ)) ^ 2 = (2 : ℝ) ^ (317 : ℕ) := by
      calc
        2 * ((2 : ℝ) ^ (158 : ℕ)) ^ 2 = (2 : ℝ) ^ (1 : ℕ) * (2 : ℝ) ^ (158 * 2) := by
          rw [pow_one, pow_mul]
        _ = (2 : ℝ) ^ (1 + 158 * 2) := (pow_add 2 1 (158 * 2)).symm
        _ = (2 : ℝ) ^ (317 : ℕ) := rfl
    exact hpow2_aux.trans_eq hpow2_eq
  have hlog_lo : (15849 / 10000 : ℝ) < Real.logb 2 3 := by
    have hlt := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hpow1
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlt
    norm_num at hlt
    linarith
  have hlog_hi : Real.logb 2 3 < (15850 / 10000 : ℝ) := by
    have hlt := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hpow2
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlt
    norm_num at hlt
    linarith
  have hsqrt_lo : (1732 / 1000 : ℝ) < Real.sqrt 3 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt_hi : Real.sqrt 3 < (1733 / 1000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsfi_pr3 : sfi (prismGraph 3) = 2 * Real.logb 2 3 := by
    rw [sfi_def, algebraicConnectivity_prismGraph_three, eta_prismGraph_three_eq_logb_three]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [eta_ladderGraph_three, flexibilityBase_ladderGraph_three,
      sfi_ladderGraph_three, rri_ladderGraph_three, eta_prismGraph_three_eq_logb_three,
      hsfi_pr3] <;>
    linarith

end SummaryAndBounds

end Papers.arxiv_2601_03488
