module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saieed Akbari, Hitesh Kumar, Bojan Mohar,
   Shivaramakrishna Pragada, "The switching conjecture for main eigenvalues is asymptotically
   true", arXiv:2609.27046 (v1), https://arxiv.org/abs/2609.27046. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27046.Basic
public import Papers.arxiv_2609_27046.CountingBounds
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Asymptotic Switching Theorems for Main Eigenvalues (`arXiv:2609.27046v1`)

Formalization of Theorems 1.4 and 1.5 and the asymptotic window optimization from Section 1.3 and
Section 2 of `arXiv:2609.27046v1` under standard Lean axioms:

1. **Optimal window `L = ⌊√(log₂ N)⌋` and explicit analytic bounds**: `optWindow`, `asymptConst`,
   `one_le_optWindow_of_two_le`, `optWindow_smallSupport_le_sqrt_log`, and `optWindow_bound`.
2. **Expected non-main eigenvalue bounds**: `integral_nonMainEigenvalueCount_le` and
   `integral_distinctNonMainEigenvalueCount_le`.
3. **Theorem 1.4**: `exists_switching_mainEigenvalueCount_ge` (explicit
   universal constant for `2 ≤ |V|`, paired with
   `exists_switching_mainEigenvalueCount_eq_card_of_le_one` for `|V| ≤ 1`) and
   `asymptotic_mainEigenvalues` (`IsBigO` and `n * (1 - o(1))` forms for all finite simple graphs).
4. **Theorem 1.5**:
   `exists_switching_distinctMainEigenvalueCount_ge` and `asymptotic_distinctMainEigenvalues`.
5. **Concrete intended-domain non-vacuity witnesses**: `SimpleGraph.pathGraph 5` (order `5`,
   connected, `5` distinct eigenvalues) and `SimpleGraph.completeGraph (Fin 2) ⊕g
   SimpleGraph.completeGraph (Fin 3)` (order `5`, disconnected, `3` distinct eigenvalues).

## Main declarations

- `Papers.arxiv_2609_27046.optWindow`, `Papers.arxiv_2609_27046.asymptConst`,
  `Papers.arxiv_2609_27046.one_le_optWindow_of_two_le`,
  `Papers.arxiv_2609_27046.optWindow_smallSupport_le_sqrt_log`,
  `Papers.arxiv_2609_27046.optWindow_bound`,
  `Papers.arxiv_2609_27046.integral_nonMainEigenvalueCount_le`,
  `Papers.arxiv_2609_27046.integral_distinctNonMainEigenvalueCount_le`,
  `Papers.arxiv_2609_27046.exists_switching_mainEigenvalueCount_eq_card_of_le_one`,
  `Papers.arxiv_2609_27046.exists_switching_mainEigenvalueCount_ge`,
  `Papers.arxiv_2609_27046.asymptotic_mainEigenvalues`,
  `Papers.arxiv_2609_27046.exists_switching_distinctMainEigenvalueCount_ge`,
  `Papers.arxiv_2609_27046.asymptotic_distinctMainEigenvalues`,
  `Papers.arxiv_2609_27046.mainEigenvalueCount_pathGraph_five`,
  `Papers.arxiv_2609_27046.distinctMainEigenvalueCount_pathGraph_five`,
  `Papers.arxiv_2609_27046.spec_card_completeGraph_two_sum_three`,
  `Papers.arxiv_2609_27046.mainEigenvalueCount_completeGraph_two_sum_three`,
  `Papers.arxiv_2609_27046.distinctMainEigenvalueCount_completeGraph_two_sum_three`.

## Source correspondence

Corresponds to `Switching_v1.tex` (`arXiv:2609.27046v1`):
- Section 1.3 (, L177–183):
  `exists_switching_mainEigenvalueCount_eq_card_of_le_one`,
  `exists_switching_mainEigenvalueCount_ge`, `asymptotic_mainEigenvalues`.
- Section 1.3 (, L187–193):
  `exists_switching_distinctMainEigenvalueCount_ge`, `asymptotic_distinctMainEigenvalues`.
- Section 2 (, L230–232, L299–315): `optWindow`,
  `asymptConst`, `optWindow_smallSupport_le_sqrt_log`, `optWindow_bound`,
  `integral_nonMainEigenvalueCount_le`, `integral_distinctNonMainEigenvalueCount_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_27046

open MeasureTheory ProbabilityTheory Filter
open SimpleGraph (SignedGraph)
open scoped Topology

/-! ### 1. Optimal Window Choice `L = ⌊√(log₂ N)⌋` and Explicit Bounds -/

section WindowBounds

/-- Asymptotically optimal window size `L = ⌊√(log₂ N)⌋` for balancing small-support and
large-support eigenvalue bounds. -/
noncomputable def optWindow (N : ℕ) : ℕ :=
  Nat.floor (Real.sqrt (Real.logb 2 N))

/-- Definitional expansion of `optWindow`. -/
theorem optWindow_def (N : ℕ) :
    optWindow N = Nat.floor (Real.sqrt (Real.logb 2 N)) := by rfl

/-- Explicit universal constant `(log 2)^(1/4) + (5/2)^(5/4) / log 2` appearing in the
`O(N / (log N)^(1/4))` expectation bound. -/
noncomputable def asymptConst : ℝ :=
  (Real.log 2) ^ (1 / 4 : ℝ) + (5 / 2 : ℝ) ^ (5 / 4 : ℝ) / Real.log 2

/-- Definitional expansion of `asymptConst`. -/
theorem asymptConst_def :
    asymptConst = (Real.log 2) ^ (1 / 4 : ℝ) + (5 / 2 : ℝ) ^ (5 / 4 : ℝ) / Real.log 2 := by rfl

/-- `asymptConst` is strictly positive. -/
theorem asymptConst_pos : 0 < asymptConst := by
  rw [asymptConst_def]
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  positivity

/-- For `2 ≤ N`, the window size `optWindow N` is at least `1`. -/
theorem one_le_optWindow_of_two_le {N : ℕ} (hN : 2 ≤ N) : 1 ≤ optWindow N := by
  rw [optWindow_def]
  have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogb : (1 : ℝ) ≤ Real.logb 2 N := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 N := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2N
  have hsqrt : ((1 : ℕ) : ℝ) ≤ Real.sqrt (Real.logb 2 N) := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hlogb
  exact Nat.le_floor hsqrt

private lemma two_mul_choose_two_le_sq (L : ℕ) : 2 * L.choose 2 ≤ L ^ 2 := by
  rw [Nat.choose_two_right]
  nlinarith [Nat.mul_div_le (L * (L - 1)) 2, Nat.mul_le_mul_left L (Nat.sub_le L 1)]

private lemma log_le_five_halves_mul_rpow_two_fifths {N : ℕ} (hN : 2 ≤ N) :
    Real.log N ≤ (5 / 2 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hpow_pos : (0 : ℝ) < (N : ℝ) ^ (2 / 5 : ℝ) := by positivity
  have hle : Real.log ((N : ℝ) ^ (2 / 5 : ℝ)) ≤ (N : ℝ) ^ (2 / 5 : ℝ) :=
    (Real.log_le_sub_one_of_pos hpow_pos).trans (sub_le_self _ zero_le_one)
  calc Real.log N
    _ = (5 / 2 : ℝ) * Real.log ((N : ℝ) ^ (2 / 5 : ℝ)) := by
      rw [Real.log_rpow hN_pos (2 / 5 : ℝ)]; ring
    _ ≤ (5 / 2 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) := mul_le_mul_of_nonneg_left hle (by norm_num)

/-- Small-support bound at `L = optWindow N`: `L^2 * 2^(L choose 2) ≤ √N * (log N / log 2)`
(matching `O(√n log n)`). -/
theorem optWindow_smallSupport_le_sqrt_log {N : ℕ} (hN : 2 ≤ N) :
    let L := optWindow N
    (L : ℝ) ^ 2 * (2 : ℝ) ^ (L.choose 2) ≤ Real.sqrt N * (Real.log N / Real.log 2) := by
  intro L
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN_nonneg : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlogb_nonneg : 0 ≤ Real.logb 2 N := div_nonneg hlogN_nonneg hlog2_pos.le
  have hL_sq : (L : ℝ) ^ 2 ≤ Real.log N / Real.log 2 := by
    calc (L : ℝ) ^ 2
      _ ≤ (Real.sqrt (Real.logb 2 N)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.sqrt_nonneg _)) 2
      _ = Real.log N / Real.log 2 := by rw [Real.sq_sqrt hlogb_nonneg, Real.log_div_log]
  have hchoose_le : ((L.choose 2 : ℕ) : ℝ) ≤ Real.logb 2 N / 2 := by
    have h2c : ((2 * L.choose 2 : ℕ) : ℝ) ≤ ((L ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast two_mul_choose_two_le_sq L
    push_cast at h2c
    linarith [show (L : ℝ) ^ 2 ≤ Real.logb 2 N from hL_sq]
  have hpow_le : (2 : ℝ) ^ (L.choose 2) ≤ Real.sqrt N := by
    calc (2 : ℝ) ^ (L.choose 2)
      _ = (2 : ℝ) ^ ((L.choose 2 : ℕ) : ℝ) := (Real.rpow_natCast 2 (L.choose 2)).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 N / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hchoose_le
      _ = ((2 : ℝ) ^ Real.logb 2 N) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]; ring_nf
      _ = Real.sqrt N := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) hN_pos, Real.sqrt_eq_rpow]
  calc (L : ℝ) ^ 2 * (2 : ℝ) ^ (L.choose 2)
    _ ≤ (Real.log N / Real.log 2) * Real.sqrt N :=
      mul_le_mul hL_sq hpow_le (by positivity) (div_nonneg hlogN_nonneg hlog2_pos.le)
    _ = Real.sqrt N * (Real.log N / Real.log 2) := mul_comm _ _

private lemma optWindow_largeSupport_le {N : ℕ} (hN : 2 ≤ N) :
    let L := optWindow N
    (N : ℝ) / Real.sqrt (L + 2) ≤
      (Real.log 2) ^ (1 / 4 : ℝ) * ((N : ℝ) / (Real.log N) ^ (1 / 4 : ℝ)) := by
  intro L
  have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN_pos : (0 : ℝ) < Real.log N := Real.log_pos (by linarith)
  have hlogb_pos : (0 : ℝ) < Real.logb 2 N := div_pos hlogN_pos hlog2_pos
  have hle : Real.sqrt (Real.logb 2 N) ≤ (L : ℝ) + 2 :=
    (Nat.lt_floor_add_one (Real.sqrt (Real.logb 2 N))).le.trans
      (by rw [← optWindow_def]; linarith)
  have hsqrt_eq : Real.sqrt (Real.sqrt (Real.logb 2 N)) =
      (Real.log N) ^ (1 / 4 : ℝ) / (Real.log 2) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hlogb_pos.le,
      show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num, Real.logb,
      Real.div_rpow hlogN_pos.le hlog2_pos.le]
  have hdenom_pos : (0 : ℝ) < (Real.log N) ^ (1 / 4 : ℝ) / (Real.log 2) ^ (1 / 4 : ℝ) := by
    positivity
  calc (N : ℝ) / Real.sqrt (L + 2)
    _ ≤ (N : ℝ) / Real.sqrt (Real.sqrt (Real.logb 2 N)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by rw [hsqrt_eq]; exact hdenom_pos)
        (Real.sqrt_le_sqrt hle)
    _ = (Real.log 2) ^ (1 / 4 : ℝ) * ((N : ℝ) / (Real.log N) ^ (1 / 4 : ℝ)) := by
      rw [hsqrt_eq, div_div_eq_mul_div]; ring

/-- Combined explicit analytic bound for `L = optWindow N` whenever `2 ≤ N`:
`N / √(L + 2) + L^2 * 2^(L choose 2) ≤ asymptConst * (N / (log N)^(1/4))`. -/
theorem optWindow_bound {N : ℕ} (hN : 2 ≤ N) :
    let L := optWindow N
    (N : ℝ) / Real.sqrt (L + 2) + (L : ℝ) ^ 2 * (2 : ℝ) ^ (L.choose 2) ≤
      ((Real.log 2) ^ (1 / 4 : ℝ) + (5 / 2 : ℝ) ^ (5 / 4 : ℝ) / Real.log 2) *
        ((N : ℝ) / (Real.log N) ^ (1 / 4 : ℝ)) := by
  intro L
  have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN_pos : (0 : ℝ) < Real.log N := Real.log_pos (by linarith)
  have hrpow_log_pos : (0 : ℝ) < (Real.log N) ^ (1 / 4 : ℝ) := by positivity
  have hrpow_bound : (Real.log N) ^ (5 / 4 : ℝ) ≤ (5 / 2 : ℝ) ^ (5 / 4 : ℝ) * Real.sqrt N := by
    calc (Real.log N) ^ (5 / 4 : ℝ)
      _ ≤ ((5 / 2 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ)) ^ (5 / 4 : ℝ) :=
        Real.rpow_le_rpow hlogN_pos.le (log_le_five_halves_mul_rpow_two_fifths hN) (by norm_num)
      _ = (5 / 2 : ℝ) ^ (5 / 4 : ℝ) * ((N : ℝ) ^ (2 / 5 : ℝ)) ^ (5 / 4 : ℝ) :=
        Real.mul_rpow (by norm_num) (by positivity)
      _ = (5 / 2 : ℝ) ^ (5 / 4 : ℝ) * Real.sqrt N := by
        rw [← Real.rpow_mul hN_nonneg, show (2 / 5 : ℝ) * (5 / 4 : ℝ) = 1 / 2 by norm_num,
          ← Real.sqrt_eq_rpow]
  have hmul_sqrt : Real.sqrt N * (Real.log N) ^ (5 / 4 : ℝ) ≤
      (5 / 2 : ℝ) ^ (5 / 4 : ℝ) * (N : ℝ) := by
    calc Real.sqrt N * (Real.log N) ^ (5 / 4 : ℝ)
      _ ≤ Real.sqrt N * ((5 / 2 : ℝ) ^ (5 / 4 : ℝ) * Real.sqrt N) :=
        mul_le_mul_of_nonneg_left hrpow_bound (Real.sqrt_nonneg _)
      _ = (5 / 2 : ℝ) ^ (5 / 4 : ℝ) * (Real.sqrt N * Real.sqrt N) := by ring
      _ = (5 / 2 : ℝ) ^ (5 / 4 : ℝ) * (N : ℝ) := by rw [Real.mul_self_sqrt hN_nonneg]
  have hpow_split : Real.log N * (Real.log N) ^ (1 / 4 : ℝ) = (Real.log N) ^ (5 / 4 : ℝ) := by
    nth_rw 1 [← Real.rpow_one (Real.log N)]
    rw [← Real.rpow_add hlogN_pos]
    norm_num
  have hsmall_term : (L : ℝ) ^ 2 * (2 : ℝ) ^ (L.choose 2) ≤
      ((5 / 2 : ℝ) ^ (5 / 4 : ℝ) / Real.log 2) * ((N : ℝ) / (Real.log N) ^ (1 / 4 : ℝ)) := by
    refine (optWindow_smallSupport_le_sqrt_log hN).trans ?_
    rw [show ((5 / 2 : ℝ) ^ (5 / 4 : ℝ) / Real.log 2) * ((N : ℝ) / (Real.log N) ^ (1 / 4 : ℝ)) =
        ((5 / 2 : ℝ) ^ (5 / 4 : ℝ) * (N : ℝ)) / (Real.log 2 * (Real.log N) ^ (1 / 4 : ℝ)) by ring,
      mul_div_assoc', div_le_div_iff₀ hlog2_pos (mul_pos hlog2_pos hrpow_log_pos)]
    calc Real.sqrt N * Real.log N * (Real.log 2 * (Real.log N) ^ (1 / 4 : ℝ))
      _ = Real.log 2 * (Real.sqrt N * (Real.log N * (Real.log N) ^ (1 / 4 : ℝ))) := by ring
      _ = Real.log 2 * (Real.sqrt N * (Real.log N) ^ (5 / 4 : ℝ)) := by rw [hpow_split]
      _ ≤ Real.log 2 * ((5 / 2 : ℝ) ^ (5 / 4 : ℝ) * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hmul_sqrt hlog2_pos.le
      _ = (5 / 2 : ℝ) ^ (5 / 4 : ℝ) * (N : ℝ) * Real.log 2 := by ring
  calc (N : ℝ) / Real.sqrt (L + 2) + (L : ℝ) ^ 2 * (2 : ℝ) ^ (L.choose 2)
    _ ≤ (Real.log 2) ^ (1 / 4 : ℝ) * ((N : ℝ) / (Real.log N) ^ (1 / 4 : ℝ)) +
          ((5 / 2 : ℝ) ^ (5 / 4 : ℝ) / Real.log 2) * ((N : ℝ) / (Real.log N) ^ (1 / 4 : ℝ)) :=
      add_le_add (optWindow_largeSupport_le hN) hsmall_term
    _ = ((Real.log 2) ^ (1 / 4 : ℝ) + (5 / 2 : ℝ) ^ (5 / 4 : ℝ) / Real.log 2) *
          ((N : ℝ) / (Real.log N) ^ (1 / 4 : ℝ)) := by ring

end WindowBounds

/-! ### 2. Expected Non-Main Eigenvalue Bounds -/

section ExpectedNonMain

variable {V : Type*} [Fintype V]

/-- **Expectation bound for `N(s)`**: for every graph `G` with `2 ≤ |V|`, the expected number of
non-main eigenvalues of `G.signedSwitch s` (counted with multiplicity) is at most
`asymptConst * |V| / (log |V|)^(1/4)`. -/
theorem integral_nonMainEigenvalueCount_le (G : SimpleGraph V) (hV : 2 ≤ Fintype.card V) :
    (∫ ω : V → Bool,
      (nonMainEigenvalueCount G (boolCubeToSwitching V ω) : ℝ) ∂uniformBoolCubeMeasure V) ≤
      asymptConst * ((Fintype.card V : ℝ) / (Real.log (Fintype.card V)) ^ (1 / 4 : ℝ)) := by
  classical
  let L := optWindow (Fintype.card V)
  have hL : 1 ≤ L := one_le_optWindow_of_two_le hV
  rw [integral_nonMainEigenvalueCount_eq_sum G L]
  have hsmall := sum_smallSupportSpec_prob_le G L hL
  have hlarge := sum_largeSupportSpec_prob_le G L
  have hbound := optWindow_bound hV
  rw [← asymptConst_def] at hbound
  linarith

/-- **Expectation bound for `N_*(s)`**: for every graph `G` with `2 ≤ |spec(G)|`, the expected
number of distinct non-main eigenvalues of `G.signedSwitch s` is at most
`asymptConst * |spec(G)| / (log |spec(G)|)^(1/4)`. -/
theorem integral_distinctNonMainEigenvalueCount_le (G : SimpleGraph V)
    (hd : 2 ≤ G.toAllPos.spec.card) :
    (∫ ω : V → Bool,
      (distinctNonMainEigenvalueCount G (boolCubeToSwitching V ω) : ℝ)
        ∂uniformBoolCubeMeasure V) ≤
      asymptConst * ((G.toAllPos.spec.card : ℝ) /
        (Real.log G.toAllPos.spec.card) ^ (1 / 4 : ℝ)) := by
  classical
  let L := optWindow G.toAllPos.spec.card
  have hL : 1 ≤ L := one_le_optWindow_of_two_le hd
  rw [integral_distinctNonMainEigenvalueCount_eq_sum G L]
  have hsmall := sum_smallSupportSpec_prob_distinct_le G L hL
  have hlarge := sum_largeSupportSpec_prob_distinct_le G L
  have hbound := optWindow_bound hd
  rw [← asymptConst_def] at hbound
  linarith

end ExpectedNonMain

/-! ### 3. Asymptotic Switching Theorem (Counted with Multiplicity) -/

section Theorem14

/-- For any finite simple graph `G` with `|V| ≤ 1`, the all-`+1` switching makes every eigenvalue
main, achieving `mainEigenvalueCount G s = Fintype.card V`. -/
theorem exists_switching_mainEigenvalueCount_eq_card_of_le_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hV : Fintype.card V ≤ 1) :
    ∃ s : V → ℤˣ, mainEigenvalueCount G s = Fintype.card V := by
  classical
  have hlt : Fintype.card V = 0 ∨ Fintype.card V = 1 := by omega
  refine ⟨fun _ ↦ 1, ?_⟩
  rcases hlt with h0 | h1
  · have hsum := mainEigenvalueCount_add_nonMainEigenvalueCount G (fun _ ↦ 1)
    omega
  · obtain ⟨v₀, hv₀⟩ := Fintype.card_eq_one_iff.mp h1
    refine (mainEigenvalueCount_eq_card_iff G (fun _ ↦ 1)).mpr fun lam hlam ↦ ?_
    rw [SimpleGraph.spec_signedSwitch] at hlam
    obtain ⟨x, hx, hxne⟩ := G.toAllPos.exists_nonzero_eigenvector_of_mem_spec hlam
    rw [SignedGraph.eigenspace_toAllPos] at hx
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hxne
    have hv0_ne : x v₀ ≠ 0 := by rwa [hv₀ v] at hv
    refine (SignedGraph.isMainEigenvalue_signedSwitch_iff G (fun _ ↦ 1) lam).mpr ⟨x, hx, ?_⟩
    have hdot : SignedGraph.rademacherVec (fun _ : V ↦ (1 : ℤˣ)) ⬝ᵥ x = x v₀ := by
      simp only [dotProduct, SignedGraph.rademacherVec_apply, Units.val_one, Int.cast_one, one_mul]
      exact Fintype.sum_eq_single v₀ fun w hw ↦ absurd (hv₀ w) hw
    rwa [hdot]

private lemma exists_switching_nonMainEigenvalueCount_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hV : 2 ≤ Fintype.card V) :
    ∃ s : V → ℤˣ,
      (nonMainEigenvalueCount G s : ℝ) ≤
        asymptConst * ((Fintype.card V : ℝ) / (Real.log (Fintype.card V)) ^ (1 / 4 : ℝ)) :=
  exists_boolCubeToSwitching_le_of_integral_le
    (fun s ↦ (nonMainEigenvalueCount G s : ℝ)) (integral_nonMainEigenvalueCount_le G hV)

/-- **Asymptotic main-eigenvalue switching theorem (explicit-constant form)**: there exists a
universal constant `C > 0` such that every finite simple graph `G` on `V : Type u` of order
`2 ≤ |V|` admits a switching `s : V → ℤˣ` with at least
`|V| - C * (|V| / (log |V|)^(1/4))` main eigenvalues counted with multiplicity. -/
theorem exists_switching_mainEigenvalueCount_ge.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        2 ≤ Fintype.card V →
          ∃ s : V → ℤˣ,
            (Fintype.card V : ℝ) -
                C * ((Fintype.card V : ℝ) / (Real.log (Fintype.card V)) ^ (1 / 4 : ℝ)) ≤
              (mainEigenvalueCount G s : ℝ) := by
  refine ⟨asymptConst, asymptConst_pos, fun {V} _ G hV ↦ ?_⟩
  obtain ⟨s, hs⟩ := exists_switching_nonMainEigenvalueCount_le G hV
  refine ⟨s, ?_⟩
  have hsum : (mainEigenvalueCount G s : ℝ) + (nonMainEigenvalueCount G s : ℝ) =
      (Fintype.card V : ℝ) := by
    exact_mod_cast mainEigenvalueCount_add_nonMainEigenvalueCount G s
  linarith

/-- **Asymptotic main-eigenvalue switching theorem (`IsBigO` and `n(1 - o(1))` form)**: there
exists an error function `E(n) = O(n / (log n)^(1/4))` with `E(n) = n * ε(n)` eventually and
`ε = o(1)` such that every finite simple graph `G` on `V : Type u` admits a switching `s` with
`M(s) ≥ |V| - E(|V|)`. -/
theorem asymptotic_mainEigenvalues.{u} :
    ∃ E : ℕ → ℝ,
      (E =O[Filter.atTop] fun n ↦ (n : ℝ) / (Real.log n) ^ (1 / 4 : ℝ)) ∧
      (∃ ε : ℕ → ℝ, ε =o[Filter.atTop] (fun _ ↦ (1 : ℝ)) ∧
        (∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) - E n = (n : ℝ) * (1 - ε n))) ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        ∃ s : V → ℤˣ,
          (Fintype.card V : ℝ) - E (Fintype.card V) ≤ (mainEigenvalueCount G s : ℝ) := by
  let E : ℕ → ℝ := fun n ↦
    if 2 ≤ n then asymptConst * ((n : ℝ) / (Real.log n) ^ (1 / 4 : ℝ)) else 0
  let ε : ℕ → ℝ := fun n ↦
    if 2 ≤ n then asymptConst / (Real.log n) ^ (1 / 4 : ℝ) else 0
  have hE_ev : E =ᶠ[Filter.atTop]
      fun n : ℕ ↦ asymptConst * ((n : ℝ) / (Real.log n) ^ (1 / 4 : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    simp [E, hn]
  have hε_ev : ε =ᶠ[Filter.atTop]
      fun n : ℕ ↦ asymptConst / (Real.log n) ^ (1 / 4 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    simp [ε, hn]
  refine ⟨E, ?_, ⟨ε, ?_, ?_⟩, fun {V} _ G ↦ ?_⟩
  · exact ((Asymptotics.isBigO_refl
        (fun n : ℕ ↦ (n : ℝ) / (Real.log n) ^ (1 / 4 : ℝ)) Filter.atTop).const_mul_left
        asymptConst).congr' hE_ev.symm Filter.EventuallyEq.rfl
  · refine Asymptotics.IsLittleO.congr' ?_ hε_ev.symm Filter.EventuallyEq.rfl
    rw [Asymptotics.isLittleO_const_iff (by norm_num : (1 : ℝ) ≠ 0)]
    have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hrpow : Filter.Tendsto (fun n : ℕ ↦ (Real.log n) ^ (1 / 4 : ℝ))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hlog
    exact hrpow.const_div_atTop asymptConst
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    simp only [E, ε, hn, ↓reduceIte]
    ring
  · by_cases hV : 2 ≤ Fintype.card V
    · obtain ⟨s, hs⟩ := exists_switching_nonMainEigenvalueCount_le G hV
      refine ⟨s, ?_⟩
      have hsum : (mainEigenvalueCount G s : ℝ) + (nonMainEigenvalueCount G s : ℝ) =
          (Fintype.card V : ℝ) := by
        exact_mod_cast mainEigenvalueCount_add_nonMainEigenvalueCount G s
      simp only [E, hV, ↓reduceIte]
      linarith
    · obtain ⟨s, hs⟩ := exists_switching_mainEigenvalueCount_eq_card_of_le_one G (by omega)
      refine ⟨s, ?_⟩
      simp [E, hV, hs]

end Theorem14

/-! ### 4. Asymptotic Switching Theorem (Distinct Eigenvalues) -/

section Theorem15

private lemma exists_switching_distinctNonMainEigenvalueCount_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hd : 2 ≤ G.toAllPos.spec.card) :
    ∃ s : V → ℤˣ,
      (distinctNonMainEigenvalueCount G s : ℝ) ≤
        asymptConst * ((G.toAllPos.spec.card : ℝ) /
          (Real.log G.toAllPos.spec.card) ^ (1 / 4 : ℝ)) :=
  exists_boolCubeToSwitching_le_of_integral_le
    (fun s ↦ (distinctNonMainEigenvalueCount G s : ℝ))
    (integral_distinctNonMainEigenvalueCount_le G hd)

/-- **Asymptotic distinct main-eigenvalue switching theorem (explicit-constant form)**: there
exists a universal constant `C > 0` such that every finite simple graph `G` on `V : Type u` with
`d = |spec(G)| ≥ 2` distinct eigenvalues admits a switching `s : V → ℤˣ` with
`M_*(s) ≥ d - C * (d / (log d)^(1/4))`. -/
theorem exists_switching_distinctMainEigenvalueCount_ge.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        2 ≤ G.toAllPos.spec.card →
          ∃ s : V → ℤˣ,
            (G.toAllPos.spec.card : ℝ) -
                C * ((G.toAllPos.spec.card : ℝ) /
                  (Real.log G.toAllPos.spec.card) ^ (1 / 4 : ℝ)) ≤
              (distinctMainEigenvalueCount G s : ℝ) := by
  refine ⟨asymptConst, asymptConst_pos, fun {V} _ G hd ↦ ?_⟩
  obtain ⟨s, hs⟩ := exists_switching_distinctNonMainEigenvalueCount_le G hd
  refine ⟨s, ?_⟩
  have hsum : (distinctMainEigenvalueCount G s : ℝ) +
      (distinctNonMainEigenvalueCount G s : ℝ) = (G.toAllPos.spec.card : ℝ) := by
    exact_mod_cast distinctMainEigenvalueCount_add_distinctNonMainEigenvalueCount G s
  linarith

/-- **Asymptotic distinct main-eigenvalue switching theorem (`IsBigO` form)**: there exists
`E(d) = O(d / (log d)^(1/4))` such that every finite simple graph `G` on `V : Type u` with
`d = |spec(G)| ≥ 2` distinct eigenvalues admits a switching `s` with `M_*(s) ≥ d - E(d)`. -/
theorem asymptotic_distinctMainEigenvalues.{u} :
    ∃ E : ℕ → ℝ,
      (E =O[Filter.atTop] fun d ↦ (d : ℝ) / (Real.log d) ^ (1 / 4 : ℝ)) ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        2 ≤ G.toAllPos.spec.card →
          ∃ s : V → ℤˣ,
            (G.toAllPos.spec.card : ℝ) - E G.toAllPos.spec.card ≤
              (distinctMainEigenvalueCount G s : ℝ) := by
  let E : ℕ → ℝ := fun d ↦
    if 2 ≤ d then asymptConst * ((d : ℝ) / (Real.log d) ^ (1 / 4 : ℝ)) else 0
  have hE_ev : E =ᶠ[Filter.atTop]
      fun d : ℕ ↦ asymptConst * ((d : ℝ) / (Real.log d) ^ (1 / 4 : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with d hd
    simp [E, hd]
  refine ⟨E, ?_, fun {V} _ G hd ↦ ?_⟩
  · exact ((Asymptotics.isBigO_refl
        (fun d : ℕ ↦ (d : ℝ) / (Real.log d) ^ (1 / 4 : ℝ)) Filter.atTop).const_mul_left
        asymptConst).congr' hE_ev.symm Filter.EventuallyEq.rfl
  · obtain ⟨s, hs⟩ := exists_switching_distinctNonMainEigenvalueCount_le G hd
    refine ⟨s, ?_⟩
    have hsum : (distinctMainEigenvalueCount G s : ℝ) +
        (distinctNonMainEigenvalueCount G s : ℝ) = (G.toAllPos.spec.card : ℝ) := by
      exact_mod_cast distinctMainEigenvalueCount_add_distinctNonMainEigenvalueCount G s
    simp only [E, hd, ↓reduceIte]
    linarith

end Theorem15

/-! ### 5. Concrete Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- `SimpleGraph.pathGraph 5` has `5` distinct eigenvalues. -/
theorem spec_card_pathGraph_five : (SimpleGraph.pathGraph 5).toAllPos.spec.card = 5 := by
  rw [SignedGraph.spec_toAllPos,
    SimpleGraph.spectrumMultiset_def, SimpleGraph.roots_charpoly_adjMatrix_real]
  have hinj : Function.Injective (SimpleGraph.pathGraph 5).adjEigenvalues := by
    intro a b hab
    have ha := SimpleGraph.adjEigenvalues_pathGraph_eq_pathAdjEigenvalue 5
      (Fin.cast (Fintype.card_fin 5) a)
    have hb := SimpleGraph.adjEigenvalues_pathGraph_eq_pathAdjEigenvalue 5
      (Fin.cast (Fintype.card_fin 5) b)
    simp only [Fin.cast_cast, Fin.cast_eq_self] at ha hb
    have heq := (SimpleGraph.pathAdjEigenvalue_strictAnti 5).injective
      (ha.symm.trans (hab.trans hb))
    exact Fin.cast_injective _ heq
  rw [← Finset.image_val_of_injOn hinj.injOn, Finset.val_toFinset,
    Finset.card_image_of_injective _ hinj]
  simp only [Finset.card_univ, Fintype.card_fin]

/-- `SimpleGraph.pathGraph 5` satisfies `2 ≤ |spec(G)|`. -/
theorem two_le_spec_card_pathGraph_five :
    2 ≤ (SimpleGraph.pathGraph 5).toAllPos.spec.card := by
  rw [spec_card_pathGraph_five]
  decide

/-- **Connected non-vacuity witness (`pathGraph 5`, order `5`)**: switching `![1, 1, 1, -1, 1]`
achieves `mainEigenvalueCount (SimpleGraph.pathGraph 5) s = 5`. -/
theorem mainEigenvalueCount_pathGraph_five :
    mainEigenvalueCount (SimpleGraph.pathGraph 5) ![1, 1, 1, -1, 1] = 5 := by
  have hall := SignedGraph.forall_isMainEigenvalue_signedSwitch_pathGraph_five
  dsimp only at hall
  exact (mainEigenvalueCount_eq_card_iff (SimpleGraph.pathGraph 5) ![1, 1, 1, -1, 1]).mpr hall

/-- **Connected non-vacuity witness (`pathGraph 5`, distinct eigenvalues)**: switching
`![1, 1, 1, -1, 1]` achieves `distinctMainEigenvalueCount (SimpleGraph.pathGraph 5) s = 5`. -/
theorem distinctMainEigenvalueCount_pathGraph_five :
    distinctMainEigenvalueCount (SimpleGraph.pathGraph 5) ![1, 1, 1, -1, 1] = 5 := by
  have hall := SignedGraph.forall_isMainEigenvalue_signedSwitch_pathGraph_five
  dsimp only at hall
  rw [(distinctMainEigenvalueCount_eq_card_iff (SimpleGraph.pathGraph 5) ![1, 1, 1, -1, 1]).mpr
    hall, spec_card_pathGraph_five]

private lemma charpoly_adjMatrix_completeGraph_two :
    ((SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ).charpoly =
      (Polynomial.X - 1) * (Polynomial.X + 1) := by
  apply Polynomial.funext
  intro t
  rw [Matrix.eval_charpoly, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply, SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj,
    Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, ↓reduceIte, not_true_eq_false, sub_zero,
    zero_sub, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_add]
  ring

private lemma charpoly_adjMatrix_completeGraph_three :
    ((SimpleGraph.completeGraph (Fin 3)).adjMatrix ℝ).charpoly =
      (Polynomial.X - 2) * (Polynomial.X + 1) ^ 2 := by
  apply Polynomial.funext
  intro t
  rw [Matrix.eval_charpoly, Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply, SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj,
    Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, ↓reduceIte, not_true_eq_false, sub_zero,
    zero_sub, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one]
  ring

/-- The disconnected graph `K₂ ⊕g K₃` has exact distinct spectrum `{-1, 1, 2}`. -/
theorem spec_completeGraph_two_sum_three :
    (SimpleGraph.completeGraph (Fin 2) ⊕g SimpleGraph.completeGraph (Fin 3)).toAllPos.spec =
      {-1, 1, 2} := by
  let G₂ := SimpleGraph.completeGraph (Fin 2) ⊕g SimpleGraph.completeGraph (Fin 3)
  have hchar : (G₂.adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 2) *
        (Polynomial.X - Polynomial.C (-1)) ^ 3 := by
    rw [SimpleGraph.adjMatrix_sum, Matrix.charpoly_fromBlocks_zero₁₂,
      charpoly_adjMatrix_completeGraph_two, charpoly_adjMatrix_completeGraph_three]
    simp only [map_one, map_neg, sub_neg_eq_add, map_ofNat]
    ring
  have hp_ne : (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C 2) *
      (Polynomial.X - Polynomial.C (-1)) ^ 3 ≠ 0 := by
    rw [← hchar]
    exact (Matrix.charpoly_monic _).ne_zero
  have h12 : (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C 2) ≠ 0 :=
    fun h0 ↦ hp_ne (by rw [h0, zero_mul])
  rw [SignedGraph.spec_toAllPos,
    SimpleGraph.spectrumMultiset_def, hchar, Polynomial.roots_mul hp_ne,
    Polynomial.roots_mul h12, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  ext lam
  simp only [Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_nsmul, Multiset.mem_singleton,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ((rfl | rfl) | ⟨_, rfl⟩)
    · right; left; rfl
    · right; right; rfl
    · left; rfl
  · rintro (rfl | rfl | rfl)
    · right; exact ⟨by decide, rfl⟩
    · left; left; rfl
    · left; right; rfl

/-- `K₂ ⊕g K₃` has `3` distinct eigenvalues. -/
theorem spec_card_completeGraph_two_sum_three :
    (SimpleGraph.completeGraph (Fin 2) ⊕g
      SimpleGraph.completeGraph (Fin 3)).toAllPos.spec.card = 3 := by
  rw [spec_completeGraph_two_sum_three]
  norm_num

/-- `K₂ ⊕g K₃` satisfies `2 ≤ |spec(G)|`. -/
theorem two_le_spec_card_completeGraph_two_sum_three :
    2 ≤ (SimpleGraph.completeGraph (Fin 2) ⊕g
      SimpleGraph.completeGraph (Fin 3)).toAllPos.spec.card := by
  rw [spec_card_completeGraph_two_sum_three]
  decide

private lemma forall_isMainEigenvalue_signedSwitch_completeGraph_two_sum_three :
    let G₂ := SimpleGraph.completeGraph (Fin 2) ⊕g SimpleGraph.completeGraph (Fin 3)
    let s : Fin 2 ⊕ Fin 3 → ℤˣ := Sum.elim ![1, 1] ![1, -1, 1]
    ∀ lam ∈ (G₂.signedSwitch s).spec, (G₂.signedSwitch s).IsMainEigenvalue lam := by
  intro G₂ s lam hlam
  rw [SimpleGraph.spec_signedSwitch, spec_completeGraph_two_sum_three] at hlam
  rw [SignedGraph.isMainEigenvalue_signedSwitch_iff]
  rcases Finset.mem_insert.mp hlam with rfl | hlam1
  · refine ⟨Sum.elim 0 ![1, -1, 0], ?_, ?_⟩
    · rw [SimpleGraph.mem_eigenspace_iff, SimpleGraph.adjMatrix_sum, Matrix.fromBlocks_mulVec]
      ext (i | j)
      · simp
      · simp only [Sum.elim_inr, Matrix.zero_mulVec, zero_add, Pi.smul_apply, smul_eq_mul,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three, SimpleGraph.adjMatrix_apply,
          SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj, Fin.isValue, ne_eq]
        fin_cases j <;> norm_num
    · simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
        SignedGraph.rademacherVec_apply, s]
  · rcases Finset.mem_insert.mp hlam1 with rfl | hlam2
    · refine ⟨Sum.elim ![1, 1] 0, ?_, ?_⟩
      · rw [SimpleGraph.mem_eigenspace_iff, SimpleGraph.adjMatrix_sum, Matrix.fromBlocks_mulVec]
        ext (i | j)
        · simp only [Sum.elim_inl, Matrix.zero_mulVec, add_zero, Pi.smul_apply, smul_eq_mul,
            Matrix.mulVec, dotProduct, Fin.sum_univ_two, SimpleGraph.adjMatrix_apply,
            SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj, Fin.isValue, ne_eq]
          fin_cases i <;> norm_num
        · simp
      · simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
          SignedGraph.rademacherVec_apply, s]
    · rw [Finset.mem_singleton] at hlam2
      subst hlam2
      refine ⟨Sum.elim 0 ![1, 1, 1], ?_, ?_⟩
      · rw [SimpleGraph.mem_eigenspace_iff, SimpleGraph.adjMatrix_sum, Matrix.fromBlocks_mulVec]
        ext (i | j)
        · simp
        · simp only [Sum.elim_inr, Matrix.zero_mulVec, zero_add, Pi.smul_apply, smul_eq_mul,
            Matrix.mulVec, dotProduct, Fin.sum_univ_three, SimpleGraph.adjMatrix_apply,
            SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj, Fin.isValue, ne_eq]
          fin_cases j <;> norm_num
      · simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
          SignedGraph.rademacherVec_apply, s]

/-- **Disconnected non-vacuity witness (`K₂ ⊕g K₃`, order `5`, `3` distinct eigenvalues)**: the
switching `Sum.elim ![1, 1] ![1, -1, 1]` makes all `5` eigenvalues (counted with multiplicity)
main. -/
theorem mainEigenvalueCount_completeGraph_two_sum_three :
    mainEigenvalueCount
      (SimpleGraph.completeGraph (Fin 2) ⊕g SimpleGraph.completeGraph (Fin 3))
      (Sum.elim ![1, 1] ![1, -1, 1]) = 5 := by
  have hall := forall_isMainEigenvalue_signedSwitch_completeGraph_two_sum_three
  dsimp only at hall
  have heq := (mainEigenvalueCount_eq_card_iff
    (SimpleGraph.completeGraph (Fin 2) ⊕g SimpleGraph.completeGraph (Fin 3))
    (Sum.elim ![1, 1] ![1, -1, 1])).mpr hall
  simpa [Fintype.card_sum, Fintype.card_fin] using heq

/-- **Disconnected non-vacuity witness (`K₂ ⊕g K₃`, distinct eigenvalues)**: the switching
`Sum.elim ![1, 1] ![1, -1, 1]` makes all `3` distinct eigenvalues main. -/
theorem distinctMainEigenvalueCount_completeGraph_two_sum_three :
    distinctMainEigenvalueCount
      (SimpleGraph.completeGraph (Fin 2) ⊕g SimpleGraph.completeGraph (Fin 3))
      (Sum.elim ![1, 1] ![1, -1, 1]) = 3 := by
  have hall := forall_isMainEigenvalue_signedSwitch_completeGraph_two_sum_three
  dsimp only at hall
  rw [(distinctMainEigenvalueCount_eq_card_iff
      (SimpleGraph.completeGraph (Fin 2) ⊕g SimpleGraph.completeGraph (Fin 3))
      (Sum.elim ![1, 1] ![1, -1, 1])).mpr hall,
    spec_card_completeGraph_two_sum_three]

end NonVacuityWitnesses

end Papers.arxiv_2609_27046
