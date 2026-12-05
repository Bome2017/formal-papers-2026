module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merve Karakas, Osama Hanna, Lin F. Yang,
   Christina Fragouli, "Best-Arm Identification with Noisy Actuation", arXiv:2604.02255 (v1),
   https://arxiv.org/abs/2604.02255. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Analysis.Real.Sqrt
public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import «Papers».arxiv_2604_02255.«ChannelZeroError»
public import «Papers».arxiv_2604_02255.«BanditChannel»
public import «Papers».arxiv_2604_02255.«MeasurableTraces»

/-!
# Packetized Successive Elimination (PSE) for Noisy Actuation

This module formalizes Section 5 and Appendix C of Karakas, Hanna, Yang, and Fragouli
(*Best-Arm Identification with Noisy Actuation*, `arXiv:2604.02255v1`), converting actuation
noise overhead from a multiplicative factor into an additive per-phase packet-installation
overhead when the agent can maintain state and execute multi-round plans:

1. **Confidence Radius, Phase Schedule & Elimination Rule (`Section 5.1`, `Algorithm 1`)**:
   - `pseConfRadius K δ t`: anytime confidence width $\beta(t) = \sqrt{2\log(8Kt^2/\delta)/t}$
     (`0` at `t = 0`), with per-phase budget $m_r = 2^{r-1}$ (`psePhaseBudget`) and cumulative
     sample count $t_r = 2^r - 1$ (`pseCumSamples`).
   - `pseEliminate` & `pseEliminate_sound`: deterministic phased elimination update computing
     $\mathrm{UCB}_a$, $\mathrm{LCB}_a$, $b_r \in \arg\max_{a \in S_r} \mathrm{LCB}_a$, and
     $S_{r+1} = \{a \in S_r : \mathrm{UCB}_a \ge \mathrm{LCB}_{b_r}\}$.
2. **Uniform Anytime Concentration (`Lemma \ref{lem:anytime-conc}`)**:
   - `prob_pseGoodEvent_ge`: under any $1$-sub-Gaussian bandit instance, the uniform confidence
     event $\mathcal E = \bigcap_{a \in \mathcal K} \bigcap_{t \ge 1}
     \{|\widehat\mu_a(t) - \mu_a| \le \beta(t)\}$ holds with probability at least $1 - \delta$.
3. **Clean Phased-SE, PSE Protocol & Counted-Sample Coupling (`Lemma \ref{lem:counted-coupling}`)**:
   - `cleanPSEAlg`: clean phased successive elimination algorithm (`CleanBAIAlgorithm K Unit`).
   - `pseProtocol`: stateful plan-packet protocol (`ActuationProtocol K Unit`) transmitting
     zero-error plan packets of lengths $(n_r)$ during hold-arm installation segments and
     executing plans $\mathrm{plan}(S_r, m_r)$ during counted execution segments.
   - `map_pseRawCleanOmega` and `pse_pathwise_coupling`: under `actuationMeasure W B`, the
     counted rewards have exact law `cleanMeasure B`, and whenever plan packets decode with zero
     error, `actuationEstimate` equals `cleanEstimate` and $\tau = N_{\mathrm{counted}} +
     \sum_{r=1}^R n_r$.
4. **Main Theorem & Typewriter Anchors (`Theorem \ref{thm:PSE}`, `Corollary \ref{cor:PSE-C5C6}`)**:
   - `pse_delta_correct` and `pse_stopTime_bound`: PSE is $\delta$-correct and satisfies
     $\tau \le N_{\mathrm{SE}}(\delta, \mu) + \sum_{r=1}^R n_r$ with probability
     at least $1 - \delta$.
   - `pse_typewriter_five_overhead` and `pse_typewriter_six_overhead`: explicit per-phase
     overhead bounds $n_r \le 6$ on $C_5$ and $n_r \le 4$ on $C_6$.
-/

@[expose] public section

namespace Papers.arxiv_2604_02255

open MeasureTheory ProbabilityTheory Finset InformationTheory

/-! ### 1. Confidence Radius, Phase Budgets & Elimination Step (`Section 5.1`) -/

section PhaseElimination

/-- Anytime confidence radius $\beta(t) = \sqrt{2 \log(8 K t^2 / \delta) / t}$ for $t \ge 1$,
and `0` for `t = 0` (`Section 5.1`, Paragraph *Confidence radius and phase schedule*). -/
noncomputable def pseConfRadius (K : ℕ) (δ : ℝ) (t : ℕ) : ℝ :=
  if t = 0 then 0
  else Real.sqrt (2 * Real.log (8 * (K : ℝ) * (t : ℝ) ^ 2 / δ) / (t : ℝ))

/-- `pseConfRadius` is always nonnegative. -/
lemma pseConfRadius_nonneg (K : ℕ) (δ : ℝ) (t : ℕ) : 0 ≤ pseConfRadius K δ t := by
  unfold pseConfRadius
  split_ifs
  · exact le_rfl
  · exact Real.sqrt_nonneg _

/-- Identity `(t : ℝ) * (pseConfRadius K δ t) ^ 2 = 2 * Real.log (8 * K * t ^ 2 / δ)` for `1 ≤ t`,
`0 < K`, and `0 < δ < 1`. -/
lemma mul_sq_pseConfRadius_eq {K : ℕ} (hK : 0 < K) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {t : ℕ} (ht : 1 ≤ t) :
    (t : ℝ) * (pseConfRadius K δ t) ^ 2 = 2 * Real.log (8 * (K : ℝ) * (t : ℝ) ^ 2 / δ) := by
  have ht0 : t ≠ 0 := by omega
  have hK_real : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have ht_real : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have harg : 1 ≤ 8 * (K : ℝ) * (t : ℝ) ^ 2 / δ := by
    rw [le_div_iff₀ hδ₀]
    nlinarith
  have hlog : 0 ≤ Real.log (8 * (K : ℝ) * (t : ℝ) ^ 2 / δ) := Real.log_nonneg harg
  have hinside : 0 ≤ 2 * Real.log (8 * (K : ℝ) * (t : ℝ) ^ 2 / δ) / (t : ℝ) := by positivity
  simp only [pseConfRadius, ht0, ↓reduceIte]
  rw [Real.sq_sqrt hinside]
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  field_simp [ht_pos.ne']

/-- Asymptotic decay `pseConfRadius K δ t → 0` as `t → ∞`, hence for any `Δ > 0` there exists
`T ≥ 1` with `4 * pseConfRadius K δ T < Δ`. -/
lemma exists_pseConfRadius_lt {K : ℕ} (hK : 0 < K) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ T : ℕ, 1 ≤ T ∧ 4 * pseConfRadius K δ T < Δ := by
  have hK_real : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  let A : ℝ := 8 * (K : ℝ) / δ
  have hA_pos : 0 < A := by positivity
  -- Bound `log(A * t^2) ≤ 4 * A * sqrt t` for all `t ≥ 1` via `log(u) ≤ u - 1` on `u = A * sqrt t`.
  have hlog_bound : ∀ t : ℕ, 1 ≤ t →
      Real.log (A * (t : ℝ) ^ 2) ≤ 4 * A * Real.sqrt (t : ℝ) := by
    intro t ht
    have ht_real : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hsqrt_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hu_pos : 0 < A * Real.sqrt (t : ℝ) := mul_pos hA_pos hsqrt_pos
    have h1 := Real.log_le_sub_one_of_pos hu_pos
    have hpow : (A * Real.sqrt (t : ℝ)) ^ 4 = A ^ 4 * (t : ℝ) ^ 2 := by
      calc (A * Real.sqrt (t : ℝ)) ^ 4
          = A ^ 4 * ((Real.sqrt (t : ℝ)) ^ 2) ^ 2 := by ring
        _ = A ^ 4 * (t : ℝ) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
    have hA_ge : 1 ≤ A := by
      dsimp only [A]
      rw [le_div_iff₀ hδ₀]
      nlinarith
    have hle4 : A * (t : ℝ) ^ 2 ≤ (A * Real.sqrt (t : ℝ)) ^ 4 := by
      rw [hpow]
      have hA2 : A ≤ A ^ 2 := by nlinarith
      have hA4_eq : A ^ 4 = A ^ 2 * A ^ 2 := by ring
      have : A ≤ A ^ 4 := by
        rw [hA4_eq]
        nlinarith [sq_nonneg A]
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have hlog_le : Real.log (A * (t : ℝ) ^ 2) ≤ Real.log ((A * Real.sqrt (t : ℝ)) ^ 4) :=
      Real.log_le_log (by positivity) hle4
    rw [Real.log_pow] at hlog_le
    push_cast at hlog_le
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((128 * A / Δ ^ 2) ^ 2)
  let T := max 1 N
  refine ⟨T, le_max_left 1 N, ?_⟩
  have hT1 : 1 ≤ T := le_max_left 1 N
  have hTN : (N : ℝ) ≤ (T : ℝ) := by exact_mod_cast le_max_right 1 N
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hsqrtT_gt : 128 * A / Δ ^ 2 < Real.sqrt (T : ℝ) := by
    have hnonneg : 0 ≤ 128 * A / Δ ^ 2 := by positivity
    rw [← Real.sqrt_sq hnonneg]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_of_lt_of_le hN hTN)
  have harg_eq : 8 * (K : ℝ) * (T : ℝ) ^ 2 / δ = A * (T : ℝ) ^ 2 := by
    dsimp only [A]; ring
  have hbeta_sq : (pseConfRadius K δ T) ^ 2 ≤ 8 * A / Real.sqrt (T : ℝ) := by
    have hmul := mul_sq_pseConfRadius_eq hK hδ₀ hδ₁ hT1
    rw [harg_eq] at hmul
    have hlb := hlog_bound T hT1
    have hT_eq : (T : ℝ) = Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) :=
      (Real.mul_self_sqrt hT_pos.le).symm
    have h1 : (T : ℝ) * (pseConfRadius K δ T) ^ 2 ≤ (T : ℝ) * (8 * A / Real.sqrt (T : ℝ)) := by
      calc (T : ℝ) * (pseConfRadius K δ T) ^ 2
          = 2 * Real.log (A * (T : ℝ) ^ 2) := hmul
        _ ≤ 2 * (4 * A * Real.sqrt (T : ℝ)) := by linarith
        _ = (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) * (8 * A / Real.sqrt (T : ℝ)) := by
            field_simp [hsqrtT_pos.ne']
            ring
        _ = (T : ℝ) * (8 * A / Real.sqrt (T : ℝ)) := by rw [← hT_eq]
    exact le_of_mul_le_mul_left h1 hT_pos
  have h16_lt : 16 * (pseConfRadius K δ T) ^ 2 < Δ ^ 2 := by
    have h2 : 8 * A / Real.sqrt (T : ℝ) < Δ ^ 2 / 16 := by
      rw [div_lt_div_iff₀ hsqrtT_pos (by norm_num : (0 : ℝ) < 16)]
      rw [div_lt_iff₀ (sq_pos_of_pos hΔ)] at hsqrtT_gt
      nlinarith
    linarith
  have hlhs_nonneg : 0 ≤ 4 * pseConfRadius K δ T :=
    mul_nonneg (by norm_num) (pseConfRadius_nonneg K δ T)
  nlinarith

/-- Per-phase counted pull budget $m_r = 2^r$ (indexed from $r = 0$, corresponding to $2^{r'-1}$
for $r' = r + 1 \ge 1$ in `Algorithm 1`). -/
def psePhaseBudget (r : ℕ) : ℕ := 2 ^ r

/-- Definitional unfolding of `psePhaseBudget`. -/
lemma psePhaseBudget_def (r : ℕ) : psePhaseBudget r = 2 ^ r := rfl

/-- Cumulative counted samples per surviving arm at the end of 0-indexed phase `r`
($r' = r + 1 \ge 1$): $t_{r'} = \sum_{j=0}^{r} 2^j = 2^{r+1} - 1$. -/
def pseCumSamples (r : ℕ) : ℕ := 2 ^ (r + 1) - 1

/-- Definitional unfolding of `pseCumSamples`. -/
lemma pseCumSamples_def (r : ℕ) : pseCumSamples r = 2 ^ (r + 1) - 1 := rfl

/-- `1 ≤ pseCumSamples r` for every `r : ℕ`. -/
lemma one_le_pseCumSamples (r : ℕ) : 1 ≤ pseCumSamples r := by
  dsimp only [pseCumSamples]
  have h : 2 ≤ 2 ^ (r + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  omega

/-- `r + 1 ≤ pseCumSamples r` for every `r : ℕ`. -/
lemma succ_le_pseCumSamples (r : ℕ) : r + 1 ≤ pseCumSamples r := by
  dsimp only [pseCumSamples]
  have h : r + 2 ≤ 2 ^ (r + 1) := by
    induction r with
    | zero => norm_num
    | succ r ih =>
      have : 2 ^ (r + 2) = 2 ^ (r + 1) + 2 ^ (r + 1) := by ring
      have : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
      omega
  omega

/-- Identity $t_r = t_{r-1} + m_r$. -/
lemma pseCumSamples_succ (r : ℕ) :
    pseCumSamples (r + 1) = pseCumSamples r + psePhaseBudget (r + 1) := by
  simp only [pseCumSamples, psePhaseBudget]
  have h1 : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
  have h2 : 2 ^ (r + 2) = 2 ^ (r + 1) + 2 ^ (r + 1) := by ring
  omega

/-- Deterministic elimination step at the end of 0-indexed phase `r` (`Algorithm 1`, lines 5–6):
given surviving set `S` (`S.Nonempty`) and updated empirical means `mean : Fin K → ℝ` at sample
count `t_r = pseCumSamples r`, selects `b_r ∈ argmax_{a ∈ S} LCB_a` and retains
`{a ∈ S : UCB_a ≥ LCB_{b_r}}`. -/
noncomputable def pseEliminate (K : ℕ) (δ : ℝ) (r : ℕ)
    (S : Finset (Fin K)) (hS : S.Nonempty) (mean : Fin K → ℝ) : Finset (Fin K) := by
  classical
  let β := pseConfRadius K δ (pseCumSamples r)
  let ucb : Fin K → ℝ := fun a ↦ mean a + β
  let lcb : Fin K → ℝ := fun a ↦ mean a - β
  have hmax_ne : (S.filter (fun b ↦ ∀ c ∈ S, lcb c ≤ lcb b)).Nonempty := by
    obtain ⟨b₀, hb₀S, hb₀max⟩ := Finset.exists_max_image S lcb hS
    exact ⟨b₀, Finset.mem_filter.mpr ⟨hb₀S, hb₀max⟩⟩
  let bStar := (S.filter (fun b ↦ ∀ c ∈ S, lcb c ≤ lcb b)).min' hmax_ne
  exact S.filter (fun a ↦ lcb bStar ≤ ucb a)

/-- `pseEliminate` always returns a subset of `S`. -/
lemma pseEliminate_subset (K : ℕ) (δ : ℝ) (r : ℕ)
    (S : Finset (Fin K)) (hS : S.Nonempty) (mean : Fin K → ℝ) :
    pseEliminate K δ r S hS mean ⊆ S := by
  classical
  unfold pseEliminate
  exact Finset.filter_subset _ S

/-- `pseEliminate` always returns a nonempty set (since `bStar` itself survives). -/
lemma pseEliminate_nonempty (K : ℕ) (δ : ℝ) (r : ℕ)
    (S : Finset (Fin K)) (hS : S.Nonempty) (mean : Fin K → ℝ) :
    (pseEliminate K δ r S hS mean).Nonempty := by
  classical
  unfold pseEliminate
  dsimp only
  have hmax_ne : (S.filter (fun b ↦ ∀ c ∈ S, mean c - pseConfRadius K δ (pseCumSamples r) ≤
      mean b - pseConfRadius K δ (pseCumSamples r))).Nonempty := by
    obtain ⟨b₀, hb₀S, hb₀max⟩ :=
      Finset.exists_max_image S (fun a ↦ mean a - pseConfRadius K δ (pseCumSamples r)) hS
    exact ⟨b₀, Finset.mem_filter.mpr ⟨hb₀S, hb₀max⟩⟩
  let bStar := (S.filter (fun b ↦ ∀ c ∈ S, mean c - pseConfRadius K δ (pseCumSamples r) ≤
      mean b - pseConfRadius K δ (pseCumSamples r))).min' hmax_ne
  have hbStar_mem : bStar ∈ S.filter (fun b ↦ ∀ c ∈ S,
      mean c - pseConfRadius K δ (pseCumSamples r) ≤
      mean b - pseConfRadius K δ (pseCumSamples r)) := Finset.min'_mem _ hmax_ne
  have hbStar_S : bStar ∈ S := (Finset.mem_filter.mp hbStar_mem).1
  refine ⟨bStar, Finset.mem_filter.mpr ⟨hbStar_S, ?_⟩⟩
  have hβ : 0 ≤ pseConfRadius K δ (pseCumSamples r) := pseConfRadius_nonneg K δ (pseCumSamples r)
  linarith

/-- Measurability of `mean ↦ pseEliminate K δ r S hS mean` on `Fin K → ℝ` via finite halfspace
characterization of the argmax minimum and UCB/LCB retention inequalities. -/
lemma measurable_pseEliminate (K : ℕ) (δ : ℝ) (r : ℕ)
    (S : Finset (Fin K)) (hS : S.Nonempty) :
    @Measurable (Fin K → ℝ) (Finset (Fin K)) _
      (MeasurableSpace.generateFrom (Set.range Set.singleton))
      (pseEliminate K δ r S hS) := by
  classical
  let mDisc : MeasurableSpace (Finset (Fin K)) :=
    MeasurableSpace.generateFrom (Set.range Set.singleton)
  have hsing : ∀ T : Finset (Fin K), @MeasurableSet (Finset (Fin K)) mDisc {T} :=
    fun T ↦ MeasurableSpace.measurableSet_generateFrom ⟨T, rfl⟩
  have : @MeasurableSingletonClass (Finset (Fin K)) mDisc :=
    { measurableSet_singleton := hsing }
  refine @measurable_of_countable_fibers (Fin K → ℝ) (Finset (Fin K)) _ mDisc _ _ fun T ↦ ?_
  set β := pseConfRadius K δ (pseCumSamples r)
  have hchar : ∀ mean : Fin K → ℝ,
      pseEliminate K δ r S hS mean = T ↔
        T ⊆ S ∧ ∃ b₀ ∈ S,
          (∀ c ∈ S, mean c - β ≤ mean b₀ - β) ∧
          (∀ b ∈ S, b < b₀ → ∃ c ∈ S, mean b - β < mean c - β) ∧
          (∀ a ∈ S, (a ∈ T ↔ mean b₀ - β ≤ mean a + β)) := by
    intro mean
    unfold pseEliminate
    dsimp only
    let lcb : Fin K → ℝ := fun a ↦ mean a - β
    let ucb : Fin K → ℝ := fun a ↦ mean a + β
    have hmax_ne : (S.filter (fun b ↦ ∀ c ∈ S, lcb c ≤ lcb b)).Nonempty := by
      obtain ⟨b₀, hb₀S, hb₀max⟩ := Finset.exists_max_image S lcb hS
      exact ⟨b₀, Finset.mem_filter.mpr ⟨hb₀S, hb₀max⟩⟩
    let bStar := (S.filter (fun b ↦ ∀ c ∈ S, lcb c ≤ lcb b)).min' hmax_ne
    have hbStar_mem : bStar ∈ S.filter (fun b ↦ ∀ c ∈ S, lcb c ≤ lcb b) :=
      Finset.min'_mem _ hmax_ne
    constructor
    · intro hT
      subst hT
      refine ⟨Finset.filter_subset _ S, bStar, (Finset.mem_filter.mp hbStar_mem).1,
        (Finset.mem_filter.mp hbStar_mem).2, fun b hbS hlt ↦ ?_, fun a haS ↦ ?_⟩
      · by_contra hno
        push Not at hno
        have hb_mem : b ∈ S.filter (fun b ↦ ∀ c ∈ S, lcb c ≤ lcb b) :=
          Finset.mem_filter.mpr ⟨hbS, hno⟩
        exact not_lt.mpr (Finset.min'_le _ b hb_mem) hlt
      · exact ⟨fun ha ↦ (Finset.mem_filter.mp ha).2,
          fun hle ↦ Finset.mem_filter.mpr ⟨haS, hle⟩⟩
    · rintro ⟨hTS, b₀, hb₀S, hb₀max, hb₀min, hret⟩
      have hbStar_eq : bStar = b₀ := by
        apply le_antisymm
        · exact Finset.min'_le _ b₀ (Finset.mem_filter.mpr ⟨hb₀S, hb₀max⟩)
        · by_contra hlt
          push Not at hlt
          obtain ⟨c, hcS, hlt_c⟩ := hb₀min bStar (Finset.mem_filter.mp hbStar_mem).1 hlt
          exact not_lt.mpr ((Finset.mem_filter.mp hbStar_mem).2 c hcS) hlt_c
      ext a
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨haS, hle⟩
        change lcb bStar ≤ ucb a at hle
        rw [hbStar_eq] at hle
        exact (hret a haS).mpr hle
      · intro haT
        refine ⟨hTS haT, ?_⟩
        change lcb bStar ≤ ucb a
        rw [hbStar_eq]
        exact (hret a (hTS haT)).mp haT
  by_cases hTS : T ⊆ S
  · have hpre : (pseEliminate K δ r S hS) ⁻¹' {T} =
        ⋃ b₀ ∈ S,
          ((⋂ c ∈ S, {mean : Fin K → ℝ | mean c - β ≤ mean b₀ - β}) ∩
           (⋂ b ∈ S.filter (fun b ↦ b < b₀),
             ⋃ c ∈ S, {mean : Fin K → ℝ | mean b - β < mean c - β}) ∩
           (⋂ a ∈ S, if a ∈ T then {mean : Fin K → ℝ | mean b₀ - β ≤ mean a + β}
             else {mean : Fin K → ℝ | mean a + β < mean b₀ - β})) := by
      ext mean
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hchar, hTS, true_and,
        Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_filter]
      refine exists_congr fun b₀ ↦ ?_
      rw [exists_prop]
      refine and_congr_right fun _ ↦ ?_
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨h1, fun b ⟨hbS, hlt⟩ ↦ by simpa only [exists_prop] using h2 b hbS hlt⟩,
          fun a haS ↦ ?_⟩
        by_cases haT : a ∈ T
        · simp only [haT, ↓reduceIte, Set.mem_ofPred_eq]
          exact (h3 a haS).mp haT
        · simp only [haT, ↓reduceIte, Set.mem_ofPred_eq]
          exact not_le.mp fun hle ↦ haT ((h3 a haS).mpr hle)
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun b hbS hlt ↦ by simpa only [exists_prop] using h2 b ⟨hbS, hlt⟩,
          fun a haS ↦ ?_⟩
        have h3a := h3 a haS
        by_cases haT : a ∈ T
        · simp only [haT, ↓reduceIte, Set.mem_ofPred_eq] at h3a
          exact ⟨fun _ ↦ h3a, fun _ ↦ haT⟩
        · simp only [haT, ↓reduceIte, Set.mem_ofPred_eq] at h3a
          exact ⟨fun h ↦ False.elim (haT h), fun hle ↦ False.elim ((not_le.mpr h3a) hle)⟩
    rw [hpre]
    refine Finset.measurableSet_biUnion S fun b₀ _ ↦ ?_
    refine ((Finset.measurableSet_biInter S fun c _ ↦ ?_).inter
      (Finset.measurableSet_biInter _ fun b _ ↦
        Finset.measurableSet_biUnion S fun c _ ↦ ?_)).inter
      (Finset.measurableSet_biInter S fun a _ ↦ ?_)
    · exact measurableSet_le ((measurable_pi_apply c).sub measurable_const)
        ((measurable_pi_apply b₀).sub measurable_const)
    · exact measurableSet_lt ((measurable_pi_apply b).sub measurable_const)
        ((measurable_pi_apply c).sub measurable_const)
    · split_ifs
      · exact measurableSet_le ((measurable_pi_apply b₀).sub measurable_const)
          ((measurable_pi_apply a).add measurable_const)
      · exact measurableSet_lt ((measurable_pi_apply a).add measurable_const)
          ((measurable_pi_apply b₀).sub measurable_const)
  · have hempty : (pseEliminate K δ r S hS) ⁻¹' {T} = ∅ := by
      ext mean
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hchar, hTS, false_and,
        Set.mem_empty_iff_false]
    rw [hempty]
    exact MeasurableSet.empty

/-- Elimination soundness on the good confidence event (`Lemma \ref{lem:elim-sound}`):
if `|mean a - μ a| ≤ β(t_r)` for all `a ∈ S`, then:
1. If `aStar ∈ S` maximizes `μ` over `S`, then `aStar ∈ pseEliminate K δ r S hS mean`.
2. Any `a ∈ S` with `4 * β(t_r) < μ aStar - μ a` satisfies `a ∉ pseEliminate K δ r S hS mean`. -/
theorem pseEliminate_sound {K : ℕ} {δ : ℝ} {r : ℕ}
    {S : Finset (Fin K)} (hS : S.Nonempty) {mean μ : Fin K → ℝ}
    (hconc : ∀ a ∈ S, |mean a - μ a| ≤ pseConfRadius K δ (pseCumSamples r))
    {aStar : Fin K} (haStar_S : aStar ∈ S) (haStar_max : ∀ b ∈ S, μ b ≤ μ aStar) :
    aStar ∈ pseEliminate K δ r S hS mean ∧
      ∀ a ∈ S, 4 * pseConfRadius K δ (pseCumSamples r) < μ aStar - μ a →
        a ∉ pseEliminate K δ r S hS mean := by
  classical
  unfold pseEliminate
  dsimp only
  set β := pseConfRadius K δ (pseCumSamples r)
  let lcb : Fin K → ℝ := fun a ↦ mean a - β
  let ucb : Fin K → ℝ := fun a ↦ mean a + β
  have hmax_ne : (S.filter (fun b ↦ ∀ c ∈ S, lcb c ≤ lcb b)).Nonempty := by
    obtain ⟨b₀, hb₀S, hb₀max⟩ := Finset.exists_max_image S lcb hS
    exact ⟨b₀, Finset.mem_filter.mpr ⟨hb₀S, hb₀max⟩⟩
  let bStar := (S.filter (fun b ↦ ∀ c ∈ S, lcb c ≤ lcb b)).min' hmax_ne
  have hbStar_mem : bStar ∈ S.filter (fun b ↦ ∀ c ∈ S, lcb c ≤ lcb b) :=
    Finset.min'_mem _ hmax_ne
  have hbStar_S : bStar ∈ S := (Finset.mem_filter.mp hbStar_mem).1
  have hbStar_max : ∀ c ∈ S, lcb c ≤ lcb bStar := (Finset.mem_filter.mp hbStar_mem).2
  have haStar_bounds := abs_le.mp (hconc aStar haStar_S)
  have hbStar_bounds := abs_le.mp (hconc bStar hbStar_S)
  have hucb_aStar : μ aStar ≤ ucb aStar := by
    dsimp only [ucb]; linarith [haStar_bounds.1]
  have hlcb_bStar_le : lcb bStar ≤ μ aStar := by
    dsimp only [lcb]
    have h1 : mean bStar - β ≤ μ bStar := by linarith [hbStar_bounds.2]
    exact h1.trans (haStar_max bStar hbStar_S)
  refine ⟨Finset.mem_filter.mpr ⟨haStar_S, hlcb_bStar_le.trans hucb_aStar⟩, fun a haS hgap ↦ ?_⟩
  intro ha_mem
  have hret : lcb bStar ≤ ucb a := (Finset.mem_filter.mp ha_mem).2
  have ha_bounds := abs_le.mp (hconc a haS)
  have hucb_a : ucb a ≤ μ a + 2 * β := by
    dsimp only [ucb]; linarith [ha_bounds.2]
  have hlcb_aStar : μ aStar - 2 * β ≤ lcb aStar := by
    dsimp only [lcb]; linarith [ha_bounds.1]
  have hlcb_ge : μ aStar - 2 * β ≤ lcb bStar := hlcb_aStar.trans (hbStar_max aStar haStar_S)
  linarith

end PhaseElimination

/-! ### 2. Uniform Anytime Concentration (`Lemma \ref{lem:anytime-conc}`) -/

section AnytimeConcentration

/-- Empirical mean of the first `t` reward draws of arm `a` in a clean reward stream
`ωCln : CleanOmega K`. -/
noncomputable def cleanArmEmpMean {K : ℕ} (ωCln : CleanOmega K) (a : Fin K) (t : ℕ) : ℝ :=
  if t = 0 then 0 else (∑ s ∈ Finset.range t, ωCln s a) / (t : ℝ)

/-- Uniform anytime confidence event (`Lemma \ref{lem:anytime-conc}`):
$\mathcal E = \bigcap_{a \in [K]} \bigcap_{t \ge 1} \{|\widehat\mu_a(t) - \mu_a| \le \beta(t)\}$. -/
def pseGoodEvent (K : ℕ) (δ : ℝ) (B : BanditInstance K) : Set (CleanOmega K) :=
  {ωCln : CleanOmega K | ∀ (a : Fin K) (t : ℕ), 1 ≤ t →
    |cleanArmEmpMean ωCln a t - armMean B a| ≤ pseConfRadius K δ t}

private lemma sum_inv_sq_range_lt_two (N : ℕ) :
    ∑ t ∈ Finset.range N, (1 : ℝ) / ((t + 1 : ℝ) ^ 2) < 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    cases N with
    | zero =>
      simp
    | succ M =>
      have hbound : ∑ t ∈ Finset.range (M + 2), (1 : ℝ) / ((t + 1 : ℝ) ^ 2) ≤
          2 - 1 / ((M + 2 : ℝ)) := by
        clear ih
        induction M with
        | zero =>
          simp [Finset.sum_range_succ]
          norm_num
        | succ k ihk =>
          rw [Finset.sum_range_succ]
          have hstep : (1 : ℝ) / (((k + 2 : ℕ) + 1 : ℝ) ^ 2) ≤
              1 / ((k + 2 : ℝ)) - 1 / ((k + 3 : ℝ)) := by
            have hk0 : (0 : ℝ) < (k + 2 : ℝ) := by positivity
            have hk1 : (0 : ℝ) < (k + 3 : ℝ) := by positivity
            rw [div_sub_div _ _ hk0.ne' hk1.ne']
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            push_cast
            nlinarith
          have hk_cast : ((k + 1 : ℕ) : ℝ) + 2 = (k + 3 : ℝ) := by push_cast; ring
          rw [hk_cast]
          linarith [ihk, hstep]
      have hpos : (0 : ℝ) < 1 / ((M + 2 : ℝ)) := by positivity
      linarith

private lemma single_arm_time_tail_le {K : ℕ} {B : BanditInstance K} (hB : IsProbBandit B)
    (hSub : IsSubgaussianBandit B 1) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (a : Fin K) (t : ℕ) (ht : 1 ≤ t) :
    (cleanMeasure B).real
      {ωCln : CleanOmega K | pseConfRadius K δ t < |cleanArmEmpMean ωCln a t - armMean B a|} ≤
      δ / (4 * (K : ℝ) * (t : ℝ) ^ 2) := by
  have : ∀ b : Fin K, IsProbabilityMeasure (B.rewardMeasure b) := hB
  have : IsProbabilityMeasure (cleanMeasure B) := isProbabilityMeasure_cleanMeasure hB
  have hK_pos : 0 < K := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 a)
  have hK_real : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have ht_real : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have ht0 : t ≠ 0 := by omega
  let X : ℕ → CleanOmega K → ℝ := fun s ωCln ↦ ωCln s a - armMean B a
  have hX_meas : ∀ s : ℕ, Measurable (X s) := by
    intro s
    dsimp only [X]
    exact ((measurable_pi_apply a).comp (@measurable_pi_apply ℕ (fun _ ↦ Fin K → ℝ) _ s)).sub
      measurable_const
  have hX_map : ∀ s : ℕ, (cleanMeasure B).map (X s) =
      (B.rewardMeasure a).map (fun x : ℝ ↦ x - armMean B a) := by
    intro s
    have hcomp : X s = (fun x : ℝ ↦ x - armMean B a) ∘
        (fun x : Fin K → ℝ ↦ x a) ∘ (fun ωCln : CleanOmega K ↦ ωCln s) := rfl
    have heval_s : (cleanMeasure B).map (fun ωCln : CleanOmega K ↦ ωCln s) =
        Measure.pi B.rewardMeasure := by
      rw [cleanMeasure_def]
      exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ Measure.pi B.rewardMeasure) s
    have heval_a : (Measure.pi B.rewardMeasure).map (fun x : Fin K → ℝ ↦ x a) =
        B.rewardMeasure a :=
      (measurePreserving_eval B.rewardMeasure a).map_eq
    have hmeas_sub1 : Measurable (fun x : ℝ ↦ x - armMean B a) :=
      Measurable.sub_const measurable_id (armMean B a)
    have hmeas_s : Measurable (fun ωCln : CleanOmega K ↦ ωCln s) :=
      @measurable_pi_apply ℕ (fun _ ↦ Fin K → ℝ) _ s
    rw [hcomp, ← Measure.map_map hmeas_sub1 ((measurable_pi_apply a).comp hmeas_s),
      ← Measure.map_map (measurable_pi_apply a) hmeas_s, heval_s, heval_a]
  have hX_indep : iIndepFun X (cleanMeasure B) := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hX_meas]
    let projA : CleanOmega K → (ℕ → ℝ) := fun ωCln s ↦ ωCln s a
    have hprojA : Measurable projA := Measurable.of_eval fun s ↦
      (measurable_pi_apply a).comp (@measurable_pi_apply ℕ (fun _ ↦ Fin K → ℝ) _ s)
    have hcomp : (fun ωCln : CleanOmega K ↦ fun s ↦ X s ωCln) =
        (fun y : ℕ → ℝ ↦ fun s ↦ y s - armMean B a) ∘ projA := rfl
    have hmap_a : (cleanMeasure B).map projA =
        Measure.infinitePi (fun _ : ℕ ↦ B.rewardMeasure a) := by
      rw [cleanMeasure_def, Measure.infinitePi_map_pi
        (fun _ : ℕ ↦ Measure.pi B.rewardMeasure) (fun _ ↦ measurable_pi_apply a)]
      simp only [(measurePreserving_eval B.rewardMeasure a).map_eq]
    have hmeas_sub : Measurable (fun y : ℕ → ℝ ↦ fun s ↦ y s - armMean B a) :=
      Measurable.of_eval fun s ↦ (measurable_pi_apply s).sub measurable_const
    have hsub1 : Measurable (fun x : ℝ ↦ x - armMean B a) :=
      Measurable.sub_const measurable_id (armMean B a)
    rw [hcomp, ← Measure.map_map hmeas_sub hprojA, hmap_a,
      Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ B.rewardMeasure a)
        (f := fun _ x ↦ x - armMean B a) (fun _ ↦ hsub1)]
    simp only [hX_map]
  have hX_subG : ∀ s : ℕ, HasSubgaussianMGF (X s) 1 (cleanMeasure B) := by
    intro s
    have hmeas_sub1 : Measurable (fun x : ℝ ↦ x - armMean B a) :=
      Measurable.sub_const measurable_id (armMean B a)
    rw [← HasSubgaussianMGF.id_map_iff (hX_meas s).aemeasurable, hX_map s,
      HasSubgaussianMGF.id_map_iff hmeas_sub1.aemeasurable]
    exact hSub a
  set β := pseConfRadius K δ t
  have hβ_nonneg : 0 ≤ β := pseConfRadius_nonneg K δ t
  have hε_nonneg : 0 ≤ (t : ℝ) * β := mul_nonneg ht_real.le hβ_nonneg
  have hexp_val : Real.exp (-((t : ℝ) * β) ^ 2 / (2 * (t : ℝ) * (1 : ℝ))) =
      δ / (8 * (K : ℝ) * (t : ℝ) ^ 2) := by
    have hsq : ((t : ℝ) * β) ^ 2 = (t : ℝ) * ((t : ℝ) * β ^ 2) := by ring
    rw [hsq, mul_sq_pseConfRadius_eq hK_pos hδ₀ hδ₁ ht]
    have hdiv : -((t : ℝ) * (2 * Real.log (8 * (K : ℝ) * (t : ℝ) ^ 2 / δ))) /
        (2 * (t : ℝ) * 1) = -Real.log (8 * (K : ℝ) * (t : ℝ) ^ 2 / δ) := by
      field_simp [ht_real.ne']
    rw [hdiv, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hupper : (cleanMeasure B).real
      {ωCln : CleanOmega K | (t : ℝ) * β ≤ ∑ s ∈ Finset.range t, X s ωCln} ≤
      δ / (8 * (K : ℝ) * (t : ℝ) ^ 2) := by
    have h1 : (cleanMeasure B).real
        {ωCln : CleanOmega K | (t : ℝ) * β ≤ ∑ s ∈ Finset.range t, X s ωCln} ≤
        Real.exp (-((t : ℝ) * β) ^ 2 / (2 * (t : ℝ) * (1 : ℝ))) :=
      HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hX_indep
        (fun s _ ↦ hX_subG s) hε_nonneg
    exact h1.trans_eq hexp_val
  have hneg_indep : iIndepFun (fun s ωCln ↦ -X s ωCln) (cleanMeasure B) :=
    hX_indep.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)
  have hlower : (cleanMeasure B).real
      {ωCln : CleanOmega K | (t : ℝ) * β ≤ ∑ s ∈ Finset.range t, (-X s ωCln)} ≤
      δ / (8 * (K : ℝ) * (t : ℝ) ^ 2) := by
    have h1 : (cleanMeasure B).real
        {ωCln : CleanOmega K | (t : ℝ) * β ≤ ∑ s ∈ Finset.range t, (-X s ωCln)} ≤
        Real.exp (-((t : ℝ) * β) ^ 2 / (2 * (t : ℝ) * (1 : ℝ))) :=
      HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hneg_indep
        (fun s _ ↦ (hX_subG s).neg) hε_nonneg
    exact h1.trans_eq hexp_val
  have hsub : {ωCln : CleanOmega K | β < |cleanArmEmpMean ωCln a t - armMean B a|} ⊆
      {ωCln : CleanOmega K | (t : ℝ) * β ≤ ∑ s ∈ Finset.range t, X s ωCln} ∪
      {ωCln : CleanOmega K | (t : ℝ) * β ≤ ∑ s ∈ Finset.range t, (-X s ωCln)} := by
    intro ωCln hω
    simp only [Set.mem_ofPred_eq, cleanArmEmpMean, ht0, ↓reduceIte] at hω
    have hmul : (t : ℝ) * β < |∑ s ∈ Finset.range t, ωCln s a - (t : ℝ) * armMean B a| := by
      have hdiv_eq : (∑ s ∈ Finset.range t, ωCln s a) / (t : ℝ) - armMean B a =
          (∑ s ∈ Finset.range t, ωCln s a - (t : ℝ) * armMean B a) / (t : ℝ) := by
        field_simp [ht_real.ne']
      rw [hdiv_eq, abs_div, abs_of_pos ht_real, lt_div_iff₀ ht_real] at hω
      linarith
    have hsum_eq : ∑ s ∈ Finset.range t, X s ωCln =
        ∑ s ∈ Finset.range t, ωCln s a - (t : ℝ) * armMean B a := by
      simp [X, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.sum_neg_distrib, hsum_eq]
    rcases le_abs.mp hmul.le with hpos | hneg
    · exact Or.inl hpos
    · exact Or.inr (by linarith)
  calc (cleanMeasure B).real
        {ωCln : CleanOmega K | β < |cleanArmEmpMean ωCln a t - armMean B a|}
      ≤ (cleanMeasure B).real
          ({ωCln : CleanOmega K | (t : ℝ) * β ≤ ∑ s ∈ Finset.range t, X s ωCln} ∪
           {ωCln : CleanOmega K | (t : ℝ) * β ≤ ∑ s ∈ Finset.range t, (-X s ωCln)}) :=
        measureReal_mono hsub
    _ ≤ (cleanMeasure B).real
          {ωCln : CleanOmega K | (t : ℝ) * β ≤ ∑ s ∈ Finset.range t, X s ωCln} +
        (cleanMeasure B).real
          {ωCln : CleanOmega K | (t : ℝ) * β ≤ ∑ s ∈ Finset.range t, (-X s ωCln)} :=
        measureReal_union_le _ _
    _ ≤ δ / (8 * (K : ℝ) * (t : ℝ) ^ 2) + δ / (8 * (K : ℝ) * (t : ℝ) ^ 2) :=
        add_le_add hupper hlower
    _ = δ / (4 * (K : ℝ) * (t : ℝ) ^ 2) := by ring

/-- Uniform anytime concentration (`Lemma \ref{lem:anytime-conc}`):
for any $1$-sub-Gaussian bandit instance `B` and $\delta \in (0, 1)$,
$\Pr(\mathcal E) \ge 1 - \delta$. -/
theorem prob_pseGoodEvent_ge {K : ℕ} {B : BanditInstance K} (hB : IsProbBandit B)
    (hSub : IsSubgaussianBandit B 1) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    1 - δ ≤ (cleanMeasure B).real (pseGoodEvent K δ B) := by
  have : ∀ b : Fin K, IsProbabilityMeasure (B.rewardMeasure b) := hB
  have : IsProbabilityMeasure (cleanMeasure B) := isProbabilityMeasure_cleanMeasure hB
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have huniv : pseGoodEvent 0 δ B = Set.univ := by
      ext ωCln; simp [pseGoodEvent]
    rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
    linarith
  · have hK_real : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    let badArm : Fin K → Set (CleanOmega K) := fun a ↦
      ⋃ k : ℕ, {ωCln : CleanOmega K |
        pseConfRadius K δ (k + 1) < |cleanArmEmpMean ωCln a (k + 1) - armMean B a|}
    have hbadArm_le : ∀ a : Fin K, (cleanMeasure B).real (badArm a) ≤ δ / (2 * (K : ℝ)) := by
      intro a
      have hsumm : Summable (fun k : ℕ ↦ δ / (4 * (K : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2)) := by
        have hrpow : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
          Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
        have hbase : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) ^ 2)) := by
          refine hrpow.congr fun n ↦ ?_
          rw [one_div]; norm_cast
        have h1 : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ 2)) := by
          simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hbase
        have h2 : Summable (fun k : ℕ ↦ (δ / (4 * (K : ℝ))) * ((1 : ℝ) / ((k + 1 : ℝ) ^ 2))) :=
          h1.mul_left (δ / (4 * (K : ℝ)))
        refine h2.congr fun k ↦ ?_
        push_cast; field_simp [hK_real.ne']
      have htsum_le : ∑' k : ℕ, δ / (4 * (K : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2) ≤
          δ / (2 * (K : ℝ)) := by
        refine hsumm.tsum_le_of_sum_le fun s ↦ ?_
        obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
        calc ∑ k ∈ s, δ / (4 * (K : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2)
            ≤ ∑ k ∈ Finset.range N, δ / (4 * (K : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ ↦ by positivity
          _ = (δ / (4 * (K : ℝ))) * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℝ) ^ 2) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              push_cast
              field_simp [hK_real.ne']
          _ ≤ (δ / (4 * (K : ℝ))) * 2 :=
              mul_le_mul_of_nonneg_left (sum_inv_sq_range_lt_two N).le (by positivity)
          _ = δ / (2 * (K : ℝ)) := by
              field_simp [hK_real.ne']
              norm_num
      have hsub_summ : Summable (fun k : ℕ ↦ (cleanMeasure B).real
          {ωCln : CleanOmega K |
            pseConfRadius K δ (k + 1) < |cleanArmEmpMean ωCln a (k + 1) - armMean B a|}) :=
        Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
          (fun k ↦ single_arm_time_tail_le hB hSub hδ₀ hδ₁ a (k + 1) (by omega)) hsumm
      have hne_top : ∑' k : ℕ, (cleanMeasure B)
          {ωCln : CleanOmega K |
            pseConfRadius K δ (k + 1) < |cleanArmEmpMean ωCln a (k + 1) - armMean B a|} ≠ ⊤ := by
        have hlhs : ∀ k : ℕ, (cleanMeasure B)
            {ωCln : CleanOmega K |
              pseConfRadius K δ (k + 1) < |cleanArmEmpMean ωCln a (k + 1) - armMean B a|} =
            ENNReal.ofReal ((cleanMeasure B).real
              {ωCln : CleanOmega K |
                pseConfRadius K δ (k + 1) < |cleanArmEmpMean ωCln a (k + 1) - armMean B a|}) := by
          intro k
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        simp_rw [hlhs]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsub_summ]
        exact ENNReal.ofReal_ne_top
      have hle_union : (cleanMeasure B).real (badArm a) ≤
          ∑' k : ℕ, (cleanMeasure B).real
            {ωCln : CleanOmega K |
              pseConfRadius K δ (k + 1) < |cleanArmEmpMean ωCln a (k + 1) - armMean B a|} := by
        have hle_enn : (cleanMeasure B) (badArm a) ≤
            ∑' k : ℕ, (cleanMeasure B)
              {ωCln : CleanOmega K |
                pseConfRadius K δ (k + 1) < |cleanArmEmpMean ωCln a (k + 1) - armMean B a|} :=
          measure_iUnion_le _
        simp only [measureReal_def]
        rw [← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)]
        exact ENNReal.toReal_mono hne_top hle_enn
      calc (cleanMeasure B).real (badArm a)
          ≤ ∑' k : ℕ, (cleanMeasure B).real
              {ωCln : CleanOmega K |
                pseConfRadius K δ (k + 1) < |cleanArmEmpMean ωCln a (k + 1) - armMean B a|} :=
            hle_union
        _ ≤ ∑' k : ℕ, δ / (4 * (K : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2) :=
            Summable.tsum_le_tsum (fun k ↦ single_arm_time_tail_le hB hSub hδ₀ hδ₁ a (k + 1)
              (by omega)) hsub_summ hsumm
        _ ≤ δ / (2 * (K : ℝ)) := htsum_le
    have hcompl_sub : (pseGoodEvent K δ B)ᶜ ⊆ ⋃ a : Fin K, badArm a := by
      intro ωCln hω
      simp only [Set.mem_compl_iff, pseGoodEvent, Set.mem_ofPred_eq, not_forall, not_le] at hω
      obtain ⟨a, t, ht, hlt⟩ := hω
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨k, hlt⟩⟩
    have hbad_total : (cleanMeasure B).real (pseGoodEvent K δ B)ᶜ ≤ δ := by
      calc (cleanMeasure B).real (pseGoodEvent K δ B)ᶜ
          ≤ (cleanMeasure B).real (⋃ a : Fin K, badArm a) := measureReal_mono hcompl_sub
        _ ≤ ∑ a : Fin K, (cleanMeasure B).real (badArm a) := measureReal_iUnion_fintype_le _
        _ ≤ ∑ _a : Fin K, δ / (2 * (K : ℝ)) := Finset.sum_le_sum fun a _ ↦ hbadArm_le a
        _ = (K : ℝ) * (δ / (2 * (K : ℝ))) := by simp
        _ = δ / 2 := by field_simp [hK_real.ne']
        _ ≤ δ := by linarith
    have hmeas_good : MeasurableSet (pseGoodEvent K δ B) := by
      have heq : pseGoodEvent K δ B =
          ⋂ (a : Fin K) (k : ℕ), {ωCln : CleanOmega K |
            |cleanArmEmpMean ωCln a (k + 1) - armMean B a| ≤ pseConfRadius K δ (k + 1)} := by
        ext ωCln
        simp only [pseGoodEvent, Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · intro h a k; exact h a (k + 1) (by omega)
        · intro h a t ht
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
          exact h a k
      rw [heq]
      refine MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun k ↦ ?_
      have hmeas_emp : Measurable (fun ωCln : CleanOmega K ↦
          |cleanArmEmpMean ωCln a (k + 1) - armMean B a|) := by
        have hk0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
        simp only [cleanArmEmpMean, hk0, ↓reduceIte]
        have hsum_meas : Measurable (fun ωCln : CleanOmega K ↦
            ∑ s ∈ Finset.range (k + 1), ωCln s a) :=
          Finset.measurable_sum _ fun s _ ↦ (measurable_pi_apply a).comp (measurable_pi_apply s)
        exact continuous_abs.measurable.comp ((hsum_meas.div_const _).sub measurable_const)
      exact hmeas_emp measurableSet_Iic
    have hcompl_eq : (cleanMeasure B).real (pseGoodEvent K δ B)ᶜ =
        1 - (cleanMeasure B).real (pseGoodEvent K δ B) := by
      simp only [measureReal_def]
      rw [measure_compl hmeas_good (measure_ne_top _ _), measure_univ,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    linarith

end AnytimeConcentration

/-! ### 3. Clean Phased-SE & Stateful PSE Protocol (`Algorithm 1`, `Appendix C`) -/

section PSEProtocol

/-- Canonical sorted list of active arms in `S`. -/
def pseSortedArms {K : ℕ} (S : Finset (Fin K)) : List (Fin K) :=
  S.sort (· ≤ ·)

/-- Length of `pseSortedArms S` equals `S.card`. -/
@[simp] lemma length_pseSortedArms {K : ℕ} (S : Finset (Fin K)) :
    (pseSortedArms S).length = S.card :=
  Finset.length_sort (· ≤ ·)

/-- Every element of `pseSortedArms S` belongs to `S`. -/
lemma mem_pseSortedArms_iff {K : ℕ} (S : Finset (Fin K)) (a : Fin K) :
    a ∈ pseSortedArms S ↔ a ∈ S :=
  Finset.mem_sort (· ≤ ·)

/-- Number of counted pulls executed in phase `r` (`|S_r| * 2^r`). -/
def pseExecLen {K : ℕ} (S : Finset (Fin K)) (r : ℕ) : ℕ :=
  S.card * psePhaseBudget r

/-- Definitional unfolding of `pseExecLen`. -/
lemma pseExecLen_def {K : ℕ} (S : Finset (Fin K)) (r : ℕ) :
    pseExecLen S r = S.card * psePhaseBudget r := rfl

/-- `1 ≤ pseExecLen S r` whenever `S.Nonempty`. -/
lemma one_le_pseExecLen {K : ℕ} {S : Finset (Fin K)} (hS : S.Nonempty) (r : ℕ) :
    1 ≤ pseExecLen S r := by
  dsimp only [pseExecLen, psePhaseBudget]
  have h1 : 1 ≤ S.card := Finset.card_pos.mpr hS
  have h2 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  exact Nat.mul_pos h1 h2

/-- Arm pulled at offset `j < S.card * 2^r` during the execution of `plan(S, 2^r)`:
iterates over `pseSortedArms S` in `2^r` round-robin passes so each arm in `S` is pulled `2^r`
times. -/
def psePlanArm {K : ℕ} (hK : 0 < K) (S : Finset (Fin K)) (j : ℕ) : Fin K :=
  (pseSortedArms S).getD (j % S.card) ⟨0, hK⟩

/-- `psePlanArm hK S j ∈ S` whenever `S.Nonempty`. -/
lemma psePlanArm_mem {K : ℕ} (hK : 0 < K) {S : Finset (Fin K)} (hS : S.Nonempty) (j : ℕ) :
    psePlanArm hK S j ∈ S := by
  dsimp only [psePlanArm]
  have hcard : 0 < S.card := Finset.card_pos.mpr hS
  have hlt : j % S.card < (pseSortedArms S).length := by
    rw [length_pseSortedArms]
    exact Nat.mod_lt j hcard
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    ← mem_pseSortedArms_iff]
  exact List.getElem_mem hlt

/-- Each arm `a ∈ S` is scheduled at `2^r` distinct offsets in `Finset.range (S.card * 2^r)`. -/
lemma count_psePlanArm_eq {K : ℕ} (hK : 0 < K) {S : Finset (Fin K)} {a : Fin K} (ha : a ∈ S)
    (r : ℕ) :
    ((Finset.range (pseExecLen S r)).filter (fun j ↦ psePlanArm hK S j = a)).card =
      psePhaseBudget r := by
  have hmem_list : a ∈ pseSortedArms S := (mem_pseSortedArms_iff S a).mpr ha
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem_list
  rw [length_pseSortedArms] at hidx_lt
  have hcard_pos : 0 < S.card := by omega
  have hnodup : (pseSortedArms S).Nodup := Finset.sort_nodup S (· ≤ ·)
  have hbij : (Finset.range (pseExecLen S r)).filter (fun j ↦ psePlanArm hK S j = a) =
      (Finset.range (psePhaseBudget r)).image (fun q ↦ q * S.card + idx) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, pseExecLen]
    constructor
    · rintro ⟨hj_lt, hj_arm⟩
      dsimp only [psePlanArm] at hj_arm
      have hmod_lt : j % S.card < (pseSortedArms S).length := by
        rw [length_pseSortedArms]; exact Nat.mod_lt j hcard_pos
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmod_lt, Option.getD_some,
        ← hidx_eq] at hj_arm
      have hmod_eq : j % S.card = idx :=
        (List.Nodup.getElem_inj_iff hnodup).mp hj_arm
      refine ⟨j / S.card, ?_, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul hcard_pos).mpr (by simpa [mul_comm] using hj_lt)
      · rw [← hmod_eq, Nat.div_add_mod']
    · rintro ⟨q, hq_lt, rfl⟩
      refine ⟨?_, ?_⟩
      · calc q * S.card + idx < q * S.card + S.card := by omega
          _ = (q + 1) * S.card := by ring
          _ ≤ psePhaseBudget r * S.card := Nat.mul_le_mul_right S.card (by omega)
          _ = S.card * psePhaseBudget r := by ring
      · dsimp only [psePlanArm]
        have hmod : (q * S.card + idx) % S.card = idx := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hidx_lt]
        have hlt' : (q * S.card + idx) % S.card < (pseSortedArms S).length := by
          rw [length_pseSortedArms, hmod]; exact hidx_lt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some]
        simp only [hmod, hidx_eq]
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro q₁ q₂ heq
    dsimp only at heq
    have hdiv : (q₁ * S.card + idx) / S.card = (q₂ * S.card + idx) / S.card := by rw [heq]
    rw [Nat.mul_comm q₁, Nat.mul_comm q₂] at hdiv
    rw [Nat.mul_add_div hcard_pos, Nat.mul_add_div hcard_pos,
      Nat.div_eq_of_lt hidx_lt] at hdiv
    omega

/-- Type of admissible non-empty active arm subsets $\mathcal P_r$ (`Section 5.1`,
`Corollary \ref{cor:PSE-C5C6}`): $|\mathcal P_r| = 2^K - 1$. -/
abbrev PSEPlanSet (K : ℕ) := {S : Finset (Fin K) // S.Nonempty}

/-- `Fintype.card (PSEPlanSet K) = 2 ^ K - 1`. -/
lemma card_psePlanSet (K : ℕ) : Fintype.card (PSEPlanSet K) = 2 ^ K - 1 := by
  classical
  have hcompl : Fintype.card (PSEPlanSet K) + 1 = Fintype.card (Finset (Fin K)) := by
    have heq : Fintype.card (PSEPlanSet K) =
        (Finset.univ.filter (fun S : Finset (Fin K) ↦ S.Nonempty)).card := by
      rw [Fintype.card_subtype]
    rw [heq]
    have hsplit := Finset.card_filter_add_card_filter_not
      (fun S : Finset (Fin K) ↦ S.Nonempty) (s := (Finset.univ : Finset (Finset (Fin K))))
    have hemp : (Finset.univ.filter (fun S : Finset (Fin K) ↦ ¬ S.Nonempty)).card = 1 := by
      have heq0 : Finset.univ.filter (fun S : Finset (Fin K) ↦ ¬ S.Nonempty) = {∅} := by
        ext S; simp [Finset.not_nonempty_iff_eq_empty]
      rw [heq0, Finset.card_singleton]
    rw [Finset.card_univ] at hsplit
    omega
  rw [Fintype.card_finset, Fintype.card_fin] at hcompl
  omega

/-- Replay clean history `h : Fin t → Fin K × ℝ` across phases `0, 1, ...` for `cleanPSEAlg`:
tracks `(phaseStart, S, cumSum)` and either returns the next arm pull `Sum.inl a` inside phase
`r` or terminates with `Sum.inr (S.min' hS)` once `S.card ≤ 1`. -/
noncomputable def pseCleanReplay {K : ℕ} (hK : 0 < K) (δ : ℝ) :
    ∀ (_fuel _r _phaseStart : ℕ) (_S : Finset (Fin K)) (_cumSum : Fin K → ℝ)
      (t : ℕ) (_h : Fin t → Fin K × ℝ), (Fin K ⊕ Fin K)
  | 0, _, _, _, _, _, _ => Sum.inr ⟨0, hK⟩
  | fuel' + 1, r, phaseStart, S, cumSum, t, h =>
    if hS : S.Nonempty then
      if _hcard : 1 < S.card then
        let L := pseExecLen S r
        if _hlt : t < phaseStart + L then
          Sum.inl (psePlanArm hK S (t - phaseStart))
        else
          let phaseArmSum : Fin K → ℝ := fun a ↦
            ∑ j ∈ Finset.range L,
              if hs : phaseStart + j < t then
                if psePlanArm hK S j = a then (h ⟨phaseStart + j, hs⟩).2 else 0
              else 0
          let newCumSum : Fin K → ℝ := fun a ↦ cumSum a + phaseArmSum a
          let tEnd := pseCumSamples r
          let newMean : Fin K → ℝ := fun a ↦
            if tEnd = 0 then 0 else newCumSum a / (tEnd : ℝ)
          let S' := pseEliminate K δ r S hS newMean
          @pseCleanReplay K hK δ fuel' (r + 1) (phaseStart + L) S' newCumSum t h
      else
        Sum.inr (S.min' hS)
    else
      Sum.inr ⟨0, hK⟩

/-- Clean Phased Successive Elimination (`cleanPSEAlg`, `Appendix C` Step 2) packaged as a
`CleanBAIAlgorithm K Unit`. -/
noncomputable def cleanPSEAlg (K : ℕ) (hK : 0 < K) (δ : ℝ) : CleanBAIAlgorithm K Unit where
  decide t _ h := pseCleanReplay hK δ (t + 1) 0 0 Finset.univ (fun _ ↦ 0) t h

/-- Learner state-machine replay for `pseProtocol` (`Algorithm 1`): transmits `(code r).enc`
during the `n r` installation slots of phase `r`, collects rewards during the `|S_r| * 2^r`
execution slots (ignoring installation rewards), and updates `S_{r+1}` via `pseEliminate`. -/
noncomputable def pseLearnerStateReplay {K : ℕ} (hK : 0 < K) (δ : ℝ) (n : ℕ → ℕ)
    (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K)) :
    ∀ (_fuel _r _phaseStart : ℕ) (_S : Finset (Fin K)) (_cumSum : Fin K → ℝ)
      (t : ℕ) (_h : Fin t → Fin K × ℝ), (Fin K ⊕ Fin K)
  | 0, _, _, _, _, _, _ => Sum.inr ⟨0, hK⟩
  | fuel' + 1, r, phaseStart, S, cumSum, t, h =>
    if hS : S.Nonempty then
      if _hcard : 1 < S.card then
        let L := pseExecLen S r
        if hge : phaseStart ≤ t then
          if hoff : t < phaseStart + n r then
            Sum.inl ((code r).enc ⟨S, hS⟩
              ⟨t - phaseStart, Nat.sub_lt_left_of_lt_add hge hoff⟩)
          else if _hlt : t < phaseStart + n r + L then
            Sum.inl ⟨0, hK⟩
          else
            let execStart := phaseStart + n r
            let phaseArmSum : Fin K → ℝ := fun a ↦
              ∑ j ∈ Finset.range L,
                if hs : execStart + j < t then
                  if psePlanArm hK S j = a then (h ⟨execStart + j, hs⟩).2 else 0
                else 0
            let newCumSum : Fin K → ℝ := fun a ↦ cumSum a + phaseArmSum a
            let tEnd := pseCumSamples r
            let newMean : Fin K → ℝ := fun a ↦
              if tEnd = 0 then 0 else newCumSum a / (tEnd : ℝ)
            let S' := pseEliminate K δ r S hS newMean
            @pseLearnerStateReplay K hK δ n code fuel' (r + 1) (execStart + L) S' newCumSum t h
        else
          Sum.inl ⟨0, hK⟩
      else
        Sum.inr (S.min' hS)
    else
      Sum.inr ⟨0, hK⟩

/-- `pseLearnerStateReplay` at fuel `0`. -/
lemma pseLearnerStateReplay_zero {K : ℕ} (hK : 0 < K) (δ : ℝ) (n : ℕ → ℕ)
    (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K))
    (r phaseStart : ℕ) (S : Finset (Fin K)) (cumSum : Fin K → ℝ)
    (t : ℕ) (h : Fin t → Fin K × ℝ) :
    pseLearnerStateReplay hK δ n code 0 r phaseStart S cumSum t h = Sum.inr ⟨0, hK⟩ := rfl

/-- `pseLearnerStateReplay` at fuel `fuel' + 1`. -/
lemma pseLearnerStateReplay_succ {K : ℕ} (hK : 0 < K) (δ : ℝ) (n : ℕ → ℕ)
    (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K))
    (fuel' r phaseStart : ℕ) (S : Finset (Fin K)) (cumSum : Fin K → ℝ)
    (t : ℕ) (h : Fin t → Fin K × ℝ) :
    pseLearnerStateReplay hK δ n code (fuel' + 1) r phaseStart S cumSum t h =
      if hS : S.Nonempty then
        if _hcard : 1 < S.card then
          let L := pseExecLen S r
          if hge : phaseStart ≤ t then
            if hoff : t < phaseStart + n r then
              Sum.inl ((code r).enc ⟨S, hS⟩
                ⟨t - phaseStart, Nat.sub_lt_left_of_lt_add hge hoff⟩)
            else if _hlt : t < phaseStart + n r + L then
              Sum.inl ⟨0, hK⟩
            else
              let execStart := phaseStart + n r
              let phaseArmSum : Fin K → ℝ := fun a ↦
                ∑ j ∈ Finset.range L,
                  if hs : execStart + j < t then
                    if psePlanArm hK S j = a then (h ⟨execStart + j, hs⟩).2 else 0
                  else 0
              let newCumSum : Fin K → ℝ := fun a ↦ cumSum a + phaseArmSum a
              let tEnd := pseCumSamples r
              let newMean : Fin K → ℝ := fun a ↦
                if tEnd = 0 then 0 else newCumSum a / (tEnd : ℝ)
              let S' := pseEliminate K δ r S hS newMean
              @pseLearnerStateReplay K hK δ n code fuel' (r + 1) (execStart + L) S' newCumSum t h
          else
            Sum.inl ⟨0, hK⟩
        else
          Sum.inr (S.min' hS)
      else
        Sum.inr ⟨0, hK⟩ := rfl

/-- Agent state-machine replay for `pseProtocol` (`Algorithm 1`): during the `n r` installation
slots of phase `r`, executes hold arm `holdArm`; once the `n r` channel symbols of the packet are
received, decodes `S_dec := ((code r).dec yPacket).1` and executes `psePlanArm hK S_dec j` during
the `S_dec.card * 2^r` execution slots, updating `holdArm` to the last arm pulled in phase `r`. -/
def pseAgentReplay {K : ℕ} (hK : 0 < K) (n : ℕ → ℕ)
    (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K)) :
    ∀ (_fuel _r _phaseStart : ℕ) (_holdArm : Fin K) (t : ℕ) (_y : Fin (t + 1) → Fin K), Fin K
  | 0, _, _, holdArm, _, _ => holdArm
  | fuel' + 1, r, phaseStart, holdArm, t, y =>
    if _hoff : t < phaseStart + n r then
      holdArm
    else
      let yPacket : Fin (n r) → Fin K := fun k ↦ y ⟨phaseStart + k.val, by omega⟩
      let S_dec := ((code r).dec yPacket).1
      let L := pseExecLen S_dec r
      let execStart := phaseStart + n r
      if _hlt : t < execStart + L then
        psePlanArm hK S_dec (t - execStart)
      else
        let nextHold := if 0 < L then psePlanArm hK S_dec (L - 1) else holdArm
        @pseAgentReplay K hK n code fuel' (r + 1) (execStart + L) nextHold t y

/-- `pseAgentReplay` at fuel `0`. -/
lemma pseAgentReplay_zero {K : ℕ} (hK : 0 < K) (n : ℕ → ℕ)
    (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K))
    (r phaseStart : ℕ) (holdArm : Fin K) (t : ℕ) (y : Fin (t + 1) → Fin K) :
    pseAgentReplay hK n code 0 r phaseStart holdArm t y = holdArm := rfl

/-- `pseAgentReplay` at fuel `fuel' + 1`. -/
lemma pseAgentReplay_succ {K : ℕ} (hK : 0 < K) (n : ℕ → ℕ)
    (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K))
    (fuel' r phaseStart : ℕ) (holdArm : Fin K) (t : ℕ) (y : Fin (t + 1) → Fin K) :
    pseAgentReplay hK n code (fuel' + 1) r phaseStart holdArm t y =
      if _hoff : t < phaseStart + n r then
        holdArm
      else
        let yPacket : Fin (n r) → Fin K := fun k ↦ y ⟨phaseStart + k.val, by omega⟩
        let S_dec := ((code r).dec yPacket).1
        let L := pseExecLen S_dec r
        let execStart := phaseStart + n r
        if _hlt : t < execStart + L then
          psePlanArm hK S_dec (t - execStart)
        else
          let nextHold := if 0 < L then psePlanArm hK S_dec (L - 1) else holdArm
          @pseAgentReplay K hK n code fuel' (r + 1) (execStart + L) nextHold t y := rfl

/-- Packetized Successive Elimination (`pseProtocol`, `Algorithm 1`, `Section 5.1`):
given per-phase blocklengths `(n r)` and plan packet codes `(code r)` for `PSEPlanSet K`,
returns the stateful `ActuationProtocol K Unit`. -/
noncomputable def pseProtocol (K : ℕ) (hK : 0 < K) (δ : ℝ) (n : ℕ → ℕ)
    (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K)) :
    ActuationProtocol K Unit where
  learner t _ h := pseLearnerStateReplay hK δ n code (t + 1) 0 0 Finset.univ (fun _ ↦ 0) t h
  agent t y := pseAgentReplay hK n code (t + 1) 0 0 ⟨0, hK⟩ t y

/-- Definitional unfolding of `pseProtocol`. -/
lemma pseProtocol_def (K : ℕ) (hK : 0 < K) (δ : ℝ) (n : ℕ → ℕ)
    (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K)) :
    pseProtocol K hK δ n code =
      { learner := fun t _ h ↦
          pseLearnerStateReplay hK δ n code (t + 1) 0 0 Finset.univ (fun _ ↦ 0) t h
        agent := fun t y ↦ pseAgentReplay hK n code (t + 1) 0 0 ⟨0, hK⟩ t y } := rfl

end PSEProtocol

/-! ### 4. Counted-Sample Coupling (`Lemma \ref{lem:counted-coupling}`) -/

section CountedCoupling

/-- Single-phase transition of the unbounded PSE schedule state
`(phaseStart_r, countedSoFar_r, S_r, cumSum_r)`. -/
noncomputable def psePhaseStep {K : ℕ} (hK : 0 < K) (δ : ℝ) (n : ℕ → ℕ)
    (ω : ActuationOmega K) (r : ℕ)
    (st : ℕ × ℕ × Finset (Fin K) × (Fin K → ℝ)) :
    ℕ × ℕ × Finset (Fin K) × (Fin K → ℝ) :=
  let phaseStart := st.1
  let countedSoFar := st.2.1
  let S := st.2.2.1
  let cumSum := st.2.2.2
  if hS : S.Nonempty then
    let execStart := phaseStart + n r
    let L := pseExecLen S r
    let phaseArmSum : Fin K → ℝ := fun a ↦
      ∑ j ∈ Finset.range L,
        if psePlanArm hK S j = a then (ω (execStart + j)).2 a else 0
    let newCumSum : Fin K → ℝ := fun a ↦ cumSum a + phaseArmSum a
    let tEnd := pseCumSamples r
    let newMean : Fin K → ℝ := fun a ↦ if tEnd = 0 then 0 else newCumSum a / (tEnd : ℝ)
    (execStart + L, countedSoFar + L, pseEliminate K δ r S hS newMean, newCumSum)
  else
    st

/-- Definitional unfolding of `psePhaseStep`. -/
lemma psePhaseStep_def {K : ℕ} (hK : 0 < K) (δ : ℝ) (n : ℕ → ℕ)
    (ω : ActuationOmega K) (r : ℕ)
    (st : ℕ × ℕ × Finset (Fin K) × (Fin K → ℝ)) :
    psePhaseStep hK δ n ω r st =
      let phaseStart := st.1
      let countedSoFar := st.2.1
      let S := st.2.2.1
      let cumSum := st.2.2.2
      if hS : S.Nonempty then
        let execStart := phaseStart + n r
        let L := pseExecLen S r
        let phaseArmSum : Fin K → ℝ := fun a ↦
          ∑ j ∈ Finset.range L,
            if psePlanArm hK S j = a then (ω (execStart + j)).2 a else 0
        let newCumSum : Fin K → ℝ := fun a ↦ cumSum a + phaseArmSum a
        let tEnd := pseCumSamples r
        let newMean : Fin K → ℝ := fun a ↦ if tEnd = 0 then 0 else newCumSum a / (tEnd : ℝ)
        (execStart + L, countedSoFar + L, pseEliminate K δ r S hS newMean, newCumSum)
      else
        st := rfl

/-- Unbounded phase schedule progression on an actuation trajectory `ω : ActuationOmega K`:
`pseScheduleState hK δ n code ω r` returns `(phaseStart_r, countedSoFar_r, S_r, cumSum_r)`
where every phase `r` advances by `n r` installation slots followed by `L_r = |S_r| * 2^r`
counted execution slots (continuing even after `|S_r| = 1` so every counted slot index `s : ℕ`
is well-defined). -/
noncomputable def pseScheduleState {K : ℕ} (hK : 0 < K) (δ : ℝ) (n : ℕ → ℕ)
    (_code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K))
    (ω : ActuationOmega K) : ℕ → ℕ × ℕ × Finset (Fin K) × (Fin K → ℝ)
  | 0 => (0, 0, Finset.univ, fun _ ↦ 0)
  | r + 1 => psePhaseStep hK δ n ω r (pseScheduleState hK δ n _code ω r)

/-- `pseScheduleState` at phase `0`. -/
lemma pseScheduleState_zero {K : ℕ} (hK : 0 < K) (δ : ℝ) (n : ℕ → ℕ)
    (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K))
    (ω : ActuationOmega K) :
    pseScheduleState hK δ n code ω 0 = (0, 0, Finset.univ, fun _ ↦ 0) := rfl

/-- `pseScheduleState` at phase `r + 1`. -/
lemma pseScheduleState_succ {K : ℕ} (hK : 0 < K) (δ : ℝ) (n : ℕ → ℕ)
    (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K))
    (ω : ActuationOmega K) (r : ℕ) :
    pseScheduleState hK δ n code ω (r + 1) =
      psePhaseStep hK δ n ω r (pseScheduleState hK δ n code ω r) := rfl

/-- Active set `S_r` in `pseScheduleState` is always nonempty. -/
lemma pseScheduleState_nonempty {K : ℕ} (hK : 0 < K) (δ : ℝ) (n : ℕ → ℕ)
    (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K))
    (ω : ActuationOmega K) (r : ℕ) :
    (pseScheduleState hK δ n code ω r).2.2.1.Nonempty := by
  induction r with
  | zero => exact ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  | succ r ih =>
    dsimp only [pseScheduleState, psePhaseStep]
    simp only [ih, ↓reduceDIte]
    exact pseEliminate_nonempty K δ r _ _ _

/-- `countedSoFar_r` grows by at least `1` in every phase (`r ≤ countedSoFar_r`). -/
lemma le_pseScheduleState_counted {K : ℕ} (hK : 0 < K) (δ : ℝ) (n : ℕ → ℕ)
    (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K))
    (ω : ActuationOmega K) (r : ℕ) :
    r ≤ (pseScheduleState hK δ n code ω r).2.1 := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    have hne := pseScheduleState_nonempty hK δ n code ω r
    have hL : 1 ≤ pseExecLen (pseScheduleState hK δ n code ω r).2.2.1 r :=
      one_le_pseExecLen hne r
    dsimp only [pseScheduleState, psePhaseStep]
    simp only [hne, ↓reduceDIte]
    omega

end CountedCoupling

end Papers.arxiv_2604_02255
