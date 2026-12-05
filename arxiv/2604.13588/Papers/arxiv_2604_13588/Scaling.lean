module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai-Chun Chen, I-Hsiang Wang, "On the
   Information Velocity over a Tandem of Erasure Channels", arXiv:2604.13588 (v1),
   https://arxiv.org/abs/2604.13588. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2604_13588.Formulation

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Information Velocity, Message Scaling Regimes, and Erasure-Probability Assumption

This module establishes finite-delay feasibility of local relay policies via block-repetition
coding, the causal propagation lower bound `k ≤ minDelay`, the formal definition and monotonicity
properties of information velocity (`\label{def:IV}`), the polynomial and linear message-length
scaling regimes, and the standing assumption on link erasure probabilities
(`\label{assumption:erasure_prob}`).

## Main declarations

- `Papers.«arxiv-2604.13588».localMinDelay_nonempty`,
  `Papers.«arxiv-2604.13588».gsiMinDelay_nonempty`,
  `Papers.«arxiv-2604.13588».gsiErrorProb_ge_half_of_lt`,
  `Papers.«arxiv-2604.13588».le_gsiMinDelay_of_pos`,
  `Papers.«arxiv-2604.13588».le_gsiMinDelay_of_lt_one`: block-repetition nonemptiness of feasible
  delays and causal propagation lower bound `k ≤ minDelay`.
- `Papers.«arxiv-2604.13588».infoVelocity`, `Papers.«arxiv-2604.13588».infoVelocity_nonneg`,
  `Papers.«arxiv-2604.13588».infoVelocity_gsi_le_one`,
  `Papers.«arxiv-2604.13588».infoVelocity_local_le_gsi`,
  `Papers.«arxiv-2604.13588».infoVelocity_mono_msg_eventually`,
  `Papers.«arxiv-2604.13588».le_infoVelocity_of_eventually_minDelay_le`,
  `Papers.«arxiv-2604.13588».infoVelocity_le_of_eventually_le`: information velocity
  (`\label{def:IV}`), GSI comparison, message-size monotonicity, and asymptotic upper/lower bound
  criteria.
- `Papers.«arxiv-2604.13588».IsPolyMsgScaling`, `Papers.«arxiv-2604.13588».polyMsgSeq`,
  `Papers.«arxiv-2604.13588».isPolyMsgScaling_polyMsgSeq`,
  `Papers.«arxiv-2604.13588».IsLinearMsgScaling`, `Papers.«arxiv-2604.13588».linearMsgSeq`,
  `Papers.«arxiv-2604.13588».isLinearMsgScaling_linearMsgSeq`,
  `Papers.«arxiv-2604.13588».IsPolyMsgScaling.eventually_ge_const`,
  `Papers.«arxiv-2604.13588».IsLinearMsgScaling.eventually_ge_poly`: polynomial and linear message
  scaling regimes and eventual dominance across regimes.
- `Papers.«arxiv-2604.13588».AssumptionErasureProb`,
  `Papers.«arxiv-2604.13588».assumptionErasureProb_const`,
  `Papers.«arxiv-2604.13588».AssumptionErasureProb.one_le`,
  `Papers.«arxiv-2604.13588».AssumptionErasureProb.pos`: standing erasure probability assumption
  (`\label{assumption:erasure_prob}`).

## Source correspondence

Corresponds to `arXiv_v1/sec_formulation.tex`
(`\label{def:IV}`, `\label{assumption:erasure_prob}`) and the first four monotonicity inequalities
of `\label{thm: conv_hetero_fb}` in `arXiv:2604.13588v1`.
-/

public section

namespace Papers.arxiv_2604_13588

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-! ### Block-Repetition Feasibility (`localMinDelay_nonempty`) -/

private theorem repTime_lt {m k B : ℕ} (j : Fin m) (i : Fin k) (r : Fin B) :
    j.1 * (k * B) + i.1 * B + r.1 < m * k * B := by
  have h1 : i.1 * B + r.1 < (i.1 + 1) * B := by
    rw [add_mul, one_mul]
    omega
  have h2 : (i.1 + 1) * B ≤ k * B := Nat.mul_le_mul_right B i.2
  have h3 : j.1 * (k * B) + (i.1 * B + r.1) < (j.1 + 1) * (k * B) := by
    rw [add_mul, one_mul]
    omega
  have h4 : (j.1 + 1) * (k * B) ≤ m * (k * B) := Nat.mul_le_mul_right (k * B) j.2
  rw [mul_assoc m k B]
  omega

private def repTime (m k B : ℕ) (j : Fin m) (i : Fin k) (r : Fin B) : Fin (m * k * B) :=
  ⟨j.1 * (k * B) + i.1 * B + r.1, repTime_lt j i r⟩

private theorem repTime_inj {m k B : ℕ} {j₁ j₂ : Fin m} {i₁ i₂ : Fin k} {r₁ r₂ : Fin B}
    (h : repTime m k B j₁ i₁ r₁ = repTime m k B j₂ i₂ r₂) :
    j₁ = j₂ ∧ i₁ = i₂ ∧ r₁ = r₂ := by
  have hv : j₁.1 * (k * B) + i₁.1 * B + r₁.1 = j₂.1 * (k * B) + i₂.1 * B + r₂.1 :=
    congrArg Fin.val h
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) r₁.2
  have hkB : 0 < k * B := Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) i₁.2) hB
  have hb1 : i₁.1 * B + r₁.1 < k * B := by
    have : i₁.1 * B + r₁.1 < (i₁.1 + 1) * B := by rw [add_mul, one_mul]; omega
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right B i₁.2)
  have hb2 : i₂.1 * B + r₂.1 < k * B := by
    have : i₂.1 * B + r₂.1 < (i₂.1 + 1) * B := by rw [add_mul, one_mul]; omega
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right B i₂.2)
  have hj : j₁.1 = j₂.1 := by
    have hd1 : (j₁.1 * (k * B) + (i₁.1 * B + r₁.1)) / (k * B) = j₁.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hkB, Nat.div_eq_of_lt hb1, zero_add]
    have hd2 : (j₂.1 * (k * B) + (i₂.1 * B + r₂.1)) / (k * B) = j₂.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hkB, Nat.div_eq_of_lt hb2, zero_add]
    rw [← hd1, ← hd2, show j₁.1 * (k * B) + (i₁.1 * B + r₁.1) =
      j₂.1 * (k * B) + (i₂.1 * B + r₂.1) by omega]
  have hir : i₁.1 * B + r₁.1 = i₂.1 * B + r₂.1 := by
    rw [hj] at hv
    omega
  have hi : i₁.1 = i₂.1 := by
    have hd1 : (i₁.1 * B + r₁.1) / B = i₁.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt r₁.2, zero_add]
    have hd2 : (i₂.1 * B + r₂.1) / B = i₂.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt r₂.2, zero_add]
    rw [← hd1, ← hd2, hir]
  have hr : r₁.1 = r₂.1 := by
    rw [hi] at hir
    omega
  exact ⟨Fin.ext hj, Fin.ext hi, Fin.ext hr⟩

private theorem repTime_lt_succ {m k B : ℕ} (j : Fin m) (idx : ℕ) (hidx : idx + 1 < k)
    (r' r : Fin B) :
    (repTime m k B j ⟨idx, Nat.lt_of_succ_lt hidx⟩ r').1 <
      (repTime m k B j ⟨idx + 1, hidx⟩ r).1 := by
  simp only [repTime]
  rw [add_mul, one_mul]
  omega

private def firstSomeFin {B : ℕ} (f : Fin B → BECOutput) : Bool :=
  (List.ofFn f).findSome? id |>.getD false

private theorem firstSomeFin_eq_of_exists {B : ℕ} {f : Fin B → BECOutput} {b : Bool}
    (hall : ∀ r : Fin B, ∀ b', f r = some b' → b' = b)
    (hex : ∃ r : Fin B, f r = some b) :
    firstSomeFin f = b := by
  rw [firstSomeFin]
  obtain ⟨r₀, hr₀⟩ := hex
  have hmem : some b ∈ List.ofFn f := by
    rw [List.mem_ofFn]
    exact ⟨r₀, hr₀⟩
  have hne : (List.ofFn f).findSome? id ≠ none := by
    intro hnone
    rw [List.findSome?_eq_none_iff] at hnone
    have := hnone (some b) hmem
    simp at this
  obtain ⟨b', hb'⟩ := Option.ne_none_iff_exists'.mp hne
  have hmem' : some b' ∈ List.ofFn f := by
    obtain ⟨l₁, x, l₂, hy, hx, _⟩ := List.findSome?_eq_some_iff.mp hb'
    simp only [id_eq] at hx
    subst hx
    rw [hy]
    simp
  rw [List.mem_ofFn] at hmem'
  obtain ⟨r₁, hr₁⟩ := hmem'
  have hbb' : b' = b := hall r₁ b' hr₁
  rw [hb', hbb']
  rfl

private def repPolicy (m k B : ℕ) (hk : 0 < k) :
    LocalRelayPolicy m k (m * k * B) where
  srcTx n msg :=
    let jVal := n.1 / (k * B)
    let rem := n.1 % (k * B)
    let iVal := rem / B
    if iVal = 0 then
      if hj : jVal < m then bitOfMsg msg ⟨jVal, hj⟩ else false
    else
      false
  relayTx idx n rx :=
    let jVal := n.1 / (k * B)
    let rem := n.1 % (k * B)
    let iVal := rem / B
    if iVal = idx.1 + 1 then
      if hj : jVal < m then
        firstSomeFin fun r : Fin B ↦
          let prevTime := repTime m k B ⟨jVal, hj⟩ idx r
          if hlt : prevTime.1 < n.1 then rx ⟨prevTime.1, hlt⟩ else none
      else
        false
    else
      false
  decode rx :=
    msgOfBits fun j : Fin m ↦
      firstSomeFin fun r : Fin B ↦
        rx (repTime m k B j ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ r)

private theorem repPolicy_decode {m k B : ℕ} (hk : 0 < k)
    (rx : Fin (m * k * B) → BECOutput) :
    (repPolicy m k B hk).decode rx =
      msgOfBits fun j : Fin m ↦
        firstSomeFin fun r : Fin B ↦
          rx (repTime m k B j ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ r) :=
  rfl

private theorem repPolicy_srcTx_repTime {m k B : ℕ} (hk : 0 < k) (hB : 0 < B)
    (msg : Fin (2 ^ m)) (j : Fin m) (r : Fin B) :
    (repPolicy m k B hk).srcTx (repTime m k B j ⟨0, hk⟩ r) msg = bitOfMsg msg j := by
  have hkB : 0 < k * B := Nat.mul_pos hk hB
  have hrem : r.1 < k * B := lt_of_lt_of_le r.2 (Nat.le_mul_of_pos_left B hk)
  have hjdiv : (repTime m k B j ⟨0, hk⟩ r).1 / (k * B) = j.1 := by
    simp only [repTime, zero_mul, add_zero]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hkB, Nat.div_eq_of_lt hrem, zero_add]
  have hjmod : (repTime m k B j ⟨0, hk⟩ r).1 % (k * B) = r.1 := by
    simp only [repTime, zero_mul, add_zero]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]
  have hidiv : ((repTime m k B j ⟨0, hk⟩ r).1 % (k * B)) / B = 0 := by
    rw [hjmod, Nat.div_eq_of_lt r.2]
  simp only [repPolicy, hidiv, ↓reduceIte, hjdiv, j.2, ↓reduceDIte]

private theorem repPolicy_relayTx_repTime {m k B : ℕ} (hk : 0 < k) (hB : 0 < B)
    (idx : ℕ) (hidx : idx + 1 < k) (n : Fin (m * k * B))
    (j : Fin m) (r : Fin B)
    (hn : n = repTime m k B j ⟨idx + 1, hidx⟩ r)
    (rx : Fin n → BECOutput) :
    (repPolicy m k B hk).relayTx ⟨idx, Nat.lt_of_succ_lt hidx⟩ n rx =
      firstSomeFin fun r' : Fin B ↦
        rx ⟨(repTime m k B j ⟨idx, Nat.lt_of_succ_lt hidx⟩ r').1,
          hn ▸ repTime_lt_succ j idx hidx r' r⟩ := by
  subst hn
  have hkB : 0 < k * B := Nat.mul_pos hk hB
  have hrem : (idx + 1) * B + r.1 < k * B := by
    have hstep : (idx + 1) * B + r.1 < (idx + 1) * B + B := Nat.add_lt_add_left r.2 _
    have hmul : (idx + 1) * B + B = (idx + 2) * B := by ring
    exact lt_of_lt_of_le (hmul ▸ hstep) (Nat.mul_le_mul_right B hidx)
  have hjdiv : (repTime m k B j ⟨idx + 1, hidx⟩ r).1 / (k * B) = j.1 := by
    simp only [repTime]
    rw [show j.1 * (k * B) + (idx + 1) * B + r.1 =
      ((idx + 1) * B + r.1) + j.1 * (k * B) by omega]
    rw [Nat.add_mul_div_right _ _ hkB, Nat.div_eq_of_lt hrem, zero_add]
  have hjmod : (repTime m k B j ⟨idx + 1, hidx⟩ r).1 % (k * B) = (idx + 1) * B + r.1 := by
    simp only [repTime]
    rw [show j.1 * (k * B) + (idx + 1) * B + r.1 =
      ((idx + 1) * B + r.1) + j.1 * (k * B) by omega]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]
  have hidiv : ((repTime m k B j ⟨idx + 1, hidx⟩ r).1 % (k * B)) / B = idx + 1 := by
    rw [hjmod, Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt r.2, zero_add]
  simp only [repPolicy, hidiv, ↓reduceIte, hjdiv, j.2, ↓reduceDIte]
  congr 1
  ext r'
  have hlt := repTime_lt_succ j idx hidx r' r
  simp [hlt]

private theorem repPolicy_good_decode {m k B : ℕ} (hk : 0 < k) (hB : 0 < B)
    (ω : TandemSampleSpace m k (m * k * B))
    (hgood : ∀ (j : Fin m) (i : Fin k), ∃ r : Fin B, ω.2 (i, repTime m k B j i r) = true) :
    gsiDecode (repPolicy m k B hk).toGSIRelayPolicy hk ω = ω.1 := by
  have htx : ∀ (iVal : ℕ) (hi : iVal < k) (j : Fin m) (r : Fin B),
      localTx (repPolicy m k B hk) ω ⟨iVal, hi⟩ (repTime m k B j ⟨iVal, hi⟩ r) =
        bitOfMsg ω.1 j := by
    intro iVal
    induction iVal with
    | zero =>
        intro hi j r
        rw [localTx_zero]
        exact repPolicy_srcTx_repTime hk hB ω.1 j r
    | succ iVal ih =>
        intro hi j r
        have prevHi : iVal < k := Nat.lt_of_succ_lt hi
        rw [localTx_succ]
        rw [repPolicy_relayTx_repTime hk hB iVal hi _ j r rfl]
        apply firstSomeFin_eq_of_exists
        · intro r' b' hb'
          rw [localRx_def] at hb'
          split_ifs at hb' with hs
          simp only [Option.some.injEq] at hb'
          rw [← hb']
          exact ih prevHi j r'
        · obtain ⟨r₀, hr₀⟩ := hgood j ⟨iVal, prevHi⟩
          refine ⟨r₀, ?_⟩
          simp [localRx_def, hr₀, ih prevHi j r₀]
  rw [gsiDecode_toGSIRelayPolicy, repPolicy_decode]
  have hbits : (fun j : Fin m ↦ firstSomeFin fun r : Fin B ↦
      localRx (repPolicy m k B hk) ω
        ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
        (repTime m k B j ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ r)) =
      bitOfMsg ω.1 := by
    ext j
    have hk1 : k - 1 < k := Nat.sub_lt hk Nat.zero_lt_one
    apply firstSomeFin_eq_of_exists
    · intro r' b' hb'
      rw [localRx_def] at hb'
      split_ifs at hb' with hs
      simp only [Option.some.injEq] at hb'
      rw [← hb']
      exact htx (k - 1) hk1 j r'
    · obtain ⟨r₀, hr₀⟩ := hgood j ⟨k - 1, hk1⟩
      exact ⟨r₀, by simp [localRx_def, hr₀, htx (k - 1) hk1 j r₀]⟩
  rw [hbits, msgOfBits_bitOfMsg]

private theorem tandemMeasure_window_all_false (m k B : ℕ) (ε : ℕ → ℝ)
    (j : Fin m) (i : Fin k) :
    (tandemMeasure m k (m * k * B) ε).real
      {ω | ∀ r : Fin B, ω.2 (i, repTime m k B j i r) = false} ≤
      (max 0 (ε i.1)) ^ B := by
  classical
  let coords : Finset (Fin k × Fin (m * k * B)) :=
    Finset.univ.image (fun r : Fin B ↦ (i, repTime m k B j i r))
  have hinj : Function.Injective (fun r : Fin B ↦ (i, repTime m k B j i r)) := by
    intro r₁ r₂ h
    have htime : repTime m k B j i r₁ = repTime m k B j i r₂ := (Prod.ext_iff.mp h).2
    exact (repTime_inj htime).2.2
  have hsub : {ω : TandemSampleSpace m k (m * k * B) |
      ∀ r : Fin B, ω.2 (i, repTime m k B j i r) = false} =
      {ω | ∀ p : Fin k × Fin (m * k * B),
        ω.2 p ∈ (if p ∈ coords then ({false} : Set Bool) else Set.univ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h p
      split_ifs with hp
      · simp only [coords, Finset.mem_image, Finset.mem_univ, true_and] at hp
        obtain ⟨r, rfl⟩ := hp
        exact h r
      · trivial
    · intro h r
      have hmem : (i, repTime m k B j i r) ∈ coords :=
        Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
      have hr := h (i, repTime m k B j i r)
      simpa [hmem] using hr
  rw [hsub, tandemMeasure_snd_pi]
  have hite : ∀ p : Fin k × Fin (m * k * B),
      (ProbabilityTheory.bernoulliMeasure true false (clampUnitProb (1 - ε p.1.1))).real
        (if p ∈ coords then ({false} : Set Bool) else Set.univ) =
      if p ∈ coords then
        (ProbabilityTheory.bernoulliMeasure true false (clampUnitProb (1 - ε p.1.1))).real
          ({false} : Set Bool)
      else 1 := by
    intro p
    split_ifs <;> simp
  simp_rw [hite, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_univ_mem]
  rw [Finset.prod_image (fun r₁ _ r₂ _ h ↦ hinj h)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hterm : (ProbabilityTheory.bernoulliMeasure true false (clampUnitProb (1 - ε i.1))).real
      ({false} : Set Bool) ≤ max 0 (ε i.1) := by
    rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem _
      (MeasurableSet.singleton false) (by simp) (Set.mem_singleton false)]
    rw [clampUnitProb_def]
    by_cases h0 : 0 ≤ ε i.1
    · rw [min_eq_right (sub_le_self 1 h0), max_eq_right h0]
      by_cases h1 : ε i.1 ≤ 1
      · rw [max_eq_right (sub_nonneg.mpr h1)]
        linarith
      · push Not at h1
        rw [max_eq_left (sub_nonpos.mpr h1.le), sub_zero]
        exact h1.le
    · push Not at h0
      rw [max_eq_left h0.le, min_eq_left (by linarith), max_eq_right zero_le_one, sub_self]
  exact pow_le_pow_left₀ measureReal_nonneg hterm B

/-- Existence of a finite-delay local policy achieving error probability strictly below `ξ > 0`
whenever `1 ≤ m`, `0 < k`, and every link erasure probability satisfies `ε i < 1`. -/
theorem localMinDelay_nonempty {m k : ℕ} (hm : 1 ≤ m) (hk : 0 < k)
    {ε : ℕ → ℝ} (hε : ∀ i < k, ε i < 1) {ξ : ℝ} (hξ : 0 < ξ) :
    {t : ℕ | ∃ lpol : LocalRelayPolicy m k t, localErrorProb m k t hk ε lpol < ξ}.Nonempty := by
  let _ := hm
  have hne_fin : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let q : ℝ := Finset.univ.sup' hne_fin (fun i : Fin k ↦ max 0 (ε i.1))
  have hq_nonneg : 0 ≤ q :=
    le_trans (le_max_left 0 (ε 0)) (Finset.le_sup' (fun i : Fin k ↦ max 0 (ε i.1))
      (Finset.mem_univ ⟨0, hk⟩))
  have hq_lt_one : q < 1 := by
    dsimp only [q]
    rw [Finset.sup'_lt_iff]
    intro i _
    exact max_lt zero_lt_one (hε i.1 i.2)
  have htend : Tendsto (fun B : ℕ ↦ ((m * k : ℕ) : ℝ) * q ^ B) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one
    simpa using tendsto_const_nhds.mul hpow
  obtain ⟨B, hBξ, hB1⟩ :=
    ((htend.eventually (gt_mem_nhds hξ)).and (eventually_ge_atTop 1)).exists
  have hB : 0 < B := Nat.lt_of_lt_of_le Nat.zero_lt_one hB1
  refine ⟨m * k * B, repPolicy m k B hk, ?_⟩
  rw [localErrorProb_def, gsiErrorProb_def]
  have hsub : {ω : TandemSampleSpace m k (m * k * B) |
      gsiDecode (repPolicy m k B hk).toGSIRelayPolicy hk ω ≠ ω.1} ⊆
      ⋃ p : Fin m × Fin k,
        {ω | ∀ r : Fin B, ω.2 (p.2, repTime m k B p.1 p.2 r) = false} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_forall,
      Bool.not_eq_false] at hnot
    exact hω (repPolicy_good_decode hk hB ω (fun j i ↦ hnot (j, i)))
  have hle1 := measureReal_mono (μ := tandemMeasure m k (m * k * B) ε) hsub
  have hle2 := measureReal_iUnion_fintype_le (μ := tandemMeasure m k (m * k * B) ε)
    (fun p : Fin m × Fin k ↦
      {ω | ∀ r : Fin B, ω.2 (p.2, repTime m k B p.1 p.2 r) = false})
  have hsum : (∑ p : Fin m × Fin k,
      (tandemMeasure m k (m * k * B) ε).real
        {ω | ∀ r : Fin B, ω.2 (p.2, repTime m k B p.1 p.2 r) = false}) ≤
      ((m * k : ℕ) : ℝ) * q ^ B := by
    calc (∑ p : Fin m × Fin k,
          (tandemMeasure m k (m * k * B) ε).real
            {ω | ∀ r : Fin B, ω.2 (p.2, repTime m k B p.1 p.2 r) = false})
        ≤ ∑ p : Fin m × Fin k, q ^ B := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          refine (tandemMeasure_window_all_false m k B ε p.1 p.2).trans ?_
          exact pow_le_pow_left₀ (le_max_left _ _)
            (Finset.le_sup' (fun i : Fin k ↦ max 0 (ε i.1)) (Finset.mem_univ p.2)) B
      _ = ((m * k : ℕ) : ℝ) * q ^ B := by
          simp [Finset.card_univ, nsmul_eq_mul]
  exact lt_of_le_of_lt (hle1.trans (hle2.trans hsum)) hBξ

/-! ### Causal Propagation Lower Bound (`le_gsiMinDelay_of_pos`) -/

private theorem gsiTx_eq_of_lt {m k t : ℕ} (pol : GSIRelayPolicy m k t)
    (msg₁ msg₂ : Fin (2 ^ m)) (s : Fin k × Fin t → Bool) (i : Fin k) (n : Fin t)
    (hni : n.1 < i.1) :
    gsiTx pol (msg₁, s) i n = gsiTx pol (msg₂, s) i n := by
  obtain ⟨iVal, hi⟩ := i
  induction iVal generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero n.1 hni)
  | succ iVal ih =>
      have prevHi : iVal < k := Nat.lt_of_succ_lt hi
      rw [gsiTx_succ, gsiTx_succ]
      congr 1
      funext r
      have hr : r.1 < iVal := Nat.lt_of_lt_of_le r.2 (Nat.lt_succ_iff.mp hni)
      rw [gsiRx_def, gsiRx_def]
      dsimp only
      rw [ih ⟨r.1, Nat.lt_trans r.2 n.2⟩ prevHi hr]

private theorem gsiRx_eq_of_lt {m k t : ℕ} (pol : GSIRelayPolicy m k t)
    (msg₁ msg₂ : Fin (2 ^ m)) (s : Fin k × Fin t → Bool) (i : Fin k) (n : Fin t)
    (hni : n.1 < i.1) :
    gsiRx pol (msg₁, s) i n = gsiRx pol (msg₂, s) i n := by
  rw [gsiRx_def, gsiRx_def]
  dsimp only
  rw [gsiTx_eq_of_lt pol msg₁ msg₂ s i n hni]

private theorem gsiDecode_eq_of_lt {m k t : ℕ} (pol : GSIRelayPolicy m k t)
    (hk : 0 < k) (htk : t < k) (msg₁ msg₂ : Fin (2 ^ m)) (s : Fin k × Fin t → Bool) :
    gsiDecode pol hk (msg₁, s) = gsiDecode pol hk (msg₂, s) := by
  rw [gsiDecode_def, gsiDecode_def]
  dsimp only
  congr 1
  funext n
  have hni : n.1 < k - 1 := by omega
  exact gsiRx_eq_of_lt pol msg₁ msg₂ s ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ n hni

private theorem gsiErrorProb_eq_of_lt {m k t : ℕ} (hk : 0 < k) (htk : t < k)
    (ε : ℕ → ℝ) (pol : GSIRelayPolicy m k t) :
    gsiErrorProb m k t hk ε pol = 1 - (2 ^ m : ℝ)⁻¹ := by
  let msg₀ : Fin (2 ^ m) := ⟨0, Nat.pos_of_ne_zero (by positivity)⟩
  let f : (Fin k × Fin t → Bool) → Fin (2 ^ m) := fun s ↦ gsiDecode pol hk (msg₀, s)
  have hf : ∀ ω : TandemSampleSpace m k t, gsiDecode pol hk ω = f ω.2 := by
    rintro ⟨msg, s⟩
    exact gsiDecode_eq_of_lt pol hk htk msg msg₀ s
  have hcompl : {ω : TandemSampleSpace m k t | gsiDecode pol hk ω ≠ ω.1} =
      {ω : TandemSampleSpace m k t | ω.1 = f ω.2}ᶜ := by
    ext ω
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hf ω, eq_comm, ne_eq]
  have hu : (tandemMeasure m k t ε).real Set.univ = 1 := by simp [measureReal_def]
  rw [gsiErrorProb_def, hcompl, measureReal_compl (MeasurableSet.of_discrete), hu]
  have hmeas : (tandemMeasure m k t ε) {ω | ω.1 = f ω.2} = (2 ^ m : ℝ≥0∞)⁻¹ := by
    rw [tandemMeasure_eq_prod, Measure.prod_apply_symm (MeasurableSet.of_discrete)]
    have hfiber : ∀ s : Fin k × Fin t → Bool,
        msgMeasure m ((fun msg ↦ (msg, s)) ⁻¹' {ω : TandemSampleSpace m k t | ω.1 = f ω.2}) =
          (2 ^ m : ℝ≥0∞)⁻¹ := by
      intro s
      have hpre : (fun msg ↦ (msg, s)) ⁻¹' {ω : TandemSampleSpace m k t | ω.1 = f ω.2} =
          {f s} := by
        ext msg
        simp
      rw [hpre, msgMeasure_singleton]
    simp_rw [hfiber, lintegral_const, measure_univ, mul_one]
  rw [measureReal_def, hmeas]
  simp

/-- Lower bound `1 / 2 ≤ gsiErrorProb m k t hk ε pol` whenever `1 ≤ m` and `t < k`. -/
theorem gsiErrorProb_ge_half_of_lt {m k t : ℕ} (hm : 1 ≤ m) (hk : 0 < k) (htk : t < k)
    (ε : ℕ → ℝ) (pol : GSIRelayPolicy m k t) :
    1 / 2 ≤ gsiErrorProb m k t hk ε pol := by
  rw [gsiErrorProb_eq_of_lt hk htk ε pol]
  have h2m_nat : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast h2m_nat
  have hinv : ((2 : ℝ) ^ m)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by positivity) h2m
  linarith

/-- Any GSI policy achieving error probability `ξ ≤ 1 / 2` over `k` hops requires delay `k ≤ t`,
provided at least one delay achieves `< ξ`. -/
theorem le_gsiMinDelay_of_pos {m k : ℕ} (hm : 1 ≤ m) (hk : 0 < k)
    {ε : ℕ → ℝ} {ξ : ℝ} (hξ : ξ ≤ 1 / 2)
    (hne : {t : ℕ | ∃ pol : GSIRelayPolicy m k t, gsiErrorProb m k t hk ε pol < ξ}.Nonempty) :
    k ≤ minDelay true m k hk ε ξ := by
  rw [minDelay_true_eq]
  refine le_csInf hne ?_
  rintro t ⟨pol, hpol⟩
  by_contra htk
  push Not at htk
  have hhalf := gsiErrorProb_ge_half_of_lt hm hk htk ε pol
  linarith

/-- Any GSI policy achieving error probability `ξ ≤ 1 / 2` over `k` hops requires delay `k ≤ t`
when `0 < ξ` and `∀ i < k, ε i < 1`. -/
theorem le_gsiMinDelay_of_lt_one {m k : ℕ} (hm : 1 ≤ m) (hk : 0 < k)
    {ε : ℕ → ℝ} (hε : ∀ i < k, ε i < 1) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ : ξ ≤ 1 / 2) :
    k ≤ minDelay true m k hk ε ξ := by
  obtain ⟨t, lpol, hlpol⟩ := localMinDelay_nonempty hm hk hε hξ0
  rw [localErrorProb_def] at hlpol
  exact le_gsiMinDelay_of_pos hm hk hξ ⟨t, lpol.toGSIRelayPolicy, hlpol⟩

private theorem localMinDelay_nonempty_all (m k : ℕ) (hk : 0 < k)
    {ε : ℕ → ℝ} (hε : ∀ i < k, ε i < 1) {ξ : ℝ} (hξ : 0 < ξ) :
    {t : ℕ | ∃ lpol : LocalRelayPolicy m k t, localErrorProb m k t hk ε lpol < ξ}.Nonempty := by
  by_cases hm : 1 ≤ m
  · exact localMinDelay_nonempty hm hk hε hξ
  · have hm0 : m = 0 := by omega
    subst hm0
    refine ⟨0, { srcTx := fun n _ ↦ Fin.elim0 n
                 relayTx := fun _ n _ ↦ Fin.elim0 n
                 decode := fun _ ↦ ⟨0, Nat.one_pos⟩ }, ?_⟩
    rw [localErrorProb_def, gsiErrorProb_eq_of_lt hk hk ε]
    simpa using hξ

/-- Existence of a finite-delay policy achieving `< ξ` for any `hasGSI`, `m`, `0 < k`, `0 < ξ`,
and `ε i < 1`. -/
theorem minDelay_set_nonempty (hasGSI : Bool) (m k : ℕ) (hk : 0 < k)
    {ε : ℕ → ℝ} (hε : ∀ i < k, ε i < 1) {ξ : ℝ} (hξ : 0 < ξ) :
    {t : ℕ | ∃ pol : GSIRelayPolicy m k t,
      (hasGSI = false → ∃ lpol : LocalRelayPolicy m k t, pol = lpol.toGSIRelayPolicy) ∧
        gsiErrorProb m k t hk ε pol < ξ}.Nonempty := by
  obtain ⟨t, lpol, hlpol⟩ := localMinDelay_nonempty_all m k hk hε hξ
  rw [localErrorProb_def] at hlpol
  exact ⟨t, lpol.toGSIRelayPolicy, fun _ ↦ ⟨lpol, rfl⟩, hlpol⟩

private theorem div_minDelay_le_one (hasGSI : Bool) (m k : ℕ) (hk : 0 < k) (ε : ℕ → ℝ) (ξ : ℝ) :
    (k : ℝ) / (minDelay hasGSI m k hk ε ξ : ℝ) ≤ 1 := by
  let S := {t : ℕ | ∃ pol : GSIRelayPolicy m k t,
    (hasGSI = false → ∃ lpol : LocalRelayPolicy m k t, pol = lpol.toGSIRelayPolicy) ∧
      gsiErrorProb m k t hk ε pol < ξ}
  have hdef : minDelay hasGSI m k hk ε ξ = sInf S := minDelay_def hasGSI m k hk ε ξ
  by_cases hξ : ξ ≤ 1 - (2 ^ m : ℝ)⁻¹
  · by_cases hne : S.Nonempty
    · have hk_le : k ≤ minDelay hasGSI m k hk ε ξ := by
        rw [hdef]
        refine le_csInf hne ?_
        rintro t ⟨pol, _, hpol⟩
        by_contra htk
        push Not at htk
        rw [gsiErrorProb_eq_of_lt hk htk ε pol] at hpol
        linarith
      have hd_pos : (0 : ℝ) < (minDelay hasGSI m k hk ε ξ : ℝ) := by
        exact_mod_cast lt_of_lt_of_le hk hk_le
      rw [div_le_one hd_pos]
      exact_mod_cast hk_le
    · rw [hdef, Set.not_nonempty_iff_eq_empty.mp hne, Nat.sInf_empty]
      simp
  · push Not at hξ
    let lpol₀ : LocalRelayPolicy m k 0 :=
      { srcTx := fun n _ ↦ Fin.elim0 n
        relayTx := fun _ n _ ↦ Fin.elim0 n
        decode := fun _ ↦ ⟨0, Nat.pos_of_ne_zero (by positivity)⟩ }
    have h0mem : 0 ∈ S := by
      refine ⟨lpol₀.toGSIRelayPolicy, fun _ ↦ ⟨lpol₀, rfl⟩, ?_⟩
      rw [gsiErrorProb_eq_of_lt hk hk ε]
      exact hξ
    have hmin0 : minDelay hasGSI m k hk ε ξ = 0 := by
      rw [hdef]
      exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0mem)
    simp [hmin0]

/-! ### Information Velocity (`\label{def:IV}`) -/

/-- Information velocity `v(hasGSI, m, ε, ξ) = liminf_{k → ∞} k / t*_{m(k), k}({ε_i}, ξ_k)`. -/
noncomputable def infoVelocity (hasGSI : Bool) (m : ℕ → ℕ) (ε : ℕ → ℝ) (ξ : ℕ → ℝ) : ℝ :=
  Filter.liminf
    (fun k : ℕ ↦ if hk : 0 < k then (k : ℝ) / (minDelay hasGSI (m k) k hk ε (ξ k) : ℝ) else 0)
    Filter.atTop

/-- Unfolding equation for `infoVelocity`. -/
theorem infoVelocity_def (hasGSI : Bool) (m : ℕ → ℕ) (ε : ℕ → ℝ) (ξ : ℕ → ℝ) :
    infoVelocity hasGSI m ε ξ =
      Filter.liminf
        (fun k : ℕ ↦
          if hk : 0 < k then (k : ℝ) / (minDelay hasGSI (m k) k hk ε (ξ k) : ℝ) else 0)
        Filter.atTop := by
  rfl

private theorem isBoundedUnder_ge_velocitySeq (hasGSI : Bool) (m : ℕ → ℕ) (ε ξ : ℕ → ℝ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun k : ℕ ↦ if hk : 0 < k then (k : ℝ) / (minDelay hasGSI (m k) k hk ε (ξ k) : ℝ) else 0) :=
  ⟨0, Filter.eventually_map.mpr <| Filter.Eventually.of_forall fun k ↦ by
    split_ifs <;> positivity⟩

private theorem isCoboundedUnder_ge_velocitySeq (hasGSI : Bool) (m : ℕ → ℕ) (ε ξ : ℕ → ℝ) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun k : ℕ ↦ if hk : 0 < k then (k : ℝ) / (minDelay hasGSI (m k) k hk ε (ξ k) : ℝ) else 0) :=
  Filter.IsCoboundedUnder.of_frequently_le (a := 1) <| Filter.Eventually.frequently <|
    Filter.Eventually.of_forall fun k ↦ by
      split_ifs with hk
      · exact div_minDelay_le_one hasGSI (m k) k hk ε (ξ k)
      · exact zero_le_one

/-- Nonnegativity of `infoVelocity`. -/
theorem infoVelocity_nonneg (hasGSI : Bool) (m : ℕ → ℕ) (ε : ℕ → ℝ) (ξ : ℕ → ℝ) :
    0 ≤ infoVelocity hasGSI m ε ξ := by
  rw [infoVelocity_def]
  refine le_liminf_of_le (isCoboundedUnder_ge_velocitySeq hasGSI m ε ξ)
    (Filter.Eventually.of_forall fun k ↦ ?_)
  split_ifs <;> positivity

/-- Information velocity with GSI is at most `1`. -/
theorem infoVelocity_gsi_le_one (m : ℕ → ℕ) (ε : ℕ → ℝ) (ξ : ℕ → ℝ) :
    infoVelocity true m ε ξ ≤ 1 := by
  rw [infoVelocity_def]
  exact Filter.liminf_le_of_frequently_le
    (Filter.Eventually.frequently <| Filter.Eventually.of_forall fun k ↦ by
      split_ifs with hk
      · exact div_minDelay_le_one true (m k) k hk ε (ξ k)
      · exact zero_le_one)
    (isBoundedUnder_ge_velocitySeq true m ε ξ)

/-- Information velocity without GSI is at most information velocity with GSI. -/
theorem infoVelocity_local_le_gsi {m : ℕ → ℕ} {ε ξ : ℕ → ℝ}
    (hε : ∀ i, ε i < 1) (hξ : ∀ᶠ (k : ℕ) in Filter.atTop, 0 < ξ k) :
    infoVelocity false m ε ξ ≤ infoVelocity true m ε ξ := by
  rw [infoVelocity_def, infoVelocity_def]
  refine Filter.liminf_le_liminf ?_
    (isBoundedUnder_ge_velocitySeq false m ε ξ)
    (isCoboundedUnder_ge_velocitySeq true m ε ξ)
  refine (hξ.and (eventually_ge_atTop 1)).mono fun k ⟨hkξ, hk1⟩ ↦ ?_
  have hk : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one hk1
  simp only [hk, ↓reduceDIte]
  have hne_loc := localMinDelay_nonempty_all (m k) k hk (fun i _ ↦ hε i) hkξ
  have hle := gsiMinDelay_le_localMinDelay (m k) k hk ε (ξ k) hne_loc
  by_cases hd : minDelay true (m k) k hk ε (ξ k) = 0
  · have hne_gsi : {t : ℕ | ∃ pol : GSIRelayPolicy (m k) k t,
        gsiErrorProb (m k) k t hk ε pol < ξ k}.Nonempty := by
      obtain ⟨t, lpol, hlpol⟩ := hne_loc
      rw [localErrorProb_def] at hlpol
      exact ⟨t, lpol.toGSIRelayPolicy, hlpol⟩
    have h0_gsi : 0 ∈ {t : ℕ | ∃ pol : GSIRelayPolicy (m k) k t,
        gsiErrorProb (m k) k t hk ε pol < ξ k} := by
      rw [← hd, minDelay_true_eq]
      exact Nat.sInf_mem hne_gsi
    obtain ⟨pol₀, hpol₀⟩ := h0_gsi
    let lpol₀ : LocalRelayPolicy (m k) k 0 :=
      { srcTx := fun n _ ↦ Fin.elim0 n
        relayTx := fun _ n _ ↦ Fin.elim0 n
        decode := fun _ ↦ ⟨0, Nat.pos_of_ne_zero (by positivity)⟩ }
    have h0_loc : 0 ∈ {t : ℕ | ∃ lpol : LocalRelayPolicy (m k) k t,
        localErrorProb (m k) k t hk ε lpol < ξ k} := by
      refine ⟨lpol₀, ?_⟩
      rw [localErrorProb_def, gsiErrorProb_eq_of_lt hk hk ε]
      rw [gsiErrorProb_eq_of_lt hk hk ε] at hpol₀
      exact hpol₀
    have hd_loc : minDelay false (m k) k hk ε (ξ k) = 0 := by
      rw [minDelay_false_eq]
      exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0_loc)
    simp [hd, hd_loc]
  · have hd_pos : (0 : ℝ) < (minDelay true (m k) k hk ε (ξ k) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hd
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg k) hd_pos (Nat.cast_le.mpr hle)

/-- Antitonicity of `infoVelocity` under eventual message-length growth `m₁ k ≤ m₂ k` when
`1 ≤ m₁ k`, `ε i < 1`, and `ξ k ∈ (0, 1/2]` eventually. -/
theorem infoVelocity_mono_msg_eventually (hasGSI : Bool) {m₁ m₂ : ℕ → ℕ} {ε ξ : ℕ → ℝ}
    (hm₁ : ∀ᶠ (k : ℕ) in Filter.atTop, 1 ≤ m₁ k)
    (hm : ∀ᶠ (k : ℕ) in Filter.atTop, m₁ k ≤ m₂ k)
    (hε : ∀ i, ε i < 1)
    (hξ0 : ∀ᶠ (k : ℕ) in Filter.atTop, 0 < ξ k)
    (hξ_half : ∀ᶠ (k : ℕ) in Filter.atTop, ξ k ≤ 1 / 2) :
    infoVelocity hasGSI m₂ ε ξ ≤ infoVelocity hasGSI m₁ ε ξ := by
  rw [infoVelocity_def, infoVelocity_def]
  refine Filter.liminf_le_liminf ?_
    (isBoundedUnder_ge_velocitySeq hasGSI m₂ ε ξ)
    (isCoboundedUnder_ge_velocitySeq hasGSI m₁ ε ξ)
  refine ((((hm₁.and hm).and hξ0).and hξ_half).and (eventually_ge_atTop 1)).mono
    fun k ⟨⟨⟨⟨h1k, hmk⟩, hkξ0⟩, hkξh⟩, hk1⟩ ↦ ?_
  have hk : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one hk1
  simp only [hk, ↓reduceDIte]
  have hne₂ := minDelay_set_nonempty hasGSI (m₂ k) k hk (fun i _ ↦ hε i) hkξ0
  have hle_delay := minDelay_mono_msg hasGSI hmk k hk ε (ξ k) hne₂
  have hk_le₁ : k ≤ minDelay hasGSI (m₁ k) k hk ε (ξ k) := by
    have hne_gsi₁ := minDelay_set_nonempty true (m₁ k) k hk (fun i _ ↦ hε i) hkξ0
    have hne_gsi₁' : {t : ℕ | ∃ pol : GSIRelayPolicy (m₁ k) k t,
        gsiErrorProb (m₁ k) k t hk ε pol < ξ k}.Nonempty := by
      obtain ⟨t, pol, _, hp⟩ := hne_gsi₁
      exact ⟨t, pol, hp⟩
    have hg := le_gsiMinDelay_of_pos h1k hk hkξh hne_gsi₁'
    cases hasGSI
    · exact le_trans hg (gsiMinDelay_le_localMinDelay (m₁ k) k hk ε (ξ k)
        (localMinDelay_nonempty h1k hk (fun i _ ↦ hε i) hkξ0))
    · exact hg
  have hd_pos₁ : (0 : ℝ) < (minDelay hasGSI (m₁ k) k hk ε (ξ k) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le hk hk_le₁
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg k) hd_pos₁ (Nat.cast_le.mpr hle_delay)

/-- Criterion for lower-bounding `infoVelocity`: if `1 ≤ m k` and `ξ k ∈ (0, 1/2]` eventually,
`ε i < 1`, and for every `u < v` eventually `minDelay ≤ τ k` with `u ≤ k / τ k`, then
`v ≤ infoVelocity`. -/
theorem le_infoVelocity_of_eventually_minDelay_le (hasGSI : Bool) {m : ℕ → ℕ} {ε ξ : ℕ → ℝ}
    {v : ℝ} (hm : ∀ᶠ (k : ℕ) in Filter.atTop, 1 ≤ m k)
    (hε : ∀ i, ε i < 1)
    (hξ0 : ∀ᶠ (k : ℕ) in Filter.atTop, 0 < ξ k)
    (hξ_half : ∀ᶠ (k : ℕ) in Filter.atTop, ξ k ≤ 1 / 2)
    (hach : ∀ u < v, ∃ τ : ℕ → ℕ,
      (∀ᶠ (k : ℕ) in Filter.atTop, ∀ hk : 0 < k, minDelay hasGSI (m k) k hk ε (ξ k) ≤ τ k) ∧
      (∀ᶠ (k : ℕ) in Filter.atTop, u ≤ (k : ℝ) / (τ k : ℝ))) :
    v ≤ infoVelocity hasGSI m ε ξ := by
  by_contra hlt
  push Not at hlt
  let u := (infoVelocity hasGSI m ε ξ + v) / 2
  have huv : u < v := by dsimp [u]; linarith
  obtain ⟨τ, hτ_le, hτ_rat⟩ := hach u huv
  have hu_le : u ≤ infoVelocity hasGSI m ε ξ := by
    rw [infoVelocity_def]
    refine le_liminf_of_le (isCoboundedUnder_ge_velocitySeq hasGSI m ε ξ) ?_
    refine (((((hm.and hξ0).and hξ_half).and hτ_le).and hτ_rat).and (eventually_ge_atTop 1)).mono
      fun k ⟨⟨⟨⟨⟨h1k, hkξ0⟩, hkξh⟩, hkτ⟩, hkrat⟩, hk1⟩ ↦ ?_
    have hk : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one hk1
    simp only [hk, ↓reduceDIte]
    have hne_gsi' : {t : ℕ | ∃ pol : GSIRelayPolicy (m k) k t,
        gsiErrorProb (m k) k t hk ε pol < ξ k}.Nonempty := by
      obtain ⟨t, lpol, hp⟩ := localMinDelay_nonempty h1k hk (fun i _ ↦ hε i) hkξ0
      rw [localErrorProb_def] at hp
      exact ⟨t, lpol.toGSIRelayPolicy, hp⟩
    have hg := le_gsiMinDelay_of_pos h1k hk hkξh hne_gsi'
    have hk_le : k ≤ minDelay hasGSI (m k) k hk ε (ξ k) := by
      cases hasGSI
      · exact le_trans hg (gsiMinDelay_le_localMinDelay (m k) k hk ε (ξ k)
          (localMinDelay_nonempty h1k hk (fun i _ ↦ hε i) hkξ0))
      · exact hg
    have hd_pos : (0 : ℝ) < (minDelay hasGSI (m k) k hk ε (ξ k) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le hk hk_le
    exact hkrat.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg k) hd_pos
      (Nat.cast_le.mpr (hkτ hk)))
  dsimp [u] at hu_le
  linarith

/-- Criterion for upper-bounding `infoVelocity`: if for every `w > v`, eventually
`k / minDelay ≤ w`, then `infoVelocity ≤ v`. -/
theorem infoVelocity_le_of_eventually_le (hasGSI : Bool) (m : ℕ → ℕ) (ε ξ : ℕ → ℝ) {v : ℝ}
    (hconv : ∀ w > v, ∀ᶠ (k : ℕ) in Filter.atTop, ∀ hk : 0 < k,
      (k : ℝ) / (minDelay hasGSI (m k) k hk ε (ξ k) : ℝ) ≤ w) :
    infoVelocity hasGSI m ε ξ ≤ v := by
  by_contra hgt
  push Not at hgt
  let w := (v + infoVelocity hasGSI m ε ξ) / 2
  have hwv : w > v := by dsimp [w]; linarith
  have hle : infoVelocity hasGSI m ε ξ ≤ w := by
    rw [infoVelocity_def]
    refine Filter.liminf_le_of_frequently_le ?_ (isBoundedUnder_ge_velocitySeq hasGSI m ε ξ)
    refine Filter.Eventually.frequently ?_
    refine ((hconv w hwv).and (eventually_ge_atTop 1)).mono fun k ⟨hkw, hk1⟩ ↦ ?_
    have hk : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one hk1
    simp [hk, hkw hk]
  dsimp [w] at hle
  linarith

/-! ### Message-Length Scaling Regimes and Standing Assumption -/

/-- Polynomial message-length scaling regime `m(k) = Θ(k^ρ)`: `1 ≤ m(k)` for all `k`, and there
exist `c₁, c₂ > 0` such that `c₁ * k^ρ ≤ m(k) ≤ c₂ * k^ρ` eventually as `k → ∞`. -/
def IsPolyMsgScaling (m : ℕ → ℕ) (ρ : ℝ) : Prop :=
  (∀ k, 1 ≤ m k) ∧
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ᶠ (k : ℕ) in Filter.atTop, c₁ * (k : ℝ) ^ ρ ≤ (m k : ℝ) ∧ (m k : ℝ) ≤ c₂ * (k : ℝ) ^ ρ

/-- Unfolding equation for `IsPolyMsgScaling`. -/
theorem isPolyMsgScaling_def (m : ℕ → ℕ) (ρ : ℝ) :
    IsPolyMsgScaling m ρ =
      ((∀ k, 1 ≤ m k) ∧
        ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
          ∀ᶠ (k : ℕ) in Filter.atTop,
            c₁ * (k : ℝ) ^ ρ ≤ (m k : ℝ) ∧ (m k : ℝ) ≤ c₂ * (k : ℝ) ^ ρ) := by
  rfl

/-- Characterization equivalence for `IsPolyMsgScaling`. -/
theorem isPolyMsgScaling_iff (m : ℕ → ℕ) (ρ : ℝ) :
    IsPolyMsgScaling m ρ ↔
      (∀ k, 1 ≤ m k) ∧
        ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
          ∀ᶠ (k : ℕ) in Filter.atTop,
            c₁ * (k : ℝ) ^ ρ ≤ (m k : ℝ) ∧ (m k : ℝ) ≤ c₂ * (k : ℝ) ^ ρ := by
  rfl

/-- Positivity `1 ≤ m k` extracted from `IsPolyMsgScaling`. -/
theorem IsPolyMsgScaling.one_le {m : ℕ → ℕ} {ρ : ℝ} (h : IsPolyMsgScaling m ρ) (k : ℕ) :
    1 ≤ m k :=
  h.1 k

/-- Canonical polynomial message-length sequence `max 1 ⌈k^ρ⌉`. -/
noncomputable def polyMsgSeq (ρ : ℝ) (k : ℕ) : ℕ :=
  max 1 (Nat.ceil ((k : ℝ) ^ ρ))

/-- Unfolding equation for `polyMsgSeq`. -/
theorem polyMsgSeq_def (ρ : ℝ) (k : ℕ) :
    polyMsgSeq ρ k = max 1 (Nat.ceil ((k : ℝ) ^ ρ)) := by
  rfl

/-- `polyMsgSeq ρ` satisfies `IsPolyMsgScaling` for every `0 ≤ ρ`. -/
theorem isPolyMsgScaling_polyMsgSeq {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsPolyMsgScaling (polyMsgSeq ρ) ρ := by
  refine ⟨fun k ↦ le_max_left 1 _, 1, 2, zero_lt_one, zero_lt_two, ?_⟩
  refine (eventually_ge_atTop (1 : ℕ)).mono fun (k : ℕ) hk1 ↦ ?_
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hrpow_ge : (1 : ℝ) ≤ (k : ℝ) ^ ρ := Real.one_le_rpow hk_ge hρ
  have hceil_ge : 1 ≤ Nat.ceil ((k : ℝ) ^ ρ) :=
    Nat.one_le_ceil_iff.mpr (lt_of_lt_of_le zero_lt_one hrpow_ge)
  have hmax : polyMsgSeq ρ k = Nat.ceil ((k : ℝ) ^ ρ) := by
    rw [polyMsgSeq_def, max_eq_right hceil_ge]
  rw [hmax, one_mul]
  refine ⟨Nat.le_ceil _, ?_⟩
  have hlt := Nat.ceil_lt_add_one (le_trans zero_le_one hrpow_ge)
  linarith

/-- Any `IsPolyMsgScaling m ρ` with `0 < ρ` eventually dominates every constant message size `c`. -/
theorem IsPolyMsgScaling.eventually_ge_const {m : ℕ → ℕ} {ρ : ℝ}
    (hm : IsPolyMsgScaling m ρ) (hρ : 0 < ρ) (c : ℕ) :
    ∀ᶠ (k : ℕ) in Filter.atTop, c ≤ m k := by
  rw [isPolyMsgScaling_iff] at hm
  obtain ⟨_, c₁, _, hc₁, _, hbd⟩ := hm
  have htend : Tendsto (fun k : ℕ ↦ c₁ * (k : ℝ) ^ ρ) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc₁
      ((tendsto_rpow_atTop hρ).comp tendsto_natCast_atTop_atTop)
  refine (hbd.and (htend.eventually_ge_atTop (c : ℝ))).mono fun k ⟨⟨hlo, _⟩, hge⟩ ↦ ?_
  exact_mod_cast le_trans hge hlo

/-- Linear message-length scaling regime `m(k) = α k + o(k)`: `1 ≤ m(k)` for all `k` and
`(m(k) - α k) / k → 0` as `k → ∞`. -/
def IsLinearMsgScaling (m : ℕ → ℕ) (α : ℝ) : Prop :=
  (∀ k, 1 ≤ m k) ∧
    Filter.Tendsto (fun k : ℕ ↦ ((m k : ℝ) - α * (k : ℝ)) / (k : ℝ)) Filter.atTop (𝓝 0)

/-- Unfolding equation for `IsLinearMsgScaling`. -/
theorem isLinearMsgScaling_def (m : ℕ → ℕ) (α : ℝ) :
    IsLinearMsgScaling m α =
      ((∀ k, 1 ≤ m k) ∧
        Filter.Tendsto (fun k : ℕ ↦ ((m k : ℝ) - α * (k : ℝ)) / (k : ℝ)) Filter.atTop (𝓝 0)) := by
  rfl

/-- Characterization equivalence for `IsLinearMsgScaling`. -/
theorem isLinearMsgScaling_iff (m : ℕ → ℕ) (α : ℝ) :
    IsLinearMsgScaling m α ↔
      (∀ k, 1 ≤ m k) ∧
        Filter.Tendsto (fun k : ℕ ↦ ((m k : ℝ) - α * (k : ℝ)) / (k : ℝ)) Filter.atTop (𝓝 0) := by
  rfl

/-- Positivity `1 ≤ m k` extracted from `IsLinearMsgScaling`. -/
theorem IsLinearMsgScaling.one_le {m : ℕ → ℕ} {α : ℝ} (h : IsLinearMsgScaling m α) (k : ℕ) :
    1 ≤ m k :=
  h.1 k

/-- Convergence `(m(k) - α k) / k → 0` extracted from `IsLinearMsgScaling`. -/
theorem IsLinearMsgScaling.tendsto_div {m : ℕ → ℕ} {α : ℝ} (h : IsLinearMsgScaling m α) :
    Filter.Tendsto (fun k : ℕ ↦ ((m k : ℝ) - α * (k : ℝ)) / (k : ℝ)) Filter.atTop (𝓝 0) :=
  h.2

/-- Canonical linear message-length sequence `max 1 ⌈α k⌉`. -/
noncomputable def linearMsgSeq (α : ℝ) (k : ℕ) : ℕ :=
  max 1 (Nat.ceil (α * (k : ℝ)))

/-- Unfolding equation for `linearMsgSeq`. -/
theorem linearMsgSeq_def (α : ℝ) (k : ℕ) :
    linearMsgSeq α k = max 1 (Nat.ceil (α * (k : ℝ))) := by
  rfl

/-- `linearMsgSeq α` satisfies `IsLinearMsgScaling` for every `0 ≤ α`. -/
theorem isLinearMsgScaling_linearMsgSeq {α : ℝ} (hα : 0 ≤ α) :
    IsLinearMsgScaling (linearMsgSeq α) α := by
  refine ⟨fun k ↦ le_max_left 1 _, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0 : ℝ))) tendsto_one_div_atTop_nhds_zero_nat ?_ ?_
  · refine (eventually_ge_atTop (1 : ℕ)).mono fun (k : ℕ) hk1 ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk1
    refine div_nonneg (sub_nonneg.mpr ?_) hk_pos.le
    rw [linearMsgSeq_def]
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 (Nat.ceil (α * (k : ℝ))))
  · refine (eventually_ge_atTop (1 : ℕ)).mono fun (k : ℕ) hk1 ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk1
    refine div_le_div_of_nonneg_right ?_ hk_pos.le
    rw [linearMsgSeq_def]
    have hnonneg : 0 ≤ α * (k : ℝ) := mul_nonneg hα hk_pos.le
    have hceil : (Nat.ceil (α * (k : ℝ)) : ℝ) ≤ α * (k : ℝ) + 1 :=
      (Nat.ceil_lt_add_one hnonneg).le
    have hmax : ((max 1 (Nat.ceil (α * (k : ℝ))) : ℕ) : ℝ) ≤ α * (k : ℝ) + 1 := by
      push_cast
      exact max_le (by linarith) hceil
    linarith

/-- Any `IsLinearMsgScaling m₂ α` with `0 < α` eventually dominates any `IsPolyMsgScaling m₁ ρ`
with `ρ < 1`. -/
theorem IsLinearMsgScaling.eventually_ge_poly {m₁ m₂ : ℕ → ℕ} {ρ α : ℝ}
    (hm₁ : IsPolyMsgScaling m₁ ρ) (hm₂ : IsLinearMsgScaling m₂ α)
    (hρ : ρ < 1) (hα : 0 < α) :
    ∀ᶠ (k : ℕ) in Filter.atTop, m₁ k ≤ m₂ k := by
  rw [isPolyMsgScaling_iff] at hm₁
  obtain ⟨_, _, c₂, _, hc₂, hbd₁⟩ := hm₁
  have hlin_lo : ∀ᶠ (k : ℕ) in Filter.atTop, (α / 2) * (k : ℝ) ≤ (m₂ k : ℝ) := by
    have hgt : ∀ᶠ (k : ℕ) in Filter.atTop, -(α / 2) < ((m₂ k : ℝ) - α * (k : ℝ)) / (k : ℝ) :=
      hm₂.tendsto_div.eventually (lt_mem_nhds (by linarith))
    refine (hgt.and (eventually_ge_atTop (1 : ℕ))).mono fun k ⟨hk, hk1⟩ ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk1
    rw [lt_div_iff₀ hk_pos] at hk
    linarith
  have hpow_zero : Tendsto (fun k : ℕ ↦ c₂ * (k : ℝ) ^ (ρ - 1)) atTop (𝓝 0) := by
    have hneg : ρ - 1 < 0 := by linarith
    simpa using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (by linarith : 0 < -(ρ - 1))).comp tendsto_natCast_atTop_atTop
        |>.congr fun k ↦ by simp)
  have hsmall : ∀ᶠ (k : ℕ) in Filter.atTop, c₂ * (k : ℝ) ^ (ρ - 1) < α / 2 :=
    hpow_zero.eventually (gt_mem_nhds (half_pos hα))
  refine (((hbd₁.and hlin_lo).and hsmall).and (eventually_ge_atTop (1 : ℕ))).mono
    fun k ⟨⟨⟨⟨_, hup₁⟩, hlo₂⟩, hsm⟩, hk1⟩ ↦ ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk1
  have hrpow : (k : ℝ) ^ ρ = (k : ℝ) ^ (ρ - 1) * (k : ℝ) := by
    rw [← Real.rpow_add_one hk_pos.ne']
    ring_nf
  have hle_real : (m₁ k : ℝ) ≤ (m₂ k : ℝ) := by
    calc (m₁ k : ℝ) ≤ c₂ * (k : ℝ) ^ ρ := hup₁
      _ = (c₂ * (k : ℝ) ^ (ρ - 1)) * (k : ℝ) := by rw [hrpow]; ring
      _ ≤ (α / 2) * (k : ℝ) := mul_le_mul_of_nonneg_right hsm.le hk_pos.le
      _ ≤ (m₂ k : ℝ) := hlo₂
  exact_mod_cast hle_real

/-- Standing assumption on the link erasure probability sequence `{ε_i}`: each `ε_i ∈ (0, 1)`, the
Cesàro average `(1 / k) ∑_{i=0}^{k-1} 1 / (1 - ε_i)` converges to `ζ`, and `{ε_i}` is strictly
bounded away from `1` (`∃ b < 1, ∀ i, ε i ≤ b`). -/
def AssumptionErasureProb (ε : ℕ → ℝ) (ζ : ℝ) : Prop :=
  (∀ i, 0 < ε i ∧ ε i < 1) ∧
    Filter.Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, 1 / (1 - ε i))
      Filter.atTop (𝓝 ζ) ∧
    ∃ b < 1, ∀ i, ε i ≤ b

/-- Unfolding equation for `AssumptionErasureProb`. -/
theorem assumptionErasureProb_def (ε : ℕ → ℝ) (ζ : ℝ) :
    AssumptionErasureProb ε ζ =
      ((∀ i, 0 < ε i ∧ ε i < 1) ∧
        Filter.Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, 1 / (1 - ε i))
          Filter.atTop (𝓝 ζ) ∧
        ∃ b < 1, ∀ i, ε i ≤ b) := by
  rfl

/-- Characterization equivalence for `AssumptionErasureProb`. -/
theorem assumptionErasureProb_iff (ε : ℕ → ℝ) (ζ : ℝ) :
    AssumptionErasureProb ε ζ ↔
      (∀ i, 0 < ε i ∧ ε i < 1) ∧
        Filter.Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, 1 / (1 - ε i))
          Filter.atTop (𝓝 ζ) ∧
        ∃ b < 1, ∀ i, ε i ≤ b := by
  rfl

/-- Bounds `0 < ε i` and `ε i < 1` extracted from `AssumptionErasureProb`. -/
theorem AssumptionErasureProb.pos_and_lt_one {ε : ℕ → ℝ} {ζ : ℝ}
    (h : AssumptionErasureProb ε ζ) (i : ℕ) : 0 < ε i ∧ ε i < 1 :=
  h.1 i

/-- Cesàro convergence extracted from `AssumptionErasureProb`. -/
theorem AssumptionErasureProb.tendsto_cesaro {ε : ℕ → ℝ} {ζ : ℝ}
    (h : AssumptionErasureProb ε ζ) :
    Filter.Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, 1 / (1 - ε i))
      Filter.atTop (𝓝 ζ) :=
  h.2.1

/-- Uniform upper bound away from `1` extracted from `AssumptionErasureProb`. -/
theorem AssumptionErasureProb.exists_bound {ε : ℕ → ℝ} {ζ : ℝ}
    (h : AssumptionErasureProb ε ζ) : ∃ b < 1, ∀ i, ε i ≤ b :=
  h.2.2

/-- A homogeneous erasure probability sequence `fun _ ↦ ε` with `0 < ε < 1` satisfies
`AssumptionErasureProb` with limit `ζ = 1 / (1 - ε)`. -/
theorem assumptionErasureProb_const {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    AssumptionErasureProb (fun _ ↦ ε) (1 / (1 - ε)) := by
  refine ⟨fun _ ↦ ⟨hε0, hε1⟩, ?_, ε, hε1, fun _ ↦ le_rfl⟩
  refine tendsto_const_nhds.congr' ?_
  refine (eventually_ge_atTop (1 : ℕ)).mono fun (k : ℕ) hk1 ↦ ?_
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk1)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hk_ne]

/-- Lower bound `1 ≤ ζ` whenever `AssumptionErasureProb ε ζ` holds. -/
theorem AssumptionErasureProb.one_le {ε : ℕ → ℝ} {ζ : ℝ} (h : AssumptionErasureProb ε ζ) :
    1 ≤ ζ := by
  refine ge_of_tendsto h.tendsto_cesaro ?_
  refine (eventually_ge_atTop (1 : ℕ)).mono fun (k : ℕ) hk1 ↦ ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk1
  have hsum : (k : ℝ) ≤ ∑ i ∈ Finset.range k, 1 / (1 - ε i) := by
    calc (k : ℝ) = ∑ _i ∈ Finset.range k, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ Finset.range k, 1 / (1 - ε i) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          obtain ⟨h0, h1⟩ := h.pos_and_lt_one i
          exact one_le_one_div (sub_pos.mpr h1) (by linarith)
  rw [one_div_mul_eq_div, le_div_iff₀ hk_pos, one_mul]
  exact hsum

/-- Strict positivity `0 < ζ` whenever `AssumptionErasureProb ε ζ` holds. -/
theorem AssumptionErasureProb.pos {ε : ℕ → ℝ} {ζ : ℝ} (h : AssumptionErasureProb ε ζ) :
    0 < ζ :=
  lt_of_lt_of_le zero_lt_one h.one_le

end Papers.arxiv_2604_13588
