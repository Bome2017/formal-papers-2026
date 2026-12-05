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

public import Papers.arxiv_2604_13588.BitSeparation

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Homogeneous Local-Information Achievability and Escape Concentration

This module formalizes the local-information achievability analysis for homogeneous tandem binary
erasure channels: the single-bit forward-the-last-received building block, the bit-separation
schedule (`sepLen`, `homTau`, `homKappa`), the wave-front escape event and maximal Azuma–Hoeffding
bound (`homEscapeEvent_prob_le`), the repaired non-collision probability lower bound
(`repaired_prop_colli`), homogeneous local information-velocity achievability across the constant
and sub-square-root polynomial message regimes, and a compiling counterexample refuting the literal
non-collision index range (`not_literal_prop_colli`).

## Main declarations

- `Papers.«arxiv-2604.13588».singleBitForwardPolicy`,
  `Papers.«arxiv-2604.13588».localErrorProb_singleBitForwardPolicy_hom_le`,
  `Papers.«arxiv-2604.13588».le_infoVelocity_singleBit_hom`: single-bit
  forward-the-last-received local relay policy, exponential error bound, and velocity `1 - ε`
  achievability.
- `Papers.«arxiv-2604.13588».sepLen`, `Papers.«arxiv-2604.13588».homTau`,
  `Papers.«arxiv-2604.13588».homKappa`,
  `Papers.«arxiv-2604.13588».integral_coupledWaveFront_eq_homKappa`: bit-separation block length,
  homogeneous decoding schedule, expected wave-front location, and martingale expectation identity.
- `Papers.«arxiv-2604.13588».homEscapeEvent`,
  `Papers.«arxiv-2604.13588».iInter_compl_homEscapeEvent_subset_repairedEventA`,
  `Papers.«arxiv-2604.13588».homEscapeEvent_prob_le`: homogeneous escape event, deterministic
  reduction of `repairedEventA`, and maximal Azuma–Hoeffding tail bound.
- `Papers.«arxiv-2604.13588».repaired_prop_colli`,
  `Papers.«arxiv-2604.13588».localErrorProb_bitSep_hom_le`,
  `Papers.«arxiv-2604.13588».le_infoVelocity_local_hom_poly`,
  `Papers.«arxiv-2604.13588».le_infoVelocity_local_hom_const`: repaired homogeneous non-collision
  bound, block decoding error bound, and local information-velocity achievability.
- `Papers.«arxiv-2604.13588».literalEventA_iInter_prob_le_one_sub`,
  `Papers.«arxiv-2604.13588».eventually_not_literal_prop_colli`,
  `Papers.«arxiv-2604.13588».not_literal_prop_colli`: upper bound `1 - ε_0` on the literal
  non-collision event and refutation on valid homogeneous parameters.

## Source correspondence

Corresponds to `arXiv_v1/sec_achievability.tex` (lines 1–166,
`\label{subsec: scheme}`, `\label{prop: colli}`) and
`arXiv_v1/app_omitted_proofs.tex` (`\label{app:omitted_proofs}`,
`\label{lem: esc_prob}`) in `arXiv:2604.13588v1`.

## Formalization notes

In `arXiv:2604.13588v1` eq. `\eqref{eq:success_suff_cond_1}`, the non-collision range for
`I_{j+1, n} < I_{j, n}` is written `j l_sep^{(k)} < n < τ_j` (`literalEventA`) instead of
`(j + 1) l_sep^{(k)} < n < τ_j` (`repairedEventA`). At `n = 1` for `j = 0` (`m ≥ 2`),
`I_{1, 1} = 0` while `P{I_{0, 1} = 0} = ε`, capping `P(⋂ j, literalEventA j) ≤ 1 - ε` and refuting
the exponential bound as `k → ∞` (`not_literal_prop_colli`). Restricting non-collision to
`(j + 1) l_sep^{(k)} < n < τ_j` yields `\label{prop: colli}` (`repaired_prop_colli`).
-/

public section

namespace Papers.arxiv_2604_13588

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-! ### Finite Discrete Union-Bound Complement Helper -/

/-- Union-bound lower bound `1 - ∑ j, P.real (E j) ≤ P.real (⋂ j, (E j)ᶜ)` on a discrete
probability space. -/
theorem measureReal_iInter_compl_ge_one_sub_sum {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {m : ℕ}
    (E : Fin m → Set Ω) :
    1 - ∑ j : Fin m, P.real (E j) ≤ P.real (⋂ j : Fin m, (E j)ᶜ) := by
  have hcompl : (⋂ j : Fin m, (E j)ᶜ) = (⋃ j : Fin m, E j)ᶜ := by ext; simp
  have hu : P.real Set.univ = 1 := by simp [measureReal_def]
  rw [hcompl, measureReal_compl (MeasurableSet.of_discrete), hu]
  have hunion : P.real (⋃ j : Fin m, E j) ≤ ∑ j : Fin m, P.real (E j) := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_sum (fun j _ ↦ measure_ne_top P (E j))]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun j _ ↦ measure_ne_top P (E j))
      (measure_iUnion_fintype_le P E)
  linarith

/-! ### Single-Bit Forward-the-Last-Received Scheme -/

/-- Single-bit forward-the-last-received local relay policy: the source transmits the single
message bit repeatedly, each relay forwards its last non-erased received bit, and the destination
reads the last non-erased bit up to decoding time `τ`. -/
def singleBitForwardPolicy (k t τ : ℕ) : LocalRelayPolicy 1 k t :=
  bitSepPolicy 1 k t 1 (fun _ ↦ τ)

/-- Unfolding equation for `singleBitForwardPolicy`. -/
theorem singleBitForwardPolicy_def (k t τ : ℕ) :
    singleBitForwardPolicy k t τ = bitSepPolicy 1 k t 1 (fun _ ↦ τ) := by rfl

/-- The block error probability of `singleBitForwardPolicy` is bounded by the probability that the
coupled wave-front has not reached hop `k` by time `τ`. -/
theorem localErrorProb_singleBitForwardPolicy_le_waveFront {k t τ : ℕ} (hk : 0 < k) (hτ : τ ≤ t)
    (ε : ℕ → ℝ) (pVirt : ℝ) :
    localErrorProb 1 k t hk ε (singleBitForwardPolicy k t τ) ≤
      (coupledLinkMeasure k t ε pVirt).real {ω | coupledWaveFront k t 1 ω 0 τ < k} := by
  rw [singleBitForwardPolicy_def]
  have hbase := localErrorProb_bitSepPolicy_le_compl_repairedEventA (m := 1) hk Nat.one_pos
    (fun _ ↦ τ) (fun _ ↦ hτ) ε pVirt
  refine hbase.trans ?_
  let P := coupledLinkMeasure k t ε pVirt
  have hu : P.real Set.univ = 1 := by simp [measureReal_def]
  have hcompl : 1 - P.real (⋂ j : Fin 1, repairedEventA 1 k t 1 (fun _ ↦ τ) j) =
      P.real (⋂ j : Fin 1, repairedEventA 1 k t 1 (fun _ ↦ τ) j)ᶜ := by
    rw [measureReal_compl (MeasurableSet.of_discrete), hu]
  rw [hcompl]
  refine measureReal_mono fun ω hω ↦ ?_
  by_contra hge
  apply hω
  rw [Set.mem_iInter]
  intro j
  have hj0 : j.1 = 0 := by omega
  rw [mem_repairedEventA_iff, hj0]
  exact ⟨fun hlt ↦ absurd hlt (by omega), Nat.le_of_not_lt hge⟩

/-- Exponential error upper bound for `singleBitForwardPolicy` over a homogeneous `BEC(ε)` tandem
whenever `(k : ℝ) < (τ : ℝ) * (1 - ε)`. -/
theorem localErrorProb_singleBitForwardPolicy_hom_le {k t τ : ℕ} (hk : 0 < k) (hτ : τ ≤ t)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hdrift : (k : ℝ) < (τ : ℝ) * (1 - ε)) :
    localErrorProb 1 k t hk (fun _ ↦ ε) (singleBitForwardPolicy k t τ) ≤
      2 * Real.exp (-(((τ : ℝ) * (1 - ε) - (k : ℝ)) ^ 2) / (2 * (τ : ℝ))) := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := by
    by_contra hle; push Not at hle
    have hτ0 : τ = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg τ)
    subst hτ0; simp at hdrift; linarith
  refine (localErrorProb_singleBitForwardPolicy_le_waveFront hk hτ (fun _ ↦ ε) (1 - ε)).trans ?_
  have haz := waveFrontMartingale_max_abs_ge_le k t 1 0 τ (fun _ ↦ ε) (1 - ε) (fun i ↦ (i : ℝ))
    (d := 1 - ε) (M := 1) (V := (τ : ℝ)) (r := (τ : ℝ) * (1 - ε) - (k : ℝ))
    (fun _ _ ↦ ⟨hε0.le, hε1.le⟩) ⟨by linarith, by linarith⟩ (by simp)
    (fun i ↦ by rw [waveFrontStepProb_def]; split_ifs <;> push_cast <;> ring)
    (fun i ↦ by
      constructor
      · have heq : ((i + 1 : ℕ) : ℝ) - (i : ℝ) - (1 - ε) = ε := by push_cast; ring
        rw [heq, abs_of_pos hε0]; exact hε1.le
      · rw [abs_neg, abs_of_pos (by linarith)]; linarith)
    (by omega) (by simp) (by linarith)
  refine (measureReal_mono ?_).trans haz
  intro ω hlt
  have hle_k : (coupledWaveFront k t 1 ω 0 τ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlt.le
  refine ⟨τ, le_rfl, ?_⟩
  simp only [zero_mul, zero_add]
  rw [abs_of_nonpos (by linarith)]
  linarith

/-! ### Bit-Separation Schedule and Expected Wave-Front Location -/

/-- Bit-separation repetition count `l_{\mathrm{sep}}^{(k)} = ⌈c k^{1/2 + δ_{\mathrm{sep}}}⌉₊`. -/
noncomputable def sepLen (c δ_sep : ℝ) (k : ℕ) : ℕ :=
  Nat.ceil (c * (k : ℝ) ^ ((1 / 2 : ℝ) + δ_sep))

/-- Unfolding equation for `sepLen`. -/
theorem sepLen_def (c δ_sep : ℝ) (k : ℕ) :
    sepLen c δ_sep k = Nat.ceil (c * (k : ℝ) ^ ((1 / 2 : ℝ) + δ_sep)) := by rfl

/-- Lower bound `c * k^{1/2 + δ_sep} ≤ sepLen c δ_sep k`. -/
theorem le_sepLen (c δ_sep : ℝ) (k : ℕ) :
    c * (k : ℝ) ^ ((1 / 2 : ℝ) + δ_sep) ≤ (sepLen c δ_sep k : ℝ) := by
  rw [sepLen_def]; exact Nat.le_ceil _

/-- Upper bound `sepLen c δ_sep k < c * k^{1/2 + δ_sep} + 1` when `0 ≤ c`. -/
theorem sepLen_lt_add_one {c : ℝ} (hc : 0 ≤ c) (δ_sep : ℝ) (k : ℕ) :
    (sepLen c δ_sep k : ℝ) < c * (k : ℝ) ^ ((1 / 2 : ℝ) + δ_sep) + 1 := by
  rw [sepLen_def]
  exact Nat.ceil_lt_add_one (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg k) _))

/-- Strict positivity `0 < sepLen c δ_sep k` for `0 < c` and `1 ≤ k`. -/
theorem sepLen_pos {c : ℝ} (hc : 0 < c) (δ_sep : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    0 < sepLen c δ_sep k := by
  rw [sepLen_def, Nat.ceil_pos]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  exact mul_pos hc (Real.rpow_pos_of_pos hk_pos _)

/-- Divergence `sepLen c δ_sep k → ∞` as `k → ∞` whenever `0 < c` and `-1 / 2 < δ_sep`. -/
theorem tendsto_sepLen_atTop {c δ_sep : ℝ} (hc : 0 < c) (hδ : -(1 / 2 : ℝ) < δ_sep) :
    Tendsto (fun k : ℕ ↦ (sepLen c δ_sep k : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (le_sepLen c δ_sep) ?_
  exact Filter.Tendsto.const_mul_atTop hc
    ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < (1 / 2 : ℝ) + δ_sep)).comp
      tendsto_natCast_atTop_atTop)

/-- Homogeneous bit-separation decoding time
`τ_j = ⌊k / (1 - ε) + (j + 1 / 2) * L⌋₊` for bit `j`. -/
noncomputable def homTau (ε : ℝ) (L k j : ℕ) : ℕ :=
  Nat.floor ((k : ℝ) / (1 - ε) + ((j : ℝ) + 1 / 2) * (L : ℝ))

/-- Unfolding equation for `homTau`. -/
theorem homTau_def (ε : ℝ) (L k j : ℕ) :
    homTau ε L k j = Nat.floor ((k : ℝ) / (1 - ε) + ((j : ℝ) + 1 / 2) * (L : ℝ)) := by rfl

/-- Upper bound `homTau ε L k j ≤ k / (1 - ε) + (j + 1 / 2) * L` for `ε < 1`. -/
theorem homTau_le {ε : ℝ} (hε1 : ε < 1) (L k j : ℕ) :
    (homTau ε L k j : ℝ) ≤ (k : ℝ) / (1 - ε) + ((j : ℝ) + 1 / 2) * (L : ℝ) := by
  rw [homTau_def]
  have h1 : 0 < 1 - ε := sub_pos.mpr hε1
  exact Nat.floor_le (by positivity)

/-- Strict lower bound `k / (1 - ε) + (j + 1 / 2) * L < homTau ε L k j + 1`. -/
theorem lt_homTau_add_one (ε : ℝ) (L k j : ℕ) :
    (k : ℝ) / (1 - ε) + ((j : ℝ) + 1 / 2) * (L : ℝ) < (homTau ε L k j : ℝ) + 1 := by
  rw [homTau_def]; exact Nat.lt_floor_add_one _

/-- Lower bound `j * L ≤ homTau ε L k j` for `ε < 1`. -/
theorem mul_le_homTau {ε : ℝ} (hε1 : ε < 1) (L k j : ℕ) :
    j * L ≤ homTau ε L k j := by
  rw [homTau_def]
  have h1 : 0 < 1 - ε := sub_pos.mpr hε1
  refine Nat.le_floor ?_
  push_cast
  have hk0 : 0 ≤ (k : ℝ) / (1 - ε) := by positivity
  have hL0 : 0 ≤ (1 / 2 : ℝ) * (L : ℝ) := by positivity
  linarith

/-- Strict lower bound `j * L < homTau ε L k j` when `0 ≤ ε < 1` and `1 ≤ k`. -/
theorem mul_lt_homTau {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (L : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (j : ℕ) : j * L < homTau ε L k j := by
  rw [homTau_def]
  have h1 : 0 < 1 - ε := sub_pos.mpr hε1
  have hk1 : (1 : ℝ) ≤ (k : ℝ) / (1 - ε) := by
    rw [le_div_iff₀ h1]
    have hkc : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hle : j * L + 1 ≤ Nat.floor ((k : ℝ) / (1 - ε) + ((j : ℝ) + 1 / 2) * (L : ℝ)) := by
    refine Nat.le_floor ?_
    push_cast
    have hL0 : 0 ≤ (1 / 2 : ℝ) * (L : ℝ) := by positivity
    linarith
  omega

/-- Monotonicity of `homTau ε L k` in the bit index `j`. -/
theorem homTau_mono (ε : ℝ) (L k : ℕ) : Monotone (homTau ε L k) := by
  intro j₁ j₂ hj
  rw [homTau_def, homTau_def]
  refine Nat.floor_mono ?_
  have hjc : (j₁ : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hj
  have hL0 : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
  nlinarith

/-- Expected location `κ_{j, n} = (n - j * L) * (1 - ε)` of the homogeneous wave-front `I_{j, n}`.
-/
def homKappa (ε : ℝ) (L j n : ℕ) : ℝ :=
  ((n : ℝ) - ((j * L : ℕ) : ℝ)) * (1 - ε)

/-- Unfolding equation for `homKappa`. -/
theorem homKappa_def (ε : ℝ) (L j n : ℕ) :
    homKappa ε L j n = ((n : ℝ) - ((j * L : ℕ) : ℝ)) * (1 - ε) := by rfl

/-- Exact spacing `homKappa ε L j n - homKappa ε L (j + 1) n = L * (1 - ε)` between consecutive
expected wave-fronts. -/
theorem homKappa_sub_succ (ε : ℝ) (L j n : ℕ) :
    homKappa ε L j n - homKappa ε L (j + 1) n = (L : ℝ) * (1 - ε) := by
  rw [homKappa_def, homKappa_def]; push_cast; ring

/-- Martingale expectation identity `E[I_{j, n}] = homKappa ε L j n` for `j * L ≤ n ≤ t`. -/
theorem integral_coupledWaveFront_eq_homKappa (k t L j n : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hjl : j * L ≤ n) (hnt : n ≤ t) :
    ∫ ω, (coupledWaveFront k t L ω j n : ℝ) ∂coupledLinkMeasure k t (fun _ ↦ ε) (1 - ε) =
      homKappa ε L j n := by
  have heq_n : j * L + (n - j * L) = n := Nat.add_sub_of_le hjl
  have hint := integral_coupledWaveFront_of_const_drift k t L j (fun _ ↦ ε) (1 - ε)
    (fun i ↦ (i : ℝ)) (1 - ε) (fun _ _ ↦ ⟨hε0, hε1⟩) ⟨by linarith, by linarith⟩
    (fun i ↦ by rw [waveFrontStepProb_def]; split_ifs <;> push_cast <;> ring)
    (m := n - j * L) (by omega)
  rw [heq_n] at hint
  rw [hint, homKappa_def]
  simp [Nat.cast_sub hjl]

/-! ### Homogeneous Escape Event and Concentration Bound -/

/-- Homogeneous wave-front escape event `\mcal{E}_j`: existence of `n` in `(j * L, τ_j]` where
`|I_{j, n} - κ_{j, n}| ≥ (1 / 2) * L * (1 - ε)`. -/
def homEscapeEvent (ε : ℝ) (k t L j : ℕ) : Set (CoupledLinkSpace k t) :=
  {ω | ∃ n, j * L < n ∧ n ≤ homTau ε L k j ∧
    (1 / 2 : ℝ) * (L : ℝ) * (1 - ε) ≤
      |(coupledWaveFront k t L ω j n : ℝ) - homKappa ε L j n|}

/-- Unfolding equation for `homEscapeEvent`. -/
theorem homEscapeEvent_def (ε : ℝ) (k t L j : ℕ) :
    homEscapeEvent ε k t L j =
      {ω | ∃ n, j * L < n ∧ n ≤ homTau ε L k j ∧
        (1 / 2 : ℝ) * (L : ℝ) * (1 - ε) ≤
          |(coupledWaveFront k t L ω j n : ℝ) - homKappa ε L j n|} := by rfl

@[simp]
theorem mem_homEscapeEvent_iff {ε : ℝ} {k t L j : ℕ} {ω : CoupledLinkSpace k t} :
    ω ∈ homEscapeEvent ε k t L j ↔
      ∃ n, j * L < n ∧ n ≤ homTau ε L k j ∧
        (1 / 2 : ℝ) * (L : ℝ) * (1 - ε) ≤
          |(coupledWaveFront k t L ω j n : ℝ) - homKappa ε L j n| := by rfl

/-- Deterministic sufficiency of non-escape: if no bit `j < m` escapes its controlled range up to
`homTau ε L k j`, then `repairedEventA` holds for every bit `j < m`. -/
theorem iInter_compl_homEscapeEvent_subset_repairedEventA {m k t L : ℕ} (hk : 0 < k)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (⋂ j : Fin m, (homEscapeEvent ε k t L j.1)ᶜ) ⊆
      ⋂ j : Fin m, repairedEventA m k t L (fun r ↦ homTau ε L k r.1) j := by
  intro ω hω
  rw [Set.mem_iInter] at hω ⊢
  have h1 : 0 < 1 - ε := sub_pos.mpr hε1
  have hnoesc : ∀ (r : Fin m) (n : ℕ), r.1 * L < n → n ≤ homTau ε L k r.1 →
      |(coupledWaveFront k t L ω r.1 n : ℝ) - homKappa ε L r.1 n| <
        (1 / 2 : ℝ) * (L : ℝ) * (1 - ε) := by
    intro r n hlo hhi
    have hnot : ω ∉ homEscapeEvent ε k t L r.1 := hω r
    rw [mem_homEscapeEvent_iff] at hnot
    push Not at hnot
    exact hnot n hlo hhi
  intro j
  rw [mem_repairedEventA_iff]
  set τj := homTau ε L k j.1
  refine ⟨fun hnext ↦ ?_, ?_⟩
  · let j' : Fin m := ⟨j.1 + 1, hnext⟩
    have hτ_mono : τj ≤ homTau ε L k j'.1 := homTau_mono ε L k (Nat.le_succ j.1)
    refine ⟨fun n hn_lo hn_hi ↦ ?_, ?_⟩
    · have hj_lo : j.1 * L < n :=
        lt_of_le_of_lt (Nat.mul_le_mul_right L (Nat.le_succ j.1)) hn_lo
      have hbd_j := (abs_lt.mp (hnoesc j n hj_lo hn_hi.le)).1
      have hbd_j' := (abs_lt.mp (hnoesc j' n hn_lo (hn_hi.le.trans hτ_mono))).2
      have hsep := homKappa_sub_succ ε L j.1 n
      have hlt_real : (coupledWaveFront k t L ω (j.1 + 1) n : ℝ) <
          (coupledWaveFront k t L ω j.1 n : ℝ) := by linarith
      exact_mod_cast hlt_real
    · by_cases hle_jl : τj ≤ (j.1 + 1) * L
      · rw [coupledWaveFront_eq_zero_of_le k t L ω (j.1 + 1) τj hle_jl]
        exact hk
      · have hgt_jl : (j.1 + 1) * L < τj := Nat.lt_of_not_ge hle_jl
        have hbd_j' := (abs_lt.mp (hnoesc j' τj hgt_jl hτ_mono)).2
        have hτ_ub := homTau_le hε1 L k j.1
        have hk_ub : homKappa ε L (j.1 + 1) τj + (1 / 2 : ℝ) * (L : ℝ) * (1 - ε) ≤ (k : ℝ) := by
          rw [homKappa_def]
          push_cast
          have hsub : (τj : ℝ) - ((j.1 : ℝ) + 1 / 2) * (L : ℝ) ≤ (k : ℝ) / (1 - ε) := by linarith
          calc ((τj : ℝ) - ((j.1 : ℝ) + 1) * (L : ℝ)) * (1 - ε) +
                (1 / 2 : ℝ) * (L : ℝ) * (1 - ε)
              = ((τj : ℝ) - ((j.1 : ℝ) + 1 / 2) * (L : ℝ)) * (1 - ε) := by ring
            _ ≤ ((k : ℝ) / (1 - ε)) * (1 - ε) := mul_le_mul_of_nonneg_right hsub h1.le
            _ = (k : ℝ) := div_mul_cancel₀ _ h1.ne'
        have hlt_real : (coupledWaveFront k t L ω (j.1 + 1) τj : ℝ) < (k : ℝ) := by linarith
        exact_mod_cast hlt_real
  · have hjl_lt : j.1 * L < τj := mul_lt_homTau hε0.le hε1 L hk j.1
    have hbd_j := (abs_lt.mp (hnoesc j τj hjl_lt le_rfl)).1
    have hτ_lb := lt_homTau_add_one ε L k j.1
    have hk_lb : (k : ℝ) - 1 < homKappa ε L j.1 τj - (1 / 2 : ℝ) * (L : ℝ) * (1 - ε) := by
      rw [homKappa_def]
      push_cast
      have hsub : (k : ℝ) / (1 - ε) - 1 < (τj : ℝ) - ((j.1 : ℝ) + 1 / 2) * (L : ℝ) := by linarith
      have hmul : ((k : ℝ) / (1 - ε) - 1) * (1 - ε) <
          ((τj : ℝ) - ((j.1 : ℝ) + 1 / 2) * (L : ℝ)) * (1 - ε) :=
        mul_lt_mul_of_pos_right hsub h1
      have hsimp : ((k : ℝ) / (1 - ε) - 1) * (1 - ε) = (k : ℝ) - (1 - ε) := by
        rw [sub_mul, div_mul_cancel₀ _ h1.ne', one_mul]
      have hrhs : ((τj : ℝ) - ((j.1 : ℝ) + 1 / 2) * (L : ℝ)) * (1 - ε) =
          ((τj : ℝ) - (j.1 : ℝ) * (L : ℝ)) * (1 - ε) - (1 / 2 : ℝ) * (L : ℝ) * (1 - ε) := by ring
      linarith
    have hgt_real : (k : ℝ) - 1 < (coupledWaveFront k t L ω j.1 τj : ℝ) := by linarith
    by_contra hlt_nat
    push Not at hlt_nat
    have hle_nat : coupledWaveFront k t L ω j.1 τj + 1 ≤ k := hlt_nat
    have hle_real : (coupledWaveFront k t L ω j.1 τj : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast hle_nat
    linarith

/-- Maximal Azuma–Hoeffding upper bound on the homogeneous wave-front escape probability. -/
theorem homEscapeEvent_prob_le {k t L j : ℕ} (hL : 0 < L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hτ : homTau ε L k j ≤ t) :
    (coupledLinkMeasure k t (fun _ ↦ ε) (1 - ε)).real (homEscapeEvent ε k t L j) ≤
      2 * Real.exp (-(((1 / 2 : ℝ) * (L : ℝ) * (1 - ε)) ^ 2) /
        (2 * ((k : ℝ) / (1 - ε) + (1 / 2 : ℝ) * (L : ℝ)))) := by
  have h1 : 0 < 1 - ε := sub_pos.mpr hε1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hjl_le : j * L ≤ homTau ε L k j := mul_le_homTau hε1 L k j
  let N := homTau ε L k j - j * L
  have hN_le : (N : ℝ) * 1 ^ 2 ≤ (k : ℝ) / (1 - ε) + (1 / 2 : ℝ) * (L : ℝ) := by
    have hτ_ub := homTau_le hε1 L k j
    have hsub : (N : ℝ) = (homTau ε L k j : ℝ) - (j : ℝ) * (L : ℝ) := by
      dsimp [N]; rw [Nat.cast_sub hjl_le]; push_cast; rfl
    linarith
  have haz := waveFrontMartingale_max_abs_ge_le k t L j N (fun _ ↦ ε) (1 - ε)
    (fun i ↦ (i : ℝ)) (d := 1 - ε) (M := 1)
    (V := (k : ℝ) / (1 - ε) + (1 / 2 : ℝ) * (L : ℝ))
    (r := (1 / 2 : ℝ) * (L : ℝ) * (1 - ε))
    (fun _ _ ↦ ⟨hε0.le, hε1.le⟩) ⟨h1.le, by linarith⟩ (by simp)
    (fun i ↦ by rw [waveFrontStepProb_def]; split_ifs <;> push_cast <;> ring)
    (fun i ↦ by
      constructor
      · have heq : ((i + 1 : ℕ) : ℝ) - (i : ℝ) - (1 - ε) = ε := by push_cast; ring
        rw [heq, abs_of_pos hε0]; exact hε1.le
      · rw [abs_neg, abs_of_pos h1]; linarith)
    (by omega) hN_le (by positivity)
  refine (measureReal_mono ?_).trans haz
  rintro ω ⟨n, hn_lo, hn_hi, hge⟩
  refine ⟨n - j * L, Nat.sub_le_sub_right hn_hi (j * L), ?_⟩
  have hn_eq : j * L + (n - j * L) = n := Nat.add_sub_of_le hn_lo.le
  have hk_eq : ((n - j * L : ℕ) : ℝ) * (1 - ε) = homKappa ε L j n := by
    rw [homKappa_def, Nat.cast_sub hn_lo.le]
  rwa [hn_eq, hk_eq]

/-- Monotonicity of `u ↦ u ^ 2 / (A + B * u)` on `[0, ∞)` when `0 < A` and `0 ≤ B`. -/
theorem sq_div_linear_mono {A B u₀ u : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hu₀ : 0 ≤ u₀) (hu : u₀ ≤ u) :
    u₀ ^ 2 / (A + B * u₀) ≤ u ^ 2 / (A + B * u) := by
  have hd₀ : 0 < A + B * u₀ := by positivity
  have hd : 0 < A + B * u := by linarith [mul_nonneg hB (hu₀.trans hu)]
  rw [div_le_div_iff₀ hd₀ hd]
  have hdiff : u ^ 2 * (A + B * u₀) - u₀ ^ 2 * (A + B * u) =
      A * (u - u₀) * (u + u₀) + B * u * u₀ * (u - u₀) := by ring
  have hnonneg : 0 ≤ A * (u - u₀) * (u + u₀) + B * u * u₀ * (u - u₀) :=
    add_nonneg (mul_nonneg (mul_nonneg hA.le (sub_nonneg.mpr hu)) (by linarith))
      (mul_nonneg (mul_nonneg (mul_nonneg hB (hu₀.trans hu)) hu₀) (sub_nonneg.mpr hu))
  linarith

/-! ### Repaired Homogeneous Non-Collision Bound and Velocity Achievability -/

/-- Repaired homogeneous non-collision probability lower bound for the bit-separation scheme:
`P(⋂ j, repairedEventA j) ≥ 1 - 2 m exp(-c' k^{2 δ_sep} / (1 + (1/2)(1 - ε) c k^{δ_sep - 1/2}))`
with `c' = (1 - ε)^3 c^2 / 8`. -/
theorem repaired_prop_colli {m k t : ℕ} (hk : 0 < k) {ε c δ_sep : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hc : 0 < c)
    (hτ : ∀ j : Fin m, homTau ε (sepLen c δ_sep k) k j.1 ≤ t) :
    1 - 2 * (m : ℝ) * Real.exp
        (-(((1 - ε) ^ 3 * c ^ 2 / 8) * (k : ℝ) ^ (2 * δ_sep)) /
          (1 + (1 / 2 : ℝ) * (1 - ε) * c * (k : ℝ) ^ (δ_sep - 1 / 2))) ≤
      (coupledLinkMeasure k t (fun _ ↦ ε) (1 - ε)).real
        (⋂ j : Fin m, repairedEventA m k t (sepLen c δ_sep k)
          (fun r ↦ homTau ε (sepLen c δ_sep k) k r.1) j) := by
  let L := sepLen c δ_sep k
  let P := coupledLinkMeasure k t (fun _ ↦ ε) (1 - ε)
  have hL : 0 < L := sepLen_pos hc δ_sep hk
  have h1 : 0 < 1 - ε := sub_pos.mpr hε1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hub : P.real (⋂ j : Fin m, (homEscapeEvent ε k t L j.1)ᶜ) ≤
      P.real (⋂ j : Fin m, repairedEventA m k t L (fun r ↦ homTau ε L k r.1) j) :=
    measureReal_mono (iInter_compl_homEscapeEvent_subset_repairedEventA hk hε0 hε1)
  have hunion := measureReal_iInter_compl_ge_one_sub_sum P
    (fun j : Fin m ↦ homEscapeEvent ε k t L j.1)
  set u₀ := c * (k : ℝ) ^ ((1 / 2 : ℝ) + δ_sep)
  have hu₀_pos : 0 < u₀ := mul_pos hc (Real.rpow_pos_of_pos hk_pos _)
  have hterm : ∀ j : Fin m, P.real (homEscapeEvent ε k t L j.1) ≤
      2 * Real.exp (-(((1 - ε) ^ 3 * c ^ 2 / 8) * (k : ℝ) ^ (2 * δ_sep)) /
        (1 + (1 / 2 : ℝ) * (1 - ε) * c * (k : ℝ) ^ (δ_sep - 1 / 2))) := by
    intro j
    refine (homEscapeEvent_prob_le hL hε0 hε1 (hτ j)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    have hmono := sq_div_linear_mono (A := (k : ℝ) / (1 - ε)) (B := 1 / 2)
      (div_pos hk_pos h1) (by positivity) hu₀_pos.le (le_sepLen c δ_sep k)
    have hexp_ge : (((1 - ε) ^ 2 / 8) * (u₀ ^ 2 / ((k : ℝ) / (1 - ε) + (1 / 2 : ℝ) * u₀))) ≤
        (((1 / 2 : ℝ) * (L : ℝ) * (1 - ε)) ^ 2) /
          (2 * ((k : ℝ) / (1 - ε) + (1 / 2 : ℝ) * (L : ℝ))) := by
      have hd_L : 0 < (k : ℝ) / (1 - ε) + (1 / 2 : ℝ) * (L : ℝ) := by positivity
      have hrhs : (((1 / 2 : ℝ) * (L : ℝ) * (1 - ε)) ^ 2) /
          (2 * ((k : ℝ) / (1 - ε) + (1 / 2 : ℝ) * (L : ℝ))) =
          ((1 - ε) ^ 2 / 8) *
            ((L : ℝ) ^ 2 / ((k : ℝ) / (1 - ε) + (1 / 2 : ℝ) * (L : ℝ))) := by
        field_simp [hd_L.ne']
        ring
      rw [hrhs]
      exact mul_le_mul_of_nonneg_left hmono (by positivity)
    have hu₀_sq : u₀ ^ 2 = c ^ 2 * ((k : ℝ) * (k : ℝ) ^ (2 * δ_sep)) := by
      dsimp [u₀]
      rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_pos.le]
      have hexp : ((1 / 2 : ℝ) + δ_sep) * ((2 : ℕ) : ℝ) = 1 + 2 * δ_sep := by push_cast; ring
      rw [hexp, Real.rpow_add hk_pos, Real.rpow_one]
    have hu₀_den : (k : ℝ) / (1 - ε) + (1 / 2 : ℝ) * u₀ =
        ((k : ℝ) / (1 - ε)) *
          (1 + (1 / 2 : ℝ) * (1 - ε) * c * (k : ℝ) ^ (δ_sep - 1 / 2)) := by
      dsimp [u₀]
      have hrp : (k : ℝ) ^ ((1 / 2 : ℝ) + δ_sep) =
          (k : ℝ) * (k : ℝ) ^ (δ_sep - 1 / 2) := by
        have heq : (1 / 2 : ℝ) + δ_sep = (δ_sep - 1 / 2) + 1 := by ring
        rw [heq, Real.rpow_add_one hk_pos.ne', mul_comm]
      rw [hrp]
      field_simp [h1.ne']
    have hlhs_eq : ((1 - ε) ^ 2 / 8) * (u₀ ^ 2 / ((k : ℝ) / (1 - ε) + (1 / 2 : ℝ) * u₀)) =
        (((1 - ε) ^ 3 * c ^ 2 / 8) * (k : ℝ) ^ (2 * δ_sep)) /
          (1 + (1 / 2 : ℝ) * (1 - ε) * c * (k : ℝ) ^ (δ_sep - 1 / 2)) := by
      rw [hu₀_sq, hu₀_den]
      have hd_pos : 0 < 1 + (1 / 2 : ℝ) * (1 - ε) * c * (k : ℝ) ^ (δ_sep - 1 / 2) := by
        have := Real.rpow_pos_of_pos hk_pos (δ_sep - 1 / 2); positivity
      field_simp [h1.ne', hk_pos.ne', hd_pos.ne']
    rw [hlhs_eq] at hexp_ge; rw [neg_div, neg_div, neg_le_neg_iff]; exact hexp_ge
  have hsum_le : ∑ j : Fin m, P.real (homEscapeEvent ε k t L j.1) ≤
      2 * (m : ℝ) * Real.exp
        (-(((1 - ε) ^ 3 * c ^ 2 / 8) * (k : ℝ) ^ (2 * δ_sep)) /
          (1 + (1 / 2 : ℝ) * (1 - ε) * c * (k : ℝ) ^ (δ_sep - 1 / 2))) :=
    (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
  linarith

/-- Block decoding error probability bound for `bitSepPolicy` over a homogeneous `BEC(ε)` tandem. -/
theorem localErrorProb_bitSep_hom_le {m k t : ℕ} (hk : 0 < k) {ε c δ_sep : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hc : 0 < c)
    (hτ : ∀ j : Fin m, homTau ε (sepLen c δ_sep k) k j.1 ≤ t) :
    localErrorProb m k t hk (fun _ ↦ ε)
        (bitSepPolicy m k t (sepLen c δ_sep k)
          (fun j ↦ homTau ε (sepLen c δ_sep k) k j.1)) ≤
      2 * (m : ℝ) * Real.exp
        (-(((1 - ε) ^ 3 * c ^ 2 / 8) * (k : ℝ) ^ (2 * δ_sep)) /
          (1 + (1 / 2 : ℝ) * (1 - ε) * c * (k : ℝ) ^ (δ_sep - 1 / 2))) := by
  have h1 := localErrorProb_bitSepPolicy_le_compl_repairedEventA hk (sepLen_pos hc δ_sep hk)
    (fun j ↦ homTau ε (sepLen c δ_sep k) k j.1) hτ (fun _ ↦ ε) (1 - ε)
  have h2 := repaired_prop_colli hk hε0 hε1 hc hτ; linarith

/-- Homogeneous local information-velocity achievability `1 - ε ≤ infoVelocity false (fun _ ↦ 1)
(fun _ ↦ ε) ξ` proved directly via `singleBitForwardPolicy`. -/
theorem le_infoVelocity_singleBit_hom {ε : ℝ} {ξ : ℕ → ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hξ0 : ∀ᶠ k : ℕ in atTop, 0 < ξ k)
    (hξ_tend : Tendsto ξ atTop (𝓝 0))
    (hξ_log : Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * Real.log (1 / ξ k)) atTop (𝓝 0)) :
    1 - ε ≤ infoVelocity false (fun _ ↦ 1) (fun _ ↦ ε) ξ := by
  have h1 : 0 < 1 - ε := sub_pos.mpr hε1
  have hξ_half : ∀ᶠ k : ℕ in atTop, ξ k ≤ 1 / 2 :=
    (hξ_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ hk ↦ hk.le
  refine le_infoVelocity_of_eventually_minDelay_le false
    (Filter.Eventually.of_forall fun _ ↦ le_rfl) (fun _ ↦ hε1) hξ0 hξ_half ?_
  intro u hu
  let u' : ℝ := max u ((1 - ε) / 2)
  have hu'_pos : 0 < u' := lt_of_lt_of_le (half_pos h1) (le_max_right _ _)
  have hu'_lt : u' < 1 - ε := max_lt hu (half_lt_self h1)
  have hu_le : u ≤ u' := le_max_left _ _
  let τ : ℕ → ℕ := fun k ↦ Nat.floor ((k : ℝ) / u')
  let δ : ℝ := (1 - ε - u') / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let γ : ℝ := δ ^ 2 / (4 * u')
  have hγ_pos : 0 < γ := by positivity
  have hlog_ev : ∀ᶠ k : ℕ in atTop, (1 / (k : ℝ)) * Real.log (1 / ξ k) < γ :=
    hξ_log.eventually (gt_mem_nhds hγ_pos)
  have hk_large : ∀ᶠ k : ℕ in atTop,
      max (2 * u' * (1 - ε) / (1 - ε - u')) (4 * Real.log 2 / γ) < (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  refine ⟨τ, ?_, ?_⟩
  · refine (((hξ0.and hlog_ev).and hk_large).and (eventually_ge_atTop 1)).mono
      fun k ⟨⟨⟨hkξ0, hklog⟩, hklg⟩, hk1⟩ hk ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hτ_lb : (k : ℝ) / u' - 1 < (τ k : ℝ) := by
      have := Nat.lt_floor_add_one ((k : ℝ) / u'); dsimp [τ]; linarith
    have hτ_ub : (τ k : ℝ) ≤ (k : ℝ) / u' := Nat.floor_le (div_nonneg hk_pos.le hu'_pos.le)
    have hklg1 : 2 * u' * (1 - ε) / (1 - ε - u') < (k : ℝ) := (max_lt_iff.mp hklg).1
    have hklg2 : 4 * Real.log 2 / γ < (k : ℝ) := (max_lt_iff.mp hklg).2
    have hgap : δ * ((k : ℝ) / u') < (τ k : ℝ) * (1 - ε) - (k : ℝ) := by
      have hmul1 : (1 - ε - u') * ((k : ℝ) / u') - (1 - ε) <
          (τ k : ℝ) * (1 - ε) - (k : ℝ) := by
        have h := mul_lt_mul_of_pos_right hτ_lb h1
        have hku : (k : ℝ) = u' * ((k : ℝ) / u') := (mul_div_cancel₀ _ hu'_pos.ne').symm
        linarith
      have hhalf : (1 - ε) < ((1 - ε - u') / 2) * ((k : ℝ) / u') := by
        rw [div_lt_iff₀ (by linarith : 0 < 1 - ε - u')] at hklg1
        have hku : (k : ℝ) * (1 - ε - u') = u' * ((1 - ε - u') * ((k : ℝ) / u')) := by
          field_simp [hu'_pos.ne']
        nlinarith
      dsimp [δ]; linarith
    have hdrift : (k : ℝ) < (τ k : ℝ) * (1 - ε) := by
      have : 0 < δ * ((k : ℝ) / u') := by positivity
      linarith
    have hτ_pos : (0 : ℝ) < (τ k : ℝ) := by nlinarith
    have herr := localErrorProb_singleBitForwardPolicy_hom_le hk le_rfl hε0 hε1 hdrift
    have hexp_ge : 2 * γ * (k : ℝ) ≤
        (((τ k : ℝ) * (1 - ε) - (k : ℝ)) ^ 2) / (2 * (τ k : ℝ)) := by
      have hnum : (δ * ((k : ℝ) / u')) ^ 2 ≤ ((τ k : ℝ) * (1 - ε) - (k : ℝ)) ^ 2 :=
        sq_le_sq' (by nlinarith [div_pos hk_pos hu'_pos]) hgap.le
      have hden : 2 * (τ k : ℝ) ≤ 2 * ((k : ℝ) / u') := by linarith
      have hdiv : (δ * ((k : ℝ) / u')) ^ 2 / (2 * ((k : ℝ) / u')) ≤
          (((τ k : ℝ) * (1 - ε) - (k : ℝ)) ^ 2) / (2 * (τ k : ℝ)) :=
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans
          (div_le_div_of_nonneg_right hnum (by positivity))
      have hsimp : (δ * ((k : ℝ) / u')) ^ 2 / (2 * ((k : ℝ) / u')) = 2 * γ * (k : ℝ) := by
        dsimp [γ]; field_simp [hu'_pos.ne', hk_pos.ne']; ring
      rwa [hsimp] at hdiv
    have hlog_xi : -(γ * (k : ℝ)) < Real.log (ξ k) := by
      have hmul := mul_lt_mul_of_pos_right hklog hk_pos
      have hcancel : (1 / (k : ℝ)) * Real.log (1 / ξ k) * (k : ℝ) = -Real.log (ξ k) := by
        rw [one_div (ξ k), Real.log_inv]; field_simp [hk_pos.ne']
      linarith
    have hlt_xi :
        2 * Real.exp (-(((τ k : ℝ) * (1 - ε) - (k : ℝ)) ^ 2) / (2 * (τ k : ℝ))) < ξ k := by
      have h2 : 2 * Real.exp (-(2 * γ * (k : ℝ))) < Real.exp (-(γ * (k : ℝ))) := by
        have hl2 : Real.log 2 - 2 * γ * (k : ℝ) < -(γ * (k : ℝ)) := by
          rw [div_lt_iff₀ hγ_pos] at hklg2
          have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
          linarith
        calc 2 * Real.exp (-(2 * γ * (k : ℝ)))
            = Real.exp (Real.log 2) * Real.exp (-(2 * γ * (k : ℝ))) := by
                rw [Real.exp_log zero_lt_two]
          _ = Real.exp (Real.log 2 - 2 * γ * (k : ℝ)) := by
                rw [← Real.exp_add]; ring_nf
          _ < Real.exp (-(γ * (k : ℝ))) := Real.exp_lt_exp.mpr hl2
      have h1_le :
          2 * Real.exp (-(((τ k : ℝ) * (1 - ε) - (k : ℝ)) ^ 2) / (2 * (τ k : ℝ))) ≤
            2 * Real.exp (-(2 * γ * (k : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
        rw [neg_div, neg_le_neg_iff]
        exact hexp_ge
      have hxi_exp : Real.exp (-(γ * (k : ℝ))) < ξ k := by
        simpa [Real.exp_log hkξ0] using Real.exp_lt_exp.mpr hlog_xi
      exact (h1_le.trans_lt h2).trans hxi_exp
    exact minDelay_false_le_of_lt hk (herr.trans_lt hlt_xi)
  · refine (eventually_ge_atTop (Nat.ceil u' + 1)).mono fun k hk_ge ↦ ?_
    have hk_ge_u : u' < (k : ℝ) := by
      have h1' : (Nat.ceil u' : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_ge
      linarith [Nat.le_ceil u']
    have hdiv_ge : 1 < (k : ℝ) / u' := (one_lt_div hu'_pos).mpr hk_ge_u
    have hτ_pos_nat : 0 < τ k := Nat.floor_pos.mpr hdiv_ge.le
    have hτ_pos : (0 : ℝ) < (τ k : ℝ) := by exact_mod_cast hτ_pos_nat
    have hτ_ub : (τ k : ℝ) ≤ (k : ℝ) / u' := Nat.floor_le (by positivity)
    have hu'_div : u' ≤ (k : ℝ) / (τ k : ℝ) := by
      rw [le_div_iff₀ hτ_pos]
      have := mul_le_mul_of_nonneg_left hτ_ub hu'_pos.le
      rwa [mul_div_cancel₀ _ hu'_pos.ne'] at this
    exact hu_le.trans hu'_div

/-- Auxiliary asymptotic decay bound `C * k^ρ * exp(-α * k^β) ≤ 1` for sufficiently large `k`. -/
theorem eventually_poly_mul_exp_neg_rpow_le_one {C ρ α β : ℝ}
    (hC : 0 < C) (hρ : 0 ≤ ρ) (hα : 0 < α) (hβ : 0 < β) :
    ∀ᶠ k : ℕ in atTop, C * (k : ℝ) ^ ρ * Real.exp (-α * (k : ℝ) ^ β) ≤ 1 := by
  have hβ2 : 0 < β / 2 := half_pos hβ
  have htend : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (β / 2)) atTop atTop :=
    (tendsto_rpow_atTop hβ2).comp tendsto_natCast_atTop_atTop
  let B : ℝ := (2 * ρ / β + |Real.log C| + 1) / α
  refine ((htend.eventually_ge_atTop (max 1 B)).and (eventually_ge_atTop 1)).mono
    fun k ⟨hkb, hk1⟩ ↦ ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk1
  set y := (k : ℝ) ^ (β / 2)
  have hy1 : 1 ≤ y := le_trans (le_max_left 1 B) hkb
  have hyB : B ≤ y := le_trans (le_max_right 1 B) hkb
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  have hlog_k : Real.log (k : ℝ) ≤ (2 / β) * y := by
    have hlr : Real.log y = (β / 2) * Real.log (k : ℝ) := Real.log_rpow hk_pos (β / 2)
    have hly : Real.log y ≤ y := (Real.log_le_sub_one_of_pos hy_pos).trans (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hly (by positivity : 0 ≤ 2 / β)
    have hcancel : (2 / β) * ((β / 2) * Real.log (k : ℝ)) = Real.log (k : ℝ) := by
      field_simp [hβ.ne']
    rwa [hlr, hcancel] at hmul
  have hy_sq : y * y = (k : ℝ) ^ β := by
    dsimp [y]
    rw [← Real.rpow_add hk_pos, add_halves]
  have hexp_le : Real.log C + ρ * Real.log (k : ℝ) - α * (k : ℝ) ^ β ≤ 0 := by
    have hρlog : ρ * Real.log (k : ℝ) ≤ (2 * ρ / β) * y := by
      have := mul_le_mul_of_nonneg_left hlog_k hρ
      linarith [show ρ * ((2 / β) * y) = (2 * ρ / β) * y by ring]
    have hαy : (2 * ρ / β + |Real.log C| + 1) * y ≤ α * (y * y) := by
      rw [div_le_iff₀ hα] at hyB
      have := mul_le_mul_of_nonneg_right hyB hy_pos.le
      linarith [show α * y * y = α * (y * y) by ring]
    have hlogC : Real.log C ≤ |Real.log C| * y := by
      calc Real.log C ≤ |Real.log C| := le_abs_self _
        _ = |Real.log C| * 1 := (mul_one _).symm
        _ ≤ |Real.log C| * y := mul_le_mul_of_nonneg_left hy1 (abs_nonneg _)
    rw [← hy_sq]
    linarith
  calc C * (k : ℝ) ^ ρ * Real.exp (-α * (k : ℝ) ^ β)
      = Real.exp (Real.log C) * Real.exp (Real.log (k : ℝ) * ρ) *
          Real.exp (-α * (k : ℝ) ^ β) := by
          rw [Real.exp_log hC, Real.rpow_def_of_pos hk_pos]
    _ = Real.exp (Real.log C + ρ * Real.log (k : ℝ) - α * (k : ℝ) ^ β) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hexp_le
    _ = 1 := Real.exp_zero

/-- Asymptotic domination of the bit-separation error bound by `ξ k` under polynomial message
scaling and `(1 / k^{1 - 2ρ}) log(1 / ξ_k) → 0`. -/
theorem eventually_two_mul_exp_div_lt_of_log_tendsto {m : ℕ → ℕ} {ρ c₂ A D₀ B : ℝ}
    {ξ : ℕ → ℝ} (hρ0 : 0 ≤ ρ) (hρ_half : ρ < 1 / 2) (hc₂ : 0 < c₂)
    (hA : 0 < A) (hD₀ : 0 < D₀) (hB : 0 ≤ B)
    (hm_ub : ∀ᶠ k : ℕ in atTop, (m k : ℝ) ≤ c₂ * (k : ℝ) ^ ρ)
    (hξ0 : ∀ᶠ k : ℕ in atTop, 0 < ξ k)
    (hξ_log : Tendsto (fun k : ℕ ↦ (1 / (k : ℝ) ^ (1 - 2 * ρ)) * Real.log (1 / ξ k))
      atTop (𝓝 0)) :
    ∀ᶠ k : ℕ in atTop,
      2 * (m k : ℝ) * Real.exp
        (-(A * (k : ℝ) ^ (2 * (1 / 2 - ρ))) /
          (D₀ * (1 + B * (k : ℝ) ^ ((1 / 2 - ρ) - 1 / 2)))) < ξ k := by
  let D : ℝ := D₀ * (1 + B)
  have hD_pos : 0 < D := by positivity
  let γ : ℝ := A / D
  have hγ_pos : 0 < γ := div_pos hA hD_pos
  have hβ_pos : 0 < 1 - 2 * ρ := by linarith
  have hlog_ev := hξ_log.eventually (gt_mem_nhds (half_pos hγ_pos))
  have hpref_ev := eventually_poly_mul_exp_neg_rpow_le_one
    (mul_pos zero_lt_two hc₂) hρ0 (half_pos hγ_pos) hβ_pos
  refine ((((hm_ub.and hξ0).and hlog_ev).and hpref_ev).and (eventually_ge_atTop 1)).mono
    fun k ⟨⟨⟨⟨hmk_ub, hkξ0⟩, hklog⟩, hkpref⟩, hk1⟩ ↦ ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk1
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hden_le : D₀ * (1 + B * (k : ℝ) ^ ((1 / 2 - ρ) - 1 / 2)) ≤ D := by
    have hrp := Real.rpow_le_one_of_one_le_of_nonpos hk_ge1 (by linarith : (1 / 2 - ρ) - 1 / 2 ≤ 0)
    exact mul_le_mul_of_nonneg_left (by nlinarith) hD₀.le
  have hden_pos : 0 < D₀ * (1 + B * (k : ℝ) ^ ((1 / 2 - ρ) - 1 / 2)) := by
    have := Real.rpow_pos_of_pos hk_pos ((1 / 2 - ρ) - 1 / 2); positivity
  have hexp_ge : γ * (k : ℝ) ^ (1 - 2 * ρ) ≤
      (A * (k : ℝ) ^ (2 * (1 / 2 - ρ))) / (D₀ * (1 + B * (k : ℝ) ^ ((1 / 2 - ρ) - 1 / 2))) := by
    rw [show 2 * (1 / 2 - ρ) = 1 - 2 * ρ by ring]
    simpa [γ, mul_div_right_comm] using
      div_le_div_of_nonneg_left (by positivity : 0 ≤ A * (k : ℝ) ^ (1 - 2 * ρ)) hden_pos hden_le
  have hexp_le : Real.exp
      (-(A * (k : ℝ) ^ (2 * (1 / 2 - ρ))) / (D₀ * (1 + B * (k : ℝ) ^ ((1 / 2 - ρ) - 1 / 2)))) ≤
      Real.exp (-(γ * (k : ℝ) ^ (1 - 2 * ρ))) :=
    Real.exp_le_exp.mpr (by rw [neg_div, neg_le_neg_iff]; exact hexp_ge)
  have hsplit : Real.exp (-(γ * (k : ℝ) ^ (1 - 2 * ρ))) =
      Real.exp (-(γ / 2) * (k : ℝ) ^ (1 - 2 * ρ)) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  have hbound : 2 * (m k : ℝ) * Real.exp
      (-(A * (k : ℝ) ^ (2 * (1 / 2 - ρ))) / (D₀ * (1 + B * (k : ℝ) ^ ((1 / 2 - ρ) - 1 / 2)))) ≤
      Real.exp (-(γ / 2) * (k : ℝ) ^ (1 - 2 * ρ)) := by
    have h1 := calc
      2 * (m k : ℝ) * Real.exp
          (-(A * (k : ℝ) ^ (2 * (1 / 2 - ρ))) /
            (D₀ * (1 + B * (k : ℝ) ^ ((1 / 2 - ρ) - 1 / 2))))
        ≤ 2 * (c₂ * (k : ℝ) ^ ρ) * Real.exp (-(γ * (k : ℝ) ^ (1 - 2 * ρ))) := by
          nlinarith [Real.exp_pos (-(γ * (k : ℝ) ^ (1 - 2 * ρ))),
            mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ 2 * (m k : ℝ))]
      _ = (2 * c₂ * (k : ℝ) ^ ρ * Real.exp (-(γ / 2) * (k : ℝ) ^ (1 - 2 * ρ))) *
            Real.exp (-(γ / 2) * (k : ℝ) ^ (1 - 2 * ρ)) := by rw [hsplit]; ring
    have h2 := mul_le_mul_of_nonneg_right hkpref
      (Real.exp_pos (-(γ / 2) * (k : ℝ) ^ (1 - 2 * ρ))).le
    rw [one_mul] at h2; exact h1.trans h2
  have hxi_gt : Real.exp (-(γ / 2) * (k : ℝ) ^ (1 - 2 * ρ)) < ξ k := by
    have hrp_pos : 0 < (k : ℝ) ^ (1 - 2 * ρ) := Real.rpow_pos_of_pos hk_pos _
    have hmul := mul_lt_mul_of_pos_right hklog hrp_pos
    have hcancel : (1 / (k : ℝ) ^ (1 - 2 * ρ)) * Real.log (1 / ξ k) * (k : ℝ) ^ (1 - 2 * ρ) =
        -Real.log (ξ k) := by rw [one_div (ξ k), Real.log_inv]; field_simp [hrp_pos.ne']
    simpa [Real.exp_log hkξ0] using Real.exp_lt_exp.mpr (by linarith :
      -(γ / 2) * (k : ℝ) ^ (1 - 2 * ρ) < Real.log (ξ k))
  exact hbound.trans_lt hxi_gt

/-- Homogeneous local information-velocity achievability
`1 - ε ≤ infoVelocity false m (fun _ ↦ ε) ξ` across `0 ≤ ρ < 1 / 2` under `IsPolyMsgScaling m ρ`
and sub-exponential error criterion `(1 / k^{1 - 2ρ}) log(1 / ξ_k) → 0`. -/
theorem le_infoVelocity_local_hom_poly {m : ℕ → ℕ} {ρ ε : ℝ} {ξ : ℕ → ℝ}
    (hm : IsPolyMsgScaling m ρ) (hρ0 : 0 ≤ ρ) (hρ_half : ρ < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hξ0 : ∀ᶠ k : ℕ in atTop, 0 < ξ k)
    (hξ_tend : Tendsto ξ atTop (𝓝 0))
    (hξ_log : Tendsto (fun k : ℕ ↦ (1 / (k : ℝ) ^ (1 - 2 * ρ)) * Real.log (1 / ξ k))
      atTop (𝓝 0)) :
    1 - ε ≤ infoVelocity false m (fun _ ↦ ε) ξ := by
  have h1 : 0 < 1 - ε := sub_pos.mpr hε1
  have hξ_half : ∀ᶠ k : ℕ in atTop, ξ k ≤ 1 / 2 :=
    (hξ_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ hk ↦ hk.le
  obtain ⟨h1m, c₁, c₂, _, hc₂, hm_bd⟩ := isPolyMsgScaling_iff m ρ |>.mp hm
  refine le_infoVelocity_of_eventually_minDelay_le false
    (Filter.Eventually.of_forall h1m) (fun _ ↦ hε1) hξ0 hξ_half ?_
  intro u hu
  let u' : ℝ := max u ((1 - ε) / 2)
  have hu'_pos : 0 < u' := lt_of_lt_of_le (half_pos h1) (le_max_right _ _)
  have hu'_lt : u' < 1 - ε := max_lt hu (half_lt_self h1)
  have hinv_gap : 0 < 1 / u' - 1 / (1 - ε) :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hu'_pos hu'_lt)
  let δ_sep : ℝ := 1 / 2 - ρ
  let c : ℝ := ((1 / u' - 1 / (1 - ε)) / 2) / c₂
  have hc_pos : 0 < c := div_pos (half_pos hinv_gap) hc₂
  let τ : ℕ → ℕ := fun k ↦ homTau ε (sepLen c δ_sep k) k (m k - 1)
  have htail := eventually_two_mul_exp_div_lt_of_log_tendsto (m := m) (ρ := ρ) (c₂ := c₂)
    (A := (1 - ε) ^ 3 * c ^ 2 / 8) (D₀ := 1) (B := (1 / 2 : ℝ) * (1 - ε) * c)
    hρ0 hρ_half hc₂ (by positivity) zero_lt_one (by positivity)
    (hm_bd.mono fun _ h ↦ h.2) hξ0 hξ_log
  have hrem_tend : Tendsto (fun k : ℕ ↦ c₂ * (k : ℝ) ^ (ρ - 1)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (((tendsto_rpow_neg_atTop (by linarith : 0 < -(ρ - 1))).comp
        tendsto_natCast_atTop_atTop).congr fun k ↦ by simp)
  have hrem_ev : ∀ᶠ k : ℕ in atTop, c₂ * (k : ℝ) ^ (ρ - 1) ≤ (1 / u' - 1 / (1 - ε)) / 2 :=
    (hrem_tend.eventually (gt_mem_nhds (half_pos hinv_gap))).mono fun _ hk ↦ hk.le
  refine ⟨τ, ?_, ?_⟩
  · refine htail.mono fun k hktail hk ↦ ?_
    have herr := localErrorProb_bitSep_hom_le (m := m k) hk hε0 hε1 hc_pos
      (fun j ↦ homTau_mono ε (sepLen c δ_sep k) k (Nat.le_sub_one_of_lt j.2))
    simp only [one_mul] at hktail
    exact minDelay_false_le_of_lt hk
      (herr.trans_lt (by simpa only [δ_sep, ← mul_assoc] using hktail))
  · refine ((hm_bd.and hrem_ev).and (eventually_ge_atTop 1)).mono
      fun k ⟨⟨⟨_, hmk_ub⟩, hkrem⟩, hk1⟩ ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk1
    have hτ_pos : (0 : ℝ) < (τ k : ℝ) := by
      exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) (mul_lt_homTau hε0.le hε1 _ hk1 (m k - 1))
    have hτ_ub := homTau_le hε1 (sepLen c δ_sep k) k (m k - 1)
    have hm_sub_le : (((m k - 1 : ℕ) : ℝ) + 1 / 2) ≤ c₂ * (k : ℝ) ^ ρ := by
      have hcast : ((m k - 1 : ℕ) : ℝ) = (m k : ℝ) - 1 := by
        rw [Nat.cast_sub (h1m k), Nat.cast_one]
      linarith
    have hsep_ub : (sepLen c δ_sep k : ℝ) ≤ c * (k : ℝ) ^ (1 - ρ) + 1 := by
      have hlt := (sepLen_lt_add_one hc_pos.le δ_sep k).le
      rwa [show (1 / 2 : ℝ) + δ_sep = 1 - ρ by dsimp [δ_sep]; ring] at hlt
    have hprod_ub : (((m k - 1 : ℕ) : ℝ) + 1 / 2) * (sepLen c δ_sep k : ℝ) ≤
        c₂ * c * (k : ℝ) + c₂ * (k : ℝ) ^ ρ := by
      have hm1 := mul_le_mul hm_sub_le hsep_ub (Nat.cast_nonneg _) (by positivity)
      have hrp : (k : ℝ) ^ ρ * (k : ℝ) ^ (1 - ρ) = (k : ℝ) := by
        rw [← Real.rpow_add hk_pos, show ρ + (1 - ρ) = (1 : ℝ) by ring, Real.rpow_one]
      calc (((m k - 1 : ℕ) : ℝ) + 1 / 2) * (sepLen c δ_sep k : ℝ)
          ≤ (c₂ * (k : ℝ) ^ ρ) * (c * (k : ℝ) ^ (1 - ρ) + 1) := hm1
        _ = c₂ * c * ((k : ℝ) ^ ρ * (k : ℝ) ^ (1 - ρ)) + c₂ * (k : ℝ) ^ ρ := by ring
        _ = c₂ * c * (k : ℝ) + c₂ * (k : ℝ) ^ ρ := by rw [hrp]
    have hτ_div : (τ k : ℝ) / (k : ℝ) ≤ 1 / u' := by
      have hc₂c : c₂ * c = (1 / u' - 1 / (1 - ε)) / 2 := by
        dsimp [c]; exact mul_div_cancel₀ _ hc₂.ne'
      have hrp_div : (c₂ * (k : ℝ) ^ ρ) / (k : ℝ) = c₂ * (k : ℝ) ^ (ρ - 1) := by
        have hrp : (k : ℝ) ^ ρ = (k : ℝ) ^ (ρ - 1) * (k : ℝ) := by
          rw [← Real.rpow_add_one hk_pos.ne']; ring_nf
        rw [hrp]; field_simp [hk_pos.ne']
      have hdiv := div_le_div_of_nonneg_right
        (by dsimp [τ]; linarith : (τ k : ℝ) ≤
          (k : ℝ) / (1 - ε) + c₂ * c * (k : ℝ) + c₂ * (k : ℝ) ^ ρ) hk_pos.le
      have hsplit : ((k : ℝ) / (1 - ε) + c₂ * c * (k : ℝ) + c₂ * (k : ℝ) ^ ρ) / (k : ℝ) =
          1 / (1 - ε) + c₂ * c + (c₂ * (k : ℝ) ^ ρ) / (k : ℝ) := by
        field_simp [hk_pos.ne', h1.ne']
      rw [hsplit, hrp_div, hc₂c] at hdiv; linarith
    have hu'_div : u' ≤ (k : ℝ) / (τ k : ℝ) := by
      rw [div_le_div_iff₀ hk_pos hu'_pos, one_mul] at hτ_div
      rwa [le_div_iff₀ hτ_pos, mul_comm]
    exact (le_max_left _ _).trans hu'_div

/-- Homogeneous local information-velocity achievability
`1 - ε ≤ infoVelocity false (fun _ ↦ m₀) (fun _ ↦ ε) ξ` in the constant message-size regime
`1 ≤ m₀` under sub-exponential error criterion `(1 / k) log(1 / ξ_k) → 0`. -/
theorem le_infoVelocity_local_hom_const {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {ε : ℝ} {ξ : ℕ → ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hξ0 : ∀ᶠ k : ℕ in atTop, 0 < ξ k)
    (hξ_tend : Tendsto ξ atTop (𝓝 0))
    (hξ_log : Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * Real.log (1 / ξ k)) atTop (𝓝 0)) :
    1 - ε ≤ infoVelocity false (fun _ ↦ m₀) (fun _ ↦ ε) ξ := by
  have hm_poly : IsPolyMsgScaling (fun _ ↦ m₀) 0 := by
    rw [isPolyMsgScaling_iff]
    refine ⟨fun _ ↦ hm₀, 1, (m₀ : ℝ), zero_lt_one, by exact_mod_cast hm₀,
      Filter.Eventually.of_forall fun k ↦ ?_⟩
    simp only [Real.rpow_zero, mul_one]
    exact ⟨by exact_mod_cast hm₀, le_rfl⟩
  refine le_infoVelocity_local_hom_poly hm_poly le_rfl (by norm_num) hε0 hε1 hξ0 hξ_tend ?_
  refine hξ_log.congr' ((eventually_ge_atTop 1).mono fun k _ ↦ ?_)
  simp only [mul_zero, sub_zero, Real.rpow_one]

/-! ### Counterexample to Literal Non-Collision Index Range -/

/-- Whenever `2 ≤ m`, `0 < k`, `0 < L`, `1 ≤ t`, and `1 < τ 0`, the literal non-collision event
`⋂ j, literalEventA m k t L τ j` requires link `0` not to erase at time `0`, hence has probability
at most `1 - ε 0`. -/
theorem literalEventA_iInter_prob_le_one_sub {m k t L : ℕ} (hm : 2 ≤ m) (hk : 0 < k)
    (hL : 0 < L) (ht : 1 ≤ t) (τ : Fin m → ℕ)
    (hτ0 : 1 < τ ⟨0, by omega⟩) {ε : ℕ → ℝ} (hε0 : 0 ≤ ε 0 ∧ ε 0 ≤ 1) (pVirt : ℝ) :
    (coupledLinkMeasure k t ε pVirt).real
      (⋂ j : Fin m, literalEventA m k t L τ j) ≤ 1 - ε 0 := by
  let j₀ : Fin m := ⟨0, by omega⟩
  have hsub : (⋂ j : Fin m, literalEventA m k t L τ j) ⊆
      {ω : CoupledLinkSpace k t | ω.1 ∈ {s : Fin k × Fin t → Bool |
        s (⟨0, hk⟩, ⟨0, ht⟩) = true}} := by
    intro ω hω
    have hj₀ : ω ∈ literalEventA m k t L τ j₀ := Set.mem_iInter.mp hω j₀
    rw [mem_literalEventA_iff] at hj₀
    have hlt_wf := (hj₀.1 (by dsimp [j₀]; omega)).1 1 (by dsimp [j₀]; omega) hτ0
    have hwf1 : coupledWaveFront k t L ω (j₀.1 + 1) 1 = 0 :=
      coupledWaveFront_eq_zero_of_le k t L ω 1 1 (by omega)
    have hwf0 := coupledWaveFront_succ_of_ge k t L ω 0 0 (by omega) ht
    rw [coupledWaveFront_zero] at hwf0
    simp only [hk, ↓reduceDIte, zero_add] at hwf0
    dsimp [j₀] at hlt_wf
    rw [hwf1, hwf0] at hlt_wf
    cases h : ω.1 (⟨0, hk⟩, ⟨0, ht⟩)
    · simp [h] at hlt_wf
    · exact h
  refine (measureReal_mono hsub).trans_eq ?_
  rw [coupledLinkMeasure_fst_event, ← tandemMeasure_snd_event 0 k t ε]
  exact tandemMeasure_link_true 0 k t ε ⟨0, hk⟩ ⟨0, ht⟩ hε0

/-- On valid homogeneous parameters (`ε = 1 / 2`, `m = 2`, `c = 1`, `δ_sep = 1 / 4`), the literal
non-collision lower bound using `literalEventA` fails for all sufficiently large `k`. -/
theorem eventually_not_literal_prop_colli :
    ∀ᶠ k : ℕ in atTop,
      let ε : ℝ := 1 / 2
      let m : ℕ := 2
      let c : ℝ := 1
      let δ_sep : ℝ := 1 / 4
      let L : ℕ := sepLen c δ_sep k
      let τ : Fin m → ℕ := fun r ↦ homTau ε L k r.1
      let t : ℕ := homTau ε L k 1
      0 < k ∧ AssumptionErasureProb (fun _ ↦ ε) 2 ∧ 0 < c ∧ 0 < δ_sep ∧
        (∀ j : Fin m, τ j ≤ t) ∧
        ¬ (1 - 2 * (m : ℝ) * Real.exp
              (-(((1 - ε) ^ 3 * c ^ 2 / 8) * (k : ℝ) ^ (2 * δ_sep)) /
                (1 + (1 / 2 : ℝ) * (1 - ε) * c * (k : ℝ) ^ (δ_sep - 1 / 2))) ≤
            (coupledLinkMeasure k t (fun _ ↦ ε) (1 - ε)).real
              (⋂ j : Fin m, literalEventA m k t L τ j)) := by
  have hassump : AssumptionErasureProb (fun _ ↦ (1 / 2 : ℝ)) 2 := by
    have h := assumptionErasureProb_const (ε := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    norm_num at h; exact h
  have hpref := eventually_poly_mul_exp_neg_rpow_le_one
    (C := (16 : ℝ)) (ρ := 0) (α := (1 / 80 : ℝ)) (β := (1 / 2 : ℝ))
    (by norm_num) le_rfl (by norm_num) (by norm_num)
  refine (hpref.and (eventually_ge_atTop 2)).mono fun k ⟨hk_pref, hk2⟩ ↦ ?_
  dsimp only
  have hk_pos : 0 < k := by omega
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hk_exp :
      2 * (2 : ℝ) * Real.exp
        (-(((1 - (1 / 2 : ℝ)) ^ 3 * (1 : ℝ) ^ 2 / 8) * (k : ℝ) ^ (2 * (1 / 4 : ℝ))) /
          (1 + (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * 1 * (k : ℝ) ^ ((1 / 4 : ℝ) - 1 / 2))) ≤
        1 / 4 := by
    have hrp_le : (k : ℝ) ^ ((1 / 4 : ℝ) - 1 / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hk_ge1 (by norm_num)
    have hden_le :
        1 + (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * 1 * (k : ℝ) ^ ((1 / 4 : ℝ) - 1 / 2) ≤ 5 / 4 := by
      linarith
    have hden_pos :
        0 < 1 + (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * 1 * (k : ℝ) ^ ((1 / 4 : ℝ) - 1 / 2) := by
      have := Real.rpow_pos_of_pos hk_rpos ((1 / 4 : ℝ) - 1 / 2); positivity
    rw [show (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num,
      show ((1 - (1 / 2 : ℝ)) ^ 3 * (1 : ℝ) ^ 2 / 8) = 1 / 64 by norm_num]
    have hdiv : (1 / 80 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) ≤
        ((1 / 64 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ)) /
          (1 + (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * 1 * (k : ℝ) ^ ((1 / 4 : ℝ) - 1 / 2)) := by
      have h := div_le_div_of_nonneg_left
        (by positivity : 0 ≤ (1 / 64 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ)) hden_pos hden_le
      rwa [show ((1 / 64 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ)) / (5 / 4 : ℝ) =
        (1 / 80 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) by ring] at h
    have hexp : Real.exp
        (-((1 / 64 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ)) /
          (1 + (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * 1 * (k : ℝ) ^ ((1 / 4 : ℝ) - 1 / 2))) ≤
        Real.exp (-(1 / 80 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ)) :=
      Real.exp_le_exp.mpr (by rw [neg_div, neg_mul, neg_le_neg_iff]; exact hdiv)
    simp only [Real.rpow_zero, mul_one] at hk_pref
    have hmul4 : 4 * Real.exp
        (-((1 / 64 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ)) /
          (1 + (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * 1 * (k : ℝ) ^ ((1 / 4 : ℝ) - 1 / 2))) ≤
        4 * Real.exp (-(1 / 80 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hexp (by norm_num)
    have hle14 : 4 * Real.exp (-(1 / 80 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ)) ≤ 1 / 4 := by
      have hd := div_le_div_of_nonneg_right hk_pref (by norm_num : (0 : ℝ) ≤ 4)
      rwa [show 16 * Real.exp (-(1 / 80 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ)) / 4 =
        4 * Real.exp (-(1 / 80 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ)) by ring] at hd
    calc 2 * (2 : ℝ) * Real.exp
          (-((1 / 64 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ)) /
            (1 + (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * 1 * (k : ℝ) ^ ((1 / 4 : ℝ) - 1 / 2)))
        = 4 * Real.exp
            (-((1 / 64 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ)) /
              (1 + (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * 1 * (k : ℝ) ^ ((1 / 4 : ℝ) - 1 / 2))) := by
          ring
      _ ≤ 4 * Real.exp (-(1 / 80 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ)) := hmul4
      _ ≤ 1 / 4 := hle14
  have hL_pos : 0 < sepLen 1 (1 / 4) k := sepLen_pos zero_lt_one (1 / 4) (by omega)
  have hτ0_gt1 : 1 < homTau (1 / 2) (sepLen 1 (1 / 4) k) k 0 := by
    rw [homTau_def]
    refine Nat.lt_of_lt_of_le (by norm_num : 1 < 4) (Nat.le_floor ?_)
    have hkc : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hLc : 0 ≤ (sepLen 1 (1 / 4) k : ℝ) := Nat.cast_nonneg _
    rw [Nat.cast_zero, zero_add]
    have h12 : (k : ℝ) / (1 - (1 / 2 : ℝ)) = 2 * (k : ℝ) := by ring
    nlinarith
  have hτ_le : ∀ j : Fin 2,
      homTau (1 / 2) (sepLen 1 (1 / 4) k) k j.1 ≤ homTau (1 / 2) (sepLen 1 (1 / 4) k) k 1 :=
    fun j ↦ homTau_mono (1 / 2) (sepLen 1 (1 / 4) k) k (by omega)
  have ht_ge1 : 1 ≤ homTau (1 / 2) (sepLen 1 (1 / 4) k) k 1 :=
    le_trans (by omega : 1 ≤ homTau (1 / 2) (sepLen 1 (1 / 4) k) k 0)
      (homTau_mono (1 / 2) (sepLen 1 (1 / 4) k) k (Nat.zero_le 1))
  refine ⟨hk_pos, hassump, zero_lt_one, by norm_num, hτ_le, ?_⟩
  have hprob_ub := literalEventA_iInter_prob_le_one_sub (m := 2) le_rfl hk_pos hL_pos ht_ge1
    (fun r ↦ homTau (1 / 2) (sepLen 1 (1 / 4) k) k r.1) hτ0_gt1
    (ε := fun _ ↦ (1 / 2 : ℝ)) (by norm_num) (1 - (1 / 2 : ℝ))
  intro hcontra; linarith

/-- Concrete existence of valid homogeneous tandem parameters refuting the literal non-collision
lower bound with `literalEventA`. -/
theorem not_literal_prop_colli :
    ∃ (m k t : ℕ) (ε c δ_sep : ℝ),
      0 < k ∧ 2 ≤ m ∧ AssumptionErasureProb (fun _ ↦ ε) (1 / (1 - ε)) ∧
      0 < c ∧ 0 < δ_sep ∧
      (∀ j : Fin m, homTau ε (sepLen c δ_sep k) k j.1 ≤ t) ∧
      ¬ (1 - 2 * (m : ℝ) * Real.exp
            (-(((1 - ε) ^ 3 * c ^ 2 / 8) * (k : ℝ) ^ (2 * δ_sep)) /
              (1 + (1 / 2 : ℝ) * (1 - ε) * c * (k : ℝ) ^ (δ_sep - 1 / 2))) ≤
          (coupledLinkMeasure k t (fun _ ↦ ε) (1 - ε)).real
            (⋂ j : Fin m, literalEventA m k t (sepLen c δ_sep k)
              (fun r ↦ homTau ε (sepLen c δ_sep k) k r.1) j)) := by
  obtain ⟨k, hk_pos, hassump, hc, hδ, hτ, hnot⟩ := eventually_not_literal_prop_colli.exists
  refine ⟨2, k, homTau (1 / 2) (sepLen 1 (1 / 4) k) k 1, 1 / 2, 1, 1 / 4,
    hk_pos, le_rfl, ?_, hc, hδ, hτ, hnot⟩
  convert hassump using 1; norm_num
end Papers.arxiv_2604_13588
