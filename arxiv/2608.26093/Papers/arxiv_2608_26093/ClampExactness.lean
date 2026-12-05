module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Khan, Akram Bin Sediq, Sara Azadegi
   Naeini, Raviraj S. Adve, "Agentic Autoresearch for Cell-Edge Power Control: Radically
   Redefining the Researcher's Role", arXiv:2608.26093 (v1), https://arxiv.org/abs/2608.26093.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26093.Balancing

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# $K_q$-Clipped Anchor, Cut Clamp, and Minimum-Percentile Exactness Guarantee

Formalizes the $K_q$-clipped anchor profile (`\eqref{eq:wclip}`), the cut-clamp operator
`w = min(f, f^↑_{K_q})`, and Proposition 2 from Section IV of Khan, Bin Sediq, Azadegi Naeini,
and Adve (`arXiv:2608.26093v1`),
together with a concrete non-degenerate 2-cell, 2-user-per-cell verification witness.

## Main declarations

- `fullPowerSinr`, `fullPowerThreshold`, `clippedAnchorWeight`, `clippedAnchorPower`: full-power
  SINR vector `γ_fp = γ(P_max · 1)`, `K_q`-th smallest threshold `thr_fp`, clipped anchor weights
  `w_clip[k,b] = min(γ_fp[k,b] / thr_fp, 1)` (`\eqref{eq:wclip}`), and anchor allocation `p_clip`.
- `clippedAnchorWeight_one_eq_one`, `clippedAnchorPower_one_eq_maxMinOptimalPower`: proof that at
  `K_q = 1`, `w_clip ≡ 1` and `p_clip = p^*(H)`.
- `cutClamp`, `cutClamp_one_eq_const`: the cut-clamp operator `w_{k,b} = min(f_{k,b}, f^↑_{K_q})`
  and its reduction to the constant profile `f^↑_1 · 1` at `K_q = 1`.
- `amortizedPowerControl`, `amortizedPowerControlSteps`: the fixed-point and finite-pass amortized
  power-control policies `p_θ(H, K_q)`.
- `amortizedPowerControl_one_eq_maxMinOptimalPower`, `amortizedPowerControlSteps_one_eq`:
  Proposition 2, proving that at `K_q = 1` the output allocation satisfies
  `p_θ(H, 1) = p^*(H)` (and maximizes the `K_q = 1` SLqP rate) for every parameter value `θ`.
- `sampleNetworkFin2`, `sampleNetworkFin2_nondegenerate_witness`: concrete `2 × 2` multi-cell
  network witness demonstrating joint satisfiability, `K_q = 1` cut-clamp exactness, and strict
  separation from the unclamped policy.

## Source correspondence

From `workshop_autoresearch.tex`:
- : `fullPowerSinr`, `fullPowerThreshold`, `clippedAnchorWeight`,
  `clippedAnchorPower`, `clippedAnchorPower_one_eq_maxMinOptimalPower`.
- : `cutClamp`, `amortizedPowerControl`,
  `amortizedPowerControl_one_eq_maxMinOptimalPower`, `amortizedPowerControlSteps_one_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_26093

/-! ### Full-Power SINR Probe and $K_q$-Clipped Anchor (`\eqref{eq:wclip}`) -/

section ClippedAnchorBasic

variable {K B : ℕ} (net : DownlinkNetwork K B)

/-- Full-power SINR vector `γ_fp = γ(P_max · 1)` evaluated when all users transmit at `P_max`. -/
noncomputable def fullPowerSinr : Fin K × Fin B → ℝ :=
  sinr net (fun _ ↦ net.pMax)

/-- Every entry of `fullPowerSinr net` is strictly positive. -/
theorem fullPowerSinr_pos (u : Fin K × Fin B) : 0 < fullPowerSinr net u :=
  sinr_pos net (fun _ ↦ net.pMax_pos) u

/-- Helper index `kq - 1` inside `Fin (Fintype.card (Fin K × Fin B))` for `1 ≤ kq ≤ K * B`. -/
def percentileRankIndex (kq : ℕ) (hkq1 : 1 ≤ kq) (hkqKB : kq ≤ K * B) :
    Fin (Fintype.card (Fin K × Fin B)) :=
  ⟨kq - 1, by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega⟩

/-- The `K_q`-th smallest full-power SINR threshold `thr_fp = (γ_fp)^↑_{K_q}`. -/
noncomputable def fullPowerThreshold (kq : ℕ) (hkq1 : 1 ≤ kq) (hkqKB : kq ≤ K * B) : ℝ :=
  Fintype.orderStatistic (percentileRankIndex kq hkq1 hkqKB) (fullPowerSinr net)

/-- `fullPowerThreshold net kq` is strictly positive because every order statistic is attained by
some user's strictly positive full-power SINR. -/
theorem fullPowerThreshold_pos (kq : ℕ) (hkq1 : 1 ≤ kq) (hkqKB : kq ≤ K * B) :
    0 < fullPowerThreshold net kq hkq1 hkqKB := by
  obtain ⟨u, hu⟩ :=
    Fintype.exists_eq_orderStatistic (percentileRankIndex kq hkq1 hkqKB) (fullPowerSinr net)
  rw [fullPowerThreshold, ← hu]
  exact fullPowerSinr_pos net u

/-- The $K_q$-clipped anchor SINR profile
`w_clip[k,b] = min(γ_fp[k,b] / thr_fp, 1)` (`\eqref{eq:wclip}`). -/
noncomputable def clippedAnchorWeight (kq : ℕ) (hkq1 : 1 ≤ kq) (hkqKB : kq ≤ K * B)
    (u : Fin K × Fin B) : ℝ :=
  min (fullPowerSinr net u / fullPowerThreshold net kq hkq1 hkqKB) 1

/-- Definitional unfolding of `clippedAnchorWeight`. -/
theorem clippedAnchorWeight_def (kq : ℕ) (hkq1 : 1 ≤ kq) (hkqKB : kq ≤ K * B)
    (u : Fin K × Fin B) :
    clippedAnchorWeight net kq hkq1 hkqKB u =
      min (fullPowerSinr net u / fullPowerThreshold net kq hkq1 hkqKB) 1 :=
  rfl

/-- Every entry of `clippedAnchorWeight` is strictly positive. -/
theorem isPosWeight_clippedAnchorWeight (kq : ℕ) (hkq1 : 1 ≤ kq) (hkqKB : kq ≤ K * B) :
    IsPosWeight (clippedAnchorWeight net kq hkq1 hkqKB) := by
  intro u
  rw [clippedAnchorWeight_def]
  exact lt_min (div_pos (fullPowerSinr_pos net u) (fullPowerThreshold_pos net kq hkq1 hkqKB))
    zero_lt_one

/-- Every entry of `clippedAnchorWeight` is bounded above by `1`. -/
theorem clippedAnchorWeight_le_one (kq : ℕ) (hkq1 : 1 ≤ kq) (hkqKB : kq ≤ K * B)
    (u : Fin K × Fin B) :
    clippedAnchorWeight net kq hkq1 hkqKB u ≤ 1 :=
  min_le_right _ _

end ClippedAnchorBasic

section ClippedAnchorBalancing

variable {K B : ℕ} [NeZero K] [NeZero B] (net : DownlinkNetwork K B)

/-- The $K_q$-clipped anchor allocation `p_clip` obtained as the unique fixed point of the
balancing recursion driven by `w_clip`. -/
noncomputable def clippedAnchorPower (kq : ℕ) (hkq1 : 1 ≤ kq) (hkqKB : kq ≤ K * B) :
    Fin K × Fin B → ℝ :=
  balancingFixedPoint net (clippedAnchorWeight net kq hkq1 hkqKB)

/-- At `K_q = 1`, `thr_fp = min_{k,b} γ_fp[k,b]`, so `w_clip ≡ 1`. -/
theorem clippedAnchorWeight_one_eq_one (hKB : 1 ≤ K * B) :
    clippedAnchorWeight net 1 le_rfl hKB = fun _ ↦ 1 := by
  ext u
  rw [clippedAnchorWeight_def]
  have hthr :
      fullPowerThreshold net 1 le_rfl hKB =
        Finset.univ.inf' Finset.univ_nonempty (fullPowerSinr net) := by
    have hidx : percentileRankIndex (K := K) (B := B) 1 le_rfl hKB = 0 := by
      ext
      rfl
    rw [fullPowerThreshold, hidx]
    exact Fintype.orderStatistic_zero (fullPowerSinr net)
  have hle : fullPowerThreshold net 1 le_rfl hKB ≤ fullPowerSinr net u := by
    rw [hthr]
    exact Finset.inf'_le (fullPowerSinr net) (Finset.mem_univ u)
  have hge_one : 1 ≤ fullPowerSinr net u / fullPowerThreshold net 1 le_rfl hKB :=
    (one_le_div (fullPowerThreshold_pos net 1 le_rfl hKB)).mpr hle
  exact min_eq_right hge_one

/-- At `K_q = 1`, the clipped anchor power allocation reduces identically to the max-min optimal
allocation `p^*(H)`. -/
theorem clippedAnchorPower_one_eq_maxMinOptimalPower (hKB : 1 ≤ K * B) :
    clippedAnchorPower net 1 le_rfl hKB = maxMinOptimalPower net := by
  rw [clippedAnchorPower, clippedAnchorWeight_one_eq_one, maxMinOptimalPower_def]

end ClippedAnchorBalancing

/-! ### Cut-Clamp Operator and Minimum-Percentile Exactness Guarantee (Proposition 2) -/

section CutClampBasic

variable {K B : ℕ}

/-- The cut-clamp operator `w_{k,b} = min(f_{k,b}, f^↑_{K_q})` pinning every above-threshold entry
of the emitted profile `f` to the `K_q`-th smallest entry `f^↑_{K_q}`. -/
noncomputable def cutClamp (kq : ℕ) (hkq1 : 1 ≤ kq) (hkqKB : kq ≤ K * B)
    (f : Fin K × Fin B → ℝ) (u : Fin K × Fin B) : ℝ :=
  min (f u) (Fintype.orderStatistic (percentileRankIndex kq hkq1 hkqKB) f)

/-- Definitional unfolding of `cutClamp`. -/
theorem cutClamp_def (kq : ℕ) (hkq1 : 1 ≤ kq) (hkqKB : kq ≤ K * B)
    (f : Fin K × Fin B → ℝ) (u : Fin K × Fin B) :
    cutClamp kq hkq1 hkqKB f u =
      min (f u) (Fintype.orderStatistic (percentileRankIndex kq hkq1 hkqKB) f) :=
  rfl

/-- Cut-clamping preserves strict positivity of a target SINR profile `f > 0`. -/
theorem isPosWeight_cutClamp (kq : ℕ) (hkq1 : 1 ≤ kq) (hkqKB : kq ≤ K * B)
    {f : Fin K × Fin B → ℝ} (hf : IsPosWeight f) :
    IsPosWeight (cutClamp kq hkq1 hkqKB f) := by
  intro u
  obtain ⟨v, hv⟩ := Fintype.exists_eq_orderStatistic (percentileRankIndex kq hkq1 hkqKB) f
  rw [cutClamp_def, ← hv]
  exact lt_min (hf u) (hf v)

end CutClampBasic

section CutClampExactness

variable {K B : ℕ} [NeZero K] [NeZero B] (net : DownlinkNetwork K B)

/-- At `K_q = 1`, `cutClamp` collapses every profile `f` to the uniform profile `f^↑_1 · 1`. -/
theorem cutClamp_one_eq_const (hKB : 1 ≤ K * B) (f : Fin K × Fin B → ℝ) :
    cutClamp 1 le_rfl hKB f = fun _ ↦ Fintype.orderStatistic 0 f := by
  ext u
  have hidx : percentileRankIndex (K := K) (B := B) 1 le_rfl hKB = 0 := by
    ext
    rfl
  rw [cutClamp_def, hidx, Fintype.orderStatistic_zero]
  exact min_eq_right (Finset.inf'_le f (Finset.mem_univ u))

/-- The amortized power-control policy `p_θ(H, K_q)` obtained by passing the emitted profile
`f_θ(H, K_q)` through `cutClamp` and solving the balancing recursion. -/
noncomputable def amortizedPowerControl {Θ : Type*}
    (emitProfile : Θ → DownlinkNetwork K B → ℕ → (Fin K × Fin B → ℝ))
    (θ : Θ) (kq : ℕ) (hkq1 : 1 ≤ kq) (hkqKB : kq ≤ K * B) :
    Fin K × Fin B → ℝ :=
  balancingFixedPoint net (cutClamp kq hkq1 hkqKB (emitProfile θ net kq))

/-- Finite-step (`numSteps` passes) implementation of the amortized power-control policy
starting from a prescribed initial power vector `initPower net kq`. -/
noncomputable def amortizedPowerControlSteps (numSteps : ℕ)
    (initPower : DownlinkNetwork K B → ℕ → (Fin K × Fin B → ℝ))
    {Θ : Type*} (emitProfile : Θ → DownlinkNetwork K B → ℕ → (Fin K × Fin B → ℝ))
    (θ : Θ) (kq : ℕ) (hkq1 : 1 ≤ kq) (hkqKB : kq ≤ K * B) :
    Fin K × Fin B → ℝ :=
  (balancingStep net (cutClamp kq hkq1 hkqKB (emitProfile θ net kq)))^[numSteps]
    (initPower net kq)

/-- **Proposition 2.** For `K_q = 1`, the output of the cut-clamped model
satisfies `p_θ(H, 1) = p^*(H)` for every value of the trained parameters `θ` (whose emitted profile
`emitProfile θ net 1` is strictly positive), and therefore achieves the exact global max-min-rate
and `K_q = 1` SLqP optimum over all feasible allocations. -/
theorem amortizedPowerControl_one_eq_maxMinOptimalPower (hKB : 1 ≤ K * B)
    {Θ : Type*} (emitProfile : Θ → DownlinkNetwork K B → ℕ → (Fin K × Fin B → ℝ))
    (θ : Θ) (hf : IsPosWeight (emitProfile θ net 1)) :
    amortizedPowerControl net emitProfile θ 1 le_rfl hKB = maxMinOptimalPower net ∧
    ∀ p : Fin K × Fin B → ℝ, IsFeasiblePower net p →
      slqpUtility 1 (userRate net p) ≤
        slqpUtility 1 (userRate net (amortizedPowerControl net emitProfile θ 1 le_rfl hKB)) := by
  have hc_pos : 0 < Fintype.orderStatistic 0 (emitProfile θ net 1) := by
    obtain ⟨u, hu⟩ := Fintype.exists_eq_orderStatistic 0 (emitProfile θ net 1)
    rw [← hu]
    exact hf u
  have hclamped :
      cutClamp 1 le_rfl hKB (emitProfile θ net 1) =
        Fintype.orderStatistic 0 (emitProfile θ net 1) • fun _ : Fin K × Fin B ↦ (1 : ℝ) := by
    rw [cutClamp_one_eq_const]
    ext u
    simp [Pi.smul_apply, smul_eq_mul]
  have hout :
      amortizedPowerControl net emitProfile θ 1 le_rfl hKB = maxMinOptimalPower net := by
    rw [amortizedPowerControl, hclamped, maxMinOptimalPower_def]
    exact balancingFixedPoint_smul_weight net hc_pos (fun _ ↦ zero_lt_one)
  refine ⟨hout, fun p hp ↦ ?_⟩
  rw [hout]
  exact (maxMinOptimalPower_optimal net hp).2.2

/-- Finite-iteration invariance at `K_q = 1`: for any iteration budget `numSteps` (such as the
40 passes used in the paper) and any parameter-independent initialization `initPower`, the finite
pass output `amortizedPowerControlSteps` at `K_q = 1` is independent of `θ` and agrees with the
uniform-weight balancing iterates `(balancingStep net 1)^[numSteps] (initPower net 1)`. -/
theorem amortizedPowerControlSteps_one_eq (numSteps : ℕ)
    (initPower : DownlinkNetwork K B → ℕ → (Fin K × Fin B → ℝ))
    {Θ : Type*} (emitProfile : Θ → DownlinkNetwork K B → ℕ → (Fin K × Fin B → ℝ))
    (θ : Θ) (hKB : 1 ≤ K * B) (hf : IsPosWeight (emitProfile θ net 1)) :
    amortizedPowerControlSteps net numSteps initPower emitProfile θ 1 le_rfl hKB =
      (balancingStep net (fun _ ↦ 1))^[numSteps] (initPower net 1) := by
  have hc_pos : 0 < Fintype.orderStatistic 0 (emitProfile θ net 1) := by
    obtain ⟨u, hu⟩ := Fintype.exists_eq_orderStatistic 0 (emitProfile θ net 1)
    rw [← hu]
    exact hf u
  have hstep :
      balancingStep net (cutClamp 1 le_rfl hKB (emitProfile θ net 1)) =
        balancingStep net (fun _ ↦ 1) := by
    ext p u
    have hclamped :
        cutClamp 1 le_rfl hKB (emitProfile θ net 1) =
          Fintype.orderStatistic 0 (emitProfile θ net 1) • fun _ : Fin K × Fin B ↦ (1 : ℝ) := by
      rw [cutClamp_one_eq_const]
      ext v
      simp [Pi.smul_apply, smul_eq_mul]
    rw [hclamped, balancingStep_smul_weight net hc_pos]
  rw [amortizedPowerControlSteps, hstep]

end CutClampExactness

/-! ### Concrete Non-Degenerate `2 × 2` Network Witness -/

section NonDegenerateWitness

/-- A concrete asymmetric 2-cell, 2-user-per-cell downlink interference network (`K = 2, B = 2`)
with heterogeneous direct channel gains, cross-cell interference `1/4`, noise `1/2`, and peak
power `1`. -/
noncomputable def sampleNetworkFin2 : DownlinkNetwork 2 2 where
  gain k b b' :=
    if b = b' then
      match k, b with
      | 0, 0 => 2
      | 1, 0 => 1
      | 0, 1 => 3
      | 1, 1 => 3 / 2
    else
      1 / 4
  noise := 1 / 2
  pMax := 1
  gain_nonneg k b b' := by
    split_ifs
    · fin_cases k <;> fin_cases b <;> norm_num
    · norm_num
  own_gain_pos k b := by
    simp only [↓reduceIte]
    fin_cases k <;> fin_cases b <;> norm_num
  noise_pos := by norm_num
  pMax_pos := by norm_num

/-- **Joint intended-domain non-vacuity and cut-clamp sharpness witness.** On `sampleNetworkFin2`
(`K = 2, B = 2`) at percentile `q = 1/4` (`K_q = 1`), the max-min optimal allocation `p^*(H)` is
strictly positive with peak power `1`, `w_clip ≡ 1`, and for a non-uniform emitted profile
`f_θ = (3, 7, 2, 5)`, the cut-clamped policy recovers `p^*(H)` exactly whereas the unclamped
balancing fixed point differs strictly from `p^*(H)`. -/
theorem sampleNetworkFin2_nondegenerate_witness :
    let net := sampleNetworkFin2
    let fθ : Fin 2 × Fin 2 → ℝ := fun u ↦
      match u with
      | (0, 0) => 3
      | (1, 0) => 7
      | (0, 1) => 2
      | (1, 1) => 5
    percentileCount 2 2 (1 / 4) = 1 ∧
    IsPosPower (maxMinOptimalPower net) ∧
    peakPower (maxMinOptimalPower net) = 1 ∧
    clippedAnchorWeight net 1 le_rfl (by decide) = (fun _ ↦ 1) ∧
    amortizedPowerControl net (fun _ _ _ ↦ fθ) () 1 le_rfl (by decide) =
      maxMinOptimalPower net ∧
    balancingFixedPoint net fθ ≠ maxMinOptimalPower net := by
  intro net fθ
  have hkq : percentileCount 2 2 (1 / 4) = 1 := by
    rw [percentileCount_def]
    norm_num
  have hfθ_pos : IsPosWeight fθ := by
    intro u
    rcases u with ⟨k, b⟩
    fin_cases k <;> fin_cases b <;> norm_num [fθ]
  have hclamp_exact :
      amortizedPowerControl net (fun _ _ _ ↦ fθ) () 1 le_rfl (by decide) =
        maxMinOptimalPower net :=
    (amortizedPowerControl_one_eq_maxMinOptimalPower net (by decide)
      (fun _ _ _ ↦ fθ) () hfθ_pos).1
  have hne : balancingFixedPoint net fθ ≠ maxMinOptimalPower net := by
    intro heq
    obtain ⟨cStar, hcStar, hsinr_star⟩ := exists_equal_sinr_maxMinOptimalPower net
    have hfix_f : balancingStep net fθ (balancingFixedPoint net fθ) = balancingFixedPoint net fθ :=
      balancingStep_balancingFixedPoint net hfθ_pos
    obtain ⟨⟨cF, hcF, hsinr_f⟩, -⟩ :=
      (balancingStep_fixedPoint_iff net hfθ_pos
        (isPosPower_balancingFixedPoint net hfθ_pos).nonneg).mp hfix_f
    rw [heq] at hsinr_f
    have h00 : sinr net (maxMinOptimalPower net) (0, 0) = cF * fθ (0, 0) := by
      simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hsinr_f (0, 0)
    have h10 : sinr net (maxMinOptimalPower net) (1, 0) = cF * fθ (1, 0) := by
      simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hsinr_f (1, 0)
    rw [hsinr_star (0, 0)] at h00
    rw [hsinr_star (1, 0)] at h10
    dsimp [fθ] at h00 h10
    nlinarith
  exact ⟨hkq, isPosPower_maxMinOptimalPower net, peakPower_maxMinOptimalPower net,
    clippedAnchorWeight_one_eq_one net (by decide), hclamp_exact, hne⟩

end NonDegenerateWitness

end Papers.arxiv_2608_26093
