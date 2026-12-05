module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Chun Hei Michael Shiu,
"Counterexample to a Proposed Capacity Characterization of the Relay Channel",
arXiv:2609.18727 (v1), https://arxiv.org/abs/2609.18727v1.
Original paper copyright (c) 2026 Chun Hei Michael Shiu, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2609_18727/README.md.
-/

public import Papers.arxiv_2609_18727.RelayChannel

import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# The Binary Counterexample Relay Channel $\mathcal R$ and Capacity Lower Bound

Formalization of Sections 3.1 (`\label{sec: counterexample channel}`, lines 215–278) and 3.2
(`\label{sec: lower bound}`, lines 279–298) of Chun Hei Michael Shiu, *"Counterexample to a
Proposed Capacity Characterization of the Relay Channel"* (`arXiv:2609.18727v1`).

The counterexample discrete memoryless relay channel $\mathcal R$ (`counterexampleRelayChannel`)
has source input alphabet $\mathcal X_s = \mathrm{Bool} \times \mathrm{Bool}$ with input
$X_s = (A, B)$, relay input alphabet $\mathcal X_r = \mathrm{Bool}$, relay output alphabet
$\mathcal Y_r = \mathrm{Bool}$, and destination output alphabet
$\mathcal Y_d = \mathrm{Bool} \times \mathrm{Bool}$ with outputs
$$Y_r = A \oplus N_1, \qquad Y_d = (B, Z) = (B, X_r \oplus N_2),$$
where $N_1, N_2 \sim \mathrm{Bern}(1/4)$ are independent binary symmetric channel crossover noises
(`bscQuarter`). We construct the $L$-block pipelined decode-forward plus noiseless-bit relay block
code (`pipelinedRelayCode`) and prove Lemma 1
(`two_sub_binaryEntropyQuarter_le_relayCapacity_counterexample`):
$$C(\mathcal R) \ge 2 - h_2(1/4),$$
together with the strict gap inequality
$$\frac{5}{4} - \frac{h_2(1/4)}{4} < 2 - h_2(1/4).$$

## Main declarations

- `Papers.arxiv_2609_18727.bscQuarter`, `Papers.arxiv_2609_18727.bscQuarter_def`,
  `Papers.arxiv_2609_18727.bscQuarter_apply`,
  `Papers.arxiv_2609_18727.toReal_bscQuarter_apply`.
- `Papers.arxiv_2609_18727.binaryEntropyQuarter`,
  `Papers.arxiv_2609_18727.binaryEntropyQuarter_def`,
  `Papers.arxiv_2609_18727.binaryEntropyQuarter_eq`,
  `Papers.arxiv_2609_18727.binaryEntropyQuarter_pos`,
  `Papers.arxiv_2609_18727.binaryEntropyQuarter_lt_one`,
  `Papers.arxiv_2609_18727.infoCapacity_bscQuarter`,
  `Papers.arxiv_2609_18727.proposedBound_lt_targetRate_counterexample`.
- `Papers.arxiv_2609_18727.counterexampleRelayChannel`,
  `Papers.arxiv_2609_18727.counterexampleRelayChannel_def`,
  `Papers.arxiv_2609_18727.counterexampleRelayChannel_apply`,
  `Papers.arxiv_2609_18727.counterexampleRelayChannel_apply_same`,
  `Papers.arxiv_2609_18727.toReal_counterexampleRelayChannel_apply`,
  `Papers.arxiv_2609_18727.map_fst_counterexampleRelayChannel`,
  `Papers.arxiv_2609_18727.map_snd_fst_counterexampleRelayChannel`,
  `Papers.arxiv_2609_18727.map_snd_snd_counterexampleRelayChannel`.
- `Papers.arxiv_2609_18727.mul_one_sub_relayAvgBlockError_le_card_pow`,
  `Papers.arxiv_2609_18727.IsAchievableRelayRate.le_logb_two_mul_card`,
  `Papers.arxiv_2609_18727.bddAbove_isAchievableRelayRate`.
- `Papers.arxiv_2609_18727.relayCodeWordError_counterexampleRelayChannel`,
  `Papers.arxiv_2609_18727.pipelinedRelayCode`,
  `Papers.arxiv_2609_18727.relayCodeWordError_pipelinedRelayCode_le`,
  `Papers.arxiv_2609_18727.relayAvgBlockError_pipelinedRelayCode_le`,
  `Papers.arxiv_2609_18727.isAchievableRelayRate_counterexampleRelayChannel_of_pipelined`,
  `Papers.arxiv_2609_18727.isAchievableRelayRate_counterexampleRelayChannel_of_lt`,
  `Papers.arxiv_2609_18727.two_sub_binaryEntropyQuarter_le_relayCapacity_counterexample`.

## Source correspondence

In `main.tex`:
- Section 1 (`Notation`, lines 74–75) and Section 3.1 (`\label{sec: counterexample channel}`,
  lines 215–278): `bscQuarter`, `binaryEntropyQuarter`, `counterexampleRelayChannel`, and its
  pointwise and marginal transition laws.
- Section 3.2 (`\label{sec: lower bound}`, Lemma 1, lines 279–295): `pipelinedRelayCode`,
  `relayCodeWordError_pipelinedRelayCode_le`, `relayAvgBlockError_pipelinedRelayCode_le`,
  `isAchievableRelayRate_counterexampleRelayChannel_of_pipelined`,
  `isAchievableRelayRate_counterexampleRelayChannel_of_lt`,
  `two_sub_binaryEntropyQuarter_le_relayCapacity_counterexample`.
- Section 3.3 (lines 415–422, strict gap between $\frac{5}{4} - \frac{1}{4} h_2(1/4)$ and
  $2 - h_2(1/4)$): `binaryEntropyQuarter_lt_one`,
  `proposedBound_lt_targetRate_counterexample`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2609_18727

/-! ### $\mathrm{BSC}(1/4)$ and binary entropy $h_2(1/4)$ -/

/-- Binary symmetric channel $\mathrm{BSC}(1/4)$ with crossover probability $\delta = 1/4$. -/
def bscQuarter : DiscreteChannel Bool Bool :=
  binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num)

/-- Definitional unfolding of `bscQuarter`. -/
lemma bscQuarter_def :
    bscQuarter = binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num) := rfl

/-- Pointwise evaluation of `bscQuarter x y`. -/
@[simp, grind =]
theorem bscQuarter_apply (x y : Bool) :
    bscQuarter x y = ENNReal.ofReal (if y = x then 3 / 4 else 1 / 4) := by
  rw [bscQuarter_def, binarySymmetricChannel_apply]
  congr 1
  split_ifs <;> ring

/-- Real-valued pointwise transition probability of `bscQuarter x y`. -/
theorem toReal_bscQuarter_apply (x y : Bool) :
    (bscQuarter x y).toReal = if y = x then 3 / 4 else 1 / 4 := by
  rw [bscQuarter_apply, ENNReal.toReal_ofReal]
  split_ifs <;> norm_num

/-- Binary entropy $h_2(1/4) = -\frac{1}{4}\log_2(1/4) - \frac{3}{4}\log_2(3/4)$ in bits. -/
def binaryEntropyQuarter : ℝ :=
  Real.qaryEntropyBase 2 (1 / 4)

/-- Definitional unfolding of `binaryEntropyQuarter`. -/
lemma binaryEntropyQuarter_def :
    binaryEntropyQuarter = Real.qaryEntropyBase 2 (1 / 4) := rfl

/-- Closed-form logarithmic identity $h_2(1/4) = 2 - \frac{3}{4}\frac{\log 3}{\log 2}$. -/
theorem binaryEntropyQuarter_eq :
    binaryEntropyQuarter = 2 - (3 / 4 : ℝ) * (Real.log 3 / Real.log 2) := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [binaryEntropyQuarter_def, Real.qaryEntropyBase_eq_logb]
  simp only [Nat.cast_ofNat, Real.logb, show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one,
    show 1 - (1 / 4 : ℝ) = 3 / 4 by norm_num]
  have hl4 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
    rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    ring
  have hl34 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
    rw [div_eq_mul_inv, Real.log_mul (by norm_num) (by norm_num),
      show (4 : ℝ)⁻¹ = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    ring
  rw [hl4, hl34]
  field_simp [hlog2]
  ring

/-- Every row of `bscQuarter` has base-$2$ Shannon entropy equal to `binaryEntropyQuarter`. -/
@[simp, grind =]
theorem pmfEntropyBase_two_bscQuarter (x : Bool) :
    pmfShannonEntropyReal (bscQuarter x) / Real.log 2 = binaryEntropyQuarter := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [bscQuarter_def, pmfShannonEntropyReal_binarySymmetricChannel_apply,
    mul_div_cancel_left₀ _ hlog2, binaryEntropyQuarter_def]

/-- Strict positivity of $h_2(1/4)$: $0 < h_2(1/4)$. -/
theorem binaryEntropyQuarter_pos : 0 < binaryEntropyQuarter :=
  Real.qaryEntropyBase_pos (by decide) (by norm_num) (by norm_num)

/-- Strict upper bound $h_2(1/4) < 7/8 < 1$ (since $2^3 = 8 < 9 = 3^2$, so
$\log 3 / \log 2 > 3/2$). -/
theorem binaryEntropyQuarter_lt_seven_eighths :
    binaryEntropyQuarter < 7 / 8 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h89 : Real.log ((2 : ℝ) ^ 3) < Real.log ((3 : ℝ) ^ 2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h89
  have hdiv : (3 / 2 : ℝ) < Real.log 3 / Real.log 2 :=
    (lt_div_iff₀ hlog2).mpr (by linarith)
  rw [binaryEntropyQuarter_eq]
  linarith

/-- Strict upper bound $h_2(1/4) < 1$. -/
theorem binaryEntropyQuarter_lt_one :
    binaryEntropyQuarter < 1 :=
  binaryEntropyQuarter_lt_seven_eighths.trans (by norm_num)

/-- Information capacity of $\mathrm{BSC}(1/4)$ equals $1 - h_2(1/4)$. -/
theorem infoCapacity_bscQuarter :
    infoCapacity bscQuarter = 1 - binaryEntropyQuarter :=
  infoCapacity_binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num)

/-- The $\mathrm{BSC}(1/4)$ channel capacity $1 - h_2(1/4)$ is strictly positive. -/
theorem one_sub_binaryEntropyQuarter_pos :
    0 < 1 - binaryEntropyQuarter :=
  sub_pos.mpr binaryEntropyQuarter_lt_one

/-- Decode-forward bound $1 - h_2(1/4)$ is strictly less than the compress-forward bound
$\frac{5}{4} - \frac{1}{4} h_2(1/4)$ (Section 3.3, lines 416–418). -/
theorem decodeForwardBound_lt_proposedBound_counterexample :
    1 - binaryEntropyQuarter < 5 / 4 - binaryEntropyQuarter / 4 := by
  linarith [binaryEntropyQuarter_pos]

/-- Strict gap between the proposed capacity upper bound $\frac{5}{4} - \frac{1}{4} h_2(1/4)$ and
the achievable rate $2 - h_2(1/4)$ (Section 3.3, lines 418–422). -/
theorem proposedBound_lt_targetRate_counterexample :
    5 / 4 - binaryEntropyQuarter / 4 < 2 - binaryEntropyQuarter := by
  linarith [binaryEntropyQuarter_lt_one]

/-! ### Section 3.1: The Counterexample Relay Channel $\mathcal R$ -/

/-- The counterexample discrete memoryless relay channel $\mathcal R$ from Section 3.1
(`\label{sec: counterexample channel}`, lines 216–220):
given source input $X_s = (A, B) \in \mathrm{Bool} \times \mathrm{Bool}$ and relay input
$X_r \in \mathrm{Bool}$, the channel outputs $Y_r = A \oplus N_1 \sim \mathrm{BSC}(1/4)(A)$ and
$Y_d = (B, Z) = (B, X_r \oplus N_2)$ with $Z \sim \mathrm{BSC}(1/4)(X_r)$ independently. -/
def counterexampleRelayChannel :
    DiscreteRelayChannel (Bool × Bool) Bool Bool (Bool × Bool) :=
  fun ⟨⟨a, b⟩, xr⟩ ↦
    (bscQuarter a).bind fun yr ↦
      (bscQuarter xr).map fun z ↦ (yr, (b, z))

/-- Definitional unfolding of `counterexampleRelayChannel`. -/
lemma counterexampleRelayChannel_def :
    counterexampleRelayChannel =
      fun ⟨⟨a, b⟩, xr⟩ ↦
        (bscQuarter a).bind fun yr ↦
          (bscQuarter xr).map fun z ↦ (yr, (b, z)) := rfl

/-- Pointwise evaluation of `counterexampleRelayChannel ((a, b), xr)` at `(yr, (b', z))`. -/
@[simp, grind =]
theorem counterexampleRelayChannel_apply (a b xr yr b' z : Bool) :
    counterexampleRelayChannel ((a, b), xr) (yr, (b', z)) =
      if b' = b then bscQuarter a yr * bscQuarter xr z else 0 := by
  rw [counterexampleRelayChannel_def, PMF.bind_apply, tsum_eq_single yr]
  · rw [PMF.map_apply, tsum_eq_single z]
    · by_cases hbb : b' = b
      · subst hbb; simp
      · have hne : (yr, (b', z)) ≠ (yr, (b, z)) := fun h ↦ hbb (Prod.mk.inj (Prod.mk.inj h).2).1
        simp [hbb, hne]
    · intro z' hz'
      simp [hz'.symm]
  · intro yr' hyr'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro z'
    simp [hyr'.symm]

/-- Pointwise evaluation of `counterexampleRelayChannel ((a, b), xr)` at `(yr, (b, z))`. -/
@[grind =]
theorem counterexampleRelayChannel_apply_same (a b xr yr z : Bool) :
    counterexampleRelayChannel ((a, b), xr) (yr, (b, z)) =
      bscQuarter a yr * bscQuarter xr z := by
  rw [counterexampleRelayChannel_apply, ite_eq_left rfl]

/-- Real-valued pointwise transition probability of `counterexampleRelayChannel`. -/
theorem toReal_counterexampleRelayChannel_apply (a b xr yr b' z : Bool) :
    (counterexampleRelayChannel ((a, b), xr) (yr, (b', z))).toReal =
      if b' = b then (bscQuarter a yr).toReal * (bscQuarter xr z).toReal else 0 := by
  rw [counterexampleRelayChannel_apply]
  split_ifs <;> [exact ENNReal.toReal_mul; exact ENNReal.toReal_zero]

/-- Relay output marginal $Y_r$ of `counterexampleRelayChannel ((a, b), xr)` equals
`bscQuarter a`. -/
@[simp, grind =]
theorem map_fst_counterexampleRelayChannel (a b xr : Bool) :
    (counterexampleRelayChannel ((a, b), xr)).map Prod.fst = bscQuarter a := by
  rw [counterexampleRelayChannel_def, PMF.map_bind]
  have hrow : (fun yr : Bool ↦
      ((bscQuarter xr).map (fun z : Bool ↦ (yr, (b, z)))).map Prod.fst) = PMF.pure := by
    funext yr
    rw [PMF.map_comp,
      show Prod.fst ∘ (fun z : Bool ↦ (yr, (b, z))) = Function.const Bool yr from rfl,
      PMF.map_const]
  rw [hrow, PMF.bind_pure]

/-- First destination output component $Y_{d,1}$ of `counterexampleRelayChannel ((a, b), xr)` is
deterministically `PMF.pure b`. -/
@[simp, grind =]
theorem map_snd_fst_counterexampleRelayChannel (a b xr : Bool) :
    (counterexampleRelayChannel ((a, b), xr)).map (fun y ↦ y.2.1) = PMF.pure b := by
  rw [counterexampleRelayChannel_def, PMF.map_bind]
  have hrow : (fun yr : Bool ↦
      ((bscQuarter xr).map (fun z : Bool ↦ (yr, (b, z)))).map (fun y ↦ y.2.1)) =
      fun _ ↦ PMF.pure b := by
    funext yr
    rw [PMF.map_comp,
      show (fun y : Bool × (Bool × Bool) ↦ y.2.1) ∘ (fun z : Bool ↦ (yr, (b, z))) =
        Function.const Bool b from rfl,
      PMF.map_const]
  rw [hrow, PMF.bind_const]

/-- Second destination output component $Z = Y_{d,2}$ of `counterexampleRelayChannel ((a, b), xr)`
has marginal distribution `bscQuarter xr`. -/
@[simp, grind =]
theorem map_snd_snd_counterexampleRelayChannel (a b xr : Bool) :
    (counterexampleRelayChannel ((a, b), xr)).map (fun y ↦ y.2.2) = bscQuarter xr := by
  rw [counterexampleRelayChannel_def, PMF.map_bind]
  have hrow : (fun yr : Bool ↦
      ((bscQuarter xr).map (fun z : Bool ↦ (yr, (b, z)))).map (fun y ↦ y.2.2)) =
      fun _ ↦ bscQuarter xr := by
    funext yr
    rw [PMF.map_comp,
      show (fun y : Bool × (Bool × Bool) ↦ y.2.2) ∘ (fun z : Bool ↦ (yr, (b, z))) = id from rfl,
      PMF.map_id]
  rw [hrow, PMF.bind_const]

/-! ### General counting upper bound on achievable relay rates -/

section RelayCapacityBddAbove

variable {Xs Xr Yr Yd : Type*} [Fintype Yr] [Fintype Yd]

/-- Counting bound on deterministic relay decoders: for any $(n, M)$ relay block code `C`,
$(M : \mathbb{R}) (1 - \mathrm{relayAvgBlockError}\,W\,C) \le |\mathcal Y_d|^n$. -/
theorem mul_one_sub_relayAvgBlockError_le_card_pow {n M : ℕ}
    (W : DiscreteRelayChannel Xs Xr Yr Yd) (C : RelayBlockCode Xs Xr Yr Yd n M) :
    (M : ℝ) * (1 - relayAvgBlockError W C) ≤ (Fintype.card Yd : ℝ) ^ n := by
  classical
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have lhs_eq : (M : ℝ) * (1 - relayAvgBlockError W C) =
      ∑ m : Fin M, (1 - relayCodeWordError W C m) := by
    rw [relayAvgBlockError_def, mul_sub, mul_one, mul_div_cancel₀ _ hM_ne, Finset.sum_sub_distrib]
    simp
  rw [lhs_eq]
  have hterm : ∀ m : Fin M,
      1 - relayCodeWordError W C m =
        ∑ yd : Fin n → Yd, ∑ yr : Fin n → Yr,
          if C.decoder yd = some m then (relayTrajectoryPMF W C m (yr, yd)).toReal else 0 := by
    intro m
    rw [ ← (relayTrajectoryPMF W C m).sum_toReal_eq_one, relayCodeWordError_def,
      ← Finset.sum_sub_distrib, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun yd _ ↦ Finset.sum_congr rfl fun yr _ ↦ ?_
    by_cases hdec : C.decoder yd = some m <;> simp [hdec]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hyd_le : ∀ yd : Fin n → Yd,
      (∑ m : Fin M, ∑ yr : Fin n → Yr,
        if C.decoder yd = some m then (relayTrajectoryPMF W C m (yr, yd)).toReal else 0) ≤ 1 := by
    intro yd
    cases hdec : C.decoder yd with
    | none => simp
    | some m₀ =>
      rw [Finset.sum_eq_single m₀]
      · simp only [↓reduceIte]
        have hle : (∑ yr : Fin n → Yr, (relayTrajectoryPMF W C m₀ (yr, yd)).toReal) ≤
            ∑ yd' : Fin n → Yd, ∑ yr : Fin n → Yr,
              (relayTrajectoryPMF W C m₀ (yr, yd')).toReal :=
          Finset.single_le_sum
            (f := fun yd' : Fin n → Yd ↦ ∑ yr : Fin n → Yr,
              (relayTrajectoryPMF W C m₀ (yr, yd')).toReal)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
            (Finset.mem_univ yd)
        refine hle.trans_eq ?_
        have htot := (relayTrajectoryPMF W C m₀).sum_toReal_eq_one
        rwa [Fintype.sum_prod_type_right] at htot
      · intro m _ hm
        simp [hm.symm]
      · intro hm₀
        exact False.elim (hm₀ (Finset.mem_univ m₀))
  calc ∑ yd : Fin n → Yd, ∑ m : Fin M, ∑ yr : Fin n → Yr,
        (if C.decoder yd = some m then (relayTrajectoryPMF W C m (yr, yd)).toReal else 0)
      ≤ ∑ _yd : Fin n → Yd, (1 : ℝ) := Finset.sum_le_sum fun yd _ ↦ hyd_le yd
    _ = (Fintype.card Yd : ℝ) ^ n := by
      simp [Fintype.card_fin]

/-- Every achievable rate $R$ for a discrete memoryless relay channel `W` with finite nonempty
destination alphabet `Yd` satisfies $R \le \log_2 (2 |\mathcal Y_d|)$. -/
theorem IsAchievableRelayRate.le_logb_two_mul_card [Nonempty Yd]
    {W : DiscreteRelayChannel Xs Xr Yr Yd} {R : ℝ} (hR : IsAchievableRelayRate W R) :
    R ≤ Real.logb 2 (2 * (Fintype.card Yd : ℝ)) := by
  rcases hR with ⟨_, M, C, hMC, hTend⟩
  have hev1 : ∀ᶠ n in Filter.atTop, relayAvgBlockError W (C n) < 1 / 2 :=
    hTend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨n, hn1, hlt⟩ := (Filter.eventually_ge_atTop 1 |>.and hev1).exists
  obtain ⟨hMn1, hR_le⟩ := hMC n hn1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hcard_pos : (1 : ℝ) ≤ Fintype.card Yd := by exact_mod_cast Fintype.card_pos (α := Yd)
  have hbound := mul_one_sub_relayAvgBlockError_le_card_pow W (C n)
  have hMn_le : (M n : ℝ) ≤ 2 * (Fintype.card Yd : ℝ) ^ n := by
    have hhalf : (M n : ℝ) * (1 / 2) ≤ (M n : ℝ) * (1 - relayAvgBlockError W (C n)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ n :=
    le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : n ≠ 0)
  have hMn_pow : (M n : ℝ) ≤ (2 * (Fintype.card Yd : ℝ)) ^ n := by
    calc (M n : ℝ)
        ≤ 2 * (Fintype.card Yd : ℝ) ^ n := hMn_le
      _ ≤ (2 : ℝ) ^ n * (Fintype.card Yd : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hpow2 (by positivity)
      _ = (2 * (Fintype.card Yd : ℝ)) ^ n := (mul_pow 2 (Fintype.card Yd : ℝ) n).symm
  have hMn_pos : (0 : ℝ) < M n := by exact_mod_cast hMn1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : Real.logb 2 (M n) ≤ (n : ℝ) * Real.logb 2 (2 * (Fintype.card Yd : ℝ)) := by
    rw [Real.logb, Real.logb, ← mul_div_assoc, ← Real.log_pow]
    exact div_le_div_of_nonneg_right (Real.log_le_log hMn_pos hMn_pow) hlog2.le
  calc R ≤ Real.logb 2 (M n) / (n : ℝ) := hR_le
    _ ≤ ((n : ℝ) * Real.logb 2 (2 * (Fintype.card Yd : ℝ))) / (n : ℝ) :=
      div_le_div_of_nonneg_right hlog_le hn_pos.le
    _ = Real.logb 2 (2 * (Fintype.card Yd : ℝ)) := mul_div_cancel_left₀ _ hn_pos.ne'

/-- The set of achievable rates of any discrete memoryless relay channel with finite nonempty
destination output alphabet `Yd` is bounded above. -/
theorem bddAbove_isAchievableRelayRate [Nonempty Yd]
    (W : DiscreteRelayChannel Xs Xr Yr Yd) :
    BddAbove {R : ℝ | IsAchievableRelayRate W R} :=
  ⟨Real.logb 2 (2 * (Fintype.card Yd : ℝ)), fun _ hR ↦ hR.le_logb_two_mul_card⟩

end RelayCapacityBddAbove

/-! ### Section 3.2: Pipelined Block Coding and Lower Bound $C(\mathcal R) \ge 2 - h_2(1/4)$ -/

/-- Exact decomposition of the per-message block decoding error probability on
`counterexampleRelayChannel`: the destination's first output coordinate is deterministically
$(x_{s,i})_2$, while the relay trajectory $y_r^n$ and second destination coordinate $z^n$ are
drawn from `dmcExtend n bscQuarter` on $(x_{s,i})_1$ and `C.relayTransmit yr` respectively. -/
theorem relayCodeWordError_counterexampleRelayChannel {n M : ℕ}
    (C : RelayBlockCode (Bool × Bool) Bool Bool (Bool × Bool) n M) (m : Fin M) :
    relayCodeWordError counterexampleRelayChannel C m =
      ∑ yr : Fin n → Bool,
        (dmcExtend n bscQuarter (fun i ↦ (C.sourceEncoder m i).1) yr).toReal *
          ∑ z : Fin n → Bool,
            if C.decoder (fun i ↦ ((C.sourceEncoder m i).2, z i)) ≠ some m then
              (dmcExtend n bscQuarter (C.relayTransmit yr) z).toReal
            else 0 := by
  rw [relayCodeWordError_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun yr _ ↦ ?_
  rw [Finset.mul_sum]
  let eYd : (Fin n → Bool) × (Fin n → Bool) ≃ (Fin n → Bool × Bool) :=
    { toFun := fun bz i ↦ (bz.1 i, bz.2 i)
      invFun := fun yd ↦ (fun i ↦ (yd i).1, fun i ↦ (yd i).2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← eYd.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single (fun i ↦ (C.sourceEncoder m i).2)]
  · refine Finset.sum_congr rfl fun z _ ↦ ?_
    have htraj : (relayTrajectoryPMF counterexampleRelayChannel C m
        (yr, eYd (fun i ↦ (C.sourceEncoder m i).2, z))).toReal =
        (dmcExtend n bscQuarter (fun i ↦ (C.sourceEncoder m i).1) yr).toReal *
          (dmcExtend n bscQuarter (C.relayTransmit yr) z).toReal := by
      rw [relayTrajectoryPMF_apply, dmcExtend_apply, dmcExtend_apply, PMF.pi_apply, PMF.pi_apply,
        ← ENNReal.toReal_mul, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      change counterexampleRelayChannel
          (((C.sourceEncoder m i).1, (C.sourceEncoder m i).2), C.relayTransmit yr i)
          (yr i, ((C.sourceEncoder m i).2, z i)) = _
      rw [counterexampleRelayChannel_apply_same]
    by_cases hdec : C.decoder (fun i ↦ ((C.sourceEncoder m i).2, z i)) ≠ some m
    · change (if C.decoder (fun i ↦ ((C.sourceEncoder m i).2, z i)) ≠ some m then
        (relayTrajectoryPMF counterexampleRelayChannel C m
          (yr, eYd (fun i ↦ (C.sourceEncoder m i).2, z))).toReal else 0) = _
      rw [ite_eq_left hdec, ite_eq_left hdec, htraj]
    · change (if C.decoder (fun i ↦ ((C.sourceEncoder m i).2, z i)) ≠ some m then _ else 0) = _
      rw [ite_eq_right hdec, ite_eq_right hdec, mul_zero]
  · intro b' _ hb'
    have hex : ∃ i : Fin n, b' i ≠ (C.sourceEncoder m i).2 := by
      by_contra h; push Not at h; exact hb' (funext h)
    rcases hex with ⟨i₀, hi₀⟩
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    have hzero : relayTrajectoryPMF counterexampleRelayChannel C m (yr, eYd (b', z)) = 0 := by
      rw [relayTrajectoryPMF_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      change counterexampleRelayChannel
          (((C.sourceEncoder m i₀).1, (C.sourceEncoder m i₀).2), C.relayTransmit yr i₀)
          (yr i₀, (b' i₀, z i₀)) = 0
      rw [counterexampleRelayChannel_apply, ite_eq_right hi₀]
    rw [hzero, ENNReal.toReal_zero, ite_self]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

private lemma piSplit_toReal_gen {ι Y : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → PMF Y)
    (i₀ : ι) (a : Y) (rest : {i : ι // i ≠ i₀} → Y) :
    (PMF.pi μ ((Equiv.piSplitAt i₀ (fun _ : ι ↦ Y)).symm (a, rest))).toReal =
      (μ i₀ a).toReal * (PMF.pi (fun j : {i : ι // i ≠ i₀} ↦ μ j.1) rest).toReal := by
  let eqv := (Equiv.piSplitAt i₀ (fun _ : ι ↦ Y)).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hi₀ : eqv (a, rest) i₀ = a := by simp [eqv]
  rw [hi₀]; congr 1
  rw [← Finset.prod_coe_sort (Finset.univ.erase i₀)]
  let esub : ↥(Finset.univ.erase i₀) ≃ {i : ι // i ≠ i₀} :=
    { toFun := fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
      invFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : eqv (a, rest) k.1 = rest k := by simp [eqv, k.2]
  change (μ k.1 (eqv (a, rest) k.1)).toReal = (μ k.1 (rest k)).toReal
  rw [hk]

private lemma sum_pi_comp_of_injective {Y : Type*} [Fintype Y] :
    ∀ (k : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → PMF Y)
      (f : Fin k → ι) (_hf : Function.Injective f) (g : (Fin k → Y) → ℝ),
      (∑ y : ι → Y, (PMF.pi μ y).toReal * g (y ∘ f)) =
        ∑ w : Fin k → Y, (PMF.pi (fun t ↦ μ (f t)) w).toReal * g w
  | 0, ι, _, _, μ, f, _, g => by
    have hcongr : ∀ y : ι → Y, g (y ∘ f) = g default :=
      fun y ↦ congrArg g (Subsingleton.elim _ _)
    have hcongr' : ∀ w : Fin 0 → Y, g w = g default :=
      fun w ↦ congrArg g (Subsingleton.elim _ _)
    simp_rw [hcongr, hcongr', ← Finset.sum_mul, (PMF.pi μ).sum_toReal_eq_one,
      (PMF.pi (fun t : Fin 0 ↦ μ (f t))).sum_toReal_eq_one]
  | k + 1, ι, _, _, μ, f, hf, g => by
    let i₀ : ι := f 0
    let eqv := (Equiv.piSplitAt i₀ (fun _ : ι ↦ Y)).symm
    let f' : Fin k → {i : ι // i ≠ i₀} :=
      fun t ↦ ⟨f t.succ, fun h ↦ Fin.succ_ne_zero t (hf h)⟩
    have hf' : Function.Injective f' :=
      fun t₁ t₂ h ↦ Fin.succ_inj.mp (hf (Subtype.ext_iff.mp h))
    rw [← eqv.sum_comp, Fintype.sum_prod_type]
    have hcomp : ∀ (a : Y) (rest : {i : ι // i ≠ i₀} → Y),
        (eqv (a, rest)) ∘ f = Fin.cons a (rest ∘ f') := by
      intro a rest
      funext t
      refine Fin.cases ?_ ?_ t
      · change eqv (a, rest) i₀ = a
        simp [eqv]
      · intro s
        change eqv (a, rest) (f s.succ) = rest (f' s)
        have hne : f s.succ ≠ i₀ := (f' s).2
        simp [eqv, f', hne]
    have hstep1 : ∀ a : Y,
        (∑ rest : {i : ι // i ≠ i₀} → Y,
          (PMF.pi μ (eqv (a, rest))).toReal * g ((eqv (a, rest)) ∘ f)) =
        (μ i₀ a).toReal *
          ∑ w' : Fin k → Y,
            (PMF.pi (fun t : Fin k ↦ μ (f t.succ)) w').toReal * g (Fin.cons a w') := by
      intro a
      have hrew : ∀ rest : {i : ι // i ≠ i₀} → Y,
          (PMF.pi μ (eqv (a, rest))).toReal * g ((eqv (a, rest)) ∘ f) =
            (μ i₀ a).toReal *
              ((PMF.pi (fun j : {i : ι // i ≠ i₀} ↦ μ j.1) rest).toReal *
                g (Fin.cons a (rest ∘ f'))) := fun rest ↦ by
        rw [piSplit_toReal_gen μ i₀ a rest, hcomp a rest, mul_assoc]
      simp_rw [hrew, ← Finset.mul_sum]
      congr 1
      exact sum_pi_comp_of_injective k (fun j : {i : ι // i ≠ i₀} ↦ μ j.1) f' hf'
        (fun w' ↦ g (Fin.cons a w'))
    simp_rw [hstep1]
    let eCons : Y × (Fin k → Y) ≃ (Fin (k + 1) → Y) :=
      Fin.consEquiv (fun _ : Fin (k + 1) ↦ Y)
    rw [← eCons.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w' _ ↦ ?_
    have hpi : (PMF.pi (fun t : Fin (k + 1) ↦ μ (f t)) (eCons (a, w'))).toReal =
        (μ i₀ a).toReal * (PMF.pi (fun t : Fin k ↦ μ (f t.succ)) w').toReal := by
      rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
        Fin.prod_univ_succ]
      rfl
    change _ = (PMF.pi (fun t : Fin (k + 1) ↦ μ (f t)) (eCons (a, w'))).toReal *
      g (Fin.cons a w')
    rw [hpi, mul_assoc]

private lemma sum_dmcExtend_subblock_error {X Y : Type*} [Fintype Y]
    (W : DiscreteChannel X Y) {n k M : ℕ} (C₀ : ChannelBlockCode X Y k M)
    (x : Fin n → X) (f : Fin k → Fin n) (hf : Function.Injective f) (u : Fin M)
    (hx : ∀ t : Fin k, x (f t) = C₀.encoder u t) :
    (∑ y : Fin n → Y,
      if C₀.decoder (y ∘ f) ≠ u then (dmcExtend n W x y).toReal else 0) =
      codeWordError W C₀ u := by
  have h1 := sum_pi_comp_of_injective k (fun i ↦ W (x i)) f hf
    (fun w : Fin k → Y ↦ if C₀.decoder w ≠ u then (1 : ℝ) else 0)
  have h2 : (fun t : Fin k ↦ W (x (f t))) = fun t : Fin k ↦ W (C₀.encoder u t) :=
    funext fun t ↦ by rw [hx t]
  rw [h2] at h1
  rw [codeWordError_def]
  simpa [dmcExtend_apply, mul_ite, mul_one, mul_zero] using h1

/-- Sub-block time-step index `s * k + t` in `Fin n` for sub-block `s : Fin (L + 1)` and offset
`t : Fin k` when `(L + 1) * k ≤ n`. -/
def subblockIdx {L k n : ℕ} (hLk : (L + 1) * k ≤ n) (s : Fin (L + 1)) (t : Fin k) :
    Fin n :=
  ⟨s.val * k + t.val, by
    have hs : s.val + 1 ≤ L + 1 := s.isLt
    have ht : t.val < k := t.isLt
    calc s.val * k + t.val
        < s.val * k + k := Nat.add_lt_add_left ht _
      _ = (s.val + 1) * k := by ring
      _ ≤ (L + 1) * k := Nat.mul_le_mul_right k hs
      _ ≤ n := hLk⟩

private lemma subblockIdx_injective {L k n : ℕ} (hLk : (L + 1) * k ≤ n) (s : Fin (L + 1)) :
    Function.Injective (subblockIdx hLk s) := by
  intro t₁ t₂ h
  have hv : s.val * k + t₁.val = s.val * k + t₂.val := Fin.ext_iff.mp h
  exact Fin.ext (by omega)

private lemma div_subblockIdx {L k n : ℕ} (hk : 0 < k) (hLk : (L + 1) * k ≤ n)
    (s : Fin (L + 1)) (t : Fin k) :
    (subblockIdx hLk s t).val / k = s.val := by
  change (s.val * k + t.val) / k = s.val
  rw [add_comm, mul_comm s.val k, Nat.add_mul_div_left _ _ hk,
    Nat.div_eq_zero_iff.mpr (Or.inr t.isLt), zero_add]

private lemma mod_subblockIdx {L k n : ℕ} (hLk : (L + 1) * k ≤ n)
    (s : Fin (L + 1)) (t : Fin k) :
    (subblockIdx hLk s t).val % k = t.val := by
  change (s.val * k + t.val) % k = t.val
  rw [add_comm, mul_comm s.val k, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt]

/-- Equivalence between the flat message index `Fin (2 ^ n * M_A ^ L)` and the pair of an $n$-bit
noiseless message `Fin n → Bool` and $L$ sub-block messages `Fin L → Fin M_A`. -/
def pipelinedMsgEquiv (n L M_A : ℕ) :
    Fin (2 ^ n * M_A ^ L) ≃ (Fin n → Bool) × (Fin L → Fin M_A) :=
  (Fintype.equivFinOfCardEq (by
    simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin])).symm

/-- Pipelined $(n, 2^n M_A^L)$ relay block code for `counterexampleRelayChannel` built from a
sub-block code `C₀ : ChannelBlockCode Bool Bool k M_A` over $L$ pipelined sub-blocks of length $k$
with $(L + 1) k \le n$ (Section 3.2, lines 287–289):
- the second source component $B$ transmits $n$ uncoded bits directly to the destination;
- in sub-block $s \in \{0, \dots, L-1\}$, the first source component $A$ transmits
  `C₀.encoder (u s)`;
- in sub-block $s + 1$, the relay decodes `C₀.decoder` on the relay observations from sub-block $s$
  and forwards the re-encoded codeword through $X_r \to Z$. -/
def pipelinedRelayCode {L k n M_A : ℕ} (hk : 0 < k) (hLk : (L + 1) * k ≤ n)
    (C₀ : ChannelBlockCode Bool Bool k M_A) :
    RelayBlockCode (Bool × Bool) Bool Bool (Bool × Bool) n (2 ^ n * M_A ^ L) where
  sourceEncoder m i :=
    let bu := pipelinedMsgEquiv n L M_A m
    let a :=
      if hs : i.val / k < L then
        C₀.encoder (bu.2 ⟨i.val / k, hs⟩) ⟨i.val % k, Nat.mod_lt i.val hk⟩
      else
        false
    (a, bu.1 i)
  relayEncoder i yr_prev :=
    if hs : 1 ≤ i.val / k ∧ i.val / k - 1 < L then
      let s : Fin L := ⟨i.val / k - 1, hs.2⟩
      let yr_block : Fin k → Bool := fun t' : Fin k ↦
        yr_prev ⟨s.val * k + t'.val, by
          have hdiv : (i.val / k) * k ≤ i.val := Nat.div_mul_le_self i.val k
          have ht' : t'.val < k := t'.isLt
          have hs_eq : s.val + 1 = i.val / k := Nat.sub_add_cancel hs.1
          calc s.val * k + t'.val
              < s.val * k + k := Nat.add_lt_add_left ht' _
            _ = (s.val + 1) * k := by ring
            _ = (i.val / k) * k := by rw [hs_eq]
            _ ≤ i.val := hdiv⟩
      C₀.encoder (C₀.decoder yr_block) ⟨i.val % k, Nat.mod_lt i.val hk⟩
    else
      false
  decoder yd :=
    some ((pipelinedMsgEquiv n L M_A).symm
      (fun i ↦ (yd i).1,
       fun s : Fin L ↦ C₀.decoder (fun t : Fin k ↦ (yd (subblockIdx hLk s.succ t)).2)))

private lemma pipelinedRelayCode_sourceEncoder_fst_subblock {L k n M_A : ℕ} (hk : 0 < k)
    (hLk : (L + 1) * k ≤ n) (C₀ : ChannelBlockCode Bool Bool k M_A)
    (m : Fin (2 ^ n * M_A ^ L)) (s : Fin L) (t : Fin k) :
    ((pipelinedRelayCode hk hLk C₀).sourceEncoder m (subblockIdx hLk s.castSucc t)).1 =
      C₀.encoder ((pipelinedMsgEquiv n L M_A m).2 s) t := by
  dsimp [pipelinedRelayCode]
  have hdiv : (subblockIdx hLk s.castSucc t).val / k = s.val :=
    div_subblockIdx hk hLk s.castSucc t
  have hmod : (subblockIdx hLk s.castSucc t).val % k = t.val :=
    mod_subblockIdx hLk s.castSucc t
  have hs : (subblockIdx hLk s.castSucc t).val / k < L := by rw [hdiv]; exact s.isLt
  rw [dite_eq_left hs]
  congr 1 <;> [exact congrArg _ (Fin.ext hdiv); exact Fin.ext hmod]

private lemma pipelinedRelayCode_relayTransmit_subblock {L k n M_A : ℕ} (hk : 0 < k)
    (hLk : (L + 1) * k ≤ n) (C₀ : ChannelBlockCode Bool Bool k M_A)
    (yr : Fin n → Bool) (s : Fin L) (t : Fin k) :
    (pipelinedRelayCode hk hLk C₀).relayTransmit yr (subblockIdx hLk s.succ t) =
      C₀.encoder (C₀.decoder (yr ∘ subblockIdx hLk s.castSucc)) t := by
  rw [RelayBlockCode.relayTransmit_apply]
  dsimp [pipelinedRelayCode]
  have hdiv : (subblockIdx hLk s.succ t).val / k = s.val + 1 :=
    div_subblockIdx hk hLk s.succ t
  have hmod : (subblockIdx hLk s.succ t).val % k = t.val :=
    mod_subblockIdx hLk s.succ t
  have hs : 1 ≤ (subblockIdx hLk s.succ t).val / k ∧
      (subblockIdx hLk s.succ t).val / k - 1 < L := by
    rw [hdiv]
    exact ⟨Nat.le_add_left 1 s.val, by simp [s.isLt]⟩
  rw [dite_eq_left hs]
  congr 1
  · congr 1
    funext t'
    congr 1
    ext
    change ((subblockIdx hLk s.succ t).val / k - 1) * k + t'.val = s.val * k + t'.val
    rw [hdiv, Nat.add_sub_cancel]
  · exact Fin.ext hmod

/-- Per-message error bound for `pipelinedRelayCode`: across $L$ pipelined sub-blocks, each
sub-message traverses two $\mathrm{BSC}(1/4)$ links ($A \to Y_r$ and $X_r \to Z$), so by the union
bound over the $L$ sub-blocks and two hops,
`relayCodeWordError counterexampleRelayChannel C m ≤ 2 * L * maxBlockError bscQuarter C₀`. -/
theorem relayCodeWordError_pipelinedRelayCode_le {L k n M_A : ℕ} (hk : 0 < k)
    (hLk : (L + 1) * k ≤ n) (C₀ : ChannelBlockCode Bool Bool k M_A)
    (m : Fin (2 ^ n * M_A ^ L)) :
    relayCodeWordError counterexampleRelayChannel (pipelinedRelayCode hk hLk C₀) m ≤
      2 * (L : ℝ) * maxBlockError bscQuarter C₀ := by
  set C := pipelinedRelayCode hk hLk C₀
  set u : Fin L → Fin M_A := (pipelinedMsgEquiv n L M_A m).2
  let uHat : (Fin n → Bool) → Fin L → Fin M_A :=
    fun yr s ↦ C₀.decoder (yr ∘ subblockIdx hLk s.castSucc)
  let uHat2 : (Fin n → Bool) → Fin L → Fin M_A :=
    fun z s ↦ C₀.decoder (z ∘ subblockIdx hLk s.succ)
  rw [relayCodeWordError_counterexampleRelayChannel]
  have hinner_le : ∀ yr : Fin n → Bool,
      (∑ z : Fin n → Bool,
        if C.decoder (fun i ↦ ((C.sourceEncoder m i).2, z i)) ≠ some m then
          (dmcExtend n bscQuarter (C.relayTransmit yr) z).toReal
        else 0) ≤
      ∑ s : Fin L,
        ((if uHat yr s ≠ u s then (1 : ℝ) else 0) +
          maxBlockError bscQuarter C₀) := by
    intro yr
    have hpt : ∀ z : Fin n → Bool,
        (if C.decoder (fun i ↦ ((C.sourceEncoder m i).2, z i)) ≠ some m then
          (dmcExtend n bscQuarter (C.relayTransmit yr) z).toReal
        else 0) ≤
        ∑ s : Fin L,
          ((if uHat yr s ≠ u s then (1 : ℝ) else 0) *
              (dmcExtend n bscQuarter (C.relayTransmit yr) z).toReal +
            (if uHat2 z s ≠ uHat yr s then
              (dmcExtend n bscQuarter (C.relayTransmit yr) z).toReal
            else 0)) := by
      intro z
      let pz : ℝ := (dmcExtend n bscQuarter (C.relayTransmit yr) z).toReal
      have hpz : 0 ≤ pz := ENNReal.toReal_nonneg
      let term : Fin L → ℝ := fun s ↦
        (if uHat yr s ≠ u s then (1 : ℝ) else 0) * pz +
          (if uHat2 z s ≠ uHat yr s then pz else 0)
      have hterm_nonneg : ∀ s : Fin L, 0 ≤ term s := fun s ↦ by
        dsimp [term]
        refine add_nonneg (mul_nonneg (by split_ifs <;> norm_num) hpz) ?_
        by_cases h : uHat2 z s ≠ uHat yr s
        · rw [ite_eq_left h]; exact hpz
        · rw [ite_eq_right h]
      by_cases hdec : C.decoder (fun i ↦ ((C.sourceEncoder m i).2, z i)) ≠ some m
      · rw [ite_eq_left hdec]
        have hex : ∃ s : Fin L, uHat2 z s ≠ u s := by
          by_contra hall
          push Not at hall
          apply hdec
          dsimp [C, pipelinedRelayCode]
          congr 1
          apply (pipelinedMsgEquiv n L M_A).injective
          rw [Equiv.apply_symm_apply]
          exact Prod.ext rfl (funext hall)
        rcases hex with ⟨s₀, hs₀⟩
        have hs₀_le : pz ≤ term s₀ := by
          dsimp [term]
          by_cases h1 : uHat yr s₀ ≠ u s₀
          · rw [ite_eq_left h1, one_mul]
            by_cases h2 : uHat2 z s₀ ≠ uHat yr s₀ <;>
              [rw [ite_eq_left h2]; rw [ite_eq_right h2]] <;> linarith
          · push Not at h1
            have h2 : uHat2 z s₀ ≠ uHat yr s₀ := fun h ↦ hs₀ (h.trans h1)
            rw [ite_eq_right (not_not.mpr h1), zero_mul, zero_add, ite_eq_left h2]
        exact hs₀_le.trans
          (Finset.single_le_sum (f := term) (fun s _ ↦ hterm_nonneg s) (Finset.mem_univ s₀))
      · rw [ite_eq_right hdec]
        exact Finset.sum_nonneg fun s _ ↦ hterm_nonneg s
    refine (Finset.sum_le_sum fun z _ ↦ hpt z).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      (dmcExtend n bscQuarter (C.relayTransmit yr)).sum_toReal_eq_one, mul_one]
    have hhop2 : (∑ z : Fin n → Bool,
        if uHat2 z s ≠ uHat yr s then
          (dmcExtend n bscQuarter (C.relayTransmit yr) z).toReal
        else 0) = codeWordError bscQuarter C₀ (uHat yr s) :=
      sum_dmcExtend_subblock_error bscQuarter C₀ (C.relayTransmit yr)
        (subblockIdx hLk s.succ) (subblockIdx_injective hLk s.succ) (uHat yr s)
        (pipelinedRelayCode_relayTransmit_subblock hk hLk C₀ yr s)
    rw [hhop2]
    linarith [codeWordError_le_maxBlockError bscQuarter C₀ (uHat yr s)]
  calc ∑ yr : Fin n → Bool,
        (dmcExtend n bscQuarter (fun i ↦ (C.sourceEncoder m i).1) yr).toReal *
          ∑ z : Fin n → Bool,
            (if C.decoder (fun i ↦ ((C.sourceEncoder m i).2, z i)) ≠ some m then
              (dmcExtend n bscQuarter (C.relayTransmit yr) z).toReal
            else 0)
      ≤ ∑ yr : Fin n → Bool,
          (dmcExtend n bscQuarter (fun i ↦ (C.sourceEncoder m i).1) yr).toReal *
            ∑ s : Fin L,
              ((if uHat yr s ≠ u s then (1 : ℝ) else 0) +
                maxBlockError bscQuarter C₀) :=
        Finset.sum_le_sum fun yr _ ↦ mul_le_mul_of_nonneg_left (hinner_le yr) ENNReal.toReal_nonneg
    _ = ∑ s : Fin L,
          ((∑ yr : Fin n → Bool,
              if uHat yr s ≠ u s then
                (dmcExtend n bscQuarter (fun i ↦ (C.sourceEncoder m i).1) yr).toReal
              else 0) +
            maxBlockError bscQuarter C₀) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          (dmcExtend n bscQuarter (fun i ↦ (C.sourceEncoder m i).1)).sum_toReal_eq_one, one_mul]
        congr 1
        refine Finset.sum_congr rfl fun yr _ ↦ ?_
        split_ifs <;> ring
    _ ≤ ∑ _s : Fin L, (maxBlockError bscQuarter C₀ + maxBlockError bscQuarter C₀) := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        have hhop1 : (∑ yr : Fin n → Bool,
            if uHat yr s ≠ u s then
              (dmcExtend n bscQuarter (fun i ↦ (C.sourceEncoder m i).1) yr).toReal
            else 0) = codeWordError bscQuarter C₀ (u s) :=
          sum_dmcExtend_subblock_error bscQuarter C₀ (fun i ↦ (C.sourceEncoder m i).1)
            (subblockIdx hLk s.castSucc) (subblockIdx_injective hLk s.castSucc) (u s)
            (pipelinedRelayCode_sourceEncoder_fst_subblock hk hLk C₀ m s)
        rw [hhop1]
        linarith [codeWordError_le_maxBlockError bscQuarter C₀ (u s)]
    _ = 2 * (L : ℝ) * maxBlockError bscQuarter C₀ := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ring

/-- Average block decoding error bound for `pipelinedRelayCode`:
`relayAvgBlockError counterexampleRelayChannel C ≤ 2 * L * maxBlockError bscQuarter C₀`. -/
theorem relayAvgBlockError_pipelinedRelayCode_le {L k n M_A : ℕ} (hk : 0 < k) (hM_A : 1 ≤ M_A)
    (hLk : (L + 1) * k ≤ n) (C₀ : ChannelBlockCode Bool Bool k M_A) :
    relayAvgBlockError counterexampleRelayChannel (pipelinedRelayCode hk hLk C₀) ≤
      2 * (L : ℝ) * maxBlockError bscQuarter C₀ := by
  have hM_pos : 0 < 2 ^ n * M_A ^ L :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hM_A)
  rw [relayAvgBlockError_def, div_le_iff₀ (Nat.cast_pos.mpr hM_pos)]
  calc ∑ m : Fin (2 ^ n * M_A ^ L),
        relayCodeWordError counterexampleRelayChannel (pipelinedRelayCode hk hLk C₀) m
      ≤ ∑ _m : Fin (2 ^ n * M_A ^ L), (2 * (L : ℝ) * maxBlockError bscQuarter C₀) :=
        Finset.sum_le_sum fun m _ ↦ relayCodeWordError_pipelinedRelayCode_le hk hLk C₀ m
    _ = 2 * (L : ℝ) * maxBlockError bscQuarter C₀ * ((2 ^ n * M_A ^ L : ℕ) : ℝ) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_comm]

private def recastRelayBlockCode {Xs Xr Yr Yd : Type*} {n M₁ M₂ : ℕ} (h : M₁ = M₂)
    (C : RelayBlockCode Xs Xr Yr Yd n M₁) : RelayBlockCode Xs Xr Yr Yd n M₂ :=
  h ▸ C

private lemma relayAvgBlockError_recastRelayBlockCode {Xs Xr Yr Yd : Type*}
    [Fintype Yr] [Fintype Yd] (W : DiscreteRelayChannel Xs Xr Yr Yd)
    {n M₁ M₂ : ℕ} (h : M₁ = M₂) (C : RelayBlockCode Xs Xr Yr Yd n M₁) :
    relayAvgBlockError W (recastRelayBlockCode h C) = relayAvgBlockError W C := by
  subst h; rfl

/-- For any number of active sub-blocks $L \ge 1$, any sub-rate $R_A \ge 0$ achievable under
maximum block error on `bscQuarter`, and any target rate $0 \le R < 1 + \frac{L}{L + 1} R_A$,
$R$ is an achievable rate for `counterexampleRelayChannel`. -/
theorem isAchievableRelayRate_counterexampleRelayChannel_of_pipelined {L : ℕ} (hL : 1 ≤ L)
    {R_A R : ℝ} (hRA : IsAchievableMaxRate bscQuarter R_A) (hR0 : 0 ≤ R)
    (hR_lt : R < 1 + (L : ℝ) / ((L : ℝ) + 1) * R_A) :
    IsAchievableRelayRate counterexampleRelayChannel R := by
  rcases hRA with ⟨hRA0, M_A, C_A, hMA_rate, hTend_A⟩
  have hL1_pos : 0 < L + 1 := by omega
  have hL1_real_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  set δ : ℝ := 1 + (L : ℝ) / ((L : ℝ) + 1) * R_A - R
  have hδ_pos : 0 < δ := sub_pos.mpr hR_lt
  let N₀ : ℕ := max (L + 1) (⌈(L : ℝ) * R_A / δ⌉₊ + 1)
  let k : ℕ → ℕ := fun n ↦ n / (L + 1)
  have hk_pos : ∀ n, N₀ ≤ n → 0 < k n := fun n hn ↦
    Nat.div_pos ((le_max_left _ _).trans hn) hL1_pos
  have hLk_le : ∀ n, (L + 1) * k n ≤ n := fun n ↦ by
    rw [mul_comm]; exact Nat.div_mul_le_self n (L + 1)
  let M : ℕ → ℕ := fun n ↦
    if N₀ ≤ n then 2 ^ n * (M_A (k n)) ^ L else max 1 ⌈(2 : ℝ) ^ ((n : ℝ) * R)⌉₊
  have hM_ge1 : ∀ n, 1 ≤ M n := fun n ↦ by
    dsimp [M]
    split_ifs with hn
    · exact Nat.mul_pos (Nat.pow_pos (by decide))
        (Nat.pow_pos (hMA_rate (k n) (hk_pos n hn)).1)
    · exact le_max_left 1 _
  have hM_eq : ∀ n, N₀ ≤ n → 2 ^ n * (M_A (k n)) ^ L = M n := fun n hn ↦ by
    dsimp [M]; rw [ite_eq_left hn]
  let C : ∀ n, RelayBlockCode (Bool × Bool) Bool Bool (Bool × Bool) n (M n) := fun n ↦
    if hn : N₀ ≤ n then
      recastRelayBlockCode (hM_eq n hn)
        (pipelinedRelayCode (hk_pos n hn) (hLk_le n) (C_A (k n)))
    else
      { sourceEncoder := fun _ _ ↦ (false, false)
        relayEncoder := fun _ _ ↦ false
        decoder := fun _ ↦ some ⟨0, hM_ge1 n⟩ }
  refine ⟨hR0, M, C, fun n hn1 ↦ ⟨hM_ge1 n, ?_⟩, ?_⟩
  · dsimp [M]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    split_ifs with hn
    · have hk1 : 1 ≤ k n := hk_pos n hn
      have hMA_pos : (0 : ℝ) < M_A (k n) := by exact_mod_cast (hMA_rate (k n) hk1).1
      have hMA_lb : R_A * (k n : ℝ) ≤ Real.logb 2 (M_A (k n)) :=
        (le_div_iff₀ (by exact_mod_cast hk1 : (0 : ℝ) < k n)).mp (hMA_rate (k n) hk1).2
      have hlog_prod : Real.logb 2 ((2 ^ n * (M_A (k n)) ^ L : ℕ) : ℝ) =
          (n : ℝ) + (L : ℝ) * Real.logb 2 (M_A (k n)) := by
        push_cast
        rw [Real.logb, Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, add_div, mul_div_cancel_right₀ _ hlog2.ne',
          mul_div_assoc, Real.logb]
      rw [hlog_prod, add_div, div_self hn_pos.ne']
      have hdiv_mod : (k n : ℝ) * ((L : ℝ) + 1) + ((n % (L + 1) : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.div_add_mod' n (L + 1)
      have hmod_lt : ((n % (L + 1) : ℕ) : ℝ) < (L : ℝ) + 1 := by
        exact_mod_cast Nat.mod_lt n hL1_pos
      have hkn_mul : (n : ℝ) - ((L : ℝ) + 1) ≤ (k n : ℝ) * ((L : ℝ) + 1) := by linarith
      have hkn_lb : ((n : ℝ) - ((L : ℝ) + 1)) / ((L : ℝ) + 1) ≤ (k n : ℝ) :=
        (div_le_iff₀ hL1_real_pos).mpr hkn_mul
      have hN0_gt : (L : ℝ) * R_A / δ < (n : ℝ) := by
        have h1 : ⌈(L : ℝ) * R_A / δ⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn
        have h2 : (⌈(L : ℝ) * R_A / δ⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
        linarith [Nat.le_ceil ((L : ℝ) * R_A / δ)]
      have hδn : (L : ℝ) * R_A < (n : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN0_gt
      have hstep1 : (L : ℝ) * (R_A * (k n : ℝ)) ≤ (L : ℝ) * Real.logb 2 (M_A (k n)) :=
        mul_le_mul_of_nonneg_left hMA_lb (Nat.cast_nonneg L)
      have hstep2 : (L : ℝ) * (R_A * (((n : ℝ) - ((L : ℝ) + 1)) / ((L : ℝ) + 1))) ≤
          (L : ℝ) * (R_A * (k n : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkn_lb hRA0) (Nat.cast_nonneg L)
      have hstep3 : R ≤
          1 + ((L : ℝ) * (R_A * (((n : ℝ) - ((L : ℝ) + 1)) / ((L : ℝ) + 1)))) / (n : ℝ) := by
        have hEq :
            1 + ((L : ℝ) * (R_A * (((n : ℝ) - ((L : ℝ) + 1)) / ((L : ℝ) + 1)))) / (n : ℝ) =
              1 + (L : ℝ) / ((L : ℝ) + 1) * R_A - (L : ℝ) * R_A / (n : ℝ) := by
          field_simp [hn_pos.ne', hL1_real_pos.ne']
          ring
        have hlt_div : (L : ℝ) * R_A / (n : ℝ) < δ :=
          (div_lt_iff₀ hn_pos).mpr (by linarith)
        dsimp [δ] at hlt_div
        linarith
      exact hstep3.trans
        (add_le_add le_rfl (div_le_div_of_nonneg_right (hstep2.trans hstep1) hn_pos.le))
    · have hpow_le : (2 : ℝ) ^ ((n : ℝ) * R) ≤
          ((max 1 ⌈(2 : ℝ) ^ ((n : ℝ) * R)⌉₊ : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
      have hlog_le := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hpow_le
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog_le
      have hlogb_le : (n : ℝ) * R ≤
          Real.logb 2 ((max 1 ⌈(2 : ℝ) ^ ((n : ℝ) * R)⌉₊ : ℕ) : ℝ) := by
        rw [Real.logb]; exact (le_div_iff₀ hlog2).mpr hlog_le
      exact (le_div_iff₀ hn_pos).mpr (by linarith)
  · have hk_tend : Filter.Tendsto k Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦
        ⟨b * (L + 1), fun n hn ↦ (Nat.le_div_iff_mul_le hL1_pos).mpr hn⟩
    have hBound_tend : Filter.Tendsto
        (fun n ↦ 2 * (L : ℝ) * maxBlockError bscQuarter (C_A (k n)))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := 2 * (L : ℝ))).mul (hTend_A.comp hk_tend)
    refine squeeze_zero' ?_ ?_ hBound_tend
    · filter_upwards with n
      exact relayAvgBlockError_nonneg counterexampleRelayChannel (C n)
    · filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
      have hC_eq : relayAvgBlockError counterexampleRelayChannel (C n) =
          relayAvgBlockError counterexampleRelayChannel
            (pipelinedRelayCode (hk_pos n hn) (hLk_le n) (C_A (k n))) := by
        dsimp [C]
        rw [dite_eq_left hn, relayAvgBlockError_recastRelayBlockCode]
      rw [hC_eq]
      exact relayAvgBlockError_pipelinedRelayCode_le (hk_pos n hn)
        (hMA_rate (k n) (hk_pos n hn)).1 (hLk_le n) (C_A (k n))

/-- Every rate $0 \le R < 2 - h_2(1/4)$ is achievable for `counterexampleRelayChannel`
(Section 3.2, lines 287–289). -/
theorem isAchievableRelayRate_counterexampleRelayChannel_of_lt {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < 2 - binaryEntropyQuarter) :
    IsAchievableRelayRate counterexampleRelayChannel R := by
  have hC_pos : 0 < 1 - binaryEntropyQuarter := one_sub_binaryEntropyQuarter_pos
  set R_A : ℝ := max ((1 - binaryEntropyQuarter) / 2) ((R - 1 + (1 - binaryEntropyQuarter)) / 2)
  have hRA_pos : 0 < R_A := lt_of_lt_of_le (half_pos hC_pos) (le_max_left _ _)
  have hRA_lt : R_A < 1 - binaryEntropyQuarter :=
    max_lt (half_lt_self hC_pos) (by linarith)
  have hRA_gt : R - 1 < R_A :=
    lt_of_lt_of_le (by linarith : R - 1 < (R - 1 + (1 - binaryEntropyQuarter)) / 2)
      (le_max_right _ _)
  have hRA_ach : IsAchievableMaxRate bscQuarter R_A := by
    refine isAchievableMaxRate_of_lt_infoCapacity hRA_pos.le ?_
    rwa [infoCapacity_bscQuarter]
  set gap : ℝ := R_A - (R - 1)
  have hgap_pos : 0 < gap := sub_pos.mpr hRA_gt
  let L : ℕ := max 1 (⌈R_A / gap⌉₊ + 1)
  have hL1 : 1 ≤ L := le_max_left 1 _
  have hL_gt : R_A / gap < (L : ℝ) := by
    have h1 : ⌈R_A / gap⌉₊ + 1 ≤ L := le_max_right 1 _
    have h2 : (⌈R_A / gap⌉₊ : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (R_A / gap)]
  have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hR_lt_pipe : R < 1 + (L : ℝ) / ((L : ℝ) + 1) * R_A := by
    have h1 : R_A < (L : ℝ) * gap := (div_lt_iff₀ hgap_pos).mp hL_gt
    have h2 : R_A < ((L : ℝ) + 1) * gap := by linarith
    have h3 : (R - 1) * ((L : ℝ) + 1) < (L : ℝ) * R_A := by
      dsimp [gap] at h2; nlinarith
    have h4 : R - 1 < (L : ℝ) / ((L : ℝ) + 1) * R_A := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hL1_pos]; linarith
    linarith
  exact isAchievableRelayRate_counterexampleRelayChannel_of_pipelined hL1 hRA_ach hR0 hR_lt_pipe

/-- **Lemma 1 of `arXiv:2609.18727v1`** (Section 3.2, lines 283–285):
the operational capacity of the counterexample relay channel $\mathcal R$ satisfies
$$C(\mathcal R) \ge 2 - h_2(1/4).$$ -/
theorem two_sub_binaryEntropyQuarter_le_relayCapacity_counterexample :
    2 - binaryEntropyQuarter ≤ relayCapacity counterexampleRelayChannel := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  let R : ℝ := max 0 r
  have hR0 : 0 ≤ R := le_max_left 0 r
  have hR_lt : R < 2 - binaryEntropyQuarter :=
    max_lt (by linarith [binaryEntropyQuarter_lt_one]) hr
  rw [relayCapacity_def]
  exact (le_max_right 0 r).trans
    (le_csSup (bddAbove_isAchievableRelayRate counterexampleRelayChannel)
      (isAchievableRelayRate_counterexampleRelayChannel_of_lt hR0 hR_lt))

end Papers.arxiv_2609_18727

end
