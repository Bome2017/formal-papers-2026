module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuche Wang, Adarsh Barik, Vincent Y. F.
   Tan, "Bandit Convex Optimization with Gradient Prediction Adaptivity", arXiv:2605.22191 (v1),
   https://arxiv.org/abs/2605.22191v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.OnlineRegret.OptimisticHedge
public import Papers.arxiv_2605_22191.Dynamic
public import Papers.arxiv_2605_22191.EpochLyapunov

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Convex.Combination
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Auxiliary Constructions and Anytime Rollout for `TP-VR-Opt++`

This module formalizes the geometric expert step-size grid, non-uniform inverse-quadratic prior,
Optimistic Hedge meta-regret wrapper (`lem:optimistic-hedge-geometric`), epoch path-length
subadditivity, and causal horizon-free anytime `TP-VR-Opt++` rollout (`alg:tp-vr-opt-pp`) for
`arXiv:2605.22191v1`.

## Main declarations

- `Papers.arxiv_2605_22191.metaBaseStep`, `Papers.arxiv_2605_22191.metaNumExperts`,
  `Papers.arxiv_2605_22191.metaLearnRate`, `Papers.arxiv_2605_22191.metaExpertStep`,
  `Papers.arxiv_2605_22191.metaPriorWeight`, `Papers.arxiv_2605_22191.metaPrior`:
  geometric expert grid and non-uniform meta-prior of `TP-VR-Opt++`.
- `Papers.arxiv_2605_22191.lem_optimistic_hedge_geometric`,
  `Papers.arxiv_2605_22191.meta_optimistic_hedge_regret_le`: Optimistic Hedge regret bounds on
  bounded Euclidean expert predictions.
- `Papers.arxiv_2605_22191.finsetPathLength`,
  `Papers.arxiv_2605_22191.sum_finsetPathLength_phaseEpochRounds_le`,
  `Papers.arxiv_2605_22191.sum_finsetPathLength_phaseRounds_le`: epoch and phase path-length
  subadditivity.
- `Papers.arxiv_2605_22191.MetaPhaseState`, `Papers.arxiv_2605_22191.metaPhaseStep`,
  `Papers.arxiv_2605_22191.tpvrOptPPCenter`, `Papers.arxiv_2605_22191.tpvrOptPPDelta`,
  `Papers.arxiv_2605_22191.tpvrOptPPPlay`, `Papers.arxiv_2605_22191.tpvrOptPPGrad`:
  causal anytime `TP-VR-Opt++` rollout and filtration measurability.

## Source correspondence

Corresponds to `arXiv:2605.22191v1`:
- Algorithm `alg:tp-vr-opt-pp` (`implications.tex` lines 81–116): `metaBaseStep`,
  `metaNumExperts`, `metaLearnRate`, `metaExpertStep`, `metaPrior`, `metaPhaseStep`,
  `tpvrOptPPCenter`, `tpvrOptPPPlay`, `tpvrOptPPGrad`.
- Epoch Path-length definition (`app_implications.tex` lines 69–75): `finsetPathLength`.
- Lemma `lem:optimistic-hedge-geometric` (`app_implications.tex` lines 77–88):
  `lem_optimistic_hedge_geometric`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_22191

/-! ### Geometric Expert Grid, Non-Uniform Prior, and `lem:optimistic-hedge-geometric` -/

section MetaGridAndPrior

/-- Base expert step size `η_0 = D / √(16 d S)` for an epoch with sensitivity budget `S`. -/
def metaBaseStep (D : ℝ) (d : ℕ) (S : ℝ) : ℝ :=
  D / Real.sqrt (16 * (d : ℝ) * S)

lemma metaBaseStep_def :
    metaBaseStep = fun (D : ℝ) (d : ℕ) (S : ℝ) ↦ D / Real.sqrt (16 * (d : ℝ) * S) := by rfl

@[simp] lemma metaBaseStep_apply (D : ℝ) (d : ℕ) (S : ℝ) :
    metaBaseStep D d S = D / Real.sqrt (16 * (d : ℝ) * S) := by rfl

lemma metaBaseStep_pos {D S : ℝ} {d : ℕ} [NeZero d] (hD : 0 < D) (hS : 0 < S) :
    0 < metaBaseStep D d S := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  exact div_pos hD (Real.sqrt_pos.2 (by positivity))

lemma metaBaseStep_anti {D S₁ S₂ : ℝ} {d : ℕ} [NeZero d] (hD : 0 ≤ D) (hS₁ : 0 < S₁)
    (hS : S₁ ≤ S₂) : metaBaseStep D d S₂ ≤ metaBaseStep D d S₁ := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  exact div_le_div_of_nonneg_left hD (Real.sqrt_pos.2 (by positivity))
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hS (by positivity)))

/-- Number of geometric step-size experts `N = max 2 (⌈log₂(D H / η₀)⌉₊ + 1)` in an epoch. -/
def metaNumExperts (D : ℝ) (H : ℕ) (η₀ : ℝ) : ℕ :=
  max 2 (Int.toNat ⌈Real.log (D * (H : ℝ) / η₀) / Real.log 2⌉ + 1)

@[simp] lemma metaNumExperts_apply (D : ℝ) (H : ℕ) (η₀ : ℝ) :
    metaNumExperts D H η₀ =
      max 2 (Int.toNat ⌈Real.log (D * (H : ℝ) / η₀) / Real.log 2⌉ + 1) := by rfl

lemma two_le_metaNumExperts (D : ℝ) (H : ℕ) (η₀ : ℝ) : 2 ≤ metaNumExperts D H η₀ :=
  le_max_left 2 _

lemma one_le_metaNumExperts (D : ℝ) (H : ℕ) (η₀ : ℝ) : 1 ≤ metaNumExperts D H η₀ :=
  Nat.le_trans (by decide : 1 ≤ 2) (two_le_metaNumExperts D H η₀)

lemma log_metaNumExperts_pos (D : ℝ) (H : ℕ) (η₀ : ℝ) :
    0 < Real.log (metaNumExperts D H η₀) := by
  have h2 : (2 : ℝ) ≤ (metaNumExperts D H η₀ : ℝ) := by
    exact_mod_cast two_le_metaNumExperts D H η₀
  exact Real.log_pos (lt_of_lt_of_le one_lt_two h2)

lemma metaNumExperts_anti_step {D η₁ η₂ : ℝ} {H : ℕ} (hD : 0 < D) (hH : 1 ≤ H)
    (hη₂ : 0 < η₂) (hη : η₂ ≤ η₁) :
    metaNumExperts D H η₁ ≤ metaNumExperts D H η₂ := by
  rw [metaNumExperts_apply, metaNumExperts_apply]
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hq : D * (H : ℝ) / η₁ ≤ D * (H : ℝ) / η₂ :=
    div_le_div_of_nonneg_left (by positivity) hη₂ hη
  have hlog : Real.log (D * (H : ℝ) / η₁) / Real.log 2 ≤
      Real.log (D * (H : ℝ) / η₂) / Real.log 2 :=
    div_le_div_of_nonneg_right
      (Real.log_le_log (div_pos (mul_pos hD hH') (lt_of_lt_of_le hη₂ hη)) hq)
      (Real.log_pos one_lt_two).le
  exact max_le_max_left 2 (Nat.add_le_add_right (Int.toNat_le_toNat (Int.ceil_mono hlog)) 1)

lemma metaNumExperts_mono_len {D η₀ : ℝ} {H₁ H₂ : ℕ} (hD : 0 < D) (hH₁ : 1 ≤ H₁)
    (hH : H₁ ≤ H₂) (hη₀ : 0 < η₀) :
    metaNumExperts D H₁ η₀ ≤ metaNumExperts D H₂ η₀ := by
  rw [metaNumExperts_apply, metaNumExperts_apply]
  have hH₁' : (0 : ℝ) < H₁ := by exact_mod_cast hH₁
  have hHle : (H₁ : ℝ) ≤ H₂ := by exact_mod_cast hH
  have hq : D * (H₁ : ℝ) / η₀ ≤ D * (H₂ : ℝ) / η₀ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hHle hD.le) hη₀.le
  have hlog : Real.log (D * (H₁ : ℝ) / η₀) / Real.log 2 ≤
      Real.log (D * (H₂ : ℝ) / η₀) / Real.log 2 :=
    div_le_div_of_nonneg_right
      (Real.log_le_log (div_pos (mul_pos hD hH₁') hη₀) hq) (Real.log_pos one_lt_two).le
  exact max_le_max_left 2 (Nat.add_le_add_right (Int.toNat_le_toNat (Int.ceil_mono hlog)) 1)

lemma metaNumExperts_mono_budget {D S₁ S₂ : ℝ} {d H : ℕ} [NeZero d] (hD : 0 < D) (hH : 1 ≤ H)
    (hS₁ : 0 < S₁) (hS : S₁ ≤ S₂) :
    metaNumExperts D H (metaBaseStep D d S₁) ≤ metaNumExperts D H (metaBaseStep D d S₂) :=
  metaNumExperts_anti_step hD hH (metaBaseStep_pos hD (lt_of_lt_of_le hS₁ hS))
    (metaBaseStep_anti hD.le hS₁ hS)

/-- Upper bound `N ≤ log₂(4 H √(d S)) + 2` on `metaNumExperts` when `η₀ = metaBaseStep D d S`
and `1 ≤ d`, `1 ≤ H`, `1 ≤ S`. -/
lemma metaNumExperts_baseStep_le_log {D S : ℝ} {d H : ℕ} [NeZero d] (hD : 0 < D) (hH : 1 ≤ H)
    (hS : 1 ≤ S) :
    (metaNumExperts D H (metaBaseStep D d S) : ℝ) ≤
      Real.log (4 * (H : ℝ) * Real.sqrt ((d : ℝ) * S)) / Real.log 2 + 2 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le (n := d)
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hratio : D * (H : ℝ) / metaBaseStep D d S =
      4 * (H : ℝ) * Real.sqrt ((d : ℝ) * S) := by
    rw [metaBaseStep_apply, show 16 * (d : ℝ) * S = 4 ^ 2 * ((d : ℝ) * S) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    field_simp [hD.ne']
  set x : ℝ := Real.log (4 * (H : ℝ) * Real.sqrt ((d : ℝ) * S)) / Real.log 2
  have hdS1 : 1 ≤ Real.sqrt ((d : ℝ) * S) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
  have h4le : 4 ≤ 4 * (H : ℝ) * Real.sqrt ((d : ℝ) * S) := by nlinarith
  have hx0 : 0 ≤ x := div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos one_lt_two).le
  have hceil_nn : 0 ≤ ⌈x⌉ := Int.ceil_nonneg hx0
  have htonat : ((Int.toNat ⌈x⌉ : ℕ) : ℝ) ≤ x + 1 := by
    have hcast : ((Int.toNat ⌈x⌉ : ℕ) : ℝ) = (⌈x⌉ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hceil_nn
    rw [hcast]
    exact (Int.ceil_lt_add_one x).le
  rw [metaNumExperts_apply, hratio]
  change ((max 2 (Int.toNat ⌈x⌉ + 1) : ℕ) : ℝ) ≤ x + 2
  rw [Nat.cast_max, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  exact max_le (by linarith) (by linarith)

/-- Optimistic Hedge learning rate `ε = √(log N) / (D √(8 d S))` in `TP-VR-Opt++`. -/
def metaLearnRate (D : ℝ) (d N : ℕ) (S : ℝ) : ℝ :=
  Real.sqrt (Real.log N) / (D * Real.sqrt (8 * (d : ℝ) * S))

@[simp] lemma metaLearnRate_apply (D : ℝ) (d N : ℕ) (S : ℝ) :
    metaLearnRate D d N S = Real.sqrt (Real.log N) / (D * Real.sqrt (8 * (d : ℝ) * S)) := by rfl

lemma metaLearnRate_pos {D S : ℝ} {d N : ℕ} [NeZero d] (hD : 0 < D) (hN : 2 ≤ N) (hS : 0 < S) :
    0 < metaLearnRate D d N S := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 < Real.log N := Real.log_pos (lt_of_lt_of_le one_lt_two hN')
  exact div_pos (Real.sqrt_pos.2 hlog) (mul_pos hD (Real.sqrt_pos.2 (by positivity)))

/-- Geometric expert step size `η_i = 2^i η_0` for 0-based expert index `i`. -/
def metaExpertStep (η₀ : ℝ) (i : ℕ) : ℝ :=
  (2 : ℝ) ^ i * η₀

@[simp] lemma metaExpertStep_apply (η₀ : ℝ) (i : ℕ) :
    metaExpertStep η₀ i = (2 : ℝ) ^ i * η₀ := by rfl

lemma metaExpertStep_zero (η₀ : ℝ) : metaExpertStep η₀ 0 = η₀ := by simp

lemma metaExpertStep_succ (η₀ : ℝ) (i : ℕ) :
    metaExpertStep η₀ (i + 1) = 2 * metaExpertStep η₀ i := by
  simp [pow_succ']; ring

lemma metaExpertStep_pos {η₀ : ℝ} (hη₀ : 0 < η₀) (i : ℕ) : 0 < metaExpertStep η₀ i := by
  rw [metaExpertStep_apply]; positivity

/-- Grid upper-coverage property: the largest expert step size `η_{N-1} = 2^{N-1} η₀` is at least
`D * H` whenever `0 < D`, `1 ≤ H`, and `0 < η₀`. -/
lemma diam_mul_len_le_max_expertStep {D η₀ : ℝ} {H : ℕ} (hD : 0 < D) (hH : 1 ≤ H)
    (hη₀ : 0 < η₀) :
    D * (H : ℝ) ≤ metaExpertStep η₀ (metaNumExperts D H η₀ - 1) := by
  set N := metaNumExperts D H η₀
  have hN2 : 2 ≤ N := two_le_metaNumExperts D H η₀
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  set q : ℝ := D * (H : ℝ) / η₀
  have hq_pos : 0 < q := div_pos (mul_pos hD hH') hη₀
  have hq_pow : q ≤ (2 : ℝ) ^ (N - 1) := by
    rcases le_or_gt q 2 with hle2 | hgt2
    · have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (N - 1) :=
        pow_le_pow_right₀ one_le_two (by omega : 1 ≤ N - 1)
      linarith [pow_one (2 : ℝ)]
    · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      set x : ℝ := Real.log q / Real.log 2
      have hx_pos : 0 < x := div_pos (Real.log_pos (lt_trans one_lt_two hgt2)) hlog2
      set k : ℕ := Int.toNat ⌈x⌉
      have hk_le : k ≤ N - 1 := by
        have h1 : k + 1 ≤ N := le_max_right 2 (k + 1)
        omega
      have hcast : (k : ℝ) = (⌈x⌉ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (Int.ceil_nonneg hx_pos.le)
      have hx_le : x ≤ ((N - 1 : ℕ) : ℝ) :=
        (Int.le_ceil x).trans ((hcast.symm).le.trans (by exact_mod_cast hk_le))
      have hlog_le : Real.log q ≤ Real.log ((2 : ℝ) ^ (N - 1)) := by
        rw [Real.log_pow]
        exact (div_le_iff₀ hlog2).1 hx_le
      exact (Real.log_le_log_iff hq_pos (by positivity)).1 hlog_le
  calc D * (H : ℝ) = q * η₀ := by dsimp [q]; exact (div_mul_cancel₀ _ hη₀.ne').symm
    _ ≤ (2 : ℝ) ^ (N - 1) * η₀ := mul_le_mul_of_nonneg_right hq_pow hη₀.le
    _ = metaExpertStep η₀ (N - 1) := rfl

/-- Geometric grid bracketing: for any target step size `ηStar ∈ [η₀, η_{N-1}]` with `1 ≤ N`, some
expert `i : Fin N` satisfies `η_i ≤ ηStar ≤ 2 η_i`. -/
lemma exists_metaExpertStep_between {η₀ ηStar : ℝ} {N : ℕ} (hN : 1 ≤ N) (hη₀ : 0 < η₀)
    (hlo : η₀ ≤ ηStar) (hhi : ηStar ≤ metaExpertStep η₀ (N - 1)) :
    ∃ i : Fin N, metaExpertStep η₀ i ≤ ηStar ∧ ηStar ≤ 2 * metaExpertStep η₀ i := by
  classical
  have hex : ∃ k : ℕ, ηStar ≤ 2 * metaExpertStep η₀ k :=
    ⟨N - 1, hhi.trans (by linarith [metaExpertStep_pos hη₀ (N - 1)])⟩
  let k := Nat.find hex
  have hk_spec : ηStar ≤ 2 * metaExpertStep η₀ k := Nat.find_spec hex
  have hk_le : k ≤ N - 1 :=
    Nat.find_min' hex (hhi.trans (by linarith [metaExpertStep_pos hη₀ (N - 1)]))
  have hk_lt : k < N := by omega
  refine ⟨⟨k, hk_lt⟩, ?_, hk_spec⟩
  change metaExpertStep η₀ k ≤ ηStar
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · rw [hk0]; simpa using hlo
  · have hnot : ¬ (ηStar ≤ 2 * metaExpertStep η₀ (k - 1)) :=
      Nat.find_min hex (Nat.sub_lt hk_pos zero_lt_one)
    have hsucc : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
    rw [← hsucc, metaExpertStep_succ]
    linarith

/-- Non-uniform inverse-quadratic prior weight
`w_i = ((N + 1) / N) * (1 / ((i + 1) * (i + 2)))` on 0-based expert `i : Fin N`. -/
def metaPriorWeight (N : ℕ) (i : Fin N) : ℝ :=
  ((N : ℝ) + 1) / (N : ℝ) * (1 / (((i : ℕ) + 1 : ℝ) * ((i : ℕ) + 2 : ℝ)))

@[simp] lemma metaPriorWeight_apply (N : ℕ) (i : Fin N) :
    metaPriorWeight N i =
      ((N : ℝ) + 1) / (N : ℝ) * (1 / (((i : ℕ) + 1 : ℝ) * ((i : ℕ) + 2 : ℝ))) := by rfl

lemma metaPriorWeight_pos {N : ℕ} (i : Fin N) : 0 < metaPriorWeight N i := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.2 (Nat.zero_lt_of_lt i.isLt)
  rw [metaPriorWeight_apply]
  positivity

private lemma sum_inv_succ_mul_succ_two (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
      1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h3 : (n : ℝ) + 2 ≠ 0 := by positivity
      rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
      field_simp [h1, h3]
      ring

lemma sum_metaPriorWeight_eq_one {N : ℕ} (hN : 1 ≤ N) :
    ∑ i : Fin N, metaPriorWeight N i = 1 := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  simp_rw [metaPriorWeight_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ ((N : ℝ) + 1) / (N : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)))) N,
    ← Finset.mul_sum, sum_inv_succ_mul_succ_two]
  field_simp [hN_pos.ne', hN1_pos.ne']
  ring

lemma sum_ofReal_metaPriorWeight {N : ℕ} (hN : 1 ≤ N) :
    ∑ i : Fin N, ENNReal.ofReal (metaPriorWeight N i) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (metaPriorWeight_pos i).le,
    sum_metaPriorWeight_eq_one hN, ENNReal.ofReal_one]

/-- Non-uniform probability mass function `w_1` on `Fin N` with weights `metaPriorWeight N`. -/
def metaPrior (N : ℕ) (hN : 1 ≤ N) : PMF (Fin N) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (metaPriorWeight N i)) (sum_ofReal_metaPriorWeight hN)

@[simp] lemma metaPrior_apply (N : ℕ) (hN : 1 ≤ N) (i : Fin N) :
    metaPrior N hN i = ENNReal.ofReal (metaPriorWeight N i) := by
  unfold metaPrior; rw [PMF.ofFintype_apply]

lemma toReal_metaPrior_apply (N : ℕ) (hN : 1 ≤ N) (i : Fin N) :
    (metaPrior N hN i).toReal = metaPriorWeight N i := by
  rw [metaPrior_apply, ENNReal.toReal_ofReal (metaPriorWeight_pos i).le]

@[simp] lemma support_metaPrior (N : ℕ) (hN : 1 ≤ N) :
    (metaPrior N hN).support = Set.univ := by
  ext i
  simp only [PMF.mem_support_iff, metaPrior_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le,
    Set.mem_univ, iff_true]
  exact metaPriorWeight_pos i

/-- Exact reciprocal bound `1 / w_i ≤ N^2` on `metaPriorWeight N i`. -/
lemma one_div_metaPriorWeight_le_sq {N : ℕ} (i : Fin N) :
    1 / metaPriorWeight N i ≤ (N : ℝ) ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.zero_lt_of_lt i.isLt)
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hi1_pos : (0 : ℝ) < (i : ℕ) + 1 := by positivity
  have hi2_pos : (0 : ℝ) < (i : ℕ) + 2 := by positivity
  have hi1_le : ((i : ℕ) + 1 : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  have hi2_le : ((i : ℕ) + 2 : ℝ) ≤ (N : ℝ) + 1 := by linarith
  have heq : 1 / metaPriorWeight N i =
      (N : ℝ) * (((i : ℕ) + 1 : ℝ) * ((i : ℕ) + 2 : ℝ)) / ((N : ℝ) + 1) := by
    rw [metaPriorWeight_apply]
    field_simp [hN_pos.ne', hN1_pos.ne', hi1_pos.ne', hi2_pos.ne']
  rw [heq, div_le_iff₀ hN1_pos]
  have hprod : ((i : ℕ) + 1 : ℝ) * ((i : ℕ) + 2 : ℝ) ≤ (N : ℝ) * ((N : ℝ) + 1) :=
    mul_le_mul hi1_le hi2_le hi2_pos.le hN_pos.le
  nlinarith [mul_le_mul_of_nonneg_left hprod hN_pos.le]

/-- Logarithmic prior penalty bound `log(1 / w_i) ≤ 2 log N` for every expert `i : Fin N`. -/
lemma log_one_div_metaPrior_le {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    Real.log (1 / (metaPrior N hN i).toReal) ≤ 2 * Real.log N := by
  rw [toReal_metaPrior_apply]
  have hpos : 0 < 1 / metaPriorWeight N i := one_div_pos.2 (metaPriorWeight_pos i)
  calc Real.log (1 / metaPriorWeight N i)
      ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log hpos (one_div_metaPriorWeight_le_sq i)
    _ = 2 * Real.log N := by rw [Real.log_pow]; ring

/-- Optimistic Hedge regret bound on the simplex with bounded Euclidean linear losses
$\ell_{t,i} = \langle \hat{g}_t, y_{t,i} \rangle$ and hints
$M_{t,i} = \langle m_t, y_{t,i} \rangle$. -/
theorem lem_optimistic_hedge_geometric {E : Type*} [Fintype E] {d : ℕ}
    (w₁ : PMF E) (gHat m : ℕ → EuclideanSpace ℝ (Fin d))
    (y : ℕ → E → EuclideanSpace ℝ (Fin d)) {ε D : ℝ} (hε : 0 < ε) (hD : 0 ≤ D)
    (T : ℕ) (hy : ∀ t < T, ∀ i : E, ‖y t i‖ ≤ D) {iStar : E} (hiStar : iStar ∈ w₁.support) :
    let ℓ : ℕ → E → ℝ := fun t i ↦ ⟪gHat t, y t i⟫_ℝ
    let M : ℕ → E → ℝ := fun t i ↦ ⟪m t, y t i⟫_ℝ
    have _ : Nonempty E := ⟨iStar⟩
    (∀ t < T, (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |ℓ t i - M t i|)) ^ 2 ≤
        D ^ 2 * ‖gHat t - m t‖ ^ 2) ∧
      cumLearnerLoss ℓ (optimisticHedgeForecaster w₁ ℓ M ε) T - cumExpertLoss ℓ T iStar ≤
        Real.log (1 / (w₁ iStar).toReal) / ε +
          (ε / 2) * ∑ t ∈ Finset.range T,
            (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |ℓ t i - M t i|)) ^ 2 ∧
      ∑ t ∈ Finset.range T,
          ⟪gHat t, (∑ i : E, (optimisticHedgeForecaster w₁ ℓ M ε t i).toReal • y t i) -
            y t iStar⟫_ℝ ≤
        Real.log (1 / (w₁ iStar).toReal) / ε +
          (ε / 2) * D ^ 2 * ∑ t ∈ Finset.range T, ‖gHat t - m t‖ ^ 2 := by
  intro ℓ M _
  refine ⟨fun t ht ↦ ?_, optimistic_hedge_regret_pure_le w₁ ℓ M hε T hiStar,
    sum_optimisticHedge_inner_sub_le w₁ gHat m y hε T hy hiStar⟩
  have hsup_le : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |ℓ t i - M t i|) ≤
      ‖gHat t - m t‖ * D := Finset.sup'_le _ _ fun i _ ↦ by
    dsimp only [ℓ, M]; rw [← inner_sub_left]
    exact (abs_real_inner_le_norm (gHat t - m t) (y t i)).trans
      (mul_le_mul_of_nonneg_left (hy t ht i) (norm_nonneg _))
  have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |ℓ t i - M t i|) :=
    le_trans (abs_nonneg _) (Finset.le_sup' (fun i ↦ |ℓ t i - M t i|) (Finset.mem_univ iStar))
  have hprod_nn : 0 ≤ ‖gHat t - m t‖ * D := mul_nonneg (norm_nonneg _) hD
  calc (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |ℓ t i - M t i|)) ^ 2
      ≤ (‖gHat t - m t‖ * D) ^ 2 := sq_le_sq' (by linarith) hsup_le
    _ = D ^ 2 * ‖gHat t - m t‖ ^ 2 := by ring

/-- Epoch meta-regret bound under `metaPrior N` and `metaLearnRate D d N S`: whenever the
accumulated residual over `K` rounds is at most `8 * d * S`, the Optimistic Hedge inner-product
regret relative to any expert `iStar : Fin N` is at most `4 * D * √(8 d S log N)`. -/
lemma meta_optimistic_hedge_regret_le {d N : ℕ} [NeZero d] {D S : ℝ}
    (hD : 0 < D) (hN : 2 ≤ N) (hS : 0 < S)
    (gHat m : ℕ → EuclideanSpace ℝ (Fin d)) (y : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (hy : ∀ s < K, ∀ i : Fin N, ‖y s i‖ ≤ D)
    (hres : ∑ s ∈ Finset.range K, ‖gHat s - m s‖ ^ 2 ≤ 8 * (d : ℝ) * S) (iStar : Fin N) :
    let hN1 : 1 ≤ N := Nat.le_trans (by decide) hN
    let ε := metaLearnRate D d N S
    ∑ s ∈ Finset.range K,
        ⟪gHat s, (∑ i : Fin N,
          (optimisticHedgeForecaster (metaPrior N hN1)
            (fun r i' ↦ ⟪gHat r, y r i'⟫_ℝ) (fun r i' ↦ ⟪m r, y r i'⟫_ℝ) ε s i).toReal •
              y s i) - y s iStar⟫_ℝ ≤
      4 * D * Real.sqrt (8 * (d : ℝ) * S * Real.log N) := by
  intro hN1 ε
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog_pos : 0 < Real.log N := Real.log_pos (lt_of_lt_of_le one_lt_two hN')
  set V : ℝ := 8 * (d : ℝ) * S
  have hV_pos : 0 < V := by positivity
  have hε_pos : 0 < ε := metaLearnRate_pos hD hN hS
  have hbase := sum_optimisticHedge_inner_sub_le (metaPrior N hN1) gHat m y hε_pos K hy
    (by simp) (eStar := iStar)
  have hprior : Real.log (1 / (metaPrior N hN1 iStar).toReal) / ε ≤
      2 * D * Real.sqrt (V * Real.log N) := by
    have h1 := div_le_div_of_nonneg_right (log_one_div_metaPrior_le hN1 iStar) hε_pos.le
    refine h1.trans_eq ?_
    change (2 * Real.log N) / (Real.sqrt (Real.log N) / (D * Real.sqrt V)) = _
    have hsL : Real.sqrt (Real.log N) ≠ 0 := (Real.sqrt_pos.2 hlog_pos).ne'
    have hsV : Real.sqrt V ≠ 0 := (Real.sqrt_pos.2 hV_pos).ne'
    rw [Real.sqrt_mul hV_pos.le,
      show 2 * Real.log N = 2 * (Real.sqrt (Real.log N)) ^ 2 by rw [Real.sq_sqrt hlog_pos.le]]
    field_simp [hsL, hsV, hD.ne']
  have hquad : (ε / 2) * D ^ 2 * ∑ s ∈ Finset.range K, ‖gHat s - m s‖ ^ 2 ≤
      (1 / 2) * D * Real.sqrt (V * Real.log N) := by
    have h1 : (ε / 2) * D ^ 2 * ∑ s ∈ Finset.range K, ‖gHat s - m s‖ ^ 2 ≤
        (ε / 2) * D ^ 2 * V :=
      mul_le_mul_of_nonneg_left hres (by positivity)
    refine h1.trans_eq ?_
    change (Real.sqrt (Real.log N) / (D * Real.sqrt V) / 2) * D ^ 2 * V = _
    have hsV : Real.sqrt V ≠ 0 := (Real.sqrt_pos.2 hV_pos).ne'
    rw [Real.sqrt_mul hV_pos.le]
    field_simp [hsV, hD.ne']
    rw [Real.sq_sqrt hV_pos.le]
  have hnn : 0 ≤ D * Real.sqrt (V * Real.log N) := by positivity
  linarith

end MetaGridAndPrior

/-! ### Epoch Path-Length and Subadditivity (`app_implications.tex:69–75`) -/

section EpochPathLength

/-- Path length `P(J) = ∑_{t ∈ J \ {min J}} ‖u_t - u_{t-1}‖` of a comparator sequence `u` across a
finite index set `J : Finset ℕ`. -/
def finsetPathLength {d : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin d)) (J : Finset ℕ) : ℝ :=
  if h : J.Nonempty then ∑ t ∈ J.erase (J.min' h), ‖u t - u (t - 1)‖ else 0

lemma finsetPathLength_def {d : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin d)) (J : Finset ℕ) :
    finsetPathLength u J =
      if h : J.Nonempty then ∑ t ∈ J.erase (J.min' h), ‖u t - u (t - 1)‖ else 0 := by rfl

@[simp] lemma finsetPathLength_empty {d : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin d)) :
    finsetPathLength u ∅ = 0 := by simp [finsetPathLength]

lemma finsetPathLength_nonneg {d : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin d)) (J : Finset ℕ) :
    0 ≤ finsetPathLength u J := by
  rw [finsetPathLength_def]
  split_ifs with h
  · exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  · exact le_rfl

/-- On a contiguous interval `Finset.Ico lo hi`, `finsetPathLength` equals
`∑_{t ∈ Ico (lo + 1) hi} ‖u_t - u_{t-1}‖`. -/
lemma finsetPathLength_Ico {d : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin d)) (lo hi : ℕ) :
    finsetPathLength u (Finset.Ico lo hi) =
      ∑ t ∈ Finset.Ico (lo + 1) hi, ‖u t - u (t - 1)‖ := by
  rw [finsetPathLength_def]
  split_ifs with h
  · have hlt : lo < hi := Finset.nonempty_Ico.1 h
    have hmin : (Finset.Ico lo hi).min' h = lo := by
      refine le_antisymm (Finset.min'_le _ lo (Finset.mem_Ico.2 ⟨le_rfl, hlt⟩)) ?_
      exact (Finset.mem_Ico.1 (Finset.min'_mem (Finset.Ico lo hi) h)).1
    have herase : (Finset.Ico lo hi).erase lo = Finset.Ico (lo + 1) hi := by
      ext t; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
    rw [hmin, herase]
  · have hge : hi ≤ lo := not_lt.1 (mt Finset.nonempty_Ico.2 h)
    rw [Finset.Ico_eq_empty (by omega : ¬ lo + 1 < hi), Finset.sum_empty]

/-- Over `Finset.range T`, `finsetPathLength` coincides with `pathLength u T`. -/
lemma finsetPathLength_range {d : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    finsetPathLength u (Finset.range T) = pathLength u T := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [pathLength_zero]
  · rw [← Nat.Ico_zero_eq_range, finsetPathLength_Ico, zero_add, Finset.sum_Ico_eq_sum_range]
    change _ = ∑ t ∈ Finset.range (T - 1), ‖u (t + 1) - u t‖
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Nat.add_comm 1 t, Nat.add_sub_cancel]

/-- Interval monotonicity of `finsetPathLength`: if `Ico lo₂ hi₂ ⊆ Ico lo₁ hi₁`, then
`finsetPathLength u (Ico lo₂ hi₂) ≤ finsetPathLength u (Ico lo₁ hi₁)`. -/
lemma finsetPathLength_Ico_mono {d : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin d))
    {lo₁ hi₁ lo₂ hi₂ : ℕ} (hsub : Finset.Ico lo₂ hi₂ ⊆ Finset.Ico lo₁ hi₁) :
    finsetPathLength u (Finset.Ico lo₂ hi₂) ≤ finsetPathLength u (Finset.Ico lo₁ hi₁) := by
  rcases le_or_gt hi₂ lo₂ with hge | hlt
  · rw [Finset.Ico_eq_empty (by omega : ¬ lo₂ < hi₂), finsetPathLength_empty]
    exact finsetPathLength_nonneg u _
  · have hlo : lo₁ ≤ lo₂ := (Finset.mem_Ico.1 (hsub (Finset.mem_Ico.2 ⟨le_rfl, hlt⟩))).1
    have hm1 : lo₂ ≤ hi₂ - 1 := by omega
    have hm2 : hi₂ - 1 < hi₂ := by omega
    have hm := Finset.mem_Ico.1 (hsub (Finset.mem_Ico.2 ⟨hm1, hm2⟩))
    have hhi : hi₂ ≤ hi₁ := by omega
    rw [finsetPathLength_Ico, finsetPathLength_Ico]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico (Nat.add_le_add_right hlo 1) hhi) fun _ _ _ ↦ norm_nonneg _

/-- Prefix monotonicity: the path length over the good prefix `J_e^\circ` is at most the path
length over the full epoch `J_e`. -/
lemma finsetPathLength_goodRounds_le {α Ω : Type*} {d : ℕ}
    (step : ℕ → ℕ → α → Ω → (α × ℝ)) (Smin : ℝ) (d₀ a : ℕ) (s₀ : α) (b e : ℕ) (ω : Ω)
    (u : ℕ → EuclideanSpace ℝ (Fin d)) :
    finsetPathLength u (phaseEpochGoodRounds step Smin d₀ a s₀ b e ω) ≤
      finsetPathLength u (phaseEpochRounds step Smin d₀ a s₀ b e ω) := by
  rcases lt_or_ge b a with hba | hab
  · have hemp : phaseEpochGoodRounds step Smin d₀ a s₀ b e ω = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.2 fun t ht ↦ ?_
      have ht' := Finset.mem_Ico.1 (phaseEpochRounds_subset_Ico step Smin d₀ a s₀ b e ω
        (phaseEpochGoodRounds_subset step Smin d₀ a s₀ b e ω ht))
      omega
    rw [hemp, finsetPathLength_empty]; exact finsetPathLength_nonneg u _
  · obtain ⟨lo₁, hi₁, _, _, _, hJ⟩ := exists_Ico_eq_phaseEpochRounds step Smin d₀ a s₀ hab e ω
    obtain ⟨lo₂, hi₂, _, _, _, hJ₀⟩ :=
      exists_Ico_eq_phaseEpochGoodRounds step Smin d₀ a s₀ hab e ω
    have hsub : Finset.Ico lo₂ hi₂ ⊆ Finset.Ico lo₁ hi₁ := by
      rw [← hJ₀, ← hJ]; exact phaseEpochGoodRounds_subset step Smin d₀ a s₀ b e ω
    rw [hJ₀, hJ]
    exact finsetPathLength_Ico_mono u hsub

/-- Shrinking contraction for `finsetPathLength`: scaling `u` by `1 - α` (`0 ≤ α ≤ 1`) does not
increase path length on any `J : Finset ℕ`. -/
lemma finsetPathLength_smul_le {d : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (u : ℕ → EuclideanSpace ℝ (Fin d)) (J : Finset ℕ) :
    finsetPathLength (fun t ↦ (1 - α) • u t) J ≤ finsetPathLength u J := by
  rw [finsetPathLength_def, finsetPathLength_def]
  split_ifs with h
  · refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hα1)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  · exact le_rfl

/-- Diameter-times-length upper bound `finsetPathLength u (Ico lo hi) ≤ dom.D * H` whenever
`hi - lo ≤ H` and `u t ∈ dom.X` on `Finset.Ico lo hi`. -/
lemma finsetPathLength_Ico_le_diam_mul {d : ℕ} (dom : BcoDomain d)
    {u : ℕ → EuclideanSpace ℝ (Fin d)} {lo hi H : ℕ} (hH : hi - lo ≤ H)
    (hu : ∀ t ∈ Finset.Ico lo hi, u t ∈ dom.X) :
    finsetPathLength u (Finset.Ico lo hi) ≤ dom.D * (H : ℝ) := by
  rw [finsetPathLength_Ico]
  calc ∑ t ∈ Finset.Ico (lo + 1) hi, ‖u t - u (t - 1)‖
      ≤ ∑ _ ∈ Finset.Ico (lo + 1) hi, dom.D := Finset.sum_le_sum fun t ht ↦ by
          rw [Finset.mem_Ico] at ht
          exact dom.norm_sub_le_D (hu t (Finset.mem_Ico.2 ⟨by omega, ht.2⟩))
            (hu (t - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
    _ = ((hi - (lo + 1) : ℕ) : ℝ) * dom.D := by simp [nsmul_eq_mul]
    _ ≤ (H : ℝ) * dom.D :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : hi - (lo + 1) ≤ H)) dom.D_nonneg
    _ = dom.D * (H : ℝ) := mul_comm _ _

private lemma filter_pred_Ico_eq (lo hi : ℕ) :
    (Finset.Ico lo hi).filter (fun t ↦ 1 ≤ t ∧ t - 1 ∈ Finset.Ico lo hi) =
      Finset.Ico (lo + 1) hi := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_Ico]
  omega

private lemma sum_finsetPathLength_disjoint_Ico_le {d : ℕ}
    (u : ℕ → EuclideanSpace ℝ (Fin d)) (J : ℕ → Finset ℕ) (M a b : ℕ)
    (hdisj : Set.PairwiseDisjoint (Finset.range M : Set ℕ) J)
    (hIco : ∀ i ∈ Finset.range M, ∃ lo hi, J i = Finset.Ico lo hi ∧ J i ⊆ Finset.Ico a b) :
    ∑ i ∈ Finset.range M, finsetPathLength u (J i) ≤ finsetPathLength u (Finset.Ico a b) := by
  let F : ℕ → Finset ℕ := fun i ↦ (J i).filter (fun t ↦ 1 ≤ t ∧ t - 1 ∈ J i)
  have hF_sub : ∀ i, F i ⊆ J i := fun i ↦ Finset.filter_subset _ _
  have hF_disj : Set.PairwiseDisjoint (Finset.range M : Set ℕ) F :=
    fun i₁ hi₁ i₂ hi₂ hne ↦ (hdisj hi₁ hi₂ hne).mono (hF_sub i₁) (hF_sub i₂)
  have hrew : ∀ i ∈ Finset.range M,
      finsetPathLength u (J i) = ∑ t ∈ F i, ‖u t - u (t - 1)‖ := fun i hi ↦ by
    obtain ⟨lo, hi', heq, _⟩ := hIco i hi
    dsimp only [F]
    rw [heq, filter_pred_Ico_eq, finsetPathLength_Ico]
  have hbi_sub : (Finset.range M).biUnion F ⊆ Finset.Ico (a + 1) b := by
    rw [← filter_pred_Ico_eq a b]
    refine Finset.biUnion_subset.2 fun i hi t ht ↦ ?_
    obtain ⟨_, _, _, hsub⟩ := hIco i hi
    simp only [F, Finset.mem_filter] at ht ⊢
    exact ⟨hsub ht.1, ht.2.1, hsub ht.2.2⟩
  rw [Finset.sum_congr rfl hrew, ← Finset.sum_biUnion hF_disj, finsetPathLength_Ico]
  exact Finset.sum_le_sum_of_subset_of_nonneg hbi_sub fun _ _ _ ↦ norm_nonneg _

/-- Epoch-to-phase path-length subadditivity: summing `finsetPathLength u (J_e)` across epochs
`e < M` is at most `finsetPathLength u (Finset.Ico a b)`. -/
lemma sum_finsetPathLength_phaseEpochRounds_le {α Ω : Type*} {d : ℕ}
    (step : ℕ → ℕ → α → Ω → (α × ℝ)) (Smin : ℝ) (d₀ a : ℕ) (s₀ : α) (b M : ℕ) (ω : Ω)
    (u : ℕ → EuclideanSpace ℝ (Fin d)) :
    ∑ e ∈ Finset.range M, finsetPathLength u (phaseEpochRounds step Smin d₀ a s₀ b e ω) ≤
      finsetPathLength u (Finset.Ico a b) := by
  rcases lt_or_ge b a with hba | hab
  · have hemp : ∀ e, phaseEpochRounds step Smin d₀ a s₀ b e ω = ∅ := fun e ↦ by
      refine Finset.eq_empty_iff_forall_notMem.2 fun t ht ↦ ?_
      have ht' := Finset.mem_Ico.1 (phaseEpochRounds_subset_Ico step Smin d₀ a s₀ b e ω ht)
      omega
    simp [hemp, Finset.Ico_eq_empty (by omega : ¬ a < b)]
  · refine sum_finsetPathLength_disjoint_Ico_le u
      (fun e ↦ phaseEpochRounds step Smin d₀ a s₀ b e ω) M a b
      ((phaseEpochRounds_pairwiseDisjoint step Smin d₀ a s₀ b ω).subset (Set.subset_univ _))
      fun e _ ↦ ?_
    obtain ⟨lo, hi, _, _, _, hJ⟩ := exists_Ico_eq_phaseEpochRounds step Smin d₀ a s₀ hab e ω
    exact ⟨lo, hi, hJ, phaseEpochRounds_subset_Ico step Smin d₀ a s₀ b e ω⟩

/-- Phase-to-horizon path-length subadditivity: summing `finsetPathLength u (phaseRounds T k)`
across all phases `k < numPhases T` is at most `pathLength u T`. -/
lemma sum_finsetPathLength_phaseRounds_le {d : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∑ k ∈ Finset.range (numPhases T), finsetPathLength u (phaseRounds T k) ≤ pathLength u T := by
  conv_rhs => rw [← finsetPathLength_range, ← Nat.Ico_zero_eq_range]
  refine sum_finsetPathLength_disjoint_Ico_le u (phaseRounds T) (numPhases T) 0 T
    ((phaseRounds_pairwiseDisjoint T).subset (Set.subset_univ _)) fun k _ ↦ ?_
  refine ⟨phaseStart k, min T (phaseStart (k + 1)), phaseRounds_eq T k, ?_⟩
  rw [Nat.Ico_zero_eq_range]
  exact phaseRounds_subset_range T k

end EpochPathLength

/-! ### Horizon-Free Anytime `TP-VR-Opt++` Rollout (`alg:tp-vr-opt-pp`) -/

section MetaPhaseRollout

/-- Per-round internal state of the `TP-VR-Opt++` meta-learner within a time phase. -/
@[ext]
structure MetaPhaseState (d : ℕ) where
  /-- Aggregated center point `y_{t-1}` from the previous round (used as reset anchor). -/
  anchor : EuclideanSpace ℝ (Fin d)
  /-- Successor `e + 1` of the epoch active at the previous round (`0` before the phase starts). -/
  prevEpochSucc : ℕ
  /-- Per-expert auxiliary mirror points `y'_{t,i}` carried across rounds in an epoch. -/
  expertAux : ℕ → EuclideanSpace ℝ (Fin d)
  /-- Per-expert cumulative estimated linear losses carried across rounds in an epoch. -/
  cumLoss : ℕ → ℝ

/-- Canonical 4-tuple projection of `MetaPhaseState d`. -/
def MetaPhaseState.toTuple {d : ℕ} (s : MetaPhaseState d) :
    EuclideanSpace ℝ (Fin d) × ℕ × (ℕ → EuclideanSpace ℝ (Fin d)) × (ℕ → ℝ) :=
  (s.anchor, s.prevEpochSucc, s.expertAux, s.cumLoss)

/-- Product-induced measurable space on `MetaPhaseState d`. -/
scoped instance instMeasurableSpaceMetaPhaseState (d : ℕ) : MeasurableSpace (MetaPhaseState d) :=
  MeasurableSpace.comap MetaPhaseState.toTuple inferInstance

/-- Constant pre-phase initial state for `MetaPhaseState d`. -/
def metaInitState (d : ℕ) : MetaPhaseState d :=
  ⟨0, 0, fun _ ↦ 0, fun _ ↦ 0⟩

private lemma measurable_metaPhaseState_toTuple {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {st : Ω → MetaPhaseState d} (hst : Measurable[m] st) :
    Measurable[m] (fun ω ↦ (st ω).toTuple) := by
  let _ : MeasurableSpace Ω := m
  exact (Measurable.of_comap_le le_rfl).comp hst

private lemma measurable_metaPhaseState_anchor {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {st : Ω → MetaPhaseState d} (hst : Measurable[m] st) :
    Measurable[m] (fun ω ↦ (st ω).anchor) := by
  let _ : MeasurableSpace Ω := m
  exact (measurable_metaPhaseState_toTuple hst).fst

private lemma measurable_metaPhaseState_prevEpochSucc {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {st : Ω → MetaPhaseState d} (hst : Measurable[m] st) :
    Measurable[m] (fun ω ↦ (st ω).prevEpochSucc) := by
  let _ : MeasurableSpace Ω := m
  exact (measurable_metaPhaseState_toTuple hst).snd.fst

private lemma measurable_metaPhaseState_expertAux {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {st : Ω → MetaPhaseState d} (hst : Measurable[m] st) (i : ℕ) :
    Measurable[m] (fun ω ↦ (st ω).expertAux i) := by
  let _ : MeasurableSpace Ω := m
  exact (measurable_pi_apply i).comp (measurable_metaPhaseState_toTuple hst).snd.snd.fst

private lemma measurable_metaPhaseState_cumLoss {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {st : Ω → MetaPhaseState d} (hst : Measurable[m] st) (i : ℕ) :
    Measurable[m] (fun ω ↦ (st ω).cumLoss i) := by
  let _ : MeasurableSpace Ω := m
  exact (measurable_pi_apply i).comp (measurable_metaPhaseState_toTuple hst).snd.snd.snd

private lemma measurable_metaPhaseState_mk {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {anc : Ω → EuclideanSpace ℝ (Fin d)} {ep : Ω → ℕ}
    {aux : Ω → ℕ → EuclideanSpace ℝ (Fin d)} {cum : Ω → ℕ → ℝ}
    (hanc : Measurable[m] anc) (hep : Measurable[m] ep)
    (haux : ∀ i, Measurable[m] (fun ω ↦ aux ω i))
    (hcum : ∀ i, Measurable[m] (fun ω ↦ cum ω i)) :
    Measurable[m] (fun ω ↦ MetaPhaseState.mk (anc ω) (ep ω) (aux ω) (cum ω)) := by
  let _ : MeasurableSpace Ω := m
  have htuple : Measurable (fun ω ↦ (anc ω, ep ω, aux ω, cum ω)) :=
    hanc.prodMk (hep.prodMk ((measurable_pi_iff.2 haux).prodMk (measurable_pi_iff.2 hcum)))
  rw [measurable_iff_comap_le, instMeasurableSpaceMetaPhaseState, MeasurableSpace.comap_comp]
  exact htuple.comap_le

/-- Number of geometric experts `N` instantiated in epoch `e` of a phase with length budget `H`. -/
def metaEpochNumExperts {d : ℕ} (dom : BcoDomain d) (Smin : ℝ) (H e : ℕ) : ℕ :=
  metaNumExperts dom.D H (metaBaseStep dom.D d (phaseBudget Smin e))

lemma metaEpochNumExperts_def {d : ℕ} (dom : BcoDomain d) (Smin : ℝ) (H e : ℕ) :
    metaEpochNumExperts dom Smin H e =
      metaNumExperts dom.D H (metaBaseStep dom.D d (phaseBudget Smin e)) := by rfl

lemma two_le_metaEpochNumExperts {d : ℕ} (dom : BcoDomain d) (Smin : ℝ) (H e : ℕ) :
    2 ≤ metaEpochNumExperts dom Smin H e :=
  two_le_metaNumExperts _ _ _

lemma one_le_metaEpochNumExperts {d : ℕ} (dom : BcoDomain d) (Smin : ℝ) (H e : ℕ) :
    1 ≤ metaEpochNumExperts dom Smin H e :=
  one_le_metaNumExperts _ _ _

lemma metaEpochNumExperts_mono {d : ℕ} [NeZero d] (dom : BcoDomain d) {Smin : ℝ} (hSmin : 0 < Smin)
    {H₁ H₂ e₁ e₂ : ℕ} (hH₁ : 1 ≤ H₁) (hH : H₁ ≤ H₂) (he : e₁ ≤ e₂) :
    metaEpochNumExperts dom Smin H₁ e₁ ≤ metaEpochNumExperts dom Smin H₂ e₂ := by
  rw [metaEpochNumExperts_def, metaEpochNumExperts_def]
  exact (metaNumExperts_mono_len dom.D_pos hH₁ hH
    (metaBaseStep_pos dom.D_pos (phaseBudget_pos hSmin e₁))).trans
    (metaNumExperts_mono_budget dom.D_pos (hH₁.trans hH) (phaseBudget_pos hSmin e₁)
      (phaseBudget_mono hSmin.le he))

/-- Active auxiliary iterate `y'_{t,i} ∈ dom.shrunkSet (δ_e / dom.r)` of expert `i` at the start
of round `t` in epoch `e`. -/
def metaCurAux {Ω : Type*} {d : ℕ} (dom : BcoDomain d) (β Smin : ℝ) (H a : ℕ)
    (init : Ω → EuclideanSpace ℝ (Fin d)) (t e : ℕ) (st : MetaPhaseState d) (ω : Ω) (i : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  let δ := adaptiveDelta dom β H (phaseBudget Smin e)
  if t ≠ a ∧ st.prevEpochSucc = e + 1 then
    dom.projShrunk (δ / dom.r) (st.expertAux i)
  else
    dom.projShrunk (δ / dom.r) (if t = a then init ω else st.anchor)

lemma metaCurAux_def {Ω : Type*} {d : ℕ} (dom : BcoDomain d) (β Smin : ℝ) (H a : ℕ)
    (init : Ω → EuclideanSpace ℝ (Fin d)) (t e : ℕ) (st : MetaPhaseState d) (ω : Ω) (i : ℕ) :
    metaCurAux dom β Smin H a init t e st ω i =
      let δ := adaptiveDelta dom β H (phaseBudget Smin e)
      if t ≠ a ∧ st.prevEpochSucc = e + 1 then
        dom.projShrunk (δ / dom.r) (st.expertAux i)
      else
        dom.projShrunk (δ / dom.r) (if t = a then init ω else st.anchor) := by rfl

/-- Active cumulative linear loss of expert `i` at the start of round `t` in epoch `e`. -/
def metaCurCum {d : ℕ} (a t e : ℕ) (st : MetaPhaseState d) (i : ℕ) : ℝ :=
  if t ≠ a ∧ st.prevEpochSucc = e + 1 then st.cumLoss i else 0

/-- Predicted center `y_{t,i} = Π_{X_α}(y'_{t,i} - η_i m_t)` of expert `i` at round `t`. -/
def metaExpertCenter {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (m : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (β Smin : ℝ) (H a : ℕ)
    (init : Ω → EuclideanSpace ℝ (Fin d)) (t e : ℕ) (st : MetaPhaseState d) (ω : Ω) (i : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  let S := phaseBudget Smin e
  let δ := adaptiveDelta dom β H S
  let η₀ := metaBaseStep dom.D d S
  dom.projShrunk (δ / dom.r)
    (metaCurAux dom β Smin H a init t e st ω i - metaExpertStep η₀ i • m t ω)

lemma metaExpertCenter_def {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (m : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (β Smin : ℝ) (H a : ℕ)
    (init : Ω → EuclideanSpace ℝ (Fin d)) (t e : ℕ) (st : MetaPhaseState d) (ω : Ω) (i : ℕ) :
    metaExpertCenter dom m β Smin H a init t e st ω i =
      dom.projShrunk (adaptiveDelta dom β H (phaseBudget Smin e) / dom.r)
        (metaCurAux dom β Smin H a init t e st ω i -
          metaExpertStep (metaBaseStep dom.D d (phaseBudget Smin e)) i • m t ω) := by rfl

lemma metaExpertCenter_eq_metricProj {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (m : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (β Smin : ℝ) (H a : ℕ)
    (init : Ω → EuclideanSpace ℝ (Fin d)) (t e : ℕ) (st : MetaPhaseState d) (ω : Ω) (i : ℕ) :
    metaExpertCenter dom m β Smin H a init t e st ω i =
      Optimization.metricProj
        (dom.shrunkSet (adaptiveDelta dom β H (phaseBudget Smin e) / dom.r))
        (metaCurAux dom β Smin H a init t e st ω i -
          metaExpertStep (metaBaseStep dom.D d (phaseBudget Smin e)) i • m t ω) := by rfl

/-- Optimistic Hedge aggregation distribution `p_t : PMF (Fin N)` at round `t` in epoch `e`. -/
def metaRoundWeights {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (m : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (β Smin : ℝ) (H a : ℕ)
    (init : Ω → EuclideanSpace ℝ (Fin d)) (t e : ℕ) (st : MetaPhaseState d) (ω : Ω) :
    PMF (Fin (metaEpochNumExperts dom Smin H e)) :=
  let S := phaseBudget Smin e
  let N := metaEpochNumExperts dom Smin H e
  let ε := metaLearnRate dom.D d N S
  let wCur := gibbsUpdate (metaPrior N (one_le_metaEpochNumExperts dom Smin H e))
    (fun i : Fin N ↦ metaCurCum a t e st (i : ℕ)) ε
  gibbsUpdate wCur
    (fun i : Fin N ↦ ⟪m t ω, metaExpertCenter dom m β Smin H a init t e st ω (i : ℕ)⟫_ℝ) ε

/-- Aggregated center `y_t = ∑_{i=0}^{N-1} p_{t,i} y_{t,i}` played before sphere perturbation. -/
def metaRoundCenter {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (m : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (β Smin : ℝ) (H a : ℕ)
    (init : Ω → EuclideanSpace ℝ (Fin d)) (t e : ℕ) (st : MetaPhaseState d) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin (metaEpochNumExperts dom Smin H e),
    (metaRoundWeights dom m β Smin H a init t e st ω i).toReal •
      metaExpertCenter dom m β Smin H a init t e st ω (i : ℕ)

lemma metaRoundCenter_def {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (m : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (β Smin : ℝ) (H a : ℕ)
    (init : Ω → EuclideanSpace ℝ (Fin d)) (t e : ℕ) (st : MetaPhaseState d) (ω : Ω) :
    metaRoundCenter dom m β Smin H a init t e st ω =
      ∑ i : Fin (metaEpochNumExperts dom Smin H e),
        (metaRoundWeights dom m β Smin H a init t e st ω i).toReal •
          metaExpertCenter dom m β Smin H a init t e st ω (i : ℕ) := by rfl

/-- Per-round transition `step t e st ω = (nextState, ‖gHat_t - m_t‖^2)` of `TP-VR-Opt++` inside
a sensitivity-doubling phase rollout. -/
def metaPhaseStep {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (β Smin : ℝ) (H a : ℕ) (init : Ω → EuclideanSpace ℝ (Fin d))
    (t e : ℕ) (st : MetaPhaseState d) (ω : Ω) : MetaPhaseState d × ℝ :=
  let S := phaseBudget Smin e
  let N := metaEpochNumExperts dom Smin H e
  let δ := adaptiveDelta dom β H S
  let η₀ := metaBaseStep dom.D d S
  let y_t := metaRoundCenter dom m β Smin H a init t e st ω
  let gHat := tpvrGradEst d (f t) y_t (m t ω) (v t ω : EuclideanSpace ℝ (Fin d)) δ
  let nextAux : ℕ → EuclideanSpace ℝ (Fin d) := fun i ↦
    if i < N then
      dom.projShrunk (δ / dom.r)
        (metaCurAux dom β Smin H a init t e st ω i - metaExpertStep η₀ i • gHat)
    else 0
  let nextCum : ℕ → ℝ := fun i ↦
    if i < N then
      metaCurCum a t e st i + ⟪gHat, metaExpertCenter dom m β Smin H a init t e st ω i⟫_ℝ
    else 0
  (⟨y_t, e + 1, nextAux, nextCum⟩, ‖gHat - m t ω‖ ^ 2)

lemma metaCurAux_mem_shrunkSet {Ω : Type*} {d : ℕ} (dom : BcoDomain d) (β Smin : ℝ) (H a : ℕ)
    (init : Ω → EuclideanSpace ℝ (Fin d)) (t e : ℕ) (st : MetaPhaseState d) (ω : Ω) (i : ℕ) :
    metaCurAux dom β Smin H a init t e st ω i ∈
      dom.shrunkSet (adaptiveDelta dom β H (phaseBudget Smin e) / dom.r) := by
  unfold metaCurAux; dsimp only; split_ifs <;> exact dom.projShrunk_mem _ _

lemma metaExpertCenter_mem_shrunkSet {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (m : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (β Smin : ℝ) (H a : ℕ)
    (init : Ω → EuclideanSpace ℝ (Fin d)) (t e : ℕ) (st : MetaPhaseState d) (ω : Ω) (i : ℕ) :
    metaExpertCenter dom m β Smin H a init t e st ω i ∈
      dom.shrunkSet (adaptiveDelta dom β H (phaseBudget Smin e) / dom.r) :=
  dom.projShrunk_mem _ _

lemma norm_metaExpertCenter_le_D {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (m : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {β Smin : ℝ} (hβ : 0 ≤ β) (H a : ℕ)
    (init : Ω → EuclideanSpace ℝ (Fin d)) (t e : ℕ) (st : MetaPhaseState d) (ω : Ω) (i : ℕ) :
    ‖metaExpertCenter dom m β Smin H a init t e st ω i‖ ≤ dom.D := by
  have hδ0 : 0 ≤ adaptiveDelta dom β H (phaseBudget Smin e) := adaptiveDelta_nonneg dom hβ
  have hδr : adaptiveDelta dom β H (phaseBudget Smin e) ≤ dom.r := adaptiveDelta_le_r dom β H _
  exact dom.norm_le_D (dom.shrunkSet_subset_X (div_nonneg hδ0 dom.r_pos.le)
    ((div_le_one dom.r_pos).2 hδr)
    (metaExpertCenter_mem_shrunkSet dom m β Smin H a init t e st ω i))

/-- Convex-combination feasibility: `metaRoundCenter` always lies in
`dom.shrunkSet (adaptiveDelta dom β H (phaseBudget Smin e) / dom.r)`. -/
lemma metaRoundCenter_mem_shrunkSet {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (m : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (β Smin : ℝ) (H a : ℕ)
    (init : Ω → EuclideanSpace ℝ (Fin d)) (t e : ℕ) (st : MetaPhaseState d) (ω : Ω) :
    metaRoundCenter dom m β Smin H a init t e st ω ∈
      dom.shrunkSet (adaptiveDelta dom β H (phaseBudget Smin e) / dom.r) := by
  unfold metaRoundCenter
  exact (dom.shrunkSet_convex _).sum_mem (fun _ _ ↦ ENNReal.toReal_nonneg)
    (metaRoundWeights dom m β Smin H a init t e st ω).sum_toReal_eq_one
    fun i _ ↦ metaExpertCenter_mem_shrunkSet dom m β Smin H a init t e st ω (i : ℕ)

private lemma measurable_gibbsUpdate_toReal {Ω E : Type*} [Fintype E] {m : MeasurableSpace Ω}
    {w : Ω → PMF E} (hw : ∀ i : E, Measurable[m] (fun ω ↦ (w ω i).toReal))
    {g : Ω → E → ℝ} (hg : ∀ i : E, Measurable[m] (fun ω ↦ g ω i)) (ε : ℝ) (i : E) :
    Measurable[m] (fun ω ↦ (gibbsUpdate (w ω) (g ω) ε i).toReal) := by
  let _ : MeasurableSpace Ω := m
  have heq : (fun ω ↦ (gibbsUpdate (w ω) (g ω) ε i).toReal) = fun ω ↦
      ((w ω i).toReal * Real.exp (-ε * g ω i)) /
        ∑ j : E, (w ω j).toReal * Real.exp (-ε * g ω j) := by
    ext1 ω; rw [toReal_gibbsUpdate_apply, gibbsUpdateWeight_def]
  rw [heq]
  have hnum : ∀ j : E, Measurable (fun ω ↦ (w ω j).toReal * Real.exp (-ε * g ω j)) :=
    fun j ↦ (hw j).mul (Real.continuous_exp.measurable.comp ((hg j).const_mul (-ε)))
  exact (hnum i).div (Finset.measurable_sum Finset.univ fun j _ ↦ hnum j)

private lemma measurable_metaCurAux {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    (dom : BcoDomain d) (β Smin : ℝ) (H a : ℕ) {init : Ω → EuclideanSpace ℝ (Fin d)}
    (hinit : Measurable[m] init) (t e : ℕ) {st : Ω → MetaPhaseState d}
    (hst : Measurable[m] st) (i : ℕ) :
    Measurable[m] (fun ω ↦ metaCurAux dom β Smin H a init t e (st ω) ω i) := by
  let _ : MeasurableSpace Ω := m
  let α := adaptiveDelta dom β H (phaseBudget Smin e) / dom.r
  by_cases hta : t = a
  · have heq : (fun ω ↦ metaCurAux dom β Smin H a init t e (st ω) ω i) =
        fun ω ↦ dom.projShrunk α (init ω) := by
      ext1 ω; simp [metaCurAux, hta, α]
    rw [heq]; exact (dom.measurable_projShrunk α).comp hinit
  · have hset : MeasurableSet {ω | (st ω).prevEpochSucc = e + 1} :=
      (measurable_metaPhaseState_prevEpochSucc hst) (MeasurableSet.singleton (e + 1))
    have heq : (fun ω ↦ metaCurAux dom β Smin H a init t e (st ω) ω i) =
        Set.piecewise {ω | (st ω).prevEpochSucc = e + 1}
          (fun ω ↦ dom.projShrunk α ((st ω).expertAux i))
          (fun ω ↦ dom.projShrunk α (st ω).anchor) := by
      ext1 ω
      by_cases hep : (st ω).prevEpochSucc = e + 1 <;>
        simp [metaCurAux, Set.piecewise, hta, hep, α]
    rw [heq]
    exact Measurable.piecewise hset
      ((dom.measurable_projShrunk α).comp (measurable_metaPhaseState_expertAux hst i))
      ((dom.measurable_projShrunk α).comp (measurable_metaPhaseState_anchor hst))

private lemma measurable_metaCurCum {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    (a t e : ℕ) {st : Ω → MetaPhaseState d} (hst : Measurable[m] st) (i : ℕ) :
    Measurable[m] (fun ω ↦ metaCurCum a t e (st ω) i) := by
  let _ : MeasurableSpace Ω := m
  by_cases hta : t = a
  · have heq : (fun ω ↦ metaCurCum a t e (st ω) i) = fun _ ↦ 0 := by
      ext1 ω; simp [metaCurCum, hta]
    rw [heq]; exact measurable_const
  · have hset : MeasurableSet {ω | (st ω).prevEpochSucc = e + 1} :=
      (measurable_metaPhaseState_prevEpochSucc hst) (MeasurableSet.singleton (e + 1))
    have heq : (fun ω ↦ metaCurCum a t e (st ω) i) =
        Set.piecewise {ω | (st ω).prevEpochSucc = e + 1}
          (fun ω ↦ (st ω).cumLoss i) (fun _ ↦ 0) := by
      ext1 ω
      by_cases hep : (st ω).prevEpochSucc = e + 1 <;>
        simp [metaCurCum, Set.piecewise, hta, hep]
    rw [heq]
    exact Measurable.piecewise hset (measurable_metaPhaseState_cumLoss hst i) measurable_const

lemma measurable_metaExpertCenter {Ω : Type*} {mF : MeasurableSpace Ω} {d : ℕ}
    (dom : BcoDomain d) {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (β Smin : ℝ) (H a : ℕ)
    {init : Ω → EuclideanSpace ℝ (Fin d)} (hinit : Measurable[mF] init) (t e : ℕ)
    (hm : Measurable[mF] (m t)) {st : Ω → MetaPhaseState d} (hst : Measurable[mF] st) (i : ℕ) :
    Measurable[mF] (fun ω ↦ metaExpertCenter dom m β Smin H a init t e (st ω) ω i) := by
  let _ : MeasurableSpace Ω := mF
  let c : ℝ := metaExpertStep (metaBaseStep dom.D d (phaseBudget Smin e)) i
  have hsmul : Measurable (fun ω ↦ c • m t ω) := (measurable_const (a := c)).smul hm
  unfold metaExpertCenter
  exact (dom.measurable_projShrunk _).comp
    ((measurable_metaCurAux dom β Smin H a hinit t e hst i).sub hsmul)

lemma measurable_metaRoundCenter {Ω : Type*} {mF : MeasurableSpace Ω} {d : ℕ}
    (dom : BcoDomain d) {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (β Smin : ℝ) (H a : ℕ)
    {init : Ω → EuclideanSpace ℝ (Fin d)} (hinit : Measurable[mF] init) (t e : ℕ)
    (hm : Measurable[mF] (m t)) {st : Ω → MetaPhaseState d} (hst : Measurable[mF] st) :
    Measurable[mF] (fun ω ↦ metaRoundCenter dom m β Smin H a init t e (st ω) ω) := by
  let _ : MeasurableSpace Ω := mF
  let N := metaEpochNumExperts dom Smin H e
  let ε := metaLearnRate dom.D d N (phaseBudget Smin e)
  have hexp : ∀ i : Fin N, Measurable
      (fun ω ↦ metaExpertCenter dom m β Smin H a init t e (st ω) ω (i : ℕ)) :=
    fun i ↦ measurable_metaExpertCenter dom β Smin H a hinit t e hm hst (i : ℕ)
  have hwCur : ∀ i : Fin N, Measurable
      (fun ω ↦ (gibbsUpdate (metaPrior N (one_le_metaEpochNumExperts dom Smin H e))
        (fun j : Fin N ↦ metaCurCum a t e (st ω) (j : ℕ)) ε i).toReal) :=
    fun i ↦ measurable_gibbsUpdate_toReal (E := Fin N) (fun _ ↦ measurable_const)
      (fun j ↦ measurable_metaCurCum a t e hst (j : ℕ)) ε i
  have hp : ∀ i : Fin N,
      Measurable (fun ω ↦ (metaRoundWeights dom m β Smin H a init t e (st ω) ω i).toReal) :=
    fun i ↦ measurable_gibbsUpdate_toReal (E := Fin N) hwCur
      (fun j ↦ measurable_inner_of hm (hexp j)) ε i
  unfold metaRoundCenter
  exact Finset.measurable_sum Finset.univ fun i _ ↦ (hp i).smul (hexp i)

lemma measurable_metaPhaseStep_fst {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (F : Filtration ℕ mΩ) {d : ℕ} (dom : BcoDomain d)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ t, Measurable (f t))
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm : ∀ t, Measurable[F t] (m t))
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv : ∀ t, Measurable[F (t + 1)] (v t))
    (β Smin : ℝ) (H a : ℕ) {init : Ω → EuclideanSpace ℝ (Fin d)}
    (hinit : ∀ t ≥ a, Measurable[F t] init) :
    ∀ t ≥ a, ∀ e ≤ t - a, ∀ st : Ω → MetaPhaseState d, Measurable[F t] st →
      Measurable[F (t + 1)] (fun ω ↦ (metaPhaseStep dom f m v β Smin H a init t e (st ω) ω).1) := by
  intro t ha e _ st hst
  have hle : F t ≤ F (t + 1) := F.mono (Nat.le_succ t)
  have hy : Measurable[F (t + 1)] (fun ω ↦ metaRoundCenter dom m β Smin H a init t e (st ω) ω) :=
    (measurable_metaRoundCenter dom β Smin H a (hinit t ha) t e (hm t) hst).mono hle le_rfl
  have hm1 : Measurable[F (t + 1)] (m t) := (hm t).mono hle le_rfl
  have hg : Measurable[F (t + 1)] (fun ω ↦ tpvrGradEst d (f t)
      (metaRoundCenter dom m β Smin H a init t e (st ω) ω) (m t ω)
      (v t ω : EuclideanSpace ℝ (Fin d)) (adaptiveDelta dom β H (phaseBudget Smin e))) :=
    measurable_tpvrGradEst_of (f t) (hf t) hy hm1 (hv t) _
  let _ : MeasurableSpace Ω := F (t + 1)
  refine measurable_metaPhaseState_mk hy measurable_const (fun i ↦ ?_) (fun i ↦ ?_)
  · by_cases hi : i < metaEpochNumExperts dom Smin H e
    · simp only [hi, ↓reduceIte]
      let c : ℝ := metaExpertStep (metaBaseStep dom.D d (phaseBudget Smin e)) i
      have hsmul : Measurable (fun ω ↦ c • tpvrGradEst d (f t)
          (metaRoundCenter dom m β Smin H a init t e (st ω) ω) (m t ω)
          (v t ω : EuclideanSpace ℝ (Fin d)) (adaptiveDelta dom β H (phaseBudget Smin e))) :=
        (measurable_const (a := c)).smul hg
      have haux := (measurable_metaCurAux dom β Smin H a (hinit t ha) t e hst i).mono hle le_rfl
      exact (dom.measurable_projShrunk _).comp (haux.sub hsmul)
    · simp only [hi, ↓reduceIte]; exact measurable_const
  · by_cases hi : i < metaEpochNumExperts dom Smin H e
    · simp only [hi, ↓reduceIte]
      have hcum := (measurable_metaCurCum a t e hst i).mono hle le_rfl
      have hexp := (measurable_metaExpertCenter dom β Smin H a (hinit t ha) t e (hm t) hst i).mono
        hle le_rfl
      exact hcum.add (measurable_inner_of hg hexp)
    · simp only [hi, ↓reduceIte]; exact measurable_const

lemma measurable_metaPhaseStep_snd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (F : Filtration ℕ mΩ) {d : ℕ} (dom : BcoDomain d)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ t, Measurable (f t))
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm : ∀ t, Measurable[F t] (m t))
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv : ∀ t, Measurable[F (t + 1)] (v t))
    (β Smin : ℝ) (H a : ℕ) {init : Ω → EuclideanSpace ℝ (Fin d)}
    (hinit : ∀ t ≥ a, Measurable[F t] init) :
    ∀ t ≥ a, ∀ e ≤ t - a, ∀ st : Ω → MetaPhaseState d, Measurable[F t] st →
      Measurable[F (t + 1)] (fun ω ↦ (metaPhaseStep dom f m v β Smin H a init t e (st ω) ω).2) := by
  intro t ha e _ st hst
  have hle : F t ≤ F (t + 1) := F.mono (Nat.le_succ t)
  have hy : Measurable[F (t + 1)] (fun ω ↦ metaRoundCenter dom m β Smin H a init t e (st ω) ω) :=
    (measurable_metaRoundCenter dom β Smin H a (hinit t ha) t e (hm t) hst).mono hle le_rfl
  have hm1 : Measurable[F (t + 1)] (m t) := (hm t).mono hle le_rfl
  have hg : Measurable[F (t + 1)] (fun ω ↦ tpvrGradEst d (f t)
      (metaRoundCenter dom m β Smin H a init t e (st ω) ω) (m t ω)
      (v t ω : EuclideanSpace ℝ (Fin d)) (adaptiveDelta dom β H (phaseBudget Smin e))) :=
    measurable_tpvrGradEst_of (f t) (hf t) hy hm1 (hv t) _
  let _ : MeasurableSpace Ω := F (t + 1)
  exact ((hg.sub hm1).norm).pow_const 2

private lemma gibbsUpdate_eq_hedgeForecaster {E : Type*} [Fintype E]
    (w₀ : PMF E) (g : E → ℝ) (ℓ : ℕ → E → ℝ) (ε : ℝ) (s : ℕ)
    (hg : ∀ i : E, g i = cumExpertLoss ℓ s i) :
    gibbsUpdate w₀ g ε = hedgeForecaster w₀ ℓ ε s := by
  ext i
  rw [gibbsUpdate_apply, hedgeForecaster_apply, gibbsUpdateWeight_def, hedgeWeight_def]
  simp_rw [hg]

/-- Equivalence of `metaCurCum`, `metaRoundWeights`, and `metaCurAux` on any nonempty contiguous
good prefix `phaseEpochGoodRounds = Finset.Ico lo hi` with `OptimisticHedge` and projected OGD. -/
lemma metaGoodPrefix_equivalence {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (β Smin : ℝ) (H a b e : ℕ) (init : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω)
    {lo hi : ℕ} (hlohi : lo < hi)
    (hIco : phaseEpochGoodRounds (metaPhaseStep dom f m v β Smin H a init)
      Smin d a (metaInitState d) b e ω = Finset.Ico lo hi) :
    let step := metaPhaseStep dom f m v β Smin H a init
    let S := phaseBudget Smin e
    let N := metaEpochNumExperts dom Smin H e
    let δ := adaptiveDelta dom β H S
    let η₀ := metaBaseStep dom.D d S
    let ε := metaLearnRate dom.D d N S
    let st := fun t ↦ phaseRunState step Smin d a (metaInitState d) t ω
    let yExp : ℕ → Fin N → EuclideanSpace ℝ (Fin d) := fun s i ↦
      metaExpertCenter dom m β Smin H a init (lo + s) e (st (lo + s)) ω (i : ℕ)
    let gHatSeq : ℕ → EuclideanSpace ℝ (Fin d) := fun s ↦
      tpvrGradEst d (f (lo + s))
        (metaRoundCenter dom m β Smin H a init (lo + s) e (st (lo + s)) ω)
        (m (lo + s) ω) (v (lo + s) ω : EuclideanSpace ℝ (Fin d)) δ
    let ℓ : ℕ → Fin N → ℝ := fun s i ↦ ⟪gHatSeq s, yExp s i⟫_ℝ
    let M : ℕ → Fin N → ℝ := fun s i ↦ ⟪m (lo + s) ω, yExp s i⟫_ℝ
    (∀ s < hi - lo, metaRoundWeights dom m β Smin H a init (lo + s) e (st (lo + s)) ω =
      optimisticHedgeForecaster (metaPrior N (one_le_metaEpochNumExperts dom Smin H e))
        ℓ M ε s) ∧
    (∀ t ∈ Finset.Ico lo hi, ∀ i : Fin N,
      metaCurAux dom β Smin H a init (t + 1) e (st (t + 1)) ω (i : ℕ) =
        Optimization.metricProj (dom.shrunkSet (δ / dom.r))
          (metaCurAux dom β Smin H a init t e (st t) ω (i : ℕ) -
            metaExpertStep η₀ (i : ℕ) •
              tpvrGradEst d (f t) (metaRoundCenter dom m β Smin H a init t e (st t) ω)
                (m t ω) (v t ω : EuclideanSpace ℝ (Fin d)) δ)) := by
  intro step S N δ η₀ ε st yExp gHatSeq ℓ M
  have hlo_mem : lo ∈ phaseEpochGoodRounds step Smin d a (metaInitState d) b e ω := by
    rw [hIco, Finset.mem_Ico]; exact ⟨le_rfl, hlohi⟩
  have hlo_ep : lo ∈ phaseEpochRounds step Smin d a (metaInitState d) b e ω :=
    phaseEpochGoodRounds_subset step Smin d a (metaInitState d) b e ω hlo_mem
  have halo : a ≤ lo :=
    (mem_phaseEpochRounds step Smin d a (metaInitState d) b e ω lo).1 hlo_ep |>.1
  have hreset_lo : ¬ (lo ≠ a ∧ (st lo).prevEpochSucc = e + 1) := by
    rintro ⟨hne, hep_succ⟩
    have hlt_lo : a < lo := lt_of_le_of_ne halo hne.symm
    let m1 := lo - 1
    have hm1_a : a ≤ m1 := by omega
    have hm1_succ : m1 + 1 = lo := Nat.sub_add_cancel (by omega : 1 ≤ lo)
    have hst_lo : st lo = (step m1
        (phaseRunEpoch step Smin d a (metaInitState d) m1 ω) (st m1) ω).1 := by
      dsimp only [st]
      conv_lhs => rw [← hm1_succ]
      exact phaseRunState_succ_of_le step Smin d a (metaInitState d) hm1_a ω
    have hep_m1 : phaseRunEpoch step Smin d a (metaInitState d) m1 ω = e := by
      rw [hst_lo] at hep_succ
      change phaseRunEpoch step Smin d a (metaInitState d) m1 ω + 1 = e + 1 at hep_succ
      omega
    have hm1_good : m1 ∈ phaseEpochGoodRounds step Smin d a (metaInitState d) b e ω := by
      rw [mem_phaseEpochGoodRounds, mem_phaseEpochRounds, hm1_succ]
      have hlob := (mem_phaseEpochRounds step Smin d a (metaInitState d) b e ω lo).1 hlo_ep
      exact ⟨⟨hm1_a, by omega, hep_m1⟩, by rw [hlob.2.2]; omega⟩
    rw [hIco, Finset.mem_Ico] at hm1_good
    omega
  have hcum_ind : ∀ s < hi - lo, ∀ i : Fin N,
      metaCurCum a (lo + s) e (st (lo + s)) (i : ℕ) = cumExpertLoss ℓ s i := by
    intro s hs i
    induction s with
    | zero =>
        rw [Nat.add_zero, cumExpertLoss_zero]
        unfold metaCurCum
        simp only [hreset_lo, ↓reduceIte]
    | succ s ih =>
        have hs_lt : s < hi - lo := Nat.lt_of_succ_lt hs
        have hlos_good : lo + s ∈ phaseEpochGoodRounds step Smin d a (metaInitState d) b e ω := by
          rw [hIco, Finset.mem_Ico]; exact ⟨by omega, by omega⟩
        have hlos_ep : lo + s ∈ phaseEpochRounds step Smin d a (metaInitState d) b e ω :=
          phaseEpochGoodRounds_subset step Smin d a (metaInitState d) b e ω hlos_good
        have hst_next : st (lo + (s + 1)) = (step (lo + s) e (st (lo + s)) ω).1 := by
          rw [show lo + (s + 1) = (lo + s) + 1 by omega]
          exact phaseRunState_succ_of_mem_epochRounds step Smin d a (metaInitState d) hlos_ep
        have hne_a : lo + (s + 1) ≠ a := by omega
        have hprev : (st (lo + (s + 1))).prevEpochSucc = e + 1 := by rw [hst_next]; rfl
        have hloss : (st (lo + (s + 1))).cumLoss ↑i =
            metaCurCum a (lo + s) e (st (lo + s)) ↑i + ℓ s i := by
          rw [hst_next]; dsimp only [step, metaPhaseStep]
          split_ifs with hlt
          · rfl
          · exact absurd i.isLt hlt
        rw [cumExpertLoss_succ, ← ih hs_lt]
        conv_lhs => unfold metaCurCum
        split_ifs with h1
        · exact hloss
        · exact absurd ⟨hne_a, hprev⟩ h1
  refine ⟨fun s hs ↦ ?_, fun t ht i ↦ ?_⟩
  · dsimp only [metaRoundWeights]
    rw [optimisticHedgeForecaster_def]
    congr 1
    exact gibbsUpdate_eq_hedgeForecaster _ _ ℓ ε s (hcum_ind s hs)
  · have ht_good : t ∈ phaseEpochGoodRounds step Smin d a (metaInitState d) b e ω :=
      hIco ▸ ht
    have ht_ep : t ∈ phaseEpochRounds step Smin d a (metaInitState d) b e ω :=
      phaseEpochGoodRounds_subset step Smin d a (metaInitState d) b e ω ht_good
    have hst_next : st (t + 1) = (step t e (st t) ω).1 :=
      phaseRunState_succ_of_mem_epochRounds step Smin d a (metaInitState d) ht_ep
    have hne_a : t + 1 ≠ a := by
      have hta := (Finset.mem_Ico.1 ht).1
      omega
    conv_lhs => unfold metaCurAux
    dsimp only
    rw [hst_next]
    dsimp only [step, metaPhaseStep]
    split_ifs with h1 h2
    · exact Optimization.metricProj_eq_self (dom.projShrunk_mem _ _)
    · exact absurd i.isLt h2
    · exact absurd ⟨hne_a, rfl⟩ h1

/-- Zero-based phase index `k = ⌊log₂(t + 1)⌋` containing global round `t`. -/
def roundPhase (t : ℕ) : ℕ := Nat.log 2 (t + 1)

@[simp] lemma roundPhase_apply (t : ℕ) : roundPhase t = Nat.log 2 (t + 1) := by rfl

lemma phaseStart_roundPhase_le (t : ℕ) : phaseStart (roundPhase t) ≤ t := by
  have h := Nat.pow_log_le_self 2 (by omega : t + 1 ≠ 0)
  rw [phaseStart_apply, roundPhase_apply]; omega

lemma lt_phaseStart_roundPhase_succ (t : ℕ) : t < phaseStart (roundPhase t + 1) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (t + 1)
  rw [phaseStart_apply, roundPhase_apply]
  exact Nat.lt_sub_of_add_lt h

lemma roundPhase_eq_of_Ico {k t : ℕ} (h1 : phaseStart k ≤ t) (h2 : t < phaseStart (k + 1)) :
    roundPhase t = k := by
  rw [roundPhase_apply]
  have hk1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hk2 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
  rw [phaseStart_apply] at h1 h2
  exact (Nat.log_eq_iff (Or.inr ⟨by decide, Nat.succ_ne_zero t⟩)).2 ⟨by omega, by omega⟩

lemma roundPhase_eq_of_mem_phaseRounds {T k t : ℕ} (ht : t ∈ phaseRounds T k) :
    roundPhase t = k := by
  rw [mem_phaseRounds] at ht
  exact roundPhase_eq_of_Ico ht.1 ht.2.2

/-- Phase-chaining initial anchor sequence of `TP-VR-Opt++`: `y0` at phase `0` and the final
anchor of phase `k` at phase `k + 1`. -/
def tpvrOptPPPhaseInit {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (β Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d)) : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0 => fun _ ↦ y0
  | k + 1 => fun ω ↦
      (phaseRunState (metaPhaseStep dom f m v β Smin (phaseLen k) (phaseStart k)
        (tpvrOptPPPhaseInit dom f m v β Smin y0 k))
        Smin d (phaseStart k) (metaInitState d) (phaseStart (k + 1)) ω).anchor

@[simp] lemma tpvrOptPPPhaseInit_zero {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (β Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d)) :
    tpvrOptPPPhaseInit dom f m v β Smin y0 0 = fun _ ↦ y0 := by rfl

/-- Per-round transition operator of `TP-VR-Opt++` during phase `k`. -/
def tpvrOptPPPhaseStep {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (β Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ℕ → ℕ → MetaPhaseState d → Ω → MetaPhaseState d × ℝ :=
  metaPhaseStep dom f m v β Smin (phaseLen k) (phaseStart k)
    (tpvrOptPPPhaseInit dom f m v β Smin y0 k)

lemma tpvrOptPPPhaseStep_def {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (β Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    tpvrOptPPPhaseStep dom f m v β Smin y0 k =
      metaPhaseStep dom f m v β Smin (phaseLen k) (phaseStart k)
        (tpvrOptPPPhaseInit dom f m v β Smin y0 k) := by rfl

/-- Horizon-free center sequence `y_t` generated by `TP-VR-Opt++` (`alg:tp-vr-opt-pp`). -/
def tpvrOptPPCenter {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (β Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  let k := roundPhase t
  let step_k := tpvrOptPPPhaseStep dom f m v β Smin y0 k
  metaRoundCenter dom m β Smin (phaseLen k) (phaseStart k)
    (tpvrOptPPPhaseInit dom f m v β Smin y0 k) t
    (phaseRunEpoch step_k Smin d (phaseStart k) (metaInitState d) t ω)
    (phaseRunState step_k Smin d (phaseStart k) (metaInitState d) t ω) ω

lemma tpvrOptPPCenter_def {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (β Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    tpvrOptPPCenter dom f m v β Smin y0 t ω =
      metaRoundCenter dom m β Smin (phaseLen (roundPhase t)) (phaseStart (roundPhase t))
        (tpvrOptPPPhaseInit dom f m v β Smin y0 (roundPhase t)) t
        (phaseRunEpoch (tpvrOptPPPhaseStep dom f m v β Smin y0 (roundPhase t))
          Smin d (phaseStart (roundPhase t)) (metaInitState d) t ω)
        (phaseRunState (tpvrOptPPPhaseStep dom f m v β Smin y0 (roundPhase t))
          Smin d (phaseStart (roundPhase t)) (metaInitState d) t ω) ω := by rfl

/-- Horizon-free perturbation radius `δ_t` selected by `TP-VR-Opt++` at round `t`. -/
def tpvrOptPPDelta {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (β Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : ℝ :=
  let k := roundPhase t
  let step_k := tpvrOptPPPhaseStep dom f m v β Smin y0 k
  adaptiveDelta dom β (phaseLen k)
    (phaseBudget Smin (phaseRunEpoch step_k Smin d (phaseStart k) (metaInitState d) t ω))

lemma tpvrOptPPDelta_def {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (β Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    tpvrOptPPDelta dom f m v β Smin y0 t ω =
      adaptiveDelta dom β (phaseLen (roundPhase t)) (phaseBudget Smin
        (phaseRunEpoch (tpvrOptPPPhaseStep dom f m v β Smin y0 (roundPhase t))
          Smin d (phaseStart (roundPhase t)) (metaInitState d) t ω)) := by rfl

/-- Horizon-free bandit decision sequence `x_t = y_t + δ_t v_t` played by `TP-VR-Opt++`
(querying `f_t` at `y_t ± δ_t v_t`). -/
def tpvrOptPPPlay {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (β Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  tpvrOptPPCenter dom f m v β Smin y0 t ω +
    tpvrOptPPDelta dom f m v β Smin y0 t ω • (v t ω : EuclideanSpace ℝ (Fin d))

lemma tpvrOptPPPlay_def {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (β Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    tpvrOptPPPlay dom f m v β Smin y0 t ω =
      tpvrOptPPCenter dom f m v β Smin y0 t ω +
        tpvrOptPPDelta dom f m v β Smin y0 t ω • (v t ω : EuclideanSpace ℝ (Fin d)) := by rfl

/-- Horizon-free two-point gradient estimator `gHat_t` formed by `TP-VR-Opt++` at round `t`. -/
def tpvrOptPPGrad {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (β Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  tpvrGradEst d (f t) (tpvrOptPPCenter dom f m v β Smin y0 t ω) (m t ω)
    (v t ω : EuclideanSpace ℝ (Fin d)) (tpvrOptPPDelta dom f m v β Smin y0 t ω)

lemma tpvrOptPPGrad_def {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (β Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    tpvrOptPPGrad dom f m v β Smin y0 t ω =
      tpvrGradEst d (f t) (tpvrOptPPCenter dom f m v β Smin y0 t ω) (m t ω)
        (v t ω : EuclideanSpace ℝ (Fin d)) (tpvrOptPPDelta dom f m v β Smin y0 t ω) := by rfl

lemma tpvrOptPPCenter_mem_shrunkSet {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (β Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    tpvrOptPPCenter dom f m v β Smin y0 t ω ∈
      dom.shrunkSet (tpvrOptPPDelta dom f m v β Smin y0 t ω / dom.r) :=
  metaRoundCenter_mem_shrunkSet _ _ _ _ _ _ _ _ _ _ _

lemma tpvrOptPPPlay_mem_X {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {β : ℝ} (hβ : 0 ≤ β) (Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    tpvrOptPPPlay dom f m v β Smin y0 t ω ∈ dom.X :=
  dom.add_perturbation_mem_X (adaptiveDelta_nonneg dom hβ) (adaptiveDelta_le_r dom β _ _)
    (tpvrOptPPCenter_mem_shrunkSet dom f m v β Smin y0 t ω) (by simp)

lemma measurable_tpvrOptPPPhaseInit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (F : Filtration ℕ mΩ) {d : ℕ} (dom : BcoDomain d)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ t, Measurable (f t))
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm : ∀ t, Measurable[F t] (m t))
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv : ∀ t, Measurable[F (t + 1)] (v t))
    (β Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d)) :
    ∀ k : ℕ, Measurable[F (phaseStart k)] (tpvrOptPPPhaseInit dom f m v β Smin y0 k)
  | 0 => measurable_const
  | k + 1 => by
      have ih := measurable_tpvrOptPPPhaseInit F dom hf hm hv β Smin y0 k
      have hinit : ∀ t ≥ phaseStart k,
          Measurable[F t] (tpvrOptPPPhaseInit dom f m v β Smin y0 k) :=
        fun t ha ↦ ih.mono (F.mono ha) le_rfl
      have hst := measurable_phaseRunState F
        (metaPhaseStep dom f m v β Smin (phaseLen k) (phaseStart k)
          (tpvrOptPPPhaseInit dom f m v β Smin y0 k))
        Smin d (phaseStart k) (metaInitState d)
        (measurable_metaPhaseStep_fst F dom hf hm hv β Smin (phaseLen k) (phaseStart k) hinit)
        (measurable_metaPhaseStep_snd F dom hf hm hv β Smin (phaseLen k) (phaseStart k) hinit)
        (phaseStart (k + 1))
      exact measurable_metaPhaseState_anchor hst

private lemma measurable_select_epoch {Ω β : Type*} [MeasurableSpace β] {m : MeasurableSpace Ω}
    (N : ℕ) {ep : Ω → ℕ} (hep : Measurable[m] ep) (hbdd : ∀ ω, ep ω ≤ N)
    {g : ℕ → Ω → β} (hg : ∀ e ≤ N, Measurable[m] (g e)) :
    Measurable[m] (fun ω ↦ g (ep ω) ω) := by
  induction N generalizing ep with
  | zero =>
      have heq : (fun ω ↦ g (ep ω) ω) = g 0 := by ext1 ω; rw [Nat.le_zero.1 (hbdd ω)]
      rw [heq]; exact hg 0 le_rfl
  | succ N ih =>
      let ep' : Ω → ℕ := fun ω ↦ min (ep ω) N
      have hep' : Measurable[m] ep' := (measurable_of_countable (fun n : ℕ ↦ min n N)).comp hep
      have himp : Measurable[m] (fun ω ↦ g (ep' ω) ω) :=
        ih hep' (fun _ ↦ min_le_right _ _) (fun e he ↦ hg e (Nat.le_succ_of_le he))
      have hset : MeasurableSet[m] {ω | ep ω = N + 1} := hep (MeasurableSet.singleton (N + 1))
      have hpw : (fun ω ↦ g (ep ω) ω) =
          Set.piecewise {ω | ep ω = N + 1} (g (N + 1)) (fun ω ↦ g (ep' ω) ω) := by
        ext1 ω
        by_cases h : ep ω = N + 1
        · simp [Set.piecewise, h]
        · have hle : ep ω ≤ N := by have := hbdd ω; omega
          simp [Set.piecewise, h, ep', Nat.min_eq_left hle]
      rw [hpw]
      let _ : MeasurableSpace Ω := m
      exact Measurable.piecewise hset (hg (N + 1) le_rfl) himp

lemma tpvrOptPPPhaseStep_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (F : Filtration ℕ mΩ) {d : ℕ} (dom : BcoDomain d)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ t, Measurable (f t))
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm : ∀ t, Measurable[F t] (m t))
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv : ∀ t, Measurable[F (t + 1)] (v t))
    (β Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    (∀ t ≥ phaseStart k, ∀ e ≤ t - phaseStart k, ∀ st : Ω → MetaPhaseState d,
        Measurable[F t] st → Measurable[F (t + 1)]
          (fun ω ↦ (tpvrOptPPPhaseStep dom f m v β Smin y0 k t e (st ω) ω).1)) ∧
      (∀ t ≥ phaseStart k, ∀ e ≤ t - phaseStart k, ∀ st : Ω → MetaPhaseState d,
        Measurable[F t] st → Measurable[F (t + 1)]
          (fun ω ↦ (tpvrOptPPPhaseStep dom f m v β Smin y0 k t e (st ω) ω).2)) := by
  have hinit_k := measurable_tpvrOptPPPhaseInit F dom hf hm hv β Smin y0 k
  have hinit : ∀ s ≥ phaseStart k,
      Measurable[F s] (tpvrOptPPPhaseInit dom f m v β Smin y0 k) :=
    fun s hs ↦ hinit_k.mono (F.mono hs) le_rfl
  exact ⟨measurable_metaPhaseStep_fst F dom hf hm hv β Smin (phaseLen k) (phaseStart k) hinit,
    measurable_metaPhaseStep_snd F dom hf hm hv β Smin (phaseLen k) (phaseStart k) hinit⟩

lemma measurable_tpvrOptPPPhaseEpoch {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (F : Filtration ℕ mΩ) {d : ℕ} (dom : BcoDomain d)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ t, Measurable (f t))
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm : ∀ t, Measurable[F t] (m t))
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv : ∀ t, Measurable[F (t + 1)] (v t))
    (β Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d)) (k t : ℕ) :
    Measurable[F t] (phaseRunEpoch (tpvrOptPPPhaseStep dom f m v β Smin y0 k)
      Smin d (phaseStart k) (metaInitState d) t) :=
  let ⟨h1, h2⟩ := tpvrOptPPPhaseStep_adapted F dom hf hm hv β Smin y0 k
  measurable_phaseRunEpoch F _ Smin d (phaseStart k) (metaInitState d) h1 h2 t

lemma measurable_tpvrOptPPPhaseState {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (F : Filtration ℕ mΩ) {d : ℕ} (dom : BcoDomain d)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ t, Measurable (f t))
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm : ∀ t, Measurable[F t] (m t))
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv : ∀ t, Measurable[F (t + 1)] (v t))
    (β Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d)) (k t : ℕ) :
    Measurable[F t] (phaseRunState (tpvrOptPPPhaseStep dom f m v β Smin y0 k)
      Smin d (phaseStart k) (metaInitState d) t) :=
  let ⟨h1, h2⟩ := tpvrOptPPPhaseStep_adapted F dom hf hm hv β Smin y0 k
  measurable_phaseRunState F _ Smin d (phaseStart k) (metaInitState d) h1 h2 t

lemma measurable_tpvrOptPPCenter {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (F : Filtration ℕ mΩ) {d : ℕ} (dom : BcoDomain d)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ t, Measurable (f t))
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm : ∀ t, Measurable[F t] (m t))
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv : ∀ t, Measurable[F (t + 1)] (v t))
    (β Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Measurable[F t] (tpvrOptPPCenter dom f m v β Smin y0 t) := by
  let k := roundPhase t
  have hinit_t : Measurable[F t] (tpvrOptPPPhaseInit dom f m v β Smin y0 k) :=
    (measurable_tpvrOptPPPhaseInit F dom hf hm hv β Smin y0 k).mono
      (F.mono (phaseStart_roundPhase_le t)) le_rfl
  unfold tpvrOptPPCenter
  exact measurable_select_epoch (t - phaseStart k)
    (measurable_tpvrOptPPPhaseEpoch F dom hf hm hv β Smin y0 k t)
    (phaseRunEpoch_le_sub _ Smin d (phaseStart k) (metaInitState d) t)
    fun e _ ↦ measurable_metaRoundCenter dom β Smin (phaseLen k) (phaseStart k) hinit_t t e
      (hm t) (measurable_tpvrOptPPPhaseState F dom hf hm hv β Smin y0 k t)

lemma measurable_tpvrOptPPDelta {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (F : Filtration ℕ mΩ) {d : ℕ} (dom : BcoDomain d)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ t, Measurable (f t))
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm : ∀ t, Measurable[F t] (m t))
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv : ∀ t, Measurable[F (t + 1)] (v t))
    (β Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Measurable[F t] (tpvrOptPPDelta dom f m v β Smin y0 t) := by
  unfold tpvrOptPPDelta
  exact (measurable_of_countable
    (fun e : ℕ ↦ adaptiveDelta dom β (phaseLen (roundPhase t)) (phaseBudget Smin e))).comp
    (measurable_tpvrOptPPPhaseEpoch F dom hf hm hv β Smin y0 (roundPhase t) t)

lemma measurable_tpvrOptPPPlay {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (F : Filtration ℕ mΩ) {d : ℕ} (dom : BcoDomain d)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ t, Measurable (f t))
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm : ∀ t, Measurable[F t] (m t))
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv : ∀ t, Measurable[F (t + 1)] (v t))
    (β Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Measurable[F (t + 1)] (tpvrOptPPPlay dom f m v β Smin y0 t) := by
  have hle : F t ≤ F (t + 1) := F.mono (Nat.le_succ t)
  have hy := (measurable_tpvrOptPPCenter F dom hf hm hv β Smin y0 t).mono hle le_rfl
  have hδ := (measurable_tpvrOptPPDelta F dom hf hm hv β Smin y0 t).mono hle le_rfl
  let _ : MeasurableSpace Ω := F (t + 1)
  exact hy.add (hδ.smul (continuous_subtype_val.measurable.comp (hv t)))

lemma measurable_tpvrOptPPGrad {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (F : Filtration ℕ mΩ) {d : ℕ} (dom : BcoDomain d)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ t, Measurable (f t))
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm : ∀ t, Measurable[F t] (m t))
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv : ∀ t, Measurable[F (t + 1)] (v t))
    (β Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Measurable[F (t + 1)] (tpvrOptPPGrad dom f m v β Smin y0 t) := by
  let k := roundPhase t
  have hep := (measurable_tpvrOptPPPhaseEpoch F dom hf hm hv β Smin y0 k t).mono
    (F.mono (Nat.le_succ t)) le_rfl
  have hy := (measurable_tpvrOptPPCenter F dom hf hm hv β Smin y0 t).mono
    (F.mono (Nat.le_succ t)) le_rfl
  have hm1 : Measurable[F (t + 1)] (m t) := (hm t).mono (F.mono (Nat.le_succ t)) le_rfl
  exact measurable_select_epoch (t - phaseStart k) hep
    (phaseRunEpoch_le_sub _ Smin d (phaseStart k) (metaInitState d) t)
    (g := fun e ω ↦ tpvrGradEst d (f t) (tpvrOptPPCenter dom f m v β Smin y0 t ω) (m t ω)
      (v t ω : EuclideanSpace ℝ (Fin d)) (adaptiveDelta dom β (phaseLen k) (phaseBudget Smin e)))
    (fun e _ ↦ measurable_tpvrGradEst_of (f t) (hf t) hy hm1 (hv t) _)

/-- Phase-specialized coincidences of `tpvrOptPPCenter`, `tpvrOptPPDelta`, and `phaseStepRes` on
`phaseRounds T k`. -/
lemma tpvrOptPP_eq_on_phaseRounds {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (β Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d)) {T k t : ℕ}
    (ht : t ∈ phaseRounds T k) (ω : Ω) :
    let step_k := tpvrOptPPPhaseStep dom f m v β Smin y0 k
    let e := phaseRunEpoch step_k Smin d (phaseStart k) (metaInitState d) t ω
    let st := phaseRunState step_k Smin d (phaseStart k) (metaInitState d) t ω
    tpvrOptPPCenter dom f m v β Smin y0 t ω =
        metaRoundCenter dom m β Smin (phaseLen k) (phaseStart k)
          (tpvrOptPPPhaseInit dom f m v β Smin y0 k) t e st ω ∧
      tpvrOptPPDelta dom f m v β Smin y0 t ω =
        adaptiveDelta dom β (phaseLen k) (phaseBudget Smin e) ∧
      phaseStepRes step_k Smin d (phaseStart k) (metaInitState d) t ω =
        ‖tpvrOptPPGrad dom f m v β Smin y0 t ω - m t ω‖ ^ 2 := by
  have hrp : roundPhase t = k := roundPhase_eq_of_mem_phaseRounds ht
  refine ⟨?_, ?_, ?_⟩
  · unfold tpvrOptPPCenter; simp only [hrp]
  · unfold tpvrOptPPDelta; simp only [hrp]
  · rw [phaseStepRes_eq]
    unfold tpvrOptPPGrad tpvrOptPPCenter tpvrOptPPDelta
    simp only [hrp]
    rfl

end MetaPhaseRollout

end Papers.arxiv_2605_22191

end
