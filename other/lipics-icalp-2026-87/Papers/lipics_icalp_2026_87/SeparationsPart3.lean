module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klim Efremenko, Gillat Kol, Raghuvansh R.
   Saxena, and Zhijun Zhang, "White-Box Adversarial Streaming Lower Bounds Beyond Two-Party
   Communication", lipics-icalp-2026-87, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.87.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.lipics_icalp_2026_87.Model
public import Papers.lipics_icalp_2026_87.Separations
public import Papers.lipics_icalp_2026_87.SeparationsPart2
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bounds for `hit` and Main Exponential Separations (Section 6, Part 3)

This module proves the remaining Section 6 results of `lipics-icalp-2026-87`:
* `lemma_23_hit_streaming`, `lemma_23_hit_comm`: `O((log^2 n) / w)`-space white-box streaming and
  2-party white-box communication upper bounds for `hit_{n,w}` (`n ≥ 2`, `w ∈ (0, 1]`).
* `lemma_25_twoSI_lower`, `lemma_25_hit_lower`: `Ω(n)` one-way deterministic lower bounds for
  `2SI_{n,w}` and `hit_{n,w}` for all sufficiently large `n ≥ N₀`.
* `theorem_4_separation`, `theorem_5_threeSI_separation`, `theorem_6_twoSI_separation`:
  exponential separations between white-box and deterministic streaming / one-way communication.
-/

public section

namespace Papers.lipics_icalp_2026_87

open Finset
open scoped NNReal ENNReal

section HelpersPart3

private lemma clog_le_logb_add_one_p3 {m : ℕ} (hm : 1 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ Real.logb 2 (m : ℝ) + 1 := by
  let k := Nat.clog 2 m
  by_cases hk0 : k = 0
  · have hpos : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hlog_nn : 0 ≤ Real.logb 2 (m : ℝ) := Real.logb_nonneg (by norm_num) hpos
    have hk_eq : (Nat.clog 2 m : ℝ) = 0 := by exact_mod_cast hk0
    linarith
  · have hnot : ¬ (m ≤ 2 ^ (k - 1)) := by
      intro hle
      have hle_k : k ≤ k - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle
      omega
    have hpow_lt : (2 : ℝ) ^ ((k - 1 : ℕ) : ℝ) < (m : ℝ) := by
      have h1 : 2 ^ (k - 1) < m := Nat.lt_of_not_le hnot
      have h2r : (2 : ℝ) ^ ((k - 1 : ℕ) : ℝ) = ((2 ^ (k - 1) : ℕ) : ℝ) := by norm_cast
      rw [h2r]
      exact_mod_cast h1
    have hlog_gt : ((k - 1 : ℕ) : ℝ) < Real.logb 2 (m : ℝ) :=
      (Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by positivity)).mpr hpow_lt
    have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.pos_of_ne_zero hk0), Nat.cast_one]
    linarith

private lemma log_two_lt_one_p3 : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  linarith [Real.add_one_lt_exp one_ne_zero]

private lemma toReal_toOuterMeasure_le_one_p3 {α : Type*} (μ : PMF α) (E : Set α) :
    (μ.toOuterMeasure E).toReal ≤ 1 := by
  have h1 := Cslib.Probability.PMF.toOuterMeasure_le_one μ E
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)

private lemma toReal_toOuterMeasure_bind_le_p3 {α β : Type*} (μ : PMF α) (f : α → PMF β)
    (E : Set β) {B : ℝ} (hB : ∀ a, ((f a).toOuterMeasure E).toReal ≤ B) :
    ((μ.bind f).toOuterMeasure E).toReal ≤ B := by
  obtain ⟨a₀, _⟩ := μ.support_nonempty
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg.trans (hB a₀)
  have hle : (μ.bind f).toOuterMeasure E ≤ ENNReal.ofReal B := by
    rw [PMF.toOuterMeasure_bind_apply]
    calc ∑' a, μ a * (f a).toOuterMeasure E
        ≤ ∑' a, μ a * ENNReal.ofReal B := by
          refine tsum_le_tsum fun a => mul_le_mul_right ?_ _
          exact (ENNReal.le_ofReal_iff_toReal_le
            (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hB0).mpr (hB a)
      _ = ENNReal.ofReal B := by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
  exact ENNReal.toReal_le_of_le_ofReal hB0 hle

private lemma runFrom_cons_toReal_le_p3 {σ α β R : Type*} (S : WhiteBoxStreaming σ α β R)
    {m : ℕ} (q : σ) (pick : PMF α) (next : α → R → StreamingAdversary α R m)
    (E : Set (List α × β)) {B : ℝ}
    (hB : ∀ a : α, ∀ r : R,
      ((S.runFrom (S.update q a r) (next a r)).toOuterMeasure
        {p | (a :: p.1, p.2) ∈ E}).toReal ≤ B) :
    ((S.runFrom q (.cons pick next)).toOuterMeasure E).toReal ≤ B := by
  rw [WhiteBoxStreaming.runFrom_cons]
  refine toReal_toOuterMeasure_bind_le_p3 pick _ E fun a =>
    toReal_toOuterMeasure_bind_le_p3 S.rand _ E fun r => ?_
  have heq :
      ((S.runFrom (S.update q a r) (next a r)).map fun p => (a :: p.1, p.2)).toOuterMeasure E =
        (S.runFrom (S.update q a r) (next a r)).toOuterMeasure {p | (a :: p.1, p.2) ∈ E} :=
    PMF.toOuterMeasure_map_apply _ _ _
  change (((S.runFrom (S.update q a r) (next a r)).map fun p =>
    (a :: p.1, p.2)).toOuterMeasure E).toReal ≤ B
  rw [heq]
  exact hB a r

private lemma runFrom_cons_split_p3 {σ α β R : Type*} (S : WhiteBoxStreaming σ α β R)
    {m : ℕ} (q : σ) (pick : PMF α) (next : α → R → StreamingAdversary α R m)
    (E : Set (List α × β)) {B : ℝ}
    (hB : ∀ a : α,
      ((S.rand.bind fun r =>
        (S.runFrom (S.update q a r) (next a r)).map fun p =>
          (a :: p.1, p.2)).toOuterMeasure E).toReal ≤ B) :
    ((S.runFrom q (.cons pick next)).toOuterMeasure E).toReal ≤ B := by
  rw [WhiteBoxStreaming.runFrom_cons]
  exact toReal_toOuterMeasure_bind_le_p3 pick _ E hB

end HelpersPart3

section Lemma23

private noncomputable def hitBernoulliPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp, ENNReal.coe_one])

private lemma hitBernoulliPMF_true (p : ℝ≥0) (hp : p ≤ 1) :
    (hitBernoulliPMF p hp true).toReal = (p : ℝ) := by
  simp [hitBernoulliPMF]

private lemma hitBernoulliPMF_false (p : ℝ≥0) (hp : p ≤ 1) :
    (hitBernoulliPMF p hp false).toReal = 1 - (p : ℝ) := by
  simp [hitBernoulliPMF, hp]

private noncomputable def hitFOver (p : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, k + 1 => p * hitFOver p m k + (1 - p) * hitFOver p m (k + 1)

private lemma hitFOver_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ m k, 0 ≤ hitFOver p m k
  | _, 0 => by simp [hitFOver]
  | 0, _ + 1 => by simp [hitFOver]
  | m + 1, k + 1 => by
      dsimp only [hitFOver]
      exact add_nonneg (mul_nonneg hp0 (hitFOver_nonneg hp0 hp1 m k))
        (mul_nonneg (sub_nonneg.mpr hp1) (hitFOver_nonneg hp0 hp1 m (k + 1)))

private lemma hitFOver_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ m k, hitFOver p m k ≤ 1
  | _, 0 => by simp [hitFOver]
  | 0, _ + 1 => by simp [hitFOver]
  | m + 1, k + 1 => by
      dsimp only [hitFOver]
      have h1 := hitFOver_le_one hp0 hp1 m k
      have h2 := hitFOver_le_one hp0 hp1 m (k + 1)
      nlinarith

private lemma hitFOver_antitone {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ m k, hitFOver p m (k + 1) ≤ hitFOver p m k
  | m, 0 => by simp only [hitFOver]; exact hitFOver_le_one hp0 hp1 m 1
  | 0, _ + 1 => by simp [hitFOver]
  | m + 1, k + 1 => by
      dsimp only [hitFOver]
      have h1 := hitFOver_antitone hp0 hp1 m k
      have h2 := hitFOver_antitone hp0 hp1 m (k + 1)
      nlinarith

private lemma hitFOver_eq_pi_count (p : ℝ≥0) (hp : p ≤ 1) :
    ∀ m k : ℕ,
      hitFOver (p : ℝ) m k =
        ((Cslib.Probability.PMF.pi (fun _ : Fin m => hitBernoulliPMF p hp)).toOuterMeasure
          { c : Fin m → Bool | k ≤ #{ j : Fin m | c j = true } }).toReal
  | 0, 0 => by
      have huniv : ({ c : Fin 0 → Bool | (0 : ℕ) ≤ #{ j : Fin 0 | c j = true } } :
          Set (Fin 0 → Bool)) = Set.univ := by ext c; simp
      rw [hitFOver, huniv, PMF.toOuterMeasure_apply]
      simp only [Set.indicator_univ, PMF.tsum_coe, ENNReal.toReal_one]
  | 0, k + 1 => by
      have hemp : ({ c : Fin 0 → Bool | k + 1 ≤ #{ j : Fin 0 | c j = true } } :
          Set (Fin 0 → Bool)) = ∅ := by ext c; simp
      rw [hitFOver, hemp]
      simp
  | m + 1, 0 => by
      have huniv : ({ c : Fin (m + 1) → Bool | (0 : ℕ) ≤ #{ j : Fin (m + 1) | c j = true } } :
          Set (Fin (m + 1) → Bool)) = Set.univ := by ext c; simp
      rw [hitFOver, huniv, PMF.toOuterMeasure_apply]
      simp only [Set.indicator_univ, PMF.tsum_coe, ENNReal.toReal_one]
  | m + 1, k + 1 => by
      classical
      let P : (d : ℕ) → PMF (Fin d → Bool) := fun d =>
        Cslib.Probability.PMF.pi (fun _ : Fin d => hitBernoulliPMF p hp)
      let E : (d : ℕ) → ℕ → Set (Fin d → Bool) := fun d req =>
        { c : Fin d → Bool | req ≤ #{ j : Fin d | c j = true } }
      have hsplit : ((P (m + 1)).toOuterMeasure (E (m + 1) (k + 1))).toReal =
          (hitBernoulliPMF p hp true).toReal * ((P m).toOuterMeasure (E m k)).toReal +
          (hitBernoulliPMF p hp false).toReal * ((P m).toOuterMeasure (E m (k + 1))).toReal := by
        have hpi : P (m + 1) = (hitBernoulliPMF p hp).bind fun b =>
            (P m).map (fun c => Fin.cons b c) :=
          Cslib.Probability.PMF.pi_fin_succ m (hitBernoulliPMF p hp)
        rw [hpi, PMF.toOuterMeasure_bind_apply, tsum_fintype]
        have hne : ∀ b : Bool, hitBernoulliPMF p hp b *
            ((P m).map (fun c => Fin.cons b c)).toOuterMeasure (E (m + 1) (k + 1)) ≠ ⊤ :=
          fun b => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        rw [ENNReal.toReal_sum fun b _ => hne b, Fintype.sum_bool]
        simp only [ENNReal.toReal_mul, PMF.toOuterMeasure_map_apply]
        have htrue : ((fun c : Fin m → Bool => Fin.cons true c) ⁻¹' E (m + 1) (k + 1)) = E m k := by
          ext c
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, E]
          have hcard : #{ j : Fin (m + 1) | Fin.cons (α := fun _ => Bool) true c j = true } =
              1 + #{ j : Fin m | c j = true } := by
            rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
            simp
          rw [hcard]
          omega
        have hfalse :
            ((fun c : Fin m → Bool => Fin.cons false c) ⁻¹' E (m + 1) (k + 1)) = E m (k + 1) := by
          ext c
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, E]
          have hcard : #{ j : Fin (m + 1) | Fin.cons (α := fun _ => Bool) false c j = true } =
              #{ j : Fin m | c j = true } := by
            rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
            simp
          rw [hcard]
        rw [htrue, hfalse]
      rw [hitFOver, hsplit, hitBernoulliPMF_true p hp, hitBernoulliPMF_false p hp,
        hitFOver_eq_pi_count p hp m k, hitFOver_eq_pi_count p hp m (k + 1)]

private lemma hitFOver_chernoff_le {n cap : ℕ} {p μ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hμ : (n : ℝ) * p ≤ μ) (hcap : 2 * μ ≤ (cap : ℝ)) :
    hitFOver p n cap ≤ Real.exp (- (μ / 3)) := by
  let pnn : ℝ≥0 := ⟨p, hp0⟩
  have hpnn : pnn ≤ 1 := hp1
  have hpn : (pnn : ℝ) = p := rfl
  rw [← hpn, hitFOver_eq_pi_count pnn hpnn n cap]
  let score : Fin n → Bool → ℝ := fun _ b => if b then 1 else 0
  have hscore : ∀ i b, b ∈ (hitBernoulliPMF pnn hpnn).support →
      score i b ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ b _; cases b <;> simp [score]
  have hmean : ∑ _i : Fin n, ∑ b : Bool, (hitBernoulliPMF pnn hpnn b).toReal * score _i b ≤ μ := by
    have h1 : ∀ _i : Fin n, ∑ b : Bool, (hitBernoulliPMF pnn hpnn b).toReal * score _i b = p := by
      intro _i
      rw [Fintype.sum_bool]
      simp [score, hitBernoulliPMF_true pnn hpnn, hpn]
    simp only [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact hμ
  have hsub :
      ({ c : Fin n → Bool | cap ≤ #{ j : Fin n | c j = true } } : Set (Fin n → Bool)) ⊆
        { c : Fin n → Bool | (1 + 1) * μ ≤ ∑ i : Fin n, score i (c i) } := by
    intro c hc
    simp only [Set.mem_ofPred_eq] at hc ⊢
    have hsum_card : ∑ i : Fin n, score i (c i) = (#{ j : Fin n | c j = true } : ℝ) := by
      simp only [score, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases c i <;> simp
    rw [hsum_card]
    have hcap_r : (cap : ℝ) ≤ (#{ j : Fin n | c j = true } : ℝ) := by exact_mod_cast hc
    linarith
  refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans ?_
  have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one
    (fun _ : Fin n => hitBernoulliPMF pnn hpnn) score hscore hmean zero_le_one le_rfl
  simpa [one_pow] using hch

private def hitListLeCapEnc (α : Type*) (cap : ℕ) :
    { l : List α // l.length ≤ cap } → Fin (cap + 1) × (Fin cap → Option α) := fun l =>
  (⟨l.1.length, Nat.lt_succ_of_le l.2⟩,
    fun i => if hi : i.val < l.1.length then some l.1[i.val] else none)

private lemma hitListLeCapEnc_injective (α : Type*) (cap : ℕ) :
    Function.Injective (hitListLeCapEnc α cap) := by
  intro l₁ l₂ heq
  have hlen : l₁.1.length = l₂.1.length := by
    simpa [hitListLeCapEnc] using congrArg (fun p => p.1.val) heq
  have hget := congrArg Prod.snd heq
  apply Subtype.ext
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have hi_cap : i < cap := lt_of_lt_of_le hi₁ l₁.2
  have hi_fun := congrFun hget ⟨i, hi_cap⟩
  simp only [hitListLeCapEnc, hi₁, ↓reduceDIte, hi₂, Option.some.injEq] at hi_fun
  exact hi_fun

private noncomputable instance hitListLeCapFintype (α : Type*) [Fintype α] (cap : ℕ) :
    Fintype { l : List α // l.length ≤ cap } :=
  Fintype.ofInjective (hitListLeCapEnc α cap) (hitListLeCapEnc_injective α cap)

private lemma hitListLeCap_card_le (α : Type*) [Fintype α] (cap : ℕ) :
    Fintype.card { l : List α // l.length ≤ cap } ≤ (cap + 1) * (Fintype.card α + 1) ^ cap := by
  have hle := Fintype.card_le_of_injective (hitListLeCapEnc α cap)
    (hitListLeCapEnc_injective α cap)
  simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option] using hle

private structure HitState (n cap : ℕ) where
  step : Fin (2 * n + 1)
  buf : { l : List (Fin n) // l.length ≤ cap }

private noncomputable instance hitStateFintype (n cap : ℕ) : Fintype (HitState n cap) :=
  Fintype.ofEquiv
    (Fin (2 * n + 1) × { l : List (Fin n) // l.length ≤ cap })
    { toFun := fun ⟨s, b⟩ => ⟨s, b⟩
      invFun := fun q => ⟨q.1, q.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

private def hitUpdate (n cap : ℕ) (q : HitState n cap) (x : Bool) (r : Bool) : HitState n cap :=
  let idx := q.step.val
  if h1 : idx < n then
    ⟨⟨idx + 1, by omega⟩, q.buf⟩
  else if h2 : idx < 2 * n then
    let i : Fin n := ⟨idx - n, by omega⟩
    if hlen : x = true ∧ r = true ∧ q.buf.1.length < cap then
      ⟨⟨idx + 1, by omega⟩, ⟨q.buf.1 ++ [i], by simp [hlen.2.2]⟩⟩
    else
      ⟨⟨idx + 1, by omega⟩, q.buf⟩
  else q

private noncomputable def hitStreamAlg (n cap : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    WhiteBoxStreaming (HitState n cap) Bool (Finset (Fin n)) Bool where
  init := ⟨0, ⟨[], Nat.zero_le cap⟩⟩
  rand := hitBernoulliPMF p hp
  update := hitUpdate n cap
  output q := q.buf.1.toFinset

private lemma hitStreamAlg_space {n cap : ℕ} (p : ℝ≥0) (hp : p ≤ 1) :
    let b := Nat.clog 2 ((2 * n + 1) * (cap + 1) * (n + 1) ^ cap)
    (hitStreamAlg n cap p hp).SpaceLE b := by
  classical
  intro b
  refine WhiteBoxStreaming.spaceLE_of_card_le _ ?_
  have hcard : Fintype.card (HitState n cap) ≤ (2 * n + 1) * (cap + 1) * (n + 1) ^ cap := by
    have heq : Fintype.card (HitState n cap) =
        Fintype.card (Fin (2 * n + 1) × { l : List (Fin n) // l.length ≤ cap }) := by
      refine Fintype.card_congr
        { toFun := fun q => (q.1, q.2)
          invFun := fun ⟨s, bf⟩ => ⟨s, bf⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
    rw [heq, Fintype.card_prod, Fintype.card_fin]
    have hbuf := hitListLeCap_card_le (Fin n) cap
    simp only [Fintype.card_fin] at hbuf
    calc (2 * n + 1) * Fintype.card { l : List (Fin n) // l.length ≤ cap }
        ≤ (2 * n + 1) * ((cap + 1) * (n + 1) ^ cap) := by gcongr
      _ = (2 * n + 1) * (cap + 1) * (n + 1) ^ cap := by ring
  exact hcard.trans (Nat.le_pow_clog (by decide) _)

private def hitPhase2BufValid {n : ℕ} (bPref : List Bool) (buf : List (Fin n)) : Prop :=
  ∀ i ∈ buf, ∃ hi : i.val < bPref.length, bPref[i.val] = true

private def hitPhase2Hit {n : ℕ} (a : Fin n → Bool) (buf : List (Fin n)) : Bool :=
  buf.any fun i => decide (a i = true)

private lemma hitPhase2Hit_iff {n : ℕ} (a : Fin n → Bool) (buf : List (Fin n)) :
    hitPhase2Hit a buf = true ↔ ∃ i ∈ buf, a i = true := by
  simp [hitPhase2Hit]

private def hitPhase2SeenI {n : ℕ} (a : Fin n → Bool) (bPref : List Bool) (hb : bPref.length ≤ n) :
    ℕ :=
  #{ j : Fin bPref.length | a ⟨j.val, by omega⟩ = true ∧ bPref[j.val] = true }

private lemma hitStreamAlg_phase2 {n cap : ℕ} {w : ℝ} {p : ℝ≥0} (hp : p ≤ 1)
    (hcap_bd : (cap : ℝ) ≤ 100 * Real.logb 2 (n : ℝ) / w) (a : Fin n → Bool) :
    ∀ (rem₂ : ℕ) (bPref : List Bool) (hb : bPref.length + rem₂ = n)
      (q : HitState n cap) (hqStep : q.step.val = n + bPref.length),
      hitPhase2BufValid bPref q.buf.1 →
      ∀ (adv : StreamingAdversary Bool Bool rem₂),
      let need := Nat.ceil ((n : ℝ) * w) - hitPhase2SeenI a bPref (by omega)
      (((hitStreamAlg n cap p hp).runFrom q adv).toOuterMeasure
        {u | ¬ hitStreamRel n w (List.ofFn a ++ bPref ++ u.1) u.2}).toReal ≤
          if hitPhase2Hit a q.buf.1 = true then 0
          else if rem₂ < need then 0
          else (1 - (p : ℝ)) ^ need + hitFOver (p : ℝ) rem₂ (cap - q.buf.1.length) := by
  intro rem₂
  induction rem₂ with
  | zero =>
    intro bPref hb q hqStep hqBuf adv
    dsimp only
    let need := Nat.ceil ((n : ℝ) * w) - hitPhase2SeenI a bPref (by omega)
    let b : Fin n → Bool := fun j => bPref[j.val]'(by omega)
    have hbp_eq : bPref = List.ofFn b := by
      refine List.ext_getElem (by simp; omega) fun i _ _ => by simp [b, List.getElem_ofFn]
    have hseen_eq : hitPhase2SeenI a bPref (by omega) = (hitI n a b).card := by
      classical
      simp only [hitPhase2SeenI]
      refine Finset.card_bij (fun j _ => ⟨j.val, by omega⟩) (fun j hj => ?_)
        (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h)) (fun i hi => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [mem_hitI]
        exact ⟨hj.1, by simpa [b] using hj.2⟩
      · rw [mem_hitI] at hi
        refine ⟨⟨i.val, by omega⟩, ?_, rfl⟩
        simpa [Finset.mem_filter, Finset.mem_univ, true_and, b] using hi
    have hnil : (hitStreamAlg n cap p hp).runFrom q adv = PMF.pure ([], q.buf.1.toFinset) := by
      cases adv; rfl
    have hcard_S : ((q.buf.1.toFinset).card : ℝ) ≤ 100 * Real.logb 2 (n : ℝ) / w := by
      have h1 : q.buf.1.toFinset.card ≤ cap := (List.toFinset_card_le _).trans q.buf.2
      exact (by exact_mod_cast h1 : (q.buf.1.toFinset.card : ℝ) ≤ (cap : ℝ)).trans hcap_bd
    split_ifs with hhit hlt
    · have hzero :
          ((hitStreamAlg n cap p hp).runFrom q adv).toOuterMeasure
            {u | ¬ hitStreamRel n w (List.ofFn a ++ bPref ++ u.1) u.2} = 0 := by
        rw [hnil, PMF.toOuterMeasure_pure_apply]
        have hrel : hitStreamRel n w (List.ofFn a ++ bPref) q.buf.1.toFinset := by
          intro x hx
          have hflat : List.ofFn a ++ bPref = List.ofFn (x 0) ++ List.ofFn (x 1) := by
            simpa [flattenEncoded_succ, flattenEncoded_zero] using hx
          have hxa : a = x 0 := List.ofFn_injective (List.append_inj_left hflat (by simp))
          have hflat2 := List.append_inj_right hflat (by simp)
          rw [hbp_eq] at hflat2
          have hxb : b = x 1 := List.ofFn_injective hflat2
          rcases (hitPhase2Hit_iff a q.buf.1).mp hhit with ⟨i, hibuf, hai⟩
          obtain ⟨hi_len, hbi⟩ := hqBuf i hibuf
          refine ⟨hcard_S, Or.inr ⟨i, List.mem_toFinset.mpr hibuf, ?_⟩⟩
          simp only [mem_hitI, ← hxa, ← hxb]
          exact ⟨hai, by simpa [b] using hbi⟩
        simp only [Set.mem_ofPred_eq, List.append_nil, hrel, not_true_eq_false, ↓reduceIte]
      rw [hzero]
      simp
    · have hzero :
          ((hitStreamAlg n cap p hp).runFrom q adv).toOuterMeasure
            {u | ¬ hitStreamRel n w (List.ofFn a ++ bPref ++ u.1) u.2} = 0 := by
        rw [hnil, PMF.toOuterMeasure_pure_apply]
        have hrel : hitStreamRel n w (List.ofFn a ++ bPref) q.buf.1.toFinset := by
          intro x hx
          have hflat : List.ofFn a ++ bPref = List.ofFn (x 0) ++ List.ofFn (x 1) := by
            simpa [flattenEncoded_succ, flattenEncoded_zero] using hx
          have hxa : a = x 0 := List.ofFn_injective (List.append_inj_left hflat (by simp))
          have hflat2 := List.append_inj_right hflat (by simp)
          rw [hbp_eq] at hflat2
          have hxb : b = x 1 := List.ofFn_injective hflat2
          refine ⟨hcard_S, Or.inl ?_⟩
          rw [← hxa, ← hxb]
          have hcard_lt : (hitI n a b).card < Nat.ceil ((n : ℝ) * w) := by
            rw [← hseen_eq]
            omega
          by_contra hge
          push Not at hge
          exact absurd (Nat.ceil_le.mpr hge) (not_le.mpr hcard_lt)
        simp only [Set.mem_ofPred_eq, List.append_nil, hrel, not_true_eq_false, ↓reduceIte]
      rw [hzero]
      simp
    · have hneed0 : need = 0 := by omega
      have hpow : (1 - (p : ℝ)) ^ need = 1 := by simp [hneed0]
      have hfo : 0 ≤ hitFOver (p : ℝ) 0 (cap - q.buf.1.length) :=
        hitFOver_nonneg p.2 hp 0 _
      have hle1 := toReal_toOuterMeasure_le_one_p3 ((hitStreamAlg n cap p hp).runFrom q adv)
        {u | ¬ hitStreamRel n w (List.ofFn a ++ bPref ++ u.1) u.2}
      linarith
  | succ m ih =>
    intro bPref hb q hqStep hqBuf adv
    cases adv with | cons pick next =>
    dsimp only
    let need := Nat.ceil ((n : ℝ) * w) - hitPhase2SeenI a bPref (by omega)
    let k₀ : Fin n := ⟨bPref.length, by omega⟩
    have hn1 : ¬ q.step.val < n := by omega
    have hn2 : q.step.val < 2 * n := by omega
    have hk₀_eq : (⟨q.step.val - n, by omega⟩ : Fin n) = k₀ :=
      Fin.ext (by dsimp [k₀]; omega)
    refine runFrom_cons_split_p3 (hitStreamAlg n cap p hp) q pick next _ fun x => ?_
    have heq_map (r : Bool) :
        (((hitStreamAlg n cap p hp).runFrom (hitUpdate n cap q x r)
            (next x r)).map fun p => (x :: p.1, p.2)).toOuterMeasure
          {u | ¬ hitStreamRel n w (List.ofFn a ++ bPref ++ u.1) u.2} =
        ((hitStreamAlg n cap p hp).runFrom (hitUpdate n cap q x r)
            (next x r)).toOuterMeasure
          {u | ¬ hitStreamRel n w (List.ofFn a ++ (bPref ++ [x]) ++ u.1) u.2} := by
      rw [PMF.toOuterMeasure_map_apply]
      congr 1
      ext ⟨u, y⟩
      simp [List.append_assoc]
    change (((hitStreamAlg n cap p hp).rand.bind fun r =>
        ((hitStreamAlg n cap p hp).runFrom (hitUpdate n cap q x r) (next x r)).map
          fun p => (x :: p.1, p.2)).toOuterMeasure
      {u | ¬ hitStreamRel n w (List.ofFn a ++ bPref ++ u.1) u.2}).toReal ≤ _
    rw [show (hitStreamAlg n cap p hp).rand = hitBernoulliPMF p hp from rfl]
    rw [PMF.toOuterMeasure_bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun b _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _),
      Fintype.sum_bool]
    simp only [ENNReal.toReal_mul, hitBernoulliPMF_true, hitBernoulliPMF_false,
      heq_map true, heq_map false]
    have hseen_step :
        hitPhase2SeenI a (bPref ++ [x]) (by simp; omega) =
          hitPhase2SeenI a bPref (by omega) + if a k₀ = true ∧ x = true then 1 else 0 := by
      classical
      have hlen_le : (bPref ++ [x]).length ≤ n := by simp; omega
      let S := Finset.univ.filter fun j : Fin (bPref ++ [x]).length =>
        a ⟨j.val, j.isLt.trans_le hlen_le⟩ = true ∧ (bPref ++ [x])[j.val] = true
      change S.card = _
      let T := Finset.univ.filter fun j : Fin bPref.length =>
        a ⟨j.val, by omega⟩ = true ∧ bPref[j.val] = true
      have hlen_app : (bPref ++ [x]).length = bPref.length + 1 := by simp
      let emb : Fin bPref.length ↪ Fin (bPref ++ [x]).length :=
        ⟨fun j => ⟨j.val, Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt j.isLt) hlen_app.symm⟩,
          fun j₁ j₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      let lastIdx : Fin (bPref ++ [x]).length := ⟨bPref.length, by simp⟩
      have hT_map : S.filter (fun j => j.val < bPref.length) = T.map emb := by
        have hemb : ∀ j' : Fin bPref.length, (emb j').val = j'.val := fun _ => rfl
        ext j
        simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · rintro ⟨⟨ha, hget⟩, hlt⟩
          refine ⟨⟨j.val, hlt⟩, ⟨ha, ?_⟩, Fin.ext rfl⟩
          simpa [List.getElem_append_left hlt] using hget
        · rintro ⟨j', ⟨ha, hget⟩, rfl⟩
          exact ⟨⟨ha, by simpa [hemb j', List.getElem_append_left j'.isLt] using hget⟩, j'.isLt⟩
      have hlast_mem : lastIdx ∈ S ↔ a k₀ = true ∧ x = true := by
        simp [S, lastIdx, k₀, List.getElem_append_right]
      have hS_split : S = S.filter (fun j => j.val < bPref.length) ∪
          (if lastIdx ∈ S then {lastIdx} else ∅) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter]
        split_ifs with hl <;> simp only [Finset.mem_singleton, Finset.notMem_empty]
        · constructor
          · intro hj
            by_cases hjlt : j.val < bPref.length
            · exact Or.inl ⟨hj, hjlt⟩
            · exact Or.inr (Fin.ext (by
                change j.val = bPref.length
                have hj_lt : j.val < bPref.length + 1 := by simpa using j.isLt
                omega))
          · rintro (⟨hj, _⟩ | rfl) <;> assumption
        · simp only [or_false]
          constructor
          · intro hj
            by_cases hjlt : j.val < bPref.length
            · exact ⟨hj, hjlt⟩
            · exfalso; apply hl
              have hjeq : j = lastIdx := Fin.ext (by
                change j.val = bPref.length
                have hj_lt : j.val < bPref.length + 1 := by simpa using j.isLt
                omega)
              exact hjeq ▸ hj
          · rintro ⟨hj, _⟩; exact hj
      rw [hS_split, Finset.card_union_of_disjoint]
      · rw [hT_map, Finset.card_map]
        have hT_eq : T.card = hitPhase2SeenI a bPref (by omega) := by
          dsimp only [T, hitPhase2SeenI]
        rw [hT_eq]
        by_cases hl : lastIdx ∈ S
        · simp [hl, hlast_mem.mp hl]
        · simp [hl, mt hlast_mem.mpr hl]
      · rw [Finset.disjoint_left]
        intro j hj hmem
        simp only [Finset.mem_filter] at hj
        split_ifs at hmem with hl
        · simp only [Finset.mem_singleton] at hmem
          subst hmem
          simp [lastIdx] at hj
        · exact (Finset.notMem_empty _ hmem).elim
    have ih_r (r : Bool) (hstep_r : (hitUpdate n cap q x r).step.val = n + (bPref ++ [x]).length)
        (hbuf_r : hitPhase2BufValid (bPref ++ [x]) (hitUpdate n cap q x r).buf.1) :=
      ih (bPref ++ [x]) (by simp; omega) (hitUpdate n cap q x r) hstep_r hbuf_r (next x r)
    have hlt2 : n + bPref.length < 2 * n := by omega
    have hstepF : (hitUpdate n cap q x false).step.val = n + (bPref ++ [x]).length := by
      simp [hitUpdate, hqStep, hlt2, add_assoc]
    have hbufF : hitPhase2BufValid (bPref ++ [x]) (hitUpdate n cap q x false).buf.1 := by
      intro i hi
      have hi' : i ∈ q.buf.1 := by simpa [hitUpdate, hn1, hn2] using hi
      obtain ⟨hii, heq⟩ := hqBuf i hi'
      exact ⟨by simp; omega, by simpa [List.getElem_append_left hii] using heq⟩
    have hlenF : (hitUpdate n cap q x false).buf.1.length = q.buf.1.length := by
      simp [hitUpdate, hn1, hn2]
    have hhitF : hitPhase2Hit a (hitUpdate n cap q x false).buf.1 = hitPhase2Hit a q.buf.1 := by
      simp [hitUpdate, hn1, hn2]
    have hihF := ih_r false hstepF hbufF
    rw [hlenF, hhitF] at hihF
    have hstepT : (hitUpdate n cap q x true).step.val = n + (bPref ++ [x]).length := by
      by_cases hcond : x = true ∧ q.buf.1.length < cap <;>
        simp [hitUpdate, hqStep, hlt2, hcond, add_assoc]
    have hbufT : hitPhase2BufValid (bPref ++ [x]) (hitUpdate n cap q x true).buf.1 := by
      intro i hi
      have hq_sub : q.step.val - n = bPref.length := by omega
      by_cases hcond : x = true ∧ q.buf.1.length < cap
      · simp only [hitUpdate, hn1, hn2, ↓reduceDIte, hcond.1, hcond.2, and_self,
          List.mem_append, List.mem_singleton] at hi
        rcases hi with hi | rfl
        · obtain ⟨hii, heq⟩ := hqBuf i hi
          exact ⟨by simp; omega, by simpa [List.getElem_append_left hii] using heq⟩
        · exact ⟨by simp [hq_sub], by simp [hq_sub, hcond.1]⟩
      · have hi' : i ∈ q.buf.1 := by
          by_cases hx : x = true
          · have hnc : ¬ q.buf.1.length < cap := fun hc => hcond ⟨hx, hc⟩
            simpa [hitUpdate, hn1, hn2, hx, hnc] using hi
          · simpa [hitUpdate, hn1, hn2, hx] using hi
        obtain ⟨hii, heq⟩ := hqBuf i hi'
        exact ⟨by simp; omega, by simpa [List.getElem_append_left hii] using heq⟩
    have hihT := ih_r true hstepT hbufT
    have hp0 : (0 : ℝ) ≤ p := p.2
    have h1p0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr (show (p : ℝ) ≤ 1 from hp)
    split_ifs with hhit hlt
    · have hhitT : hitPhase2Hit a (hitUpdate n cap q x true).buf.1 = true := by
        rw [hitPhase2Hit_iff]
        rcases (hitPhase2Hit_iff a q.buf.1).mp hhit with ⟨i, hi, hai⟩
        by_cases hcond : x = true ∧ q.buf.1.length < cap
        · exact ⟨i, by simp [hitUpdate, hn1, hn2, hcond.1, hcond.2, hi], hai⟩
        · refine ⟨i, ?_, hai⟩
          by_cases hx : x = true
          · have hnc : ¬ q.buf.1.length < cap := fun hc => hcond ⟨hx, hc⟩
            simp [hitUpdate, hn1, hn2, hx, hnc, hi]
          · simp [hitUpdate, hn1, hn2, hx, hi]
      simp only [hhitT, ↓reduceIte, hhit] at hihT hihF ⊢
      nlinarith
    · have hneed'_le : m < Nat.ceil ((n : ℝ) * w) -
      hitPhase2SeenI a (bPref ++ [x]) (by simp; omega) := by
        rw [hseen_step]
        split_ifs <;> omega
      have hihF0 : (((hitStreamAlg n cap p hp).runFrom (hitUpdate n cap q x false)
          (next x false)).toOuterMeasure
          {u | ¬ hitStreamRel n w (List.ofFn a ++ (bPref ++ [x]) ++ u.1) u.2}).toReal ≤ 0 := by
        simpa [hhit, hneed'_le] using hihF
      have hihT0 : (((hitStreamAlg n cap p hp).runFrom (hitUpdate n cap q x true)
          (next x true)).toOuterMeasure
          {u | ¬ hitStreamRel n w (List.ofFn a ++ (bPref ++ [x]) ++ u.1) u.2}).toReal ≤ 0 := by
        by_cases hhitT : hitPhase2Hit a (hitUpdate n cap q x true).buf.1 = true
        · simpa [hhitT] using hihT
        · simpa [hhitT, hneed'_le] using hihT
      nlinarith
    · by_cases hcap : q.buf.1.length < cap
      · have hcap_eq : cap - q.buf.1.length = (cap - (q.buf.1.length + 1)) + 1 := by omega
        by_cases hneed0 : need = 0
        · have hpow : (1 - (p : ℝ)) ^ need = 1 := by simp [hneed0]
          have hfo_nn : 0 ≤ hitFOver (p : ℝ) (m + 1) (cap - q.buf.1.length) :=
            hitFOver_nonneg hp0 hp (m + 1) _
          have hltF := toReal_toOuterMeasure_le_one_p3
            ((hitStreamAlg n cap p hp).runFrom (hitUpdate n cap q x false) (next x false))
            {u | ¬ hitStreamRel n w (List.ofFn a ++ (bPref ++ [x]) ++ u.1) u.2}
          have hltT := toReal_toOuterMeasure_le_one_p3
            ((hitStreamAlg n cap p hp).runFrom (hitUpdate n cap q x true) (next x true))
            {u | ¬ hitStreamRel n w (List.ofFn a ++ (bPref ++ [x]) ++ u.1) u.2}
          nlinarith
        · have hneed_pos : 1 ≤ need := Nat.pos_of_ne_zero hneed0
          by_cases hax : a k₀ = true ∧ x = true
          · have hhitT : hitPhase2Hit a (hitUpdate n cap q x true).buf.1 = true := by
              rw [hitPhase2Hit_iff]
              refine ⟨k₀, ?_, hax.1⟩
              simp [hitUpdate, hn1, hn2, hax.2, hcap, hk₀_eq]
            have hneed' :
                Nat.ceil ((n : ℝ) * w) - hitPhase2SeenI a (bPref ++ [x]) (by simp; omega) =
                  need - 1 := by
              have h1 : (if a k₀ = true ∧ x = true then 1 else 0) = 1 := by simp [hax]
              rw [hseen_step, h1]
              dsimp [need]
              omega
            have hltT : (((hitStreamAlg n cap p hp).runFrom (hitUpdate n cap q x true)
                (next x true)).toOuterMeasure
                {u | ¬ hitStreamRel n w (List.ofFn a ++ (bPref ++ [x]) ++ u.1) u.2}).toReal ≤
                  0 := by
              simpa [hhitT] using hihT
            have hltF : (((hitStreamAlg n cap p hp).runFrom (hitUpdate n cap q x false)
                (next x false)).toOuterMeasure
                {u | ¬ hitStreamRel n w (List.ofFn a ++ (bPref ++ [x]) ++ u.1) u.2}).toReal ≤
                  (1 - (p : ℝ)) ^ (need - 1) + hitFOver (p : ℝ) m (cap - q.buf.1.length) := by
              rw [hneed'] at hihF
              by_cases hmlt : m < need - 1
              · simp only [hhit, Bool.false_eq_true, ↓reduceIte, hmlt] at hihF
                have hpow_nn : 0 ≤ (1 - (p : ℝ)) ^ (need - 1) := pow_nonneg h1p0 _
                have hfo_nn : 0 ≤ hitFOver (p : ℝ) m (cap - q.buf.1.length) :=
                  hitFOver_nonneg hp0 hp m _
                linarith
              · simp only [hhit, Bool.false_eq_true, ↓reduceIte, hmlt] at hihF
                exact hihF
            have hfo_step : hitFOver (p : ℝ) (m + 1) (cap - q.buf.1.length) =
                (p : ℝ) * hitFOver (p : ℝ) m (cap - (q.buf.1.length + 1)) +
                  (1 - (p : ℝ)) * hitFOver (p : ℝ) m (cap - q.buf.1.length) := by
              rw [hcap_eq, hitFOver, ← hcap_eq]
            have hpow_succ : (1 - (p : ℝ)) ^ need = (1 - (p : ℝ)) * (1 - (p : ℝ)) ^ (need - 1) := by
              conv_lhs => rw [show need = (need - 1) + 1 by omega, pow_succ']
            have hfo_T_nn : 0 ≤ hitFOver (p : ℝ) m (cap - (q.buf.1.length + 1)) :=
              hitFOver_nonneg hp0 hp m _
            rw [hfo_step, hpow_succ]
            nlinarith [mul_nonneg hp0 hfo_T_nn]
          · have hneed' :
                Nat.ceil ((n : ℝ) * w) - hitPhase2SeenI a (bPref ++ [x]) (by simp; omega) =
                  need := by
              have h0 : (if a k₀ = true ∧ x = true then 1 else 0) = 0 := by simp [hax]
              rw [hseen_step, h0, add_zero]
            have hltF : (((hitStreamAlg n cap p hp).runFrom (hitUpdate n cap q x false)
                (next x false)).toOuterMeasure
                {u | ¬ hitStreamRel n w (List.ofFn a ++ (bPref ++ [x]) ++ u.1) u.2}).toReal ≤
                  (1 - (p : ℝ)) ^ need + hitFOver (p : ℝ) m (cap - q.buf.1.length) := by
              rw [hneed'] at hihF
              by_cases hmlt : m < need
              · simp only [hhit, Bool.false_eq_true, ↓reduceIte, hmlt] at hihF
                have hpow_nn : 0 ≤ (1 - (p : ℝ)) ^ need := pow_nonneg h1p0 _
                have hfo_nn : 0 ≤ hitFOver (p : ℝ) m (cap - q.buf.1.length) :=
                  hitFOver_nonneg hp0 hp m _
                linarith
              · simp only [hhit, Bool.false_eq_true, ↓reduceIte, hmlt] at hihF
                exact hihF
            have hfoT_le :
                hitFOver (p : ℝ) m (cap - (hitUpdate n cap q x true).buf.1.length) ≤
                  hitFOver (p : ℝ) m (cap - (q.buf.1.length + 1)) := by
              by_cases hx : x = true
              · have hlenT : (hitUpdate n cap q x true).buf.1.length = q.buf.1.length + 1 := by
                  simp [hitUpdate, hn1, hn2, hx, hcap]
                rw [hlenT]
              · have hlenT : (hitUpdate n cap q x true).buf.1.length = q.buf.1.length := by
                  simp [hitUpdate, hn1, hn2, hx]
                rw [hlenT, hcap_eq]
                exact hitFOver_antitone hp0 hp m _
            have hltT : (((hitStreamAlg n cap p hp).runFrom (hitUpdate n cap q x true)
                (next x true)).toOuterMeasure
                {u | ¬ hitStreamRel n w (List.ofFn a ++ (bPref ++ [x]) ++ u.1) u.2}).toReal ≤
                  (1 - (p : ℝ)) ^ need + hitFOver (p : ℝ) m (cap - (q.buf.1.length + 1)) := by
              rw [hneed'] at hihT
              by_cases hhitT : hitPhase2Hit a (hitUpdate n cap q x true).buf.1 = true
              · simp only [hhitT, ↓reduceIte] at hihT
                have hpow_nn : 0 ≤ (1 - (p : ℝ)) ^ need := pow_nonneg h1p0 _
                have hfo_nn : 0 ≤ hitFOver (p : ℝ) m (cap - (q.buf.1.length + 1)) :=
                  hitFOver_nonneg hp0 hp m _
                linarith
              · by_cases hmlt : m < need
                · simp only [hhitT, Bool.false_eq_true, ↓reduceIte, hmlt] at hihT
                  have hpow_nn : 0 ≤ (1 - (p : ℝ)) ^ need := pow_nonneg h1p0 _
                  have hfo_nn : 0 ≤ hitFOver (p : ℝ) m (cap - (q.buf.1.length + 1)) :=
                    hitFOver_nonneg hp0 hp m _
                  linarith
                · simp only [hhitT, Bool.false_eq_true, ↓reduceIte, hmlt] at hihT
                  linarith
            have hfo_step : hitFOver (p : ℝ) (m + 1) (cap - q.buf.1.length) =
                (p : ℝ) * hitFOver (p : ℝ) m (cap - (q.buf.1.length + 1)) +
                  (1 - (p : ℝ)) * hitFOver (p : ℝ) m (cap - q.buf.1.length) := by
              rw [hcap_eq, hitFOver, ← hcap_eq]
            rw [hfo_step]
            nlinarith
      · have hzero : cap - q.buf.1.length = 0 := by omega
        rw [hzero, hitFOver]
        have hpow_nn : 0 ≤ (1 - (p : ℝ)) ^ need := pow_nonneg h1p0 _
        have hltF := toReal_toOuterMeasure_le_one_p3
          ((hitStreamAlg n cap p hp).runFrom (hitUpdate n cap q x false) (next x false))
          {u | ¬ hitStreamRel n w (List.ofFn a ++ (bPref ++ [x]) ++ u.1) u.2}
        have hltT := toReal_toOuterMeasure_le_one_p3
          ((hitStreamAlg n cap p hp).runFrom (hitUpdate n cap q x true) (next x true))
          {u | ¬ hitStreamRel n w (List.ofFn a ++ (bPref ++ [x]) ++ u.1) u.2}
        nlinarith

private lemma hitStreamAlg_phase1 {n cap : ℕ} {w : ℝ} {p : ℝ≥0} (hp : p ≤ 1)
    (hcap_bd : (cap : ℝ) ≤ 100 * Real.logb 2 (n : ℝ) / w) :
    ∀ (rem₁ : ℕ) (aPref : List Bool), aPref.length + rem₁ = n →
      ∀ (q : HitState n cap), q.step.val = aPref.length → q.buf.1 = [] →
      ∀ {m : ℕ}, m = n + rem₁ → ∀ (adv : StreamingAdversary Bool Bool m),
      (((hitStreamAlg n cap p hp).runFrom q adv).toOuterMeasure
        {u | ¬ hitStreamRel n w (aPref ++ u.1) u.2}).toReal ≤
          (1 - (p : ℝ)) ^ Nat.ceil ((n : ℝ) * w) + hitFOver (p : ℝ) n cap := by
  intro rem₁
  induction rem₁ with
  | zero =>
    intro aPref ha q hqStep hqBuf m hm adv
    subst m
    let a : Fin n → Bool := fun j => aPref[j.val]'(by omega)
    have ha_eq : aPref = List.ofFn a := by
      refine List.ext_getElem (by simp; omega) fun i _ _ => by simp [a, List.getElem_ofFn]
    have hqBufV : hitPhase2BufValid ([] : List Bool) q.buf.1 := by
      simp [hitPhase2BufValid, hqBuf]
    have hph2 := hitStreamAlg_phase2 hp hcap_bd a n [] (by simp) q (by simp [hqStep]; omega)
      hqBufV adv
    have hseen0 : hitPhase2SeenI a ([] : List Bool) (by simp) = 0 := by
      simp [hitPhase2SeenI]
    simp only [hqBuf, hitPhase2Hit, List.any_nil, Bool.false_eq_true, ↓reduceIte, hseen0,
      Nat.sub_zero, List.length_nil] at hph2
    rw [ha_eq]
    have hpow_nn : 0 ≤ (1 - (p : ℝ)) ^ Nat.ceil ((n : ℝ) * w) :=
      pow_nonneg (sub_nonneg.mpr (show (p : ℝ) ≤ 1 from hp)) _
    have hfo_nn : 0 ≤ hitFOver (p : ℝ) n cap := hitFOver_nonneg p.2 hp n cap
    simpa only [List.append_nil] using hph2.trans (by split_ifs <;> linarith)
  | succ rem' ih =>
    intro aPref ha q hqStep hqBuf m hm adv
    subst m
    cases adv with | cons pick next =>
    refine runFrom_cons_toReal_le_p3 (hitStreamAlg n cap p hp) q pick next _ fun a' r => ?_
    have hn1 : q.step.val < n := by omega
    have hupd : (hitStreamAlg n cap p hp).update q a' r =
        ⟨⟨q.step.val + 1, by omega⟩, q.buf⟩ := by
      simp [hitStreamAlg, hitUpdate, hn1]
    rw [hupd]
    have hih := ih (aPref ++ [a']) (by simp; omega)
      ⟨⟨q.step.val + 1, by omega⟩, q.buf⟩ (by simp [hqStep]) hqBuf rfl (next a' r)
    simpa only [Set.mem_ofPred_eq, List.append_assoc, List.singleton_append] using hih

/-- **Lemma 23** (streaming): for `n ≥ 2` and `w ∈ (0, 1]`, `hit_{n,w}` can be solved in
white-box streaming with probability at least `2/3` using `O((log^2 n) / w)` bits of space. -/
theorem lemma_23_hit_streaming :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {w : ℝ}, 2 ≤ n → 0 < w → w ≤ 1 →
      ∃ σ : Type, ∃ S : WhiteBoxStreaming σ Bool (Finset (Fin n)) Bool, ∃ b : ℕ,
        S.SpaceLE b ∧ S.Solves (2 * n) (2 / 3) (hitStreamRel n w) ∧
        (b : ℝ) ≤ C * ((Real.logb 2 (n : ℝ)) ^ 2 / w) := by
  refine ⟨80, by norm_num, fun {n w} hn hw0 hw1 => ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_r : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_n_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.logb, one_le_div hlog2_pos]
    exact Real.log_le_log (by norm_num) hn_r
  have hlogn2_pos : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
  have hn2_sq : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by nlinarith
  have hlog_n2_le : Real.log ((n : ℝ) + 2) ≤ 2 * Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hn2_sq
    rw [Real.log_pow] at h1
    simpa using h1
  have hlog_le_b : Real.log (n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.logb]
    exact le_div_self (Real.log_nonneg (by linarith)) hlog2_pos log_two_lt_one_p3.le
  let p_r : ℝ := min 1 (3 * Real.log ((n : ℝ) + 2) / ((n : ℝ) * w))
  have hp_r0 : 0 ≤ p_r := le_min zero_le_one (by positivity)
  have hp_r1 : p_r ≤ 1 := min_le_left _ _
  let p : ℝ≥0 := ⟨p_r, hp_r0⟩
  have hp : p ≤ 1 := hp_r1
  let cap : ℕ := Nat.ceil (12 * Real.log ((n : ℝ) + 2) / w)
  have hcap_le_25 : (cap : ℝ) ≤ 25 * Real.logb 2 (n : ℝ) / w := by
    have h1 : (cap : ℝ) ≤ 12 * Real.log ((n : ℝ) + 2) / w + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h1_le : 1 ≤ Real.logb 2 (n : ℝ) / w := (one_le_div hw0).mpr (hw1.trans hlog_n_ge1)
    have hmul : 12 * Real.log ((n : ℝ) + 2) / w ≤ 24 * Real.logb 2 (n : ℝ) / w := by
      have : 12 * Real.log ((n : ℝ) + 2) ≤ 24 * Real.logb 2 (n : ℝ) := by linarith
      exact div_le_div_of_nonneg_right this hw0.le
    calc (cap : ℝ) ≤ 24 * Real.logb 2 (n : ℝ) / w + 1 := by linarith
      _ ≤ 24 * Real.logb 2 (n : ℝ) / w + Real.logb 2 (n : ℝ) / w := by linarith
      _ = 25 * Real.logb 2 (n : ℝ) / w := by ring
  have hcap_bd : (cap : ℝ) ≤ 100 * Real.logb 2 (n : ℝ) / w := by
    have hnn : 0 ≤ Real.logb 2 (n : ℝ) / w := by positivity
    calc (cap : ℝ) ≤ 25 * Real.logb 2 (n : ℝ) / w := hcap_le_25
      _ = 25 * (Real.logb 2 (n : ℝ) / w) := by ring
      _ ≤ 100 * (Real.logb 2 (n : ℝ) / w) := by linarith
      _ = 100 * Real.logb 2 (n : ℝ) / w := by ring
  let b : ℕ := Nat.clog 2 ((2 * n + 1) * (cap + 1) * (n + 1) ^ cap)
  refine ⟨HitState n cap, hitStreamAlg n cap p hp, b, hitStreamAlg_space p hp, ?_, ?_⟩
  · intro adv
    have hfail := hitStreamAlg_phase1 (cap := cap) (w := w) hp hcap_bd n [] (by simp)
      (hitStreamAlg n cap p hp).init rfl rfl (by omega : 2 * n = n + n) adv
    simp only [List.nil_append] at hfail
    have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      ((hitStreamAlg n cap p hp).runFrom (hitStreamAlg n cap p hp).init adv)
      {u | hitStreamRel n w u.1 u.2}
    have hcompl_eq :
        ({u | hitStreamRel n w u.1 u.2} : Set (List Bool × Finset (Fin n)))ᶜ =
          {u | ¬ hitStreamRel n w u.1 u.2} := rfl
    rw [hcompl_eq] at hcomp
    have hmiss : (1 - (p : ℝ)) ^ Nat.ceil ((n : ℝ) * w) ≤ 1 / 27 := by
      by_cases hp1_eq : (p : ℝ) = 1
      · have hceil_pos : 1 ≤ Nat.ceil ((n : ℝ) * w) := Nat.ceil_pos.mpr (by positivity)
        rw [hp1_eq, sub_self, zero_pow (by omega)]
        norm_num
      · have hp_eq : (p : ℝ) = 3 * Real.log ((n : ℝ) + 2) / ((n : ℝ) * w) := by
          have hlt : p_r < 1 := lt_of_le_of_ne hp_r1 hp1_eq
          have hlt2 : 3 * Real.log ((n : ℝ) + 2) / ((n : ℝ) * w) < 1 :=
            (min_lt_iff.mp hlt).resolve_left (lt_irrefl _)
          exact min_eq_right hlt2.le
        have hbase : 1 - (p : ℝ) ≤ Real.exp (-(p : ℝ)) := by
          linarith [Real.add_one_le_exp (-(p : ℝ))]
        have hbase_nn : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr (show (p : ℝ) ≤ 1 from hp)
        have hpow_le : (1 - (p : ℝ)) ^ Nat.ceil ((n : ℝ) * w) ≤
            (Real.exp (-(p : ℝ))) ^ Nat.ceil ((n : ℝ) * w) :=
          pow_le_pow_left₀ hbase_nn hbase _
        rw [← Real.exp_nat_mul] at hpow_le
        have hnw_le : (n : ℝ) * w ≤ (Nat.ceil ((n : ℝ) * w) : ℝ) := Nat.le_ceil _
        have hexp_le : (Nat.ceil ((n : ℝ) * w) : ℝ) * -(p : ℝ) ≤
            -(3 * Real.log ((n : ℝ) + 2)) := by
          rw [hp_eq]
          have hpos_rhs : 0 ≤ 3 * Real.log ((n : ℝ) + 2) / ((n : ℝ) * w) := by positivity
          have hmul : 3 * Real.log ((n : ℝ) + 2) ≤
              (Nat.ceil ((n : ℝ) * w) : ℝ) * (3 * Real.log ((n : ℝ) + 2) / ((n : ℝ) * w)) := by
            calc 3 * Real.log ((n : ℝ) + 2)
                = (n : ℝ) * w * (3 * Real.log ((n : ℝ) + 2) / ((n : ℝ) * w)) := by field_simp
              _ ≤ (Nat.ceil ((n : ℝ) * w) : ℝ) * (3 * Real.log ((n : ℝ) + 2) / ((n : ℝ) * w)) :=
                  mul_le_mul_of_nonneg_right hnw_le hpos_rhs
          linarith
        have h27 : Real.exp (-(3 * Real.log ((n : ℝ) + 2))) ≤ 1 / 27 := by
          have hpow9 : (9 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
          have hpow27 : (27 : ℝ) ≤ ((n : ℝ) + 2) ^ 3 := by nlinarith
          rw [show -(3 * Real.log ((n : ℝ) + 2)) = Real.log (((n : ℝ) + 2) ^ (-3 : ℤ)) by
            rw [Real.log_zpow]; ring, Real.exp_log (by positivity), zpow_neg,
            show ((n : ℝ) + 2) ^ (3 : ℤ) = ((n : ℝ) + 2) ^ 3 by norm_cast, ← one_div]
          exact one_div_le_one_div_of_le (by norm_num) hpow27
        exact hpow_le.trans ((Real.exp_le_exp.mpr hexp_le).trans h27)
    have hover : hitFOver (p : ℝ) n cap ≤ 1 / 9 := by
      let μ : ℝ := 6 * Real.log ((n : ℝ) + 2) / w
      have hμ : (n : ℝ) * (p : ℝ) ≤ μ := by
        have hp_le : (p : ℝ) ≤ 3 * Real.log ((n : ℝ) + 2) / ((n : ℝ) * w) := min_le_right _ _
        calc (n : ℝ) * (p : ℝ)
            ≤ (n : ℝ) * (3 * Real.log ((n : ℝ) + 2) / ((n : ℝ) * w)) :=
              mul_le_mul_of_nonneg_left hp_le hn_pos.le
          _ = 3 * Real.log ((n : ℝ) + 2) / w := by field_simp
          _ ≤ μ := div_le_div_of_nonneg_right (by linarith) hw0.le
      have hcap : 2 * μ ≤ (cap : ℝ) := by
        calc 2 * μ = 12 * Real.log ((n : ℝ) + 2) / w := by dsimp [μ]; ring
          _ ≤ (cap : ℝ) := Nat.le_ceil _
      have hch := hitFOver_chernoff_le p.2 hp hμ hcap
      have h9 : Real.exp (- (μ / 3)) ≤ 1 / 9 := by
        have hpow9 : (9 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
        have hmu_ge : 2 * Real.log ((n : ℝ) + 2) ≤ μ / 3 := by
          rw [← show 2 * Real.log ((n : ℝ) + 2) / w = μ / 3 by dsimp [μ]; ring]
          exact le_div_self (by positivity) hw0 hw1
        have hlog9 : Real.exp (-(2 * Real.log ((n : ℝ) + 2))) ≤ 1 / 9 := by
          rw [show -(2 * Real.log ((n : ℝ) + 2)) = Real.log (((n : ℝ) + 2) ^ (-2 : ℤ)) by
            rw [Real.log_zpow]; ring, Real.exp_log (by positivity), zpow_neg,
            show ((n : ℝ) + 2) ^ (2 : ℤ) = ((n : ℝ) + 2) ^ 2 by norm_cast, ← one_div]
          exact one_div_le_one_div_of_le (by norm_num) hpow9
        exact (Real.exp_le_exp.mpr (by linarith)).trans hlog9
      exact hch.trans h9
    linarith
  · have hN_pos : 1 ≤ (2 * n + 1) * (cap + 1) * (n + 1) ^ cap := by
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos (by omega) _)
    have hclog := clog_le_logb_add_one_p3 hN_pos
    have hlogb_N :
        Real.logb 2 (((2 * n + 1) * (cap + 1) * (n + 1) ^ cap : ℕ) : ℝ) =
          Real.logb 2 (2 * (n : ℝ) + 1) + Real.logb 2 ((cap : ℝ) + 1) +
            (cap : ℝ) * Real.logb 2 ((n : ℝ) + 1) := by
      push_cast
      rw [Real.logb, Real.logb, Real.logb, Real.logb,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      ring
    have h2n1 : Real.logb 2 (2 * (n : ℝ) + 1) ≤ Real.logb 2 (n : ℝ) + 2 := by
      have h4n : 2 * (n : ℝ) + 1 ≤ 4 * (n : ℝ) := by linarith
      rw [Real.logb, Real.logb]
      have hlog_mul := Real.log_le_log (by positivity) h4n
      rw [Real.log_mul (by norm_num) (by positivity)] at hlog_mul
      have hlog4 : Real.log 4 / Real.log 2 = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        push_cast
        rw [mul_div_cancel_right₀ _ hlog2_pos.ne']
      calc Real.log (2 * ↑n + 1) / Real.log 2
          ≤ (Real.log 4 + Real.log ↑n) / Real.log 2 :=
            div_le_div_of_nonneg_right hlog_mul hlog2_pos.le
        _ = Real.log ↑n / Real.log 2 + Real.log 4 / Real.log 2 := by ring
        _ = Real.log ↑n / Real.log 2 + 2 := by rw [hlog4]
    have hcap_log : Real.logb 2 ((cap : ℝ) + 1) ≤ (cap : ℝ) := by
      have hpow : cap + 1 ≤ 2 ^ cap := by
        have := Nat.lt_pow_self (a := 2) (n := cap) (by norm_num)
        omega
      have hpow_r : ((cap : ℝ) + 1) ≤ (2 : ℝ) ^ (cap : ℝ) := by
        rw [show (2 : ℝ) ^ (cap : ℝ) = ((2 ^ cap : ℕ) : ℝ) by norm_cast]
        exact_mod_cast hpow
      exact (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)).mpr hpow_r
    have hn1_log : Real.logb 2 ((n : ℝ) + 1) ≤ 2 * Real.logb 2 (n : ℝ) := by
      have hsq : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith
      rw [Real.logb, Real.logb]
      have h1 := Real.log_le_log (by positivity) hsq
      rw [Real.log_pow] at h1
      calc Real.log (↑n + 1) / Real.log 2
          ≤ ((2 : ℕ) * Real.log ↑n) / Real.log 2 := div_le_div_of_nonneg_right h1 hlog2_pos.le
        _ = 2 * (Real.log ↑n / Real.log 2) := by norm_num; ring
    let W := (Real.logb 2 (n : ℝ)) ^ 2 / w
    have hlog_sq : Real.logb 2 (n : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ 2 := by nlinarith
    have hW1 : 1 ≤ W := by
      dsimp only [W]
      rw [one_le_div hw0]
      nlinarith
    have hlog_W : Real.logb 2 (n : ℝ) ≤ W := by
      dsimp only [W]
      rw [le_div_iff₀ hw0]
      nlinarith
    have hcap_W : (cap : ℝ) ≤ 25 * W := by
      have : 25 * Real.logb 2 (n : ℝ) / w ≤ 25 * W := by
        calc 25 * Real.logb 2 (n : ℝ) / w
            ≤ 25 * ((Real.logb 2 (n : ℝ)) ^ 2) / w :=
              div_le_div_of_nonneg_right (by nlinarith) hw0.le
          _ = 25 * W := by dsimp [W]; ring
      exact hcap_le_25.trans this
    have hcap_n_W : (cap : ℝ) * Real.logb 2 ((n : ℝ) + 1) ≤ 50 * W := by
      calc (cap : ℝ) * Real.logb 2 ((n : ℝ) + 1)
          ≤ (cap : ℝ) * (2 * Real.logb 2 (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hn1_log (Nat.cast_nonneg _)
        _ ≤ (25 * Real.logb 2 (n : ℝ) / w) * (2 * Real.logb 2 (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hcap_le_25 (by linarith)
        _ = 50 * W := by dsimp [W]; ring
    have hb_eq : (b : ℝ) ≤ 80 * W := by linarith
    simpa [W] using hb_eq

/-- **Lemma 23** (2-party white-box communication): for `n ≥ 2` and `w ∈ (0, 1]`, `hit_{n,w}`
has a 2-party white-box communication protocol with probability at least `2/3` and communication at
most `O((log^2 n) / w)`. -/
theorem lemma_23_hit_comm :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {w : ℝ}, 2 ≤ n → 0 < w → w ≤ 1 →
      ∃ π : WhiteBoxProtocol.{0, 0, 0, 0} 1 (fun _ : Fin 2 => Fin n → Bool) (Finset (Fin n)),
        ∃ b : ℕ, π.CommLE b ∧ π.Solves (2 / 3) (hitRel n w) ∧
          (b : ℝ) ≤ C * ((Real.logb 2 (n : ℝ)) ^ 2 / w) := by
  obtain ⟨C, hC, hS⟩ := lemma_23_hit_streaming
  refine ⟨C, hC, fun {n w} hn hw0 hw1 => ?_⟩
  obtain ⟨σ, S, b, hSpace, hSol, hb⟩ := hS hn hw0 hw1
  have hlen : ∀ (j : Fin 2) (s : Fin n → Bool), (List.ofFn s).length = n :=
    fun _ _ => List.length_ofFn
  have hsum : ∑ _i : Fin 2, n = 2 * n := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hSol' : S.Solves (∑ _i : Fin 2, n) (2 / 3) (hitStreamRel n w) := by
    simpa [hsum] using hSol
  obtain ⟨π, hComm, hπ⟩ := observation_7_streaming_to_communication (rel := hitRel n w)
    S hSpace 1 (fun _ => n) (fun _ => List.ofFn) hlen id (fun x y hy => hy x rfl) hSol'
  exact ⟨π, b, hComm, hπ, hb⟩

end Lemma23

section Lemma25AndTheorems

private lemma log_sq_le_sqrt {y : ℝ} (hy : 1 ≤ y) :
    (Real.log y) ^ 2 ≤ 16 * Real.sqrt y := by
  let u := Real.sqrt (Real.sqrt y)
  have hu0 : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have husq : u ^ 2 = Real.sqrt y := Real.sq_sqrt (Real.sqrt_nonneg y)
  have hu4 : u ^ 4 = y := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt y) ^ 2 := by rw [husq]
      _ = y := Real.sq_sqrt (by linarith)
  have hlog_u : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu0).trans (by linarith)
  have hlog_y : Real.log y = 4 * Real.log u := by
    rw [← hu4, Real.log_pow]
    norm_num
  have h0 : 0 ≤ Real.log y := Real.log_nonneg hy
  calc (Real.log y) ^ 2 = 16 * (Real.log u) ^ 2 := by rw [hlog_y]; ring
    _ ≤ 16 * u ^ 2 := by
        gcongr
        have hlu0 : 0 ≤ Real.log u := by
          have : 0 ≤ 4 * Real.log u := by rw [← hlog_y]; exact h0
          linarith
        nlinarith
    _ = 16 * Real.sqrt y := by rw [husq]

/-- **Lemma 25** (`2SI_{n,w}`): there exist `w ∈ (0, 1/4)`, threshold `N₀ ≥ 2`, and constant
`c > 0` such that for all `n ≥ N₀`, any deterministic one-way protocol solving `2SI_{n,w}`
requires at least `c * n` bits of communication. -/
theorem lemma_25_twoSI_lower :
    ∃ w : ℝ, 0 < w ∧ w < 1 / 4 ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ {n C : ℕ} {Msg : Type*}, N₀ ≤ n →
        ∀ p : DetOneWayProtocol 1 (fun _ : Fin 2 => Finset (Fin n)) (Finset (Fin n)) Msg,
          p.CommLE C → p.Solves (twoSIRel n w) → c * (n : ℝ) ≤ (C : ℝ) := by
  classical
  obtain ⟨t, ht1, w, hw0, hw1, c, hc, h20⟩ := lemma_20_threeSI_lower
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B : ℝ := 100 * (2 + Real.logb 2 ((t : ℝ) + 1)) / w + 2
  have hlogt0 : 0 ≤ Real.logb 2 ((t : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ t + 1))
  have hB0 : 0 < B := by positivity
  let R₀ : ℝ := 32 * B / ((Real.log 2) ^ 2 * c) + 2
  let N₀ : ℕ := max 2 (Nat.ceil (R₀ ^ 2))
  refine ⟨w, hw0, hw1, N₀, le_max_left _ _, c / 2, by positivity,
    fun {n C Msg} hn p hComm hSol => ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_n1 : 1 ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.logb, one_le_div hlog2_pos]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
  let cap : ℕ := Nat.floor (100 * Real.logb 2 (n : ℝ) / w)
  let L : ℕ := Nat.clog 2 ((cap + 1) * (n * t + 1) ^ cap)
  let Msg' := Msg × { l : List (Fin n × Fin t) // l.length ≤ cap }
  let q : DetOneWayProtocol 2 (threeSIInputs n t) Bool Msg' :=
    { init := (p.init, ⟨[], Nat.zero_le cap⟩)
      step := fun i msg x => match i with
        | ⟨0, _⟩ => (p.step 0 msg.1 x, ⟨[], Nat.zero_le cap⟩)
        | ⟨1, _⟩ =>
          let X' := p.final msg.1 x.1
          if hcard : X'.card ≤ cap then
            (msg.1, ⟨X'.toList.map (fun idx => (idx, x.2 idx)),
              by simpa [List.length_map, Finset.length_toList] using hcard⟩)
          else (msg.1, ⟨[], Nat.zero_le cap⟩)
      final := fun msg x =>
        match msg.2.1.find? (fun e => decide (e.1 ∈ x.1)) with
        | some (idx, b_idx) => decide (b_idx = x.2 idx)
        | none => false }
  have hqComm : q.CommLE (C + L) := by
    obtain ⟨encM, hencM⟩ := hComm
    have hcard_L : Fintype.card { l : List (Fin n × Fin t) // l.length ≤ cap } ≤
        Fintype.card (Cslib.BitString L) := by
      have h1 := hitListLeCap_card_le (Fin n × Fin t) cap
      simp only [Fintype.card_prod, Fintype.card_fin] at h1
      have h2 : Fintype.card { l : List (Fin n × Fin t) // l.length ≤ cap } ≤ 2 ^ L :=
        h1.trans (Nat.le_pow_clog (by decide) _)
      simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h2
    obtain ⟨encL⟩ := Function.Embedding.nonempty_of_card_le hcard_L
    let enc' : Msg' → Cslib.BitString (C + L) := fun ⟨m, l⟩ idx =>
      if hi : idx.val < C then encM m ⟨idx.val, hi⟩ else encL l ⟨idx.val - C, by omega⟩
    refine ⟨enc', fun ⟨m₁, l₁⟩ ⟨m₂, l₂⟩ heq => ?_⟩
    have hm : m₁ = m₂ := by
      refine hencM (funext fun i => ?_)
      have hi := congrFun heq ⟨i.val, by omega⟩
      simpa [enc', i.isLt] using hi
    have hl : l₁ = l₂ := by
      refine encL.injective (funext fun j => ?_)
      have hj := congrFun heq ⟨C + j.val, by omega⟩
      have hnC : ¬ C + j.val < C := by omega
      simpa [enc', hnC] using hj
    rw [hm, hl]
  have hqSol : q.Solves (threeSIRel n t w) := by
    intro x hXC hcard
    let X_A : Finset (Fin n) := x 0
    let X_B : Finset (Fin n) := (x 1).1
    let g_B : Fin n → Fin t := (x 1).2
    let X_C : Finset (Fin n) := (x 2).1
    let g_C : Fin n → Fin t := (x 2).2
    let y2 : Fin 2 → Finset (Fin n) := ![X_A, X_B]
    have h2SI := hSol y2
    let X' := p.final (p.step 0 p.init X_A) X_B
    have hX'spec : (X'.card : ℝ) ≤ 100 * Real.logb 2 (n : ℝ) / w ∧
        (((X_A ∩ X_B).card : ℝ) < (n : ℝ) * w ∨ (X' ∩ (X_A ∩ X_B)).Nonempty) := by
      simpa [y2, twoSIRel_iff, X', DetOneWayProtocol.runFrom_succ, DetOneWayProtocol.runFrom_zero]
        using h2SI
    have hX'_cap : X'.card ≤ cap := Nat.le_floor hX'spec.1
    have hX'_inter : (X' ∩ X_C).Nonempty := by
      change (X' ∩ (x 2).1).Nonempty
      rw [hXC]
      exact hX'spec.2.resolve_left (not_lt.mpr (by rw [← hXC]; exact hcard))
    have hstep1 : q.step 1 (q.step 0 q.init X_A) (x 1) =
        (p.step 0 p.init X_A, ⟨X'.toList.map (fun idx => (idx, g_B idx)),
          by simpa [List.length_map, Finset.length_toList] using hX'_cap⟩) := by
      dsimp only [q]
      exact dite_eq_left_of_eq_true (eq_true hX'_cap)
    have hrun : q.runFrom x =
        match (X'.toList.map (fun idx => (idx, g_B idx))).find? (fun e => decide (e.1 ∈ X_C)) with
        | some (idx, b_idx) => decide (b_idx = g_C idx)
        | none => false := by
      change q.final (q.step 1 (q.step 0 q.init X_A) (x 1)) (x 2) = _
      rw [hstep1]
    have hsome : ∃ idx ∈ X', idx ∈ X_C ∧
        (X'.toList.map (fun j => (j, g_B j))).find? (fun e => decide (e.1 ∈ X_C)) =
          some (idx, g_B idx) := by
      rcases hX'_inter with ⟨idx₀, hidx₀⟩
      have hmem₀ : (idx₀, g_B idx₀) ∈ X'.toList.map (fun j => (j, g_B j)) :=
        List.mem_map.mpr ⟨idx₀, Finset.mem_toList.mpr (Finset.mem_inter.mp hidx₀).1, rfl⟩
      have hne_none :
          (X'.toList.map (fun j => (j, g_B j))).find? (fun e => decide (e.1 ∈ X_C)) ≠ none := by
        intro hnone
        have hf := List.find?_eq_none.mp hnone (idx₀, g_B idx₀) hmem₀
        simp [(Finset.mem_inter.mp hidx₀).2] at hf
      cases hfind :
          (X'.toList.map (fun j => (j, g_B j))).find? (fun e => decide (e.1 ∈ X_C)) with
      | none => exact absurd hfind hne_none
      | some e =>
        have hmem_e := List.mem_of_find?_eq_some hfind
        have hpred := List.find?_some hfind
        rcases List.mem_map.mp hmem_e with ⟨idx, hidx_list, rfl⟩
        exact ⟨idx, Finset.mem_toList.mp hidx_list, by simpa using hpred, rfl⟩
    rcases hsome with ⟨idx, _, hidxC, hfind⟩
    rw [hrun, hfind]
    exact ⟨fun hEq => decide_eq_true (hEq idx hidxC), fun hNe => decide_eq_false (hNe idx hidxC)⟩
  have hlb := h20 (by omega : 1 ≤ n) q hqComm hqSol
  have hL_le : (L : ℝ) ≤ B * (Real.logb 2 (n : ℝ)) ^ 2 := by
    have hprod_pos : 1 ≤ (cap + 1) * (n * t + 1) ^ cap :=
      Nat.mul_pos (by omega) (pow_pos (by omega) _)
    have hclog := clog_le_logb_add_one_p3 hprod_pos
    have hlogb_N :
        Real.logb 2 (((cap + 1) * (n * t + 1) ^ cap : ℕ) : ℝ) =
          Real.logb 2 ((cap : ℝ) + 1) + (cap : ℝ) * Real.logb 2 ((n : ℝ) * (t : ℝ) + 1) := by
      push_cast
      rw [Real.logb, Real.logb, Real.logb, Real.log_mul (by positivity) (by positivity),
        Real.log_pow]
      ring
    have hcap_r : (cap : ℝ) ≤ 100 * Real.logb 2 (n : ℝ) / w := Nat.floor_le (by positivity)
    have hcap_log : Real.logb 2 ((cap : ℝ) + 1) ≤ (cap : ℝ) := by
      have hpow : cap + 1 ≤ 2 ^ cap := by
        have := Nat.lt_pow_self (a := 2) (n := cap) (by norm_num)
        omega
      have hpow_r : ((cap : ℝ) + 1) ≤ (2 : ℝ) ^ (cap : ℝ) := by
        rw [show (2 : ℝ) ^ (cap : ℝ) = ((2 ^ cap : ℕ) : ℝ) by norm_cast]
        exact_mod_cast hpow
      exact (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)).mpr hpow_r
    have hnt_log :
        Real.logb 2 ((n : ℝ) * (t : ℝ) + 1) ≤ Real.logb 2 (n : ℝ) + Real.logb 2 ((t : ℝ) + 1) := by
      have hle : (n : ℝ) * (t : ℝ) + 1 ≤ (n : ℝ) * ((t : ℝ) + 1) := by
        have : (1 : ℝ) ≤ n := by linarith [show (2 : ℝ) ≤ n from by exact_mod_cast hn2]
        linarith
      rw [Real.logb, Real.logb, Real.logb]
      have h1 := Real.log_le_log (by positivity) hle
      rw [Real.log_mul (by positivity) (by positivity)] at h1
      calc Real.log (↑n * ↑t + 1) / Real.log 2
          ≤ (Real.log ↑n + Real.log (↑t + 1)) / Real.log 2 :=
            div_le_div_of_nonneg_right h1 hlog2_pos.le
        _ = Real.log ↑n / Real.log 2 + Real.log (↑t + 1) / Real.log 2 := by ring
    have hlog_sq : Real.logb 2 (n : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ 2 := by nlinarith
    have hlogt_nn : 0 ≤ Real.logb 2 ((t : ℝ) + 1) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ t + 1))
    calc (L : ℝ) ≤
      Real.logb 2 ((cap : ℝ) + 1) + (cap : ℝ) * Real.logb 2 ((n : ℝ) * (t : ℝ) + 1) + 1 := by
          linarith
      _ ≤ (cap : ℝ) + (cap : ℝ) * (Real.logb 2 (n : ℝ) + Real.logb 2 ((t : ℝ) + 1)) + 1 := by
          gcongr
      _ ≤ (100 * Real.logb 2 (n : ℝ) / w) +
            (100 * Real.logb 2 (n : ℝ) / w) * (Real.logb 2 (n : ℝ) + Real.logb 2 ((t : ℝ) + 1)) +
              1 := by
          gcongr
      _ = (100 * (1 + Real.logb 2 ((t : ℝ) + 1)) / w) * Real.logb 2 (n : ℝ) +
            (100 / w) * (Real.logb 2 (n : ℝ)) ^ 2 + 1 := by ring
      _ ≤ (100 * (1 + Real.logb 2 ((t : ℝ) + 1)) / w) * (Real.logb 2 (n : ℝ)) ^ 2 +
            (100 / w) * (Real.logb 2 (n : ℝ)) ^ 2 + 2 * (Real.logb 2 (n : ℝ)) ^ 2 := by
          have hcoef_nn : 0 ≤ 100 * (1 + Real.logb 2 ((t : ℝ) + 1)) / w := by positivity
          have h1sq : 1 ≤ (Real.logb 2 (n : ℝ)) ^ 2 := by nlinarith
          nlinarith
      _ = B * (Real.logb 2 (n : ℝ)) ^ 2 := by dsimp [B]; ring
  have hB_half : B * (Real.logb 2 (n : ℝ)) ^ 2 ≤ (c / 2) * (n : ℝ) := by
    have hR_le : R₀ ^ 2 ≤ (n : ℝ) := by
      have h1 : (Nat.ceil (R₀ ^ 2) : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (le_max_right 2 _)
      have h2 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact (Nat.le_ceil _).trans (h1.trans h2)
    have hR_sqrt : R₀ ≤ Real.sqrt (n : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hR_le
      simpa [Real.sqrt_sq (by positivity : 0 ≤ R₀)] using h1
    have hlog_sq_bound : (Real.logb 2 (n : ℝ)) ^ 2 = (Real.log (n : ℝ)) ^ 2 / (Real.log 2) ^ 2 := by
      rw [Real.logb, div_pow]
    have hlog_le : (Real.log (n : ℝ)) ^ 2 ≤ 16 * Real.sqrt (n : ℝ) :=
      log_sq_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
    have hprod : 16 * B / (Real.log 2) ^ 2 ≤ (c / 2) * Real.sqrt (n : ℝ) := by
      have hc0 : 0 < (Real.log 2) ^ 2 * c := by positivity
      calc 16 * B / (Real.log 2) ^ 2 = (c / 2) * (32 * B / ((Real.log 2) ^ 2 * c)) := by
            field_simp; ring
        _ ≤ (c / 2) * R₀ := by
            gcongr; dsimp [R₀]; linarith
        _ ≤ (c / 2) * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_left hR_sqrt (by positivity)
    calc B * (Real.logb 2 (n : ℝ)) ^ 2 = B / (Real.log 2) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
          rw [hlog_sq_bound]; ring
      _ ≤ B / (Real.log 2) ^ 2 * (16 * Real.sqrt (n : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = (16 * B / (Real.log 2) ^ 2) * Real.sqrt (n : ℝ) := by ring
      _ ≤ ((c / 2) * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := by
          exact mul_le_mul_of_nonneg_right hprod (Real.sqrt_nonneg _)
      _ = (c / 2) * ((Real.sqrt (n : ℝ)) ^ 2) := by ring
      _ = (c / 2) * (n : ℝ) := by rw [Real.sq_sqrt hn_pos.le]
  have hCL : ((C + L : ℕ) : ℝ) = (C : ℝ) + (L : ℝ) := by push_cast; rfl
  linarith

/-- **Lemma 25** (`hit_{n,w}`): there exist `w ∈ (0, 1/4)`, threshold `N₀ ≥ 2`, and constant
`c > 0` such that for all `n ≥ N₀`, any deterministic one-way protocol solving `hit_{n,w}`
requires at least `c * n` bits of communication. -/
theorem lemma_25_hit_lower :
    ∃ w : ℝ, 0 < w ∧ w < 1 / 4 ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ {n C : ℕ} {Msg : Type*}, N₀ ≤ n →
        ∀ p : DetOneWayProtocol 1 (fun _ : Fin 2 => Fin n → Bool) (Finset (Fin n)) Msg,
          p.CommLE C → p.Solves (hitRel n w) → c * (n : ℝ) ≤ (C : ℝ) := by
  obtain ⟨w, hw0, hw1, N₀, hN₀, c, hc, h25⟩ := lemma_25_twoSI_lower
  refine ⟨w, hw0, hw1, N₀, hN₀, c, hc, fun {n C Msg} hn p hComm hSol => ?_⟩
  let toVec : Finset (Fin n) → Fin n → Bool := fun X i => decide (i ∈ X)
  let q : DetOneWayProtocol 1 (fun _ : Fin 2 => Finset (Fin n)) (Finset (Fin n)) Msg :=
    { init := p.init
      step := fun i msg x => p.step i msg (toVec x)
      final := fun msg x => p.final msg (toVec x) }
  have hqSol : q.Solves (twoSIRel n w) := by
    intro x
    let y : Fin 2 → Fin n → Bool := fun i => toVec (x i)
    have hy_run : q.runFrom x = p.runFrom y := rfl
    have hI_eq : hitI n (y 0) (y 1) = x 0 ∩ x 1 := by
      ext i
      simp [mem_hitI, y, toVec]
    rcases hSol y with ⟨hcard, hlt | ⟨i, hi1, hi2⟩⟩
    · refine ⟨by simpa only [hy_run] using hcard, Or.inl ?_⟩
      simpa only [← hI_eq] using hlt
    · refine ⟨by simpa only [hy_run] using hcard, Or.inr ⟨i, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩⟩
      · simpa only [hy_run] using hi1
      · simpa only [← hI_eq] using hi2
  exact h25 hn q hComm hqSol

/-- **Theorem 5**: for constants `t > 1` and `w ∈ (0, 1/4)`, `ENE_{n,t,w}` is a 3-party Boolean
partial function solvable in `O(log^2 n)` white-box streaming space (and hence `O(log^2 n)`
3-party white-box communication), whereas any deterministic one-way 3-party protocol requires
`Ω(n)` communication. -/
theorem theorem_5_threeSI_separation :
    ∃ t : ℕ, 1 < t ∧ ∃ w : ℝ, 0 < w ∧ w < 1 / 4 ∧
      (∃ C_wb : ℝ, 0 < C_wb ∧ ∀ {n : ℕ}, 1 ≤ n →
        ∃ σ : Type, ∃ S : WhiteBoxStreaming σ (Fin (t + 1)) Bool Bool, ∃ b : ℕ,
          S.SpaceLE b ∧ S.Solves (3 * n) (2 / 3) (eneStreamRel n t w) ∧
          (b : ℝ) ≤ C_wb * (Real.logb 2 ((n : ℝ) + 2)) ^ 2) ∧
      (∃ C_comm : ℝ, 0 < C_comm ∧ ∀ {n : ℕ}, 1 ≤ n →
        ∃ π : WhiteBoxProtocol.{0, 0, 0, 0} 2 (fun _ : Fin 3 => Fin n → Fin (t + 1)) Bool,
          ∃ b : ℕ, π.CommLE b ∧ π.Solves (2 / 3) (eneRel n t w) ∧
            (b : ℝ) ≤ C_comm * (Real.logb 2 ((n : ℝ) + 2)) ^ 2) ∧
      (∃ c_det : ℝ, 0 < c_det ∧ ∀ {n C : ℕ} {Msg : Type*}, 1 ≤ n →
        ∀ p : DetOneWayProtocol 2 (fun _ : Fin 3 => Fin n → Fin (t + 1)) Bool Msg,
          p.CommLE C → p.Solves (eneRel n t w) → c_det * (n : ℝ) ≤ (C : ℝ)) := by
  obtain ⟨t, ht1, w, hw0, hw1, c_det, hc_det, hdet⟩ := lemma_20_ene_lower
  obtain ⟨C₁, hC₁, hS⟩ := lemma_16_ene_streaming
  obtain ⟨C₂, hC₂, hP⟩ := lemma_16_ene_comm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ := 1 + Real.logb 2 ((t : ℝ) + 2)
  have hK : 0 < K := by
    have : 0 ≤ Real.logb 2 ((t : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ t + 2))
    linarith
  have hnt_bd : ∀ {n : ℕ}, 1 ≤ n →
      Real.logb 2 ((n : ℝ) * ((t : ℝ) + 1) + 2) ≤ K * Real.logb 2 ((n : ℝ) + 2) := by
    intro n hn
    have hlog_n2 : 1 ≤ Real.logb 2 ((n : ℝ) + 2) := by
      rw [Real.logb, one_le_div hlog2_pos]
      exact Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n + 2))
    have hle : (n : ℝ) * ((t : ℝ) + 1) + 2 ≤ ((n : ℝ) + 2) * ((t : ℝ) + 2) := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      nlinarith
    have h1 := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by positivity) (by positivity)] at h1
    have hdiv : Real.logb 2 ((n : ℝ) * ((t : ℝ) + 1) + 2) ≤
        Real.logb 2 ((n : ℝ) + 2) + Real.logb 2 ((t : ℝ) + 2) := by
      rw [Real.logb, Real.logb, Real.logb]
      calc Real.log (↑n * (↑t + 1) + 2) / Real.log 2
          ≤ (Real.log (↑n + 2) + Real.log (↑t + 2)) / Real.log 2 :=
            div_le_div_of_nonneg_right h1 hlog2_pos.le
        _ = Real.log (↑n + 2) / Real.log 2 + Real.log (↑t + 2) / Real.log 2 := by ring
    have h2 : Real.logb 2 ((t : ℝ) + 2) ≤ Real.logb 2 ((t : ℝ) + 2) * Real.logb 2 ((n : ℝ) + 2) :=
      le_mul_of_one_le_right
        (Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ t + 2))) hlog_n2
    dsimp only [K]
    linarith
  refine ⟨t, ht1, w, hw0, hw1, ?_, ?_, c_det, hc_det, hdet⟩
  · refine ⟨C₁ * K / w, by positivity, fun {n} hn => ?_⟩
    obtain ⟨σ, S, b, hSpace, hSol, hb⟩ :=
      hS (t := t) hn (by omega : 1 ≤ t) hw0 (by linarith : w ≤ 1)
    refine ⟨σ, S, b, hSpace, hSol, hb.trans ?_⟩
    have hlog_nn : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n + 2))
    have h1 : Real.logb 2 ((n : ℝ) + 2) * Real.logb 2 ((n : ℝ) * (↑t + 1) + 2) / w ≤
        (Real.logb 2 ((n : ℝ) + 2) * (K * Real.logb 2 ((n : ℝ) + 2))) / w := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hnt_bd hn) hlog_nn) hw0.le
    calc C₁ * (Real.logb 2 ((n : ℝ) + 2) * Real.logb 2 ((n : ℝ) * (↑t + 1) + 2) / w)
        ≤ C₁ * ((Real.logb 2 ((n : ℝ) + 2) * (K * Real.logb 2 ((n : ℝ) + 2))) / w) :=
          mul_le_mul_of_nonneg_left h1 hC₁.le
      _ = (C₁ * K / w) * (Real.logb 2 ((n : ℝ) + 2)) ^ 2 := by ring
  · refine ⟨C₂ * K / w, by positivity, fun {n} hn => ?_⟩
    obtain ⟨π, b, hComm, hSol, hb⟩ :=
      hP (t := t) hn (by omega : 1 ≤ t) hw0 (by linarith : w ≤ 1)
    refine ⟨π, b, hComm, hSol, hb.trans ?_⟩
    have hlog_nn : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n + 2))
    have h1 : Real.logb 2 ((n : ℝ) + 2) * Real.logb 2 ((n : ℝ) * (↑t + 1) + 2) / w ≤
        (Real.logb 2 ((n : ℝ) + 2) * (K * Real.logb 2 ((n : ℝ) + 2))) / w := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hnt_bd hn) hlog_nn) hw0.le
    calc C₂ * (Real.logb 2 ((n : ℝ) + 2) * Real.logb 2 ((n : ℝ) * (↑t + 1) + 2) / w)
        ≤ C₂ * ((Real.logb 2 ((n : ℝ) + 2) * (K * Real.logb 2 ((n : ℝ) + 2))) / w) :=
          mul_le_mul_of_nonneg_left h1 hC₂.le
      _ = (C₂ * K / w) * (Real.logb 2 ((n : ℝ) + 2)) ^ 2 := by ring

/-- **Theorem 4**: there exists a family of Boolean partial stream functions (`eneStreamRel n t w`
with constant `t, w`) solvable with `O(log^2 n)` white-box streaming memory, while any deterministic
streaming algorithm requires `Ω(n)` memory. -/
theorem theorem_4_separation :
    ∃ t : ℕ, 1 < t ∧ ∃ w : ℝ, 0 < w ∧ w < 1 / 4 ∧
      (∃ C_wb : ℝ, 0 < C_wb ∧ ∀ {n : ℕ}, 1 ≤ n →
        ∃ σ : Type, ∃ S : WhiteBoxStreaming σ (Fin (t + 1)) Bool Bool, ∃ b : ℕ,
          S.SpaceLE b ∧ S.Solves (3 * n) (2 / 3) (eneStreamRel n t w) ∧
          (b : ℝ) ≤ C_wb * (Real.logb 2 ((n : ℝ) + 2)) ^ 2) ∧
      (∃ c_det : ℝ, 0 < c_det ∧ ∀ {n b : ℕ} {σ : Type}, 1 ≤ n →
        ∀ A : Cslib.Streaming.Algorithm σ (Fin (t + 1)) Bool,
          A.SpaceLE (3 * n) b →
          (∀ x : Fin 3 → Fin n → Fin (t + 1),
            eneRel n t w x (A.run (flattenEncoded (fun _ => List.ofFn) x))) →
          c_det * (n : ℝ) ≤ (b : ℝ)) := by
  obtain ⟨t, ht1, w, hw0, hw1, hwb, _, c_det, hc_det, hdet⟩ := theorem_5_threeSI_separation
  refine ⟨t, ht1, w, hw0, hw1, hwb, c_det, hc_det, fun {n b σ} hn A hSpace hSol => ?_⟩
  have hlen : ∀ x : Fin 3 → Fin n → Fin (t + 1),
      (flattenEncoded (fun _ => List.ofFn) x).length ≤ 3 * n := fun x => by
    simp [flattenEncoded_succ, flattenEncoded_zero, List.length_append, List.length_ofFn]
    omega
  obtain ⟨p, hpComm, hprun⟩ := detStreaming_to_detOneWay A hSpace 2 (fun _ => List.ofFn) id hlen
  have hpSol : p.Solves (eneRel n t w) := fun x => by
    rw [hprun x]
    exact hSol x
  exact hdet hn p hpComm hpSol

/-- **Theorem 6**: there exists `w ∈ (0, 1/4)` such that `hit_{n,w}` has a `O(log^2 n)`-space
white-box streaming algorithm and a `O(log^2 n)`-bit 2-party white-box communication protocol for
all `n ≥ 2`, while any one-way deterministic communication protocol requires `Ω(n)` bits for all
sufficiently large `n`. -/
theorem theorem_6_twoSI_separation :
    ∃ w : ℝ, 0 < w ∧ w < 1 / 4 ∧
      (∃ C_wb : ℝ, 0 < C_wb ∧ ∀ {n : ℕ}, 2 ≤ n →
        ∃ σ : Type, ∃ S : WhiteBoxStreaming σ Bool (Finset (Fin n)) Bool, ∃ b : ℕ,
          S.SpaceLE b ∧ S.Solves (2 * n) (2 / 3) (hitStreamRel n w) ∧
          (b : ℝ) ≤ C_wb * (Real.logb 2 (n : ℝ)) ^ 2) ∧
      (∃ C_comm : ℝ, 0 < C_comm ∧ ∀ {n : ℕ}, 2 ≤ n →
        ∃ π : WhiteBoxProtocol.{0, 0, 0, 0} 1 (fun _ : Fin 2 => Fin n → Bool) (Finset (Fin n)),
          ∃ b : ℕ, π.CommLE b ∧ π.Solves (2 / 3) (hitRel n w) ∧
            (b : ℝ) ≤ C_comm * (Real.logb 2 (n : ℝ)) ^ 2) ∧
      (∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∃ c_det : ℝ, 0 < c_det ∧ ∀ {n C : ℕ} {Msg : Type*}, N₀ ≤ n →
        ∀ p : DetOneWayProtocol 1 (fun _ : Fin 2 => Fin n → Bool) (Finset (Fin n)) Msg,
          p.CommLE C → p.Solves (hitRel n w) → c_det * (n : ℝ) ≤ (C : ℝ)) := by
  obtain ⟨w, hw0, hw1, N₀, hN₀, c_det, hc_det, hdet⟩ := lemma_25_hit_lower
  obtain ⟨C₁, hC₁, hS⟩ := lemma_23_hit_streaming
  obtain ⟨C₂, hC₂, hP⟩ := lemma_23_hit_comm
  refine ⟨w, hw0, hw1, ?_, ?_, N₀, hN₀, c_det, hc_det, hdet⟩
  · refine ⟨C₁ / w, by positivity, fun {n} hn => ?_⟩
    obtain ⟨σ, S, b, hSpace, hSol, hb⟩ := hS hn hw0 (by linarith : w ≤ 1)
    refine ⟨σ, S, b, hSpace, hSol, hb.trans_eq (by ring)⟩
  · refine ⟨C₂ / w, by positivity, fun {n} hn => ?_⟩
    obtain ⟨π, b, hComm, hSol, hb⟩ := hP hn hw0 (by linarith : w ≤ 1)
    refine ⟨π, b, hComm, hSol, hb.trans_eq (by ring)⟩

end Lemma25AndTheorems

end Papers.lipics_icalp_2026_87
