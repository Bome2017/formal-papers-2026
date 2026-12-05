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

public import Papers.lipics_icalp_2026_87.Model
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Linarith

/-!
# Derandomization of White-Box Protocols for Total Functions

This module formalizes Section 5 of `lipics-icalp-2026-87`: Claim 13 and Theorem 3, showing that
any `(k + 1)`-party white-box communication protocol solving a total function `f` with success
probability strictly greater than `1 / 2` can be derandomized into a deterministic one-way
protocol computing `f` everywhere with the exact same message alphabet (hence the same
communication cost).

## Main definitions

* `Papers.lipics_icalp_2026_87.WhiteBoxProtocol.IsPrefixDet`: predicate asserting that the first
  `i` parties of a white-box protocol ignore their private randomness.

## Main results

* `Papers.lipics_icalp_2026_87.claim_13_prefix_agree`: Claim 13, if the first `i` parties are
  deterministic and `π` solves total function `f` with probability `δ > 1 / 2`, then any two
  prefixes producing the same message at party `i` yield the same value of `f` on every suffix.
* `Papers.lipics_icalp_2026_87.theorem_3_derandomize_total`: Theorem 3, every white-box protocol
  solving a total function `f` with probability `δ > 1 / 2` yields a deterministic one-way protocol
  computing `f` with the same message alphabet.
-/

public section

namespace Papers.lipics_icalp_2026_87

open scoped ENNReal

namespace WhiteBoxProtocol

/-- The first `i` parties of `π` are deterministic (their transitions ignore their random coins).
-/
@[expose] def IsPrefixDet {k : ℕ} {X : Fin (k + 1) → Type*} {Y : Type*}
    (π : WhiteBoxProtocol k X Y) (i : ℕ) : Prop :=
  (∀ j : Fin k, j.val < i → ∀ m x r₁ r₂, π.step j m x r₁ = π.step j m x r₂) ∧
    (k < i → ∀ m x r₁ r₂, π.final m x r₁ = π.final m x r₂)

theorem isPrefixDet_zero {k : ℕ} {X : Fin (k + 1) → Type*} {Y : Type*}
    (π : WhiteBoxProtocol k X Y) : π.IsPrefixDet 0 :=
  ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun hk => absurd hk (Nat.not_lt_zero _)⟩

/-- Replace the initial message of a protocol while keeping its coins, transitions, and output. -/
@[expose] def withInit {k : ℕ} {X : Fin (k + 1) → Type*} {Y : Type*}
    (π : WhiteBoxProtocol k X Y) (m : π.Msg) : WhiteBoxProtocol k X Y :=
  { π with init := m }

/-- The message reaching party `i` under input tuple `x` and default coin tuple `rDef`. -/
def msgAt : {k : ℕ} → {X : Fin (k + 1) → Type*} → {Y : Type*} →
    (π : WhiteBoxProtocol k X Y) → (∀ j, π.Rand j) → (∀ j, X j) → ℕ → π.Msg
  | _, _, _, π, _, _, 0 => π.init
  | k, _, _, π, rDef, x, i + 1 =>
      if h : i < k then
        π.step ⟨i, h⟩ (msgAt π rDef x i) (x ⟨i, Nat.lt_succ_of_lt h⟩)
          (rDef ⟨i, Nat.lt_succ_of_lt h⟩)
      else msgAt π rDef x i

theorem msgAt_tail {k : ℕ} {X : Fin (k + 2) → Type*} {Y : Type*}
    (π : WhiteBoxProtocol (k + 1) X Y) (rDef : ∀ j, π.Rand j) (x : ∀ j, X j) (i : ℕ) :
    msgAt π rDef x (i + 1) =
      msgAt (π.tail (π.step 0 π.init (x 0) (rDef 0))) (fun j => rDef j.succ)
        (fun j => x j.succ) i := by
  induction i with
    | zero =>
      simp [msgAt]
    | succ i ih =>
      by_cases h1 : i + 1 < k + 1
      · have h2 : i < k := Nat.lt_of_succ_lt_succ h1
        change (if h : i + 1 < k + 1 then
            π.step ⟨i + 1, h⟩ (msgAt π rDef x (i + 1)) (x ⟨i + 1, Nat.lt_succ_of_lt h⟩)
              (rDef ⟨i + 1, Nat.lt_succ_of_lt h⟩)
          else msgAt π rDef x (i + 1)) =
          (if h : i < k then
            (π.tail (π.step 0 π.init (x 0) (rDef 0))).step ⟨i, h⟩
              (msgAt (π.tail (π.step 0 π.init (x 0) (rDef 0))) (fun j => rDef j.succ)
                (fun j => x j.succ) i)
              (x ⟨i + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ h)⟩)
              (rDef ⟨i + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ h)⟩)
          else msgAt (π.tail (π.step 0 π.init (x 0) (rDef 0))) (fun j => rDef j.succ)
            (fun j => x j.succ) i)
        rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2), ih]
        rfl
      · have h2 : ¬ i < k := by omega
        change (if h : i + 1 < k + 1 then
            π.step ⟨i + 1, h⟩ (msgAt π rDef x (i + 1)) (x ⟨i + 1, Nat.lt_succ_of_lt h⟩)
              (rDef ⟨i + 1, Nat.lt_succ_of_lt h⟩)
          else msgAt π rDef x (i + 1)) =
          (if h : i < k then
            (π.tail (π.step 0 π.init (x 0) (rDef 0))).step ⟨i, h⟩
              (msgAt (π.tail (π.step 0 π.init (x 0) (rDef 0))) (fun j => rDef j.succ)
                (fun j => x j.succ) i)
              (x ⟨i + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ h)⟩)
              (rDef ⟨i + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ h)⟩)
          else msgAt (π.tail (π.step 0 π.init (x 0) (rDef 0))) (fun j => rDef j.succ)
            (fun j => x j.succ) i)
        rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
        exact ih

theorem msgAt_eq_of_prefix_eq {k : ℕ} {X : Fin (k + 1) → Type*} {Y : Type*}
    (π : WhiteBoxProtocol k X Y) (rDef : ∀ j, π.Rand j) {x₁ x₂ : ∀ j, X j} {i : ℕ}
    (hx : ∀ j : Fin (k + 1), j.val < i → x₁ j = x₂ j) :
    msgAt π rDef x₁ i = msgAt π rDef x₂ i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [msgAt]
    split_ifs with h
    · have ih' := ih fun j hj => hx j (Nat.lt_succ_of_lt hj)
      rw [ih', hx ⟨i, Nat.lt_succ_of_lt h⟩ (Nat.lt_succ_self i)]
    · exact ih fun j hj => hx j (Nat.lt_succ_of_lt hj)

theorem isPrefixDet_tail {k : ℕ} {X : Fin (k + 2) → Type*} {Y : Type*}
    {π : WhiteBoxProtocol (k + 1) X Y} {i : ℕ} (h : π.IsPrefixDet (i + 1)) (m : π.Msg) :
    (π.tail m).IsPrefixDet i := by
  refine ⟨fun j hj m' x r₁ r₂ => ?_, fun hk m' x r₁ r₂ => ?_⟩
  · exact h.1 j.succ (by simpa using Nat.succ_lt_succ hj) m' x r₁ r₂
  · exact h.2 (Nat.succ_lt_succ hk) m' x r₁ r₂

private lemma run_withInit_ofInputs_snd_eq :
    {k : ℕ} → {X : Fin (k + 1) → Type*} → {Y : Type*} →
    (π : WhiteBoxProtocol k X Y) → (rDef : ∀ j, π.Rand j) → (m₁ m₂ : π.Msg) →
    {i : ℕ} → (hi : i ≤ k) → (hdet : π.IsPrefixDet i) → {x₁ x₂ : ∀ j, X j} →
    (hsuf : ∀ j : Fin (k + 1), i ≤ j.val → x₁ j = x₂ j) →
    (hmsg : msgAt (π.withInit m₁) rDef x₁ i = msgAt (π.withInit m₂) rDef x₂ i) →
    ((π.withInit m₁).run (WhiteBoxAdversary.ofInputs x₁)).map Prod.snd =
      ((π.withInit m₂).run (WhiteBoxAdversary.ofInputs x₂)).map Prod.snd
  | _, _, _, π, rDef, m₁, m₂, 0, _, _, x₁, x₂, hsuf, hmsg => by
    have hm : m₁ = m₂ := by simpa [msgAt, withInit] using hmsg
    have hx : x₁ = x₂ := funext fun j => hsuf j (Nat.zero_le _)
    subst hm hx
    rfl
  | 0, _, _, _, _, _, _, i + 1, hi, _, _, _, _, _ => by omega
  | k + 1, _, _, π, rDef, m₁, m₂, i + 1, hi, hdet, x₁, x₂, hsuf, hmsg => by
    have hstep1 (r : π.Rand 0) : π.step 0 m₁ (x₁ 0) r = π.step 0 m₁ (x₁ 0) (rDef 0) :=
      hdet.1 0 (Nat.zero_lt_succ i) m₁ (x₁ 0) r (rDef 0)
    have hstep2 (r : π.Rand 0) : π.step 0 m₂ (x₂ 0) r = π.step 0 m₂ (x₂ 0) (rDef 0) :=
      hdet.1 0 (Nat.zero_lt_succ i) m₂ (x₂ 0) r (rDef 0)
    have hrun1 : ((π.withInit m₁).run (WhiteBoxAdversary.ofInputs x₁)).map Prod.snd =
        ((π.tail (π.step 0 m₁ (x₁ 0) (rDef 0))).run
          (WhiteBoxAdversary.ofInputs fun j => x₁ j.succ)).map Prod.snd := by
      simp only [WhiteBoxAdversary.ofInputs_succ, WhiteBoxProtocol.run_step, withInit, PMF.map,
        PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      rw [congrArg ((π.rand 0).bind ·) (funext fun r₀ => by rw [hstep1 r₀]), PMF.bind_const]
      rfl
    have hrun2 : ((π.withInit m₂).run (WhiteBoxAdversary.ofInputs x₂)).map Prod.snd =
        ((π.tail (π.step 0 m₂ (x₂ 0) (rDef 0))).run
          (WhiteBoxAdversary.ofInputs fun j => x₂ j.succ)).map Prod.snd := by
      simp only [WhiteBoxAdversary.ofInputs_succ, WhiteBoxProtocol.run_step, withInit, PMF.map,
        PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      rw [congrArg ((π.rand 0).bind ·) (funext fun r₀ => by rw [hstep2 r₀]), PMF.bind_const]
      rfl
    rw [hrun1, hrun2]
    let n₁ := π.step 0 m₁ (x₁ 0) (rDef 0)
    let n₂ := π.step 0 m₂ (x₂ 0) (rDef 0)
    have hmsg' : msgAt ((π.tail n₁).withInit n₁) (fun j => rDef j.succ) (fun j => x₁ j.succ) i =
        msgAt ((π.tail n₁).withInit n₂) (fun j => rDef j.succ) (fun j => x₂ j.succ) i := by
      have hm1 := msgAt_tail (π.withInit m₁) rDef x₁ i
      have hm2 := msgAt_tail (π.withInit m₂) rDef x₂ i
      exact (hm1.symm.trans hmsg).trans hm2
    exact run_withInit_ofInputs_snd_eq (π.tail n₁) (fun j => rDef j.succ) n₁ n₂
      (Nat.le_of_succ_le_succ hi) (isPrefixDet_tail hdet n₁)
      (fun j hj => hsuf j.succ (Nat.succ_le_succ hj)) hmsg'

private lemma fst_eq_of_mem_run_ofInputs_support :
    {k : ℕ} → {X : Fin (k + 1) → Type*} → {Y : Type*} →
    (π : WhiteBoxProtocol k X Y) → (x : ∀ j, X j) →
    ∀ p ∈ (π.run (WhiteBoxAdversary.ofInputs x)).support, p.1 = x
  | 0, _, _, π, x, p, hp => by
    simp only [WhiteBoxAdversary.ofInputs_zero, WhiteBoxProtocol.run_base, PMF.support_bind,
      PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hp
    rcases hp with ⟨_, rfl, _, _, rfl⟩
    funext j
    rw [Fin.eq_zero j]
    rfl
  | k + 1, _, _, π, x, p, hp => by
    simp only [WhiteBoxAdversary.ofInputs_succ, WhiteBoxProtocol.run_step, PMF.support_bind,
      PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff, Prod.exists] at hp
    rcases hp with ⟨_, rfl, r₀, _, x', y, hsupp, rfl⟩
    have ih := fst_eq_of_mem_run_ofInputs_support (π.tail (π.step 0 π.init (x 0) r₀))
      (fun j => x j.succ) (x', y) hsupp
    dsimp only at ih ⊢
    rw [ih]
    exact Fin.cons_self_tail x

private lemma toOuterMeasure_ofInputs_fun_eq {k : ℕ} {X : Fin (k + 1) → Type*} {Y : Type*}
    (π : WhiteBoxProtocol k X Y) (x : ∀ j, X j) (f : (∀ j, X j) → Y) :
    (π.run (WhiteBoxAdversary.ofInputs x)).toOuterMeasure {p | p.2 = f p.1} =
      ((π.run (WhiteBoxAdversary.ofInputs x)).map Prod.snd).toOuterMeasure {f x} := by
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun p => ?_
  by_cases hp : p ∈ (π.run (WhiteBoxAdversary.ofInputs x)).support
  · have hfst := fst_eq_of_mem_run_ofInputs_support π x p hp
    by_cases hval : p.2 = f x <;> simp [Set.indicator, hfst, hval]
  · rw [PMF.mem_support_iff, not_not] at hp
    simp [Set.indicator, hp]

private lemma run_ofInputs_eq_final_of_isPrefixDet_k :
    {k : ℕ} → {X : Fin (k + 1) → Type*} → {Y : Type*} →
    (π : WhiteBoxProtocol k X Y) → (rDef : ∀ j, π.Rand j) →
    (π.IsPrefixDet k) → (x : ∀ j, X j) →
    ((π.run (WhiteBoxAdversary.ofInputs x)).map Prod.snd) =
      (π.rand (Fin.last k)).map (fun r => π.final (msgAt π rDef x k) (x (Fin.last k)) r)
  | 0, _, _, π, rDef, _, x => by
    simp only [WhiteBoxAdversary.ofInputs_zero, WhiteBoxProtocol.run_base, msgAt,
      PMF.pure_bind, PMF.map, PMF.bind_bind, Function.comp_def]
    rfl
  | k + 1, _, _, π, rDef, hdet, x => by
    have hstep (r : π.Rand 0) : π.step 0 π.init (x 0) r = π.step 0 π.init (x 0) (rDef 0) :=
      hdet.1 0 (Nat.zero_lt_succ k) π.init (x 0) r (rDef 0)
    simp only [WhiteBoxAdversary.ofInputs_succ, WhiteBoxProtocol.run_step, PMF.map,
      PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    rw [congrArg ((π.rand 0).bind ·) (funext fun r₀ => by rw [hstep r₀]), PMF.bind_const]
    have ih := run_ofInputs_eq_final_of_isPrefixDet_k
      (π.tail (π.step 0 π.init (x 0) (rDef 0))) (fun j => rDef j.succ)
      (isPrefixDet_tail hdet _) (fun j => x j.succ)
    rw [msgAt_tail π rDef x k]
    exact ih

end WhiteBoxProtocol

/-- **Claim 13** (`lipics-icalp-2026-87`): If the first `i` parties of `π` are deterministic and
`π` solves a total function `f` with probability `δ > 1 / 2`, then any two inputs agreeing from
party `i` onward and producing the same message at party `i` have the same value of `f`. -/
theorem claim_13_prefix_agree {k : ℕ} {X : Fin (k + 1) → Type*} {Y : Type*}
    (π : WhiteBoxProtocol k X Y) {δ : ℝ} (hδ : 1 / 2 < δ) (f : (∀ j, X j) → Y)
    (hπ : π.SolvesFun δ f) (rDef : ∀ j, π.Rand j) {i : ℕ} (hi : i ≤ k)
    (hdet : π.IsPrefixDet i) {x₁ x₂ : ∀ j, X j}
    (hsuf : ∀ j : Fin (k + 1), i ≤ j.val → x₁ j = x₂ j)
    (hmsg : WhiteBoxProtocol.msgAt π rDef x₁ i = WhiteBoxProtocol.msgAt π rDef x₂ i) :
    f x₁ = f x₂ := by
  classical
  by_contra hneq
  let P : PMF Y := (π.run (WhiteBoxAdversary.ofInputs x₁)).map Prod.snd
  have hP_eq : ((π.run (WhiteBoxAdversary.ofInputs x₂)).map Prod.snd) = P :=
    (WhiteBoxProtocol.run_withInit_ofInputs_snd_eq π rDef π.init π.init hi hdet hsuf hmsg).symm
  have h1 : δ ≤ (P.toOuterMeasure {f x₁}).toReal := by
    have hs := hπ (WhiteBoxAdversary.ofInputs x₁)
    rw [WhiteBoxProtocol.successProb_eq] at hs
    rwa [WhiteBoxProtocol.toOuterMeasure_ofInputs_fun_eq π x₁ f] at hs
  have h2 : δ ≤ (P.toOuterMeasure {f x₂}).toReal := by
    have hs := hπ (WhiteBoxAdversary.ofInputs x₂)
    rw [WhiteBoxProtocol.successProb_eq] at hs
    rw [WhiteBoxProtocol.toOuterMeasure_ofInputs_fun_eq π x₂ f, hP_eq] at hs
    exact hs
  have hle1 : P (f x₁) + P (f x₂) ≤ 1 := by
    have hsum : ∑ y ∈ ({f x₁, f x₂} : Finset Y), P y = P (f x₁) + P (f x₂) := by
      rw [Finset.sum_pair hneq]
    calc P (f x₁) + P (f x₂) = ∑ y ∈ ({f x₁, f x₂} : Finset Y), P y := hsum.symm
      _ ≤ ∑' y : Y, P y := sum_le_tsum _
      _ = 1 := P.tsum_coe
  have hsing (y : Y) : P.toOuterMeasure {y} = P y := by
    rw [PMF.toOuterMeasure_apply, tsum_eq_single y (fun b hb => by simp [hb])]
    simp
  have hreal : (P.toOuterMeasure {f x₁}).toReal + (P.toOuterMeasure {f x₂}).toReal ≤ 1 := by
    rw [hsing (f x₁), hsing (f x₂)]
    have hne1 : P (f x₁) ≠ ⊤ := PMF.apply_ne_top P (f x₁)
    have hne2 : P (f x₂) ≠ ⊤ := PMF.apply_ne_top P (f x₂)
    rw [← ENNReal.toReal_add hne1 hne2]
    exact ENNReal.toReal_mono ENNReal.one_ne_top hle1
  linarith

section DerandomizeHelpers

private noncomputable def inhabitedOfWhiteBoxAdv :
    {k : ℕ} → {X : Fin (k + 1) → Type*} → {R : Fin (k + 1) → Type*} →
    WhiteBoxAdversary k X R → (∀ j, R j) → ∀ j, X j
  | 0, _, _, .base pick, _ => fun j => Fin.eq_zero j ▸ pick.support_nonempty.choose
  | _ + 1, _, _, .step pick next, rDef =>
      let x₀ := pick.support_nonempty.choose
      Fin.cons x₀ (inhabitedOfWhiteBoxAdv (next x₀ (rDef 0)) (fun j => rDef j.succ))

private lemma le_toReal_bind_of_forall {α β : Type*} (μ : PMF α) (g : α → PMF β) (E : Set β)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (h : ∀ a, δ ≤ ((g a).toOuterMeasure E).toReal) :
    δ ≤ ((μ.bind g).toOuterMeasure E).toReal := by
  have henn : ENNReal.ofReal δ ≤ (μ.bind g).toOuterMeasure E := by
    rw [PMF.toOuterMeasure_bind_apply]
    calc ENNReal.ofReal δ = (∑' a, μ a) * ENNReal.ofReal δ := by rw [μ.tsum_coe, one_mul]
      _ = ∑' a, μ a * ENNReal.ofReal δ := ENNReal.tsum_mul_right.symm
      _ ≤ ∑' a, μ a * (g a).toOuterMeasure E := by
          refine tsum_le_tsum fun a => mul_le_mul_right ?_ _
          rw [← ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top
            (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _), ENNReal.toReal_ofReal hδ0]
          exact h a
  rw [← ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top
    (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _), ENNReal.toReal_ofReal hδ0] at henn
  exact henn

private lemma exists_r0_tail_solves {k : ℕ} {X : Fin (k + 2) → Type*} {Y : Type*}
    (π : WhiteBoxProtocol (k + 1) X Y) {δ : ℝ} (hδ0 : 0 ≤ δ) (f : (∀ j, X j) → Y)
    (hπ : π.SolvesFun δ f) (x₀ : X 0) :
    ∃ r₀ : π.Rand 0,
      (π.tail (π.step 0 π.init x₀ r₀)).SolvesFun δ (fun x' => f (Fin.cons x₀ x')) := by
  classical
  by_contra h
  push Not at h
  have hbad : ∀ r₀ : π.Rand 0,
      ∃ adv' : WhiteBoxAdversary k (fun j => X j.succ) (fun j => π.Rand j.succ),
        ((π.tail (π.step 0 π.init x₀ r₀)).run adv').toOuterMeasure
          {p | p.2 = f (Fin.cons x₀ p.1)} < ENNReal.ofReal δ := by
    intro r₀
    have hnot := h r₀
    simp only [WhiteBoxProtocol.solvesFun_iff, WhiteBoxProtocol.solves_iff,
      WhiteBoxProtocol.successProb_eq, not_forall, not_le] at hnot
    rcases hnot with ⟨adv', hadv'⟩
    refine ⟨adv', ?_⟩
    rw [← ENNReal.toReal_lt_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ0]
    exact hadv'
  choose adv_bad hadv_bad using hbad
  let adv : WhiteBoxAdversary (k + 1) X π.Rand :=
    WhiteBoxAdversary.step (PMF.pure x₀) fun _ r₀ => adv_bad r₀
  have hsucc := hπ adv
  simp only [WhiteBoxProtocol.successProb_eq, adv, WhiteBoxProtocol.run_step,
    PMF.pure_bind] at hsucc
  have hsucc' : ENNReal.ofReal δ ≤ ((π.rand 0).bind fun r₀ =>
      ((π.tail (π.step 0 π.init x₀ r₀)).run (adv_bad r₀)).bind fun (x', y) =>
        PMF.pure (Fin.cons x₀ x', y)).toOuterMeasure {p | p.2 = f p.1} := by
    rw [← ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _), ENNReal.toReal_ofReal hδ0]
    exact hsucc
  have hbind : ((π.rand 0).bind fun r₀ =>
      ((π.tail (π.step 0 π.init x₀ r₀)).run (adv_bad r₀)).bind fun (x', y) =>
        PMF.pure (Fin.cons x₀ x', y)).toOuterMeasure {p | p.2 = f p.1} =
      ∑' r₀ : π.Rand 0, π.rand 0 r₀ *
        ((π.tail (π.step 0 π.init x₀ r₀)).run (adv_bad r₀)).toOuterMeasure
          {p | p.2 = f (Fin.cons x₀ p.1)} := by
    rw [PMF.toOuterMeasure_bind_apply]
    refine tsum_congr fun r₀ => congrArg (π.rand 0 r₀ * ·) ?_
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun ⟨x', y⟩ => ?_
    simp [PMF.toOuterMeasure_pure_apply, Set.indicator]
  rw [hbind] at hsucc'
  obtain ⟨r₀_0, hr₀_0⟩ := (π.rand 0).support_nonempty
  have hlt : ∑' r₀ : π.Rand 0, π.rand 0 r₀ *
      ((π.tail (π.step 0 π.init x₀ r₀)).run (adv_bad r₀)).toOuterMeasure
        {p | p.2 = f (Fin.cons x₀ p.1)} <
      ∑' r₀ : π.Rand 0, π.rand 0 r₀ * ENNReal.ofReal δ := by
    have hle_all : ∀ r₀ : π.Rand 0, π.rand 0 r₀ *
        ((π.tail (π.step 0 π.init x₀ r₀)).run (adv_bad r₀)).toOuterMeasure
          {p | p.2 = f (Fin.cons x₀ p.1)} ≤ π.rand 0 r₀ * ENNReal.ofReal δ :=
      fun r₀ => mul_le_mul_right (hadv_bad r₀).le _
    have hle1 : (∑' r₀ : π.Rand 0, π.rand 0 r₀ *
        ((π.tail (π.step 0 π.init x₀ r₀)).run (adv_bad r₀)).toOuterMeasure
          {p | p.2 = f (Fin.cons x₀ p.1)}) ≤ ∑' r₀ : π.Rand 0, π.rand 0 r₀ * ENNReal.ofReal δ :=
      tsum_le_tsum hle_all
    have hne_rhs : (∑' r₀ : π.Rand 0, π.rand 0 r₀ * ENNReal.ofReal δ) ≠ ⊤ := by
      rw [ENNReal.tsum_mul_right, (π.rand 0).tsum_coe, one_mul]
      exact ENNReal.ofReal_ne_top
    have hne_lhs : (∑' r₀ : π.Rand 0, π.rand 0 r₀ *
        ((π.tail (π.step 0 π.init x₀ r₀)).run (adv_bad r₀)).toOuterMeasure
          {p | p.2 = f (Fin.cons x₀ p.1)}) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hle1 hne_rhs.lt_top)
    exact ENNReal.tsum_lt_tsum (i := r₀_0) hne_lhs hle_all
      (ENNReal.mul_lt_mul_right hr₀_0 (PMF.apply_ne_top _ r₀_0) (hadv_bad r₀_0))
  rw [ENNReal.tsum_mul_right, (π.rand 0).tsum_coe, one_mul] at hlt
  exact lt_irrefl _ (hsucc'.trans_lt hlt)

/-- Pin party `i`'s transition to choose randomness via `rStar m x`. -/
private def pinStepAt {k : ℕ} {X : Fin (k + 1) → Type*} {Y : Type*}
    (π : WhiteBoxProtocol k X Y) (i : Fin k)
    (rStar : π.Msg → X i.castSucc → π.Rand i.castSucc) : WhiteBoxProtocol k X Y :=
  { π with
    step := fun j m x r =>
      if h : j = i then π.step j m x (h.symm ▸ (rStar m (h ▸ x))) else π.step j m x r }

private def GoodCoinAt :
    (i k : ℕ) → (hi : i < k) → {X : Fin (k + 1) → Type*} → {Y : Type*} →
    (π : WhiteBoxProtocol k X Y) → (∀ j, π.Rand j) → ((∀ j, X j) → Y) → ℝ →
    (∀ j, X j) → π.Rand ⟨i, Nat.lt_succ_of_lt hi⟩ → Prop
  | 0, _ + 1, _, _, _, π, _, f, δ, xPref, rStar =>
      (π.tail (π.step 0 π.init (xPref 0) rStar)).SolvesFun δ (fun x' => f (Fin.cons (xPref 0) x'))
  | i + 1, k + 1, hi, _, _, π, rDef, f, δ, xPref, rStar =>
      GoodCoinAt i k (Nat.lt_of_succ_lt_succ hi)
        (π.tail (π.step 0 π.init (xPref 0) (rDef 0)))
        (fun j => rDef j.succ) (fun x' => f (Fin.cons (xPref 0) x')) δ
        (fun j => xPref j.succ) rStar

private lemma goodCoinAt_congr {i k : ℕ} {hi : i < k} {X : Fin (k + 1) → Type*} {Y : Type*}
    {π : WhiteBoxProtocol k X Y} (m₁ m₂ : π.Msg)
    (st₁ st₂ : (j : Fin k) → π.Msg → X j.castSucc → π.Rand j.castSucc → π.Msg)
    (hm : m₁ = m₂) (hs : st₁ = st₂) (rDef : ∀ j, π.Rand j) (f : (∀ j, X j) → Y)
    (δ : ℝ) (xPref : ∀ j, X j) (rStar : π.Rand ⟨i, Nat.lt_succ_of_lt hi⟩) :
    GoodCoinAt i k hi { π with init := m₁, step := st₁ } rDef f δ xPref rStar =
      GoodCoinAt i k hi { π with init := m₂, step := st₂ } rDef f δ xPref rStar := by
  subst hm hs
  rfl

private lemma exists_goodCoinAt :
    ∀ (i k : ℕ) (hi : i < k) {X : Fin (k + 1) → Type*} {Y : Type*}
      (π : WhiteBoxProtocol k X Y) (rDef : ∀ j, π.Rand j) (f : (∀ j, X j) → Y) {δ : ℝ},
      0 ≤ δ → π.IsPrefixDet i → π.SolvesFun δ f → ∀ xPref : ∀ j, X j,
      ∃ rStar : π.Rand ⟨i, Nat.lt_succ_of_lt hi⟩, GoodCoinAt i k hi π rDef f δ xPref rStar
  | 0, k + 1, _, _, _, π, _, f, _, hδ0, _, hπ, xPref =>
    exists_r0_tail_solves π hδ0 f hπ (xPref 0)
  | i + 1, k + 1, hi, X, Y, π, rDef, f, δ, hδ0, hdet, hπ, xPref => by
    have htail_solves : (π.tail (π.step 0 π.init (xPref 0) (rDef 0))).SolvesFun δ
        (fun x' => f (Fin.cons (xPref 0) x')) := by
      intro adv'
      let adv : WhiteBoxAdversary (k + 1) X π.Rand :=
        WhiteBoxAdversary.step (PMF.pure (xPref 0)) fun _ _ => adv'
      have hsucc := hπ adv
      have hstep : ∀ r₀ : π.Rand 0,
          π.step 0 π.init (xPref 0) r₀ = π.step 0 π.init (xPref 0) (rDef 0) :=
        fun r₀ => hdet.1 0 (Nat.zero_lt_succ i) π.init (xPref 0) r₀ (rDef 0)
      have hrun : π.run adv =
          ((π.tail (π.step 0 π.init (xPref 0) (rDef 0))).run adv').bind fun (x', y) =>
            PMF.pure (Fin.cons (xPref 0) x', y) := by
        have hrun0 : π.run adv = (PMF.pure (xPref 0)).bind fun x₀ =>
            (π.rand 0).bind fun r₀ =>
              ((π.tail (π.step 0 π.init x₀ r₀)).run adv').bind fun (x', y) =>
                PMF.pure (Fin.cons x₀ x', y) :=
          rfl
        rw [hrun0, PMF.pure_bind,
          congrArg ((π.rand 0).bind ·) (funext fun r₀ => by rw [hstep r₀]), PMF.bind_const]
      have heq : (π.run adv).toOuterMeasure {p | p.2 = f p.1} =
          ((π.tail (π.step 0 π.init (xPref 0) (rDef 0))).run adv').toOuterMeasure
            {p | p.2 = f (Fin.cons (xPref 0) p.1)} := by
        rw [hrun, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
        refine tsum_congr fun ⟨x', y⟩ => ?_
        simp [PMF.toOuterMeasure_pure_apply, Set.indicator]
      simpa [WhiteBoxProtocol.successProb_eq, heq] using hsucc
    exact exists_goodCoinAt i k (Nat.lt_of_succ_lt_succ hi)
      (π.tail (π.step 0 π.init (xPref 0) (rDef 0))) (fun j => rDef j.succ)
      (fun x' => f (Fin.cons (xPref 0) x')) hδ0 (WhiteBoxProtocol.isPrefixDet_tail hdet _)
      htail_solves (fun j => xPref j.succ)

private lemma goodCoinAt_pinStepAt :
    ∀ (i k : ℕ) (hi : i < k) {X : Fin (k + 1) → Type*} {Y : Type*}
      (π : WhiteBoxProtocol k X Y) (rDef : ∀ j, π.Rand j)
      (rStar : π.Msg → X ⟨i, Nat.lt_succ_of_lt hi⟩ → π.Rand ⟨i, Nat.lt_succ_of_lt hi⟩)
      (m₁ m₂ : π.Msg) (f₁ f₂ : (∀ j, X j) → Y) {δ : ℝ} (x₁ x₂ : ∀ j, X j)
      {r0 : π.Rand ⟨i, Nat.lt_succ_of_lt hi⟩},
      WhiteBoxProtocol.msgAt (π.withInit m₁) rDef x₁ i =
        WhiteBoxProtocol.msgAt (π.withInit m₂) rDef x₂ i →
      x₁ ⟨i, Nat.lt_succ_of_lt hi⟩ = x₂ ⟨i, Nat.lt_succ_of_lt hi⟩ →
      (∀ z : ∀ j, X j,
        f₁ (fun j => if j.val ≤ i then x₁ j else z j) =
          f₂ (fun j => if j.val ≤ i then x₂ j else z j)) →
      rStar (WhiteBoxProtocol.msgAt (π.withInit m₁) rDef x₁ i) (x₁ ⟨i, Nat.lt_succ_of_lt hi⟩) =
        r0 →
      GoodCoinAt i k hi (π.withInit m₁) rDef f₁ δ x₁ r0 →
      GoodCoinAt i k hi (pinStepAt (π.withInit m₂) ⟨i, hi⟩ rStar) rDef f₂ δ x₂
        (rDef ⟨i, Nat.lt_succ_of_lt hi⟩)
  | 0, k + 1, hi, _, _, π, rDef, rStar, m₁, m₂, f₁, f₂, δ, x₁, x₂, r0,
      hmsg, hxi, hf, hrStar, hgood => by
    have hm : m₁ = m₂ := by simpa [WhiteBoxProtocol.msgAt, WhiteBoxProtocol.withInit] using hmsg
    have h0 : x₁ 0 = x₂ 0 := hxi
    have hr : rStar m₂ (x₂ 0) = r0 := by
      simpa [hm, h0, WhiteBoxProtocol.msgAt, WhiteBoxProtocol.withInit] using hrStar
    have hfun : (fun x' => f₁ (Fin.cons (x₁ 0) x')) = (fun x' => f₂ (Fin.cons (x₂ 0) x')) := by
      funext x'
      have hz := hf (Fin.cons (x₁ 0) x')
      have hu1 : (fun j : Fin (k + 2) => if j.val ≤ 0 then x₁ j else Fin.cons (x₁ 0) x' j) =
          Fin.cons (x₁ 0) x' := by
        ext j
        cases j using Fin.cases with
        | zero => simp
        | succ j' => simp
      have hu2 : (fun j : Fin (k + 2) => if j.val ≤ 0 then x₂ j else Fin.cons (x₁ 0) x' j) =
          Fin.cons (x₂ 0) x' := by
        ext j
        cases j using Fin.cases with
        | zero => simp
        | succ j' => simp
      rwa [hu1, hu2] at hz
    let L := (pinStepAt (π.withInit m₂) ⟨0, hi⟩ rStar).tail
      ((pinStepAt (π.withInit m₂) ⟨0, hi⟩ rStar).step 0
        (pinStepAt (π.withInit m₂) ⟨0, hi⟩ rStar).init (x₂ 0) (rDef 0))
    let R := (π.withInit m₁).tail ((π.withInit m₁).step 0 (π.withInit m₁).init (x₁ 0) r0)
    have hL_eq : L.init = R.init := by
      change π.step 0 m₂ (x₂ 0) (rStar m₂ (x₂ 0)) = π.step 0 m₁ (x₁ 0) r0
      rw [hm, h0, hr]
    have hL_step : L.step = R.step := by
      funext j m x r
      change (pinStepAt π ⟨0, hi⟩ rStar).step j.succ m x r = π.step j.succ m x r
      dsimp only [pinStepAt]
      have hne : j.succ ≠ (⟨0, hi⟩ : Fin (k + 1)) := by
        intro h; exact Fin.succ_ne_zero j (Fin.ext (congrArg Fin.val h))
      exact dite_eq_right_of_eq_false (eq_false hne)
    dsimp only [GoodCoinAt] at hgood ⊢
    change L.SolvesFun δ (fun x' => f₂ (Fin.cons (x₂ 0) x'))
    rw [show L = { R with init := L.init, step := L.step } from rfl, hL_eq, hL_step, ← hfun]
    exact hgood
  | i + 1, k + 1, hi, X, Y, π, rDef, rStar, m₁, m₂, f₁, f₂, δ, x₁, x₂, r0,
      hmsg, hxi, hf, hrStar, hgood => by
    let n₁ := π.step 0 m₁ (x₁ 0) (rDef 0)
    let n₂ := π.step 0 m₂ (x₂ 0) (rDef 0)
    have htail_with :
        ((π.withInit m₁).tail ((π.withInit m₁).step 0 (π.withInit m₁).init (x₁ 0) (rDef 0))) =
          (π.tail n₁).withInit n₁ := rfl
    have hne0 : (0 : Fin (k + 1)) ≠ ⟨i + 1, hi⟩ := by simp [Fin.ext_iff]
    let π' := π.tail n₁
    let L := (pinStepAt (π.withInit m₂) ⟨i + 1, hi⟩ rStar).tail
      ((pinStepAt (π.withInit m₂) ⟨i + 1, hi⟩ rStar).step 0
        (pinStepAt (π.withInit m₂) ⟨i + 1, hi⟩ rStar).init (x₂ 0) (rDef 0))
    let R := pinStepAt (π'.withInit n₂) ⟨i, Nat.lt_of_succ_lt_succ hi⟩ rStar
    have hinit_eq : L.init = R.init := by
      change (pinStepAt (π.withInit m₂) ⟨i + 1, hi⟩ rStar).step 0 m₂ (x₂ 0) (rDef 0) = n₂
      dsimp only [pinStepAt, n₂]
      exact dite_eq_right_of_eq_false (eq_false hne0)
    have hstep_eq : L.step = R.step := by
      funext j m x r
      change (pinStepAt π ⟨i + 1, hi⟩ rStar).step j.succ m x r =
        (pinStepAt (π.tail n₁) ⟨i, Nat.lt_of_succ_lt_succ hi⟩ rStar).step j m x r
      dsimp only [pinStepAt]
      by_cases hj : j.succ = ⟨i + 1, hi⟩
      · have hval : j.val + 1 = i + 1 := congrArg Fin.val hj
        have hj' : j = ⟨i, Nat.lt_of_succ_lt_succ hi⟩ := Fin.ext (Nat.succ_inj.mp hval)
        subst hj'
        rw [dite_eq_left_of_eq_true (eq_true hj),
          dite_eq_left_of_eq_true (eq_true (rfl : (⟨i, _⟩ : Fin k) = ⟨i, _⟩))]
        rfl
      · have hj' : j ≠ ⟨i, Nat.lt_of_succ_lt_succ hi⟩ := fun h =>
          hj (Fin.ext (by have := congrArg Fin.val h; simp at this ⊢; omega))
        rw [dite_eq_right_of_eq_false (eq_false hj), dite_eq_right_of_eq_false (eq_false hj')]
        rfl
    dsimp only [GoodCoinAt] at hgood ⊢
    change GoodCoinAt i k (Nat.lt_of_succ_lt_succ hi)
      { π' with init := L.init, step := L.step } (fun j => rDef j.succ)
      (fun x' => f₂ (Fin.cons (x₂ 0) x')) δ (fun j => x₂ j.succ)
      (rDef ⟨i + 1, Nat.lt_succ_of_lt hi⟩)
    refine (goodCoinAt_congr (π := π') L.init R.init L.step R.step hinit_eq hstep_eq
      (fun j => rDef j.succ) (fun x' => f₂ (Fin.cons (x₂ 0) x')) δ (fun j => x₂ j.succ)
      (rDef ⟨i + 1, Nat.lt_succ_of_lt hi⟩)).mpr ?_
    have hmsg' : WhiteBoxProtocol.msgAt (π'.withInit n₁) (fun j => rDef j.succ)
        (fun j => x₁ j.succ) i =
        WhiteBoxProtocol.msgAt (π'.withInit n₂) (fun j => rDef j.succ)
        (fun j => x₂ j.succ) i := by
      have hm1 := WhiteBoxProtocol.msgAt_tail (π.withInit m₁) rDef x₁ i
      have hm2 := WhiteBoxProtocol.msgAt_tail (π.withInit m₂) rDef x₂ i
      exact (hm1.symm.trans hmsg).trans hm2
    have hxi' :
        (fun j => x₁ j.succ) (⟨i, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt_succ hi)⟩ : Fin (k + 1)) =
        (fun j => x₂ j.succ) (⟨i, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt_succ hi)⟩ : Fin (k + 1)) :=
      hxi
    have hf' : ∀ z : ∀ j : Fin (k + 1), X j.succ,
        f₁ (Fin.cons (x₁ 0) (fun j => if j.val ≤ i then x₁ j.succ else z j)) =
          f₂ (Fin.cons (x₂ 0) (fun j => if j.val ≤ i then x₂ j.succ else z j)) := by
      intro z
      have hz := hf (Fin.cons (x₁ 0) z)
      have hu1 : (fun j : Fin (k + 2) => if j.val ≤ i + 1 then x₁ j else Fin.cons (x₁ 0) z j) =
          Fin.cons (x₁ 0) (fun j => if j.val ≤ i then x₁ j.succ else z j) := by
        ext j
        cases j using Fin.cases with
        | zero => simp
        | succ j' => simp
      have hu2 : (fun j : Fin (k + 2) => if j.val ≤ i + 1 then x₂ j else Fin.cons (x₁ 0) z j) =
          Fin.cons (x₂ 0) (fun j => if j.val ≤ i then x₂ j.succ else z j) := by
        ext j
        cases j using Fin.cases with
        | zero => simp
        | succ j' => simp
      rwa [hu1, hu2] at hz
    have hrStar' : rStar (WhiteBoxProtocol.msgAt (π'.withInit n₁) (fun j => rDef j.succ)
        (fun j => x₁ j.succ) i)
        ((fun j : Fin (k + 1) => x₁ j.succ)
          ⟨i, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt_succ hi)⟩) = r0 := by
      have hm1 := WhiteBoxProtocol.msgAt_tail (π.withInit m₁) rDef x₁ i
      change rStar ((π.withInit m₁).tail ((π.withInit m₁).step 0 (π.withInit m₁).init
        (x₁ 0) (rDef 0)) |>.msgAt (fun j => rDef j.succ) (fun j => x₁ j.succ) i)
        (x₁ ⟨i + 1, Nat.lt_succ_of_lt hi⟩) = r0
      rw [← hm1]
      exact hrStar
    exact goodCoinAt_pinStepAt i k (Nat.lt_of_succ_lt_succ hi) π' (fun j => rDef j.succ)
      rStar n₁ n₂ (fun x' => f₁ (Fin.cons (x₁ 0) x')) (fun x' => f₂ (Fin.cons (x₂ 0) x'))
      (fun j => x₁ j.succ) (fun j => x₂ j.succ) hmsg' hxi' hf' hrStar' hgood

private lemma solvesFun_of_forall_goodCoinAt :
    ∀ (i k : ℕ) (hi : i < k) {X : Fin (k + 1) → Type*} {Y : Type*}
      (π : WhiteBoxProtocol k X Y) (rDef : ∀ j, π.Rand j) (f : (∀ j, X j) → Y) {δ : ℝ},
      0 ≤ δ → π.IsPrefixDet (i + 1) →
      (∀ xPref : ∀ j, X j, GoodCoinAt i k hi π rDef f δ xPref (rDef ⟨i, Nat.lt_succ_of_lt hi⟩)) →
      π.SolvesFun δ f
  | 0, k + 1, _, _, _, π, rDef, f, δ, hδ0, hdet, hgood, adv => by
    cases adv with
    | step pick next =>
      simp only [WhiteBoxProtocol.successProb_eq, WhiteBoxProtocol.run_step]
      refine le_toReal_bind_of_forall pick _ _ hδ0 fun x₀ => ?_
      refine le_toReal_bind_of_forall (π.rand 0) _ _ hδ0 fun r₀ => ?_
      have heq : (((π.tail (π.step 0 π.init x₀ r₀)).run (next x₀ r₀)).bind fun (x', y) =>
          PMF.pure (Fin.cons x₀ x', y)).toOuterMeasure {p | p.2 = f p.1} =
          ((π.tail (π.step 0 π.init x₀ (rDef 0))).run (next x₀ r₀)).toOuterMeasure
            {p | p.2 = f (Fin.cons x₀ p.1)} := by
        rw [hdet.1 0 (Nat.zero_lt_succ 0) π.init x₀ r₀ (rDef 0)]
        rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
        refine tsum_congr fun ⟨x', y⟩ => ?_
        simp [PMF.toOuterMeasure_pure_apply, Set.indicator]
      rw [heq]
      let xRest := inhabitedOfWhiteBoxAdv (next x₀ r₀) (fun j => rDef j.succ)
      let xPref := Fin.cons x₀ xRest
      have hg := hgood xPref
      dsimp only [GoodCoinAt] at hg
      have hx0 : xPref 0 = x₀ := rfl
      rw [hx0] at hg
      exact hg (next x₀ r₀)
  | i + 1, k + 1, hi, X, Y, π, rDef, f, δ, hδ0, hdet, hgood, adv => by
    cases adv with
    | step pick next =>
      simp only [WhiteBoxProtocol.successProb_eq, WhiteBoxProtocol.run_step]
      refine le_toReal_bind_of_forall pick _ _ hδ0 fun x₀ => ?_
      refine le_toReal_bind_of_forall (π.rand 0) _ _ hδ0 fun r₀ => ?_
      have heq : (((π.tail (π.step 0 π.init x₀ r₀)).run (next x₀ r₀)).bind fun (x', y) =>
          PMF.pure (Fin.cons x₀ x', y)).toOuterMeasure {p | p.2 = f p.1} =
          ((π.tail (π.step 0 π.init x₀ (rDef 0))).run (next x₀ r₀)).toOuterMeasure
            {p | p.2 = f (Fin.cons x₀ p.1)} := by
        rw [hdet.1 0 (Nat.zero_lt_succ (i + 1)) π.init x₀ r₀ (rDef 0)]
        rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
        refine tsum_congr fun ⟨x', y⟩ => ?_
        simp [PMF.toOuterMeasure_pure_apply, Set.indicator]
      rw [heq]
      have ih := solvesFun_of_forall_goodCoinAt i k (Nat.lt_of_succ_lt_succ hi)
        (π.tail (π.step 0 π.init x₀ (rDef 0))) (fun j => rDef j.succ)
        (fun x' => f (Fin.cons x₀ x')) hδ0 (WhiteBoxProtocol.isPrefixDet_tail hdet _)
        (fun xRest => hgood (Fin.cons x₀ xRest)) (next x₀ r₀)
      exact ih

private lemma derandomize_prefix_to_k {k : ℕ} {X : Fin (k + 1) → Type*} {Y : Type*}
    (π : WhiteBoxProtocol k X Y) {δ : ℝ} (hδ : 1 / 2 < δ) (f : (∀ j, X j) → Y)
    (hπ : π.SolvesFun δ f) (rDef : ∀ j, π.Rand j) :
    ∀ i ≤ k, ∃ step' : (j : Fin k) → π.Msg → X j.castSucc → π.Rand j.castSucc → π.Msg,
      let π' : WhiteBoxProtocol k X Y := { π with step := step' }
      π'.IsPrefixDet i ∧ π'.SolvesFun δ f := by
  intro i
  induction i with
  | zero =>
    intro _
    exact ⟨π.step, π.isPrefixDet_zero, hπ⟩
  | succ i ih =>
    intro hi
    classical
    obtain ⟨step_prev, hdet_prev, hsol_prev⟩ := ih (Nat.le_of_succ_le hi)
    let π_prev : WhiteBoxProtocol k X Y := { π with step := step_prev }
    have hi_k : i < k := hi
    let j₀ : Fin k := ⟨i, hi_k⟩
    have hδ0 : 0 ≤ δ := by linarith
    let rStar : π.Msg → X j₀.castSucc → π.Rand j₀.castSucc := fun m x =>
      if h : ∃ xWit : ∀ j, X j,
          WhiteBoxProtocol.msgAt π_prev rDef xWit i = m ∧ xWit j₀.castSucc = x
      then
        Classical.choose (exists_goodCoinAt i k hi_k π_prev rDef f hδ0 hdet_prev hsol_prev
          (Classical.choose h))
      else rDef j₀.castSucc
    let π_next := pinStepAt π_prev j₀ rStar
    refine ⟨π_next.step, ⟨?_, ?_⟩, ?_⟩
    · intro j hj m x r₁ r₂
      by_cases hjj₀ : j = j₀
      · subst hjj₀
        simp [π_next, pinStepAt]
      · have hj_prev : j.val < i := by
          have : j.val ≠ i := fun h => hjj₀ (Fin.ext h)
          omega
        simp only [π_next, pinStepAt, dite_eq_right_of_eq_false (eq_false hjj₀)]
        exact hdet_prev.1 j hj_prev m x r₁ r₂
    · intro hk
      exact absurd hk (by omega)
    · refine solvesFun_of_forall_goodCoinAt i k hi_k π_next rDef f hδ0 ⟨?_, ?_⟩ (fun xPref => ?_)
      · intro j hj m x r₁ r₂
        by_cases hjj₀ : j = j₀
        · subst hjj₀
          simp [π_next, pinStepAt]
        · have hj_prev : j.val < i := by
            have : j.val ≠ i := fun h => hjj₀ (Fin.ext h)
            omega
          simp only [π_next, pinStepAt, dite_eq_right_of_eq_false (eq_false hjj₀)]
          exact hdet_prev.1 j hj_prev m x r₁ r₂
      · intro hk
        exact absurd hk (by omega)
      · have hex : ∃ xWit : ∀ j, X j,
            WhiteBoxProtocol.msgAt π_prev rDef xWit i =
              WhiteBoxProtocol.msgAt π_prev rDef xPref i ∧
              xWit j₀.castSucc = xPref j₀.castSucc :=
          ⟨xPref, rfl, rfl⟩
        let xWit := Classical.choose hex
        have hxWit := Classical.choose_spec hex
        let r0 := Classical.choose (exists_goodCoinAt i k hi_k π_prev rDef f hδ0 hdet_prev
          hsol_prev xWit)
        have hgoodWit : GoodCoinAt i k hi_k π_prev rDef f δ xWit r0 :=
          Classical.choose_spec (exists_goodCoinAt i k hi_k π_prev rDef f hδ0 hdet_prev
            hsol_prev xWit)
        have hrStar_eq : rStar (WhiteBoxProtocol.msgAt π_prev rDef xWit i) (xWit j₀.castSucc) =
            r0 := by
          dsimp only [xWit]
          rw [hxWit.1, hxWit.2]
          exact dite_eq_left_of_eq_true (eq_true hex)
        have hf_agree : ∀ z : ∀ j, X j,
            f (fun j => if j.val ≤ i then xWit j else z j) =
              f (fun j => if j.val ≤ i then xPref j else z j) := by
          intro z
          let u₁ : ∀ j, X j := fun j => if j.val ≤ i then xWit j else z j
          let u₂ : ∀ j, X j := fun j => if j.val ≤ i then xPref j else z j
          refine claim_13_prefix_agree π_prev hδ f hsol_prev rDef (Nat.le_of_lt hi_k)
            hdet_prev (fun j hj => ?_) ?_
          · by_cases hji : j.val = i
            · have hj_eq : j = j₀.castSucc := Fin.ext hji
              split_ifs
              · rw [hj_eq]; exact hxWit.2
              · omega
            · split_ifs
              · omega
              · rfl
          · have hm1 : WhiteBoxProtocol.msgAt π_prev rDef u₁ i =
                WhiteBoxProtocol.msgAt π_prev rDef xWit i :=
              WhiteBoxProtocol.msgAt_eq_of_prefix_eq π_prev rDef
                (fun j hj => by simp [u₁, hj.le])
            have hm2 : WhiteBoxProtocol.msgAt π_prev rDef u₂ i =
                WhiteBoxProtocol.msgAt π_prev rDef xPref i :=
              WhiteBoxProtocol.msgAt_eq_of_prefix_eq π_prev rDef
                (fun j hj => by simp [u₂, hj.le])
            rw [hm1, hm2, hxWit.1]
        have hres := goodCoinAt_pinStepAt i k hi_k π_prev rDef rStar π_prev.init π_prev.init
          f f xWit xPref hxWit.1 hxWit.2 hf_agree hrStar_eq hgoodWit
        exact hres

private lemma detOneWay_runFrom_eq_final_msgAt :
    {k : ℕ} → {X : Fin (k + 1) → Type*} → {Y : Type*} →
    (π : WhiteBoxProtocol k X Y) → (rDef : ∀ j, π.Rand j) →
    (finalStar : π.Msg → X (Fin.last k) → Y) → (x : ∀ j, X j) →
    let p : DetOneWayProtocol k X Y π.Msg :=
      { init := π.init
        step := fun j m xi => π.step j m xi (rDef j.castSucc)
        final := finalStar }
    p.runFrom x = finalStar (WhiteBoxProtocol.msgAt π rDef x k) (x (Fin.last k))
  | 0, _, _, π, rDef, finalStar, x => by
    simp [DetOneWayProtocol.runFrom_zero, WhiteBoxProtocol.msgAt]
  | k + 1, _, _, π, rDef, finalStar, x => by
    have ih := detOneWay_runFrom_eq_final_msgAt
      (π.tail (π.step 0 π.init (x 0) (rDef 0))) (fun j => rDef j.succ) finalStar
      (fun j => x j.succ)
    dsimp only
    rw [DetOneWayProtocol.runFrom_succ, WhiteBoxProtocol.msgAt_tail π rDef x k]
    exact ih

end DerandomizeHelpers

/-- **Theorem 3** (`lipics-icalp-2026-87`): Every `(k + 1)`-party white-box communication protocol
that solves a total function `f` with probability `δ > 1 / 2` can be derandomized into a
deterministic one-way protocol computing `f` everywhere with the exact same message alphabet. -/
theorem theorem_3_derandomize_total {k : ℕ} {X : Fin (k + 1) → Type*} {Y : Type*}
    (π : WhiteBoxProtocol k X Y) {δ : ℝ} (hδ : 1 / 2 < δ) (f : (∀ j, X j) → Y)
    (hπ : π.SolvesFun δ f) :
    ∃ p : DetOneWayProtocol k X Y π.Msg, p.ComputesFun f := by
  classical
  let rDef : ∀ j, π.Rand j := fun j => (π.rand j).support_nonempty.choose
  obtain ⟨step', hdet_k, hsol_k⟩ := derandomize_prefix_to_k π hδ f hπ rDef k le_rfl
  let π_k : WhiteBoxProtocol k X Y := { π with step := step' }
  have hex_r (m : π.Msg) (xk : X (Fin.last k))
      (h : ∃ xWit : ∀ j, X j, WhiteBoxProtocol.msgAt π_k rDef xWit k = m ∧ xWit (Fin.last k) = xk) :
      ∃ r ∈ (π.rand (Fin.last k)).support, π.final m xk r = f (Classical.choose h) := by
    let xWit := Classical.choose h
    by_contra hnone
    push Not at hnone
    have hP := WhiteBoxProtocol.run_ofInputs_eq_final_of_isPrefixDet_k π_k rDef hdet_k xWit
    have hs := hsol_k (WhiteBoxAdversary.ofInputs xWit)
    rw [WhiteBoxProtocol.successProb_eq] at hs
    rw [WhiteBoxProtocol.toOuterMeasure_ofInputs_fun_eq, hP] at hs
    have hxWit := Classical.choose_spec h
    have hzero : ((π.rand (Fin.last k)).map
        (fun r => π.final (WhiteBoxProtocol.msgAt π_k rDef xWit k)
          (xWit (Fin.last k)) r)).toOuterMeasure {f xWit} = 0 := by
      rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
      intro r
      by_cases hr : r ∈ (π.rand (Fin.last k)).support
      · have hne : π.final (WhiteBoxProtocol.msgAt π_k rDef xWit k)
            (xWit (Fin.last k)) r ≠ f xWit := by
          dsimp only [xWit]
          rw [hxWit.1, hxWit.2]
          exact hnone r hr
        simp [Set.indicator, hne]
      · rw [PMF.mem_support_iff, not_not] at hr
        simp [hr]
    simp only [π_k] at hs hzero
    rw [hzero, ENNReal.toReal_zero] at hs
    linarith
  let rFinal : π.Msg → X (Fin.last k) → π.Rand (Fin.last k) := fun m xk =>
    if h : ∃ xWit : ∀ j, X j, WhiteBoxProtocol.msgAt π_k rDef xWit k = m ∧ xWit (Fin.last k) = xk
    then Classical.choose (hex_r m xk h)
    else rDef (Fin.last k)
  let p : DetOneWayProtocol k X Y π.Msg :=
    { init := π.init
      step := fun j m xi => π_k.step j m xi (rDef j.castSucc)
      final := fun m xk => π.final m xk (rFinal m xk) }
  refine ⟨p, fun x => ?_⟩
  rw [detOneWay_runFrom_eq_final_msgAt π_k rDef (fun m xk => π.final m xk (rFinal m xk)) x]
  have hex : ∃ xWit : ∀ j, X j,
      WhiteBoxProtocol.msgAt π_k rDef xWit k = WhiteBoxProtocol.msgAt π_k rDef x k ∧
        xWit (Fin.last k) = x (Fin.last k) :=
    ⟨x, rfl, rfl⟩
  let xWit := Classical.choose hex
  have hxWit := Classical.choose_spec hex
  have hfin : π.final (WhiteBoxProtocol.msgAt π_k rDef x k) (x (Fin.last k))
      (rFinal (WhiteBoxProtocol.msgAt π_k rDef x k) (x (Fin.last k))) = f xWit := by
    simp only [rFinal, dite_eq_left_of_eq_true (eq_true hex)]
    exact (Classical.choose_spec (hex_r _ _ hex)).2
  rw [hfin]
  refine claim_13_prefix_agree π_k hδ f hsol_k rDef le_rfl hdet_k (fun j hj => ?_) hxWit.1
  have hlt : j.val < k + 1 := j.isLt
  have hj_eq : j = Fin.last k := Fin.ext (by simp [Fin.val_last]; omega)
  subst hj_eq
  exact hxWit.2

end Papers.lipics_icalp_2026_87
