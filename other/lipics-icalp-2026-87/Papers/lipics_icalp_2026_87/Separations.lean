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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.lipics_icalp_2026_87.Model
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separations Between White-Box and Deterministic Streaming, Part 1 (Section 6)

This module formalizes the definitions and `ENE` white-box upper bound from Section 6 of
`lipics-icalp-2026-87`:
* Definition 14 (`eneRel`, `eneStreamRel`), Definition 15 (`hitRel`, `hitStreamRel`),
  Definition 17 (`sdRel`), Definition 19 (`threeSIRel`), Definition 24 (`twoSIRel`).
* Lemma 16 (`lemma_16_ene_streaming`, `lemma_16_ene_comm`): `O((log n * log(nt)) / w)`
  white-box streaming and communication upper bounds for `ENE_{n,t,w}`.

See `SeparationsPart2` for the deterministic lower bounds and exponential separations.
-/

public section

namespace Papers.lipics_icalp_2026_87

open Finset
open scoped NNReal ENNReal

section Definitions

/-- Active intersection `I = {i | a i ≠ 0 ∧ b i ≠ 0}` for `ENE_{n,t,w}`. -/
@[expose] def eneI (n t : ℕ) (a b : Fin n → Fin (t + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun i => a i ≠ 0 ∧ b i ≠ 0

/-- Membership characterization for `eneI`. -/
theorem mem_eneI {n t : ℕ} {a b : Fin n → Fin (t + 1)} {i : Fin n} :
    i ∈ eneI n t a b ↔ a i ≠ 0 ∧ b i ≠ 0 := by
  simp [eneI]

/-- **Definition 14** (`ENE_{n,t,w}`): 3-party Boolean partial function relation on vectors
`a, b, c : Fin n → Fin (t + 1)`. -/
@[expose] def eneRel (n t : ℕ) (w : ℝ) (x : Fin 3 → Fin n → Fin (t + 1)) (y : Bool) : Prop :=
  let I := eneI n t (x 0) (x 1)
  (n : ℝ) * w ≤ (I.card : ℝ) →
    (((∀ i ∈ I, x 2 i = x 1 i) ∧ (∀ i ∉ I, x 2 i = 0)) → y = true) ∧
    (((∀ i ∈ I, x 2 i ≠ 0 ∧ x 2 i ≠ x 1 i) ∧ (∀ i ∉ I, x 2 i = 0)) → y = false)

/-- Stream formulation of `ENE_{n,t,w}` over length-`3 * n` streams `a ++ b ++ c`. -/
@[expose] def eneStreamRel (n t : ℕ) (w : ℝ) (u : List (Fin (t + 1))) (y : Bool) : Prop :=
  ∀ x : Fin 3 → Fin n → Fin (t + 1),
    u = flattenEncoded (fun _ => List.ofFn) x → eneRel n t w x y

/-- Active intersection `I = {i | a i = true ∧ b i = true}` for `hit_{n,w}`. -/
@[expose] def hitI (n : ℕ) (a b : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => a i = true ∧ b i = true

/-- Membership characterization for `hitI`. -/
theorem mem_hitI {n : ℕ} {a b : Fin n → Bool} {i : Fin n} :
    i ∈ hitI n a b ↔ a i = true ∧ b i = true := by
  simp [hitI]

/-- **Definition 15** (`hit_{n,w}`): relation outputting a subset `S ⊆ Fin n` of size at most
`(100 * logb 2 n) / w` such that `|I| < n * w` or `S ∩ I ≠ ∅`. -/
@[expose] def hitRel (n : ℕ) (w : ℝ) (x : Fin 2 → Fin n → Bool) (S : Finset (Fin n)) : Prop :=
  (S.card : ℝ) ≤ 100 * Real.logb 2 (n : ℝ) / w ∧
    (((hitI n (x 0) (x 1)).card : ℝ) < (n : ℝ) * w ∨ ∃ i ∈ S, i ∈ hitI n (x 0) (x 1))

/-- Stream formulation of `hit_{n,w}` over length-`2 * n` streams `a ++ b`. -/
@[expose] def hitStreamRel (n : ℕ) (w : ℝ) (u : List Bool) (S : Finset (Fin n)) : Prop :=
  ∀ x : Fin 2 → Fin n → Bool,
    u = flattenEncoded (fun _ => List.ofFn) x → hitRel n w x S

/-- **Definition 17** (`SD_{n,w}`): gap set-disjointness relation between Alice (`X_A`) and Bob
(`X_B`). -/
@[expose] def sdRel (n : ℕ) (w : ℝ) (X_A X_B : Finset (Fin n)) (y : Bool) : Prop :=
  ((X_A ∩ X_B).card = 0 → y = false) ∧ ((n : ℝ) * w ≤ ((X_A ∩ X_B).card : ℝ) → y = true)

/-- **Definition 19** (`3SI_{n,t,w}`): 3-party set-intersection consistency problem.
Party 0 holds `X_A`, Party 1 holds `(X_B, g_B)`, Party 2 holds `(X_C, g_C)`. -/
@[expose] def threeSIInputs (n t : ℕ) : Fin 3 → Type
  | 0 => Finset (Fin n)
  | 1 => Finset (Fin n) × (Fin n → Fin t)
  | 2 => Finset (Fin n) × (Fin n → Fin t)

/-- **Definition 19** (`3SI_{n,t,w}` relation): promised `X_C = X_A ∩ X_B` and
`n * w ≤ |X_C|`, decide whether `g_B = g_C` on `X_C` vs `g_B ≠ g_C` everywhere on `X_C`. -/
@[expose] def threeSIRel (n t : ℕ) (w : ℝ) (x : ∀ i, threeSIInputs n t i) (y : Bool) : Prop :=
  let X_A : Finset (Fin n) := x 0
  let X_B : Finset (Fin n) := (x 1).1
  let g_B : Fin n → Fin t := (x 1).2
  let X_C : Finset (Fin n) := (x 2).1
  let g_C : Fin n → Fin t := (x 2).2
  X_C = X_A ∩ X_B → (n : ℝ) * w ≤ (X_C.card : ℝ) →
    ((∀ i ∈ X_C, g_B i = g_C i) → y = true) ∧ ((∀ i ∈ X_C, g_B i ≠ g_C i) → y = false)

/-- **Definition 24** (`2SI_{n,w}`): Alice has `X_A`, Bob has `X_B`, output `X' ⊆ Fin n` of size
at most `(100 * logb 2 n) / w` such that `|X_A ∩ X_B| < n * w` or `(X' ∩ X_A ∩ X_B).Nonempty`. -/
@[expose] def twoSIRel (n : ℕ) (w : ℝ) (x : Fin 2 → Finset (Fin n)) (X' : Finset (Fin n)) :
    Prop :=
  (X'.card : ℝ) ≤ 100 * Real.logb 2 (n : ℝ) / w ∧
    (((x 0 ∩ x 1).card : ℝ) < (n : ℝ) * w ∨ (X' ∩ (x 0 ∩ x 1)).Nonempty)

/-- Characterization of `twoSIRel`. -/
theorem twoSIRel_iff (n : ℕ) (w : ℝ) (x : Fin 2 → Finset (Fin n)) (X' : Finset (Fin n)) :
    twoSIRel n w x X' ↔
      (X'.card : ℝ) ≤ 100 * Real.logb 2 (n : ℝ) / w ∧
        (((x 0 ∩ x 1).card : ℝ) < (n : ℝ) * w ∨ (X' ∩ (x 0 ∩ x 1)).Nonempty) :=
  Iff.rfl

end Definitions

section BlockHelpers

private lemma length_flatten3 {n : ℕ} {α : Type*} (x : Fin 3 → Fin n → α) :
    (flattenEncoded (fun _ : Fin 3 => List.ofFn) x).length = 3 * n := by
  simp [flattenEncoded_succ, flattenEncoded_zero, List.length_append, List.length_ofFn]
  omega

private lemma length_flatten2 {n : ℕ} {α : Type*} (x : Fin 2 → Fin n → α) :
    (flattenEncoded (fun _ : Fin 2 => List.ofFn) x).length = 2 * n := by
  simp [flattenEncoded_succ, flattenEncoded_zero, List.length_append, List.length_ofFn]
  omega

private lemma flatten3_split {n : ℕ} {α : Type*} (x : Fin 3 → Fin n → α) :
    flattenEncoded (fun _ : Fin 3 => List.ofFn) x =
      List.ofFn (x 0) ++ (List.ofFn (x 1) ++ List.ofFn (x 2)) := rfl

private lemma flatten2_split {n : ℕ} {α : Type*} (x : Fin 2 → Fin n → α) :
    flattenEncoded (fun _ : Fin 2 => List.ofFn) x =
      List.ofFn (x 0) ++ List.ofFn (x 1) := rfl

private lemma ofFn_suffix_of_length {n : ℕ} {α : Type*} (f : Fin n → α) (u : List α)
    (i : ℕ) (hi : i ≤ n) :
    (List.ofFn (fun j : Fin (n - i) => f ⟨i + j.val, by omega⟩) ++ u).length =
      (n - i) + u.length := by
  simp [List.length_append, List.length_ofFn]

private lemma list_ofFn_drop {n : ℕ} {α : Type*} (f : Fin n → α) (k : ℕ) (hk : k ≤ n) :
    List.ofFn f =
      List.ofFn (fun j : Fin k => f ⟨j.val, by omega⟩) ++
        List.ofFn (fun j : Fin (n - k) => f ⟨k + j.val, by omega⟩) := by
  refine List.ext_getElem ?_ ?_
  · simp [List.length_append, List.length_ofFn]; omega
  · intro m hm1 hm2
    simp only [List.length_ofFn] at hm1
    by_cases hmk : m < k
    · simp [List.getElem_append_left, hmk, List.getElem_ofFn]
    · have hm_ge : k ≤ m := Nat.le_of_not_lt hmk
      rw [List.getElem_append_right (by simpa [List.length_ofFn] using hm_ge)]
      simp only [List.getElem_ofFn, List.length_ofFn]
      congr 1; apply Fin.ext; simp only; omega

end BlockHelpers

section StreamingAlgorithms

private noncomputable def bernoulliPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp, ENNReal.coe_one])

private lemma bernoulliPMF_true (p : ℝ≥0) (hp : p ≤ 1) :
    (bernoulliPMF p hp true).toReal = (p : ℝ) := by
  simp [bernoulliPMF]

private lemma bernoulliPMF_false (p : ℝ≥0) (hp : p ≤ 1) :
    (bernoulliPMF p hp false).toReal = 1 - (p : ℝ) := by
  simp [bernoulliPMF, hp]

/-- Probability that at least `k` out of `m` i.i.d. Bernoulli(`p`) coin flips are `true`. -/
private noncomputable def fOver (p : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, k + 1 => p * fOver p m k + (1 - p) * fOver p m (k + 1)

private lemma fOver_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ m k, 0 ≤ fOver p m k
  | _, 0 => by simp [fOver]
  | 0, _ + 1 => by simp [fOver]
  | m + 1, k + 1 => by
      dsimp only [fOver]
      have : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      exact add_nonneg (mul_nonneg hp0 (fOver_nonneg hp0 hp1 m k))
        (mul_nonneg this (fOver_nonneg hp0 hp1 m (k + 1)))

private lemma fOver_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ m k, fOver p m k ≤ 1
  | _, 0 => by simp [fOver]
  | 0, _ + 1 => by simp [fOver]
  | m + 1, k + 1 => by
      dsimp only [fOver]
      have h1 : fOver p m k ≤ 1 := fOver_le_one hp0 hp1 m k
      have h2 : fOver p m (k + 1) ≤ 1 := fOver_le_one hp0 hp1 m (k + 1)
      have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      nlinarith

private lemma fOver_eq_pi_count (p : ℝ≥0) (hp : p ≤ 1) :
    ∀ m k : ℕ,
      fOver (p : ℝ) m k =
        ((Cslib.Probability.PMF.pi (fun _ : Fin m => bernoulliPMF p hp)).toOuterMeasure
          { c : Fin m → Bool | k ≤ #{ j : Fin m | c j = true } }).toReal
  | 0, 0 => by
      have huniv : ({ c : Fin 0 → Bool | (0 : ℕ) ≤ #{ j : Fin 0 | c j = true } } :
          Set (Fin 0 → Bool)) = Set.univ := by ext c; simp
      rw [fOver, huniv, PMF.toOuterMeasure_apply]
      simp only [Set.indicator_univ, PMF.tsum_coe, ENNReal.toReal_one]
  | 0, k + 1 => by
      have hemp : ({ c : Fin 0 → Bool | k + 1 ≤ #{ j : Fin 0 | c j = true } } :
          Set (Fin 0 → Bool)) = ∅ := by ext c; simp
      rw [fOver, hemp]
      simp
  | m + 1, 0 => by
      have huniv : ({ c : Fin (m + 1) → Bool | (0 : ℕ) ≤ #{ j : Fin (m + 1) | c j = true } } :
          Set (Fin (m + 1) → Bool)) = Set.univ := by ext c; simp
      rw [fOver, huniv, PMF.toOuterMeasure_apply]
      simp only [Set.indicator_univ, PMF.tsum_coe, ENNReal.toReal_one]
  | m + 1, k + 1 => by
      classical
      let P : (d : ℕ) → PMF (Fin d → Bool) := fun d =>
        Cslib.Probability.PMF.pi (fun _ : Fin d => bernoulliPMF p hp)
      let E : (d : ℕ) → ℕ → Set (Fin d → Bool) := fun d req =>
        { c : Fin d → Bool | req ≤ #{ j : Fin d | c j = true } }
      have hsplit : ((P (m + 1)).toOuterMeasure (E (m + 1) (k + 1))).toReal =
          (bernoulliPMF p hp true).toReal * ((P m).toOuterMeasure (E m k)).toReal +
          (bernoulliPMF p hp false).toReal * ((P m).toOuterMeasure (E m (k + 1))).toReal := by
        have hpi : P (m + 1) = (bernoulliPMF p hp).bind fun b =>
            (P m).map (fun c => Fin.cons b c) :=
          Cslib.Probability.PMF.pi_fin_succ m (bernoulliPMF p hp)
        rw [hpi, PMF.toOuterMeasure_bind_apply, tsum_fintype]
        have hne : ∀ b : Bool, bernoulliPMF p hp b *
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
      rw [fOver, hsplit, bernoulliPMF_true p hp, bernoulliPMF_false p hp,
        fOver_eq_pi_count p hp m k, fOver_eq_pi_count p hp m (k + 1)]

private lemma fOver_chernoff_le {n cap : ℕ} {p μ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hμ : (n : ℝ) * p ≤ μ) (hcap : 2 * μ ≤ (cap : ℝ)) :
    fOver p n cap ≤ Real.exp (- (μ / 3)) := by
  let pnn : ℝ≥0 := ⟨p, hp0⟩
  have hpnn : pnn ≤ 1 := hp1
  have hpn : (pnn : ℝ) = p := rfl
  rw [← hpn, fOver_eq_pi_count pnn hpnn n cap]
  let score : Fin n → Bool → ℝ := fun _ b => if b then 1 else 0
  have hscore : ∀ i b, b ∈ (bernoulliPMF pnn hpnn).support → score i b ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ b _; cases b <;> simp [score]
  have hmean : ∑ _i : Fin n, ∑ b : Bool, (bernoulliPMF pnn hpnn b).toReal * score _i b ≤ μ := by
    have h1 : ∀ _i : Fin n, ∑ b : Bool, (bernoulliPMF pnn hpnn b).toReal * score _i b = p := by
      intro _i
      rw [Fintype.sum_bool]
      simp [score, bernoulliPMF_true pnn hpnn, hpn]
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
    (fun _ : Fin n => bernoulliPMF pnn hpnn) score hscore hmean zero_le_one le_rfl
  simpa [one_pow] using hch

private def listLeCapEnc (α : Type*) (cap : ℕ) :
    { l : List α // l.length ≤ cap } → Fin (cap + 1) × (Fin cap → Option α) := fun l =>
  (⟨l.1.length, Nat.lt_succ_of_le l.2⟩,
    fun i => if hi : i.val < l.1.length then some l.1[i.val] else none)

private lemma listLeCapEnc_injective (α : Type*) (cap : ℕ) :
    Function.Injective (listLeCapEnc α cap) := by
  intro l₁ l₂ heq
  have hlen : l₁.1.length = l₂.1.length := by
    simpa [listLeCapEnc] using congrArg (fun p => p.1.val) heq
  have hget := congrArg Prod.snd heq
  apply Subtype.ext
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have hi_cap : i < cap := lt_of_lt_of_le hi₁ l₁.2
  have hi_fun := congrFun hget ⟨i, hi_cap⟩
  simp only [listLeCapEnc, hi₁, ↓reduceDIte, hi₂, Option.some.injEq] at hi_fun
  exact hi_fun

private noncomputable instance listLeCapFintype (α : Type*) [Fintype α] (cap : ℕ) :
    Fintype { l : List α // l.length ≤ cap } :=
  Fintype.ofInjective (listLeCapEnc α cap) (listLeCapEnc_injective α cap)

private lemma listLeCap_card_le (α : Type*) [Fintype α] (cap : ℕ) :
    Fintype.card { l : List α // l.length ≤ cap } ≤ (cap + 1) * (Fintype.card α + 1) ^ cap := by
  have hle := Fintype.card_le_of_injective (listLeCapEnc α cap) (listLeCapEnc_injective α cap)
  simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option] using hle

private structure EneState (n t cap : ℕ) where
  step : Fin (3 * n + 1)
  buf : { l : List (Fin n × Fin (t + 1)) // l.length ≤ cap }
  hasAns : Bool
  ans : Bool

private noncomputable instance eneStateFintype (n t cap : ℕ) : Fintype (EneState n t cap) :=
  Fintype.ofEquiv
    (Fin (3 * n + 1) × { l : List (Fin n × Fin (t + 1)) // l.length ≤ cap } × Bool × Bool)
    { toFun := fun ⟨s, b, h, a⟩ => ⟨s, b, h, a⟩
      invFun := fun q => ⟨q.1, q.2, q.3, q.4⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

private def eneUpdate (n t cap : ℕ) (q : EneState n t cap) (x : Fin (t + 1)) (r : Bool) :
    EneState n t cap :=
  let idx := q.step.val
  if h1 : idx < n then
    ⟨⟨idx + 1, by omega⟩, q.buf, q.hasAns, q.ans⟩
  else if h2 : idx < 2 * n then
    let i : Fin n := ⟨idx - n, by omega⟩
    if hlen : r = true ∧ q.buf.1.length < cap then
      ⟨⟨idx + 1, by omega⟩, ⟨q.buf.1 ++ [(i, x)], by simp [hlen.2]⟩, q.hasAns, q.ans⟩
    else
      ⟨⟨idx + 1, by omega⟩, q.buf, q.hasAns, q.ans⟩
  else if h3 : idx < 3 * n then
    let j : Fin n := ⟨idx - 2 * n, by omega⟩
    if !q.hasAns && x ≠ 0 then
      match q.buf.1.find? (fun e => decide (e.1 = j)) with
      | some (_, b_j) => ⟨⟨idx + 1, by omega⟩, q.buf, true, decide (x = b_j)⟩
      | none => ⟨⟨idx + 1, by omega⟩, q.buf, q.hasAns, q.ans⟩
    else
      ⟨⟨idx + 1, by omega⟩, q.buf, q.hasAns, q.ans⟩
  else q

private noncomputable def eneStreamAlg (n t cap : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    WhiteBoxStreaming (EneState n t cap) (Fin (t + 1)) Bool Bool where
  init := ⟨0, ⟨[], Nat.zero_le cap⟩, false, false⟩
  rand := bernoulliPMF p hp
  update := eneUpdate n t cap
  output q := q.ans

private lemma eneStreamAlg_space {n t cap : ℕ}
    (p : ℝ≥0) (hp : p ≤ 1) :
    let b := Nat.clog 2 ((3 * n + 1) * (cap + 1) * (n * (t + 1) + 1) ^ cap * 4)
    (eneStreamAlg n t cap p hp).SpaceLE b := by
  classical
  intro b
  refine WhiteBoxStreaming.spaceLE_of_card_le _ ?_
  have hcard : Fintype.card (EneState n t cap) ≤
      (3 * n + 1) * (cap + 1) * (n * (t + 1) + 1) ^ cap * 4 := by
    have heq : Fintype.card (EneState n t cap) =
        Fintype.card (Fin (3 * n + 1) × { l : List (Fin n × Fin (t + 1)) // l.length ≤ cap } ×
          Bool × Bool) := by
      refine Fintype.card_congr
        { toFun := fun q => (q.1, q.2, q.3, q.4)
          invFun := fun ⟨s, bf, h, a⟩ => ⟨s, bf, h, a⟩
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun _ => rfl }
    rw [heq, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    have hbuf := listLeCap_card_le (Fin n × Fin (t + 1)) cap
    simp only [Fintype.card_prod, Fintype.card_fin] at hbuf
    calc (3 * n + 1) * (Fintype.card { l : List (Fin n × Fin (t + 1)) // l.length ≤ cap } *
          (2 * 2))
        ≤ (3 * n + 1) * ((cap + 1) * (n * (t + 1) + 1) ^ cap * 4) := by gcongr
      _ = (3 * n + 1) * (cap + 1) * (n * (t + 1) + 1) ^ cap * 4 := by ring
  exact hcard.trans (Nat.le_pow_clog (by decide) _)

private lemma toReal_toOuterMeasure_le_one {α : Type*} (μ : PMF α) (E : Set α) :
    (μ.toOuterMeasure E).toReal ≤ 1 := by
  have h1 := Cslib.Probability.PMF.toOuterMeasure_le_one μ E
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)

private lemma toReal_toOuterMeasure_bind_le {α β : Type*} (μ : PMF α) (f : α → PMF β)
    (E : Set β) {B : ℝ} (hB : ∀ a, ((f a).toOuterMeasure E).toReal ≤ B) :
    ((μ.bind f).toOuterMeasure E).toReal ≤ B := by
  obtain ⟨a₀, _⟩ := μ.support_nonempty
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg.trans (hB a₀)
  have hle : (μ.bind f).toOuterMeasure E ≤ ENNReal.ofReal B := by
    rw [PMF.toOuterMeasure_bind_apply]
    calc ∑' a, μ a * (f a).toOuterMeasure E
        ≤ ∑' a, μ a * ENNReal.ofReal B := by
          refine tsum_le_tsum fun a => mul_le_mul_right ?_ _
          exact ENNReal.le_ofReal_iff_toReal_le
            (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hB0 |>.mpr (hB a)
      _ = ENNReal.ofReal B := by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
  exact ENNReal.toReal_le_of_le_ofReal hB0 hle

private lemma toReal_toOuterMeasure_bernoulli_bind {β : Type*} (p : ℝ≥0) (hp : p ≤ 1)
    (f : Bool → PMF β) (E : Set β) :
    (((bernoulliPMF p hp).bind f).toOuterMeasure E).toReal =
      (p : ℝ) * ((f true).toOuterMeasure E).toReal +
        (1 - (p : ℝ)) * ((f false).toOuterMeasure E).toReal := by
  rw [PMF.toOuterMeasure_bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun b _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _),
    Fintype.sum_bool]
  simp only [ENNReal.toReal_mul, bernoulliPMF_true, bernoulliPMF_false]

private lemma runFrom_cons_toReal_le {σ α β R : Type*} (S : WhiteBoxStreaming σ α β R)
    {m : ℕ} (q : σ) (pick : PMF α) (next : α → R → StreamingAdversary α R m)
    (E : Set (List α × β)) {B : ℝ}
    (hB : ∀ a : α, ∀ r : R,
      ((S.runFrom (S.update q a r) (next a r)).toOuterMeasure
        {p | (a :: p.1, p.2) ∈ E}).toReal ≤ B) :
    ((S.runFrom q (.cons pick next)).toOuterMeasure E).toReal ≤ B := by
  rw [WhiteBoxStreaming.runFrom_cons]
  refine toReal_toOuterMeasure_bind_le pick _ E fun a =>
    toReal_toOuterMeasure_bind_le S.rand _ E fun r => ?_
  have heq :
      ((S.runFrom (S.update q a r) (next a r)).map fun p => (a :: p.1, p.2)).toOuterMeasure E =
        (S.runFrom (S.update q a r) (next a r)).toOuterMeasure {p | (a :: p.1, p.2) ∈ E} :=
    PMF.toOuterMeasure_map_apply _ _ _
  change (((S.runFrom (S.update q a r) (next a r)).map fun p =>
    (a :: p.1, p.2)).toOuterMeasure E).toReal ≤ B
  rw [heq]
  exact hB a r

private lemma runFrom_cons_split {σ α β R : Type*} (S : WhiteBoxStreaming σ α β R)
    {m : ℕ} (q : σ) (pick : PMF α) (next : α → R → StreamingAdversary α R m)
    (E : Set (List α × β)) {B : ℝ}
    (hB : ∀ a : α,
      ((S.rand.bind fun r =>
        (S.runFrom (S.update q a r) (next a r)).map
          fun p => (a :: p.1, p.2)).toOuterMeasure E).toReal ≤ B) :
    ((S.runFrom q (.cons pick next)).toOuterMeasure E).toReal ≤ B := by
  rw [WhiteBoxStreaming.runFrom_cons]
  exact toReal_toOuterMeasure_bind_le pick _ E hB

private def phase3Inv {n t cap : ℕ} (a b : Fin n → Fin (t + 1))
    (cPref : List (Fin (t + 1))) (q : EneState n t cap) : Prop :=
  q.step.val = 2 * n + cPref.length ∧
  (∀ e ∈ q.buf.1, e.2 = b e.1) ∧
  (q.hasAns = true →
    (∃ j : Fin n, ∃ _ : j.val < cPref.length, j ∉ eneI n t a b ∧ cPref[j.val] ≠ 0) ∨
    (((∀ j : Fin n, (hj : j.val < cPref.length) → j ∈ eneI n t a b → cPref[j.val] = b j) →
        q.ans = true) ∧
     ((∀ j : Fin n, (hj : j.val < cPref.length) → j ∈ eneI n t a b →
        cPref[j.val] ≠ 0 ∧ cPref[j.val] ≠ b j) → q.ans = false))) ∧
  (q.hasAns = false →
    (∃ e ∈ q.buf.1, e.1 ∈ eneI n t a b ∧ cPref.length ≤ e.1.val) ∨
    (∃ j : Fin n, ∃ _ : j.val < cPref.length, j ∈ eneI n t a b ∧ cPref[j.val] = 0))

private lemma phase3Inv_step {n t cap : ℕ} (a b : Fin n → Fin (t + 1))
    (cPref : List (Fin (t + 1))) (hc : cPref.length < n) (q : EneState n t cap)
    (hq : phase3Inv a b cPref q) (x : Fin (t + 1)) (r : Bool) :
    phase3Inv a b (cPref ++ [x]) (eneUpdate n t cap q x r) := by
  rcases hq with ⟨hstep, hbuf, hT, hF⟩
  have hn1 : ¬ q.step.val < n := by omega
  have hn2 : ¬ q.step.val < 2 * n := by omega
  have hn3 : q.step.val < 3 * n := by omega
  let j₀ : Fin n := ⟨cPref.length, hc⟩
  have hj₀_eq : (⟨q.step.val - 2 * n, by omega⟩ : Fin n) = j₀ := Fin.ext (by dsimp [j₀]; omega)
  have hget_old : ∀ (j : Fin n) (hj : j.val < cPref.length),
      (cPref ++ [x])[j.val]'(by simp; omega) = cPref[j.val] := fun j hj =>
    List.getElem_append_left hj
  have hget_new : (cPref ++ [x])[cPref.length]'(by simp) = x := by
    simp [List.getElem_append_right]
  by_cases ha : q.hasAns = true
  · have hupd : eneUpdate n t cap q x r = ⟨⟨q.step.val + 1, by omega⟩, q.buf, q.hasAns, q.ans⟩ := by
      simp [eneUpdate, hn1, hn2, hn3, ha]
    rw [hupd]
    refine ⟨by simp [hstep]; omega, hbuf, fun _ => ?_, fun hf => by simp [ha] at hf⟩
    rcases hT ha with ⟨j, hj, hjI, hjne⟩ | ⟨hYes, hNo⟩
    · exact Or.inl ⟨j, by simp; omega, hjI, by simpa [hget_old j hj] using hjne⟩
    · refine Or.inr ⟨fun h => hYes fun j hj => ?_, fun h => hNo fun j hj => ?_⟩
      · simpa [hget_old j hj] using h j (by simp; omega)
      · simpa [hget_old j hj] using h j (by simp; omega)
  · have haF : q.hasAns = false := Bool.eq_false_iff.mpr ha
    by_cases hx0 : x = 0
    · have hupd : eneUpdate n t cap q x r = ⟨⟨q.step.val + 1, by omega⟩, q.buf, false, q.ans⟩ := by
        simp [eneUpdate, hn1, hn2, hn3, haF, hx0]
      rw [hupd]
      refine ⟨by simp [hstep]; omega, hbuf, fun ht => by simp at ht, fun _ => ?_⟩
      rcases hF haF with ⟨e, hebuf, heI, hele⟩ | ⟨j, hj, hjI, hj0⟩
      · by_cases hej : e.1 = j₀
        · refine Or.inr ⟨j₀, by simp [j₀], by simpa [hej] using heI, ?_⟩
          simpa [j₀, hget_new] using hx0
        · have hne : e.1.val ≠ cPref.length := fun heq => hej (Fin.ext heq)
          exact Or.inl ⟨e, hebuf, heI, by simp; omega⟩
      · exact Or.inr ⟨j, by simp; omega, hjI, by simpa [hget_old j hj] using hj0⟩
    · cases hfind : q.buf.1.find? (fun e => decide (e.1 = j₀)) with
      | none =>
        have hupd :
            eneUpdate n t cap q x r = ⟨⟨q.step.val + 1, by omega⟩, q.buf, false, q.ans⟩ := by
          simp [eneUpdate, hn1, hn2, hn3, haF, hx0, hj₀_eq, hfind]
        rw [hupd]
        refine ⟨by simp [hstep]; omega, hbuf, fun ht => by simp at ht, fun _ => ?_⟩
        rcases hF haF with ⟨e, hebuf, heI, hele⟩ | ⟨j, hj, hjI, hj0⟩
        · have hnone := List.find?_eq_none.mp hfind e hebuf
          have hne : e.1 ≠ j₀ := by simpa using hnone
          have hnev : e.1.val ≠ cPref.length := fun heq => hne (Fin.ext heq)
          exact Or.inl ⟨e, hebuf, heI, by simp; omega⟩
        · exact Or.inr ⟨j, by simp; omega, hjI, by simpa [hget_old j hj] using hj0⟩
      | some p0 =>
        obtain ⟨i0, bj⟩ := p0
        have hmem : (i0, bj) ∈ q.buf.1 := List.mem_of_find?_eq_some hfind
        have hpred := List.find?_some hfind
        have hi0 : i0 = j₀ := by simpa using hpred
        have hbj : bj = b j₀ := by rw [← hi0]; exact hbuf (i0, bj) hmem
        have hupd : eneUpdate n t cap q x r =
            ⟨⟨q.step.val + 1, by omega⟩, q.buf, true, decide (x = bj)⟩ := by
          simp [eneUpdate, hn1, hn2, hn3, haF, hx0, hj₀_eq, hfind]
        rw [hupd]
        refine ⟨by simp [hstep]; omega, hbuf, fun _ => ?_, fun hf => by simp at hf⟩
        by_cases hjI : j₀ ∈ eneI n t a b
        · refine Or.inr ⟨fun hYes => ?_, fun hNo => ?_⟩
          · have hxj := hYes j₀ (by simp [j₀]) hjI
            have hxj' : x = b j₀ := by simpa [j₀, hget_new] using hxj
            simp [hbj, hxj']
          · have hxj := hNo j₀ (by simp [j₀]) hjI
            have hxj' : x ≠ b j₀ := by simpa [j₀, hget_new] using hxj.2
            simp [hbj, hxj']
        · exact Or.inl ⟨j₀, by simp [j₀], hjI, by simpa [j₀, hget_new] using hx0⟩

private lemma eneStreamAlg_phase3_support {n t cap : ℕ} {w : ℝ} {p : ℝ≥0} {hp : p ≤ 1}
    (a b : Fin n → Fin (t + 1)) :
    ∀ (rem₃ : ℕ) (cPref : List (Fin (t + 1))), cPref.length + rem₃ = n →
      ∀ (q : EneState n t cap), phase3Inv a b cPref q →
      ∀ (adv : StreamingAdversary (Fin (t + 1)) Bool rem₃)
        (u : List (Fin (t + 1))) (y : Bool),
        (u, y) ∈ ((eneStreamAlg n t cap p hp).runFrom q adv).support →
        eneStreamRel n t w (List.ofFn a ++ List.ofFn b ++ cPref ++ u) y
  | 0, cPref, hc, q, hq, .nil, u, y, hu => by
      simp only [eneStreamAlg, WhiteBoxStreaming.runFrom, PMF.support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hu
      rcases hu with ⟨rfl, rfl⟩
      simp only [List.append_nil]
      intro x hx hx_card
      have hlen_c : cPref.length = n := by omega
      have hflat : List.ofFn a ++ (List.ofFn b ++ cPref) =
          List.ofFn (x 0) ++ (List.ofFn (x 1) ++ List.ofFn (x 2)) := by
        simpa [flatten3_split, List.append_assoc] using hx
      have hxa : a = x 0 := by
        have h1 := List.append_inj_left hflat (by simp [List.length_ofFn])
        exact List.ofFn_injective h1
      have hflat2 := List.append_inj_right hflat (by simp [List.length_ofFn])
      have hxb : b = x 1 := by
        have h1 := List.append_inj_left hflat2 (by simp [List.length_ofFn])
        exact List.ofFn_injective h1
      have hxc : cPref = List.ofFn (x 2) :=
        List.append_inj_right hflat2 (by simp [List.length_ofFn])
      have hc_elem : ∀ j : Fin n, cPref[j.val]'(by omega) = x 2 j := fun j => by
        have h1 := congrArg (fun l => l[j.val]?) hxc
        simpa [List.getElem?_eq_getElem (by omega : j.val < cPref.length),
          List.getElem?_eq_getElem (by simp : j.val < (List.ofFn (x 2)).length)] using h1
      subst hxa hxb
      rcases hq with ⟨_, _, hT, hF⟩
      have hhas_zero : ∀ j : Fin n, j ∈ eneI n t (x 0) (x 1) → cPref[j.val]'(by omega) = 0 →
          ¬ ((∀ i ∈ eneI n t (x 0) (x 1), x 2 i = x 1 i) ∨
             (∀ i ∈ eneI n t (x 0) (x 1), x 2 i ≠ 0 ∧ x 2 i ≠ x 1 i)) := by
        intro j hjI hj0 hcase
        have hx0 : x 2 j = 0 := by simpa [hc_elem j] using hj0
        have hjI' : x 0 j ≠ 0 ∧ x 1 j ≠ 0 := by
          simpa [eneI, Finset.mem_filter, Finset.mem_univ, true_and] using hjI
        rcases hcase with hY | hN
        · exact hjI'.2 (hY j hjI ▸ hx0)
        · exact (hN j hjI).1 hx0
      refine ⟨fun hYes => ?_, fun hNo => ?_⟩
      · have hhas : q.hasAns = true := by
          by_contra hnf
          rcases hF (Bool.eq_false_iff.mpr hnf) with ⟨e, _, _, hele⟩ | ⟨j, _, hjI, hj0⟩
          · exact absurd hele (not_le.mpr (by omega))
          · exact hhas_zero j hjI hj0 (Or.inl hYes.1)
        rcases hT hhas with ⟨j, _, hjI, hjne⟩ | ⟨hY, _⟩
        · exact absurd (by simpa [hc_elem j] using hYes.2 j hjI) hjne
        · exact hY fun j _ hjI => by simpa [hc_elem j] using hYes.1 j hjI
      · have hhas : q.hasAns = true := by
          by_contra hnf
          rcases hF (Bool.eq_false_iff.mpr hnf) with ⟨e, _, _, hele⟩ | ⟨j, _, hjI, hj0⟩
          · exact absurd hele (not_le.mpr (by omega))
          · exact hhas_zero j hjI hj0 (Or.inr hNo.1)
        rcases hT hhas with ⟨j, _, hjI, hjne⟩ | ⟨_, hN⟩
        · exact absurd (by simpa [hc_elem j] using hNo.2 j hjI) hjne
        · exact hN fun j _ hjI => by simpa [hc_elem j] using hNo.1 j hjI
  | m + 1, cPref, hc, q, hq, .cons _ next, u, y, hu => by
      simp only [eneStreamAlg, WhiteBoxStreaming.runFrom_cons, PMF.support_bind, PMF.support_pure,
        Set.mem_iUnion, Set.mem_singleton_iff, Prod.mk.injEq] at hu
      rcases hu with ⟨a', _, r, _, ⟨u', _⟩, hy', rfl, rfl⟩
      have ih := eneStreamAlg_phase3_support (w := w) a b m (cPref ++ [a']) (by simp; omega)
        (eneUpdate n t cap q a' r) (phase3Inv_step a b cPref (by omega) q hq a' r)
        (next a' r) u' y hy'
      simpa [List.append_assoc] using ih

private lemma eneStreamAlg_phase3_toReal {n t cap : ℕ} {w : ℝ} {p : ℝ≥0} {hp : p ≤ 1}
    (a b : Fin n → Fin (t + 1)) (q : EneState n t cap) (hq : phase3Inv a b [] q)
    (adv : StreamingAdversary (Fin (t + 1)) Bool n) :
    (((eneStreamAlg n t cap p hp).runFrom q adv).toOuterMeasure
      {u | ¬ eneStreamRel n t w (List.ofFn a ++ List.ofFn b ++ u.1) u.2}).toReal = 0 := by
  have hzero :
      ((eneStreamAlg n t cap p hp).runFrom q adv).toOuterMeasure
        {u | ¬ eneStreamRel n t w (List.ofFn a ++ List.ofFn b ++ u.1) u.2} = 0 := by
    rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
    rintro ⟨u, y⟩
    by_cases hs : (u, y) ∈ ((eneStreamAlg n t cap p hp).runFrom q adv).support
    · have hrel := eneStreamAlg_phase3_support (w := w) a b n [] (by simp) q hq adv u y hs
      simp only [List.append_nil] at hrel
      exact Set.indicator_of_notMem (by simpa [List.append_assoc] using hrel) _
    · have hp0 : ((eneStreamAlg n t cap p hp).runFrom q adv) (u, y) = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr hs
      by_cases hmem : (u, y) ∈ {u | ¬ eneStreamRel n t w (List.ofFn a ++ List.ofFn b ++ u.1) u.2}
      · rw [Set.indicator_of_mem hmem, hp0]
      · rw [Set.indicator_of_notMem hmem]
  simp only [List.append_assoc] at hzero
  simp [hzero]

private def phase2BufValid {n t : ℕ} (bPref : List (Fin (t + 1)))
    (buf : List (Fin n × Fin (t + 1))) : Prop :=
  ∀ e ∈ buf, ∃ hi : e.1.val < bPref.length, e.2 = bPref[e.1.val]

private def phase2Hit {n t : ℕ} (a : Fin n → Fin (t + 1))
    (buf : List (Fin n × Fin (t + 1))) : Bool :=
  buf.any fun e => decide (a e.1 ≠ 0 ∧ e.2 ≠ 0)

private lemma phase2Hit_iff {n t : ℕ} (a : Fin n → Fin (t + 1))
    (buf : List (Fin n × Fin (t + 1))) :
    phase2Hit a buf = true ↔ ∃ e ∈ buf, a e.1 ≠ 0 ∧ e.2 ≠ 0 := by
  simp [phase2Hit]

private def phase2SeenI {n t : ℕ} (a : Fin n → Fin (t + 1))
    (bPref : List (Fin (t + 1))) (hb : bPref.length ≤ n) : ℕ :=
  #{ j : Fin bPref.length | a ⟨j.val, by omega⟩ ≠ 0 ∧ bPref[j.val] ≠ 0 }

private lemma eneStreamAlg_phase2 {n t cap : ℕ} {w : ℝ} {p : ℝ≥0} (hp : p ≤ 1)
    (a : Fin n → Fin (t + 1)) :
    ∀ (rem₂ : ℕ) (bPref : List (Fin (t + 1))) (hb : bPref.length + rem₂ = n)
      (q : EneState n t cap)
      (hqStep : q.step.val = n + bPref.length),
      q.hasAns = false →
      phase2BufValid bPref q.buf.1 →
      ∀ (adv : StreamingAdversary (Fin (t + 1)) Bool (n + rem₂)),
      let need := Nat.ceil ((n : ℝ) * w) - phase2SeenI a bPref (by omega)
      (((eneStreamAlg n t cap p hp).runFrom q adv).toOuterMeasure
        {u | ¬ eneStreamRel n t w (List.ofFn a ++ bPref ++ u.1) u.2}).toReal ≤
          if phase2Hit a q.buf.1 = true then 0
          else if rem₂ < need then 0
          else (1 - (p : ℝ)) ^ need + fOver (p : ℝ) rem₂ (cap - q.buf.1.length) := by
  intro rem₂
  induction rem₂ with
  | zero =>
    intro bPref hb q hqStep hqAns hqBuf adv
    dsimp only
    let need := Nat.ceil ((n : ℝ) * w) - phase2SeenI a bPref (by omega)
    let b : Fin n → Fin (t + 1) := fun j => bPref[j.val]'(by omega)
    have hbp_eq : bPref = List.ofFn b := by
      refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
      simp [b, List.getElem_ofFn]
    have hseen_eq : phase2SeenI a bPref (by omega) = (eneI n t a b).card := by
      classical
      simp only [phase2SeenI, eneI]
      refine Finset.card_bij (fun j _ => ⟨j.val, by omega⟩) (fun j hj => ?_)
        (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h)) (fun i hi => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨hj.1, by simpa [b] using hj.2⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨⟨i.val, by omega⟩, ?_, rfl⟩
        simpa [Finset.mem_filter, Finset.mem_univ, true_and, b] using hi
    have hbuf_valid_b : ∀ e ∈ q.buf.1, e.2 = b e.1 := fun e he => by
      obtain ⟨hi, heq⟩ := hqBuf e he
      simpa [b] using heq
    split_ifs with hhit hlt
    · have hp3 : phase3Inv a b [] q := by
        refine ⟨by simp [hqStep]; omega, hbuf_valid_b, fun h => by simp [hqAns] at h,
          fun _ => Or.inl ?_⟩
        rcases (phase2Hit_iff a q.buf.1).mp hhit with ⟨e, hebuf, hae, hbe⟩
        refine ⟨e, hebuf, ?_, Nat.zero_le _⟩
        simp only [eneI, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hae, by rw [← hbuf_valid_b e hebuf]; exact hbe⟩
      rw [hbp_eq]
      exact (eneStreamAlg_phase3_toReal (p := p) (hp := hp) a b q hp3 adv).le
    · have hzero :
          ((eneStreamAlg n t cap p hp).runFrom q adv).toOuterMeasure
            {u | ¬ eneStreamRel n t w (List.ofFn a ++ bPref ++ u.1) u.2} = 0 := by
        rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
        rintro ⟨u, y⟩
        by_cases hmem : (u, y) ∈ {u | ¬ eneStreamRel n t w (List.ofFn a ++ bPref ++ u.1) u.2}
        · exfalso
          simp only [Set.mem_ofPred_eq] at hmem
          apply hmem
          intro x hx hnw
          have hflat : List.ofFn a ++ (bPref ++ u) =
              List.ofFn (x 0) ++ (List.ofFn (x 1) ++ List.ofFn (x 2)) := by
            simpa [flatten3_split, List.append_assoc] using hx
          have hxa : a = x 0 := List.ofFn_injective (List.append_inj_left hflat (by simp))
          have hflat2 := List.append_inj_right hflat (by simp)
          rw [hbp_eq] at hflat2
          have hxb : b = x 1 := List.ofFn_injective (List.append_inj_left hflat2 (by simp))
          rw [← hxa, ← hxb] at hnw
          have hcard_lt : (eneI n t a b).card < Nat.ceil ((n : ℝ) * w) := by
            rw [← hseen_eq]
            omega
          have hcard_r : ((eneI n t a b).card : ℝ) < (n : ℝ) * w := by
            by_contra hge
            push Not at hge
            exact absurd (Nat.ceil_le.mpr hge) (not_le.mpr hcard_lt)
          linarith
        · rw [Set.indicator_of_notMem hmem]
      simp only [List.append_assoc] at hzero ⊢
      simp [hzero]
    · have hneed0 : need = 0 := by omega
      have hpow : (1 - (p : ℝ)) ^ need = 1 := by simp [hneed0]
      have hfo : 0 ≤ fOver (p : ℝ) 0 (cap - q.buf.1.length) :=
        fOver_nonneg p.2 hp 0 _
      have hle1 := toReal_toOuterMeasure_le_one ((eneStreamAlg n t cap p hp).runFrom q adv)
        {u | ¬ eneStreamRel n t w (List.ofFn a ++ bPref ++ u.1) u.2}
      linarith
  | succ m ih =>
    intro bPref hb q hqStep hqAns hqBuf adv
    cases adv with | cons pick next =>
    dsimp only
    let need := Nat.ceil ((n : ℝ) * w) - phase2SeenI a bPref (by omega)
    let k₀ : Fin n := ⟨bPref.length, by omega⟩
    have hn1 : ¬ q.step.val < n := by omega
    have hn2 : q.step.val < 2 * n := by omega
    have hk₀_eq : (⟨q.step.val - n, by omega⟩ : Fin n) = k₀ :=
      Fin.ext (by dsimp [k₀]; omega)
    refine runFrom_cons_split (eneStreamAlg n t cap p hp) q pick next _ fun x => ?_
    have heq_map (r : Bool) :
        (((eneStreamAlg n t cap p hp).runFrom (eneUpdate n t cap q x r)
            (next x r)).map fun p => (x :: p.1, p.2)).toOuterMeasure
          {u | ¬ eneStreamRel n t w (List.ofFn a ++ bPref ++ u.1) u.2} =
        ((eneStreamAlg n t cap p hp).runFrom (eneUpdate n t cap q x r)
            (next x r)).toOuterMeasure
          {u | ¬ eneStreamRel n t w (List.ofFn a ++ (bPref ++ [x]) ++ u.1) u.2} := by
      rw [PMF.toOuterMeasure_map_apply]
      congr 1
      ext ⟨u, y⟩
      simp [List.append_assoc]
    change (((eneStreamAlg n t cap p hp).rand.bind fun r =>
        ((eneStreamAlg n t cap p hp).runFrom (eneUpdate n t cap q x r) (next x r)).map
          fun p => (x :: p.1, p.2)).toOuterMeasure
      {u | ¬ eneStreamRel n t w (List.ofFn a ++ bPref ++ u.1) u.2}).toReal ≤ _
    rw [show (eneStreamAlg n t cap p hp).rand = bernoulliPMF p hp from rfl]
    rw [toReal_toOuterMeasure_bernoulli_bind p hp, heq_map true, heq_map false]
    have hseen_step :
        phase2SeenI a (bPref ++ [x]) (by simp; omega) =
          phase2SeenI a bPref (by omega) + if a k₀ ≠ 0 ∧ x ≠ 0 then 1 else 0 := by
      classical
      have hlen_le : (bPref ++ [x]).length ≤ n := by simp; omega
      let S := Finset.univ.filter fun j : Fin (bPref ++ [x]).length =>
        a ⟨j.val, j.isLt.trans_le hlen_le⟩ ≠ 0 ∧ (bPref ++ [x])[j.val] ≠ 0
      change S.card = _
      let T := Finset.univ.filter fun j : Fin bPref.length =>
        a ⟨j.val, by omega⟩ ≠ 0 ∧ bPref[j.val] ≠ 0
      have hpart : S.card = T.card + (if a k₀ ≠ 0 ∧ x ≠ 0 then 1 else 0) := by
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
        have hlast_mem : lastIdx ∈ S ↔ a k₀ ≠ 0 ∧ x ≠ 0 := by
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
      exact hpart
    have ih_r (r : Bool) (hstep_r : (eneUpdate n t cap q x r).step.val = n + (bPref ++ [x]).length)
        (hans_r : (eneUpdate n t cap q x r).hasAns = false)
        (hbuf_r : phase2BufValid (bPref ++ [x]) (eneUpdate n t cap q x r).buf.1) :=
      ih (bPref ++ [x]) (by simp; omega) (eneUpdate n t cap q x r)
        hstep_r hans_r hbuf_r (next x r)
    have hlt2 : n + bPref.length < 2 * n := by omega
    have hstepF : (eneUpdate n t cap q x false).step.val = n + (bPref ++ [x]).length := by
      simp [eneUpdate, hqStep, hlt2, add_assoc]
    have hansF : (eneUpdate n t cap q x false).hasAns = false := by
      simp [eneUpdate, hn1, hn2, hqAns]
    have hbufF : phase2BufValid (bPref ++ [x]) (eneUpdate n t cap q x false).buf.1 := by
      intro e he
      have he' : e ∈ q.buf.1 := by simpa [eneUpdate, hn1, hn2] using he
      obtain ⟨hi, heq⟩ := hqBuf e he'
      exact ⟨by simp; omega, by simpa [List.getElem_append_left hi] using heq⟩
    have hlenF : (eneUpdate n t cap q x false).buf.1.length = q.buf.1.length := by
      simp [eneUpdate, hn1, hn2]
    have hhitF : phase2Hit a (eneUpdate n t cap q x false).buf.1 = phase2Hit a q.buf.1 := by
      simp [eneUpdate, hn1, hn2]
    have hihF := ih_r false hstepF hansF hbufF
    rw [hlenF, hhitF] at hihF
    have hstepT : (eneUpdate n t cap q x true).step.val = n + (bPref ++ [x]).length := by
      by_cases hcap : q.buf.1.length < cap <;> simp [eneUpdate, hqStep, hlt2, hcap, add_assoc]
    have hansT : (eneUpdate n t cap q x true).hasAns = false := by
      by_cases hcap : q.buf.1.length < cap <;> simp [eneUpdate, hn1, hn2, hqAns, hcap]
    have hbufT : phase2BufValid (bPref ++ [x]) (eneUpdate n t cap q x true).buf.1 := by
      intro e he
      have hq_sub : q.step.val - n = bPref.length := by omega
      by_cases hcap : q.buf.1.length < cap
      · simp only [eneUpdate, hn1, hn2, ↓reduceDIte, true_and, hcap, List.mem_append,
          List.mem_singleton] at he
        rcases he with he | rfl
        · obtain ⟨hi, heq⟩ := hqBuf e he
          exact ⟨by simp; omega, by simpa [List.getElem_append_left hi] using heq⟩
        · exact ⟨by simp [hq_sub], by simp [hq_sub]⟩
      · have he' : e ∈ q.buf.1 := by simpa [eneUpdate, hn1, hn2, hcap] using he
        obtain ⟨hi, heq⟩ := hqBuf e he'
        exact ⟨by simp; omega, by simpa [List.getElem_append_left hi] using heq⟩
    have hihT := ih_r true hstepT hansT hbufT
    have hp0 : (0 : ℝ) ≤ p := p.2
    have h1p0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr hp
    split_ifs with hhit hlt
    · have hhitT : phase2Hit a (eneUpdate n t cap q x true).buf.1 = true := by
        rw [phase2Hit_iff]
        rcases (phase2Hit_iff a q.buf.1).mp hhit with ⟨e, he, ha, hbe⟩
        by_cases hcap : q.buf.1.length < cap
        · refine ⟨e, ?_, ha, hbe⟩
          simp [eneUpdate, hn1, hn2, hcap, he]
        · refine ⟨e, ?_, ha, hbe⟩
          simp [eneUpdate, hn1, hn2, hcap, he]
      simp only [hhitT, ↓reduceIte, hhit] at hihT hihF ⊢
      nlinarith
    · have hneed'_le : m < Nat.ceil ((n : ℝ) * w) -
      phase2SeenI a (bPref ++ [x]) (by simp; omega) := by
        rw [hseen_step]
        split_ifs <;> omega
      have hihF0 : (((eneStreamAlg n t cap p hp).runFrom (eneUpdate n t cap q x false)
          (next x false)).toOuterMeasure
          {u | ¬ eneStreamRel n t w (List.ofFn a ++ (bPref ++ [x]) ++ u.1) u.2}).toReal ≤ 0 := by
        simpa [hhit, hneed'_le] using hihF
      have hihT0 : (((eneStreamAlg n t cap p hp).runFrom (eneUpdate n t cap q x true)
          (next x true)).toOuterMeasure
          {u | ¬ eneStreamRel n t w (List.ofFn a ++ (bPref ++ [x]) ++ u.1) u.2}).toReal ≤ 0 := by
        by_cases hhitT : phase2Hit a (eneUpdate n t cap q x true).buf.1 = true
        · simpa [hhitT] using hihT
        · simpa [hhitT, hneed'_le] using hihT
      nlinarith
    · by_cases hcap : q.buf.1.length < cap
      · have hcap_eq : cap - q.buf.1.length = (cap - (q.buf.1.length + 1)) + 1 := by omega
        have hlenT : (eneUpdate n t cap q x true).buf.1.length = q.buf.1.length + 1 := by
          simp [eneUpdate, hn1, hn2, hcap]
        by_cases hneed0 : need = 0
        · have hpow : (1 - (p : ℝ)) ^ need = 1 := by simp [hneed0]
          have hfo_nn : 0 ≤ fOver (p : ℝ) (m + 1) (cap - q.buf.1.length) :=
            fOver_nonneg hp0 hp (m + 1) _
          have hltF := toReal_toOuterMeasure_le_one
            ((eneStreamAlg n t cap p hp).runFrom (eneUpdate n t cap q x false) (next x false))
            {u | ¬ eneStreamRel n t w (List.ofFn a ++ (bPref ++ [x]) ++ u.1) u.2}
          have hltT := toReal_toOuterMeasure_le_one
            ((eneStreamAlg n t cap p hp).runFrom (eneUpdate n t cap q x true) (next x true))
            {u | ¬ eneStreamRel n t w (List.ofFn a ++ (bPref ++ [x]) ++ u.1) u.2}
          nlinarith
        · have hneed_pos : 1 ≤ need := Nat.pos_of_ne_zero hneed0
          by_cases hax : a k₀ ≠ 0 ∧ x ≠ 0
          · have hhitT : phase2Hit a (eneUpdate n t cap q x true).buf.1 = true := by
              rw [phase2Hit_iff]
              refine ⟨(k₀, x), ?_, hax.1, hax.2⟩
              simp [eneUpdate, hn1, hn2, hcap, hk₀_eq]
            have hneed' : Nat.ceil ((n : ℝ) * w) - phase2SeenI a (bPref ++ [x]) (by simp; omega) =
                need - 1 := by
              have h1 : (if a k₀ ≠ 0 ∧ x ≠ 0 then 1 else 0) = 1 := by simp [hax]
              rw [hseen_step, h1]
              dsimp [need]
              omega
            have hltT : (((eneStreamAlg n t cap p hp).runFrom (eneUpdate n t cap q x true)
                (next x true)).toOuterMeasure
                {u | ¬ eneStreamRel n t w (List.ofFn a ++ (bPref ++ [x]) ++ u.1) u.2}).toReal ≤
                  0 := by
              simpa [hhitT] using hihT
            have hltF : (((eneStreamAlg n t cap p hp).runFrom (eneUpdate n t cap q x false)
                (next x false)).toOuterMeasure
                {u | ¬ eneStreamRel n t w (List.ofFn a ++ (bPref ++ [x]) ++ u.1) u.2}).toReal ≤
                  (1 - (p : ℝ)) ^ (need - 1) + fOver (p : ℝ) m (cap - q.buf.1.length) := by
              rw [hneed'] at hihF
              by_cases hmlt : m < need - 1
              · simp only [hhit, Bool.false_eq_true, ↓reduceIte, hmlt] at hihF
                have hpow_nn : 0 ≤ (1 - (p : ℝ)) ^ (need - 1) := pow_nonneg h1p0 _
                have hfo_nn : 0 ≤ fOver (p : ℝ) m (cap - q.buf.1.length) :=
                  fOver_nonneg hp0 hp m _
                linarith
              · simp only [hhit, Bool.false_eq_true, ↓reduceIte, hmlt] at hihF
                exact hihF
            have hfo_step : fOver (p : ℝ) (m + 1) (cap - q.buf.1.length) =
                (p : ℝ) * fOver (p : ℝ) m (cap - (q.buf.1.length + 1)) +
                  (1 - (p : ℝ)) * fOver (p : ℝ) m (cap - q.buf.1.length) := by
              rw [hcap_eq, fOver, ← hcap_eq]
            have hpow_succ : (1 - (p : ℝ)) ^ need = (1 - (p : ℝ)) * (1 - (p : ℝ)) ^ (need - 1) := by
              conv_lhs => rw [show need = (need - 1) + 1 by omega, pow_succ']
            have hfo_T_nn : 0 ≤ fOver (p : ℝ) m (cap - (q.buf.1.length + 1)) :=
              fOver_nonneg hp0 hp m _
            rw [hfo_step, hpow_succ]
            nlinarith [mul_nonneg hp0 hfo_T_nn]
          · have hneed' : Nat.ceil ((n : ℝ) * w) - phase2SeenI a (bPref ++ [x]) (by simp; omega) =
                need := by
              have h0 : (if a k₀ ≠ 0 ∧ x ≠ 0 then 1 else 0) = 0 := by simp [hax]
              rw [hseen_step, h0, add_zero]
            have hltF : (((eneStreamAlg n t cap p hp).runFrom (eneUpdate n t cap q x false)
                (next x false)).toOuterMeasure
                {u | ¬ eneStreamRel n t w (List.ofFn a ++ (bPref ++ [x]) ++ u.1) u.2}).toReal ≤
                  (1 - (p : ℝ)) ^ need + fOver (p : ℝ) m (cap - q.buf.1.length) := by
              rw [hneed'] at hihF
              by_cases hmlt : m < need
              · simp only [hhit, Bool.false_eq_true, ↓reduceIte, hmlt] at hihF
                have hpow_nn : 0 ≤ (1 - (p : ℝ)) ^ need := pow_nonneg h1p0 _
                have hfo_nn : 0 ≤ fOver (p : ℝ) m (cap - q.buf.1.length) :=
                  fOver_nonneg hp0 hp m _
                linarith
              · simp only [hhit, Bool.false_eq_true, ↓reduceIte, hmlt] at hihF
                exact hihF
            have hltT : (((eneStreamAlg n t cap p hp).runFrom (eneUpdate n t cap q x true)
                (next x true)).toOuterMeasure
                {u | ¬ eneStreamRel n t w (List.ofFn a ++ (bPref ++ [x]) ++ u.1) u.2}).toReal ≤
                  (1 - (p : ℝ)) ^ need + fOver (p : ℝ) m (cap - (q.buf.1.length + 1)) := by
              rw [hlenT, hneed'] at hihT
              by_cases hhitT : phase2Hit a (eneUpdate n t cap q x true).buf.1 = true
              · simp only [hhitT, ↓reduceIte] at hihT
                have hpow_nn : 0 ≤ (1 - (p : ℝ)) ^ need := pow_nonneg h1p0 _
                have hfo_nn : 0 ≤ fOver (p : ℝ) m (cap - (q.buf.1.length + 1)) :=
                  fOver_nonneg hp0 hp m _
                linarith
              · by_cases hmlt : m < need
                · simp only [hhitT, Bool.false_eq_true, ↓reduceIte, hmlt] at hihT
                  have hpow_nn : 0 ≤ (1 - (p : ℝ)) ^ need := pow_nonneg h1p0 _
                  have hfo_nn : 0 ≤ fOver (p : ℝ) m (cap - (q.buf.1.length + 1)) :=
                    fOver_nonneg hp0 hp m _
                  linarith
                · simp only [hhitT, Bool.false_eq_true, ↓reduceIte, hmlt] at hihT
                  exact hihT
            have hfo_step : fOver (p : ℝ) (m + 1) (cap - q.buf.1.length) =
                (p : ℝ) * fOver (p : ℝ) m (cap - (q.buf.1.length + 1)) +
                  (1 - (p : ℝ)) * fOver (p : ℝ) m (cap - q.buf.1.length) := by
              rw [hcap_eq, fOver, ← hcap_eq]
            rw [hfo_step]
            nlinarith
      · have hzero : cap - q.buf.1.length = 0 := by omega
        rw [hzero, fOver]
        have hpow_nn : 0 ≤ (1 - (p : ℝ)) ^ need := pow_nonneg h1p0 _
        have hltF := toReal_toOuterMeasure_le_one
          ((eneStreamAlg n t cap p hp).runFrom (eneUpdate n t cap q x false) (next x false))
          {u | ¬ eneStreamRel n t w (List.ofFn a ++ (bPref ++ [x]) ++ u.1) u.2}
        have hltT := toReal_toOuterMeasure_le_one
          ((eneStreamAlg n t cap p hp).runFrom (eneUpdate n t cap q x true) (next x true))
          {u | ¬ eneStreamRel n t w (List.ofFn a ++ (bPref ++ [x]) ++ u.1) u.2}
        nlinarith

private lemma eneStreamAlg_phase1 {n t cap : ℕ} {w : ℝ} {p : ℝ≥0} (hp : p ≤ 1) :
    ∀ (rem₁ : ℕ) (aPref : List (Fin (t + 1))), aPref.length + rem₁ = n →
      ∀ (q : EneState n t cap), q.step.val = aPref.length →
      q.buf.1 = [] → q.hasAns = false →
      ∀ {m : ℕ}, m = (n + n) + rem₁ →
      ∀ (adv : StreamingAdversary (Fin (t + 1)) Bool m),
      (((eneStreamAlg n t cap p hp).runFrom q adv).toOuterMeasure
        {u | ¬ eneStreamRel n t w (aPref ++ u.1) u.2}).toReal ≤
          (1 - (p : ℝ)) ^ Nat.ceil ((n : ℝ) * w) + fOver (p : ℝ) n cap := by
  intro rem₁
  induction rem₁ with
  | zero =>
    intro aPref ha q hqStep hqBuf hqAns m hm adv
    subst hm
    let a : Fin n → Fin (t + 1) := fun j => aPref[j.val]'(by omega)
    have ha_eq : aPref = List.ofFn a := by
      refine List.ext_getElem (by simp; omega) fun i _ _ => by simp [a, List.getElem_ofFn]
    have hqBufV : phase2BufValid ([] : List (Fin (t + 1))) q.buf.1 := by
      simp [phase2BufValid, hqBuf]
    have hph2 := eneStreamAlg_phase2 (w := w) hp a n [] (by simp) q (by simp [hqStep]; omega)
      hqAns hqBufV adv
    have hseen0 : phase2SeenI a ([] : List (Fin (t + 1))) (by simp) = 0 := by
      simp [phase2SeenI]
    simp only [hqBuf, phase2Hit, List.any_nil, Bool.false_eq_true, ↓reduceIte, hseen0,
      Nat.sub_zero, List.length_nil] at hph2
    rw [ha_eq]
    have hpow_nn : 0 ≤ (1 - (p : ℝ)) ^ Nat.ceil ((n : ℝ) * w) :=
      pow_nonneg (sub_nonneg.mpr (show (p : ℝ) ≤ 1 from hp)) _
    have hfo_nn : 0 ≤ fOver (p : ℝ) n cap := fOver_nonneg p.2 hp n cap
    simpa only [List.append_nil] using hph2.trans (by split_ifs <;> linarith)
  | succ rem' ih =>
    intro aPref ha q hqStep hqBuf hqAns m hm adv
    subst hm
    cases adv with | cons pick next =>
    refine runFrom_cons_toReal_le (eneStreamAlg n t cap p hp) q pick next _ fun a' r => ?_
    have hn1 : q.step.val < n := by omega
    have hupd : (eneStreamAlg n t cap p hp).update q a' r =
        ⟨⟨q.step.val + 1, by omega⟩, q.buf, q.hasAns, q.ans⟩ := by
      simp [eneStreamAlg, eneUpdate, hn1]
    rw [hupd]
    have hih := ih (aPref ++ [a']) (by simp; omega)
      ⟨⟨q.step.val + 1, by omega⟩, q.buf, q.hasAns, q.ans⟩
      (by simp [hqStep]) hqBuf hqAns rfl (next a' r)
    simpa only [Set.mem_ofPred_eq, List.append_assoc, List.singleton_append] using hih

private lemma clog_two_le_logb_add_one {m : ℕ} (hm : 1 ≤ m) :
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

private lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  exact h1

/-- **Lemma 16** (streaming): for `n, t ≥ 1` and `w ∈ (0, 1]`, `ENE_{n,t,w}` can be solved in
white-box streaming with probability at least `2/3` (in fact `≥ 1 - 4/27`) using
`O((log n * log(n * t)) / w)` bits of space. -/
theorem lemma_16_ene_streaming :
    ∃ C : ℝ, 0 < C ∧ ∀ {n t : ℕ} {w : ℝ}, 1 ≤ n → 1 ≤ t → 0 < w → w ≤ 1 →
      ∃ σ : Type, ∃ S : WhiteBoxStreaming σ (Fin (t + 1)) Bool Bool, ∃ b : ℕ,
        S.SpaceLE b ∧ S.Solves (3 * n) (2 / 3) (eneStreamRel n t w) ∧
        (b : ℝ) ≤ C * (Real.logb 2 ((n : ℝ) + 2) * Real.logb 2 ((n : ℝ) * (t + 1) + 2) / w) := by
  refine ⟨32, by norm_num, fun {n t w} hn ht hw0 hw1 => ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_r : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht_r : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_n2 : 1 ≤ Real.logb 2 ((n : ℝ) + 2) := by
    rw [Real.logb, one_le_div hlog2_pos]
    exact Real.log_le_log (by norm_num) (by linarith)
  have hlog_nt2 : 2 ≤ Real.logb 2 ((n : ℝ) * ((t : ℝ) + 1) + 2) := by
    rw [Real.logb, le_div_iff₀ hlog2_pos]
    have h4 : (4 : ℝ) ≤ (n : ℝ) * ((t : ℝ) + 1) + 2 := by nlinarith
    calc 2 * Real.log 2 = Real.log 4 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
          ring
      _ ≤ Real.log ((n : ℝ) * ((t : ℝ) + 1) + 2) := Real.log_le_log (by norm_num) h4
  have hlogn_pos : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
  let p_r : ℝ := min 1 (3 * Real.log ((n : ℝ) + 2) / ((n : ℝ) * w))
  have hp_r0 : 0 ≤ p_r := le_min zero_le_one (by positivity)
  have hp_r1 : p_r ≤ 1 := min_le_left _ _
  let p : ℝ≥0 := ⟨p_r, hp_r0⟩
  have hp : p ≤ 1 := hp_r1
  let cap : ℕ := Nat.ceil (12 * Real.log ((n : ℝ) + 2) / w)
  let b : ℕ := Nat.clog 2 ((3 * n + 1) * (cap + 1) * (n * (t + 1) + 1) ^ cap * 4)
  refine ⟨EneState n t cap, eneStreamAlg n t cap p hp, b, eneStreamAlg_space p hp, ?_, ?_⟩
  · intro adv
    have hfail := eneStreamAlg_phase1 (cap := cap) (w := w) hp n [] (by simp)
      (eneStreamAlg n t cap p hp).init rfl rfl rfl (by omega : 3 * n = (n + n) + n) adv
    simp only [List.nil_append] at hfail
    have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      ((eneStreamAlg n t cap p hp).runFrom (eneStreamAlg n t cap p hp).init adv)
      {u | eneStreamRel n t w u.1 u.2}
    have hcompl_eq :
        ({u | eneStreamRel n t w u.1 u.2} : Set (List (Fin (t + 1)) × Bool))ᶜ =
          {u | ¬ eneStreamRel n t w u.1 u.2} := rfl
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
        have hbase_nn : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr hp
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
          have h3 : (3 : ℝ) ≤ (n : ℝ) + 2 := by linarith
          have hpow9 : (9 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
          have hpow27 : (27 : ℝ) ≤ ((n : ℝ) + 2) ^ 3 := by nlinarith
          rw [show -(3 * Real.log ((n : ℝ) + 2)) = Real.log (((n : ℝ) + 2) ^ (-3 : ℤ)) by
            rw [Real.log_zpow]; ring, Real.exp_log (by positivity), zpow_neg,
            show ((n : ℝ) + 2) ^ (3 : ℤ) = ((n : ℝ) + 2) ^ 3 by norm_cast, ← one_div]
          exact one_div_le_one_div_of_le (by norm_num) hpow27
        exact hpow_le.trans ((Real.exp_le_exp.mpr hexp_le).trans h27)
    have hover : fOver (p : ℝ) n cap ≤ 1 / 9 := by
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
      have hch := fOver_chernoff_le p.2 hp hμ hcap
      have h9 : Real.exp (- (μ / 3)) ≤ 1 / 9 := by
        have h3 : (3 : ℝ) ≤ (n : ℝ) + 2 := by linarith
        have hpow9 : (9 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith [hn_r]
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
  · have hN_pos : 1 ≤ (3 * n + 1) * (cap + 1) * (n * (t + 1) + 1) ^ cap * 4 := by
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
        (pow_pos (by omega) _)) (by omega)
    have hclog := clog_two_le_logb_add_one hN_pos
    have hcap_le : (cap : ℝ) ≤ 13 * Real.logb 2 ((n : ℝ) + 2) / w := by
      have h1 : (cap : ℝ) ≤ 12 * Real.log ((n : ℝ) + 2) / w + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hlog_le_b : Real.log ((n : ℝ) + 2) ≤ Real.logb 2 ((n : ℝ) + 2) := by
        rw [Real.logb]
        exact le_div_self hlogn_pos.le hlog2_pos log_two_lt_one.le
      have h1_le : 1 ≤ Real.logb 2 ((n : ℝ) + 2) / w :=
        (one_le_div hw0).mpr (hw1.trans hlog_n2)
      have h12 : 12 * Real.log ((n : ℝ) + 2) / w ≤ 12 * Real.logb 2 ((n : ℝ) + 2) / w :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog_le_b (by norm_num : (0 : ℝ) ≤ 12)) hw0.le
      calc (cap : ℝ) ≤ 12 * Real.logb 2 ((n : ℝ) + 2) / w + 1 := by linarith
        _ ≤ 12 * Real.logb 2 ((n : ℝ) + 2) / w + Real.logb 2 ((n : ℝ) + 2) / w := by linarith
        _ = 13 * Real.logb 2 ((n : ℝ) + 2) / w := by ring
    have hprod_pos : (0 : ℝ) < (3 * (n : ℝ) + 1) * ((cap : ℝ) + 1) *
        ((n : ℝ) * ((t : ℝ) + 1) + 1) ^ cap * 4 := by positivity
    have hlogb_N :
        Real.logb 2 (((3 * n + 1) * (cap + 1) * (n * (t + 1) + 1) ^ cap * 4 : ℕ) : ℝ) =
          Real.logb 2 (3 * (n : ℝ) + 1) + Real.logb 2 ((cap : ℝ) + 1) +
            (cap : ℝ) * Real.logb 2 ((n : ℝ) * ((t : ℝ) + 1) + 1) + 2 := by
      push_cast
      rw [Real.logb, Real.logb, Real.logb, Real.logb]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have hlog4 : Real.log 4 / Real.log 2 = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        push_cast
        rw [mul_div_cancel_right₀ _ hlog2_pos.ne']
      calc (Real.log (3 * ↑n + 1) + Real.log (↑cap + 1) + ↑cap * Real.log (↑n * (↑t + 1) + 1) +
            Real.log 4) / Real.log 2
          = Real.log (3 * ↑n + 1) / Real.log 2 + Real.log (↑cap + 1) / Real.log 2 +
              ↑cap * (Real.log (↑n * (↑t + 1) + 1) / Real.log 2) + Real.log 4 / Real.log 2 := by
            ring
        _ = _ := by rw [hlog4]
    have h3n1 : Real.logb 2 (3 * (n : ℝ) + 1) ≤ Real.logb 2 ((n : ℝ) + 2) + 2 := by
      have h4n : 3 * (n : ℝ) + 1 ≤ 4 * ((n : ℝ) + 2) := by linarith
      rw [Real.logb, Real.logb]
      have hlog_mul : Real.log (3 * (n : ℝ) + 1) ≤ Real.log (4 * ((n : ℝ) + 2)) :=
        Real.log_le_log (by positivity) h4n
      rw [Real.log_mul (by norm_num) (by positivity)] at hlog_mul
      have hlog4 : Real.log 4 / Real.log 2 = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        push_cast
        rw [mul_div_cancel_right₀ _ hlog2_pos.ne']
      calc Real.log (3 * ↑n + 1) / Real.log 2
          ≤ (Real.log 4 + Real.log (↑n + 2)) / Real.log 2 :=
            div_le_div_of_nonneg_right hlog_mul hlog2_pos.le
        _ = Real.log (↑n + 2) / Real.log 2 + Real.log 4 / Real.log 2 := by ring
        _ = Real.log (↑n + 2) / Real.log 2 + 2 := by rw [hlog4]
    have hcap_log : Real.logb 2 ((cap : ℝ) + 1) ≤ (cap : ℝ) := by
      have hpow : cap + 1 ≤ 2 ^ cap := by
        have := Nat.lt_pow_self (a := 2) (n := cap) (by norm_num)
        omega
      have hpow_r : ((cap : ℝ) + 1) ≤ (2 : ℝ) ^ (cap : ℝ) := by
        rw [show (2 : ℝ) ^ (cap : ℝ) = ((2 ^ cap : ℕ) : ℝ) by norm_cast]
        exact_mod_cast hpow
      exact (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)).mpr hpow_r
    have hnt_log :
        Real.logb 2 ((n : ℝ) * ((t : ℝ) + 1) + 1) ≤ Real.logb 2 ((n : ℝ) * ((t : ℝ) + 1) + 2) := by
      rw [Real.logb, Real.logb]
      exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by linarith)) hlog2_pos.le
    let W := Real.logb 2 ((n : ℝ) + 2) * Real.logb 2 ((n : ℝ) * ((t : ℝ) + 1) + 2) / w
    have hW1 : 1 ≤ W := by
      dsimp only [W]
      rw [le_div_iff₀ hw0]
      nlinarith
    have h3n_W : Real.logb 2 ((n : ℝ) + 2) ≤ W := by
      dsimp only [W]
      rw [le_div_iff₀ hw0]
      nlinarith
    have hcap_W : (cap : ℝ) ≤ 13 * W := by
      have hmult : 13 * Real.logb 2 ((n : ℝ) + 2) / w ≤ 13 * W := by
        calc 13 * Real.logb 2 ((n : ℝ) + 2) / w
            ≤ 13 * (Real.logb 2 ((n : ℝ) + 2) *
                Real.logb 2 ((n : ℝ) * ((t : ℝ) + 1) + 2)) / w :=
              div_le_div_of_nonneg_right (by nlinarith) hw0.le
          _ = 13 * W := by dsimp [W]; ring
      exact hcap_le.trans hmult
    have hcap_nt_W : (cap : ℝ) * Real.logb 2 ((n : ℝ) * ((t : ℝ) + 1) + 1) ≤ 13 * W := by
      calc (cap : ℝ) * Real.logb 2 ((n : ℝ) * ((t : ℝ) + 1) + 1)
          ≤ (cap : ℝ) * Real.logb 2 ((n : ℝ) * ((t : ℝ) + 1) + 2) :=
            mul_le_mul_of_nonneg_left hnt_log (Nat.cast_nonneg _)
        _ ≤ (13 * Real.logb 2 ((n : ℝ) + 2) / w) * Real.logb 2 ((n : ℝ) * ((t : ℝ) + 1) + 2) :=
            mul_le_mul_of_nonneg_right hcap_le (by linarith)
        _ = 13 * W := by dsimp [W]; ring
    have hb_eq : (b : ℝ) ≤ 32 * W := by linarith
    simpa [W] using hb_eq

/-- **Lemma 16** (3-party white-box communication): for `n, t ≥ 1` and `w ∈ (0, 1]`, `ENE_{n,t,w}`
has a 3-party white-box communication protocol with probability at least `2/3` and communication at
most `O((log n * log(n * t)) / w)`. -/
theorem lemma_16_ene_comm :
    ∃ C : ℝ, 0 < C ∧ ∀ {n t : ℕ} {w : ℝ}, 1 ≤ n → 1 ≤ t → 0 < w → w ≤ 1 →
      ∃ π : WhiteBoxProtocol.{0, 0, 0, 0} 2 (fun _ : Fin 3 => Fin n → Fin (t + 1)) Bool,
        ∃ b : ℕ, π.CommLE b ∧ π.Solves (2 / 3) (eneRel n t w) ∧
          (b : ℝ) ≤ C * (Real.logb 2 ((n : ℝ) + 2) * Real.logb 2 ((n : ℝ) * (t + 1) + 2) / w) := by
  obtain ⟨C, hC, hS⟩ := lemma_16_ene_streaming
  refine ⟨C, hC, fun {n t w} hn ht hw0 hw1 => ?_⟩
  obtain ⟨σ, S, b, hSpace, hSol, hb⟩ := hS hn ht hw0 hw1
  have hlen : ∀ (j : Fin 3) (s : Fin n → Fin (t + 1)), (List.ofFn s).length = n :=
    fun _ _ => List.length_ofFn
  have hsum : ∑ _i : Fin 3, n = 3 * n := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hSol' : S.Solves (∑ _i : Fin 3, n) (2 / 3) (eneStreamRel n t w) := by
    simpa [hsum] using hSol
  obtain ⟨π, hComm, hπ⟩ := observation_7_streaming_to_communication (rel := eneRel n t w)
    S hSpace 2 (fun _ => n) (fun _ => List.ofFn) hlen id (fun x y hy => hy x rfl) hSol'
  exact ⟨π, b, hComm, hπ, hb⟩

end StreamingAlgorithms

end Papers.lipics_icalp_2026_87
