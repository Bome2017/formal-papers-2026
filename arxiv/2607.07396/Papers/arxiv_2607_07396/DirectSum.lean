module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pachara Sawettamalya, Huacheng Yu,
   "Gap-Majority Lemmas in Communication Complexity", arXiv:2607.07396,
   https://arxiv.org/abs/2607.07396. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07396.ProtocolCombinators
public import Papers.arxiv_2607_07396.VarianceBound
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Direct-Sum for Observer's Variance and Information, and the Gap-Majority Lemma

Formalizes Section 4 (`4-variance.tex`), Lemma 3.3 (`lem:main_lemma`,
`3x1_GapMAJ_pf_sketch.tex:35-45`), Theorem 1.1 (`thm:gap_majority`,
`1x1-main_results.tex:16-19`), and Corollary 1.3 (`cor:good_approx`,
`1x2-implications.tex:14-16`) of *Gap-Majority Lemmas in Communication Complexity*
(`arXiv:2607.07396`).

## Main definitions

* `Papers.arxiv_2607_07396.splitCombine`, `projLeft`, `projRight`: coordinate splitting helpers
  for arbitrary index partitions `e : Fin n ≃ Fin n₀ ⊕ Fin n₁`.
* `Papers.arxiv_2607_07396.CommProtocol.appendOut`: append Bob's output as a final observer-
  visible message round.
* `Papers.arxiv_2607_07396.CommProtocol.decompLeft`, `decompRight`: Section 4 protocol
  decomposition subprotocols `π₀` and `π₁` parameterized by a discrete final-round message.

## Main results

* `Papers.arxiv_2607_07396.infoCost_decompLeft_add_decompRight_le`: Claim 4.1 (`clm:IC_decomp`).
* `Papers.arxiv_2607_07396.obsVar_decompLeft_exact`, `obsVar_decompRight_exact`: Claim 4.2
  (`clm:var_pi0_pi1`).
* `Papers.arxiv_2607_07396.obsVar_decomp_exact_le`: Claim 4.3 (`clm:var_decomp`).
* `Papers.arxiv_2607_07396.one_step_decomp`: One-step decomposition lemma
  (`4-variance.tex:172-176`).
* `Papers.arxiv_2607_07396.direct_sum_obsVar_bounded`, `direct_sum_obsVar`: Lemma 3.3
  (`lem:main_lemma`) for arbitrary `n ≥ 1` via binary splitting.
* `Papers.arxiv_2607_07396.gap_majority_lemma`: Theorem 1.1 (`thm:gap_majority`).
* `Papers.arxiv_2607_07396.good_approx_lemma`: Corollary 1.3 (`cor:good_approx`).
-/

public section

namespace Papers.arxiv_2607_07396

open Finset Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

section SplitHelpers

variable {X Y α : Type}

/-- Combine left and right coordinate blocks along an equivalence `e : Fin n ≃ Fin n₀ ⊕ Fin n₁`. -/
@[expose] def splitCombine {n n₀ n₁ : ℕ} (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (v₀ : Fin n₀ → α) (v₁ : Fin n₁ → α) : Fin n → α :=
  fun k ↦ match e k with
  | .inl i => v₀ i
  | .inr j => v₁ j

/-- Project a length-`n` tuple onto the left block of `e : Fin n ≃ Fin n₀ ⊕ Fin n₁`. -/
@[expose] def projLeft {n n₀ n₁ : ℕ} (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (v : Fin n → α) : Fin n₀ → α :=
  fun i ↦ v (e.symm (.inl i))

/-- Project a length-`n` tuple onto the right block of `e : Fin n ≃ Fin n₀ ⊕ Fin n₁`. -/
@[expose] def projRight {n n₀ n₁ : ℕ} (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (v : Fin n → α) : Fin n₁ → α :=
  fun j ↦ v (e.symm (.inr j))

/-- Left projection cancels `splitCombine`. -/
theorem projLeft_splitCombine {n n₀ n₁ : ℕ} (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (v₀ : Fin n₀ → α) (v₁ : Fin n₁ → α) : projLeft e (splitCombine e v₀ v₁) = v₀ :=
  funext fun i ↦ by simp [projLeft, splitCombine]

/-- Right projection cancels `splitCombine`. -/
theorem projRight_splitCombine {n n₀ n₁ : ℕ} (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (v₀ : Fin n₀ → α) (v₁ : Fin n₁ → α) : projRight e (splitCombine e v₀ v₁) = v₁ :=
  funext fun j ↦ by simp [projRight, splitCombine]

/-- Canonical equivalence `(Fin n → α) ≃ (Fin n₀ → α) × (Fin n₁ → α)` induced by `e`. -/
@[expose] def splitEquiv {n n₀ n₁ : ℕ} (e : Fin n ≃ Fin n₀ ⊕ Fin n₁) :
    (Fin n → α) ≃ (Fin n₀ → α) × (Fin n₁ → α) where
  toFun v := (projLeft e v, projRight e v)
  invFun p := splitCombine e p.1 p.2
  left_inv v := funext fun k ↦ by
    dsimp only [splitCombine, projLeft, projRight]
    cases hk : e k <;> simp [← hk]
  right_inv p := Prod.ext (funext fun i ↦ by simp [splitCombine, projLeft])
    (funext fun j ↦ by simp [splitCombine, projRight])

/-- `prodPMF μ n` factors along any split `e : Fin n ≃ Fin n₀ ⊕ Fin n₁`. -/
theorem prodPMF_split [Finite X] [Finite Y] {n n₀ n₁ : ℕ}
    (e : Fin n ≃ Fin n₀ ⊕ Fin n₁) (μ : PMF (X × Y))
    (x₀ : Fin n₀ → X) (x₁ : Fin n₁ → X) (y₀ : Fin n₀ → Y) (y₁ : Fin n₁ → Y) :
    prodPMF μ n (splitCombine e x₀ x₁, splitCombine e y₀ y₁) =
      prodPMF μ n₀ (x₀, y₀) * prodPMF μ n₁ (x₁, y₁) := by
  rw [prodPMF_apply, prodPMF_apply, prodPMF_apply]
  rw [← Fintype.prod_equiv e.symm
    (fun ab ↦ μ (splitCombine e x₀ x₁ (e.symm ab), splitCombine e y₀ y₁ (e.symm ab)))
    (fun k ↦ μ (splitCombine e x₀ x₁ k, splitCombine e y₀ y₁ k)) (fun ab ↦ by simp)]
  rw [Fintype.prod_sum_type]
  congr 1 <;> refine Finset.prod_congr rfl fun _ _ ↦ by simp [splitCombine]

/-- Real-valued coordinate sum `∑ i : Fin n, g (x i) (y i)`. -/
@[expose] def sumFoldReal {n : ℕ} (g : X → Y → ℝ) (x : Fin n → X) (y : Fin n → Y) : ℝ :=
  ∑ i : Fin n, g (x i) (y i)

/-- Single-coordinate specialization of `sumFoldReal`. -/
theorem sumFoldReal_fin_one (g : X → Y → ℝ) (x : Fin 1 → X) (y : Fin 1 → Y) :
    sumFoldReal g x y = g (x 0) (y 0) := by
  simp [sumFoldReal]

/-- `sumFoldReal g` decomposes additively along any split `e : Fin n ≃ Fin n₀ ⊕ Fin n₁`. -/
theorem sumFoldReal_split {n n₀ n₁ : ℕ} (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (g : X → Y → ℝ) (x : Fin n → X) (y : Fin n → Y) :
    sumFoldReal g x y =
      sumFoldReal g (projLeft e x) (projLeft e y) +
        sumFoldReal g (projRight e x) (projRight e y) := by
  rw [sumFoldReal, sumFoldReal, sumFoldReal]
  rw [← Fintype.sum_equiv e.symm
    (fun ab ↦ g (x (e.symm ab)) (y (e.symm ab)))
    (fun k ↦ g (x k) (y k)) (fun ab ↦ by simp)]
  exact Fintype.sum_sum_type _

/-- `|sumFoldReal g x y| ≤ n * d` whenever `|g x y| ≤ d`. -/
theorem abs_sumFoldReal_le {n : ℕ} {d : ℝ} (g : X → Y → ℝ) (hg : ∀ x y, |g x y| ≤ d)
    (x : Fin n → X) (y : Fin n → Y) :
    |sumFoldReal g x y| ≤ (n : ℝ) * d := by
  calc |sumFoldReal g x y|
      ≤ ∑ i : Fin n, |g (x i) (y i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, d := Finset.sum_le_sum fun i _ ↦ hg (x i) (y i)
    _ = (n : ℝ) * d := by simp

/-- Canonical split equivalence `Fin n ≃ Fin n₀ ⊕ Fin n₁` when `n₀ + n₁ = n`. -/
@[expose] def finSplitEquiv {n n₀ n₁ : ℕ} (h : n₀ + n₁ = n) :
    Fin n ≃ Fin n₀ ⊕ Fin n₁ :=
  (finCongr h.symm).trans finSumFinEquiv.symm

end SplitHelpers

/-! ### Appending a Final Round (`appendOut`) and Section 4 Decompositions -/

namespace CommProtocol

variable {X Y A : Type}

/-- Message type for a protocol extended by one extra round with alphabet `γ`. -/
@[expose] def extMsg (π : CommProtocol X Y A) (γ : Type) (t : Fin (π.rounds + 1)) : Type :=
  if h : t.val < π.rounds then π.Msg ⟨t.val, h⟩ else γ

instance instFintypeExtMsg (π : CommProtocol X Y A) (γ : Type) [Fintype γ]
    (t : Fin (π.rounds + 1)) : Fintype (π.extMsg γ t) := by
  unfold extMsg
  split_ifs <;> infer_instance

/-- Extract a prefix message at round `s : Fin π.rounds` from an extended partial transcript. -/
@[expose] def extrExtPrev (π : CommProtocol X Y A) (γ : Type) (t : Fin (π.rounds + 1))
    (prev : ∀ u : Fin (π.rounds + 1), u < t → π.extMsg γ u)
    (s : Fin π.rounds) (hs : (⟨s.val, Nat.lt_succ_of_lt s.isLt⟩ : Fin (π.rounds + 1)) < t) :
    π.Msg s :=
  cast (by simp [extMsg, s.isLt]) (prev ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩ hs)

/-- Pack a `π.Transcript` and a final-round message `z : γ` into an extended transcript. -/
@[expose] def packExtTranscript (π : CommProtocol X Y A) (γ : Type)
    (m : π.Transcript) (z : γ) (t : Fin (π.rounds + 1)) : π.extMsg γ t :=
  if h : t.val < π.rounds then
    cast (by simp [extMsg, h]) (m ⟨t.val, h⟩)
  else
    cast (by simp [extMsg, h]) z

/-- Unpack an extended transcript into `(m, z) : π.Transcript × γ`. -/
@[expose] def unpackExtTranscript (π : CommProtocol X Y A) (γ : Type)
    (m : ∀ t : Fin (π.rounds + 1), π.extMsg γ t) : π.Transcript × γ :=
  (fun s ↦ cast (by simp [extMsg, s.isLt]) (m ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩),
    cast (by simp [extMsg]) (m ⟨π.rounds, Nat.lt_succ_self _⟩))

/-- `packExtTranscript` uniquely determines both `m` and `z`. -/
theorem packExtTranscript_inj (π : CommProtocol X Y A) (γ : Type)
    {m₁ m₂ : π.Transcript} {z₁ z₂ : γ}
    (h : π.packExtTranscript γ m₁ z₁ = π.packExtTranscript γ m₂ z₂) :
    m₁ = m₂ ∧ z₁ = z₂ := by
  constructor
  · funext s
    have hs := congrFun h ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩
    have h1 : cast (by simp [extMsg, s.isLt]) (π.packExtTranscript γ m₁ z₁
        ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩) = m₁ s := by
      simp only [packExtTranscript, s.isLt, ↓reduceDIte]
      exact (cast_cast _ _ _).trans (cast_eq _ _)
    have h2 : cast (by simp [extMsg, s.isLt]) (π.packExtTranscript γ m₂ z₂
        ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩) = m₂ s := by
      simp only [packExtTranscript, s.isLt, ↓reduceDIte]
      exact (cast_cast _ _ _).trans (cast_eq _ _)
    exact h1.symm.trans ((congrArg (cast _) hs).trans h2)
  · have hz := congrFun h ⟨π.rounds, Nat.lt_succ_self _⟩
    have h1 : cast (by simp [extMsg]) (π.packExtTranscript γ m₁ z₁
        ⟨π.rounds, Nat.lt_succ_self _⟩) = z₁ := by
      simp only [packExtTranscript, lt_irrefl, ↓reduceDIte]
      exact (cast_cast _ _ _).trans (cast_eq _ _)
    have h2 : cast (by simp [extMsg]) (π.packExtTranscript γ m₂ z₂
        ⟨π.rounds, Nat.lt_succ_self _⟩) = z₂ := by
      simp only [packExtTranscript, lt_irrefl, ↓reduceDIte]
      exact (cast_cast _ _ _).trans (cast_eq _ _)
    exact h1.symm.trans ((congrArg (cast _) hz).trans h2)

/-- `packExtTranscript` as an injective map on `π.Transcript × γ`. -/
theorem packExtTranscript_injective (π : CommProtocol X Y A) (γ : Type) :
    Function.Injective (fun p : π.Transcript × γ ↦ π.packExtTranscript γ p.1 p.2) := by
  rintro ⟨m₁, z₁⟩ ⟨m₂, z₂⟩ h
  obtain ⟨rfl, rfl⟩ := π.packExtTranscript_inj γ h
  rfl

/-- `extrExtPrev` on `packExtTranscript m z` recovers `m`. -/
theorem extrExtPrev_packExtTranscript (π : CommProtocol X Y A) (γ : Type)
    (m : π.Transcript) (z : γ) (t : Fin (π.rounds + 1)) (s : Fin π.rounds)
    (hs : (⟨s.val, Nat.lt_succ_of_lt s.isLt⟩ : Fin (π.rounds + 1)) < t) :
    π.extrExtPrev γ t (fun u _ ↦ π.packExtTranscript γ m z u) s hs = m s := by
  simp only [extrExtPrev, packExtTranscript, s.isLt, ↓reduceDIte]
  exact (cast_cast _ _ _).trans (cast_eq _ _)

/-- Append one final round in which Bob announces `π.out m y pub rb : A`, making the output
observer-visible (`IsObsOutput`) with `obsVar = obsVarRound` and at most `2 log₂ |A|` IC cost. -/
@[expose] noncomputable def appendOut [Fintype A] [Nonempty A] (π : CommProtocol X Y A) :
    CommProtocol X Y A where
  rounds := π.rounds + 1
  Msg := π.extMsg A
  Pub := π.Pub
  PrivA := π.PrivA
  PrivB := π.PrivB
  pubDist := π.pubDist
  privADist := π.privADist
  privBDist := π.privBDist
  speaker t pub prev :=
    if h : t.val < π.rounds then
      π.speaker ⟨t.val, h⟩ pub (fun s hs ↦ π.extrExtPrev A t prev s hs)
    else false
  sendA t prev x pub ra :=
    if h : t.val < π.rounds then
      cast (by simp [extMsg, h])
        (π.sendA ⟨t.val, h⟩ (fun s hs ↦ π.extrExtPrev A t prev s hs) x pub ra)
    else
      cast (by simp [extMsg, h]) (Classical.arbitrary A)
  sendB t prev y pub rb :=
    if h : t.val < π.rounds then
      cast (by simp [extMsg, h])
        (π.sendB ⟨t.val, h⟩ (fun s hs ↦ π.extrExtPrev A t prev s hs) y pub rb)
    else
      cast (by simp [extMsg, h])
        (π.out (fun s ↦ π.extrExtPrev A t prev s (by change s.val < t.val; omega)) y pub rb)
  out m _ _ _ := (π.unpackExtTranscript A m).2

/-- Transcript of `appendOut` is `packExtTranscript` of `(π.transcriptOf ω, π.outOf ω)`. -/
theorem transcriptOf_appendOut [Fintype A] [Nonempty A] (π : CommProtocol X Y A)
    (ω : π.Outcome) :
    (π.appendOut).transcriptOf ω = π.packExtTranscript A (π.transcriptOf ω) (π.outOf ω) := by
  have h := (π.transcript_eq_iff ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2
    (π.transcriptOf ω)).mp rfl
  refine ((π.appendOut).transcript_eq_iff ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2 _).mpr
    ⟨fun t hsp ↦ ?_, fun t hsp ↦ ?_⟩
  · dsimp only [appendOut] at hsp ⊢
    by_cases hlt : t.val < π.rounds
    · rw [dite_eq_left hlt] at hsp ⊢
      have hsp' : π.speaker ⟨t.val, hlt⟩ ω.2.2.1 (fun s _ ↦ π.transcriptOf ω s) = true := by
        convert hsp using 2
        funext s hs
        exact (π.extrExtPrev_packExtTranscript A (π.transcriptOf ω) (π.outOf ω) t s hs).symm
      simp only [packExtTranscript, hlt, ↓reduceDIte]
      congr 1
      rw [← h.1 ⟨t.val, hlt⟩ hsp']
      congr 1
      funext s hs
      exact π.extrExtPrev_packExtTranscript A (π.transcriptOf ω) (π.outOf ω) t s hs
    · rw [dite_eq_right hlt] at hsp
      exact Bool.noConfusion hsp
  · dsimp only [appendOut] at hsp ⊢
    by_cases hlt : t.val < π.rounds
    · rw [dite_eq_left hlt] at hsp ⊢
      have hsp' : π.speaker ⟨t.val, hlt⟩ ω.2.2.1 (fun s _ ↦ π.transcriptOf ω s) = false := by
        convert hsp using 2
        funext s hs
        exact (π.extrExtPrev_packExtTranscript A (π.transcriptOf ω) (π.outOf ω) t s hs).symm
      simp only [packExtTranscript, hlt, ↓reduceDIte]
      congr 1
      rw [← h.2 ⟨t.val, hlt⟩ hsp']
      congr 1
      funext s hs
      exact π.extrExtPrev_packExtTranscript A (π.transcriptOf ω) (π.outOf ω) t s hs
    · rw [dite_eq_right hlt]
      simp only [packExtTranscript, hlt, ↓reduceDIte]
      congr 1
      change π.out (fun s ↦ π.extrExtPrev A t _ s _) ω.2.1 ω.2.2.1 ω.2.2.2.2 =
        π.out (π.transcriptOf ω) ω.2.1 ω.2.2.1 ω.2.2.2.2
      congr 1
      funext s
      exact π.extrExtPrev_packExtTranscript A (π.transcriptOf ω) (π.outOf ω) t s _

/-- `obsVar` of `appendOut` equals `obsVarRound` of `π`. -/
theorem obsVar_appendOut [Fintype X] [Fintype Y] [Fintype A] [Nonempty A]
    (π : CommProtocol X Y A) (μ : PMF (X × Y)) (g : X → Y → ℝ) :
    (π.appendOut).obsVar μ g = π.obsVarRound μ g := by
  let e : π.Transcript × π.Pub × A → (π.appendOut).Transcript × π.Pub :=
    fun t ↦ (π.packExtTranscript A t.1 t.2.2, t.2.1)
  have he : Function.Injective e := by
    rintro ⟨m₁, p₁, a₁⟩ ⟨m₂, p₂, a₂⟩ h
    obtain ⟨rfl, rfl⟩ := π.packExtTranscript_inj A (congrArg Prod.fst h)
    have hp : p₁ = p₂ := congrArg Prod.snd h
    subst hp; rfl
  rw [obsVar_eq_condVarMap, obsVarRound_eq_condVarMap]
  exact (condVarMap_congr_obs (π.fullLaw μ)
    (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, π.outOf ω))
    (fun ω ↦ ((π.appendOut).transcriptOf ω, ω.2.2.1))
    e he (fun ω _ ↦ Prod.ext (π.transcriptOf_appendOut ω) rfl) _).symm

/-- `infoCost` of `appendOut` increases by at most `2 log₂ |A|`. -/
theorem infoCost_appendOut_le [Finite X] [Finite Y] [Fintype A] [Nonempty A]
    (π : CommProtocol X Y A) (μ : PMF (X × Y)) :
    (π.appendOut).infoCost μ ≤ π.infoCost μ + 2 * Real.logb 2 (Fintype.card A) := by
  let tr' : π.Outcome → (π.appendOut).Transcript := fun ω ↦ (π.appendOut).transcriptOf ω
  have hA : condMutualInfo ((π.fullLaw μ).map fun ω ↦ ((ω.2.1, ω.2.2.1), ω.1, tr' ω)) ≤
      condMutualInfo ((π.fullLaw μ).map fun ω ↦ ((ω.2.1, ω.2.2.1), ω.1, π.transcriptOf ω)) +
        Real.logb 2 (Fintype.card A) := by
    rw [condMutualInfo_map_congr (π.fullLaw μ) (fun ω ↦ (ω.2.1, ω.2.2.1)) (fun ω ↦ ω.1)
      (π.packExtTranscript_injective A) (T := fun ω ↦ (π.transcriptOf ω, π.outOf ω))
      (T' := tr') (fun ω _ ↦ π.transcriptOf_appendOut ω), condMutualInfo_map_pair_right]
    linarith [condMutualInfo_map_le_logb_card (π.fullLaw μ)
      (fun ω ↦ ((ω.2.1, ω.2.2.1), π.transcriptOf ω)) (fun ω ↦ ω.1) π.outOf]
  have hB : condMutualInfo ((π.fullLaw μ).map fun ω ↦ ((ω.1, ω.2.2.1), ω.2.1, tr' ω)) ≤
      condMutualInfo ((π.fullLaw μ).map fun ω ↦ ((ω.1, ω.2.2.1), ω.2.1, π.transcriptOf ω)) +
        Real.logb 2 (Fintype.card A) := by
    rw [condMutualInfo_map_congr (π.fullLaw μ) (fun ω ↦ (ω.1, ω.2.2.1)) (fun ω ↦ ω.2.1)
      (π.packExtTranscript_injective A) (T := fun ω ↦ (π.transcriptOf ω, π.outOf ω))
      (T' := tr') (fun ω _ ↦ π.transcriptOf_appendOut ω), condMutualInfo_map_pair_right]
    linarith [condMutualInfo_map_le_logb_card (π.fullLaw μ)
      (fun ω ↦ ((ω.1, ω.2.2.1), π.transcriptOf ω)) (fun ω ↦ ω.2.1) π.outOf]
  change condMutualInfo ((π.fullLaw μ).map fun ω ↦ ((ω.2.1, ω.2.2.1), ω.1, tr' ω)) +
      condMutualInfo ((π.fullLaw μ).map fun ω ↦ ((ω.1, ω.2.2.1), ω.2.1, tr' ω)) ≤
    condMutualInfo ((π.fullLaw μ).map fun ω ↦ ((ω.2.1, ω.2.2.1), ω.1, π.transcriptOf ω)) +
      condMutualInfo ((π.fullLaw μ).map fun ω ↦ ((ω.1, ω.2.2.1), ω.2.1, π.transcriptOf ω)) +
      2 * Real.logb 2 (Fintype.card A)
  linarith

/-- Left subprotocol `π₀` (`4-variance.tex`, Figure 1) operating on `n₀` coordinates `(X₀, Y₀)`:
publicly samples `Y₁`, Alice privately samples `X₁ | Y₁`, simulates `π` on `(X₀, X₁; Y₀, Y₁)`,
and in round `π.rounds` Alice sends `msg₀ M R X₀ Y₁ : γ`. -/
@[expose] noncomputable def decompLeft [Fintype X] [Fintype Y] {n n₀ n₁ : ℕ} {γ : Type}
    [Fintype γ] [Nonempty γ] (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y))
    (msg₀ : π.Transcript → π.Pub → (Fin n₀ → X) → (Fin n₁ → Y) → γ) :
    CommProtocol (Fin n₀ → X) (Fin n₀ → Y) A where
  rounds := π.rounds + 1
  Msg := π.extMsg γ
  Pub := π.Pub × (Fin n₁ → Y)
  PrivA := π.PrivA × (Fin n₁ → X)
  PrivB := π.PrivB
  pubDist := π.pubDist.bind fun pub ↦ ((prodPMF μ n₁).map Prod.snd).map fun y₁ ↦ (pub, y₁)
  privADist p := (π.privADist p.1).bind fun ra ↦
    (conditionalSnd ((prodPMF μ n₁).map Prod.swap) p.2).map fun x₁ ↦ (ra, x₁)
  privBDist p := π.privBDist p.1
  speaker t p prev :=
    if h : t.val < π.rounds then
      π.speaker ⟨t.val, h⟩ p.1 (fun s hs ↦ π.extrExtPrev γ t prev s hs)
    else true
  sendA t prev x₀ p ra :=
    if h : t.val < π.rounds then
      cast (by simp [extMsg, h])
        (π.sendA ⟨t.val, h⟩ (fun s hs ↦ π.extrExtPrev γ t prev s hs)
          (splitCombine e x₀ ra.2) p.1 ra.1)
    else
      cast (by simp [extMsg, h])
        (msg₀ (fun s ↦ π.extrExtPrev γ t prev s (by change s.val < t.val; omega)) p.1 x₀ p.2)
  sendB t prev y₀ p rb :=
    if h : t.val < π.rounds then
      cast (by simp [extMsg, h])
        (π.sendB ⟨t.val, h⟩ (fun s hs ↦ π.extrExtPrev γ t prev s hs)
          (splitCombine e y₀ p.2) p.1 rb)
    else
      cast (by simp [extMsg, h]) (Classical.arbitrary γ)
  out m y₀ p rb := π.out (π.unpackExtTranscript γ m).1 (splitCombine e y₀ p.2) p.1 rb

/-- Right subprotocol `π₁` (`4-variance.tex`, Figure 2) operating on `n₁` coordinates `(X₁, Y₁)`:
publicly samples `X₀`, Bob privately samples `Y₀ | X₀`, simulates `π` on `(X₀, X₁; Y₀, Y₁)`,
and in round `π.rounds` Bob sends `msg₁ M R X₀ Y₁ : γ`. -/
@[expose] noncomputable def decompRight [Fintype X] [Fintype Y] {n n₀ n₁ : ℕ} {γ : Type}
    [Fintype γ] [Nonempty γ] (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y))
    (msg₁ : π.Transcript → π.Pub → (Fin n₀ → X) → (Fin n₁ → Y) → γ) :
    CommProtocol (Fin n₁ → X) (Fin n₁ → Y) A where
  rounds := π.rounds + 1
  Msg := π.extMsg γ
  Pub := π.Pub × (Fin n₀ → X)
  PrivA := π.PrivA
  PrivB := π.PrivB × (Fin n₀ → Y)
  pubDist := π.pubDist.bind fun pub ↦ ((prodPMF μ n₀).map Prod.fst).map fun x₀ ↦ (pub, x₀)
  privADist p := π.privADist p.1
  privBDist p := (π.privBDist p.1).bind fun rb ↦
    (conditionalSnd (prodPMF μ n₀) p.2).map fun y₀ ↦ (rb, y₀)
  speaker t p prev :=
    if h : t.val < π.rounds then
      π.speaker ⟨t.val, h⟩ p.1 (fun s hs ↦ π.extrExtPrev γ t prev s hs)
    else false
  sendA t prev x₁ p ra :=
    if h : t.val < π.rounds then
      cast (by simp [extMsg, h])
        (π.sendA ⟨t.val, h⟩ (fun s hs ↦ π.extrExtPrev γ t prev s hs)
          (splitCombine e p.2 x₁) p.1 ra)
    else
      cast (by simp [extMsg, h]) (Classical.arbitrary γ)
  sendB t prev y₁ p rb :=
    if h : t.val < π.rounds then
      cast (by simp [extMsg, h])
        (π.sendB ⟨t.val, h⟩ (fun s hs ↦ π.extrExtPrev γ t prev s hs)
          (splitCombine e rb.2 y₁) p.1 rb.1)
    else
      cast (by simp [extMsg, h])
        (msg₁ (fun s ↦ π.extrExtPrev γ t prev s (by change s.val < t.val; omega)) p.1 p.2 y₁)
  out m y₁ p rb := π.out (π.unpackExtTranscript γ m).1 (splitCombine e rb.2 y₁) p.1 rb.1

/-- Outcome-space bijection between `π` and `decompLeft`. -/
private def equivOutcomeLeft [Fintype X] [Fintype Y] {n n₀ n₁ : ℕ} {γ : Type}
    [Fintype γ] [Nonempty γ] (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y))
    (msg₀ : π.Transcript → π.Pub → (Fin n₀ → X) → (Fin n₁ → Y) → γ) :
    π.Outcome ≃ (π.decompLeft e μ msg₀).Outcome where
  toFun ω := (projLeft e ω.1, projLeft e ω.2.1, (ω.2.2.1, projRight e ω.2.1),
    (ω.2.2.2.1, projRight e ω.1), ω.2.2.2.2)
  invFun ω' := (splitCombine e ω'.1 ω'.2.2.2.1.2, splitCombine e ω'.2.1 ω'.2.2.1.2,
    ω'.2.2.1.1, ω'.2.2.2.1.1, ω'.2.2.2.2)
  left_inv ω := by
    rcases ω with ⟨x, y, pub, ra, rb⟩
    exact Prod.ext ((splitEquiv e).left_inv x) (Prod.ext ((splitEquiv e).left_inv y) rfl)
  right_inv ω' := by
    rcases ω' with ⟨x₀, y₀, ⟨pub, y₁⟩, ⟨ra, x₁⟩, rb⟩
    exact Prod.ext (funext fun i ↦ by simp [splitCombine, projLeft])
      (Prod.ext (funext fun i ↦ by simp [splitCombine, projLeft])
        (Prod.ext (Prod.ext rfl (funext fun j ↦ by simp [splitCombine, projRight]))
          (Prod.ext (Prod.ext rfl (funext fun j ↦ by simp [splitCombine, projRight])) rfl)))

/-- Outcome-space bijection between `π` and `decompRight`. -/
private def equivOutcomeRight [Fintype X] [Fintype Y] {n n₀ n₁ : ℕ} {γ : Type}
    [Fintype γ] [Nonempty γ] (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y))
    (msg₁ : π.Transcript → π.Pub → (Fin n₀ → X) → (Fin n₁ → Y) → γ) :
    π.Outcome ≃ (π.decompRight e μ msg₁).Outcome where
  toFun ω := (projRight e ω.1, projRight e ω.2.1, (ω.2.2.1, projLeft e ω.1),
    ω.2.2.2.1, (ω.2.2.2.2, projLeft e ω.2.1))
  invFun ω' := (splitCombine e ω'.2.2.1.2 ω'.1, splitCombine e ω'.2.2.2.2.2 ω'.2.1,
    ω'.2.2.1.1, ω'.2.2.2.1, ω'.2.2.2.2.1)
  left_inv ω := by
    rcases ω with ⟨x, y, pub, ra, rb⟩
    exact Prod.ext ((splitEquiv e).left_inv x) (Prod.ext ((splitEquiv e).left_inv y) rfl)
  right_inv ω' := by
    rcases ω' with ⟨x₁, y₁, ⟨pub, x₀⟩, ra, ⟨rb, y₀⟩⟩
    exact Prod.ext (funext fun j ↦ by simp [splitCombine, projRight])
      (Prod.ext (funext fun j ↦ by simp [splitCombine, projRight])
        (Prod.ext (Prod.ext rfl (funext fun i ↦ by simp [splitCombine, projLeft]))
          (Prod.ext rfl (Prod.ext rfl (funext fun i ↦ by simp [splitCombine, projLeft])))))

/-- Pointwise evaluation of a product bind `(p.bind fun a ↦ q.map fun b ↦ (a, b)) (a, b)`. -/
private theorem bind_map_prod_apply {α β : Type*} (p : PMF α) (q : α → PMF β) (a : α) (b : β) :
    (p.bind fun a' ↦ (q a').map fun b' ↦ (a', b')) (a, b) = p a * q a b := by
  classical
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [show (a, b) = (fun b' : β ↦ (a, b')) b from rfl,
      map_apply_of_injective (q a) (fun _ _ h ↦ congrArg Prod.snd h)]
  · intro a' ha'
    rw [mul_eq_zero]; right
    rw [PMF.map_apply]
    exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [Ne.symm ha']

/-- Exact joint law of `decompLeft`: pushforward of `π.fullLaw (prodPMF μ n)`. -/
private theorem fullLaw_decompLeft [Fintype X] [Fintype Y] {n n₀ n₁ : ℕ} {γ : Type}
    [Fintype γ] [Nonempty γ] (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y))
    (msg₀ : π.Transcript → π.Pub → (Fin n₀ → X) → (Fin n₁ → Y) → γ) :
    (π.decompLeft e μ msg₀).fullLaw (prodPMF μ n₀) =
      (π.fullLaw (prodPMF μ n)).map (equivOutcomeLeft e π μ msg₀) := by
  ext ω'
  rcases ω' with ⟨x₀, y₀, p, ra, rb⟩
  rw [(π.decompLeft e μ msg₀).fullLaw_apply, map_equiv_apply]
  rcases p with ⟨pub, y₁⟩
  rcases ra with ⟨ra, x₁⟩
  let rb' : π.PrivB := rb
  change prodPMF μ n₀ (x₀, y₀) *
      (π.pubDist.bind fun p ↦ ((prodPMF μ n₁).map Prod.snd).map fun y ↦ (p, y)) (pub, y₁) *
      ((π.privADist pub).bind fun a ↦
        (conditionalSnd ((prodPMF μ n₁).map Prod.swap) y₁).map fun x ↦ (a, x)) (ra, x₁) *
      π.privBDist pub rb' =
    π.fullLaw (prodPMF μ n) (splitCombine e x₀ x₁, splitCombine e y₀ y₁, pub, ra, rb')
  rw [bind_map_prod_apply, bind_map_prod_apply, π.fullLaw_apply, prodPMF_split e μ x₀ x₁ y₀ y₁]
  have hcond : ((prodPMF μ n₁).map Prod.snd) y₁ *
      conditionalSnd ((prodPMF μ n₁).map Prod.swap) y₁ x₁ = prodPMF μ n₁ (x₁, y₁) := by
    have h1 : ((prodPMF μ n₁).map Prod.snd) = (((prodPMF μ n₁).map Prod.swap).map Prod.fst) := by
      rw [PMF.map_comp]; rfl
    rw [h1, marginal_mul_conditionalSnd]
    exact map_apply_of_injective (prodPMF μ n₁) Prod.swap_injective (x₁, y₁)
  calc prodPMF μ n₀ (x₀, y₀) * (π.pubDist pub * ((prodPMF μ n₁).map Prod.snd) y₁) *
        (π.privADist pub ra * conditionalSnd ((prodPMF μ n₁).map Prod.swap) y₁ x₁) *
        π.privBDist pub rb'
      = prodPMF μ n₀ (x₀, y₀) *
          (((prodPMF μ n₁).map Prod.snd) y₁ *
            conditionalSnd ((prodPMF μ n₁).map Prod.swap) y₁ x₁) *
          π.pubDist pub * π.privADist pub ra * π.privBDist pub rb' := by ring
    _ = prodPMF μ n₀ (x₀, y₀) * prodPMF μ n₁ (x₁, y₁) *
          π.pubDist pub * π.privADist pub ra * π.privBDist pub rb' := by rw [hcond]

/-- Exact joint law of `decompRight`: pushforward of `π.fullLaw (prodPMF μ n)`. -/
private theorem fullLaw_decompRight [Fintype X] [Fintype Y] {n n₀ n₁ : ℕ} {γ : Type}
    [Fintype γ] [Nonempty γ] (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y))
    (msg₁ : π.Transcript → π.Pub → (Fin n₀ → X) → (Fin n₁ → Y) → γ) :
    (π.decompRight e μ msg₁).fullLaw (prodPMF μ n₁) =
      (π.fullLaw (prodPMF μ n)).map (equivOutcomeRight e π μ msg₁) := by
  ext ω'
  rcases ω' with ⟨x₁, y₁, p, ra, rb⟩
  rw [(π.decompRight e μ msg₁).fullLaw_apply, map_equiv_apply]
  rcases p with ⟨pub, x₀⟩
  rcases rb with ⟨rb, y₀⟩
  let ra' : π.PrivA := ra
  change prodPMF μ n₁ (x₁, y₁) *
      (π.pubDist.bind fun p ↦ ((prodPMF μ n₀).map Prod.fst).map fun x ↦ (p, x)) (pub, x₀) *
      π.privADist pub ra' *
      ((π.privBDist pub).bind fun b ↦
        (conditionalSnd (prodPMF μ n₀) x₀).map fun y ↦ (b, y)) (rb, y₀) =
    π.fullLaw (prodPMF μ n) (splitCombine e x₀ x₁, splitCombine e y₀ y₁, pub, ra', rb)
  rw [bind_map_prod_apply, bind_map_prod_apply, π.fullLaw_apply, prodPMF_split e μ x₀ x₁ y₀ y₁]
  have hcond : ((prodPMF μ n₀).map Prod.fst) x₀ *
      conditionalSnd (prodPMF μ n₀) x₀ y₀ = prodPMF μ n₀ (x₀, y₀) :=
    marginal_mul_conditionalSnd (prodPMF μ n₀) x₀ y₀
  calc prodPMF μ n₁ (x₁, y₁) * (π.pubDist pub * ((prodPMF μ n₀).map Prod.fst) x₀) *
        π.privADist pub ra' * (π.privBDist pub rb * conditionalSnd (prodPMF μ n₀) x₀ y₀)
      = (((prodPMF μ n₀).map Prod.fst) x₀ * conditionalSnd (prodPMF μ n₀) x₀ y₀) *
          prodPMF μ n₁ (x₁, y₁) * π.pubDist pub * π.privADist pub ra' * π.privBDist pub rb := by
        ring
    _ = prodPMF μ n₀ (x₀, y₀) * prodPMF μ n₁ (x₁, y₁) *
          π.pubDist pub * π.privADist pub ra' * π.privBDist pub rb := by rw [hcond]

/-- Transcript of `decompLeft` on `equivOutcomeLeft ω`. -/
private theorem transcriptOf_decompLeft [Fintype X] [Fintype Y] {n n₀ n₁ : ℕ} {γ : Type}
    [Fintype γ] [Nonempty γ] (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y))
    (msg₀ : π.Transcript → π.Pub → (Fin n₀ → X) → (Fin n₁ → Y) → γ) (ω : π.Outcome) :
    (π.decompLeft e μ msg₀).transcriptOf (equivOutcomeLeft e π μ msg₀ ω) =
      π.packExtTranscript γ (π.transcriptOf ω)
        (msg₀ (π.transcriptOf ω) ω.2.2.1 (projLeft e ω.1) (projRight e ω.2.1)) := by
  let z : γ := msg₀ (π.transcriptOf ω) ω.2.2.1 (projLeft e ω.1) (projRight e ω.2.1)
  have hx : splitCombine e (projLeft e ω.1) (projRight e ω.1) = ω.1 := (splitEquiv e).left_inv ω.1
  have hy : splitCombine e (projLeft e ω.2.1) (projRight e ω.2.1) = ω.2.1 :=
    (splitEquiv e).left_inv ω.2.1
  have h := (π.transcript_eq_iff ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2
    (π.transcriptOf ω)).mp rfl
  refine ((π.decompLeft e μ msg₀).transcript_eq_iff _ _ _ _ _ _).mpr
    ⟨fun t hsp ↦ ?_, fun t hsp ↦ ?_⟩
  · dsimp only [decompLeft, equivOutcomeLeft, Equiv.coe_fn_mk] at hsp ⊢
    by_cases hlt : t.val < π.rounds
    · rw [dite_eq_left hlt] at hsp ⊢
      have hsp' : π.speaker ⟨t.val, hlt⟩ ω.2.2.1 (fun s _ ↦ π.transcriptOf ω s) = true := by
        convert hsp using 2
        funext s hs
        exact (π.extrExtPrev_packExtTranscript γ (π.transcriptOf ω) z t s hs).symm
      simp only [packExtTranscript, hlt, ↓reduceDIte]
      congr 1
      convert h.1 ⟨t.val, hlt⟩ hsp'
      exact π.extrExtPrev_packExtTranscript γ (π.transcriptOf ω) z t _ _
    · rw [dite_eq_right hlt]
      simp only [packExtTranscript, hlt, ↓reduceDIte]
      congr 1
      congr 1
      funext s
      exact π.extrExtPrev_packExtTranscript γ (π.transcriptOf ω) z t s _
  · dsimp only [decompLeft, equivOutcomeLeft, Equiv.coe_fn_mk] at hsp ⊢
    by_cases hlt : t.val < π.rounds
    · rw [dite_eq_left hlt] at hsp ⊢
      have hsp' : π.speaker ⟨t.val, hlt⟩ ω.2.2.1 (fun s _ ↦ π.transcriptOf ω s) = false := by
        convert hsp using 2
        funext s hs
        exact (π.extrExtPrev_packExtTranscript γ (π.transcriptOf ω) z t s hs).symm
      simp only [packExtTranscript, hlt, ↓reduceDIte]
      congr 1
      convert h.2 ⟨t.val, hlt⟩ hsp'
      exact π.extrExtPrev_packExtTranscript γ (π.transcriptOf ω) z t _ _
    · rw [dite_eq_right hlt] at hsp
      exact Bool.noConfusion hsp

/-- Transcript of `decompRight` on `equivOutcomeRight ω`. -/
private theorem transcriptOf_decompRight [Fintype X] [Fintype Y] {n n₀ n₁ : ℕ} {γ : Type}
    [Fintype γ] [Nonempty γ] (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y))
    (msg₁ : π.Transcript → π.Pub → (Fin n₀ → X) → (Fin n₁ → Y) → γ) (ω : π.Outcome) :
    (π.decompRight e μ msg₁).transcriptOf (equivOutcomeRight e π μ msg₁ ω) =
      π.packExtTranscript γ (π.transcriptOf ω)
        (msg₁ (π.transcriptOf ω) ω.2.2.1 (projLeft e ω.1) (projRight e ω.2.1)) := by
  let z : γ := msg₁ (π.transcriptOf ω) ω.2.2.1 (projLeft e ω.1) (projRight e ω.2.1)
  have hx : splitCombine e (projLeft e ω.1) (projRight e ω.1) = ω.1 := (splitEquiv e).left_inv ω.1
  have hy : splitCombine e (projLeft e ω.2.1) (projRight e ω.2.1) = ω.2.1 :=
    (splitEquiv e).left_inv ω.2.1
  have h := (π.transcript_eq_iff ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2
    (π.transcriptOf ω)).mp rfl
  refine ((π.decompRight e μ msg₁).transcript_eq_iff _ _ _ _ _ _).mpr
    ⟨fun t hsp ↦ ?_, fun t hsp ↦ ?_⟩
  · dsimp only [decompRight, equivOutcomeRight, Equiv.coe_fn_mk] at hsp ⊢
    by_cases hlt : t.val < π.rounds
    · rw [dite_eq_left hlt] at hsp ⊢
      have hsp' : π.speaker ⟨t.val, hlt⟩ ω.2.2.1 (fun s _ ↦ π.transcriptOf ω s) = true := by
        convert hsp using 2
        funext s hs
        exact (π.extrExtPrev_packExtTranscript γ (π.transcriptOf ω) z t s hs).symm
      simp only [packExtTranscript, hlt, ↓reduceDIte]
      congr 1
      convert h.1 ⟨t.val, hlt⟩ hsp'
      exact π.extrExtPrev_packExtTranscript γ (π.transcriptOf ω) z t _ _
    · rw [dite_eq_right hlt] at hsp
      exact Bool.noConfusion hsp
  · dsimp only [decompRight, equivOutcomeRight, Equiv.coe_fn_mk] at hsp ⊢
    by_cases hlt : t.val < π.rounds
    · rw [dite_eq_left hlt] at hsp ⊢
      have hsp' : π.speaker ⟨t.val, hlt⟩ ω.2.2.1 (fun s _ ↦ π.transcriptOf ω s) = false := by
        convert hsp using 2
        funext s hs
        exact (π.extrExtPrev_packExtTranscript γ (π.transcriptOf ω) z t s hs).symm
      simp only [packExtTranscript, hlt, ↓reduceDIte]
      congr 1
      convert h.2 ⟨t.val, hlt⟩ hsp'
      exact π.extrExtPrev_packExtTranscript γ (π.transcriptOf ω) z t _ _
    · rw [dite_eq_right hlt]
      simp only [packExtTranscript, hlt, ↓reduceDIte]
      congr 1
      congr 1
      funext s
      exact π.extrExtPrev_packExtTranscript γ (π.transcriptOf ω) z t s _

/-- Observer's variance of `decompLeft` pushed back to `π.fullLaw (prodPMF μ n)`. -/
private theorem obsVar_decompLeft_eq [Fintype X] [Fintype Y] {n n₀ n₁ : ℕ} {γ : Type}
    [Fintype γ] [Nonempty γ] (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y))
    (g : (Fin n₀ → X) → (Fin n₀ → Y) → ℝ)
    (msg₀ : π.Transcript → π.Pub → (Fin n₀ → X) → (Fin n₁ → Y) → γ) :
    (π.decompLeft e μ msg₀).obsVar (prodPMF μ n₀) g =
      condVarMap (π.fullLaw (prodPMF μ n))
        (fun ω ↦ ((π.transcriptOf ω, ω.2.2.1, projRight e ω.2.1),
          msg₀ (π.transcriptOf ω) ω.2.2.1 (projLeft e ω.1) (projRight e ω.2.1)))
        (fun ω ↦ g (projLeft e ω.1) (projLeft e ω.2.1)) := by
  rw [obsVar_eq_condVarMap, fullLaw_decompLeft, condVarMap_map]
  let eObs : (π.Transcript × π.Pub × (Fin n₁ → Y)) × γ →
      (π.decompLeft e μ msg₀).Transcript × (π.decompLeft e μ msg₀).Pub :=
    fun t ↦ (π.packExtTranscript γ t.1.1 t.2, (t.1.2.1, t.1.2.2))
  have heObs : Function.Injective eObs := by
    rintro ⟨⟨m₁, r₁, y₁⟩, z₁⟩ ⟨⟨m₂, r₂, y₂⟩, z₂⟩ h
    obtain ⟨rfl, rfl⟩ := π.packExtTranscript_inj γ (congrArg Prod.fst h)
    have h2 : (r₁, y₁) = (r₂, y₂) := congrArg Prod.snd h
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rfl
  change condVarMap (π.fullLaw (prodPMF μ n))
      (fun ω ↦ ((π.decompLeft e μ msg₀).transcriptOf (equivOutcomeLeft e π μ msg₀ ω),
        (equivOutcomeLeft e π μ msg₀ ω).2.2.1))
      (fun ω ↦ g (projLeft e ω.1) (projLeft e ω.2.1)) = _
  exact (condVarMap_congr_obs (π.fullLaw (prodPMF μ n))
    (fun ω ↦ ((π.transcriptOf ω, ω.2.2.1, projRight e ω.2.1),
      msg₀ (π.transcriptOf ω) ω.2.2.1 (projLeft e ω.1) (projRight e ω.2.1)))
    (fun ω ↦ ((π.decompLeft e μ msg₀).transcriptOf (equivOutcomeLeft e π μ msg₀ ω),
      (equivOutcomeLeft e π μ msg₀ ω).2.2.1))
    eObs heObs (fun ω _ ↦ Prod.ext (transcriptOf_decompLeft e π μ msg₀ ω) rfl) _).symm

/-- Observer's variance of `decompRight` pushed back to `π.fullLaw (prodPMF μ n)`. -/
private theorem obsVar_decompRight_eq [Fintype X] [Fintype Y] {n n₀ n₁ : ℕ} {γ : Type}
    [Fintype γ] [Nonempty γ] (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y))
    (g : (Fin n₁ → X) → (Fin n₁ → Y) → ℝ)
    (msg₁ : π.Transcript → π.Pub → (Fin n₀ → X) → (Fin n₁ → Y) → γ) :
    (π.decompRight e μ msg₁).obsVar (prodPMF μ n₁) g =
      condVarMap (π.fullLaw (prodPMF μ n))
        (fun ω ↦ ((π.transcriptOf ω, ω.2.2.1, projLeft e ω.1),
          msg₁ (π.transcriptOf ω) ω.2.2.1 (projLeft e ω.1) (projRight e ω.2.1)))
        (fun ω ↦ g (projRight e ω.1) (projRight e ω.2.1)) := by
  rw [obsVar_eq_condVarMap, fullLaw_decompRight, condVarMap_map]
  let eObs : (π.Transcript × π.Pub × (Fin n₀ → X)) × γ →
      (π.decompRight e μ msg₁).Transcript × (π.decompRight e μ msg₁).Pub :=
    fun t ↦ (π.packExtTranscript γ t.1.1 t.2, (t.1.2.1, t.1.2.2))
  have heObs : Function.Injective eObs := by
    rintro ⟨⟨m₁, r₁, x₁⟩, z₁⟩ ⟨⟨m₂, r₂, x₂⟩, z₂⟩ h
    obtain ⟨rfl, rfl⟩ := π.packExtTranscript_inj γ (congrArg Prod.fst h)
    have h2 : (r₁, x₁) = (r₂, x₂) := congrArg Prod.snd h
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rfl
  change condVarMap (π.fullLaw (prodPMF μ n))
      (fun ω ↦ ((π.decompRight e μ msg₁).transcriptOf (equivOutcomeRight e π μ msg₁ ω),
        (equivOutcomeRight e π μ msg₁ ω).2.2.1))
      (fun ω ↦ g (projRight e ω.1) (projRight e ω.2.1)) = _
  exact (condVarMap_congr_obs (π.fullLaw (prodPMF μ n))
    (fun ω ↦ ((π.transcriptOf ω, ω.2.2.1, projLeft e ω.1),
      msg₁ (π.transcriptOf ω) ω.2.2.1 (projLeft e ω.1) (projRight e ω.2.1)))
    (fun ω ↦ ((π.decompRight e μ msg₁).transcriptOf (equivOutcomeRight e π μ msg₁ ω),
      (equivOutcomeRight e π μ msg₁ ω).2.2.1))
    eObs heObs (fun ω _ ↦ Prod.ext (transcriptOf_decompRight e π μ msg₁ ω) rfl) _).symm

end CommProtocol

/-! ### Claims 4.1–4.3 and One-Step Decomposition Lemma -/

section DirectSumProof

open CommProtocol

variable {X Y A : Type}

/-- Under `π.fullLaw (prodPMF μ n)`, the right Alice block `X₁` and left Bob block `Y₀` are
conditionally independent given `(X₀, R, Y₁)`: `I(X₁ ; Y₀ | X₀, R, Y₁) = 0`. -/
theorem condMutualInfo_rightX_leftY_eq_zero [Finite X] [Finite Y] {n n₀ n₁ : ℕ}
    (e : Fin n ≃ Fin n₀ ⊕ Fin n₁) (π : CommProtocol (Fin n → X) (Fin n → Y) A)
    (μ : PMF (X × Y)) :
    condMutualInfo ((π.fullLaw (prodPMF μ n)).map fun ω ↦
      ((projLeft e ω.1, ω.2.2.1, projRight e ω.2.1), projRight e ω.1, projLeft e ω.2.1)) = 0 := by
  classical
  refine condMutualInfo_eq_zero_of_apply_eq_mul _
    (fun c x₁ ↦ π.pubDist c.2.1 * prodPMF μ n₁ (x₁, c.2.2))
    (fun c y₀ ↦ prodPMF μ n₀ (c.1, y₀)) fun ⟨x₀, pub, y₁⟩ x₁ y₀ ↦ ?_
  have hlaw : ((π.fullLaw (prodPMF μ n)).map fun ω ↦
      ((projLeft e ω.1, ω.2.2.1, projRight e ω.2.1), projRight e ω.1, projLeft e ω.2.1)) =
      ((prodPMF μ n).bind fun xy ↦ π.pubDist.map fun pub' ↦
        ((projLeft e xy.1, pub', projRight e xy.2), projRight e xy.1, projLeft e xy.2)) :=
    CommProtocol.map_fullLaw_of_inputs_pub π (prodPMF μ n)
      (fun x y pub' ↦ ((projLeft e x, pub', projRight e y), projRight e x, projLeft e y))
  rw [hlaw, PMF.bind_apply, tsum_eq_single (splitCombine e x₀ x₁, splitCombine e y₀ y₁)]
  · rw [prodPMF_split e μ x₀ x₁ y₀ y₁]
    have hinv : ((projLeft e (splitCombine e x₀ x₁), pub, projRight e (splitCombine e y₀ y₁)),
        projRight e (splitCombine e x₀ x₁), projLeft e (splitCombine e y₀ y₁)) =
        ((x₀, pub, y₁), x₁, y₀) := by
      refine Prod.ext (Prod.ext (funext fun i ↦ by simp [splitCombine, projLeft])
        (Prod.ext rfl (funext fun j ↦ by simp [splitCombine, projRight])))
        (Prod.ext (funext fun j ↦ by simp [splitCombine, projRight])
          (funext fun i ↦ by simp [splitCombine, projLeft]))
    rw [← hinv, map_apply_of_injective π.pubDist (fun _ _ h ↦ congrArg (fun t ↦ t.1.2.1) h)]
    ring
  · intro xy hxy
    rw [mul_eq_zero]; right
    rw [PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun pub' ↦ ?_
    rw [ite_eq_right]
    intro h
    apply hxy
    have hx₀ : projLeft e xy.1 = x₀ := (congrArg (fun t ↦ t.1.1) h).symm
    have hx₁ : projRight e xy.1 = x₁ := (congrArg (fun t ↦ t.2.1) h).symm
    have hy₀ : projLeft e xy.2 = y₀ := (congrArg (fun t ↦ t.2.2) h).symm
    have hy₁ : projRight e xy.2 = y₁ := (congrArg (fun t ↦ t.1.2.2) h).symm
    exact Prod.ext
      (by rw [← (splitEquiv e).left_inv xy.1]; dsimp [splitEquiv]; rw [hx₀, hx₁])
      (by rw [← (splitEquiv e).left_inv xy.2]; dsimp [splitEquiv]; rw [hy₀, hy₁])

/-- **Claim 4.1 (`clm:IC_decomp`, `4-variance.tex:89-91`)**: linear decomposition of internal
information cost with additive loss `4 log₂ |γ|` for any discrete message alphabet `γ`. -/
theorem infoCost_decompLeft_add_decompRight_le [Fintype X] [Fintype Y] {n n₀ n₁ : ℕ} {γ : Type}
    [Fintype γ] [Nonempty γ] (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y))
    (msg₀ msg₁ : π.Transcript → π.Pub → (Fin n₀ → X) → (Fin n₁ → Y) → γ) :
    (π.decompLeft e μ msg₀).infoCost (prodPMF μ n₀) +
        (π.decompRight e μ msg₁).infoCost (prodPMF μ n₁) ≤
      π.infoCost (prodPMF μ n) + 4 * Real.logb 2 (Fintype.card γ) := by
  set ν := π.fullLaw (prodPMF μ n)
  let X₀ : π.Outcome → (Fin n₀ → X) := fun ω ↦ projLeft e ω.1
  let X₁ : π.Outcome → (Fin n₁ → X) := fun ω ↦ projRight e ω.1
  let Y₀ : π.Outcome → (Fin n₀ → Y) := fun ω ↦ projLeft e ω.2.1
  let Y₁ : π.Outcome → (Fin n₁ → Y) := fun ω ↦ projRight e ω.2.1
  let R : π.Outcome → π.Pub := fun ω ↦ ω.2.2.1
  let M : π.Outcome → π.Transcript := π.transcriptOf
  let Z₀ : π.Outcome → γ := fun ω ↦ msg₀ (M ω) (R ω) (X₀ ω) (Y₁ ω)
  let Z₁ : π.Outcome → γ := fun ω ↦ msg₁ (M ω) (R ω) (X₀ ω) (Y₁ ω)
  have hrect_raw := rectangle_condMutualInfo_obs (e.trans (Equiv.sumComm _ _)) π μ
  have hrect : condMutualInfo (ν.map fun ω ↦ (((X₀ ω, R ω, Y₁ ω), M ω), X₁ ω, Y₀ ω)) = 0 := by
    have hre := condMutualInfo_map_congr_cond ν X₁ Y₀
      (C := fun ω ↦ (M ω, R ω, X₀ ω, Y₁ ω)) (C' := fun ω ↦ ((X₀ ω, R ω, Y₁ ω), M ω))
      (e := fun t ↦ ((t.2.2.1, t.2.1, t.2.2.2), t.1)) (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
    exact hre.trans hrect_raw
  have hprior : condMutualInfo (ν.map fun ω ↦ ((X₀ ω, R ω, Y₁ ω), X₁ ω, Y₀ ω)) = 0 :=
    condMutualInfo_rightX_leftY_eq_zero e π μ
  have hIC0 : (π.decompLeft e μ msg₀).infoCost (prodPMF μ n₀) ≤
      condMutualInfo (ν.map fun ω ↦ ((Y₀ ω, R ω, Y₁ ω), X₀ ω, M ω)) +
        condMutualInfo (ν.map fun ω ↦ ((X₀ ω, R ω, Y₁ ω), Y₀ ω, M ω)) +
        2 * Real.logb 2 (Fintype.card γ) := by
    rw [infoCost, fullLaw_decompLeft, PMF.map_comp, PMF.map_comp]
    let tr₀ : π.Outcome → (π.decompLeft e μ msg₀).Transcript :=
      fun ω ↦ (π.decompLeft e μ msg₀).transcriptOf (equivOutcomeLeft e π μ msg₀ ω)
    have hA : condMutualInfo (ν.map fun ω ↦ ((Y₀ ω, R ω, Y₁ ω), X₀ ω, tr₀ ω)) ≤
        condMutualInfo (ν.map fun ω ↦ ((Y₀ ω, R ω, Y₁ ω), X₀ ω, M ω)) +
          Real.logb 2 (Fintype.card γ) := by
      rw [condMutualInfo_map_congr ν (fun ω ↦ (Y₀ ω, R ω, Y₁ ω)) X₀
        (π.packExtTranscript_injective γ) (T := fun ω ↦ (M ω, Z₀ ω)) (T' := tr₀)
        (fun ω _ ↦ transcriptOf_decompLeft e π μ msg₀ ω), condMutualInfo_map_pair_right]
      linarith [condMutualInfo_map_le_logb_card ν (fun ω ↦ ((Y₀ ω, R ω, Y₁ ω), M ω)) X₀ Z₀]
    have hB : condMutualInfo (ν.map fun ω ↦ ((X₀ ω, R ω, Y₁ ω), Y₀ ω, tr₀ ω)) ≤
        condMutualInfo (ν.map fun ω ↦ ((X₀ ω, R ω, Y₁ ω), Y₀ ω, M ω)) +
          Real.logb 2 (Fintype.card γ) := by
      rw [condMutualInfo_map_congr ν (fun ω ↦ (X₀ ω, R ω, Y₁ ω)) Y₀
        (π.packExtTranscript_injective γ) (T := fun ω ↦ (M ω, Z₀ ω)) (T' := tr₀)
        (fun ω _ ↦ transcriptOf_decompLeft e π μ msg₀ ω), condMutualInfo_map_pair_right]
      linarith [condMutualInfo_map_le_logb_card ν (fun ω ↦ ((X₀ ω, R ω, Y₁ ω), M ω)) Y₀ Z₀]
    change condMutualInfo (ν.map fun ω ↦ ((Y₀ ω, R ω, Y₁ ω), X₀ ω, tr₀ ω)) +
        condMutualInfo (ν.map fun ω ↦ ((X₀ ω, R ω, Y₁ ω), Y₀ ω, tr₀ ω)) ≤ _
    linarith
  have hIC1 : (π.decompRight e μ msg₁).infoCost (prodPMF μ n₁) ≤
      condMutualInfo (ν.map fun ω ↦ ((Y₁ ω, R ω, X₀ ω), X₁ ω, M ω)) +
        condMutualInfo (ν.map fun ω ↦ ((X₁ ω, R ω, X₀ ω), Y₁ ω, M ω)) +
        2 * Real.logb 2 (Fintype.card γ) := by
    rw [infoCost, fullLaw_decompRight, PMF.map_comp, PMF.map_comp]
    let tr₁ : π.Outcome → (π.decompRight e μ msg₁).Transcript :=
      fun ω ↦ (π.decompRight e μ msg₁).transcriptOf (equivOutcomeRight e π μ msg₁ ω)
    have hA : condMutualInfo (ν.map fun ω ↦ ((Y₁ ω, R ω, X₀ ω), X₁ ω, tr₁ ω)) ≤
        condMutualInfo (ν.map fun ω ↦ ((Y₁ ω, R ω, X₀ ω), X₁ ω, M ω)) +
          Real.logb 2 (Fintype.card γ) := by
      rw [condMutualInfo_map_congr ν (fun ω ↦ (Y₁ ω, R ω, X₀ ω)) X₁
        (π.packExtTranscript_injective γ) (T := fun ω ↦ (M ω, Z₁ ω)) (T' := tr₁)
        (fun ω _ ↦ transcriptOf_decompRight e π μ msg₁ ω), condMutualInfo_map_pair_right]
      linarith [condMutualInfo_map_le_logb_card ν (fun ω ↦ ((Y₁ ω, R ω, X₀ ω), M ω)) X₁ Z₁]
    have hB : condMutualInfo (ν.map fun ω ↦ ((X₁ ω, R ω, X₀ ω), Y₁ ω, tr₁ ω)) ≤
        condMutualInfo (ν.map fun ω ↦ ((X₁ ω, R ω, X₀ ω), Y₁ ω, M ω)) +
          Real.logb 2 (Fintype.card γ) := by
      rw [condMutualInfo_map_congr ν (fun ω ↦ (X₁ ω, R ω, X₀ ω)) Y₁
        (π.packExtTranscript_injective γ) (T := fun ω ↦ (M ω, Z₁ ω)) (T' := tr₁)
        (fun ω _ ↦ transcriptOf_decompRight e π μ msg₁ ω), condMutualInfo_map_pair_right]
      linarith [condMutualInfo_map_le_logb_card ν (fun ω ↦ ((X₁ ω, R ω, X₀ ω), M ω)) Y₁ Z₁]
    change condMutualInfo (ν.map fun ω ↦ ((Y₁ ω, R ω, X₀ ω), X₁ ω, tr₁ ω)) +
        condMutualInfo (ν.map fun ω ↦ ((X₁ ω, R ω, X₀ ω), Y₁ ω, tr₁ ω)) ≤ _
    linarith
  have hY0 : condMutualInfo (ν.map fun ω ↦ ((X₀ ω, R ω, Y₁ ω), Y₀ ω, M ω)) =
      condMutualInfo (ν.map fun ω ↦ (((ω.1, R ω), Y₁ ω), Y₀ ω, M ω)) := by
    rw [condMutualInfo_map_symm ν _ Y₀ M,
      condMutualInfo_eq_of_zero_zero ν (fun ω ↦ (X₀ ω, R ω, Y₁ ω)) X₁ M Y₀ hprior hrect,
      condMutualInfo_map_symm ν _ M Y₀]
    refine (condMutualInfo_map_congr_cond ν Y₀ M
      (C := fun ω ↦ ((ω.1, R ω), Y₁ ω)) (C' := fun ω ↦ ((X₀ ω, R ω, Y₁ ω), X₁ ω))
      (e := fun t : ((Fin n → X) × π.Pub) × (Fin n₁ → Y) ↦
        ((projLeft e t.1.1, t.1.2, t.2), projRight e t.1.1)) ?_ (fun _ _ ↦ rfl))
    rintro ⟨⟨x₁, r₁⟩, y₁⟩ ⟨⟨x₂, r₂⟩, y₂⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨⟨hx₀, rfl, rfl⟩, hx₁⟩
    exact Prod.ext (Prod.ext ((splitEquiv e).injective (Prod.ext hx₀ hx₁)) rfl) rfl
  have hX1 : condMutualInfo (ν.map fun ω ↦ ((Y₁ ω, R ω, X₀ ω), X₁ ω, M ω)) =
      condMutualInfo (ν.map fun ω ↦ (((ω.2.1, R ω), X₀ ω), X₁ ω, M ω)) := by
    have hre0 : condMutualInfo (ν.map fun ω ↦ ((Y₁ ω, R ω, X₀ ω), X₁ ω, M ω)) =
        condMutualInfo (ν.map fun ω ↦ ((X₀ ω, R ω, Y₁ ω), X₁ ω, M ω)) :=
      condMutualInfo_map_congr_cond ν X₁ M
        (C := fun ω ↦ (X₀ ω, R ω, Y₁ ω)) (C' := fun ω ↦ (Y₁ ω, R ω, X₀ ω))
        (e := fun t : (Fin n₀ → X) × π.Pub × (Fin n₁ → Y) ↦ (t.2.2, t.2.1, t.1))
        (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
    have hprior' : condMutualInfo (ν.map fun ω ↦ ((X₀ ω, R ω, Y₁ ω), Y₀ ω, X₁ ω)) = 0 :=
      (condMutualInfo_map_symm _ _ _ _).trans hprior
    have hrect' : condMutualInfo (ν.map fun ω ↦ (((X₀ ω, R ω, Y₁ ω), M ω), Y₀ ω, X₁ ω)) = 0 :=
      (condMutualInfo_map_symm _ _ _ _).trans hrect
    rw [hre0, condMutualInfo_map_symm ν _ X₁ M,
      condMutualInfo_eq_of_zero_zero ν (fun ω ↦ (X₀ ω, R ω, Y₁ ω)) Y₀ M X₁ hprior' hrect',
      condMutualInfo_map_symm ν _ M X₁]
    refine condMutualInfo_map_congr_cond ν X₁ M
      (C := fun ω ↦ ((ω.2.1, R ω), X₀ ω)) (C' := fun ω ↦ ((X₀ ω, R ω, Y₁ ω), Y₀ ω))
      (e := fun t : ((Fin n → Y) × π.Pub) × (Fin n₀ → X) ↦
        ((t.2, t.1.2, projRight e t.1.1), projLeft e t.1.1)) ?_ (fun _ _ ↦ rfl)
    rintro ⟨⟨y₁, r₁⟩, x₁⟩ ⟨⟨y₂, r₂⟩, x₂⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl, hy₁⟩, hy₀⟩
    exact Prod.ext (Prod.ext ((splitEquiv e).injective (Prod.ext hy₀ hy₁)) rfl) rfl
  have hXsum : condMutualInfo (ν.map fun ω ↦ ((Y₀ ω, R ω, Y₁ ω), X₀ ω, M ω)) +
        condMutualInfo (ν.map fun ω ↦ (((ω.2.1, R ω), X₀ ω), X₁ ω, M ω)) =
      condMutualInfo (ν.map fun ω ↦ ((ω.2.1, R ω), ω.1, M ω)) := by
    have hreY : condMutualInfo (ν.map fun ω ↦ ((Y₀ ω, R ω, Y₁ ω), X₀ ω, M ω)) =
        condMutualInfo (ν.map fun ω ↦ ((ω.2.1, R ω), X₀ ω, M ω)) := by
      refine condMutualInfo_map_congr_cond ν X₀ M
        (C := fun ω ↦ (ω.2.1, R ω)) (C' := fun ω ↦ (Y₀ ω, R ω, Y₁ ω))
        (e := fun t : (Fin n → Y) × π.Pub ↦ (projLeft e t.1, t.2, projRight e t.1)) ?_
        (fun _ _ ↦ rfl)
      rintro ⟨y₁, r₁⟩ ⟨y₂, r₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext ((splitEquiv e).injective (Prod.ext h.1 h.2.2)) h.2.1
    rw [hreY, condMutualInfo_map_symm ν _ X₀ M, condMutualInfo_map_symm ν _ X₁ M,
      ← condMutualInfo_map_pair_right ν (fun ω ↦ (ω.2.1, R ω)) M X₀ X₁,
      condMutualInfo_map_congr ν (fun ω ↦ (ω.2.1, R ω)) M (splitEquiv e).injective
        (T := fun ω ↦ ω.1) (T' := fun ω ↦ (X₀ ω, X₁ ω)) (fun _ _ ↦ rfl),
      condMutualInfo_map_symm]
  have hYsum : condMutualInfo (ν.map fun ω ↦ ((X₁ ω, R ω, X₀ ω), Y₁ ω, M ω)) +
        condMutualInfo (ν.map fun ω ↦ (((ω.1, R ω), Y₁ ω), Y₀ ω, M ω)) =
      condMutualInfo (ν.map fun ω ↦ ((ω.1, R ω), ω.2.1, M ω)) := by
    have hreX : condMutualInfo (ν.map fun ω ↦ ((X₁ ω, R ω, X₀ ω), Y₁ ω, M ω)) =
        condMutualInfo (ν.map fun ω ↦ ((ω.1, R ω), Y₁ ω, M ω)) := by
      refine condMutualInfo_map_congr_cond ν Y₁ M
        (C := fun ω ↦ (ω.1, R ω)) (C' := fun ω ↦ (X₁ ω, R ω, X₀ ω))
        (e := fun t : (Fin n → X) × π.Pub ↦ (projRight e t.1, t.2, projLeft e t.1)) ?_
        (fun _ _ ↦ rfl)
      rintro ⟨x₁, r₁⟩ ⟨x₂, r₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext ((splitEquiv e).injective (Prod.ext h.2.2 h.1)) h.2.1
    have hsw : Function.Injective (fun y : Fin n → Y ↦ (projRight e y, projLeft e y)) :=
      Prod.swap_injective.comp (splitEquiv e).injective
    rw [hreX, condMutualInfo_map_symm ν _ Y₁ M, condMutualInfo_map_symm ν _ Y₀ M,
      ← condMutualInfo_map_pair_right ν (fun ω ↦ (ω.1, R ω)) M Y₁ Y₀,
      condMutualInfo_map_congr ν (fun ω ↦ (ω.1, R ω)) M hsw
        (T := fun ω ↦ ω.2.1) (T' := fun ω ↦ (Y₁ ω, Y₀ ω)) (fun _ _ ↦ rfl),
      condMutualInfo_map_symm]
  have hpi : π.infoCost (prodPMF μ n) =
      condMutualInfo (ν.map fun ω ↦ ((ω.2.1, R ω), ω.1, M ω)) +
        condMutualInfo (ν.map fun ω ↦ ((ω.1, R ω), ω.2.1, M ω)) := rfl
  linarith

/-- **Claim 4.2 (`clm:var_pi0_pi1`, `4-variance.tex:109-112`)**, left half: when `msg₀`
determines `E[g(X₀, Y₀) | M, R, X₀, Y₁]`, `obsVar` of `decompLeft` equals
`E_{M R X₀ Y₁}[Var_{Y₀}[g(X₀, Y₀) | M, R, X₀, Y₁]]`. -/
theorem obsVar_decompLeft_exact [Fintype X] [Fintype Y] {n n₀ n₁ : ℕ} {γ : Type}
    [Fintype γ] [Nonempty γ] (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y))
    (g : (Fin n₀ → X) → (Fin n₀ → Y) → ℝ)
    (msg₀ : π.Transcript → π.Pub → (Fin n₀ → X) → (Fin n₁ → Y) → γ)
    (decode : (π.Transcript × π.Pub × (Fin n₁ → Y)) → γ → ℝ)
    (hdec : ∀ (c : π.Transcript × π.Pub × (Fin n₁ → Y)) (x₀ : Fin n₀ → X),
      (c, x₀) ∈ ((π.fullLaw (prodPMF μ n)).map fun ω ↦
        ((π.transcriptOf ω, ω.2.2.1, projRight e ω.2.1), projLeft e ω.1)).support →
      pmfExpect (conditionalSnd ((π.fullLaw (prodPMF μ n)).map fun ω ↦
        (((π.transcriptOf ω, ω.2.2.1, projRight e ω.2.1), projLeft e ω.1), ω)) (c, x₀))
        (fun ω ↦ g (projLeft e ω.1) (projLeft e ω.2.1)) =
      decode c (msg₀ c.1 c.2.1 x₀ c.2.2)) :
    (π.decompLeft e μ msg₀).obsVar (prodPMF μ n₀) g =
      condVarMap (π.fullLaw (prodPMF μ n))
        (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, projLeft e ω.1, projRight e ω.2.1))
        (fun ω ↦ g (projLeft e ω.1) (projLeft e ω.2.1)) := by
  rw [obsVar_decompLeft_eq,
    condVarMap_eq_of_expect_factored (π.fullLaw (prodPMF μ n))
      (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, projRight e ω.2.1))
      (fun ω ↦ projLeft e ω.1) (fun c x₀ ↦ msg₀ c.1 c.2.1 x₀ c.2.2) decode _ hdec]
  exact condVarMap_congr_obs (π.fullLaw (prodPMF μ n)) _ _
    (fun t : (π.Transcript × π.Pub × (Fin n₁ → Y)) × (Fin n₀ → X) ↦
      (t.1.1, t.1.2.1, t.2, t.1.2.2)) (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl) _

/-- **Claim 4.2 (`clm:var_pi0_pi1`, `4-variance.tex:109-112`)**, right half: when `msg₁`
determines `E[g(X₁, Y₁) | M, R, X₀, Y₁]`, `obsVar` of `decompRight` equals
`E_{M R X₀ Y₁}[Var_{X₁}[g(X₁, Y₁) | M, R, X₀, Y₁]]`. -/
theorem obsVar_decompRight_exact [Fintype X] [Fintype Y] {n n₀ n₁ : ℕ} {γ : Type}
    [Fintype γ] [Nonempty γ] (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y))
    (g : (Fin n₁ → X) → (Fin n₁ → Y) → ℝ)
    (msg₁ : π.Transcript → π.Pub → (Fin n₀ → X) → (Fin n₁ → Y) → γ)
    (decode : (π.Transcript × π.Pub × (Fin n₀ → X)) → γ → ℝ)
    (hdec : ∀ (c : π.Transcript × π.Pub × (Fin n₀ → X)) (y₁ : Fin n₁ → Y),
      (c, y₁) ∈ ((π.fullLaw (prodPMF μ n)).map fun ω ↦
        ((π.transcriptOf ω, ω.2.2.1, projLeft e ω.1), projRight e ω.2.1)).support →
      pmfExpect (conditionalSnd ((π.fullLaw (prodPMF μ n)).map fun ω ↦
        (((π.transcriptOf ω, ω.2.2.1, projLeft e ω.1), projRight e ω.2.1), ω)) (c, y₁))
        (fun ω ↦ g (projRight e ω.1) (projRight e ω.2.1)) =
      decode c (msg₁ c.1 c.2.1 c.2.2 y₁)) :
    (π.decompRight e μ msg₁).obsVar (prodPMF μ n₁) g =
      condVarMap (π.fullLaw (prodPMF μ n))
        (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, projLeft e ω.1, projRight e ω.2.1))
        (fun ω ↦ g (projRight e ω.1) (projRight e ω.2.1)) := by
  rw [obsVar_decompRight_eq,
    condVarMap_eq_of_expect_factored (π.fullLaw (prodPMF μ n))
      (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, projLeft e ω.1))
      (fun ω ↦ projRight e ω.2.1) (fun c y₁ ↦ msg₁ c.1 c.2.1 c.2.2 y₁) decode _ hdec]
  exact condVarMap_congr_obs (π.fullLaw (prodPMF μ n)) _ _
    (fun t : (π.Transcript × π.Pub × (Fin n₀ → X)) × (Fin n₁ → Y) ↦
      (t.1.1, t.1.2.1, t.1.2.2, t.2)) (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl) _

/-- Core variance superadditivity under the rectangle property:
`E[Var[g₀(X₀, Y₀) | M R X₀ Y₁]] + E[Var[g₁(X₁, Y₁) | M R X₀ Y₁]] ≤ Φ_obs(π @ (g₀ + g₁))`. -/
theorem condVarMap_split_add_le_obsVar [Fintype X] [Fintype Y] {n n₀ n₁ : ℕ}
    (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y)) (g : X → Y → ℝ) :
    condVarMap (π.fullLaw (prodPMF μ n))
        (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, projLeft e ω.1, projRight e ω.2.1))
        (fun ω ↦ sumFoldReal g (projLeft e ω.1) (projLeft e ω.2.1)) +
      condVarMap (π.fullLaw (prodPMF μ n))
        (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, projLeft e ω.1, projRight e ω.2.1))
        (fun ω ↦ sumFoldReal g (projRight e ω.1) (projRight e ω.2.1)) ≤
      π.obsVar (prodPMF μ n) (sumFoldReal g) := by
  set ν := π.fullLaw (prodPMF μ n)
  obtain ⟨F, G, hFG⟩ := rectangle_factorization_obs (e.trans (Equiv.sumComm _ _)) π μ
  have hadd := condVarMap_add_of_condIndep ν
    (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, projLeft e ω.1, projRight e ω.2.1))
    (fun ω ↦ projRight e ω.1) (fun ω ↦ projLeft e ω.2.1) F G hFG
    (fun c x₁ ↦ sumFoldReal g x₁ c.2.2.2) (fun c y₀ ↦ sumFoldReal g c.2.2.1 y₀)
  have hsum : condVarMap ν
      (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, projLeft e ω.1, projRight e ω.2.1))
      (fun ω ↦ sumFoldReal g (projLeft e ω.1) (projLeft e ω.2.1)) +
      condVarMap ν
      (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, projLeft e ω.1, projRight e ω.2.1))
      (fun ω ↦ sumFoldReal g (projRight e ω.1) (projRight e ω.2.1)) =
      condVarMap ν
      (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, projLeft e ω.1, projRight e ω.2.1))
      (fun ω ↦ sumFoldReal g ω.1 ω.2.1) := by
    dsimp only at hadd
    rw [add_comm, ← hadd]
    exact condVarMap_congr_fun ν _ (fun ω _ ↦ by rw [sumFoldReal_split e g ω.1 ω.2.1]; ring)
  rw [hsum, obsVar]
  exact condVarMap_le_of_comp ν
    (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, projLeft e ω.1, projRight e ω.2.1))
    (fun ω ↦ (π.transcriptOf ω, ω.2.2.1)) (fun t ↦ (t.1, t.2.1)) (fun _ _ ↦ rfl) _

/-- **Claim 4.3 (`clm:var_decomp`, `4-variance.tex:138-140`)**: linear decomposition of observer's
variances for exact communication of `Z₀` and `Z₁`. -/
theorem obsVar_decomp_exact_le [Fintype X] [Fintype Y] {n n₀ n₁ : ℕ} {γ : Type}
    [Fintype γ] [Nonempty γ] (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y)) (g : X → Y → ℝ)
    (msg₀ msg₁ : π.Transcript → π.Pub → (Fin n₀ → X) → (Fin n₁ → Y) → γ)
    (dec₀ : (π.Transcript × π.Pub × (Fin n₁ → Y)) → γ → ℝ)
    (dec₁ : (π.Transcript × π.Pub × (Fin n₀ → X)) → γ → ℝ)
    (hdec₀ : ∀ (c : π.Transcript × π.Pub × (Fin n₁ → Y)) (x₀ : Fin n₀ → X),
      (c, x₀) ∈ ((π.fullLaw (prodPMF μ n)).map fun ω ↦
        ((π.transcriptOf ω, ω.2.2.1, projRight e ω.2.1), projLeft e ω.1)).support →
      pmfExpect (conditionalSnd ((π.fullLaw (prodPMF μ n)).map fun ω ↦
        (((π.transcriptOf ω, ω.2.2.1, projRight e ω.2.1), projLeft e ω.1), ω)) (c, x₀))
        (fun ω ↦ sumFoldReal g (projLeft e ω.1) (projLeft e ω.2.1)) =
      dec₀ c (msg₀ c.1 c.2.1 x₀ c.2.2))
    (hdec₁ : ∀ (c : π.Transcript × π.Pub × (Fin n₀ → X)) (y₁ : Fin n₁ → Y),
      (c, y₁) ∈ ((π.fullLaw (prodPMF μ n)).map fun ω ↦
        ((π.transcriptOf ω, ω.2.2.1, projLeft e ω.1), projRight e ω.2.1)).support →
      pmfExpect (conditionalSnd ((π.fullLaw (prodPMF μ n)).map fun ω ↦
        (((π.transcriptOf ω, ω.2.2.1, projLeft e ω.1), projRight e ω.2.1), ω)) (c, y₁))
        (fun ω ↦ sumFoldReal g (projRight e ω.1) (projRight e ω.2.1)) =
      dec₁ c (msg₁ c.1 c.2.1 c.2.2 y₁)) :
    (π.decompLeft e μ msg₀).obsVar (prodPMF μ n₀) (sumFoldReal g) +
        (π.decompRight e μ msg₁).obsVar (prodPMF μ n₁) (sumFoldReal g) ≤
      π.obsVar (prodPMF μ n) (sumFoldReal g) := by
  rw [obsVar_decompLeft_exact e π μ (sumFoldReal g) msg₀ dec₀ hdec₀,
    obsVar_decompRight_exact e π μ (sumFoldReal g) msg₁ dec₁ hdec₁]
  exact condVarMap_split_add_le_obsVar e π μ g

/-- **One-step decomposition lemma** (`4-variance.tex:172-176`) for arbitrary split
`e : Fin n ≃ Fin n₀ ⊕ Fin n₁` and `[-d, d]`-bounded base function `g`. -/
theorem one_step_decomp_bounded [Fintype X] [Fintype Y] {n n₀ n₁ : ℕ}
    (hn : 1 ≤ n) (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y))
    {d Δ : ℝ} (hd : 0 < d) (hΔ0 : 0 < Δ) (hΔ1 : Δ < d ^ 2)
    (g : X → Y → ℝ) (hg : ∀ x y, |g x y| ≤ d) :
    ∃ (π₀ : CommProtocol (Fin n₀ → X) (Fin n₀ → Y) A)
      (π₁ : CommProtocol (Fin n₁ → X) (Fin n₁ → Y) A),
      π₀.infoCost (prodPMF μ n₀) + π₁.infoCost (prodPMF μ n₁) ≤
        π.infoCost (prodPMF μ n) + 28 + 8 * Real.logb 2 n + 4 * Real.logb 2 (d ^ 2 / Δ) ∧
      π₀.obsVar (prodPMF μ n₀) (sumFoldReal g) + π₁.obsVar (prodPMF μ n₁) (sumFoldReal g) ≤
        π.obsVar (prodPMF μ n) (sumFoldReal g) + Δ / 16 := by
  classical
  set ν := π.fullLaw (prodPMF μ n)
  set B : ℝ := (n : ℝ) * d
  set δ : ℝ := Δ / 32
  have hB : 0 ≤ B := by positivity
  have hδ : 0 < δ := by positivity
  let Z₀ : (π.Transcript × π.Pub × (Fin n₁ → Y)) × (Fin n₀ → X) → ℝ := fun cx ↦
    pmfExpect (conditionalSnd (ν.map fun ω ↦
      (((π.transcriptOf ω, ω.2.2.1, projRight e ω.2.1), projLeft e ω.1), ω)) cx)
      (fun ω ↦ sumFoldReal g (projLeft e ω.1) (projLeft e ω.2.1))
  let Z₁ : (π.Transcript × π.Pub × (Fin n₀ → X)) × (Fin n₁ → Y) → ℝ := fun cy ↦
    pmfExpect (conditionalSnd (ν.map fun ω ↦
      (((π.transcriptOf ω, ω.2.2.1, projLeft e ω.1), projRight e ω.2.1), ω)) cy)
      (fun ω ↦ sumFoldReal g (projRight e ω.1) (projRight e ω.2.1))
  let γ := Bool × Fin (roundBucketCount B δ)
  have hne : Nonempty γ := ⟨(false, ⟨0, Nat.succ_pos _⟩)⟩
  let msg₀ : π.Transcript → π.Pub → (Fin n₀ → X) → (Fin n₁ → Y) → γ :=
    fun m pub x₀ y₁ ↦ signRoundSq B δ (Z₀ ((m, pub, y₁), x₀))
  let msg₁ : π.Transcript → π.Pub → (Fin n₀ → X) → (Fin n₁ → Y) → γ :=
    fun m pub x₀ y₁ ↦ signRoundSq B δ (Z₁ ((m, pub, x₀), y₁))
  refine ⟨π.decompLeft e μ msg₀, π.decompRight e μ msg₁, ?_, ?_⟩
  · have hIC := infoCost_decompLeft_add_decompRight_le e π μ msg₀ msg₁
    have hcard : (Fintype.card γ : ℝ) ≤ 128 * (n : ℝ) ^ 2 * (d ^ 2 / Δ) := by
      have h1 : (Fintype.card γ : ℝ) = 2 * ((Nat.floor (B ^ 2 / δ) : ℝ) + 1) := by
        exact_mod_cast card_signRoundSq B δ
      have hfl : (Nat.floor (B ^ 2 / δ) : ℝ) ≤ B ^ 2 / δ := Nat.floor_le (by positivity)
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      have hrat : 1 ≤ (n : ℝ) ^ 2 * (d ^ 2 / Δ) := by
        have hdd : 1 ≤ d ^ 2 / Δ := (one_le_div hΔ0).mpr hΔ1.le
        have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        nlinarith
      have hBδ : B ^ 2 / δ = 32 * (n : ℝ) ^ 2 * (d ^ 2 / Δ) := by
        dsimp only [B, δ]; field_simp [hΔ0.ne']
      linarith
    have hcard_pos : (0 : ℝ) < Fintype.card γ := Nat.cast_pos.mpr Fintype.card_pos
    have hlog : Real.logb 2 (Fintype.card γ) ≤
        7 + 2 * Real.logb 2 n + Real.logb 2 (d ^ 2 / Δ) := by
      calc Real.logb 2 (Fintype.card γ)
          ≤ Real.logb 2 (128 * (n : ℝ) ^ 2 * (d ^ 2 / Δ)) :=
            Real.logb_le_logb_of_le one_lt_two hcard_pos hcard
        _ = Real.logb 2 128 + Real.logb 2 ((n : ℝ) ^ 2) + Real.logb 2 (d ^ 2 / Δ) := by
            rw [Real.logb_mul (by positivity) (by positivity),
              Real.logb_mul (by positivity) (by positivity)]
        _ = 7 + 2 * Real.logb 2 n + Real.logb 2 (d ^ 2 / Δ) := by
            have h128 : Real.logb 2 (128 : ℝ) = 7 := by
              rw [show (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) by norm_num, Real.logb_pow,
                Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
            rw [h128, Real.logb_pow]; norm_num
    linarith
  · have hcardE := Fintype.card_congr e
    simp only [Fintype.card_fin, Fintype.card_sum] at hcardE
    have hB₀ : ∀ ω : π.Outcome, |sumFoldReal g (projLeft e ω.1) (projLeft e ω.2.1)| ≤ B :=
      fun ω ↦ (abs_sumFoldReal_le g hg _ _).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hd.le)
    have hB₁ : ∀ ω : π.Outcome, |sumFoldReal g (projRight e ω.1) (projRight e ω.2.1)| ≤ B :=
      fun ω ↦ (abs_sumFoldReal_le g hg _ _).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hd.le)
    have hv₀ : (π.decompLeft e μ msg₀).obsVar (prodPMF μ n₀) (sumFoldReal g) ≤
        condVarMap ν (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, projLeft e ω.1, projRight e ω.2.1))
          (fun ω ↦ sumFoldReal g (projLeft e ω.1) (projLeft e ω.2.1)) + Δ / 32 := by
      rw [obsVar_decompLeft_eq]
      have hsq := condVarMap_signRoundSq_le ν
        (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, projRight e ω.2.1))
        (fun ω ↦ projLeft e ω.1)
        (fun ω ↦ sumFoldReal g (projLeft e ω.1) (projLeft e ω.2.1)) hB hδ hB₀
      refine hsq.trans (le_of_eq ?_)
      congr 1
      exact condVarMap_congr_obs ν _ _
        (fun t : (π.Transcript × π.Pub × (Fin n₁ → Y)) × (Fin n₀ → X) ↦
          (t.1.1, t.1.2.1, t.2, t.1.2.2)) (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl) _
    have hv₁ : (π.decompRight e μ msg₁).obsVar (prodPMF μ n₁) (sumFoldReal g) ≤
        condVarMap ν (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, projLeft e ω.1, projRight e ω.2.1))
          (fun ω ↦ sumFoldReal g (projRight e ω.1) (projRight e ω.2.1)) + Δ / 32 := by
      rw [obsVar_decompRight_eq]
      have hsq := condVarMap_signRoundSq_le ν
        (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, projLeft e ω.1))
        (fun ω ↦ projRight e ω.2.1)
        (fun ω ↦ sumFoldReal g (projRight e ω.1) (projRight e ω.2.1)) hB hδ hB₁
      refine hsq.trans (le_of_eq ?_)
      congr 1
      exact condVarMap_congr_obs ν _ _
        (fun t : (π.Transcript × π.Pub × (Fin n₀ → X)) × (Fin n₁ → Y) ↦
          (t.1.1, t.1.2.1, t.1.2.2, t.2)) (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl) _
    have hsplit : condVarMap ν
        (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, projLeft e ω.1, projRight e ω.2.1))
        (fun ω ↦ sumFoldReal g (projLeft e ω.1) (projLeft e ω.2.1)) +
        condVarMap ν
        (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, projLeft e ω.1, projRight e ω.2.1))
        (fun ω ↦ sumFoldReal g (projRight e ω.1) (projRight e ω.2.1)) ≤
        π.obsVar (prodPMF μ n) (sumFoldReal g) :=
      condVarMap_split_add_le_obsVar e π μ g
    linarith

/-- **One-step decomposition lemma** (`4-variance.tex:172-176`) for `{±1}`-valued `f`. -/
theorem one_step_decomp [Fintype X] [Fintype Y] {n n₀ n₁ : ℕ}
    (hn : 1 ≤ n) (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y))
    {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (f : X → Y → Bool) :
    ∃ (π₀ : CommProtocol (Fin n₀ → X) (Fin n₀ → Y) A)
      (π₁ : CommProtocol (Fin n₁ → X) (Fin n₁ → Y) A),
      π₀.infoCost (prodPMF μ n₀) + π₁.infoCost (prodPMF μ n₁) ≤
        π.infoCost (prodPMF μ n) + 28 + 8 * Real.logb 2 n + 4 * Real.logb 2 (1 / Δ) ∧
      π₀.obsVar (prodPMF μ n₀) (sumFold f) + π₁.obsVar (prodPMF μ n₁) (sumFold f) ≤
        π.obsVar (prodPMF μ n) (sumFold f) + Δ / 16 := by
  obtain ⟨π₀, π₁, h1, h2⟩ := one_step_decomp_bounded hn e π μ (d := 1) zero_lt_one hΔ0
    (by simpa using hΔ1) (fun x y ↦ sign (f x y)) (fun x y ↦ (abs_sign _).le)
  exact ⟨π₀, π₁, by simpa only [one_pow] using h1, h2⟩

/-! ### Recursive Binary Decomposition and Lemma 3.3 (`lem:main_lemma`) -/

/-- Pull a protocol on `Fin 1 → X`, `Fin 1 → Y` back to a single-coordinate protocol on `X`, `Y`. -/
@[expose] def uncurryOne (π : CommProtocol (Fin 1 → X) (Fin 1 → Y) A) : CommProtocol X Y A where
  rounds := π.rounds
  Msg := π.Msg
  Pub := π.Pub
  PrivA := π.PrivA
  PrivB := π.PrivB
  pubDist := π.pubDist
  privADist := π.privADist
  privBDist := π.privBDist
  speaker := π.speaker
  sendA t prev x := π.sendA t prev (fun _ ↦ x)
  sendB t prev y := π.sendB t prev (fun _ ↦ y)
  out m y := π.out m (fun _ ↦ y)

/-- `uncurryOne` preserves `infoCost` and `obsVar`. -/
private theorem uncurryOne_preserves [Fintype X] [Fintype Y]
    (π : CommProtocol (Fin 1 → X) (Fin 1 → Y) A) (μ : PMF (X × Y)) (g : X → Y → ℝ) :
    (uncurryOne π).infoCost μ = π.infoCost (prodPMF μ 1) ∧
      (uncurryOne π).obsVar μ g = π.obsVar (prodPMF μ 1) (sumFoldReal g) := by
  let eX : X ≃ (Fin 1 → X) := (Equiv.funUnique (Fin 1) X).symm
  let eY : Y ≃ (Fin 1 → Y) := (Equiv.funUnique (Fin 1) Y).symm
  let eO : (uncurryOne π).Outcome ≃ π.Outcome :=
    { toFun := fun ω ↦ (eX ω.1, eY ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2)
      invFun := fun ω ↦ (ω.1 0, ω.2.1 0, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun ω ↦ Prod.ext (funext fun i ↦ by fin_cases i; rfl)
        (Prod.ext (funext fun i ↦ by fin_cases i; rfl) rfl) }
  have hlaw : π.fullLaw (prodPMF μ 1) = ((uncurryOne π).fullLaw μ).map eO := by
    ext ω
    rcases ω with ⟨x, y, pub, ra, rb⟩
    rw [map_equiv_apply, π.fullLaw_apply, (uncurryOne π).fullLaw_apply, prodPMF_apply]
    simp only [Fin.prod_univ_one]; rfl
  have htr : ∀ ω : (uncurryOne π).Outcome,
      π.transcriptOf (eO ω) = (uncurryOne π).transcriptOf ω := fun ω ↦ by
    have h := ((uncurryOne π).transcript_eq_iff ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2
      ((uncurryOne π).transcriptOf ω)).mp rfl
    exact (π.transcript_eq_iff _ _ _ _ _ _).mpr ⟨fun t hsp ↦ h.1 t hsp, fun t hsp ↦ h.2 t hsp⟩
  constructor
  · rw [infoCost, infoCost, hlaw, PMF.map_comp, PMF.map_comp]
    let tr : (uncurryOne π).Outcome → (uncurryOne π).Transcript := fun ω ↦ π.transcriptOf (eO ω)
    set ν₀ := (uncurryOne π).fullLaw μ
    congr 1
    · change condMutualInfo (ν₀.map fun ω ↦
          ((ω.2.1, ω.2.2.1), ω.1, (uncurryOne π).transcriptOf ω)) =
        condMutualInfo (ν₀.map fun ω ↦ ((eY ω.2.1, ω.2.2.1), eX ω.1, tr ω))
      rw [condMutualInfo_map_congr_cond ν₀ (fun ω ↦ eX ω.1) tr
        (C := fun ω ↦ (ω.2.1, ω.2.2.1)) (C' := fun ω ↦ (eY ω.2.1, ω.2.2.1))
        (e := Prod.map eY id) (eY.injective.prodMap Function.injective_id) (fun _ _ ↦ rfl),
        condMutualInfo_map_congr ν₀ _ (fun ω ↦ eX ω.1) Function.injective_id
          (T := (uncurryOne π).transcriptOf) (T' := tr) (fun ω _ ↦ htr ω),
        condMutualInfo_map_symm ν₀ _ (fun ω ↦ eX ω.1),
        condMutualInfo_map_congr ν₀ _ (uncurryOne π).transcriptOf eX.injective
          (T := fun ω ↦ ω.1) (T' := fun ω ↦ eX ω.1) (fun _ _ ↦ rfl), condMutualInfo_map_symm]
    · change condMutualInfo (ν₀.map fun ω ↦
          ((ω.1, ω.2.2.1), ω.2.1, (uncurryOne π).transcriptOf ω)) =
        condMutualInfo (ν₀.map fun ω ↦ ((eX ω.1, ω.2.2.1), eY ω.2.1, tr ω))
      rw [condMutualInfo_map_congr_cond ν₀ (fun ω ↦ eY ω.2.1) tr
        (C := fun ω ↦ (ω.1, ω.2.2.1)) (C' := fun ω ↦ (eX ω.1, ω.2.2.1))
        (e := Prod.map eX id) (eX.injective.prodMap Function.injective_id) (fun _ _ ↦ rfl),
        condMutualInfo_map_congr ν₀ _ (fun ω ↦ eY ω.2.1) Function.injective_id
          (T := (uncurryOne π).transcriptOf) (T' := tr) (fun ω _ ↦ htr ω),
        condMutualInfo_map_symm ν₀ _ (fun ω ↦ eY ω.2.1),
        condMutualInfo_map_congr ν₀ _ (uncurryOne π).transcriptOf eY.injective
          (T := fun ω ↦ ω.2.1) (T' := fun ω ↦ eY ω.2.1) (fun _ _ ↦ rfl), condMutualInfo_map_symm]
  · rw [obsVar, obsVar, hlaw, condVarMap_map]
    refine (condVarMap_congr_obs ((uncurryOne π).fullLaw μ)
      (fun ω ↦ ((uncurryOne π).transcriptOf ω, ω.2.2.1))
      (fun ω ↦ (π.transcriptOf (eO ω), (eO ω).2.2.1)) id Function.injective_id
      (fun ω _ ↦ Prod.ext (htr ω) rfl) _).trans ?_
    exact condVarMap_congr_fun _ _ fun ω _ ↦ by simp [sumFoldReal, eO, eX, eY]

/-- Strong induction producing `n` single-coordinate subprotocols whose summed information cost
and observer's variance satisfy the exact recursive bounds. -/
private theorem direct_sum_family_bounded [Fintype X] [Fintype Y]
    (μ : PMF (X × Y)) {d Δ : ℝ} (hd : 0 < d) (hΔ0 : 0 < Δ) (hΔ1 : Δ < d ^ 2)
    (g : X → Y → ℝ) (hg : ∀ x y, |g x y| ≤ d) :
    ∀ n : ℕ, 1 ≤ n → ∀ (π : CommProtocol (Fin n → X) (Fin n → Y) A),
      ∃ η : Fin n → CommProtocol X Y A,
        (∑ i : Fin n, (η i).infoCost μ) ≤
          π.infoCost (prodPMF μ n) +
            ((n : ℝ) - 1) * (52 + 4 * Real.logb 2 (d ^ 2 / Δ)) - 8 * Real.logb 2 n ∧
        (∑ i : Fin n, (η i).obsVar μ g) ≤
          π.obsVar (prodPMF μ n) (sumFoldReal g) + ((n : ℝ) - 1) * (Δ / 16) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn π
    by_cases hn1 : n = 1
    · subst hn1
      refine ⟨fun _ ↦ uncurryOne π, ?_, ?_⟩
      · simp [(uncurryOne_preserves π μ g).1]
      · simp [(uncurryOne_preserves π μ g).2]
    · have hn2 : 2 ≤ n := by omega
      set n₀ : ℕ := n / 2
      set n₁ : ℕ := n - n₀
      have hn₀_pos : 1 ≤ n₀ := by omega
      have hn₁_pos : 1 ≤ n₁ := by omega
      have hn₀_lt : n₀ < n := by omega
      have hn₁_lt : n₁ < n := by omega
      have hsum : n₀ + n₁ = n := by omega
      let e : Fin n ≃ Fin n₀ ⊕ Fin n₁ := finSplitEquiv hsum
      obtain ⟨π₀, π₁, hIC_step, hV_step⟩ := one_step_decomp_bounded hn e π μ hd hΔ0 hΔ1 g hg
      obtain ⟨η₀, hIC₀, hV₀⟩ := ih n₀ hn₀_lt hn₀_pos π₀
      obtain ⟨η₁, hIC₁, hV₁⟩ := ih n₁ hn₁_lt hn₁_pos π₁
      let η : Fin n → CommProtocol X Y A := fun k ↦
        match e k with
        | .inl i => η₀ i
        | .inr j => η₁ j
      have hsumIC : ∑ k : Fin n, (η k).infoCost μ =
          (∑ i : Fin n₀, (η₀ i).infoCost μ) + ∑ j : Fin n₁, (η₁ j).infoCost μ := by
        rw [← Fintype.sum_equiv e.symm (fun ab ↦ (η (e.symm ab)).infoCost μ)
          (fun k ↦ (η k).infoCost μ) (fun _ ↦ by simp), Fintype.sum_sum_type]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by simp [η]
      have hsumV : ∑ k : Fin n, (η k).obsVar μ g =
          (∑ i : Fin n₀, (η₀ i).obsVar μ g) + ∑ j : Fin n₁, (η₁ j).obsVar μ g := by
        rw [← Fintype.sum_equiv e.symm (fun ab ↦ (η (e.symm ab)).obsVar μ g)
          (fun k ↦ (η k).obsVar μ g) (fun _ ↦ by simp), Fintype.sum_sum_type]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by simp [η]
      have hprod_ge : (n : ℝ) ^ 2 ≤ 8 * ((n₀ : ℝ) * (n₁ : ℝ)) := by
        have hnat : n * n ≤ 8 * (n₀ * n₁) := by
          have h1 : n - 1 ≤ 2 * n₀ := by omega
          have h2 : n ≤ 2 * n₁ := by omega
          have h3 : 2 * (n - 1) ≥ n := by omega
          have h4 : (n - 1) * n ≤ (2 * n₀) * (2 * n₁) := Nat.mul_le_mul h1 h2
          nlinarith
        exact_mod_cast (by simpa [sq] using hnat : n ^ 2 ≤ 8 * (n₀ * n₁))
      have hlog_prod : 2 * Real.logb 2 n - 3 ≤ Real.logb 2 n₀ + Real.logb 2 n₁ := by
        have hn₀R : (0 : ℝ) < n₀ := by positivity
        have hn₁R : (0 : ℝ) < n₁ := by positivity
        have hle := Real.logb_le_logb_of_le one_lt_two (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)
          hprod_ge
        rw [Real.logb_pow, Real.logb_mul (by norm_num) (by positivity),
          Real.logb_mul hn₀R.ne' hn₁R.ne'] at hle
        have h8 : Real.logb 2 (8 : ℝ) = 3 := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
        rw [h8] at hle; push_cast at hle; linarith
      have hcast_sum : (n₀ : ℝ) + (n₁ : ℝ) = (n : ℝ) := by exact_mod_cast hsum
      refine ⟨η, ?_, ?_⟩
      · rw [hsumIC]
        have halg : ((n₀ : ℝ) - 1) * (52 + 4 * Real.logb 2 (d ^ 2 / Δ)) +
            ((n₁ : ℝ) - 1) * (52 + 4 * Real.logb 2 (d ^ 2 / Δ)) =
            ((n : ℝ) - 2) * (52 + 4 * Real.logb 2 (d ^ 2 / Δ)) := by
          rw [← hcast_sum]; ring
        have halg2 : ((n : ℝ) - 2) * (52 + 4 * Real.logb 2 (d ^ 2 / Δ)) +
            (52 + 4 * Real.logb 2 (d ^ 2 / Δ)) =
            ((n : ℝ) - 1) * (52 + 4 * Real.logb 2 (d ^ 2 / Δ)) := by ring
        linarith
      · rw [hsumV]
        have halg : ((n₀ : ℝ) - 1) * (Δ / 16) + ((n₁ : ℝ) - 1) * (Δ / 16) + Δ / 16 =
            ((n : ℝ) - 1) * (Δ / 16) := by rw [← hcast_sum]; ring
        linarith

/-- **Lemma 3.3 (`lem:main_lemma`, `3x1_GapMAJ_pf_sketch.tex:35-45`)** in full `[-d, d]`-bounded
generality for arbitrary `n ≥ 1` and `Δ ∈ (0, d²)`. -/
theorem direct_sum_obsVar_bounded [Fintype X] [Fintype Y] {n : ℕ} (hn : 1 ≤ n)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y))
    {d Δ : ℝ} (hd : 0 < d) (hΔ0 : 0 < Δ) (hΔ1 : Δ < d ^ 2)
    (g : X → Y → ℝ) (hg : ∀ x y, |g x y| ≤ d) :
    ∃ η : CommProtocol X Y A,
      η.infoCost μ ≤ π.infoCost (prodPMF μ n) / n + 52 + 4 * Real.logb 2 (d ^ 2 / Δ) ∧
      η.obsVar μ g ≤ π.obsVar (prodPMF μ n) (sumFoldReal g) / n + Δ := by
  obtain ⟨⟨x₀, y₀⟩, _⟩ := μ.support_nonempty
  let _ : Nonempty X := ⟨x₀⟩
  let _ : Nonempty Y := ⟨y₀⟩
  obtain ⟨η, hIC, hV⟩ := direct_sum_family_bounded μ hd hΔ0 hΔ1 g hg n hn π
  have hnpos : 0 < n := Nat.pos_of_ne_zero (by omega)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
  refine ⟨mix hnpos η, ?_, ?_⟩
  · rw [infoCost_mix]
    have hlog_nonneg : 0 ≤ Real.logb 2 n :=
      Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr hn)
    have hL_nonneg : 0 ≤ 52 + 4 * Real.logb 2 (d ^ 2 / Δ) := by
      have : 0 ≤ Real.logb 2 (d ^ 2 / Δ) :=
        Real.logb_nonneg one_lt_two ((one_le_div hΔ0).mpr hΔ1.le)
      linarith
    have hnum : ∑ i : Fin n, (η i).infoCost μ ≤
        π.infoCost (prodPMF μ n) + (n : ℝ) * (52 + 4 * Real.logb 2 (d ^ 2 / Δ)) := by
      linarith
    calc (∑ i : Fin n, (η i).infoCost μ) / n
        ≤ (π.infoCost (prodPMF μ n) + (n : ℝ) * (52 + 4 * Real.logb 2 (d ^ 2 / Δ))) / n :=
          div_le_div_of_nonneg_right hnum hnR.le
      _ = π.infoCost (prodPMF μ n) / n + 52 + 4 * Real.logb 2 (d ^ 2 / Δ) := by
          field_simp [hnR.ne']; ring
  · rw [obsVar_mix]
    have hnum : ∑ i : Fin n, (η i).obsVar μ g ≤
        π.obsVar (prodPMF μ n) (sumFoldReal g) + (n : ℝ) * Δ := by nlinarith
    calc (∑ i : Fin n, (η i).obsVar μ g) / n
        ≤ (π.obsVar (prodPMF μ n) (sumFoldReal g) + (n : ℝ) * Δ) / n :=
          div_le_div_of_nonneg_right hnum hnR.le
      _ = π.obsVar (prodPMF μ n) (sumFoldReal g) / n + Δ := by field_simp [hnR.ne']

/-- **Lemma 3.3 (`lem:main_lemma`, `3x1_GapMAJ_pf_sketch.tex:35-40`)**: direct-sum theorem for
observer's variance and internal information cost of `{±1}`-valued `f` for arbitrary `n ≥ 1` and
`Δ ∈ (0, 1)`. -/
theorem direct_sum_obsVar [Fintype X] [Fintype Y] {n : ℕ} (hn : 1 ≤ n)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y))
    {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (f : X → Y → Bool) :
    ∃ η : CommProtocol X Y A,
      η.infoCost μ ≤ π.infoCost (prodPMF μ n) / n + 52 + 4 * Real.logb 2 (1 / Δ) ∧
      η.obsVar μ (fun x y ↦ sign (f x y)) ≤ π.obsVar (prodPMF μ n) (sumFold f) / n + Δ := by
  obtain ⟨η, h1, h2⟩ := direct_sum_obsVar_bounded hn π μ (d := 1) zero_lt_one hΔ0
    (by simpa using hΔ1) (fun x y ↦ sign (f x y)) (fun x y ↦ (abs_sign _).le)
  exact ⟨η, by simpa only [one_pow] using h1, h2⟩

/-! ### Theorem 1.1 (`thm:gap_majority`) and Corollary 1.3 (`cor:good_approx`) -/

/-- General gap-parameter version of **Theorem 1.1**: any protocol solving `GapMajRel f c` for
`c ∈ [0, 1/20]` with probability `≥ 0.99` over `μ^n` yields a single-instance observer-visible
protocol deciding `f` with probability `≥ 0.501` over `μ` and `IC(η) ≤ IC(π) / n + 82`. -/
theorem gap_majority_lemma_of_gap [Fintype X] [Fintype Y] {n : ℕ} (hn : 1 ≤ n)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 20)
    (f : X → Y → Bool) (μ : PMF (X × Y))
    (hbal : pmfExpect μ (fun xy ↦ sign (f xy.1 xy.2)) = 0)
    (π : CommProtocol (Fin n → X) (Fin n → Y) Bool)
    (hcorr : (99 / 100 : ℝ) ≤ π.successProb (prodPMF μ n) (GapMajRel f c)) :
    ∃ η : CommProtocol X Y Bool,
      η.IsObsOutput ∧
      (501 / 1000 : ℝ) ≤ η.successProb μ (fun x y a ↦ a = f x y) ∧
      η.infoCost μ ≤ π.infoCost (prodPMF μ n) / n + 82 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  let π' := π.appendOut
  have hvar : π'.obsVar (prodPMF μ n) (sumFold f) ≤ (99 / 100 : ℝ) * n := by
    rw [obsVar_appendOut]
    exact gapmaj_then_low_variance_general hc0 hc f μ hbal π hcorr
  have hIC' : π'.infoCost (prodPMF μ n) ≤ π.infoCost (prodPMF μ n) + 2 := by
    have h := π.infoCost_appendOut_le (prodPMF μ n)
    have h2 : Real.logb 2 (Fintype.card Bool : ℝ) = 1 := by
      rw [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]
    linarith
  obtain ⟨η₀, hIC₀, hV₀⟩ := direct_sum_obsVar hn π' μ
    (Δ := 8 / 1000) (by norm_num) (by norm_num) f
  let guess : η₀.Transcript × η₀.Pub → Bool :=
    mapBoolGuess (η₀.fullLaw μ) (fun ω ↦ (η₀.transcriptOf ω, ω.2.2.1)) (fun ω ↦ f ω.1 ω.2.1)
  let η : CommProtocol X Y Bool := η₀.withOut (fun m _ pub _ ↦ guess (m, pub))
  refine ⟨η, fun _ _ _ _ _ _ ↦ rfl, ?_, ?_⟩
  · have hV_le : η₀.obsVar μ (fun x y ↦ sign (f x y)) ≤ 998 / 1000 := by
      have hdiv : π'.obsVar (prodPMF μ n) (sumFold f) / n ≤ 99 / 100 :=
        (div_le_iff₀ hnR).mpr hvar
      linarith
    have hout : ∀ ω : η₀.Outcome, η.outOf ω = guess (η₀.transcriptOf ω, ω.2.2.1) := fun ω ↦
      congrArg (fun m ↦ guess (m, ω.2.2.1))
        (η₀.transcript_withOut (fun m _ pub _ ↦ guess (m, pub)) ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1
          ω.2.2.2.2)
    have herr_eq : η.errorProb μ (fun x y a ↦ a = f x y) =
        ((η₀.fullLaw μ).toOuterMeasure
          {ω | guess (η₀.transcriptOf ω, ω.2.2.1) ≠ f ω.1 ω.2.1}).toReal := by
      rw [CommProtocol.errorProb_eq_toOuterMeasure]
      congr 2
      ext ω
      exact (by rw [hout ω] : (¬η.outOf ω = f ω.1 ω.2.1) ↔
        guess (η₀.transcriptOf ω, ω.2.2.1) ≠ f ω.1 ω.2.1)
    have h2err : 2 * η.errorProb μ (fun x y a ↦ a = f x y) ≤
        η₀.obsVar μ (fun x y ↦ sign (f x y)) := by
      rw [herr_eq, obsVar_eq_condVarMap]
      exact two_mul_mapBoolGuess_error_le_condVar (η₀.fullLaw μ)
        (fun ω ↦ (η₀.transcriptOf ω, ω.2.2.1)) (fun ω ↦ f ω.1 ω.2.1)
    have herr_le : η.errorProb μ (fun x y a ↦ a = f x y) ≤ 499 / 1000 := by linarith
    have hsuc := (η.errorProb_le_iff_successProb_ge μ (fun x y a ↦ a = f x y) (499 / 1000)).mp
      herr_le
    linarith
  · rw [infoCost_withOut]
    have hlog125 : Real.logb 2 (1 / (8 / 1000 : ℝ)) ≤ 7 := by
      calc Real.logb 2 (1 / (8 / 1000 : ℝ))
          ≤ Real.logb 2 (128 : ℝ) :=
            Real.logb_le_logb_of_le one_lt_two (by norm_num) (by norm_num)
        _ = 7 := by
            rw [show (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) by norm_num, Real.logb_pow,
              Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
    have hdiv2 : (2 : ℝ) / n ≤ 2 := by
      rw [div_le_iff₀ hnR]
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      linarith
    have hIC_div : π'.infoCost (prodPMF μ n) / n ≤ π.infoCost (prodPMF μ n) / n + 2 := by
      calc π'.infoCost (prodPMF μ n) / n
          ≤ (π.infoCost (prodPMF μ n) + 2) / n := div_le_div_of_nonneg_right hIC' hnR.le
        _ = π.infoCost (prodPMF μ n) / n + 2 / n := add_div _ _ _
        _ ≤ π.infoCost (prodPMF μ n) / n + 2 := by linarith
    linarith

/-- **Theorem 1.1 (`thm:gap_majority`, `1x1-main_results.tex:16-19`)**: Gap-Majority Lemma for
unbounded-round communication protocols over any balanced distribution `μ`. -/
theorem gap_majority_lemma [Fintype X] [Fintype Y] {n : ℕ} (hn : 1 ≤ n)
    (f : X → Y → Bool) (μ : PMF (X × Y))
    (hbal : pmfExpect μ (fun xy ↦ sign (f xy.1 xy.2)) = 0)
    (π : CommProtocol (Fin n → X) (Fin n → Y) Bool)
    (hcorr : (99 / 100 : ℝ) ≤ π.successProb (prodPMF μ n) (GapMajRel f (1 / 100))) :
    ∃ η : CommProtocol X Y Bool,
      η.IsObsOutput ∧
      (501 / 1000 : ℝ) ≤ η.successProb μ (fun x y a ↦ a = f x y) ∧
      η.infoCost μ ≤ π.infoCost (prodPMF μ n) / n + 82 :=
  gap_majority_lemma_of_gap hn (by norm_num) (by norm_num) f μ hbal π hcorr

/-- Thresholding a `± 0.01 √n` approximation at `0` solves `GapMajRel f (2 / 100)` for `n ≥ 1`. -/
theorem approxSumRel_imp_gapMajRel {n : ℕ} (hn : 1 ≤ n) (f : X → Y → Bool)
    (x : Fin n → X) (y : Fin n → Y) (s : ℝ)
    (h : ApproxSumRel f (1 / 100) x y s) :
    GapMajRel f (2 / 100) x y (decide (0 ≤ s)) := by
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  rw [approxSumRel_iff, abs_le] at h
  refine ⟨fun hge ↦ decide_eq_true (by linarith), fun hle ↦ decide_eq_false (by linarith)⟩

/-- **Corollary 1.3 (`cor:good_approx`, `1x2-implications.tex:14-16`)**: any protocol computing a
`± 0.01 √n` additive approximation to `f^{+n}` with probability `≥ 0.99` over `μ^n` yields a
protocol deciding `f` with probability `≥ 0.501` over `μ` and `IC(η) ≤ IC(π) / n + 82`. -/
theorem good_approx_lemma [Fintype X] [Fintype Y] {n : ℕ} (hn : 1 ≤ n)
    (f : X → Y → Bool) (μ : PMF (X × Y))
    (hbal : pmfExpect μ (fun xy ↦ sign (f xy.1 xy.2)) = 0)
    (π : CommProtocol (Fin n → X) (Fin n → Y) ℝ)
    (hcorr : (99 / 100 : ℝ) ≤ π.successProb (prodPMF μ n) (ApproxSumRel f (1 / 100))) :
    ∃ η : CommProtocol X Y Bool,
      η.IsObsOutput ∧
      (501 / 1000 : ℝ) ≤ η.successProb μ (fun x y a ↦ a = f x y) ∧
      η.infoCost μ ≤ π.infoCost (prodPMF μ n) / n + 82 := by
  classical
  let πB : CommProtocol (Fin n → X) (Fin n → Y) Bool :=
    π.withOut (fun m y pub rb ↦ decide (0 ≤ π.out m y pub rb))
  have hout : ∀ ω : π.Outcome, πB.outOf ω = decide (0 ≤ π.outOf ω) := fun ω ↦
    congrArg (fun m ↦ decide (0 ≤ π.out m ω.2.1 ω.2.2.1 ω.2.2.2.2))
      (π.transcript_withOut (fun m y pub rb ↦ decide (0 ≤ π.out m y pub rb)) ω.1 ω.2.1 ω.2.2.1
        ω.2.2.2.1 ω.2.2.2.2)
  have hcorrB : (99 / 100 : ℝ) ≤ πB.successProb (prodPMF μ n) (GapMajRel f (2 / 100)) := by
    refine hcorr.trans ?_
    rw [successProb, successProb, toOuterMeasure_toReal_eq_sum_ite,
      toOuterMeasure_toReal_eq_sum_ite]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    have hmem : (ω ∈ {ω' : πB.Outcome | GapMajRel f (2 / 100) ω'.1 ω'.2.1 (πB.outOf ω')}) ↔
        GapMajRel f (2 / 100) ω.1 ω.2.1 (decide (0 ≤ π.outOf ω)) := by
      change GapMajRel f (2 / 100) ω.1 ω.2.1 (πB.outOf ω) ↔ _
      rw [hout ω]
    have hmem1 : (ω ∈ {ω' : π.Outcome | ApproxSumRel f (1 / 100) ω'.1 ω'.2.1 (π.outOf ω')}) ↔
        ApproxSumRel f (1 / 100) ω.1 ω.2.1 (π.outOf ω) := Iff.rfl
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (approxSumRel_imp_gapMajRel hn f ω.1 ω.2.1 (π.outOf ω) (hmem1.mp h1))
        (mt hmem.mpr h2)
    · rw [mul_zero, mul_one]; exact ENNReal.toReal_nonneg
    · exact le_rfl
  obtain ⟨η, hobs, hsuc, hIC⟩ := gap_majority_lemma_of_gap hn (by norm_num) (by norm_num) f μ hbal
    πB hcorrB
  rw [infoCost_withOut] at hIC
  exact ⟨η, hobs, hsuc, hIC⟩

end DirectSumProof

end Papers.arxiv_2607_07396
