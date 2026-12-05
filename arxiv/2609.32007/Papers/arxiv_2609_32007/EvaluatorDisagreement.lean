module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffroy Couteau, Nikolas Melissaris,
   Tamara Paris, "Interactive Proofs of Proximity for Model Evaluation", arXiv:2609.32007,
   https://arxiv.org/abs/2609.32007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32007.Protocol
public import PaperLib.Probability.Concentration.AdaptedBernoulli
public import PaperLib.Probability.Concentration.DiscreteDivergence
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Evaluator Disagreement Model and Robust / Banded Tree Descents (`arXiv:2609.32007`, §4.2 & App. A)

This module formalizes the finite-precision evaluator-disagreement model (§4.2.1), randomized
threshold score comparison (Eq. (1)), the robust binary-tree splitting descent (Lemma 4.14, §4.2.2),
and the banded leaf-test descent (Lemma A.1, Appendix A) of `arXiv:2609.32007` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `ScoreGrid`, `scoreVal`, `scoreMean`, `mismatchKappa`, `mismatchEta`: finite-precision score grid
  `S_K = {0, 1/K, ..., 1}`, distributional mean, discrepancy bound `κ = ρ + (1 - ρ) γ`, and
  verifier-visible separation `η = g - 2 κ`.
* `HasBoundedMismatch` (**Definition 4.12**),
  `MismatchInstance`, `mismatchDist`, `IsMismatchBBIPPWithErrors`, `IsMismatchBBIPP`,
  `GrayBoxScoreQuery`, `GrayBoxScoreAns`, `grayBoxScoreOracle`, `MismatchGBInstance`,
  `IsMismatchGBIPPWithErrors`, `IsMismatchGBIPP`.
* `fixed_mismatch_mean_le` (**Lemma 4.13**).
* `randScoreCmp`, `randScoreCmp_prob_eq` (**Equation (1)**).
* `DescentProver`, `honestDescentProver`, `runOneDescent`, `one_convex_descent`: unified balanced
  binary-tree partial-sum descent and stopped-excess martingale theorem.
* `one_robust_descent` (**Lemma 4.14**,
  `corrupted_queries.tex:150-216`).
* `one_banded_descent` (**Lemma A.1**, `banded_protocol.tex:14-61`).
-/

public section

namespace Papers.arxiv_2609_32007

open Finset PaperLib PaperLib.Probability
open scoped ENNReal

/-! ### Section 4.2.1: Evaluator-Disagreement Model, Definition 4.12, Lemma 4.13, and Eq. (1) -/

/-- Finite-precision score grid `S_K = {0, 1/K, ..., 1}` modeled by integer numerators
`Fin (K + 1)` (`corrupted_queries.tex:25-27`). The case `K = 1` recovers Boolean scores `{0, 1}`. -/
abbrev ScoreGrid (K : ℕ) : Type :=
  Fin (K + 1)

/-- Real value `(a : ℝ) / K ∈ [0, 1]` of a grid score `a : ScoreGrid K` (`K ≥ 1`). -/
@[expose]
noncomputable def scoreVal {K : ℕ} (a : ScoreGrid K) : ℝ :=
  (a.1 : ℝ) / (K : ℝ)

/-- Every grid score `a : ScoreGrid K` (`0 < K`) has `scoreVal a ∈ [0, 1]`. -/
theorem scoreVal_mem_Icc {K : ℕ} (hK : 0 < K) (a : ScoreGrid K) :
    scoreVal a ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by unfold scoreVal; positivity,
    (div_le_one (Nat.cast_pos.mpr hK)).mpr (Nat.cast_le.mpr (Nat.lt_succ_iff.mp a.2))⟩

/-- Pointwise discrepancy `|scoreVal a - scoreVal b|` lies in `[0, 1]` for `0 < K`. -/
theorem abs_scoreVal_sub_mem_Icc {K : ℕ} (hK : 0 < K) (a b : ScoreGrid K) :
    |scoreVal a - scoreVal b| ∈ Set.Icc (0 : ℝ) 1 := by
  have ha := scoreVal_mem_Icc hK a
  have hb := scoreVal_mem_Icc hK b
  exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩⟩

/-- Distributional mean score `μ_f = E_{X ~ D}[f(X)]` on a finite domain `X`
(`corrupted_queries.tex:30-32`). -/
@[expose]
noncomputable def scoreMean {X : Type*} [Fintype X] {K : ℕ} (D : PMF X) (f : X → ScoreGrid K) :
    ℝ :=
  ∑ x : X, (D x).toReal * scoreVal (f x)

/-- For `0 < K`, `scoreMean D f ∈ [0, 1]`. -/
theorem scoreMean_mem_Icc {X : Type*} [Fintype X] {K : ℕ} (hK : 0 < K) (D : PMF X)
    (f : X → ScoreGrid K) :
    scoreMean D f ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (scoreVal_mem_Icc hK (f x)).1,
    (sum_le_sum fun x _ ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
      (scoreVal_mem_Icc hK (f x)).2).trans_eq (pmf_sum_toReal D)⟩

/-- Mean discrepancy parameter `κ := ρ + (1 - ρ) γ` of Lemma 4.13 (`corrupted_queries.tex:64`). -/
@[expose]
def mismatchKappa (ρ γ : ℝ) : ℝ :=
  ρ + (1 - ρ) * γ

/-- Verifier-visible mean separation `η := g - 2 κ = (ε_f - ε_c) - 2 (ρ + (1 - ρ) γ)`
(`corrupted_queries.tex:94`). -/
@[expose]
def mismatchEta (ε_c ε_f ρ γ : ℝ) : ℝ :=
  toleranceGap ε_c ε_f - 2 * mismatchKappa ρ γ

/-- **Definition 4.12 (Bounded `(ρ, γ)`-Mismatch)** (`\label{def:fixed-score-mismatch}`,
`corrupted_queries.tex:34-42`): `(fP, fV)` has bounded `(ρ, γ)`-mismatch with respect to `D` if
there exists an exceptional set `B ⊆ X` with `D(B) ≤ ρ` and `|fP(x) - fV(x)| ≤ γ` for every
`x ∉ B` (with no restriction on `B`). -/
@[expose]
def HasBoundedMismatch {X : Type*} {K : ℕ} (D : PMF X) (fP fV : X → ScoreGrid K) (ρ γ : ℝ) :
    Prop :=
  ∃ B : Set X, (D.toOuterMeasure B).toReal ≤ ρ ∧
    ∀ x : X, x ∉ B → |scoreVal (fP x) - scoreVal (fV x)| ≤ γ

/-- Valid black-box evaluator-disagreement instance `(D, fP, fV)` satisfying Definition 4.12
(`corrupted_queries.tex:44-56`). -/
structure MismatchInstance (X : Type) (K : ℕ) (ρ γ : ℝ) where
  /-- Population distribution `D` over `X`. -/
  D : PMF X
  /-- Prover-side evaluation function `f_P : X → S_K` (whose mean is certified). -/
  fP : X → ScoreGrid K
  /-- Verifier-side evaluation function `f_V : X → S_K` (queried by the verifier). -/
  fV : X → ScoreGrid K
  /-- Promise that `(f_P, f_V)` has bounded `(ρ, γ)`-mismatch with respect to `D`. -/
  hmis : HasBoundedMismatch D fP fV ρ γ

/-- Problem-specific distance `Δ_mis((D, fP, fV), σ) := |μ_P - σ|` (`corrupted_queries.tex:53-55`).
-/
@[expose]
noncomputable def mismatchDist {X : Type} [Fintype X] {K : ℕ} {ρ γ : ℝ}
    (inst : MismatchInstance X K ρ γ) (σ : ℝ) : ℝ :=
  |scoreMean inst.D inst.fP - σ|

/-- Black-box `(ε_c, ε_f)`-IPP with errors `(δ_c, δ_s)` for evaluator-disagreement verification:
verifier samples from `D` and queries `f_V`, honest prover queries `f_P`, soundness holds against
arbitrary adaptive cheating provers (`corrupted_queries.tex:46-56`). -/
@[expose]
def IsMismatchBBIPPWithErrors (X : Type) [Fintype X] (K : ℕ) (ρ γ σ ε_c ε_f δ_c δ_s : ℝ)
    (P : OracleProtocol X (ScoreGrid K) X (ScoreGrid K) X) : Prop :=
  IsTolerantIPPWithErrors (fun inst : MismatchInstance X K ρ γ ↦ mismatchDist inst σ)
    (fun inst ↦ inst.fV) (fun inst ↦ inst.fP) (fun inst ↦ inst.D) ε_c ε_f δ_c δ_s P

/-- Standard `(2/3, 1/3)` black-box `(ε_c, ε_f)`-IPP for evaluator disagreement. -/
@[expose]
def IsMismatchBBIPP (X : Type) [Fintype X] (K : ℕ) (ρ γ σ ε_c ε_f : ℝ)
    (P : OracleProtocol X (ScoreGrid K) X (ScoreGrid K) X) : Prop :=
  IsMismatchBBIPPWithErrors X K ρ γ σ ε_c ε_f (1 / 3) (1 / 3) P

/-- Gray-box score oracle answer type returning either a generated point `X` or a score
`ScoreGrid K` (`corrupted_queries.tex:438-463`). -/
inductive GrayBoxScoreAns (X : Type) (K : ℕ) : Type
  /-- Output `G(r) : X` of a chosen-randomness call to `G`. -/
  | pt (x : X) : GrayBoxScoreAns X K
  /-- Score `f(x) : ScoreGrid K` returned by an evaluator query. -/
  | score (s : ScoreGrid K) : GrayBoxScoreAns X K

/-- Combined gray-box score oracle answering `.gen r` with `G r` and `.eval x` with `f x`. -/
@[expose]
def grayBoxScoreOracle {R K : ℕ} {X : Type} (G : (Fin R → Bool) → X) (f : X → ScoreGrid K) :
    GrayBoxQuery R X → GrayBoxScoreAns X K
  | .inl r => .pt (G r)
  | .inr x => .score (f x)

/-- Valid gray-box evaluator-disagreement instance `(D, G, fP, fV)`. -/
structure MismatchGBInstance (R : ℕ) (X : Type) (K : ℕ) (ρ γ : ℝ) where
  /-- Underlying population distribution `D` over `X`. -/
  D : PMF X
  /-- `R`-bit chosen-randomness sampler `G` satisfying `G(U_R) = D`. -/
  G : (Fin R → Bool) → X
  /-- Proof that `G` pushes `U_R` forward to `D`. -/
  hG : IsGrayBoxSampler R D G
  /-- Prover-side evaluation function `f_P : X → S_K`. -/
  fP : X → ScoreGrid K
  /-- Verifier-side evaluation function `f_V : X → S_K`. -/
  fV : X → ScoreGrid K
  /-- Bounded `(ρ, γ)`-mismatch promise under `D`. -/
  hmis : HasBoundedMismatch D fP fV ρ γ

/-- Gray-box `(ε_c, ε_f)`-IPP with errors `(δ_c, δ_s)` for evaluator disagreement. -/
@[expose]
def IsMismatchGBIPPWithErrors (R : ℕ) (X : Type) [Fintype X] (K : ℕ) (ρ γ σ ε_c ε_f δ_c δ_s : ℝ)
    (P : OracleProtocol (GrayBoxQuery R X) (GrayBoxScoreAns X K)
      (GrayBoxQuery R X) (GrayBoxScoreAns X K) PUnit) : Prop :=
  IsTolerantIPPWithErrors
    (fun inst : MismatchGBInstance R X K ρ γ ↦ |scoreMean inst.D inst.fP - σ|)
    (fun inst ↦ grayBoxScoreOracle inst.G inst.fV)
    (fun inst ↦ grayBoxScoreOracle inst.G inst.fP)
    (fun _ ↦ unitPMF) ε_c ε_f δ_c δ_s P

/-- **Lemma 4.13 (Mean Discrepancy under Bounded `(ρ, γ)`-Mismatch)**
(`\label{lem:fixed-mismatch-mean}`, `corrupted_queries.tex:60-87`): if `(fP, fV)` has bounded
`(ρ, γ)`-mismatch with respect to `D` (`γ ∈ [0, 1]`, `K ≥ 1`), then
`E_{X ~ D}[|fP(X) - fV(X)|] ≤ κ` and `|μ_P - μ_V| ≤ κ`, where `κ = ρ + (1 - ρ) γ`. -/
theorem fixed_mismatch_mean_le {X : Type*} [Fintype X] {K : ℕ} (hK : 0 < K)
    {D : PMF X} {fP fV : X → ScoreGrid K} {ρ γ : ℝ} (hγ1 : γ ≤ 1)
    (hmis : HasBoundedMismatch D fP fV ρ γ) :
    ∑ x : X, (D x).toReal * |scoreVal (fP x) - scoreVal (fV x)| ≤ mismatchKappa ρ γ ∧
      |scoreMean D fP - scoreMean D fV| ≤ mismatchKappa ρ γ := by
  classical
  obtain ⟨B, hDB, hoff⟩ := hmis
  have hl1 : ∑ x : X, (D x).toReal * |scoreVal (fP x) - scoreVal (fV x)| ≤ mismatchKappa ρ γ := by
    have hpt : ∀ x : X, |scoreVal (fP x) - scoreVal (fV x)| ≤
        γ + (1 - γ) * (if x ∈ B then 1 else 0) := fun x ↦ by
      by_cases hx : x ∈ B
      · simp only [hx, ↓reduceIte, mul_one, add_sub_cancel]
        exact (abs_scoreVal_sub_mem_Icc hK (fP x) (fV x)).2
      · simp only [hx, ↓reduceIte, mul_zero, add_zero]
        exact hoff x hx
    have hsum : ∑ x : X, (D x).toReal * (γ + (1 - γ) * (if x ∈ B then 1 else 0)) =
        γ + (1 - γ) * (D.toOuterMeasure B).toReal := by
      have hexp : ∀ x : X, (D x).toReal * (γ + (1 - γ) * (if x ∈ B then 1 else 0)) =
          (D x).toReal * γ + (1 - γ) * ((D x).toReal * if x ∈ B then 1 else 0) := fun x ↦ by ring
      simp_rw [hexp]
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, pmf_sum_toReal, one_mul]
      congr 2; rw [pmf_prob_eq_sum]
    calc ∑ x : X, (D x).toReal * |scoreVal (fP x) - scoreVal (fV x)|
        ≤ ∑ x : X, (D x).toReal * (γ + (1 - γ) * (if x ∈ B then 1 else 0)) :=
          sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpt x) ENNReal.toReal_nonneg
      _ = γ + (1 - γ) * (D.toOuterMeasure B).toReal := hsum
      _ ≤ γ + (1 - γ) * ρ :=
          add_le_add_right (mul_le_mul_of_nonneg_left hDB (by linarith)) γ
      _ = mismatchKappa ρ γ := by unfold mismatchKappa; ring
  refine ⟨hl1, ?_⟩
  have hdiff : scoreMean D fP - scoreMean D fV =
      ∑ x : X, (D x).toReal * (scoreVal (fP x) - scoreVal (fV x)) := by
    unfold scoreMean; rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [hdiff]
  refine ((abs_sum_le_sum_abs _ _).trans (le_of_eq <| sum_congr rfl fun x _ ↦ ?_)).trans hl1
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]

/-- Parameter consequence of `η = g - 2 κ > 0` (`banded_protocol.tex:136-140`): when
`0 ≤ ε_c < ε_f ≤ 1`, `ρ, γ ∈ [0, 1]`, and `η > 0`, we automatically have `κ < 1 / 2`,
`ρ < 1 / 2`, `γ < 1 / 2` (so `1 / 2 < 1 - γ`), and `ρ + η ≤ g ≤ 1`. -/
theorem mismatchEta_pos_bounds {ε_c ε_f ρ γ : ℝ} (hεc : 0 ≤ ε_c) (hεf : ε_f ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ) (hη : 0 < mismatchEta ε_c ε_f ρ γ) :
    toleranceGap ε_c ε_f ≤ 1 ∧
      mismatchKappa ρ γ < toleranceGap ε_c ε_f / 2 ∧
      ρ < 1 / 2 ∧ γ < 1 / 2 ∧ 1 / 2 < 1 - γ ∧
      ρ + mismatchEta ε_c ε_f ρ γ ≤ toleranceGap ε_c ε_f := by
  have hg1 : toleranceGap ε_c ε_f ≤ 1 := toleranceGap_le_one hεc hεf
  have hκ_lt : mismatchKappa ρ γ < toleranceGap ε_c ε_f / 2 := by unfold mismatchEta at hη; linarith
  have h1ργ : 0 ≤ (1 - ρ) * γ := mul_nonneg (by linarith) hγ0
  have hρ_lt : ρ < 1 / 2 := by unfold mismatchKappa at hκ_lt; linarith
  have h1ρ : 1 / 2 < 1 - ρ := by linarith
  have hγ_lt : γ < 1 / 2 := by
    have h1 : (1 - ρ) * γ < 1 / 2 - ρ := by unfold mismatchKappa at hκ_lt; linarith
    nlinarith
  have hρη : ρ + mismatchEta ε_c ε_f ρ γ ≤ toleranceGap ε_c ε_f := by
    unfold mismatchEta mismatchKappa; linarith
  exact ⟨hg1, hκ_lt, hρ_lt, hγ_lt, by linarith, hρη⟩

/-- Randomized threshold comparison `C_K(a, b; U) = 1[1[U ≤ K a] ≠ 1[U ≤ K b]]` of two grid scores
`a, b : ScoreGrid K` using `u : Fin K` (representing `U = u.1 + 1 ∈ {1, ..., K}`, so `U ≤ K a` iff
`u.1 < a.1`; `corrupted_queries.tex:100-112`). -/
@[expose]
def randScoreCmp {K : ℕ} (a b : ScoreGrid K) (u : Fin K) : Bool :=
  decide (decide (u.1 < a.1) ≠ decide (u.1 < b.1))

/-- **Equation (1) (Exact Unbiasedness of Randomized Threshold Score Comparison)**
(`\label{eq:randomized-score-comparison}`, `corrupted_queries.tex:114-117`): for every `K ≥ 1` and
`a, b ∈ S_K`, `Pr_{U ← [K]}[C_K(a, b; U) = 1] = |a - b|`. -/
theorem randScoreCmp_prob_eq {K : ℕ} (hK : 0 < K) (a b : ScoreGrid K) :
    let _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    ((Cslib.Probability.PMF.uniformOfFintype (Fin K)).toOuterMeasure
      {u : Fin K | randScoreCmp a b u = true}).toReal = |scoreVal a - scoreVal b| := by
  intro _
  rw [pmf_prob_eq_sum]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Set.mem_ofPred_eq, inv_mul_eq_div, ← sum_div]
  have hsb : (∑ i : Fin K, if randScoreCmp a b i = true then (1 : ℝ) else 0) =
      (#(univ.filter fun u : Fin K ↦ randScoreCmp a b u = true) : ℝ) :=
    (sum_filter (p := fun u : Fin K ↦ randScoreCmp a b u = true) (s := univ)
      (fun _ ↦ (1 : ℝ))).symm.trans (by simp)
  rw [show (∑ i : Fin K,
        @ite ℝ (randScoreCmp a b i = true) (Classical.propDecidable _) 1 0) =
      (#(univ.filter fun u : Fin K ↦ randScoreCmp a b u = true) : ℝ) from
    (sum_congr rfl fun i _ ↦ by by_cases hi : randScoreCmp a b i = true <;> simp [hi]).trans hsb]
  have hcard : ∀ x y : ScoreGrid K, x.1 ≤ y.1 →
      #(univ.filter fun u : Fin K ↦ randScoreCmp x y u = true) = y.1 - x.1 := by
    intro x y hxy
    have hyK : y.1 ≤ K := Nat.lt_succ_iff.mp y.2
    calc #(univ.filter fun u : Fin K ↦ randScoreCmp x y u = true)
        = #(Finset.Ico x.1 y.1) :=
          card_bij (fun u _ ↦ u.1)
            (fun u hu ↦ by
              have h := (mem_filter.mp hu).2
              simp only [randScoreCmp, decide_eq_true_eq] at h
              rw [mem_Ico]
              by_cases h1 : u.1 < x.1
              · have h2 : u.1 < y.1 := lt_of_lt_of_le h1 hxy
                simp [h1, h2] at h
              · by_cases h2 : u.1 < y.1
                · exact ⟨by omega, h2⟩
                · simp [h1, h2] at h)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun i hi ↦ by
              obtain ⟨h1, h2⟩ := mem_Ico.mp hi
              refine ⟨⟨i, lt_of_lt_of_le h2 hyK⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
              have hn1 : ¬ (i < x.1) := by omega
              simp [randScoreCmp, hn1, h2])
      _ = y.1 - x.1 := Nat.card_Ico x.1 y.1
  unfold scoreVal
  rw [← sub_div, abs_div, show |(K : ℝ)| = (K : ℝ) from abs_of_pos (Nat.cast_pos.mpr hK)]
  congr 1
  rcases le_total a.1 b.1 with hab | hba
  · rw [hcard a b hab, Nat.cast_sub hab, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hab))]
  · have hsym : (univ.filter fun u : Fin K ↦ randScoreCmp a b u = true) =
        univ.filter fun u : Fin K ↦ randScoreCmp b a u = true := by
      ext u; simp [randScoreCmp, iff_comm]
    rw [hsym, hcard b a hba, Nat.cast_sub hba,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hba))]

/-! ### Section 4.2.2 & Appendix A: Unified Binary-Tree Descent (Lemmas 4.14 and A.1) -/

/-- Exact integer score sum `∑_{j ∈ [lo, lo + len)} (v j).1` over a slice `[lo, lo + len)` of
`v : Fin m → ScoreGrid K`. -/
def intervalScoreSum {m K : ℕ} (v : Fin m → ScoreGrid K) (lo len : ℕ) : ℕ :=
  ∑ j ∈ univ.filter (fun j : Fin m ↦ lo ≤ j.1 ∧ j.1 < lo + len), (v j).1

/-- `intervalScoreSum v lo len ≤ K * len`. -/
theorem intervalScoreSum_le {m K : ℕ} (v : Fin m → ScoreGrid K) (lo len : ℕ) :
    intervalScoreSum v lo len ≤ K * len := by
  have hcard : #(univ.filter fun j : Fin m ↦ lo ≤ j.1 ∧ j.1 < lo + len) ≤ len :=
    (card_le_card_of_injOn Fin.val (fun j hj ↦ mem_Ico.mpr (mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq (by simp)
  calc intervalScoreSum v lo len
      ≤ ∑ _j ∈ univ.filter (fun j : Fin m ↦ lo ≤ j.1 ∧ j.1 < lo + len), K :=
        sum_le_sum fun j _ ↦ Nat.lt_succ_iff.mp (v j).2
    _ = #(univ.filter fun j : Fin m ↦ lo ≤ j.1 ∧ j.1 < lo + len) * K := by
        rw [sum_const, smul_eq_mul]
    _ ≤ len * K := Nat.mul_le_mul_right K hcard
    _ = K * len := mul_comm _ _

/-- Full-range score sum `intervalScoreSum v 0 m = ∑ j : Fin m, (v j).1`. -/
@[simp]
theorem intervalScoreSum_full {m K : ℕ} (v : Fin m → ScoreGrid K) :
    intervalScoreSum v 0 m = ∑ j : Fin m, (v j).1 := by
  unfold intervalScoreSum
  have : univ.filter (fun j : Fin m ↦ 0 ≤ j.1 ∧ j.1 < 0 + m) = univ := by ext j; simp
  rw [this]

/-- Singleton score sum `intervalScoreSum v lo 1 = (v ⟨lo, hlo⟩).1`. -/
theorem intervalScoreSum_one {m K : ℕ} (v : Fin m → ScoreGrid K) {lo : ℕ} (hlo : lo < m) :
    intervalScoreSum v lo 1 = (v ⟨lo, hlo⟩).1 := by
  unfold intervalScoreSum
  have : univ.filter (fun j : Fin m ↦ lo ≤ j.1 ∧ j.1 < lo + 1) = {⟨lo, hlo⟩} := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ Fin.ext (by dsimp; omega), fun h ↦ by subst h; dsimp; exact ⟨le_rfl,
      by omega⟩⟩
  rw [this, sum_singleton]

/-- Balanced splitting identity for `intervalScoreSum`. -/
theorem intervalScoreSum_split {m K : ℕ} (v : Fin m → ScoreGrid K) (lo len split : ℕ)
    (hs : split ≤ len) :
    intervalScoreSum v lo len =
      intervalScoreSum v lo split + intervalScoreSum v (lo + split) (len - split) := by
  unfold intervalScoreSum
  have hdisj : Disjoint (univ.filter fun j : Fin m ↦ lo ≤ j.1 ∧ j.1 < lo + split)
      (univ.filter fun j : Fin m ↦ lo + split ≤ j.1 ∧ j.1 < lo + split + (len - split)) :=
    disjoint_left.mpr fun j h1 h2 ↦ by
      have a := (mem_filter.mp h1).2; have b := (mem_filter.mp h2).2; omega
  rw [← sum_union hdisj]
  congr 1; ext j; simp only [mem_filter, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hlt : j.1 < lo + split
    · exact Or.inl ⟨h1, hlt⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by omega, by omega⟩

/-- Check whether child claims `(cL, cR)` form a valid range- and sum-consistent split of interval
claim `c` on an interval of length `len` (`corrupted_queries.tex:141-143`). -/
@[expose]
def validScoreSplit (K len c cL cR : ℕ) : Bool :=
  let half := len / 2
  let rlen := len - half
  decide (cL ≤ K * half ∧ cR ≤ K * rlen ∧ cL + cR = c)

/-- Weighted binary coin returning `true` (left child, length `len / 2`) with probability
`(len / 2) / len` and `false` (right child, length `len - len / 2`) with probability
`(len - len / 2) / len`. -/
noncomputable def splitDirPMF (len : ℕ) (hlen : 0 < len) : PMF Bool :=
  let _ : Nonempty (Fin len) := ⟨⟨0, hlen⟩⟩
  (Cslib.Probability.PMF.uniformOfFintype (Fin len)).map fun u ↦ decide (u.1 < len / 2)

/-- Exact branch probabilities of `splitDirPMF len hlen`. -/
theorem splitDirPMF_apply (len : ℕ) (hlen : 0 < len) :
    ((splitDirPMF len hlen) true).toReal = ((len / 2 : ℕ) : ℝ) / (len : ℝ) ∧
      ((splitDirPMF len hlen) false).toReal = ((len - len / 2 : ℕ) : ℝ) / (len : ℝ) := by
  let _ : Nonempty (Fin len) := ⟨⟨0, hlen⟩⟩
  have htr : ((splitDirPMF len hlen) true).toReal = ((len / 2 : ℕ) : ℝ) / (len : ℝ) := by
    rw [splitDirPMF, pmf_bool_true_eq_outerMeasure, PMF.toOuterMeasure_map_apply, pmf_prob_eq_sum]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq,
      inv_mul_eq_div, ← sum_div]
    congr 1
    have hsb : (∑ i : Fin len, if i.1 < len / 2 then (1 : ℝ) else 0) =
        (#(univ.filter fun u : Fin len ↦ u.1 < len / 2) : ℝ) :=
      (sum_filter (p := fun u : Fin len ↦ u.1 < len / 2) (s := univ)
        (fun _ ↦ (1 : ℝ))).symm.trans (by rw [sum_const, nsmul_eq_mul, mul_one])
    refine ((sum_congr rfl fun i _ ↦ by
      by_cases hi : i.1 < len / 2 <;> simp [hi]).trans hsb).trans ?_
    norm_cast
    calc #(univ.filter fun u : Fin len ↦ u.1 < len / 2) = #(Finset.range (len / 2)) :=
        card_bij (fun u _ ↦ u.1) (fun u hu ↦ mem_range.mpr (mem_filter.mp hu).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun i hi ↦ ⟨⟨i, lt_of_lt_of_le (mem_range.mp hi) (Nat.div_le_self len 2)⟩,
            mem_filter.mpr ⟨mem_univ _, mem_range.mp hi⟩, rfl⟩)
      _ = len / 2 := card_range _
  refine ⟨htr, ?_⟩
  have hsum := pmf_sum_toReal (splitDirPMF len hlen)
  rw [Fintype.sum_bool, htr] at hsum
  have hlen_pos : (0 : ℝ) < (len : ℝ) := Nat.cast_pos.mpr hlen
  have hsub : ((len - len / 2 : ℕ) : ℝ) / (len : ℝ) = 1 - ((len / 2 : ℕ) : ℝ) / (len : ℝ) := by
    rw [Nat.cast_sub (Nat.div_le_self len 2)]; field_simp
  linarith

/-- General randomized adaptive prover strategy for a single depth-`d` binary-tree descent:
maintains arbitrary state `S` and, at each step before learning the verifier's chosen branch, emits
a distribution over child sum claims `(cL, cR) : ℕ × ℕ` together with its updated state
(conditioned on the previous branch bit `prevDir`). -/
structure DescentProver (d : ℕ) where
  /-- Arbitrary internal prover state type (capturing prior transcript and private coins). -/
  State : Type
  /-- Initial state distribution (arbitrary distribution conditioned on prior transcript). -/
  init : PMF State
  /-- Adaptive child-claim response `(cL, cR, nextState)` at level `k : Fin d`. -/
  split : Fin d → State → Bool → PMF ((ℕ × ℕ) × State)

/-- Designated honest partial-sum prover for a fixed score vector `p : Fin m → ScoreGrid K`:
tracks the current interval `(lo, len)` and deterministically reports exact child sums
`(intervalScoreSum p lo (len / 2), intervalScoreSum p (lo + len / 2) (len - len / 2))`. -/
@[expose]
noncomputable def honestDescentProver {m K : ℕ} (d : ℕ) (p : Fin m → ScoreGrid K) :
    DescentProver d where
  State := ℕ × ℕ
  init := PMF.pure (0, m)
  split := fun k st prevDir ↦
    let cur : ℕ × ℕ :=
      if k.1 = 0 then st
      else if 2 ≤ st.2 then
        if prevDir then (st.1, st.2 / 2) else (st.1 + st.2 / 2, st.2 - st.2 / 2)
      else st
    let half := cur.2 / 2
    let rlen := cur.2 - half
    PMF.pure ((intervalScoreSum p cur.1 half, intervalScoreSum p (cur.1 + half) rlen), cur)

/-- Execute a single binary-tree descent from level `idx` on interval `[lo, lo + len)` with claimed
integer sum `c`, returning `(ok, flag, finalProverState)` where `ok = false` means a range or
additivity check failed (in which case `flag = true`), and `ok = true` means a singleton leaf `{J}`
was reached with valid claim `a : ScoreGrid K` and `flag ~ leafFlag a (v J)`. -/
@[expose]
noncomputable def descentFrom {m K d : ℕ} (v : Fin m → ScoreGrid K)
    (leafFlag : ScoreGrid K → ScoreGrid K → PMF Bool) (C : DescentProver d) :
    ℕ → ℕ → ℕ → ℕ → Bool → C.State → PMF (Bool × Bool × C.State)
  | idx, lo, len, c, prevDir, sc =>
    if hlt : idx < d then
      (C.split ⟨idx, hlt⟩ sc prevDir).bind fun ⟨⟨cL, cR⟩, sc'⟩ ↦
        if h2 : 2 ≤ len then
          if validScoreSplit K len c cL cR then
            (splitDirPMF len (by omega)).bind fun dir ↦
              if dir then descentFrom v leafFlag C (idx + 1) lo (len / 2) cL true sc'
              else descentFrom v leafFlag C (idx + 1) (lo + len / 2) (len - len / 2) cR false sc'
          else
            PMF.pure (false, true, sc')
        else
          descentFrom v leafFlag C (idx + 1) lo len c true sc'
    else
      if hleaf : lo < m ∧ c ≤ K then
        (leafFlag ⟨c, Nat.lt_succ_of_le hleaf.2⟩ (v ⟨lo, hleaf.1⟩)).map fun z ↦ (true, z, sc)
      else
        PMF.pure (false, true, sc)
termination_by idx => d - idx

/-- Execute a complete binary-tree descent of depth `⌈log₂ m⌉` rooted at `[0, m)` with claimed
integer score sum `W`, returning the relaxed flag `Z : Bool` (`Z = true` on inconsistent splits or
leaf flag `true`; `corrupted_queries.tex:145-156`). -/
noncomputable def runOneDescent {m K : ℕ} (v : Fin m → ScoreGrid K)
    (leafFlag : ScoreGrid K → ScoreGrid K → PMF Bool) (W : ℕ)
    (C : DescentProver (Nat.clog 2 m)) : PMF Bool :=
  C.init.bind fun sc₀ ↦
    (descentFrom v leafFlag C 0 0 m W true sc₀).map fun res ↦ res.2.1

/-- **Unified Stopped-Excess Martingale Theorem for One Binary-Tree Descent**: for any convex,
monotone-nondecreasing lower bound `ϕ : ℝ → ℝ` on `[0, 1]` satisfying `0 ≤ ϕ 0` and `ϕ 1 ≤ 1`, if
`(leafFlag a b true).toReal ≥ ϕ |scoreVal a - scoreVal b|` for all `a, b ∈ S_K`, then:
1. Against *every* adaptive prover `C`, for every `W ≤ K * m`,
   `Pr[Z = true] ≥ ϕ |(W / K) / m - (1 / m) ∑_j scoreVal (v j)|` (and `ok = false → Z = true`).
2. Against `honestDescentProver` on `p : Fin m → ScoreGrid K` with `W = ∑_j (p j).1`, every split
   passes (`ok = true` a.s.) and `Pr[Z = true] = (1 / m) ∑_j Pr[leafFlag (p j) (v j) = true]`. -/
theorem one_convex_descent {m K : ℕ} (hm : 0 < m) (hK : 0 < K) (v : Fin m → ScoreGrid K)
    (leafFlag : ScoreGrid K → ScoreGrid K → PMF Bool) (ϕ : ℝ → ℝ)
    (hϕ0 : 0 ≤ ϕ 0) (hϕ1 : ϕ 1 ≤ 1)
    (hϕ_mono : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → y ≤ 1 → ϕ x ≤ ϕ y)
    (hϕ_conv : ∀ ⦃x y α : ℝ⦄, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      0 ≤ α → α ≤ 1 → ϕ (α * x + (1 - α) * y) ≤ α * ϕ x + (1 - α) * ϕ y)
    (hleaf_lb : ∀ a b : ScoreGrid K, ϕ |scoreVal a - scoreVal b| ≤ ((leafFlag a b) true).toReal) :
    (∀ {W : ℕ}, W ≤ K * m → ∀ (C : DescentProver (Nat.clog 2 m)) (sc₀ : C.State),
      ϕ |(W : ℝ) / ((K : ℝ) * (m : ℝ)) - (∑ j : Fin m, scoreVal (v j)) / (m : ℝ)| ≤
        (((descentFrom v leafFlag C 0 0 m W true sc₀).map fun r ↦ r.2.1) true).toReal) ∧
    (∀ {W : ℕ}, W ≤ K * m → ∀ C : DescentProver (Nat.clog 2 m),
      ϕ |(W : ℝ) / ((K : ℝ) * (m : ℝ)) - (∑ j : Fin m, scoreVal (v j)) / (m : ℝ)| ≤
        ((runOneDescent v leafFlag W C) true).toReal) ∧
    (∀ (p : Fin m → ScoreGrid K),
      (descentFrom v leafFlag (honestDescentProver (Nat.clog 2 m) p) 0 0 m
          (∑ j : Fin m, (p j).1) true ((0, m) : ℕ × ℕ)).map (fun r ↦ (r.1, r.2.1)) =
        let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
        (Cslib.Probability.PMF.uniformOfFintype (Fin m)).bind fun j ↦
          (leafFlag (p j) (v j)).map fun z ↦ (true, z)) ∧
    (∀ (p : Fin m → ScoreGrid K),
      ((runOneDescent v leafFlag (∑ j : Fin m, (p j).1)
        (honestDescentProver (Nat.clog 2 m) p)) true).toReal =
        (∑ j : Fin m, ((leafFlag (p j) (v j)) true).toReal) / (m : ℝ)) := by
  let d := Nat.clog 2 m
  have hK_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdisc_Icc : ∀ {lo len c : ℕ}, 0 < len → c ≤ K * len →
      |(c : ℝ) - (intervalScoreSum v lo len : ℝ)| / ((K : ℝ) * (len : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
    intro lo len c hlen hc
    have hkl : (0 : ℝ) < (K : ℝ) * (len : ℝ) := by positivity
    have hcr : (c : ℝ) ≤ (K : ℝ) * (len : ℝ) := by exact_mod_cast hc
    have hvr : (intervalScoreSum v lo len : ℝ) ≤ (K : ℝ) * (len : ℝ) := by
      exact_mod_cast intervalScoreSum_le v lo len
    have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    have hv0 : (0 : ℝ) ≤ (intervalScoreSum v lo len : ℝ) := Nat.cast_nonneg _
    exact ⟨by positivity, (div_le_one hkl).mpr (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
  -- Part 1: Soundness lower bound by backward induction on `d - idx`.
  have hstep_lb : ∀ (C : DescentProver d) (idx lo len c : ℕ) (prevDir : Bool) (sc : C.State),
      0 < len → lo + len ≤ m → len ≤ 2 ^ (d - idx) → c ≤ K * len →
      ϕ (|(c : ℝ) - (intervalScoreSum v lo len : ℝ)| / ((K : ℝ) * (len : ℝ))) ≤
        (((descentFrom v leafFlag C idx lo len c prevDir sc).map fun r ↦ r.2.1) true).toReal := by
    intro C idx
    induction hrem : d - idx using Nat.strong_induction_on generalizing idx with
    | _ _ ih =>
      intro lo len c prevDir sc hlen hhi hpow hc
      have hdisc := hdisc_Icc (lo := lo) hlen hc
      have hϕ_nn : 0 ≤ ϕ (|(c : ℝ) - (intervalScoreSum v lo len : ℝ)| / ((K : ℝ) * (len : ℝ))) :=
        hϕ0.trans (hϕ_mono le_rfl hdisc.1 hdisc.2)
      have hϕ_le1 : ϕ (|(c : ℝ) - (intervalScoreSum v lo len : ℝ)| / ((K : ℝ) * (len : ℝ))) ≤ 1 :=
        (hϕ_mono hdisc.1 hdisc.2 le_rfl).trans hϕ1
      rw [descentFrom]
      by_cases hlt : idx < d
      · simp only [hlt, ↓reduceDIte, PMF.map_bind, pmf_bool_true_eq_outerMeasure]
        refine pmf_bind_prob_ge _ _ _ fun ⟨⟨cL, cR⟩, sc'⟩ _ ↦ ?_
        by_cases h2 : 2 ≤ len
        · simp only [h2, ↓reduceDIte]
          by_cases hv : validScoreSplit K len c cL cR = true
          · simp only [hv, ↓reduceIte, PMF.map_bind]
            simp only [validScoreSplit, decide_eq_true_eq] at hv
            obtain ⟨hcL, hcR, hcsum⟩ := hv
            set half := len / 2
            set rlen := len - half
            have hhalf_pos : 0 < half := by omega
            have hrlen_pos : 0 < rlen := by omega
            have hpow' : len ≤ 2 * 2 ^ (d - (idx + 1)) := by
              have : d - idx = (d - (idx + 1)) + 1 := by omega
              rw [← hrem, this, pow_succ'] at hpow; exact hpow
            have hihL := ih (d - (idx + 1)) (by omega) (idx + 1) rfl lo half cL true sc'
              hhalf_pos (by omega) (by omega) hcL
            have hihR := ih (d - (idx + 1)) (by omega) (idx + 1) rfl (lo + half) rlen cR false sc'
              hrlen_pos (by omega) (by omega) hcR
            rw [← pmf_bool_true_eq_outerMeasure, PMF.bind_apply,
              tsum_fintype (L := .unconditional _), Fintype.sum_bool,
              ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
                (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
              ENNReal.toReal_mul, ENNReal.toReal_mul]
            simp only [↓reduceIte, Bool.false_eq_true]
            obtain ⟨hpL, hpR⟩ := splitDirPMF_apply len hlen
            rw [hpL, hpR]
            set α := (half : ℝ) / (len : ℝ)
            have h1α : ((rlen : ℝ) / (len : ℝ)) = 1 - α := by
              have hlen_r : (0 : ℝ) < (len : ℝ) := Nat.cast_pos.mpr hlen
              dsimp [α, rlen]
              have hlen_ne : (len : ℝ) ≠ 0 := hlen_r.ne'
              rw [Nat.cast_sub (Nat.div_le_self len 2)]; field_simp; ring
            rw [h1α]
            have hα0 : 0 ≤ α := by dsimp [α]; positivity
            have hα1 : α ≤ 1 := (div_le_one (Nat.cast_pos.mpr hlen)).mpr
              (Nat.cast_le.mpr (Nat.div_le_self len 2))
            set xL := |(cL : ℝ) - (intervalScoreSum v lo half : ℝ)| / ((K : ℝ) * (half : ℝ))
            set xR := |(cR : ℝ) - (intervalScoreSum v (lo + half) rlen : ℝ)| /
              ((K : ℝ) * (rlen : ℝ))
            have hconv : α * xL + (1 - α) * xR =
                (|(cL : ℝ) - (intervalScoreSum v lo half : ℝ)| +
                  |(cR : ℝ) - (intervalScoreSum v (lo + half) rlen : ℝ)|) /
                  ((K : ℝ) * (len : ℝ)) := by
              rw [← h1α]; dsimp [α, xL, xR]
              have : (half : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hhalf_pos.ne'
              have : (rlen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hrlen_pos.ne'
              have : (len : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hlen.ne'
              have : (K : ℝ) ≠ 0 := hK_r.ne'
              field_simp
            have htri : |(c : ℝ) - (intervalScoreSum v lo len : ℝ)| / ((K : ℝ) * (len : ℝ)) ≤
                α * xL + (1 - α) * xR := by
              rw [hconv]
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              rw [← hcsum, intervalScoreSum_split v lo len half (Nat.div_le_self len 2),
                Nat.cast_add, Nat.cast_add,
                show ((cL : ℝ) + (cR : ℝ)) - ((intervalScoreSum v lo half : ℝ) +
                  (intervalScoreSum v (lo + half) rlen : ℝ)) =
                  ((cL : ℝ) - (intervalScoreSum v lo half : ℝ)) +
                    ((cR : ℝ) - (intervalScoreSum v (lo + half) rlen : ℝ)) by ring]
              exact abs_add_le _ _
            have hmix_le1 : α * xL + (1 - α) * xR ≤ 1 := by
              have hL1 := (hdisc_Icc (lo := lo) hhalf_pos hcL).2
              have hR1 := (hdisc_Icc (lo := lo + half) hrlen_pos hcR).2
              nlinarith
            calc ϕ (|(c : ℝ) - (intervalScoreSum v lo len : ℝ)| / ((K : ℝ) * (len : ℝ)))
                ≤ ϕ (α * xL + (1 - α) * xR) := hϕ_mono hdisc.1 htri hmix_le1
              _ ≤ α * ϕ xL + (1 - α) * ϕ xR :=
                  hϕ_conv (hdisc_Icc hhalf_pos hcL) (hdisc_Icc hrlen_pos hcR) hα0 hα1
              _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hihL hα0)
                  (mul_le_mul_of_nonneg_left hihR (by linarith))
          · simp only [hv, Bool.false_eq_true, ↓reduceIte, PMF.pure_map,
              ← pmf_bool_true_eq_outerMeasure]
            rw [PMF.pure_apply_self, ENNReal.toReal_one]
            exact hϕ_le1
        · simp only [h2, ↓reduceDIte, ← pmf_bool_true_eq_outerMeasure]
          have h1 : len = 1 := by omega
          exact ih (d - (idx + 1)) (by omega) (idx + 1) rfl lo len c true sc' hlen hhi
            (by rw [h1]; exact Nat.one_le_pow _ 2 (by norm_num)) hc
      · simp only [hlt, ↓reduceDIte]
        have hlen1 : len = 1 := by
          have hd0 : d - idx = 0 := by omega
          rw [← hrem, hd0, pow_zero] at hpow; omega
        subst hlen1
        have hcond : lo < m ∧ c ≤ K := ⟨by omega, by simpa using hc⟩
        simp only [hcond, and_self, ↓reduceDIte, PMF.map_comp,
          show ((fun r : Bool × Bool × C.State ↦ r.2.1) ∘ fun z : Bool ↦ (true, z, sc)) = id
            from rfl, PMF.map_id, intervalScoreSum_one v hcond.1, Nat.cast_one, mul_one]
        simpa only [scoreVal, ← sub_div, abs_div, abs_of_pos hK_r] using
          hleaf_lb ⟨c, Nat.lt_succ_of_le hcond.2⟩ (v ⟨lo, hcond.1⟩)
  -- Root claim normalization: `|W - ∑ v_j| / (K m) = |W / (K m) - (∑ scoreVal v_j) / m|`.
  have hroot_eq : ∀ W : ℕ,
      |(W : ℝ) - (intervalScoreSum v 0 m : ℝ)| / ((K : ℝ) * (m : ℝ)) =
        |(W : ℝ) / ((K : ℝ) * (m : ℝ)) - (∑ j : Fin m, scoreVal (v j)) / (m : ℝ)| := fun W ↦ by
    rw [intervalScoreSum_full, Nat.cast_sum]
    have hsum : (∑ j : Fin m, scoreVal (v j)) / (m : ℝ) =
        (∑ j : Fin m, ((v j).1 : ℝ)) / ((K : ℝ) * (m : ℝ)) := by
      unfold scoreVal; rw [← sum_div, div_div]
    rw [hsum, ← sub_div, abs_div, abs_of_pos (mul_pos hK_r hm_r)]
  have hpart1 : ∀ {W : ℕ}, W ≤ K * m → ∀ (C : DescentProver d) (sc₀ : C.State),
      ϕ |(W : ℝ) / ((K : ℝ) * (m : ℝ)) - (∑ j : Fin m, scoreVal (v j)) / (m : ℝ)| ≤
        (((descentFrom v leafFlag C 0 0 m W true sc₀).map fun r ↦ r.2.1) true).toReal := by
    intro W hW C sc₀
    rw [← hroot_eq W]
    exact hstep_lb C 0 0 m W true sc₀ hm (by omega)
      (by simpa using Nat.le_pow_clog Nat.one_lt_two m) hW
  have hpart2 : ∀ {W : ℕ}, W ≤ K * m → ∀ C : DescentProver d,
      ϕ |(W : ℝ) / ((K : ℝ) * (m : ℝ)) - (∑ j : Fin m, scoreVal (v j)) / (m : ℝ)| ≤
        ((runOneDescent v leafFlag W C) true).toReal := by
    intro W hW C
    rw [runOneDescent, pmf_bool_true_eq_outerMeasure]
    refine pmf_bind_prob_ge C.init _ _ fun sc₀ _ ↦ ?_
    rw [← pmf_bool_true_eq_outerMeasure]; exact hpart1 hW C sc₀
  -- Part 2: Exact honest prover law = uniform leaf `j ← Fin m` followed by `leafFlag (p j) (v j)`.
  have hhon : ∀ (p : Fin m → ScoreGrid K) (idx lo len : ℕ) (prevDir : Bool) (st : ℕ × ℕ)
      (hlen : 0 < len) (hhi : lo + len ≤ m), len ≤ 2 ^ (d - idx) →
      (if idx = 0 then st = (lo, len)
       else (if 2 ≤ st.2 then
           if prevDir then (st.1, st.2 / 2) else (st.1 + st.2 / 2, st.2 - st.2 / 2)
         else st) = (lo, len)) →
      let _ : Nonempty (Fin len) := ⟨⟨0, hlen⟩⟩
      (descentFrom v leafFlag (honestDescentProver d p) idx lo len
          (intervalScoreSum p lo len) prevDir st).map (fun r ↦ (r.1, r.2.1)) =
        (Cslib.Probability.PMF.uniformOfFintype (Fin len)).bind fun o ↦
          (leafFlag (p ⟨lo + o.1, by omega⟩) (v ⟨lo + o.1, by omega⟩)).map fun z ↦ (true, z) := by
    intro p idx
    induction hrem : d - idx using Nat.strong_induction_on generalizing idx with
    | _ _ ih =>
      intro lo len prevDir st hlen hhi hpow hsync _
      have hdef_gen : ∀ (D : DescentProver d) (sc₀ : D.State),
          descentFrom v leafFlag D idx lo len (intervalScoreSum p lo len) prevDir sc₀ =
        if hlt : idx < d then
          (D.split ⟨idx, hlt⟩ sc₀ prevDir).bind fun ⟨⟨cL, cR⟩, sc'⟩ ↦
            if h2 : 2 ≤ len then
              if validScoreSplit K len (intervalScoreSum p lo len) cL cR then
                (splitDirPMF len (by omega)).bind fun dir ↦
                  if dir then descentFrom v leafFlag D (idx + 1) lo (len / 2) cL true sc'
                  else descentFrom v leafFlag D (idx + 1) (lo + len / 2) (len - len / 2)
                    cR false sc'
              else PMF.pure (false, true, sc')
            else descentFrom v leafFlag D (idx + 1) lo len (intervalScoreSum p lo len) true sc'
        else
          if hleaf : lo < m ∧ intervalScoreSum p lo len ≤ K then
            (leafFlag ⟨intervalScoreSum p lo len, Nat.lt_succ_of_le hleaf.2⟩
              (v ⟨lo, hleaf.1⟩)).map fun z ↦ (true, z, sc₀)
          else PMF.pure (false, true, sc₀) := fun D sc₀ ↦ by rw [descentFrom]
      have hdef := hdef_gen (honestDescentProver d p) st
      rw [hdef]
      by_cases hlt : idx < d
      · have hcur : (if idx = 0 then st
            else if 2 ≤ st.2 then
              if prevDir then (st.1, st.2 / 2) else (st.1 + st.2 / 2, st.2 - st.2 / 2)
            else st) = (lo, len) := by
          by_cases h0 : idx = 0 <;> simp only [h0, ↓reduceIte] at hsync ⊢ <;> exact hsync
        have hsp : (honestDescentProver d p).split ⟨idx, hlt⟩ st prevDir =
            PMF.pure ((intervalScoreSum p lo (len / 2),
              intervalScoreSum p (lo + len / 2) (len - len / 2)),
              ((lo, len) : (honestDescentProver d p).State)) := by
          dsimp only [honestDescentProver]; simp only [hcur]
        have hpbind : ((honestDescentProver d p).split ⟨idx, hlt⟩ st prevDir).bind
            (fun ⟨⟨cL, cR⟩, sc'⟩ ↦
              if h2 : 2 ≤ len then
                if validScoreSplit K len (intervalScoreSum p lo len) cL cR then
                  (splitDirPMF len hlen).bind fun dir ↦
                    if dir then descentFrom v leafFlag (honestDescentProver d p)
                      (idx + 1) lo (len / 2) cL true sc'
                    else descentFrom v leafFlag (honestDescentProver d p)
                      (idx + 1) (lo + len / 2) (len - len / 2) cR false sc'
                else PMF.pure (false, true, sc')
              else descentFrom v leafFlag (honestDescentProver d p)
                (idx + 1) lo len (intervalScoreSum p lo len) true sc') =
            if h2 : 2 ≤ len then
              if validScoreSplit K len (intervalScoreSum p lo len)
                (intervalScoreSum p lo (len / 2))
                (intervalScoreSum p (lo + len / 2) (len - len / 2)) then
                (splitDirPMF len hlen).bind fun dir ↦
                  if dir then descentFrom v leafFlag (honestDescentProver d p)
                    (idx + 1) lo (len / 2) (intervalScoreSum p lo (len / 2)) true (lo, len)
                  else descentFrom v leafFlag (honestDescentProver d p)
                    (idx + 1) (lo + len / 2) (len - len / 2)
                    (intervalScoreSum p (lo + len / 2) (len - len / 2)) false (lo, len)
              else PMF.pure (false, true, ((lo, len) : (honestDescentProver d p).State))
            else descentFrom v leafFlag (honestDescentProver d p)
              (idx + 1) lo len (intervalScoreSum p lo len) true (lo, len) := by
          refine (congrArg (fun μ ↦ PMF.bind μ _) hsp).trans (PMF.pure_bind _ _)
        simp only [hlt, ↓reduceDIte]; rw [hpbind]
        by_cases h2 : 2 ≤ len
        · have hv : validScoreSplit K len (intervalScoreSum p lo len)
              (intervalScoreSum p lo (len / 2))
              (intervalScoreSum p (lo + len / 2) (len - len / 2)) = true := by
            simp only [validScoreSplit, decide_eq_true_eq]
            exact ⟨intervalScoreSum_le p _ _, intervalScoreSum_le p _ _,
              (intervalScoreSum_split p lo len (len / 2) (Nat.div_le_self len 2)).symm⟩
          have hpow' : len ≤ 2 * 2 ^ (d - (idx + 1)) := by
            have : d - idx = (d - (idx + 1)) + 1 := by omega
            rw [← hrem, this, pow_succ'] at hpow; exact hpow
          have hihL := ih (d - (idx + 1)) (by omega) (idx + 1) rfl lo (len / 2) true (lo, len)
            (by omega) (by omega) (by omega) (by simp [h2])
          have hihR := ih (d - (idx + 1)) (by omega) (idx + 1) rfl (lo + len / 2) (len - len / 2)
            false (lo, len) (by omega) (by omega) (by omega) (by simp [h2])
          simp only [h2, ↓reduceDIte, hv, ↓reduceIte, PMF.map_bind]
          -- Verify uniform interval mixture identity on `Fin len`.
          let _ : Nonempty (Fin (len / 2)) := ⟨⟨0, by omega⟩⟩
          let _ : Nonempty (Fin (len - len / 2)) := ⟨⟨0, by omega⟩⟩
          let F : Fin len → PMF (Bool × Bool) := fun o ↦
            (leafFlag (p ⟨lo + o.1, by omega⟩) (v ⟨lo + o.1, by omega⟩)).map fun z ↦ (true, z)
          have hsplit_unif : (splitDirPMF len hlen).bind (fun dir ↦
              if dir then (Cslib.Probability.PMF.uniformOfFintype (Fin (len / 2))).bind
                (fun o ↦ F ⟨o.1, by omega⟩)
              else (Cslib.Probability.PMF.uniformOfFintype (Fin (len - len / 2))).bind
                (fun o ↦ F ⟨len / 2 + o.1, by omega⟩)) =
              (Cslib.Probability.PMF.uniformOfFintype (Fin len)).bind F := by
            ext res
            obtain ⟨hpL, hpR⟩ := splitDirPMF_apply len hlen
            have hnt := (PMF.apply_ne_top · res)
            refine (ENNReal.ofReal_toReal (hnt _)).symm.trans
              ((congrArg ENNReal.ofReal ?_).trans (ENNReal.ofReal_toReal (hnt _)))
            rw [PMF.bind_apply, tsum_fintype (L := .unconditional _), Fintype.sum_bool,
              ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (hnt _))
                (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (hnt _)),
              ENNReal.toReal_mul, ENNReal.toReal_mul, hpL, hpR]
            simp only [↓reduceIte, Bool.false_eq_true]
            have hunif_sum : ∀ (N : ℕ) [Nonempty (Fin N)] (G : Fin N → PMF (Bool × Bool)),
                ((Cslib.Probability.PMF.uniformOfFintype (Fin N)).bind G res).toReal =
                  (∑ i : Fin N, (G i res).toReal) / (N : ℝ) := fun N _ G ↦ by
              rw [PMF.bind_apply, tsum_fintype (L := .unconditional _),
                ENNReal.toReal_sum fun i _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (hnt _)]
              simp only [ENNReal.toReal_mul, Cslib.Probability.PMF.uniformOfFintype_apply,
                Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div,
                ← sum_div]
            rw [hunif_sum, hunif_sum, hunif_sum]
            have hh_ne : ((len / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hr_ne : ((len - len / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [div_mul_div_cancel₀' hh_ne, div_mul_div_cancel₀' hr_ne, ← add_div]
            congr 1
            have hpart : (∑ i : Fin len, (F i res).toReal) =
                (∑ i ∈ univ.filter (fun i : Fin len ↦ i.1 < len / 2), (F i res).toReal) +
                (∑ i ∈ univ.filter (fun i : Fin len ↦ ¬ i.1 < len / 2), (F i res).toReal) :=
              (sum_filter_add_sum_filter_not univ (fun i : Fin len ↦ i.1 < len / 2) _).symm
            rw [hpart]; congr 1
            · exact sum_bij (fun o _ ↦ ⟨o.1, by omega⟩)
                (fun o _ ↦ mem_filter.mpr ⟨mem_univ _, o.2⟩)
                (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
                (fun i hi ↦ ⟨⟨i.1, (mem_filter.mp hi).2⟩, mem_univ _, rfl⟩)
                (fun _ _ ↦ rfl)
            · exact sum_bij (fun o _ ↦ ⟨len / 2 + o.1, by omega⟩)
                (fun o _ ↦ mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩)
                (fun _ _ _ _ h ↦ by have := congrArg Fin.val h; dsimp at this; ext; omega)
                (fun i hi ↦ ⟨⟨i.1 - len / 2, by have := (mem_filter.mp hi).2; omega⟩, mem_univ _,
                  by ext; dsimp; have := (mem_filter.mp hi).2; omega⟩)
                (fun _ _ ↦ rfl)
          rw [← hsplit_unif]
          refine pmf_bind_congr _ fun dir _ ↦ ?_
          cases dir
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine (hihR).trans ?_
            refine pmf_bind_congr _ fun o _ ↦ ?_
            have : (⟨lo + len / 2 + o.1, by omega⟩ : Fin m) = ⟨lo + (len / 2 + o.1), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            simp only [F, this]
          · simp only [↓reduceIte]; exact hihL
        · have h1 : len = 1 := by omega
          simp only [h2, ↓reduceDIte]
          exact ih (d - (idx + 1)) (by omega) (idx + 1) rfl lo len true (lo, len) hlen hhi
            (by rw [h1]; exact Nat.one_le_pow _ 2 (by norm_num)) (by simp [h2])
      · simp only [hlt, ↓reduceDIte]
        have hlen1 : len = 1 := by
          have hd0 : d - idx = 0 := by omega
          rw [← hrem, hd0, pow_zero] at hpow; omega
        subst hlen1
        have hlo : lo < m := by omega
        have hcond : lo < m ∧ intervalScoreSum p lo 1 ≤ K :=
          ⟨hlo, by rw [intervalScoreSum_one p hlo]; exact Nat.lt_succ_iff.mp (p ⟨lo, hlo⟩).2⟩
        simp only [hcond, and_self, ↓reduceDIte, PMF.map_comp, Function.comp_def]
        have hp_eq : (⟨intervalScoreSum p lo 1, Nat.lt_succ_of_le hcond.2⟩ : ScoreGrid K) =
            p ⟨lo, hlo⟩ := Fin.ext (intervalScoreSum_one p hlo)
        have hunif1 : Cslib.Probability.PMF.uniformOfFintype (Fin 1) = PMF.pure 0 := by
          ext i; fin_cases i; simp [Cslib.Probability.PMF.uniformOfFintype_apply]
        rw [hp_eq, hunif1, PMF.pure_bind]
        simp
  have hpart3 : ∀ p : Fin m → ScoreGrid K,
      (descentFrom v leafFlag (honestDescentProver d p) 0 0 m
          (∑ j : Fin m, (p j).1) true ((0, m) : ℕ × ℕ)).map (fun r ↦ (r.1, r.2.1)) =
        let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
        (Cslib.Probability.PMF.uniformOfFintype (Fin m)).bind fun j ↦
          (leafFlag (p j) (v j)).map fun z ↦ (true, z) := by
    intro p
    let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    rw [← intervalScoreSum_full p]
    refine (hhon p 0 0 m true (0, m) hm (by omega)
      (by simpa using Nat.le_pow_clog Nat.one_lt_two m) (by simp)).trans ?_
    refine pmf_bind_congr _ fun j _ ↦ ?_
    have : (⟨0 + j.1, by omega⟩ : Fin m) = j := Fin.ext (Nat.zero_add j.1)
    simp only [this]
  refine ⟨hpart1, hpart2, hpart3, fun p ↦ ?_⟩
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hmap2 : runOneDescent v leafFlag (∑ j : Fin m, (p j).1) (honestDescentProver d p) =
      (Cslib.Probability.PMF.uniformOfFintype (Fin m)).bind fun j ↦ leafFlag (p j) (v j) := by
    have h1 : runOneDescent v leafFlag (∑ j : Fin m, (p j).1) (honestDescentProver d p) =
        ((descentFrom v leafFlag (honestDescentProver d p) 0 0 m
          (∑ j : Fin m, (p j).1) true ((0, m) : ℕ × ℕ)).map
            (fun r ↦ (r.1, r.2.1))).map Prod.snd := by
      dsimp only [runOneDescent, honestDescentProver]
      rw [PMF.pure_bind, PMF.map_comp]; rfl
    rw [h1, hpart3 p, PMF.map_bind]
    refine pmf_bind_congr _ fun j _ ↦ ?_
    rw [PMF.map_comp]; exact PMF.map_id _
  rw [hmap2, PMF.bind_apply, tsum_fintype (L := .unconditional _),
    ENNReal.toReal_sum fun j _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  simp only [ENNReal.toReal_mul, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div, ← sum_div]

/-- Randomized threshold leaf comparison `PMF`: draws `U ← [K]` and outputs `C_K(a, b; U)`
(`corrupted_queries.tex:155-156`). -/
noncomputable def robustLeafFlag {K : ℕ} (hK : 0 < K) (a b : ScoreGrid K) : PMF Bool :=
  let _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  (Cslib.Probability.PMF.uniformOfFintype (Fin K)).map (randScoreCmp a b)

/-- Deterministic banded leaf comparison `PMF`: outputs `1[|a - b| > γ]`
(`banded_protocol.tex:20-21`). -/
noncomputable def bandedLeafFlag {K : ℕ} (γ : ℝ) (a b : ScoreGrid K) : PMF Bool :=
  PMF.pure (decide (γ < |scoreVal a - scoreVal b|))

/-- **Lemma 4.14 (One Robust Descent)** (`\label{lem:one-robust-descent}`,
`corrupted_queries.tex:150-216`, Eq. `\eqref{eq:robust-descent-lower-bound}`): for every `m, K ≥ 1`,
`v ∈ S_K^m`, and root claim `W / K ∈ W_K([m])` (`W ≤ K m`):
1. Against *every* adaptive cheating prover `C` (conditioned on any prior transcript),
   `Pr[Z = true] ≥ |(W / K) / m - (1 / m) ∑_j v_j|`.
2. Against the honest partial-sum prover on any `p ∈ S_K^m` with root claim `∑_j p_j`,
   every consistency check passes and `Pr[Z = true] = (1 / m) ∑_j |p_j - v_j|`. -/
theorem one_robust_descent {m K : ℕ} (hm : 0 < m) (hK : 0 < K) (v : Fin m → ScoreGrid K) :
    (∀ {W : ℕ}, W ≤ K * m → ∀ C : DescentProver (Nat.clog 2 m),
      |(W : ℝ) / ((K : ℝ) * (m : ℝ)) - (∑ j : Fin m, scoreVal (v j)) / (m : ℝ)| ≤
        ((runOneDescent v (robustLeafFlag hK) W C) true).toReal) ∧
    (∀ p : Fin m → ScoreGrid K,
      ((runOneDescent v (robustLeafFlag hK) (∑ j : Fin m, (p j).1)
        (honestDescentProver (Nat.clog 2 m) p)) true).toReal =
        (∑ j : Fin m, |scoreVal (p j) - scoreVal (v j)|) / (m : ℝ)) := by
  have hleaf : ∀ a b : ScoreGrid K,
      ((robustLeafFlag hK a b) true).toReal = |scoreVal a - scoreVal b| := fun a b ↦ by
    rw [robustLeafFlag, pmf_bool_true_eq_outerMeasure, PMF.toOuterMeasure_map_apply]
    exact randScoreCmp_prob_eq hK a b
  have h := one_convex_descent hm hK v (robustLeafFlag hK) id le_rfl le_rfl
    (fun _ _ _ hxy _ ↦ hxy) (fun _ _ _ _ _ _ _ ↦ le_rfl) (fun a b ↦ (hleaf a b).ge)
  refine ⟨h.2.1, fun p ↦ (h.2.2.2 p).trans ?_⟩
  simp_rw [hleaf]

/-- **Lemma A.1 (One Banded Descent)** (`\label{lem:banded-descent}`, `banded_protocol.tex:14-61`):
for every `γ ∈ [0, 1)`, `m, K ≥ 1`, `v ∈ S_K^m`, and root claim `W / K ∈ W_K([m])` (`W ≤ K m`):
1. Against *every* adaptive cheating prover `C` (conditioned on any prior transcript),
   `Pr[Z = true] ≥ max (|(W / K) / m - (1 / m) ∑_j v_j| - γ) 0 / (1 - γ)`.
2. Against the honest partial-sum prover on any `p ∈ S_K^m` with root claim `∑_j p_j`,
   `Pr[Z = true] = |{j ∈ [m] : |p_j - v_j| > γ}| / m`. -/
theorem one_banded_descent {m K : ℕ} (hm : 0 < m) (hK : 0 < K) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (v : Fin m → ScoreGrid K) :
    (∀ {W : ℕ}, W ≤ K * m → ∀ C : DescentProver (Nat.clog 2 m),
      max (|(W : ℝ) / ((K : ℝ) * (m : ℝ)) - (∑ j : Fin m, scoreVal (v j)) / (m : ℝ)| - γ) 0 /
          (1 - γ) ≤
        ((runOneDescent v (bandedLeafFlag γ) W C) true).toReal) ∧
    (∀ p : Fin m → ScoreGrid K,
      ((runOneDescent v (bandedLeafFlag γ) (∑ j : Fin m, (p j).1)
        (honestDescentProver (Nat.clog 2 m) p)) true).toReal =
        (#(univ.filter fun j : Fin m ↦ γ < |scoreVal (p j) - scoreVal (v j)|) : ℝ) / (m : ℝ)) := by
  have h1γ : 0 < 1 - γ := by linarith
  let ϕ : ℝ → ℝ := fun x ↦ max (x - γ) 0 / (1 - γ)
  have h := one_convex_descent hm hK v (bandedLeafFlag γ) ϕ
    (by dsimp [ϕ]; rw [max_eq_right (by linarith), zero_div])
    (by dsimp [ϕ]; rw [max_eq_left h1γ.le, div_self h1γ.ne'])
    (fun x y _ hxy _ ↦ div_le_div_of_nonneg_right (max_le_max_right 0 (by linarith)) h1γ.le)
    (fun x y α _ _ hα0 hα1 ↦ by
      dsimp only [ϕ]
      rw [div_le_iff₀ h1γ]
      have heq : (α * (max (x - γ) 0 / (1 - γ)) + (1 - α) * (max (y - γ) 0 / (1 - γ))) * (1 - γ) =
          α * max (x - γ) 0 + (1 - α) * max (y - γ) 0 := by field_simp
      rw [heq]
      refine max_le ?_ (add_nonneg (mul_nonneg hα0 (le_max_right _ _))
        (mul_nonneg (by linarith) (le_max_right _ _)))
      have h1 := mul_le_mul_of_nonneg_left (le_max_left (x - γ) 0) hα0
      have h2 := mul_le_mul_of_nonneg_left (le_max_left (y - γ) 0) (show 0 ≤ 1 - α by linarith)
      linarith)
    (fun a b ↦ by
      have hpf : (PMF.pure false true : ℝ≥0∞) = 0 := by simp [PMF.pure_apply]
      dsimp only [ϕ, bandedLeafFlag]
      by_cases hgt : γ < |scoreVal a - scoreVal b|
      · rw [decide_eq_true hgt, PMF.pure_apply_self, ENNReal.toReal_one, div_le_one h1γ]
        exact max_le (by linarith [(abs_scoreVal_sub_mem_Icc hK a b).2]) h1γ.le
      · rw [decide_eq_false hgt, hpf, ENNReal.toReal_zero,
          max_eq_right (by linarith), zero_div])
  refine ⟨h.2.1, fun p ↦ (h.2.2.2 p).trans ?_⟩
  congr 1
  have hpf : (PMF.pure false true : ℝ≥0∞) = 0 := by simp [PMF.pure_apply]
  have hterm : ∀ j : Fin m, ((bandedLeafFlag γ (p j) (v j)) true).toReal =
      if γ < |scoreVal (p j) - scoreVal (v j)| then 1 else 0 := fun j ↦ by
    dsimp only [bandedLeafFlag]
    by_cases hgt : γ < |scoreVal (p j) - scoreVal (v j)|
    · rw [decide_eq_true hgt, PMF.pure_apply_self, ENNReal.toReal_one,
        ite_eq_left_iff.mpr fun hn ↦ absurd hgt hn]
    · rw [decide_eq_false hgt, hpf, ENNReal.toReal_zero,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hgt]
  simp_rw [hterm]
  exact (sum_filter (p := fun j : Fin m ↦ γ < |scoreVal (p j) - scoreVal (v j)|) (s := univ)
    (fun _ ↦ (1 : ℝ))).symm.trans (by simp)

/-! ### Semantic API lemmas for `ScoreGrid`, `mismatchDist`, `validScoreSplit`, and `descentFrom` -/

@[simp]
theorem scoreVal_mk {K a : ℕ} (ha : a < K + 1) :
    scoreVal (⟨a, ha⟩ : ScoreGrid K) = (a : ℝ) / (K : ℝ) := rfl

/-- Scaling identity `scoreVal a * K = a.1` for `K > 0`. -/
theorem scoreVal_mul_natCast {K : ℕ} (hK : 0 < K) (a : ScoreGrid K) :
    scoreVal a * (K : ℝ) = (a.1 : ℝ) :=
  div_mul_cancel₀ _ (Nat.cast_pos.mpr hK).ne'

/-- Average of `m` grid scores over `Fin m`. -/
theorem sum_scoreVal_div_eq {m K : ℕ} (p : Fin m → ScoreGrid K) :
    (∑ j : Fin m, scoreVal (p j)) / (m : ℝ) =
      ((∑ j : Fin m, (p j).1 : ℕ) : ℝ) / ((K : ℝ) * (m : ℝ)) := by
  unfold scoreVal; rw [Nat.cast_sum, ← sum_div, div_div]

/-- Constant score function has `scoreMean` equal to that constant's `scoreVal`. -/
theorem scoreMean_const {X : Type*} [Fintype X] {K : ℕ} (D : PMF X) (a : ScoreGrid K) :
    scoreMean D (fun _ ↦ a) = scoreVal a := by
  unfold scoreMean; rw [← sum_mul, pmf_sum_toReal, one_mul]

/-- Linearity of `scoreMean` on differences. -/
theorem scoreMean_sub {X : Type*} [Fintype X] {K : ℕ} (D : PMF X) (f g : X → ScoreGrid K) :
    scoreMean D f - scoreMean D g =
      ∑ x : X, (D x).toReal * (scoreVal (f x) - scoreVal (g x)) := by
  unfold scoreMean; rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring

/-- Explicit finite-expectation formula for `scoreMean`. -/
theorem scoreMean_eq_sum {X : Type*} [Fintype X] {K : ℕ} (D : PMF X) (f : X → ScoreGrid K) :
    scoreMean D f = ∑ x : X, (D x).toReal * scoreVal (f x) := rfl

@[simp]
theorem mismatchDist_mk {X : Type} [Fintype X] {K : ℕ} {ρ γ : ℝ} (D : PMF X)
    (fP fV : X → ScoreGrid K) (hmis : HasBoundedMismatch D fP fV ρ γ) (σ : ℝ) :
    mismatchDist ⟨D, fP, fV, hmis⟩ σ = |scoreMean D fP - σ| := rfl

/-- Characterization `mismatchDist inst σ = |scoreMean inst.D inst.fP - σ|`. -/
theorem mismatchDist_eq_abs_sub {X : Type} [Fintype X] {K : ℕ} {ρ γ : ℝ}
    (inst : MismatchInstance X K ρ γ) (σ : ℝ) :
    mismatchDist inst σ = |scoreMean inst.D inst.fP - σ| := rfl

/-- Nonnegativity `0 ≤ mismatchKappa ρ γ` when `ρ ∈ [0, 1]` and `0 ≤ γ`. -/
theorem mismatchKappa_nonneg {ρ γ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ) :
    0 ≤ mismatchKappa ρ γ := by
  unfold mismatchKappa; nlinarith

/-- Decomposition `mismatchKappa ρ γ - ρ = (1 - ρ) * γ`. -/
theorem mismatchKappa_sub_rho (ρ γ : ℝ) :
    mismatchKappa ρ γ - ρ = (1 - ρ) * γ := by
  unfold mismatchKappa; ring

/-- Decomposition `mismatchEta ε_c ε_f ρ γ + 2 * mismatchKappa ρ γ = toleranceGap ε_c ε_f`. -/
theorem mismatchEta_add_two_mul_kappa (ε_c ε_f ρ γ : ℝ) :
    mismatchEta ε_c ε_f ρ γ + 2 * mismatchKappa ρ γ = toleranceGap ε_c ε_f := by
  unfold mismatchEta; ring

@[simp]
theorem grayBoxScoreOracle_inl {R K : ℕ} {X : Type} (G : (Fin R → Bool) → X)
    (f : X → ScoreGrid K) (r : Fin R → Bool) :
    grayBoxScoreOracle G f (.inl r) = .pt (G r) := rfl

@[simp]
theorem grayBoxScoreOracle_inr {R K : ℕ} {X : Type} (G : (Fin R → Bool) → X)
    (f : X → ScoreGrid K) (x : X) :
    grayBoxScoreOracle G f (.inr x) = .score (f x) := rfl

@[simp]
theorem validScoreSplit_eq_true_iff {K len c cL cR : ℕ} :
    validScoreSplit K len c cL cR = true ↔
      cL ≤ K * (len / 2) ∧ cR ≤ K * (len - len / 2) ∧ cL + cR = c := by
  simp [validScoreSplit]

@[simp]
theorem validScoreSplit_eq_false_iff {K len c cL cR : ℕ} :
    validScoreSplit K len c cL cR = false ↔
      ¬(cL ≤ K * (len / 2) ∧ cR ≤ K * (len - len / 2) ∧ cL + cR = c) := by
  simp [validScoreSplit]

@[simp]
theorem honestDescentProver_init {m K : ℕ} (d : ℕ) (p : Fin m → ScoreGrid K) :
    (honestDescentProver d p).init = PMF.pure ((0, m) : ℕ × ℕ) := rfl

theorem honestDescentProver_split {m K : ℕ} (d : ℕ) (p : Fin m → ScoreGrid K)
    (k : Fin d) (st : ℕ × ℕ) (prevDir : Bool) :
    (honestDescentProver d p).split k st prevDir =
      let cur : ℕ × ℕ :=
        if k.1 = 0 then st
        else if 2 ≤ st.2 then
          if prevDir then (st.1, st.2 / 2) else (st.1 + st.2 / 2, st.2 - st.2 / 2)
        else st
      PMF.pure ((intervalScoreSum p cur.1 (cur.2 / 2),
        intervalScoreSum p (cur.1 + cur.2 / 2) (cur.2 - cur.2 / 2)), cur) := rfl

/-- Step equation for `descentFrom` when `idx < d`. -/
theorem descentFrom_lt {m K d : ℕ} (v : Fin m → ScoreGrid K)
    (leafFlag : ScoreGrid K → ScoreGrid K → PMF Bool) (C : DescentProver d)
    {idx : ℕ} (hlt : idx < d) (lo len c : ℕ) (prevDir : Bool) (sc : C.State) :
    descentFrom v leafFlag C idx lo len c prevDir sc =
      (C.split ⟨idx, hlt⟩ sc prevDir).bind fun ⟨⟨cL, cR⟩, sc'⟩ ↦
        if h2 : 2 ≤ len then
          if validScoreSplit K len c cL cR then
            (splitDirPMF len (by omega)).bind fun dir ↦
              if dir then descentFrom v leafFlag C (idx + 1) lo (len / 2) cL true sc'
              else descentFrom v leafFlag C (idx + 1) (lo + len / 2) (len - len / 2) cR false sc'
          else
            PMF.pure (false, true, sc')
        else
          descentFrom v leafFlag C (idx + 1) lo len c true sc' := by
  conv_lhs => rw [descentFrom]
  simp [hlt]

/-- Leaf equation for `descentFrom` when `¬idx < d`. -/
theorem descentFrom_ge {m K d : ℕ} (v : Fin m → ScoreGrid K)
    (leafFlag : ScoreGrid K → ScoreGrid K → PMF Bool) (C : DescentProver d)
    {idx : ℕ} (hge : ¬idx < d) (lo len c : ℕ) (prevDir : Bool) (sc : C.State) :
    descentFrom v leafFlag C idx lo len c prevDir sc =
      if hleaf : lo < m ∧ c ≤ K then
        (leafFlag ⟨c, Nat.lt_succ_of_le hleaf.2⟩ (v ⟨lo, hleaf.1⟩)).map fun z ↦ (true, z, sc)
      else
        PMF.pure (false, true, sc) := by
  conv_lhs => rw [descentFrom]
  simp [hge]

end Papers.arxiv_2609_32007
