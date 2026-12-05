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

public import Papers.arxiv_2609_32007.MismatchProtocols
public import Papers.arxiv_2609_32007.HammingWeightOptimality
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Feasibility Threshold, Sample & Reduction Lower Bounds Under Mismatch (`arXiv:2609.32007`, App. B)

This module formalizes Appendix B.1, Appendix B.2, and Proposition B.4 of Appendix B.3
(`optimality_disagreement.tex:1-204`) under standard Lean axioms:

1. `reachable_means_diff_le` (**Lemma B.1**): reachable prover means
   under `(ρ, γ)`-mismatch differ by at most `2 κ*` where `κ* = ρ + (1 - 2 ρ) γ`.
2. `mismatch_impossibility` (**Theorem B.2**): unconditional
   impossibility of any `(ε_c, ε_f)`-IPP with `δ_c + δ_s < 1` when `g < 2 κ*`.
3. `mismatch_sample_lower_bound` (**Theorem B.3**): tight
   `Ω(1 / (η*)²)` verifier sample complexity lower bound for `η* = g - 2 κ* > 0`.
4. `mismatch_query_reduction` (**Proposition B.4**):
   `Ω(1 / g)` verifier query lower bound and `Ω(1 / g²)` total query lower bound.

## Main definitions

* `kappaStar`: sharp feasibility threshold `κ* = ρ + (1 - 2 ρ) γ`.
* `etaStar`: sharp separation gap `η* = g - 2 κ* = η + 2 ρ γ`.
* `etaZero`: pure-corruption separation gap `η_0 = g - 2 ρ`.

## Main results

* `kappaStar_etaStar_relations`: algebraic identities relating `κ*`, `η*`, `κ`, `η`, and `η_0`.
* `reachable_means_diff_le`: Lemma B.1.
* `mismatch_impossibility`: Theorem B.2.
* `mismatch_sample_lower_bound`: Theorem B.3.
* `mismatch_query_reduction`: Proposition B.4.
-/

public section

namespace Papers.arxiv_2609_32007

open Finset PaperLib PaperLib.Probability
open scoped ENNReal

/-! ### Appendix B.1: Sharp Feasibility Threshold `g ≥ 2 κ*` (Lemma B.1 & Theorem B.2) -/

/-- Sharp two-sided mismatch range `κ* := ρ + (1 - 2 ρ) γ = κ - ρ γ`
(`optimality_disagreement.tex:12`). -/
@[expose]
def kappaStar (ρ γ : ℝ) : ℝ :=
  ρ + (1 - 2 * ρ) * γ

/-- Sharp effective separation gap `η* := g - 2 κ* = η + 2 ρ γ`
(`optimality_disagreement.tex:13`). -/
@[expose]
def etaStar (ε_c ε_f ρ γ : ℝ) : ℝ :=
  toleranceGap ε_c ε_f - 2 * kappaStar ρ γ

/-- Pure-corruption effective gap `η_0 := g - 2 ρ` (`= η = η*` when `γ = 0`;
`optimality_disagreement.tex:212`). -/
@[expose]
def etaZero (ε_c ε_f ρ : ℝ) : ℝ :=
  toleranceGap ε_c ε_f - 2 * ρ

/-- Strict positivity `0 < etaZero ε_c ε_f ρ` when `ρ < toleranceGap ε_c ε_f / 2`. -/
theorem etaZero_pos {ε_c ε_f ρ : ℝ} (h : ρ < toleranceGap ε_c ε_f / 2) :
    0 < etaZero ε_c ε_f ρ := by
  unfold etaZero; linarith

/-- Strict upper bound `etaZero ε_c ε_f ρ < toleranceGap ε_c ε_f` when `0 < ρ`. -/
theorem etaZero_lt_toleranceGap {ε_c ε_f ρ : ℝ} (h : 0 < ρ) :
    etaZero ε_c ε_f ρ < toleranceGap ε_c ε_f := by
  unfold etaZero; linarith

@[simp]
theorem two_mul_add_etaZero (ε_c ε_f ρ : ℝ) :
    2 * ρ + etaZero ε_c ε_f ρ = toleranceGap ε_c ε_f := by
  unfold etaZero; ring

/-- Exact algebraic relations `κ* = κ - ρ γ`, `η* = η + 2 ρ γ`, and `κ* = κ` when `γ = 0`. -/
theorem kappaStar_etaStar_relations (ε_c ε_f ρ γ : ℝ) :
    kappaStar ρ γ = mismatchKappa ρ γ - ρ * γ ∧
      etaStar ε_c ε_f ρ γ = mismatchEta ε_c ε_f ρ γ + 2 * ρ * γ ∧
      kappaStar ρ 0 = ρ ∧
      etaStar ε_c ε_f ρ 0 = etaZero ε_c ε_f ρ ∧
      mismatchEta ε_c ε_f ρ 0 = etaZero ε_c ε_f ρ := by
  have hκ := mismatchKappa_sub_rho ρ γ
  have hη := mismatchEta_add_two_mul_kappa ε_c ε_f ρ γ
  have hκ0 := mismatchKappa_sub_rho ρ 0
  have hη0 := mismatchEta_add_two_mul_kappa ε_c ε_f ρ 0
  have hexp1 : (1 - ρ) * γ = γ - ρ * γ := by ring
  have hexp2 : (1 - 2 * ρ) * γ = γ - 2 * (ρ * γ) := by ring
  unfold etaStar etaZero kappaStar
  exact ⟨by linarith, by linarith, by ring, by ring, by linarith⟩

/-- **Lemma B.1 (Range of Prover Means Consistent with `f_V`)** (`\label{lem:reachable-means}`,
`optimality_disagreement.tex:27-45`): for every finite domain `X`, `K ≥ 1`, `ρ, γ ∈ [0, 1 / 2]`
(indeed `ρ ≤ 1 / 2`, `γ ≤ 1 / 2`), distribution `D : PMF X`, and functions `f⁺, f⁻, f_V : X → S_K`,
if both `(f⁺, f_V)` and `(f⁻, f_V)` have bounded `(ρ, γ)`-mismatch with respect to `D`, then
`|μ(f⁺) - μ(f⁻)| ≤ 2 κ*`. -/
theorem reachable_means_diff_le {X : Type*} [Fintype X] {K : ℕ} (hK : 0 < K)
    {D : PMF X} {fPlus fMinus fV : X → ScoreGrid K} {ρ γ : ℝ} (hγ : γ ≤ 1 / 2)
    (hPlus : HasBoundedMismatch D fPlus fV ρ γ)
    (hMinus : HasBoundedMismatch D fMinus fV ρ γ) :
    |scoreMean D fPlus - scoreMean D fMinus| ≤ 2 * kappaStar ρ γ := by
  classical
  obtain ⟨Bp, hDBp, hoffP⟩ := hPlus
  obtain ⟨Bm, hDBm, hoffM⟩ := hMinus
  let B : Set X := Bp ∪ Bm
  have hDB : (D.toOuterMeasure B).toReal ≤ 2 * ρ :=
    (pmf_prob_union_le D Bp Bm).trans (by linarith)
  have hpt : ∀ x : X, |scoreVal (fPlus x) - scoreVal (fMinus x)| ≤
      2 * γ + (1 - 2 * γ) * (if x ∈ B then 1 else 0) := fun x ↦ by
    by_cases hx : x ∈ B
    · simp only [hx, ↓reduceIte, mul_one, add_sub_cancel]
      exact (abs_scoreVal_sub_mem_Icc hK (fPlus x) (fMinus x)).2
    · simp only [hx, ↓reduceIte, mul_zero, add_zero]
      have hnp : x ∉ Bp := fun h ↦ hx (Or.inl h)
      have hnm : x ∉ Bm := fun h ↦ hx (Or.inr h)
      have htri := abs_add_le (scoreVal (fPlus x) - scoreVal (fV x))
        (scoreVal (fV x) - scoreVal (fMinus x))
      rw [sub_add_sub_cancel, abs_sub_comm (scoreVal (fV x)) (scoreVal (fMinus x))] at htri
      linarith [hoffP x hnp, hoffM x hnm]
  have hdiff : scoreMean D fPlus - scoreMean D fMinus =
      ∑ x : X, (D x).toReal * (scoreVal (fPlus x) - scoreVal (fMinus x)) :=
    scoreMean_sub D fPlus fMinus
  calc |scoreMean D fPlus - scoreMean D fMinus|
      ≤ ∑ x : X, (D x).toReal * |scoreVal (fPlus x) - scoreVal (fMinus x)| := by
        rw [hdiff]; refine (abs_sum_le_sum_abs _ _).trans (le_of_eq <| sum_congr rfl fun x _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ x : X, (D x).toReal * (2 * γ + (1 - 2 * γ) * if x ∈ B then 1 else 0) :=
        sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpt x) ENNReal.toReal_nonneg
    _ = 2 * γ + (1 - 2 * γ) * (D.toOuterMeasure B).toReal := by
        have hexp : ∀ x : X, (D x).toReal * (2 * γ + (1 - 2 * γ) * if x ∈ B then 1 else 0) =
            (D x).toReal * (2 * γ) +
              (1 - 2 * γ) * ((D x).toReal * if x ∈ B then 1 else 0) := fun _ ↦ by ring
        simp_rw [hexp]
        rw [sum_add_distrib, ← sum_mul, ← mul_sum, pmf_sum_toReal, one_mul, pmf_prob_eq_sum]
        congr 2; refine sum_congr rfl fun x _ ↦ ?_; by_cases hx : x ∈ B <;> simp [hx]
    _ ≤ 2 * γ + (1 - 2 * γ) * (2 * ρ) := by
        linarith [mul_le_mul_of_nonneg_left hDB (show 0 ≤ 1 - 2 * γ by linarith)]
    _ = 2 * kappaStar ρ γ := by unfold kappaStar; ring

/-- Build a finite 3-point `PMF` assigning probability `w₀` to `b₀`, `w₁` to `b₁`, and `w₂` to `u`
for pairwise distinct `b₀, b₁, u : X` and nonnegative weights summing to `1`. -/
private noncomputable def threePointPMF {X : Type*} [Fintype X] [DecidableEq X]
    (b₀ b₁ u : X) (h01 : b₀ ≠ b₁) (h0u : b₀ ≠ u) (h1u : b₁ ≠ u)
    {w₀ w₁ w₂ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsum : w₀ + w₁ + w₂ = 1) :
    PMF X :=
  ⟨fun x ↦ if x = b₀ then ENNReal.ofReal w₀
           else if x = b₁ then ENNReal.ofReal w₁
           else if x = u then ENNReal.ofReal w₂ else 0, by
    have hfin : ∑ x : X, (if x = b₀ then ENNReal.ofReal w₀
        else if x = b₁ then ENNReal.ofReal w₁
        else if x = u then ENNReal.ofReal w₂ else 0) = 1 := by
      have hs : ({b₀, b₁, u} : Finset X) ⊆ univ := subset_univ _
      rw [← sum_subset hs (fun x _ hx ↦ by simp only [mem_insert, mem_singleton, not_or] at hx
                                           simp [hx.1, hx.2.1, hx.2.2]),
        sum_insert (by simp [h01, h0u]), sum_insert (by simp [h1u]), sum_singleton]
      simp only [↓reduceIte, h1u.symm, h01.symm, h0u.symm]
      rw [← ENNReal.ofReal_add hw₁ hw₂, ← ENNReal.ofReal_add hw₀ (by positivity),
        show w₀ + (w₁ + w₂) = 1 by linarith, ENNReal.ofReal_one]
    rw [← hfin]; exact hasSum_fintype _⟩

private lemma threePointPMF_toReal {X : Type*} [Fintype X] [DecidableEq X]
    (b₀ b₁ u : X) (h01 : b₀ ≠ b₁) (h0u : b₀ ≠ u) (h1u : b₁ ≠ u)
    {w₀ w₁ w₂ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsum : w₀ + w₁ + w₂ = 1)
    (g : X → ℝ) :
    let D := threePointPMF b₀ b₁ u h01 h0u h1u hw₀ hw₁ hw₂ hsum
    (D b₀).toReal = w₀ ∧ (D b₁).toReal = w₁ ∧ (D u).toReal = w₂ ∧
      ∑ x : X, (D x).toReal * g x = w₀ * g b₀ + w₁ * g b₁ + w₂ * g u := by
  intro D
  have happ : ∀ x : X, D x = if x = b₀ then ENNReal.ofReal w₀
      else if x = b₁ then ENNReal.ofReal w₁
      else if x = u then ENNReal.ofReal w₂ else 0 := fun _ ↦ rfl
  have hb₀ : (D b₀).toReal = w₀ := by rw [happ]; simp [ENNReal.toReal_ofReal hw₀]
  have hb₁ : (D b₁).toReal = w₁ := by rw [happ]; simp [h01.symm, ENNReal.toReal_ofReal hw₁]
  have hu : (D u).toReal = w₂ := by rw [happ]; simp [h0u.symm, h1u.symm, ENNReal.toReal_ofReal hw₂]
  refine ⟨hb₀, hb₁, hu, ?_⟩
  rw [← sum_subset (subset_univ ({b₀, b₁, u} : Finset X)) (fun x _ hx ↦ by
      simp only [mem_insert, mem_singleton, not_or] at hx
      rw [happ]; simp [hx.1, hx.2.1, hx.2.2]),
    sum_insert (by simp [h01, h0u]), sum_insert (by simp [h1u]), sum_singleton,
    hb₀, hb₁, hu, add_assoc]

/-- **Theorem B.2 (Impossibility Beyond `g = 2 κ*`)** (`\label{thm:mismatch-impossibility}`,
`optimality_disagreement.tex:47-86`): for every `K ≥ 1`, `ρ, γ ∈ [0, 1 / 2]` with `γ ∈ S_K`
(`γ = t / K` for some `t : ℕ`), `0 ≤ ε_c < ε_f ≤ 1` with `ε_f < ε_c + 2 κ* ≤ 1`, finite domain `X`
with `|X| ≥ 3`, and errors `δ_c + δ_s < 1` (in particular `(1 / 3, 1 / 3)`), at claimed mean
`σ = ε_c + 2 κ* ∈ [0, 1]` there exists *no* `(δ_c, δ_s)`-error black-box `(ε_c, ε_f)`-IPP —
regardless of its sample, query, communication, or round complexity. -/
theorem mismatch_impossibility {X : Type} [Fintype X] (hcard : 3 ≤ Fintype.card X)
    {K t : ℕ} (hK : 0 < K) {ρ γ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 1 / 2)
    (hγ0 : 0 ≤ γ) (hγ2 : γ ≤ 1 / 2) (hγ_grid : (t : ℝ) / (K : ℝ) = γ)
    {ε_c ε_f δ_c δ_s : ℝ} (hεc : 0 ≤ ε_c) (_hε : ε_c < ε_f)
    (himp : ε_f < ε_c + 2 * kappaStar ρ γ) (_hσ1 : ε_c + 2 * kappaStar ρ γ ≤ 1)
    (hδ : δ_c + δ_s < 1)
    (P : OracleProtocol X (ScoreGrid K) X (ScoreGrid K) X) :
    ¬ IsMismatchBBIPPWithErrors X K ρ γ (ε_c + 2 * kappaStar ρ γ) ε_c ε_f δ_c δ_s P := by
  classical
  intro hipp
  have hK_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have h2t_le : 2 * t ≤ K := by
    have : (2 * (t : ℝ)) ≤ (K : ℝ) := by
      have ht : (t : ℝ) = γ * (K : ℝ) := (div_eq_iff hK_r.ne').mp hγ_grid
      nlinarith
    exact_mod_cast this
  -- Extract 3 distinct points `b₀, b₁, u : X` from `3 ≤ Fintype.card X`.
  let emb : Fin 3 ↪ X :=
    (Fin.castLEOrderEmb hcard).toEmbedding.trans (Fintype.equivFin X).symm.toEmbedding
  let b₀ := emb 0; let b₁ := emb 1; let u := emb 2
  have h01 : b₀ ≠ b₁ := fun h ↦ (by decide : (0 : Fin 3) ≠ 1) (emb.injective h)
  have h0u : b₀ ≠ u := fun h ↦ (by decide : (0 : Fin 3) ≠ 2) (emb.injective h)
  have h1u : b₁ ≠ u := fun h ↦ (by decide : (1 : Fin 3) ≠ 2) (emb.injective h)
  let D := threePointPMF b₀ b₁ u h01 h0u h1u hρ0 hρ0 (show 0 ≤ 1 - 2 * ρ by linarith) (by ring)
  have hD := threePointPMF_toReal b₀ b₁ u h01 h0u h1u hρ0 hρ0
    (show 0 ≤ 1 - 2 * ρ by linarith) (by ring)
  let s0 : ScoreGrid K := ⟨0, Nat.succ_pos K⟩
  let sK : ScoreGrid K := ⟨K, Nat.lt_succ_self K⟩
  let st : ScoreGrid K := ⟨t, by omega⟩
  let s2t : ScoreGrid K := ⟨2 * t, by omega⟩
  have hs0 : scoreVal s0 = 0 := by dsimp only [s0]; rw [scoreVal_mk]; simp
  have hsK : scoreVal sK = 1 := by simp [sK, hK_r.ne']
  have hst : scoreVal st = γ := by simpa [st] using hγ_grid
  have hs2t : scoreVal s2t = 2 * γ := by
    simp only [s2t, scoreVal_mk, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, hγ_grid]
  let fV : X → ScoreGrid K := fun x ↦ if x = b₀ then s0 else if x = b₁ then sK else st
  let fPlus : X → ScoreGrid K := fun x ↦ if x = b₀ then sK else if x = b₁ then sK else s2t
  let fMinus : X → ScoreGrid K := fun x ↦ s0
  have hsing_prob : ∀ z : X, (D.toOuterMeasure {z}).toReal = (D z).toReal := fun z ↦ by
    rw [pmf_prob_eq_sum, sum_eq_single z]
    · simp
    · intro x _ hx; simp [hx]
    · intro hm; exact absurd (mem_univ z) hm
  have hmisP : HasBoundedMismatch D fPlus fV ρ γ := by
    refine ⟨{b₀}, by rw [hsing_prob, (hD (fun _ ↦ 0)).1], fun x hx ↦ ?_⟩
    have hx0 : x ≠ b₀ := by simpa using hx
    dsimp only [fPlus, fV]; simp only [hx0, ↓reduceIte]
    by_cases hx1 : x = b₁
    · simp only [hx1, ↓reduceIte, sub_self, abs_zero]; exact hγ0
    · simp only [hx1, ↓reduceIte, hs2t, hst]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmisM : HasBoundedMismatch D fMinus fV ρ γ := by
    refine ⟨{b₁}, by rw [hsing_prob, (hD (fun _ ↦ 0)).2.1], fun x hx ↦ ?_⟩
    have hx1 : x ≠ b₁ := by simpa using hx
    dsimp only [fMinus, fV]
    by_cases hx0 : x = b₀
    · simp only [hx0, ↓reduceIte, sub_self, abs_zero]; exact hγ0
    · simp only [hx0, hx1, ↓reduceIte, hs0, hst]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  let instY : MismatchInstance X K ρ γ := ⟨D, fPlus, fV, hmisP⟩
  let instN : MismatchInstance X K ρ γ := ⟨D, fMinus, fV, hmisM⟩
  have hμP : scoreMean D fPlus = 2 * kappaStar ρ γ := by
    rw [scoreMean_eq_sum, (hD (fun x ↦ scoreVal (fPlus x))).2.2.2]
    simp only [fPlus, ↓reduceIte, h01.symm, h0u.symm, h1u.symm, hsK, hs2t, kappaStar]; ring
  have hμM : scoreMean D fMinus = 0 := by rw [scoreMean_const, hs0]
  have hclose : mismatchDist instY (ε_c + 2 * kappaStar ρ γ) ≤ ε_c := by
    simp only [instY, mismatchDist_mk, hμP,
      show 2 * kappaStar ρ γ - (ε_c + 2 * kappaStar ρ γ) = -ε_c by ring,
      abs_neg, abs_of_nonneg hεc, le_rfl]
  have hfar : ε_f < mismatchDist instN (ε_c + 2 * kappaStar ρ γ) := by
    have hσ0 : 0 ≤ ε_c + 2 * kappaStar ρ γ := by linarith
    simp only [instN, mismatchDist_mk, hμM, zero_sub, abs_neg, abs_of_nonneg hσ0]
    exact himp
  have hyes := hipp.2.2.2.1 instY hclose
  have hno := hipp.2.2.2.2 instN hfar (P.honestStrategy fPlus D)
  dsimp only [instY, instN] at hyes hno
  rw [P.honestAcceptProb_eq_acceptProbAgainst] at hyes
  linarith

/-! ### Appendix B.2: Sample Complexity Lower Bound `Ω(1 / (η*)²)` (Theorem B.3) -/

/-- Build a 4-point `PMF` on pairwise distinct points `x₀, x₁, x₂, x₃ : X` with nonnegative weights
summing to `1`. -/
private noncomputable def fourPointPMF {X : Type*} [Fintype X] [DecidableEq X]
    (e : Fin 4 ↪ X) (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i : Fin 4, w i = 1) :
    PMF X :=
  ⟨fun x ↦ ∑ i : Fin 4, if x = e i then ENNReal.ofReal (w i) else 0, by
    have hfin : ∑ x : X, ∑ i : Fin 4, (if x = e i then ENNReal.ofReal (w i) else 0) = 1 := by
      rw [sum_comm]
      simp only [sum_ite_eq', mem_univ, ↓reduceIte]
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw i, hsum, ENNReal.ofReal_one]
    rw [← hfin]; exact hasSum_fintype _⟩

private lemma fourPointPMF_spec {X : Type*} [Fintype X] [DecidableEq X]
    (e : Fin 4 ↪ X) (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i : Fin 4, w i = 1) :
    let D := fourPointPMF e w hw hsum
    (∀ i : Fin 4, (D (e i)).toReal = w i) ∧
      (∀ x : X, (∀ i : Fin 4, x ≠ e i) → D x = 0) ∧
      (∀ g : X → ℝ, ∑ x : X, (D x).toReal * g x = ∑ i : Fin 4, w i * g (e i)) := by
  intro D
  have hval : ∀ i : Fin 4, D (e i) = ENNReal.ofReal (w i) := fun i ↦ by
    change ∑ j : Fin 4, (if e i = e j then ENNReal.ofReal (w j) else 0) = _
    rw [sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : e i ≠ e j := fun h ↦ hji (e.injective h).symm
      simp [hne]
    · intro hm; exact absurd (mem_univ i) hm
  have hout : ∀ x : X, (∀ i : Fin 4, x ≠ e i) → D x = 0 := fun x hx ↦ by
    change ∑ i : Fin 4, (if x = e i then ENNReal.ofReal (w i) else 0) = 0
    exact sum_eq_zero fun i _ ↦ by simp [hx i]
  have htr : ∀ i : Fin 4, (D (e i)).toReal = w i := fun i ↦ by
    rw [hval i, ENNReal.toReal_ofReal (hw i)]
  refine ⟨htr, hout, fun g ↦ ?_⟩
  rw [← sum_subset (subset_univ (univ.image e)) fun x _ hx ↦ by
      have : ∀ i : Fin 4, x ≠ e i := fun i he ↦ hx (mem_image.mpr ⟨i, mem_univ i, he.symm⟩)
      simp [hout x this],
    sum_image fun _ _ _ _ h ↦ e.injective h]
  exact sum_congr rfl fun i _ ↦ by rw [htr i]

/-- **Theorem B.3 (Sample Complexity Lower Bound `Ω(1 / (η*)²)`)**
(`\label{thm:mismatch-sample-lb}`, `optimality_disagreement.tex:98-175`): for every finite domain
`X` with `|X| ≥ 4`, score resolution `K ≥ 1`, mismatch parameters `ρ, γ ∈ [0, 1 / 2)` with
`γ = t / K ∈ S_K`, tolerances `0 ≤ ε_c < ε_f ≤ 1` with `η* = g - 2 κ* > 0`, error `δ ∈ (0, 1 / 2)`,
interior margin `α ∈ (0, 1 / 2)`, and claimed mean `σ ∈ [0, 1]` satisfying the interior condition
`p_Y := (σ + ε_c) / ((1 - 2 ρ)(1 - 2 γ)) ∈ [α, 1 - α]` and
`p_N := p_Y + 2 η* / ((1 - 2 ρ)(1 - 2 γ)) ∈ [α, 1 - α]`, every `(δ, δ)`-error black-box
`(ε_c, ε_f)`-IPP with verifier sample bound `s` obeys
`s ≥ α (1 - α) (1 - 2 ρ) (1 - 2 γ)² (1 - 2 δ)² / (2 (η*)²) = Ω(1 / (η*)²)`
(even against computationally unbounded provers and unlimited query, communication, and round
complexity). -/
theorem mismatch_sample_lower_bound {X : Type} [Fintype X] (hcard : 4 ≤ Fintype.card X)
    {K t : ℕ} (hK : 0 < K) {ρ γ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 1 / 2)
    (hγ0 : 0 ≤ γ) (hγ2 : γ < 1 / 2) (hγ_grid : (t : ℝ) / (K : ℝ) = γ)
    {σ ε_c ε_f δ α : ℝ} (_hσ0 : 0 ≤ σ) (_hσ1 : σ ≤ 1)
    (hεc : 0 ≤ ε_c) (_hε : ε_c < ε_f) (_hεf : ε_f ≤ 1)
    (hηs : 0 < etaStar ε_c ε_f ρ γ)
    (hδ0 : 0 < δ) (hδ2 : δ < 1 / 2) (hα0 : 0 < α) (hα2 : α < 1 / 2)
    (hpY : (σ + ε_c) / ((1 - 2 * ρ) * (1 - 2 * γ)) ∈ Set.Icc α (1 - α))
    (hpN : (σ + ε_c + 2 * etaStar ε_c ε_f ρ γ) / ((1 - 2 * ρ) * (1 - 2 * γ)) ∈
      Set.Icc α (1 - α))
    (P : OracleProtocol X (ScoreGrid K) X (ScoreGrid K) X) {s : ℕ}
    (hipp : IsMismatchBBIPPWithErrors X K ρ γ σ ε_c ε_f δ δ P)
    (hS : ∀ fV : X → ScoreGrid K, P.VerifierSamplesAtMost fV s) :
    α * (1 - α) * (1 - 2 * ρ) * (1 - 2 * γ) ^ 2 * (1 - 2 * δ) ^ 2 /
        (2 * (etaStar ε_c ε_f ρ γ) ^ 2) ≤ (s : ℝ) := by
  classical
  have hK_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have h2t_lt : 2 * t < K := by
    have ht : (t : ℝ) = γ * (K : ℝ) := (div_eq_iff hK_r.ne').mp hγ_grid
    exact_mod_cast (show 2 * (t : ℝ) < (K : ℝ) by nlinarith)
  have h12ρ : 0 < 1 - 2 * ρ := by linarith
  have h12γ : 0 < 1 - 2 * γ := by linarith
  have hprod_pos : 0 < (1 - 2 * ρ) * (1 - 2 * γ) := mul_pos h12ρ h12γ
  set ηs := etaStar ε_c ε_f ρ γ
  set pY := (σ + ε_c) / ((1 - 2 * ρ) * (1 - 2 * γ))
  set pN := (σ + ε_c + 2 * ηs) / ((1 - 2 * ρ) * (1 - 2 * γ))
  -- Four distinct domain elements `b₀ = e 0, b₁ = e 1, u₀ = e 2, u₁ = e 3`.
  let e : Fin 4 ↪ X :=
    (Fin.castLEOrderEmb hcard).toEmbedding.trans (Fintype.equivFin X).symm.toEmbedding
  let mkW (p : ℝ) : Fin 4 → ℝ := ![ρ, ρ, (1 - 2 * ρ) * (1 - p), (1 - 2 * ρ) * p]
  have hmkW_nn : ∀ {p : ℝ}, p ∈ Set.Icc α (1 - α) → ∀ i, 0 ≤ mkW p i := fun {p} hp i ↦ by
    have hp0 : 0 ≤ p := by linarith [hp.1]
    have hp1 : 0 ≤ 1 - p := by linarith [hp.2]
    fin_cases i <;> dsimp [mkW]
    · exact hρ0
    · exact hρ0
    · exact mul_nonneg h12ρ.le hp1
    · exact mul_nonneg h12ρ.le hp0
  have hmkW_sum : ∀ p : ℝ, ∑ i : Fin 4, mkW p i = 1 := fun p ↦ by
    simp [Fin.sum_univ_four, mkW]; ring
  let DY := fourPointPMF e (mkW pY) (hmkW_nn hpY) (hmkW_sum pY)
  let DN := fourPointPMF e (mkW pN) (hmkW_nn hpN) (hmkW_sum pN)
  have hDY := fourPointPMF_spec e (mkW pY) (hmkW_nn hpY) (hmkW_sum pY)
  have hDN := fourPointPMF_spec e (mkW pN) (hmkW_nn hpN) (hmkW_sum pN)
  -- Fixed verifier evaluator `f_V = (0, 1, γ, 1 - γ)` and YES/NO prover evaluators `f_Y, f_N`.
  let s0 : ScoreGrid K := ⟨0, Nat.succ_pos K⟩
  let sK : ScoreGrid K := ⟨K, Nat.lt_succ_self K⟩
  let st : ScoreGrid K := ⟨t, by omega⟩
  let sKt : ScoreGrid K := ⟨K - t, by omega⟩
  let s2t : ScoreGrid K := ⟨2 * t, by omega⟩
  let sK2t : ScoreGrid K := ⟨K - 2 * t, by omega⟩
  have hsc : scoreVal s0 = 0 ∧ scoreVal sK = 1 ∧ scoreVal st = γ ∧
      scoreVal sKt = 1 - γ ∧ scoreVal s2t = 2 * γ ∧ scoreVal sK2t = 1 - 2 * γ := by
    refine ⟨by dsimp only [s0]; rw [scoreVal_mk]; simp, by simp [sK, hK_r.ne'],
      by simpa [st] using hγ_grid, ?_, ?_, ?_⟩
    · simp only [sKt, scoreVal_mk, Nat.cast_sub (by omega : t ≤ K), sub_div, div_self hK_r.ne',
        hγ_grid]
    · simp only [s2t, scoreVal_mk, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, hγ_grid]
    · simp only [sK2t, scoreVal_mk, Nat.cast_sub (by omega : 2 * t ≤ K), Nat.cast_mul,
        Nat.cast_ofNat, sub_div, div_self hK_r.ne', mul_div_assoc, hγ_grid]
  let fV : X → ScoreGrid K := fun x ↦
    if x = e 0 then s0 else if x = e 1 then sK else if x = e 3 then sKt else st
  let fY : X → ScoreGrid K := fun x ↦ if x = e 3 then sK2t else s0
  let fN : X → ScoreGrid K := fun x ↦
    if x = e 0 then sK else if x = e 1 then sK else if x = e 3 then sK else s2t
  have hne : ∀ i j : Fin 4, i ≠ j → e i ≠ e j := fun i j h he ↦ h (e.injective he)
  have hsing : ∀ (D : PMF X) (z : X), (D.toOuterMeasure {z}).toReal = (D z).toReal := fun D z ↦ by
    rw [pmf_prob_eq_sum, sum_eq_single z]
    · simp
    · intro x _ hx; simp [hx]
    · intro hm; exact absurd (mem_univ z) hm
  have hmisY : HasBoundedMismatch DY fY fV ρ γ := by
    refine ⟨{e 1}, by rw [hsing, hDY.1 1]; simp [mkW], fun x hx ↦ ?_⟩
    have hx1 : x ≠ e 1 := by simpa using hx
    dsimp only [fY, fV]
    by_cases hx0 : x = e 0
    · subst hx0
      simp only [hne 0 3 (by decide), ↓reduceIte, sub_self, abs_zero]; exact hγ0
    · simp only [hx0, hx1, ↓reduceIte]
      by_cases hx3 : x = e 3
      · simp only [hx3, ↓reduceIte, hsc.2.2.2.1, hsc.2.2.2.2.2]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · simp only [hx3, ↓reduceIte, hsc.1, hsc.2.2.1]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmisN : HasBoundedMismatch DN fN fV ρ γ := by
    refine ⟨{e 0}, by rw [hsing, hDN.1 0]; simp [mkW], fun x hx ↦ ?_⟩
    have hx0 : x ≠ e 0 := by simpa using hx
    dsimp only [fN, fV]; simp only [hx0, ↓reduceIte]
    by_cases hx1 : x = e 1
    · simp only [hx1, ↓reduceIte, sub_self, abs_zero]; exact hγ0
    · simp only [hx1, ↓reduceIte]
      by_cases hx3 : x = e 3
      · simp only [hx3, ↓reduceIte, hsc.2.1, hsc.2.2.2.1]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · simp only [hx3, ↓reduceIte, hsc.2.2.2.2.1, hsc.2.2.1]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Exact YES and NO means: `μ_{D_Y}(f_Y) = σ + ε_c` and `μ_{D_N}(f_N) = σ + ε_f + η* > σ + ε_f`!
  have hμY : scoreMean DY fY = σ + ε_c := by
    rw [scoreMean_eq_sum, hDY.2.2]
    simp only [Fin.sum_univ_four, mkW, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, fY, hne 0 3 (by decide), hne 1 3 (by decide), hne 2 3 (by decide),
      ↓reduceIte, hsc.1, hsc.2.2.2.2.2, mul_zero, zero_add]
    have h1 : (1 - 2 * ρ) * pY * (1 - 2 * γ) = ((1 - 2 * ρ) * (1 - 2 * γ)) * pY := by ring
    rw [h1, mul_div_cancel₀ _ hprod_pos.ne']
  have hμN : scoreMean DN fN = σ + ε_f + ηs := by
    rw [scoreMean_eq_sum, hDN.2.2]
    simp only [Fin.sum_univ_four, mkW, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, fN, hne 1 0 (by decide), hne 2 0 (by decide), hne 2 1 (by decide),
      hne 2 3 (by decide), hne 3 0 (by decide), hne 3 1 (by decide), ↓reduceIte,
      hsc.2.1, hsc.2.2.2.2.1]
    have h1 : ρ * 1 + ρ * 1 + (1 - 2 * ρ) * (1 - pN) * (2 * γ) + (1 - 2 * ρ) * pN * 1 =
        2 * kappaStar ρ γ + ((1 - 2 * ρ) * (1 - 2 * γ)) * pN := by
      unfold kappaStar; ring
    rw [h1, mul_div_cancel₀ _ hprod_pos.ne']
    have : ηs = (ε_f - ε_c) - 2 * kappaStar ρ γ := rfl
    linarith
  have hclose : mismatchDist ⟨DY, fY, fV, hmisY⟩ σ ≤ ε_c := by
    simp only [mismatchDist_mk, hμY, add_sub_cancel_left, abs_of_nonneg hεc, le_rfl]
  have hfar : ε_f < mismatchDist ⟨DN, fN, fV, hmisN⟩ σ := by
    have : 0 < ε_f + ηs := by linarith
    simp only [mismatchDist_mk, hμN, show σ + ε_f + ηs - σ = ε_f + ηs by ring,
      abs_of_pos this]; linarith
  -- Pre-sampling coupling + data-processing + Pinsker!
  let C := P.honestStrategy fY DY
  obtain ⟨ker, hker⟩ := P.exists_preSample_kernel fV (hS fV) C
  have haccY : 1 - δ ≤ (((iidSamples DY s).bind ker).toOuterMeasure {true}).toReal := by
    rw [← pmf_bool_true_eq_outerMeasure, ← hker DY]
    exact hipp.2.2.2.1 ⟨DY, fY, fV, hmisY⟩ hclose
  have haccN : (((iidSamples DN s).bind ker).toOuterMeasure {true}).toReal ≤ δ := by
    rw [← pmf_bool_true_eq_outerMeasure, ← hker DN]
    exact hipp.2.2.2.2 ⟨DN, fN, fV, hmisN⟩ hfar C
  have hsupp : DY.support ⊆ DN.support := by
    intro x hx
    rw [PMF.mem_support_iff] at hx ⊢
    by_cases him : ∃ i : Fin 4, x = e i
    · obtain ⟨i, rfl⟩ := him
      intro h0
      have htr0 : (DN (e i)).toReal = 0 := by simp [h0]
      rw [hDN.1 i] at htr0
      fin_cases i
      · have hρ_eq : ρ = 0 := by simpa [mkW] using htr0
        have : (DY (e 0)).toReal = 0 := by rw [hDY.1 0]; simp [mkW, hρ_eq]
        exact hx ((ENNReal.toReal_eq_zero_iff _).mp this |>.resolve_right (PMF.apply_ne_top _ _))
      · have hρ_eq : ρ = 0 := by simpa [mkW] using htr0
        have : (DY (e 1)).toReal = 0 := by rw [hDY.1 1]; simp [mkW, hρ_eq]
        exact hx ((ENNReal.toReal_eq_zero_iff _).mp this |>.resolve_right (PMF.apply_ne_top _ _))
      · dsimp [mkW] at htr0
        have hpos2 : 0 < (1 - 2 * ρ) * (1 - pN) := mul_pos h12ρ (by linarith [hpN.2])
        linarith
      · dsimp [mkW] at htr0
        have hpos3 : 0 < (1 - 2 * ρ) * pN := mul_pos h12ρ (by linarith [hpN.1])
        linarith
    · push Not at him; exact absurd (hDY.2.1 x him) hx
  have hpinsker := postprocess_iidSamples_pinsker hsupp s ker {true}
  -- KL upper bound via 2-stage Bernoulli mixture + `pmfKL_bind_le` + `pmfKL_map_le`!
  have hkl_ub : pmfKL DY DN ≤ (1 - 2 * ρ) * binaryKL pY pN := by
    let ber (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF Bool :=
      ⟨fun b ↦ if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q), by
        have hf : ∑ b : Bool, (if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) = 1 := by
          rw [Fintype.sum_bool]
          simp only [↓reduceIte, Bool.false_eq_true]
          rw [← ENNReal.ofReal_add hq0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]
        rw [← hf]; exact hasSum_fintype _⟩
    have hber : ∀ q hq0 hq1, ((ber q hq0 hq1) true).toReal = q ∧
        ((ber q hq0 hq1) false).toReal = 1 - q := fun q hq0 _hq1 ↦
      ⟨ENNReal.toReal_ofReal hq0, ENNReal.toReal_ofReal (by linarith)⟩
    have h12_0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have h12_1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    have h2ρ0 : 0 ≤ 2 * ρ := by linarith
    have h2ρ1 : 2 * ρ ≤ 1 := by linarith
    have hpY0 : 0 ≤ pY := by linarith [hpY.1]
    have hpY1 : pY ≤ 1 := by linarith [hpY.2]
    have hpN0 : 0 ≤ pN := by linarith [hpN.1]
    have hpN1 : pN ≤ 1 := by linarith [hpN.2]
    let bhalf := ber (1 / 2) h12_0 h12_1
    have hkl_half : pmfKL bhalf bhalf ≤ 0 := by
      rw [pmfKL_bool_eq_binaryKL, (hber (1 / 2) h12_0 h12_1).1]
      exact (binaryKL_le_sq_div (p := 1 / 2) (q := 1 / 2)
        h12_0 h12_1 (by norm_num) (by norm_num)).trans (by norm_num)
    let μ₁ := ber (2 * ρ) h2ρ0 h2ρ1
    have hkl_μ₁ : pmfKL μ₁ μ₁ ≤ 0 := by
      rcases eq_or_lt_of_le hρ0 with rfl | hρp
      · have heq : μ₁ = bhalf.map (fun _ ↦ false) := by
          ext b
          have hb : ∀ c, bhalf c = ENNReal.ofReal (1 / 2) := fun c ↦ by
            change (if c = true then ENNReal.ofReal (1 / 2) else ENNReal.ofReal (1 - 1 / 2)) = _
            cases c <;> norm_num
          have hm : ∀ c, μ₁ c = if c then 0 else 1 := fun c ↦ by
            change (if c = true then ENNReal.ofReal (2 * 0) else ENNReal.ofReal (1 - 2 * 0)) = _
            cases c <;> simp
          rw [hm b, PMF.map_apply, tsum_fintype (L := .unconditional _), Fintype.sum_bool, hb, hb]
          cases b
          · simp only [↓reduceIte, Bool.false_eq_true]
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
          · simp
        rw [heq]; exact (pmfKL_map_le Set.Subset.rfl _).trans hkl_half
      · rw [pmfKL_bool_eq_binaryKL, (hber (2 * ρ) h2ρ0 h2ρ1).1]
        exact (binaryKL_le_sq_div (p := 2 * ρ) (q := 2 * ρ)
          h2ρ0 h2ρ1 (by linarith) (by linarith)).trans (by norm_num)
    let kern (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b₁ : Bool) : PMF X :=
      if b₁ then bhalf.map (fun b₂ ↦ if b₂ then e 0 else e 1)
      else (ber q hq0 hq1).map (fun b₂ ↦ if b₂ then e 3 else e 2)
    have hmix_eq : ∀ (q : ℝ) (hq : q ∈ Set.Icc α (1 - α)),
        μ₁.bind (kern q (by linarith [hq.1]) (by linarith [hq.2])) =
          fourPointPMF e (mkW q) (hmkW_nn hq) (hmkW_sum q) := fun q hq ↦ by
      have hq0 : 0 ≤ q := by linarith [hq.1]
      have hq1 : q ≤ 1 := by linarith [hq.2]
      have hspec := fourPointPMF_spec e (mkW q) (hmkW_nn hq) (hmkW_sum q)
      have hmap_tr : ∀ (ν₀ : PMF Bool) (iT iF : Fin 4), iT ≠ iF → ∀ x : X,
          ((ν₀.map fun b ↦ if b then e iT else e iF) x).toReal =
            if x = e iT then (ν₀ true).toReal else if x = e iF then (ν₀ false).toReal else 0 :=
        fun ν₀ iT iF hij x ↦ by
          rw [PMF.map_apply, tsum_fintype (L := .unconditional _), Fintype.sum_bool,
            ENNReal.toReal_add (by split_ifs <;> simp [PMF.apply_ne_top])
              (by split_ifs <;> simp [PMF.apply_ne_top])]
          by_cases h1 : x = e iT
          · simp [h1, hne iT iF hij]
          · by_cases h2 : x = e iF <;> simp [h1, h2, hne iF iT hij.symm]
      ext x
      refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ x) (PMF.apply_ne_top _ x)).mp ?_
      rw [PMF.bind_apply, tsum_fintype (L := .unconditional _), Fintype.sum_bool,
        ENNReal.toReal_add
          (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
          (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, (hber (2 * ρ) h2ρ0 h2ρ1).1,
        (hber (2 * ρ) h2ρ0 h2ρ1).2]
      simp only [kern, ↓reduceIte, Bool.false_eq_true]
      rw [hmap_tr bhalf 0 1 (by decide) x, hmap_tr _ 3 2 (by decide) x,
        (hber (1 / 2) h12_0 h12_1).1, (hber (1 / 2) h12_0 h12_1).2,
        (hber q hq0 hq1).1, (hber q hq0 hq1).2]
      by_cases him : ∃ i : Fin 4, x = e i
      · obtain ⟨i, rfl⟩ := him
        rw [hspec.1 i]
        fin_cases i <;>
          simp [mkW, hne 0 2 (by decide), hne 0 3 (by decide),
            hne 1 0 (by decide), hne 1 2 (by decide), hne 1 3 (by decide),
            hne 2 0 (by decide), hne 2 1 (by decide), hne 2 3 (by decide),
            hne 3 0 (by decide), hne 3 1 (by decide)] <;> ring
      · push Not at him
        rw [hspec.2.1 x him, ENNReal.toReal_zero]
        simp [him 0, him 1, him 2, him 3]
    let pN_ber := ber pN hpN0 hpN1
    have hpN_supp : ∀ b : Bool, b ∈ pN_ber.support := fun b ↦ by
      rw [PMF.mem_support_iff]
      intro h0; have htr : (pN_ber b).toReal = 0 := by simp [h0]
      cases b
      · rw [(hber pN hpN0 hpN1).2] at htr; linarith [hpN.2]
      · rw [(hber pN hpN0 hpN1).1] at htr; linarith [hpN.1]
    have hfg : ∀ b₁ ∈ μ₁.support,
        (kern pY hpY0 hpY1 b₁).support ⊆ (kern pN hpN0 hpN1 b₁).support := by
      intro b₁ _; cases b₁
      · simp only [kern, Bool.false_eq_true, ↓reduceIte, PMF.support_map]
        exact Set.image_mono fun b _ ↦ hpN_supp b
      · exact Set.Subset.rfl
    have hDY_eq : DY = μ₁.bind (kern pY hpY0 hpY1) := (hmix_eq pY hpY).symm
    have hDN_eq : DN = μ₁.bind (kern pN hpN0 hpN1) := (hmix_eq pN hpN).symm
    rw [hDY_eq, hDN_eq]
    have hch := pmfKL_bind_le Set.Subset.rfl hfg
    rw [Fintype.sum_bool, (hber (2 * ρ) h2ρ0 h2ρ1).1, (hber (2 * ρ) h2ρ0 h2ρ1).2] at hch
    have hkt : pmfKL (kern pY hpY0 hpY1 true) (kern pN hpN0 hpN1 true) ≤ 0 :=
      (pmfKL_map_le Set.Subset.rfl _).trans hkl_half
    have hkf : pmfKL (kern pY hpY0 hpY1 false) (kern pN hpN0 hpN1 false) ≤ binaryKL pY pN := by
      refine (pmfKL_map_le (fun b _ ↦ hpN_supp b) _).trans (le_of_eq ?_)
      rw [pmfKL_bool_eq_binaryKL, (hber pY hpY0 hpY1).1, (hber pN hpN0 hpN1).1]
    have h0t : 2 * ρ * pmfKL (kern pY hpY0 hpY1 true) (kern pN hpN0 hpN1 true) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h2ρ0 hkt
    have h1f : (1 - 2 * ρ) * pmfKL (kern pY hpY0 hpY1 false) (kern pN hpN0 hpN1 false) ≤
        (1 - 2 * ρ) * binaryKL pY pN :=
      mul_le_mul_of_nonneg_left hkf h12ρ.le
    linarith
  have h1α : 0 < 1 - α := by linarith
  have ha_pos : 0 < α * (1 - α) := mul_pos hα0 h1α
  have hkl_le : pmfKL DY DN ≤
      4 * ηs ^ 2 / ((1 - 2 * ρ) * (1 - 2 * γ) ^ 2 * α * (1 - α)) := by
    have hbin := binaryKL_le_sq_div (p := pY) (q := pN) (by linarith [hpY.1]) (by linarith [hpY.2])
      (by linarith [hpN.1]) (by linarith [hpN.2])
    have hdiff : pY - pN = -(2 * ηs / ((1 - 2 * ρ) * (1 - 2 * γ))) := by
      dsimp [pY, pN]; rw [← sub_div]; ring
    have hden : α * (1 - α) ≤ pN * (1 - pN) := by
      have hid : pN * (1 - pN) - α * (1 - α) = (pN - α) * (1 - α - pN) := by ring
      have hnn := mul_nonneg (show 0 ≤ pN - α by linarith [hpN.1])
        (show 0 ≤ 1 - α - pN by linarith [hpN.2])
      linarith
    have h1 : binaryKL pY pN ≤
        (2 * ηs / ((1 - 2 * ρ) * (1 - 2 * γ))) ^ 2 / (α * (1 - α)) := by
      refine hbin.trans ?_
      rw [hdiff, neg_sq]
      exact div_le_div_of_nonneg_left (by positivity) ha_pos hden
    have halg : (1 - 2 * ρ) * ((2 * ηs / ((1 - 2 * ρ) * (1 - 2 * γ))) ^ 2 / (α * (1 - α))) =
        4 * ηs ^ 2 / ((1 - 2 * ρ) * (1 - 2 * γ) ^ 2 * α * (1 - α)) := by
      rw [div_pow, div_div, ← mul_div_assoc,
        div_eq_div_iff (by positivity) (by positivity)]
      ring
    exact hkl_ub.trans ((mul_le_mul_of_nonneg_left h1 h12ρ.le).trans_eq halg)
  have hgap_sq : 2 * (1 - 2 * δ) ^ 2 ≤ (s : ℝ) * pmfKL DY DN := by
    have hdiff : 1 - 2 * δ ≤
        (((iidSamples DY s).bind ker).toOuterMeasure {true}).toReal -
        (((iidSamples DN s).bind ker).toOuterMeasure {true}).toReal := by linarith
    have : (1 - 2 * δ) ^ 2 ≤
        ((((iidSamples DY s).bind ker).toOuterMeasure {true}).toReal -
          (((iidSamples DN s).bind ker).toOuterMeasure {true}).toReal) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hdiff 2
    linarith
  have hmain : 2 * (1 - 2 * δ) ^ 2 ≤
      (s : ℝ) * (4 * ηs ^ 2 / ((1 - 2 * ρ) * (1 - 2 * γ) ^ 2 * α * (1 - α))) :=
    hgap_sq.trans (mul_le_mul_of_nonneg_left hkl_le (Nat.cast_nonneg s))
  have hden_pos : 0 < (1 - 2 * ρ) * (1 - 2 * γ) ^ 2 * α * (1 - α) := by positivity
  rw [mul_div_assoc', le_div_iff₀ hden_pos] at hmain
  rw [div_le_iff₀ (by positivity)]
  have h2l : 2 * (α * (1 - α) * (1 - 2 * ρ) * (1 - 2 * γ) ^ 2 * (1 - 2 * δ) ^ 2) =
      2 * (1 - 2 * δ) ^ 2 * ((1 - 2 * ρ) * (1 - 2 * γ) ^ 2 * α * (1 - α)) := by ring
  have h2r : 2 * ((s : ℝ) * (2 * ηs ^ 2)) = (s : ℝ) * (4 * ηs ^ 2) := by ring
  linarith

/-! ### Appendix B.3: Verifier Query Complexity Lower Bounds (Prop. B.4, Thm. B.5, Cor. B.6) -/

private lemma boolean_dunif_query_lb_part2 {n qV qP kY d : ℕ} {g : ℝ}
    (hg : 0 < g) (hn_ge : 1 / g ^ 2 ≤ (n : ℝ))
    (hkY_lb : (3 / 8 : ℝ) * (n : ℝ) ≤ (kY : ℝ))
    (hkN_ub : ((kY + d : ℕ) : ℝ) ≤ (7 / 8 : ℝ) * (n : ℝ))
    (hd_pos : 0 < d) (hd_ub : (d : ℝ) ≤ (3 / 2 : ℝ) * g * (n : ℝ))
    (hkY_le : kY ≤ n) (hkN_le : kY + d ≤ n)
    (Q : OracleProtocol (Fin n) Bool (Fin n) Bool (Fin n)) (D : PMF (Fin n))
    (hQV : ∀ x : Fin n → Bool, Q.VerifierQueriesAtMost x qV)
    (hQP : ∀ x : Fin n → Bool, Q.ProverDistinctQueriesAtMost x x qP)
    (hYES_acc : ∀ x ∈ sliceFinset n kY,
      2 / 3 ≤ ((Q.runAgainst x D (Q.honestStrategy x D)) true).toReal)
    (hNO_acc : ∀ x ∈ sliceFinset n (kY + d), ∀ C : CheatingProver Q.rounds,
      ((Q.runAgainst x D C) true).toReal ≤ 1 / 3) :
    1 / (567 * g ^ 2) ≤ ((qV + qP : ℕ) : ℝ) := by
  let kN : ℕ := kY + d
  set q := qV + qP
  by_cases hbig : (n : ℝ) / 32 ≤ (q : ℝ)
  · have : 1 / (567 * g ^ 2) ≤ (1 / g ^ 2) / 32 := by
      rw [div_div]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by linarith [sq_nonneg g] : g ^ 2 * 32 ≤ 567 * g ^ 2)
    exact this.trans ((div_le_div_of_nonneg_right hn_ge (by norm_num)).trans hbig)
  · push Not at hbig
    have hkl_step : ∀ t s : ℕ, t < q → s ≤ t →
        0 < kY - s ∧ kY - s < n - t ∧ 0 < kN - s ∧ kN - s < n - t ∧
          binaryKL (((kY - s : ℕ) : ℝ) / ((n - t : ℕ) : ℝ))
            (((kN - s : ℕ) : ℝ) / ((n - t : ℕ) : ℝ)) ≤ 126 * g ^ 2 := by
      intro t s htq hst
      have ht_lt : (t : ℝ) < (n : ℝ) / 32 := lt_of_lt_of_le (Nat.cast_lt.mpr htq) hbig.le
      have hs_le : (s : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hst
      have ht_le_n : t ≤ n := Nat.cast_le.mp (show (t : ℝ) ≤ (n : ℝ) by linarith)
      have hs_lt_kY : s < kY := Nat.cast_lt.mp (show (s : ℝ) < (kY : ℝ) by linarith)
      have hs_le_kN : s ≤ kN := (lt_of_lt_of_le hs_lt_kY (Nat.le_add_right kY d)).le
      have hkN_sub_lt : kN - s < n - t := (Nat.cast_lt (α := ℝ)).mp (by
        rw [Nat.cast_sub hs_le_kN, Nat.cast_sub ht_le_n]
        linarith [Nat.cast_nonneg (α := ℝ) s])
      have hkY_sub_lt : kY - s < n - t :=
        lt_of_le_of_lt (Nat.sub_le_sub_right (Nat.le_add_right _ _) s) hkN_sub_lt
      refine ⟨by omega, hkY_sub_lt, by omega, hkN_sub_lt, ?_⟩
      set m' : ℝ := ((n - t : ℕ) : ℝ)
      have hm'_eq : m' = (n : ℝ) - (t : ℝ) := Nat.cast_sub ht_le_n
      have hm'_lb : (31 / 32 : ℝ) * (n : ℝ) ≤ m' := by linarith
      have hm'_ub : m' ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) t]
      have hm'_pos : 0 < m' := by linarith
      set u : ℝ := ((kY - s : ℕ) : ℝ) / m'
      set v : ℝ := ((kN - s : ℕ) : ℝ) / m'
      have hu0 : 0 ≤ u := by positivity
      have hu1 : u ≤ 1 := (div_le_one hm'_pos).mpr (Nat.cast_le.mpr hkY_sub_lt.le)
      have hv_lb : 11 / 32 ≤ v := by
        rw [le_div_iff₀ hm'_pos]
        have : ((kN - s : ℕ) : ℝ) = (kN : ℝ) - (s : ℝ) := Nat.cast_sub hs_le_kN
        have : (kY : ℝ) ≤ (kN : ℝ) := Nat.cast_le.mpr (Nat.le_add_right _ _)
        linarith
      have hv_ub : v ≤ 28 / 31 := by
        rw [div_le_iff₀ hm'_pos]
        have : ((kN - s : ℕ) : ℝ) = (kN : ℝ) - (s : ℝ) := Nat.cast_sub hs_le_kN
        linarith [Nat.cast_nonneg (α := ℝ) s]
      have hv_prod : 33 / 992 ≤ v * (1 - v) :=
        (show (33 / 992 : ℝ) = (11 / 32) * (3 / 31) by norm_num).trans_le
          (mul_le_mul hv_lb (show (3 / 31 : ℝ) ≤ 1 - v by linarith) (by norm_num) (by linarith))
      have hvu : |u - v| ≤ (48 / 31 : ℝ) * g := by
        have : u - v = -((d : ℝ) / m') := by
          dsimp only [u, v]
          rw [Nat.cast_sub hs_lt_kY.le, Nat.cast_sub hs_le_kN, ← sub_div]
          dsimp only [kN]; push_cast; ring
        rw [this, abs_neg, abs_of_pos (by positivity), div_le_iff₀ hm'_pos]
        have hm1 := mul_le_mul_of_nonneg_left hm'_lb (show 0 ≤ (48 / 31 : ℝ) * g by positivity)
        linarith
      calc binaryKL u v ≤ (u - v) ^ 2 / (v * (1 - v)) :=
            binaryKL_le_sq_div hu0 hu1 (by linarith) (by linarith)
        _ ≤ ((48 / 31 : ℝ) * g) ^ 2 / (33 / 992) := by
            rw [← sq_abs]
            exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hvu 2)
              (by norm_num) hv_prod
        _ ≤ 126 * g ^ 2 := by
            rw [show ((48 / 31 : ℝ) * g) ^ 2 / (33 / 992) = (24576 / 341 : ℝ) * g ^ 2 by ring]
            exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg g)
    obtain ⟨ν, hdepth, hsim⟩ := Q.exists_combined_queryTree D qV qP hQV hQP
    let μY := uniformSlicePMF n kY hkY_le
    let μN := uniformSlicePMF n kN hkN_le
    have haccY : 2 / 3 ≤ ((ν.bind fun T ↦ μY.map T.eval).toOuterMeasure {true}).toReal := by
      rw [← mix_acceptProb_eq_queryTree μY ν _ hsim]
      calc (2 / 3 : ℝ) = ∑ x, (μY x).toReal * (2 / 3) := by
            rw [← sum_mul, pmf_sum_toReal, one_mul]
        _ ≤ _ := sum_le_sum fun x _ ↦ by
            by_cases hx : x ∈ μY.support
            · change x ∈ (Cslib.Probability.PMF.uniformOfFinset (sliceFinset n kY) _).support at hx
              rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at hx
              exact mul_le_mul_of_nonneg_left (hYES_acc x hx) ENNReal.toReal_nonneg
            · rw [PMF.mem_support_iff, not_not] at hx; simp [hx]
    have haccN : ((ν.bind fun T ↦ μN.map T.eval).toOuterMeasure {true}).toReal ≤ 1 / 3 := by
      rw [← mix_acceptProb_eq_queryTree μN ν _ hsim]
      calc _ ≤ ∑ x, (μN x).toReal * (1 / 3) := sum_le_sum fun x _ ↦ by
            by_cases hx : x ∈ μN.support
            · change x ∈ (Cslib.Probability.PMF.uniformOfFinset (sliceFinset n kN) _).support at hx
              rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at hx
              exact mul_le_mul_of_nonneg_left (hNO_acc x hx _) ENNReal.toReal_nonneg
            · rw [PMF.mem_support_iff, not_not] at hx; simp [hx]
        _ = 1 / 3 := by rw [← sum_mul, pmf_sum_toReal, one_mul]
    have hpin := queryTree_uniformSlice_pinsker (τ := QueryTree (Fin n) Bool Bool)
      (γ := Bool) hkY_le hkN_le (B := 126 * g ^ 2)
      (mul_pos (by norm_num) (sq_pos_of_pos hg)).le
      ν (fun T ↦ T) hdepth ({true} : Set Bool) hkl_step
    have hfin_alg : ∀ (pY pN : ℝ), 2 / 3 ≤ pY → pN ≤ 1 / 3 →
        2 * (pY - pN) ^ 2 ≤ (q : ℝ) * (126 * g ^ 2) →
        1 / (567 * g ^ 2) ≤ (q : ℝ) := fun pY pN hy hn0 hp ↦ by
      have hsq : (1 / 3 : ℝ) ^ 2 ≤ (pY - pN) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 2
      rw [div_le_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hg))]
      linarith
    exact hfin_alg _ _ haccY haccN hpin

/-- **Proposition B.4 (Reduction from Tolerant Hamming Weight)**
(`\label{prop:mismatch-query-reduction}`, `optimality_disagreement.tex:194-204`): for all `K ≥ 1`,
`ρ, γ ∈ [0, 1]`, `0 ≤ ε_c < ε_f ≤ 1 / 4` (`g = ε_f - ε_c`), and `n ≥ 1 / g²`, there exists a
claimed score `σ ∈ [0, 1]` such that every black-box `(ε_c, ε_f)`-IPP `P` on `Fin n` with verifier
query bound `q_V` and honest-prover distinct-query bound `q_P` satisfies
`q_V ≥ 1 / (18 g) = Ω(1 / g)` and `q_V + q_P ≥ 1 / (567 g²) = Ω(1 / g²)` (even against unbounded
sample complexity, communication, and rounds). -/
theorem mismatch_query_reduction {n K : ℕ} (hK : 0 < K)
    {ρ γ : ℝ} (hρ0 : 0 ≤ ρ) (_hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1)
    {ε_c ε_f : ℝ} (hεc : 0 ≤ ε_c) (hε : ε_c < ε_f) (hεf : ε_f ≤ 1 / 4)
    (hn_ge : 1 / (toleranceGap ε_c ε_f) ^ 2 ≤ (n : ℝ)) :
    ∃ σ ∈ Set.Icc (0 : ℝ) 1,
      ∀ (P : OracleProtocol (Fin n) (ScoreGrid K) (Fin n) (ScoreGrid K) (Fin n)) {qV qP : ℕ},
        IsMismatchBBIPP (Fin n) K ρ γ σ ε_c ε_f P →
        (∀ fV, P.VerifierQueriesAtMost fV qV) →
        (∀ fV fP, P.ProverDistinctQueriesAtMost fV fP qP) →
        1 / (18 * toleranceGap ε_c ε_f) ≤ (qV : ℝ) ∧
          1 / (567 * (toleranceGap ε_c ε_f) ^ 2) ≤ ((qV + qP : ℕ) : ℝ) := by
  have hg : 0 < toleranceGap ε_c ε_f := toleranceGap_pos hε
  have hn : 0 < n := by
    have : (1 : ℝ) ≤ (n : ℝ) := le_trans (by
      rw [one_le_div (sq_pos_of_pos hg)]
      have : toleranceGap ε_c ε_f ≤ 1 := toleranceGap_le_one hεc (by linarith)
      nlinarith) hn_ge
    exact_mod_cast (show (0 : ℝ) < (n : ℝ) by linarith)
  have hK_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  -- Choose `σ_int = ⌊n / 2⌋₊` from `hw_query_lower_bounds`, so `σ = σ_int / n ∈ [0, 1]`.
  let σ_int : ℕ := n / 2
  have hσ_le : σ_int ≤ n := Nat.div_le_self n 2
  refine ⟨(σ_int : ℝ) / (n : ℝ),
    ⟨by positivity, (div_le_one hn_r).mpr (Nat.cast_le.mpr hσ_le)⟩, ?_⟩
  intro P qV qP hipp hV hP
  -- Embed `{0, 1}` into `S_K` via `false ↦ 0, true ↦ K` and fix `D = U([n])`, `f_P = f_V`.
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let Dunif : PMF (Fin n) := Cslib.Probability.PMF.uniformOfFintype (Fin n)
  let emb : Bool → ScoreGrid K := fun b ↦
    if b then ⟨K, Nat.lt_succ_self K⟩ else ⟨0, Nat.succ_pos K⟩
  have hmean_eq : ∀ x : Fin n → Bool, scoreMean Dunif (emb ∘ x) = relHammingWeight x := fun x ↦ by
    rw [scoreMean_eq_sum]
    simp only [Dunif, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, Function.comp_apply, inv_mul_eq_div, ← sum_div]
    rw [relHammingWeight_eq_sum_div]; congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    cases x i <;> simp only [emb, ↓reduceIte, Bool.false_eq_true, scoreVal_mk, Nat.cast_zero,
      zero_div, div_self hK_r.ne']
  have hmis0 : ∀ x : Fin n → Bool, HasBoundedMismatch Dunif (emb ∘ x) (emb ∘ x) ρ γ := fun _ ↦
    ⟨∅, by simp [hρ0], fun _ _ ↦ by simp [hγ0]⟩
  -- Convert `P` to a standard `Fin n → Bool` protocol `Q` simulating `emb ∘ x` and keeping
  -- sampling distribution `Dunif` (zero extra queries!).
  let liftBool {α : Type} : OracleProg (Fin n) (ScoreGrid K) (Fin n) α →
      OracleProg (Fin n) Bool (Fin n) α :=
    fun p ↦ p.mapOracle id fun _ b ↦ emb b
  let Q : OracleProtocol (Fin n) Bool (Fin n) Bool (Fin n) :=
    { rounds := P.rounds
      VState := P.VState
      PState := P.PState
      vInit := P.vInit
      pInit := P.pInit
      vSend := fun r sv ↦ liftBool (P.vSend r sv)
      vRecv := P.vRecv
      pRespond := fun r sp mv ↦ liftBool (P.pRespond r sp mv)
      vDecide := fun sv ↦ liftBool (P.vDecide sv) }
  -- Note: `hw_query_lower_bounds` works over `unitPMF`; sample `Dunif` directly inside `Q'`!
  -- Even simpler: build a single helper replacing `.sample` by `Dunif` (via `OracleProtocol` on
  -- `Fin n` directly — `exists_verifier_queryTree` and `exists_combined_queryTree` ALREADY allow
  -- arbitrary sampling distribution `D : PMF X` with ZERO cost!!).
  -- Reduce to `Q` with sampling distribution `Dunif`: identical acceptProb to `P` on `emb ∘ x`!
  have hrun_eq : ∀ (x : Fin n → Bool) (C : CheatingProver P.rounds),
      Q.runAgainst x Dunif C = P.runAgainst (emb ∘ x) Dunif C := by
    intro x C
    have hrf : ∀ idx sv sc, Q.runFrom x Dunif C idx sv sc =
        P.runFrom (emb ∘ x) Dunif C idx sv sc := by
      intro idx
      induction hri : P.rounds - idx using Nat.strong_induction_on generalizing idx with
      | _ _ ih =>
        intro sv sc
        by_cases hlt : idx < P.rounds
        · refine (Q.runFrom_lt x Dunif C hlt sv sc).trans
            (Eq.trans ?_ (P.runFrom_lt (emb ∘ x) Dunif C hlt sv sc).symm)
          rw [show (Q.vSend ⟨idx, hlt⟩ sv).eval x Dunif =
              (P.vSend ⟨idx, hlt⟩ sv).eval (emb ∘ x) Dunif from
            OracleProg.eval_mapOracle id (fun _ b ↦ emb b) x Dunif _]
          exact pmf_bind_congr _ fun _ _ ↦ pmf_bind_congr _ fun _ _ ↦
            ih _ (by omega) (idx + 1) rfl _ _
        · refine (Q.runFrom_ge x Dunif C hlt sv sc).trans
            (Eq.trans ?_ (P.runFrom_ge (emb ∘ x) Dunif C hlt sv sc).symm)
          exact OracleProg.eval_mapOracle id (fun _ b ↦ emb b) x Dunif _
    rw [Q.runAgainst_eq_bind, P.runAgainst_eq_bind]
    exact pmf_bind_congr _ fun sv _ ↦ pmf_bind_congr _ fun sc _ ↦ hrf 0 sv sc
  have hhon_eq : ∀ x : Fin n → Bool,
      Q.runAgainst x Dunif (Q.honestStrategy x Dunif) =
        P.runAgainst (emb ∘ x) Dunif (P.honestStrategy (emb ∘ x) Dunif) := by
    intro x
    refine (hrun_eq x (Q.honestStrategy x Dunif)).trans ?_
    have hrf : ∀ idx sv sp,
        P.runFrom (emb ∘ x) Dunif (Q.honestStrategy x Dunif) idx sv sp =
          P.runFrom (emb ∘ x) Dunif (P.honestStrategy (emb ∘ x) Dunif) idx sv sp := by
      intro idx
      induction hri : P.rounds - idx using Nat.strong_induction_on generalizing idx with
      | _ _ ih =>
        intro sv sp
        by_cases hlt : idx < P.rounds
        · refine (P.runFrom_lt (emb ∘ x) Dunif (Q.honestStrategy x Dunif) hlt sv sp).trans
            (Eq.trans ?_
              (P.runFrom_lt (emb ∘ x) Dunif (P.honestStrategy (emb ∘ x) Dunif) hlt sv sp).symm)
          refine pmf_bind_congr _ fun resV _ ↦ ?_
          have hp : (Q.pRespond ⟨idx, hlt⟩ sp resV.1).eval x Dunif =
              (P.pRespond ⟨idx, hlt⟩ sp resV.1).eval (emb ∘ x) Dunif :=
            OracleProg.eval_mapOracle id (fun _ b ↦ emb b) x Dunif _
          erw [Q.honestStrategy_respond, P.honestStrategy_respond, hp]
          exact pmf_bind_congr _ fun _ _ ↦ ih _ (by omega) (idx + 1) rfl _ _
        · exact (P.runFrom_ge (emb ∘ x) Dunif (Q.honestStrategy x Dunif) hlt sv sp).trans
            (P.runFrom_ge (emb ∘ x) Dunif (P.honestStrategy (emb ∘ x) Dunif) hlt sv sp).symm
    rw [P.runAgainst_eq_bind, P.runAgainst_honestStrategy_eq_bind, Q.honestStrategy_init]
    exact pmf_bind_congr _ fun sv _ ↦ pmf_bind_congr _ fun sp _ ↦ hrf 0 sv sp
  -- Preserve `qV` and `qP` on `Q`!
  have hQV : ∀ x : Fin n → Bool, Q.VerifierQueriesAtMost x qV := by
    intro x sv hsv
    have haux : ∀ idx sv' r, P.vQueryFrom (fun _ ↦ true) (emb ∘ x) idx sv' r →
        Q.vQueryFrom (fun _ ↦ true) x idx sv' r := by
      intro idx
      induction hri : P.rounds - idx using Nat.strong_induction_on generalizing idx with
      | _ _ ih =>
        intro sv' r h; rw [P.vQueryFrom_iff] at h; refine (Q.vQueryFrom_iff _ x idx sv' r).mpr ?_
        by_cases hlt : idx < P.rounds
        · simp only [hlt, ↓reduceDIte] at h
          simp only [show idx < Q.rounds from hlt, ↓reduceDIte]
          exact (OracleProg.queryBudget_mapOracle id (fun _ b ↦ emb b) x (fun _ ↦ true) h).mono
            le_rfl fun _ r' r'' hr' hrr' mp ↦
              Q.vQueryFrom_mono _ _ (idx + 1) _ (ih _ (by omega) (idx + 1) rfl _ r' (hr' mp)) hrr'
        · simp only [hlt, ↓reduceDIte] at h
          simp only [show ¬(idx < Q.rounds) from hlt, ↓reduceDIte]
          exact OracleProg.queryBudget_mapOracle id (fun _ b ↦ emb b) x (fun _ ↦ true) h
    exact haux 0 sv qV (hV (emb ∘ x) sv hsv)
  have hQP : ∀ x : Fin n → Bool, Q.ProverDistinctQueriesAtMost x x qP := by
    intro x sv hsv sp hsp
    have hdmap : ∀ {α : Type} (prog : OracleProg (Fin n) (ScoreGrid K) (Fin n) α)
        (seen : Finset (Fin n)) (post : α → Finset (Fin n) → Prop),
        prog.DistinctQueryPost (emb ∘ x) seen post →
        (liftBool prog).DistinctQueryPost x seen post := by
      intro α prog
      induction prog with
      | ret v => intro _ _ h; exact h
      | query j next ih => intro seen post h; exact ih (emb (x j)) (insert j seen) post h
      | sample next ih => intro seen post h u; exact ih u seen post (h u)
    have haux : ∀ idx sv' sp' seen,
        P.pDistinctFrom (emb ∘ x) (emb ∘ x) qP idx sv' sp' seen →
        Q.pDistinctFrom x x qP idx sv' sp' seen := by
      intro idx
      induction hri : P.rounds - idx using Nat.strong_induction_on generalizing idx with
      | _ _ ih =>
        intro sv' sp' seen h
        rw [P.pDistinctFrom_iff] at h; refine (Q.pDistinctFrom_iff x x qP idx sv' sp' seen).mpr ?_
        by_cases hlt : idx < P.rounds
        · simp only [hlt, ↓reduceDIte] at h
          simp only [show idx < Q.rounds from hlt, ↓reduceDIte]
          exact OracleProg.forallOutcomes_mapOracle id (fun _ b ↦ emb b) x
            (OracleProg.forallOutcomes_mono h fun resV hr ↦
              hdmap _ seen _ (hr.mono fun _ s' hs' ↦
                ih _ (by omega) (idx + 1) rfl _ _ s' hs'))
        · simp only [hlt, ↓reduceDIte] at h
          simp only [show ¬(idx < Q.rounds) from hlt, ↓reduceDIte]
          exact h
    exact haux 0 sv sp ∅ (hP (emb ∘ x) (emb ∘ x) sv hsv sp hsp)
  -- Eliminate `.sample` by pulling `Dunif` into a randomized `0`-sample protocol via decision
  -- trees (`exists_verifier_queryTree` & `exists_combined_queryTree`), then wrap as a `1`-round
  -- `0`-sample `IsHWIPP` and apply `hw_query_lower_bounds` directly!
  -- Part 1 (`qV ≥ 1 / (18 g)`): `Q` satisfies exact `(2/3, 1/3)` tolerant HW on `(x, Dunif)`!
  have hQ_yes : ∀ x : Fin n → Bool, hwDist x ((σ_int : ℝ) / (n : ℝ)) ≤ ε_c →
      2 / 3 ≤ ((Q.runAgainst x Dunif (Q.honestStrategy x Dunif)) true).toReal := fun x hx ↦ by
    rw [hhon_eq]
    have h := hipp.2.2.2.1 ⟨Dunif, emb ∘ x, emb ∘ x, hmis0 x⟩
      (by dsimp only; rwa [mismatchDist_mk, hmean_eq, ← hwDist_le_iff])
    rw [P.honestAcceptProb_eq_true_toReal] at h
    linarith
  have hQ_no : ∀ x : Fin n → Bool, ε_f < hwDist x ((σ_int : ℝ) / (n : ℝ)) →
      ∀ C : CheatingProver Q.rounds,
        ((Q.runAgainst x Dunif C) true).toReal ≤ 1 / 3 := fun x hx C ↦ by
    rw [hrun_eq, ← P.acceptProbAgainst_eq_true_toReal]
    refine hipp.2.2.2.2 ⟨Dunif, emb ∘ x, emb ∘ x, hmis0 x⟩ ?_ C
    dsimp only; rwa [mismatchDist_mk, hmean_eq, ← lt_hwDist_iff]
  -- Invoke `exists_verifier_queryTree` (Part 1) and `exists_combined_queryTree` (Part 2) directly
  -- on `(Q, Dunif)` with `uniformSlicePMF`, without needing to desample `Dunif`!
  set g := toleranceGap ε_c ε_f
  have hg_q : g ≤ 1 / 4 := toleranceGap_le_of_le hεc hεf
  have h16 : (16 : ℝ) ≤ (n : ℝ) := le_trans (by
    rw [le_div_iff₀ (sq_pos_of_pos hg)]
    nlinarith) hn_ge
  have hσ_lb : (n : ℝ) / 2 - 1 ≤ (σ_int : ℝ) := by
    have : n ≤ 2 * (n / 2) + 1 := by omega
    have hr : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    dsimp [σ_int]; linarith
  have hσ_ub : (σ_int : ℝ) ≤ (n : ℝ) / 2 := by
    have : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
    have hr : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    dsimp [σ_int]; linarith
  have hgn_ge : 4 ≤ g * (n : ℝ) := by
    have h1 := (div_le_iff₀ (sq_pos_of_pos hg)).mp hn_ge
    nlinarith
  let kY : ℕ := σ_int + ⌊ε_c * (n : ℝ)⌋₊
  let d : ℕ := ⌊g * (n : ℝ)⌋₊ + 2
  let kN : ℕ := kY + d
  have hεc_lb : ε_c * (n : ℝ) - 1 < (⌊ε_c * (n : ℝ)⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (ε_c * (n : ℝ))]
  have hεc_ub : (⌊ε_c * (n : ℝ)⌋₊ : ℝ) ≤ ε_c * (n : ℝ) := Nat.floor_le (by positivity)
  have hd_lb : g * (n : ℝ) + 1 < (d : ℝ) := by
    dsimp [d]; rw [Nat.cast_add, Nat.cast_ofNat]; linarith [Nat.lt_floor_add_one (g * (n : ℝ))]
  have hd_ub : (d : ℝ) ≤ (3 / 2 : ℝ) * g * (n : ℝ) := by
    dsimp [d]; rw [Nat.cast_add, Nat.cast_ofNat]
    linarith [Nat.floor_le (show 0 ≤ g * (n : ℝ) by positivity)]
  have hkY_lb : (3 / 8 : ℝ) * (n : ℝ) ≤ (kY : ℝ) := by
    dsimp [kY]; rw [Nat.cast_add]; linarith [Nat.cast_nonneg (α := ℝ) ⌊ε_c * (n : ℝ)⌋₊]
  have hkN_ub : (kN : ℝ) ≤ (7 / 8 : ℝ) * (n : ℝ) := by
    dsimp [kN, kY]; rw [Nat.cast_add, Nat.cast_add]
    have : ε_c + (3 / 2) * g ≤ 3 / 8 := by
      have := add_toleranceGap ε_c ε_f; dsimp only [g] at *; linarith
    nlinarith
  have hkN_le : kN ≤ n := by exact_mod_cast (show (kN : ℝ) ≤ (n : ℝ) by linarith)
  have hkY_le : kY ≤ n := le_trans (Nat.le_add_right _ _) hkN_le
  have hYES : ∀ x ∈ sliceFinset n kY, hwDist x ((σ_int : ℝ) / (n : ℝ)) ≤ ε_c := fun x hx ↦ by
    have hwt : absHammingWeight x = kY := (mem_filter.mp hx).2
    rw [hwDist_div_natCast hn, hwt]; dsimp only [kY]
    rw [Nat.cast_add, add_sub_cancel_left, abs_of_nonneg (by positivity), div_le_iff₀ hn_r]
    exact hεc_ub
  have hNO : ∀ x ∈ sliceFinset n kN, ε_f < hwDist x ((σ_int : ℝ) / (n : ℝ)) := fun x hx ↦ by
    have hwt : absHammingWeight x = kN := (mem_filter.mp hx).2
    rw [hwDist_div_natCast hn, hwt]; dsimp only [kN, kY]
    rw [Nat.cast_add, Nat.cast_add, add_assoc, add_sub_cancel_left,
      abs_of_pos (by positivity), lt_div_iff₀ hn_r]
    have : ε_c + g = ε_f := add_toleranceGap ε_c ε_f
    nlinarith
  constructor
  · -- Part 1: `qV ≥ 1 / (18 g)` via flipping a uniform `d`-subset of zeros of a fixed `x₀ ∈ YES`!
    obtain ⟨S₀, _, hS₀⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
      (by simpa using hkY_le)
    let x₀ : Fin n → Bool := fun i ↦ decide (i ∈ S₀)
    have hx₀_mem : x₀ ∈ sliceFinset n kY := by
      change x₀ ∈ univ.filter _
      simp only [mem_filter, mem_univ, true_and, x₀,
        decide_eq_true_eq, filter_mem_eq_inter, univ_inter, hS₀]
    let Z : Finset (Fin n) := univ \ S₀
    have hZ_card : #Z = n - kY := by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hS₀]
    have hd_le_Z : d ≤ #Z := by rw [hZ_card]; omega
    let subs : Finset (Finset (Fin n)) := Z.powersetCard d
    have hsubs_pos : 0 < #subs := by rw [card_powersetCard]; exact Nat.choose_pos hd_le_Z
    have hsubs_ne : subs.Nonempty := card_pos.mp hsubs_pos
    let flip (I : Finset (Fin n)) : Fin n → Bool := fun i ↦ if i ∈ I then true else x₀ i
    have hflip_NO : ∀ I ∈ subs, flip I ∈ sliceFinset n kN := fun I hI ↦ by
      obtain ⟨hIZ, hId⟩ := mem_powersetCard.mp hI
      have hdisj : Disjoint I S₀ :=
        disjoint_left.mpr fun i hiI hiS ↦ (mem_sdiff.mp (hIZ hiI)).2 hiS
      have hfilt : (univ.filter fun i : Fin n ↦ flip I i = true) = I ∪ S₀ := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_union, flip, x₀]
        by_cases hi : i ∈ I <;> simp [hi]
      change flip I ∈ univ.filter _
      simp only [mem_filter, mem_univ, true_and, hfilt,
        card_union_of_disjoint hdisj, hId, hS₀, kN, add_comm]
    let C₀ := Q.honestStrategy x₀ Dunif
    obtain ⟨ν, hdepth, hsim⟩ := Q.exists_verifier_queryTree (fun _ ↦ true) (fun _ ↦ false)
      Dunif C₀ qV (fun x _ ↦ hQV x)
    -- Every depth-`r` tree avoids hitting `I` on at least `(1 - r * d / #Z)` of `I ∈ subs`.
    have hhit : ∀ (i : Fin n), #(subs.filter fun J ↦ i ∈ J) * #Z ≤ d * #subs := fun i ↦ by
      by_cases hi : i ∈ Z
      · have hcard_hit : #(subs.filter fun J ↦ i ∈ J) = Nat.choose (#Z - 1) (d - 1) := by
          have hd_pos : 0 < d := by dsimp [d]; omega
          rw [← card_erase_of_mem hi, ← card_powersetCard (d - 1) (Z.erase i)]
          exact card_bij (fun J _ ↦ J.erase i)
            (fun J hJ ↦ by
              obtain ⟨hJs, hiJ⟩ := mem_filter.mp hJ
              obtain ⟨hJZ, hJd⟩ := mem_powersetCard.mp hJs
              exact mem_powersetCard.mpr
                ⟨erase_subset_erase i hJZ, by rw [card_erase_of_mem hiJ, hJd]⟩)
            (fun J₁ h₁ J₂ h₂ he ↦ by
              rw [← insert_erase (mem_filter.mp h₁).2, ← insert_erase (mem_filter.mp h₂).2, he])
            (fun K' hK' ↦ by
              obtain ⟨hKZ, hKd⟩ := mem_powersetCard.mp hK'
              have hni : i ∉ K' := fun hm ↦ notMem_erase i Z (hKZ hm)
              refine ⟨insert i K', mem_filter.mpr ⟨mem_powersetCard.mpr
                ⟨insert_subset_iff.mpr ⟨hi, hKZ.trans (erase_subset i Z)⟩,
                  by rw [card_insert_of_notMem hni, hKd]; omega⟩, mem_insert_self i K'⟩,
                erase_insert hni⟩)
        have hZ_pos : 0 < #Z := by omega
        have hd_pos : 0 < d := by dsimp [d]; omega
        rw [hcard_hit, show #subs = Nat.choose #Z d from card_powersetCard d Z]
        have hid := Nat.add_one_mul_choose_eq (#Z - 1) (d - 1)
        rw [Nat.sub_add_cancel hZ_pos, Nat.sub_add_cancel hd_pos] at hid
        nlinarith
      · have hemp : subs.filter (fun J ↦ i ∈ J) = ∅ := filter_eq_empty_iff.mpr fun J hJ hiJ ↦
          hi ((mem_powersetCard.mp hJ).1 hiJ)
        simp [hemp]
    -- Along `T.queriedSet x₀` (`#(T.queriedSet x₀) ≤ qV`), if `I` avoids `T.queriedSet x₀`, then
    -- `T.eval (flip I) = T.eval x₀` by `QueryTree.eval_congr`!
    have htree_lb : ∀ T ∈ ν.support, T.eval x₀ = true →
        1 - 6 * g * (qV : ℝ) ≤
          (#(subs.filter fun I ↦ T.eval (flip I) = true) : ℝ) / (#subs : ℝ) := by
      intro T hT hev
      let S := T.queriedSet x₀
      have hSc : #S ≤ qV := QueryTree.card_queriedSet_le (hdepth T hT) x₀
      have hbad : #(subs.filter fun I ↦ ¬ Disjoint S I) * #Z ≤ #S * (d * #subs) := by
        have hsub_u : subs.filter (fun I ↦ ¬ Disjoint S I) ⊆
            S.biUnion fun i ↦ subs.filter fun I ↦ i ∈ I := fun I hI ↦ by
          obtain ⟨hIs, hnd⟩ := mem_filter.mp hI
          rw [not_disjoint_iff] at hnd
          obtain ⟨i, hiS, hiI⟩ := hnd
          exact mem_biUnion.mpr ⟨i, hiS, mem_filter.mpr ⟨hIs, hiI⟩⟩
        calc #(subs.filter fun I ↦ ¬ Disjoint S I) * #Z
            ≤ (∑ i ∈ S, #(subs.filter fun I ↦ i ∈ I)) * #Z :=
              Nat.mul_le_mul_right _ ((card_le_card hsub_u).trans card_biUnion_le)
          _ = ∑ i ∈ S, #(subs.filter fun I ↦ i ∈ I) * #Z := sum_mul _ _ _
          _ ≤ ∑ _i ∈ S, d * #subs := sum_le_sum fun i _ ↦ hhit i
          _ = #S * (d * #subs) := by simp
      have hgood : #subs - #(subs.filter fun I ↦ ¬ Disjoint S I) ≤
          #(subs.filter fun I ↦ T.eval (flip I) = true) := by
        have hpart := subs.card_filter_add_card_filter_not (fun I ↦ Disjoint S I)
        have hmono : #(subs.filter fun I ↦ Disjoint S I) ≤
            #(subs.filter fun I ↦ T.eval (flip I) = true) :=
          card_le_card fun I hI ↦ mem_filter.mpr
            ⟨(mem_filter.mp hI).1, by
              have hdI := (mem_filter.mp hI).2
              have heq := QueryTree.eval_congr T (y := flip I) fun i hi ↦ by
                have hni : i ∉ I := disjoint_left.mp hdI hi
                simp [flip, hni]
              rw [← heq, hev]⟩
        omega
      have hZ_lb : (n : ℝ) / 4 ≤ (#Z : ℝ) := by
        rw [hZ_card, Nat.cast_sub hkY_le]
        have hεc_n : ε_c * (n : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hn_r.le
        have : (kY : ℝ) ≤ (3 / 4 : ℝ) * (n : ℝ) := by
          dsimp [kY]; rw [Nat.cast_add]; linarith
        linarith
      have hZp : (0 : ℝ) < (#Z : ℝ) := by linarith
      have hd_le_Z6 : (d : ℝ) ≤ 6 * g * (#Z : ℝ) := by
        have := mul_le_mul_of_nonneg_left hZ_lb (show 0 ≤ 6 * g by positivity)
        linarith
      have hrat : (#(subs.filter fun I ↦ ¬ Disjoint S I) : ℝ) / (#subs : ℝ) ≤
          6 * g * (qV : ℝ) := by
        have hbr : (#(subs.filter fun I ↦ ¬ Disjoint S I) : ℝ) * (#Z : ℝ) ≤
            (#S : ℝ) * ((d : ℝ) * (#subs : ℝ)) := by exact_mod_cast hbad
        have hsp : (0 : ℝ) < (#subs : ℝ) := Nat.cast_pos.mpr hsubs_pos
        rw [div_le_iff₀ hsp]
        refine le_of_mul_le_mul_right ?_ hZp
        have h1 : (#S : ℝ) * (d : ℝ) ≤ (qV : ℝ) * (6 * g * (#Z : ℝ)) :=
          mul_le_mul (Nat.cast_le.mpr hSc) hd_le_Z6 (by positivity) (Nat.cast_nonneg qV)
        calc (#(subs.filter fun I ↦ ¬ Disjoint S I) : ℝ) * (#Z : ℝ)
            ≤ ((#S : ℝ) * (d : ℝ)) * (#subs : ℝ) := hbr.trans_eq (by ring)
          _ ≤ ((qV : ℝ) * (6 * g * (#Z : ℝ))) * (#subs : ℝ) :=
              mul_le_mul_of_nonneg_right h1 hsp.le
          _ = 6 * g * (qV : ℝ) * (#subs : ℝ) * (#Z : ℝ) := by ring
      have hle_s : #(subs.filter fun I ↦ ¬ Disjoint S I) ≤ #subs := card_filter_le _ _
      have hsp : (0 : ℝ) < (#subs : ℝ) := Nat.cast_pos.mpr hsubs_pos
      calc 1 - 6 * g * (qV : ℝ)
          ≤ 1 - (#(subs.filter fun I ↦ ¬ Disjoint S I) : ℝ) / (#subs : ℝ) := by linarith
        _ = ((#subs - #(subs.filter fun I ↦ ¬ Disjoint S I) : ℕ) : ℝ) / (#subs : ℝ) := by
            rw [Nat.cast_sub hle_s, sub_div, div_self hsp.ne']
        _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr hgood) hsp.le
    by_cases hbig : 1 ≤ 6 * g * (qV : ℝ)
    · rw [div_le_iff₀ (by positivity)]; linarith
    · push Not at hbig
      have hc0 : 0 ≤ 1 - 6 * g * (qV : ℝ) := by linarith
      let μI := Cslib.Probability.PMF.uniformOfFinset subs hsubs_ne
      have hyes_p : 2 / 3 ≤ (ν.toOuterMeasure {T | T.eval x₀ = true}).toReal := by
        have := hQ_yes x₀ (hYES x₀ hx₀_mem)
        rwa [hsim x₀ (fun _ h ↦ by cases h), pmf_bool_true_eq_outerMeasure,
          PMF.toOuterMeasure_map_apply] at this
      have havg_ub : ((ν.bind fun T ↦ μI.map (fun I ↦ T.eval (flip I))).toOuterMeasure
          {true}).toReal ≤ 1 / 3 := by
        rw [show (ν.bind fun T ↦ μI.map (fun I ↦ T.eval (flip I))) =
            μI.bind fun I ↦ ν.map (fun T ↦ T.eval (flip I)) from
          PMF.bind_comm ν μI fun T I ↦ PMF.pure (T.eval (flip I))]
        refine pmf_bind_prob_le μI _ {true} (by norm_num) fun I hI ↦ ?_
        rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at hI
        rw [← pmf_bool_true_eq_outerMeasure, ← hsim (flip I) (fun _ h ↦ by cases h)]
        exact hQ_no (flip I) (hNO (flip I) (hflip_NO I hI)) C₀
      have htsum : ENNReal.ofReal (1 - 6 * g * (qV : ℝ)) *
          ν.toOuterMeasure {T | T.eval x₀ = true} ≤
          (ν.bind fun T ↦ μI.map (fun I ↦ T.eval (flip I))).toOuterMeasure {true} := by
        rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
        refine CompleteLattice.summable.tsum_le_tsum (fun T ↦ ?_) CompleteLattice.summable
        by_cases hT : T ∈ ν.support
        · by_cases hev : T.eval x₀ = true
          · have hpr : ((μI.map (fun I ↦ T.eval (flip I))).toOuterMeasure {true}).toReal =
                (#(subs.filter fun I ↦ T.eval (flip I) = true) : ℝ) / (#subs : ℝ) := by
              rw [PMF.toOuterMeasure_map_apply, pmf_prob_eq_sum]
              simp only [μI, Cslib.Probability.PMF.uniformOfFinset_apply, Set.mem_preimage,
                Set.mem_singleton_iff]
              have hfilt : (univ.filter fun I ↦ I ∈ subs ∧ T.eval (flip I) = true) =
                  subs.filter fun I ↦ T.eval (flip I) = true := by
                ext I; simp only [mem_filter, mem_univ, true_and]
              refine Eq.trans (sum_congr rfl fun I _ ↦ ?_)
                (b := ∑ I : Finset (Fin n),
                  (if I ∈ subs ∧ T.eval (flip I) = true then (1 : ℝ) else 0) * (#subs : ℝ)⁻¹) ?_
              · by_cases h1 : I ∈ subs <;> by_cases h2 : T.eval (flip I) = true <;>
                  simp [h1, h2]
              · rw [← sum_mul, ← sum_filter, hfilt, sum_const, nsmul_eq_mul, mul_one,
                  ← div_eq_mul_inv]
            have hnt := ne_top_of_le_ne_top ENNReal.one_ne_top
              (pmf_outerMeasure_le_one (μI.map fun I ↦ T.eval (flip I)) {true})
            have hle_e : ENNReal.ofReal (1 - 6 * g * (qV : ℝ)) ≤
                (μI.map (fun I ↦ T.eval (flip I))).toOuterMeasure {true} := by
              rw [← ENNReal.ofReal_toReal hnt]
              exact ENNReal.ofReal_le_ofReal ((htree_lb T hT hev).trans_eq hpr.symm)
            have : Set.indicator {T | T.eval x₀ = true} ν T = ν T := by simp [hev]
            rw [this, mul_comm]; exact mul_le_mul_right hle_e (ν T)
          · have : Set.indicator {T | T.eval x₀ = true} ν T = 0 := by simp [hev]
            simp [this]
        · rw [PMF.mem_support_iff, not_not] at hT; simp [Set.indicator_apply, hT]
      have h1 := (ENNReal.toReal_le_toReal
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_outerMeasure_le_one _ _)))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_outerMeasure_le_one _ _))).mpr htsum
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0] at h1
      have : (1 - 6 * g * (qV : ℝ)) * (2 / 3) ≤ 1 / 3 := by
        linarith [mul_le_mul_of_nonneg_left hyes_p hc0]
      rw [div_le_iff₀ (by positivity)]; linarith
  · -- Part 2: `qV + qP ≥ 1 / (567 g²)` via `boolean_dunif_query_lb_part2`!
    exact boolean_dunif_query_lb_part2 hg hn_ge hkY_lb hkN_ub (by dsimp [d]; omega) hd_ub
      hkY_le hkN_le Q Dunif hQV hQP (fun x hx ↦ hQ_yes x (hYES x hx))
      (fun x hx C ↦ hQ_no x (hNO x hx) C)


end Papers.arxiv_2609_32007
