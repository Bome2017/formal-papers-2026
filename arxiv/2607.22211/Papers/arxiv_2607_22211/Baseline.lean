module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Fackeldey, Christof Schütte,
   "Closed-Loop Generative Selection: Convergence, Memory, and Noisy Oracles", arXiv:2607.22211,
   https://arxiv.org/abs/2607.22211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22211.Framework
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Baseline Convergence and Layered Hitting-Time Theory

Formalization of `\S 3.1`–`\S 3.2` of Fackeldey & Schütte (`arXiv:2607.22211`, ll. 529–741):
escape probabilities and difficulty, general filtered
geometric-tail and inhomogeneous sojourn-domination engine,
`adaptivePathLaw`/`staticChainLaw` one-step transition bounds, and baseline theorems
(`\label{thm:base-conv}`, `\ref{rem:fitness-level}`). Errata: none.
-/

public section

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2607_22211

/-! ### 1. Escape probabilities and landscape difficulty -/

section EscapeProbabilities

/-- Real-valued probability assigned by a PMF `p` to a subset `S ⊆ X`. -/
noncomputable def pmfSetProb {X : Type*} (p : PMF X) (S : Set X) : ℝ :=
  (p.toOuterMeasure S).toReal

lemma pmfSetProb_def {X : Type*} (p : PMF X) (S : Set X) :
    pmfSetProb p S = (p.toOuterMeasure S).toReal := (rfl)

private lemma pmfSetProb_outer_le_one {X : Type*} (p : PMF X) (S : Set X) :
    p.toOuterMeasure S ≤ 1 :=
  (p.toOuterMeasure.mono (Set.subset_univ S)).trans_eq
    (by simp [PMF.toOuterMeasure_apply, p.tsum_coe])

private lemma pmfSetProb_outer_ne_top {X : Type*} (p : PMF X) (S : Set X) :
    p.toOuterMeasure S ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pmfSetProb_outer_le_one p S)

lemma ofReal_pmfSetProb {X : Type*} (p : PMF X) (S : Set X) :
    ENNReal.ofReal (pmfSetProb p S) = p.toOuterMeasure S := by
  rw [pmfSetProb_def, ENNReal.ofReal_toReal (pmfSetProb_outer_ne_top p S)]

lemma pmfSetProb_nonneg {X : Type*} (p : PMF X) (S : Set X) : 0 ≤ pmfSetProb p S :=
  ENNReal.toReal_nonneg

lemma pmfSetProb_le_one {X : Type*} (p : PMF X) (S : Set X) : pmfSetProb p S ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using pmfSetProb_outer_le_one p S)

lemma pmfSetProb_mono {X : Type*} (p : PMF X) {S T : Set X} (hST : S ⊆ T) :
    pmfSetProb p S ≤ pmfSetProb p T :=
  ENNReal.toReal_mono (pmfSetProb_outer_ne_top p T) (p.toOuterMeasure.mono hST)

lemma pmfSetProb_eq_toReal_toMeasure {X : Type*} [MeasurableSpace X] (p : PMF X) {S : Set X}
    (hS : MeasurableSet S) : pmfSetProb p S = (p.toMeasure S).toReal := by
  rw [pmfSetProb_def, p.toMeasure_apply_eq_toOuterMeasure_apply hS]

lemma pmfSetProb_eq_toReal_toMeasure' {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : PMF X) (S : Set X) : pmfSetProb p S = (p.toMeasure S).toReal := by
  rw [pmfSetProb_def, p.toMeasure_apply_eq_toOuterMeasure]

@[simp] lemma pmfSetProb_empty {X : Type*} (p : PMF X) : pmfSetProb p ∅ = 0 := by
  simp [pmfSetProb_def]

@[simp] lemma pmfSetProb_univ {X : Type*} (p : PMF X) : pmfSetProb p Set.univ = 1 := by
  simp [pmfSetProb_def, PMF.toOuterMeasure_apply, p.tsum_coe]

@[simp] lemma pmfSetProb_singleton {X : Type*} (p : PMF X) (x : X) :
    pmfSetProb p {x} = (p x).toReal := by
  rw [pmfSetProb_def, PMF.toOuterMeasure_apply_singleton]

lemma pmfSetProb_eq_sum {X : Type*} [Fintype X] (p : PMF X) (S : Set X) :
    pmfSetProb p S = ∑ x : X, S.indicator (fun y ↦ (p y).toReal) x := by
  rw [pmfSetProb_def, PMF.toOuterMeasure_apply_fintype,
    ENNReal.toReal_sum (fun x _ ↦ by by_cases hx : x ∈ S <;> simp [hx, p.apply_ne_top x])]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ S <;> simp [hx]

/-- Under uniform positivity `HasUniformFloor α p`, every set `S` has probability at least
`α * |S|`. -/
theorem mul_ncard_le_pmfSetProb {X : Type*} [Finite X] {α : ℝ} {p : PMF X}
    (hp : HasUniformFloor α p) (S : Set X) : α * (Set.ncard S : ℝ) ≤ pmfSetProb p S := by
  classical
  let _ := Fintype.ofFinite X
  have hfin : S.Finite := Set.toFinite S
  rw [pmfSetProb_eq_sum, Set.ncard_eq_toFinset_card S hfin]
  have hsum : ∑ x : X, S.indicator (fun y ↦ (p y).toReal) x =
      ∑ x ∈ hfin.toFinset, (p x).toReal := by
    rw [← Finset.sum_subset (Finset.subset_univ hfin.toFinset)]
    · exact Finset.sum_congr rfl fun x hx ↦
        Set.indicator_of_mem ((Set.Finite.mem_toFinset hfin).mp hx) _
    · exact fun x _ hx ↦ Set.indicator_of_notMem (by simpa [Set.Finite.mem_toFinset] using hx) _
  rw [hsum]
  calc α * (hfin.toFinset.card : ℝ) = ∑ _x ∈ hfin.toFinset, α := by simp [mul_comm]
    _ ≤ ∑ x ∈ hfin.toFinset, (p x).toReal := Finset.sum_le_sum fun x _ ↦ hp.le_toReal x

/-- Batch escape probability `1 - (1 - q)^M` from `M` i.i.d. proposals. -/
def batchEscapeProb (q : ℝ) (M : ℕ) : ℝ := 1 - (1 - q) ^ M

lemma batchEscapeProb_def (q : ℝ) (M : ℕ) : batchEscapeProb q M = 1 - (1 - q) ^ M := (rfl)

@[simp] lemma batchEscapeProb_zero (q : ℝ) : batchEscapeProb q 0 = 0 := by
  simp [batchEscapeProb_def]

@[simp] lemma batchEscapeProb_one (q : ℝ) : batchEscapeProb q 1 = q := by
  simp [batchEscapeProb_def]

lemma batchEscapeProb_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (M : ℕ) :
    0 ≤ batchEscapeProb q M := by
  rw [batchEscapeProb_def, sub_nonneg]; exact pow_le_one₀ (sub_nonneg.mpr hq1) (by linarith)

lemma batchEscapeProb_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {M : ℕ} (hM : 1 ≤ M) :
    0 < batchEscapeProb q M := by
  rw [batchEscapeProb_def, sub_pos]
  exact pow_lt_one₀ (sub_nonneg.mpr hq1) (by linarith) (Nat.ne_of_gt hM)

lemma batchEscapeProb_le_one {q : ℝ} (hq1 : q ≤ 1) (M : ℕ) : batchEscapeProb q M ≤ 1 := by
  rw [batchEscapeProb_def, sub_le_self_iff]; exact pow_nonneg (sub_nonneg.mpr hq1) M

lemma batchEscapeProb_mono {q₁ q₂ : ℝ} (hq12 : q₁ ≤ q₂) (hq21 : q₂ ≤ 1) (M : ℕ) :
    batchEscapeProb q₁ M ≤ batchEscapeProb q₂ M := by
  rw [batchEscapeProb_def, batchEscapeProb_def]
  exact sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr hq21) (by linarith) M) 1

/-- Small-`q` lower bound `M q (1 - q)^{M - 1} ≤ 1 - (1 - q)^M` for `0 ≤ q ≤ 1`. -/
theorem mul_pow_le_batchEscapeProb {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (M : ℕ) :
    (M : ℝ) * q * (1 - q) ^ (M - 1) ≤ batchEscapeProb q M := by
  rw [batchEscapeProb_def]
  have hgeom : 1 - (1 - q) ^ M = q * ∑ i ∈ Finset.range M, (1 - q) ^ i := by
    have h := geom_sum_mul (1 - q) M; linarith
  have hsum : (M : ℝ) * (1 - q) ^ (M - 1) ≤ ∑ i ∈ Finset.range M, (1 - q) ^ i :=
    calc (M : ℝ) * (1 - q) ^ (M - 1) = ∑ _i ∈ Finset.range M, (1 - q) ^ (M - 1) := by simp
      _ ≤ ∑ i ∈ Finset.range M, (1 - q) ^ i := Finset.sum_le_sum fun i hi ↦
        pow_le_pow_of_le_one (sub_nonneg.mpr hq1) (by linarith)
          (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))
  rw [hgeom]; nlinarith

section LevelEscape
variable {X : Type*} [Fintype X] [Nonempty X] {N : ℕ} [NeZero N]

/-- Worst-case single-proposal escape probability `q_k` at fitness level `k`. -/
noncomputable def singleEscapeProb (φ : X → ℝ) (ε : ℝ) (Gseq : ℕ → Population X N → PMF X)
    (k : Fin (numLevels φ)) : ℝ :=
  sInf {r : ℝ | ∃ t : ℕ, ∃ P : Population X N,
    level φ ε P = k ∧ r = pmfSetProb (Gseq t P) (escapeSet φ k)}

lemma singleEscapeProb_def (φ : X → ℝ) (ε : ℝ) (Gseq : ℕ → Population X N → PMF X)
    (k : Fin (numLevels φ)) : singleEscapeProb φ ε Gseq k = sInf {r : ℝ | ∃ t : ℕ,
      ∃ P : Population X N, level φ ε P = k ∧ r = pmfSetProb (Gseq t P) (escapeSet φ k)} := (rfl)

/-- Static single-proposal escape probability `q_k` for a static kernel `G`. -/
noncomputable def staticSingleEscapeProb (φ : X → ℝ) (ε : ℝ) (G : Population X N → PMF X)
    (k : Fin (numLevels φ)) : ℝ := singleEscapeProb φ ε (fun _ ↦ G) k

lemma staticSingleEscapeProb_def (φ : X → ℝ) (ε : ℝ) (G : Population X N → PMF X)
    (k : Fin (numLevels φ)) :
    staticSingleEscapeProb φ ε G k = singleEscapeProb φ ε (fun _ ↦ G) k := (rfl)

theorem staticSingleEscapeProb_eq_sInf (φ : X → ℝ) (ε : ℝ) (G : Population X N → PMF X)
    (k : Fin (numLevels φ)) : staticSingleEscapeProb φ ε G k = sInf {r : ℝ |
      ∃ P : Population X N, level φ ε P = k ∧ r = pmfSetProb (G P) (escapeSet φ k)} := by
  rw [staticSingleEscapeProb_def, singleEscapeProb_def]; congr 1; ext r; simp

lemma singleEscapeProb_nonneg (φ : X → ℝ) (ε : ℝ) (Gseq : ℕ → Population X N → PMF X)
    (k : Fin (numLevels φ)) : 0 ≤ singleEscapeProb φ ε Gseq k :=
  Real.sInf_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ pmfSetProb_nonneg _ _

lemma singleEscapeProb_le_pmfSetProb (φ : X → ℝ) (ε : ℝ) (Gseq : ℕ → Population X N → PMF X)
    (k : Fin (numLevels φ)) (t : ℕ) {P : Population X N} (hP : level φ ε P = k) :
    singleEscapeProb φ ε Gseq k ≤ pmfSetProb (Gseq t P) (escapeSet φ k) :=
  csInf_le ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ pmfSetProb_nonneg _ _⟩ ⟨t, P, hP, rfl⟩

lemma singleEscapeProb_le_one (φ : X → ℝ) (ε : ℝ) (Gseq : ℕ → Population X N → PMF X)
    (k : Fin (numLevels φ)) : singleEscapeProb φ ε Gseq k ≤ 1 := by
  by_cases hne : ∃ P : Population X N, level φ ε P = k
  · obtain ⟨P, hP⟩ := hne
    exact (singleEscapeProb_le_pmfSetProb φ ε Gseq k 0 hP).trans (pmfSetProb_le_one _ _)
  · have hEmpty : {r : ℝ | ∃ t : ℕ, ∃ P : Population X N,
        level φ ε P = k ∧ r = pmfSetProb (Gseq t P) (escapeSet φ k)} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun _ P hP _ ↦ hne ⟨P, hP⟩
    rw [singleEscapeProb_def, hEmpty, Real.sInf_empty]; norm_num

/-- Under uniform positivity `α`, `α * |A_k^+| ≤ q_k` whenever level `k` is inhabited. -/
theorem mul_ncard_le_singleEscapeProb (φ : X → ℝ) (ε : ℝ) (Gseq : ℕ → Population X N → PMF X)
    {α : ℝ} (hpos : ∀ t P, HasUniformFloor α (Gseq t P)) {k : Fin (numLevels φ)}
    (hk : ∃ P : Population X N, level φ ε P = k) :
    α * (Set.ncard (escapeSet φ k) : ℝ) ≤ singleEscapeProb φ ε Gseq k := by
  obtain ⟨P₀, hP₀⟩ := hk; rw [singleEscapeProb_def]
  refine le_csInf ⟨pmfSetProb (Gseq 0 P₀) (escapeSet φ k), 0, P₀, hP₀, rfl⟩ ?_
  rintro _ ⟨t, P, -, rfl⟩; exact mul_ncard_le_pmfSetProb (hpos t P) (escapeSet φ k)

/-- Strict positivity `q_k > 0` at every inhabited transient level `k < K(ε)`. -/
theorem singleEscapeProb_pos (φ : X → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (Gseq : ℕ → Population X N → PMF X) {α : ℝ} (hpos : ∀ t P, HasUniformFloor α (Gseq t P))
    {k : Fin (numLevels φ)} (hkt : k < targetLevel φ ε)
    (hk : ∃ P : Population X N, level φ ε P = k) : 0 < singleEscapeProb φ ε Gseq k := by
  obtain ⟨x, hx⟩ := targetSet_nonempty φ hε; rw [mem_targetSet_iff] at hx
  have hncard_pos : 0 < Set.ncard (escapeSet φ k) := (Set.ncard_pos (Set.toFinite _)).mpr
    ⟨x, by rw [mem_escapeSet_iff]; exact ((lt_targetLevel_iff φ hε).mp hkt).trans_le hx⟩
  have ⟨P₀, _⟩ := hk
  exact (mul_pos (hpos 0 P₀).pos (Nat.cast_pos.mpr hncard_pos)).trans_le
    (mul_ncard_le_singleEscapeProb φ ε Gseq hpos hk)

lemma staticSingleEscapeProb_le_pmfSetProb (φ : X → ℝ) (ε : ℝ) (G : Population X N → PMF X)
    (k : Fin (numLevels φ)) {P : Population X N} (hP : level φ ε P = k) :
    staticSingleEscapeProb φ ε G k ≤ pmfSetProb (G P) (escapeSet φ k) :=
  singleEscapeProb_le_pmfSetProb φ ε (fun _ ↦ G) k 0 hP

lemma staticSingleEscapeProb_le_one (φ : X → ℝ) (ε : ℝ) (G : Population X N → PMF X)
    (k : Fin (numLevels φ)) : staticSingleEscapeProb φ ε G k ≤ 1 :=
  singleEscapeProb_le_one φ ε (fun _ ↦ G) k

theorem staticSingleEscapeProb_pos (φ : X → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (G : Population X N → PMF X)
    {α : ℝ} (hpos : ∀ P, HasUniformFloor α (G P)) {k : Fin (numLevels φ)}
    (hkt : k < targetLevel φ ε) (hk : ∃ P : Population X N, level φ ε P = k) :
    0 < staticSingleEscapeProb φ ε G k :=
  singleEscapeProb_pos φ hε (fun _ ↦ G) (fun _ P ↦ hpos P) hkt hk

/-- Landscape difficulty `D = ∑_{k=ℓ(P₀)}^{K(ε)-1} 1 / q_k`. -/
noncomputable def landscapeDifficulty (φ : X → ℝ) (ε : ℝ) (P₀ : Population X N)
    (Gseq : ℕ → Population X N → PMF X) : ℝ :=
  ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε), 1 / singleEscapeProb φ ε Gseq k

lemma landscapeDifficulty_def (φ : X → ℝ) (ε : ℝ) (P₀ : Population X N)
    (Gseq : ℕ → Population X N → PMF X) : landscapeDifficulty φ ε P₀ Gseq =
      ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε), 1 / singleEscapeProb φ ε Gseq k := (rfl)

lemma sum_Ico_fin_eq_sum_Ico_nat {n : ℕ} [NeZero n] (a b : Fin n) (f : Fin n → ℝ) :
    ∑ k ∈ Finset.Ico a b, f k = ∑ k ∈ Finset.Ico a.1 b.1, f (Fin.ofNat n k) := by
  refine Finset.sum_nbij' (fun k : Fin n ↦ k.1) (fun k : ℕ ↦ Fin.ofNat n k) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Ico] at hk ⊢; exact hk
  · intro k hk; rw [Finset.mem_Ico] at hk ⊢
    change a.1 ≤ (Fin.ofNat n k).1 ∧ (Fin.ofNat n k).1 < b.1
    simpa [Fin.ofNat, Nat.mod_eq_of_lt (hk.2.trans b.isLt)] using hk
  · intro k _; ext; simp [Fin.ofNat, Nat.mod_eq_of_lt k.isLt]
  · intro k hk; simp [Fin.ofNat, Nat.mod_eq_of_lt ((Finset.mem_Ico.mp hk).2.trans b.isLt)]
  · intro k _; congr 1; ext; simp [Fin.ofNat, Nat.mod_eq_of_lt k.isLt]

lemma landscapeDifficulty_eq_sum_Ico_nat (φ : X → ℝ) (ε : ℝ) (P₀ : Population X N)
    (Gseq : ℕ → Population X N → PMF X) : landscapeDifficulty φ ε P₀ Gseq =
      ∑ k ∈ Finset.Ico (levelNat φ ε P₀) (targetLevel φ ε).1,
        1 / singleEscapeProb φ ε Gseq (Fin.ofNat (numLevels φ) k) := by
  rw [landscapeDifficulty_def, sum_Ico_fin_eq_sum_Ico_nat]; rfl

lemma landscapeDifficulty_nonneg (φ : X → ℝ) (ε : ℝ) (P₀ : Population X N)
    (Gseq : ℕ → Population X N → PMF X) : 0 ≤ landscapeDifficulty φ ε P₀ Gseq :=
  Finset.sum_nonneg fun k _ ↦ one_div_nonneg.mpr (singleEscapeProb_nonneg φ ε Gseq k)

omit [Nonempty X] in
/-- Outer-measure probability that none of `M` i.i.d.\ draws from `p : PMF X` falls in `S`. -/
theorem prodPMF_outer_forall_notMem (p : PMF X) (M : ℕ) (S : Set X) :
    (prodPMF (fun _ : Fin M ↦ p)).toOuterMeasure {c : Fin M → X | ∀ i : Fin M, c i ∉ S} =
      (1 - p.toOuterMeasure S) ^ M := by
  rw [PMF.toOuterMeasure_apply_fintype]
  have hterm : ∀ c : Fin M → X,
      ({c : Fin M → X | ∀ i : Fin M, c i ∉ S}).indicator
          (fun c ↦ prodPMF (fun _ : Fin M ↦ p) c) c =
        ∏ i : Fin M, Sᶜ.indicator p (c i) := fun c ↦ by
    by_cases hc : ∀ i : Fin M, c i ∉ S
    · rw [Set.indicator_of_mem hc, prodPMF_apply]
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hc i) _).symm
    · rw [Set.indicator_of_notMem hc]; push Not at hc; obtain ⟨i₀, hi₀⟩ := hc
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm
  simp_rw [hterm, ← Fintype.prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsplit : (∑ x : X, Sᶜ.indicator p x) + p.toOuterMeasure S = 1 := by
    rw [PMF.toOuterMeasure_apply_fintype, ← Finset.sum_add_distrib,
      ← ((tsum_fintype fun x ↦ p x).symm.trans p.tsum_coe)]
    exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ S <;> simp [hx]
  rw [ENNReal.eq_sub_of_add_eq (pmfSetProb_outer_ne_top p S) hsplit]

/-- Under uniform positivity `α` and elitism, a one-step batch transition from any `P` lands
in `OmegaTrans` with probability at most `(1 - α)^M`. -/
theorem stepPMF_toMeasure_omegaTrans_le [DecidableEq X] (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε)
    (M : ℕ) (sel : Population X N → (Fin M → X) → Population X N) (P : Population X N)
    (hsel : ∀ c : Fin M → X, IsTopN φ P c (sel P c)) {p : PMF X} (hp : HasUniformFloor α p) :
    (stepPMF M sel (fun _ ↦ p) P).toMeasure (OmegaTrans φ ε N) ≤ ENNReal.ofReal ((1 - α) ^ M) := by
  obtain ⟨x₀, hx₀⟩ := targetSet_nonempty φ hε; rw [mem_targetSet_iff] at hx₀
  have hsub : sel P ⁻¹' OmegaTrans φ ε N ⊆ {c : Fin M → X | ∀ i : Fin M, c i ∉ ({x₀} : Set X)} := by
    intro c hc i hci; rw [Set.mem_singleton_iff] at hci
    rw [Set.mem_preimage, mem_OmegaTrans_iff_eliteFitness hε] at hc
    exact absurd (hx₀.trans (hci ▸ apply_le_eliteFitness_of_isTopN (hsel c) i)) hc.not_ge
  have hmeas_eq : (stepPMF M sel (fun _ ↦ p) P).toMeasure (OmegaTrans φ ε N) =
      (prodPMF (fun _ : Fin M ↦ p)).toOuterMeasure (sel P ⁻¹' OmegaTrans φ ε N) := by
    rw [stepPMF_def, PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply]
  have hα1 : α ≤ 1 := hp.le_inv_card.trans
    (inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos (α := X)))
  have hpx₀ : ENNReal.ofReal α ≤ p.toOuterMeasure {x₀} := by
    rw [PMF.toOuterMeasure_apply_singleton, ← ENNReal.ofReal_toReal (p.apply_ne_top x₀)]
    exact ENNReal.ofReal_le_ofReal (hp.le_toReal x₀)
  calc (stepPMF M sel (fun _ ↦ p) P).toMeasure (OmegaTrans φ ε N)
      ≤ (prodPMF (fun _ : Fin M ↦ p)).toOuterMeasure
          {c : Fin M → X | ∀ i : Fin M, c i ∉ ({x₀} : Set X)} :=
        hmeas_eq ▸ (prodPMF (fun _ : Fin M ↦ p)).toOuterMeasure.mono hsub
    _ = (1 - p.toOuterMeasure {x₀}) ^ M := prodPMF_outer_forall_notMem p M {x₀}
    _ ≤ (1 - ENNReal.ofReal α) ^ M := by gcongr
    _ = ENNReal.ofReal ((1 - α) ^ M) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hp.pos.le,
        ← ENNReal.ofReal_pow (sub_nonneg.mpr hα1)]

/-- Lower bound on the probability of advancing past level `k < K(ε)` in a single `M`-proposal
round under elitist top-`N` selection. -/
theorem stepPMF_toMeasure_level_ge_succ [DecidableEq X] (φ : X → ℝ) (ε : ℝ) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N) (P : Population X N)
    (hsel : ∀ c : Fin M → X, IsTopN φ P c (sel P c)) (p : PMF X) {k : Fin (numLevels φ)}
    (hk : k < targetLevel φ ε) :
    ENNReal.ofReal (batchEscapeProb (pmfSetProb p (escapeSet φ k)) M) ≤
      (stepPMF M sel (fun _ ↦ p) P).toMeasure
        {P' : Population X N | k.1 + 1 ≤ levelNat φ ε P'} := by
  let S' : Set (Population X N) := {P' : Population X N | k.1 + 1 ≤ levelNat φ ε P'}
  have hsub : sel P ⁻¹' S'ᶜ ⊆ {c : Fin M → X | ∀ i : Fin M, c i ∉ escapeSet φ k} := by
    intro c hc i hci; rw [Set.mem_preimage, Set.mem_compl_iff] at hc; apply hc
    rw [mem_escapeSet_iff] at hci
    have hrank : k < eliteRank φ (sel P c) := by
      rw [← levelVal_lt_iff, levelVal_eliteRank]
      exact hci.trans_le (apply_le_eliteFitness_of_isTopN (hsel c) i)
    change k.1 + 1 ≤ levelNat φ ε (sel P c); rw [levelNat_def, level_def]; exact lt_min hk hrank
  have hcompl : (stepPMF M sel (fun _ ↦ p) P).toMeasure S' =
      1 - (stepPMF M sel (fun _ ↦ p) P).toMeasure S'ᶜ :=
    ENNReal.eq_sub_of_add_eq (measure_ne_top _ _)
      (by rw [measure_add_measure_compl MeasurableSet.of_discrete, measure_univ])
  have hle_compl : (stepPMF M sel (fun _ ↦ p) P).toMeasure S'ᶜ ≤
      ENNReal.ofReal ((1 - pmfSetProb p (escapeSet φ k)) ^ M) := by
    calc (stepPMF M sel (fun _ ↦ p) P).toMeasure S'ᶜ
        = (prodPMF (fun _ : Fin M ↦ p)).toOuterMeasure (sel P ⁻¹' S'ᶜ) := by
          rw [stepPMF_def, PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply]
      _ ≤ (prodPMF (fun _ : Fin M ↦ p)).toOuterMeasure
          {c : Fin M → X | ∀ i : Fin M, c i ∉ escapeSet φ k} :=
        (prodPMF (fun _ : Fin M ↦ p)).toOuterMeasure.mono hsub
      _ = (1 - p.toOuterMeasure (escapeSet φ k)) ^ M :=
        prodPMF_outer_forall_notMem p M (escapeSet φ k)
      _ = ENNReal.ofReal ((1 - pmfSetProb p (escapeSet φ k)) ^ M) := by
        rw [← ofReal_pmfSetProb p (escapeSet φ k), ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_sub 1 (pmfSetProb_nonneg p _),
          ← ENNReal.ofReal_pow (sub_nonneg.mpr (pmfSetProb_le_one p _))]
  rw [batchEscapeProb_def, hcompl,
    ENNReal.ofReal_sub 1 (pow_nonneg (sub_nonneg.mpr (pmfSetProb_le_one p _)) M),
    ENNReal.ofReal_one]
  exact tsub_le_tsub_left hle_compl 1

end LevelEscape

end EscapeProbabilities

/-! ### 2. Filtered geometric-tail, sojourn-domination, and `adaptivePathLaw` engine -/

section FilteredEngine

section PathLawInstances
variable {X : Type*} [Fintype X] {N M : ℕ}

instance instIsFiniteMeasureStaticChainLaw (ν₀ : Measure (Population X N)) [IsFiniteMeasure ν₀]
    (G : Population X N → PMF X) (sel : Population X N → (Fin M → X) → Population X N) :
    IsFiniteMeasure (staticChainLaw ν₀ G M sel) := by
  rw [staticChainLaw_def]; infer_instance

instance instIsProbabilityMeasureStaticChainLaw (ν₀ : Measure (Population X N))
    [IsProbabilityMeasure ν₀] (G : Population X N → PMF X)
    (sel : Population X N → (Fin M → X) → Population X N) :
    IsProbabilityMeasure (staticChainLaw ν₀ G M sel) := by
  rw [staticChainLaw_def]; infer_instance

end PathLawInstances

section DeterministicSojourn
variable {X : Type*} [Fintype X] [Nonempty X] {N : ℕ} [NeZero N]

/-- Sojourn time spent at fitness level `k : ℕ` along the trajectory `Pseq`. -/
noncomputable def levelSojourn {Ω : Type*} (φ : X → ℝ) (ε : ℝ)
    (Pseq : ℕ → Ω → Population X N) (k : ℕ) (ω : Ω) : ℕ∞ :=
  {t : ℕ | levelNat φ ε (Pseq t ω) = k}.encard

lemma levelSojourn_def {Ω : Type*} (φ : X → ℝ) (ε : ℝ) (Pseq : ℕ → Ω → Population X N) (k : ℕ) :
    levelSojourn φ ε Pseq k = fun ω ↦ {t : ℕ | levelNat φ ε (Pseq t ω) = k}.encard := (rfl)

@[simp] lemma levelSojourn_apply {Ω : Type*} (φ : X → ℝ) (ε : ℝ)
    (Pseq : ℕ → Ω → Population X N) (k : ℕ) (ω : Ω) :
    levelSojourn φ ε Pseq k ω = {t : ℕ | levelNat φ ε (Pseq t ω) = k}.encard := (rfl)

lemma measurableSet_lt_levelSojourn {Ω : Type*} [MeasurableSpace Ω] (φ : X → ℝ) (ε : ℝ)
    (Pseq : ℕ → Ω → Population X N) (hP : ∀ t : ℕ, Measurable (Pseq t)) (k s : ℕ) :
    MeasurableSet {ω : Ω | (s : ℕ∞) < levelSojourn φ ε Pseq k ω} := by
  classical
  have hset : {ω : Ω | (s : ℕ∞) < levelSojourn φ ε Pseq k ω} =
      ⋃ M : ℕ, {ω : Ω | s < ((Finset.range M).filter
        (fun t ↦ levelNat φ ε (Pseq t ω) = k)).card} := by
    ext ω; simp only [Set.mem_ofPred_eq, levelSojourn_apply, Set.mem_iUnion]
    constructor
    · intro hs
      have hle_enc : ((s + 1 : ℕ) : ℕ∞) ≤ {t : ℕ | levelNat φ ε (Pseq t ω) = k}.encard := by
        simpa [Nat.cast_add, Nat.cast_one] using Order.add_one_le_of_lt hs
      obtain ⟨F, hF_sub, hF_card⟩ := Set.exists_subset_encard_eq hle_enc
      have hF_fin : F.Finite := Set.finite_of_encard_eq_coe hF_card
      have hFf_card : hF_fin.toFinset.card = s + 1 := by
        have h := Set.encard_coe_eq_coe_finsetCard hF_fin.toFinset
        rw [Set.Finite.coe_toFinset, hF_card] at h; exact Nat.cast_injective h.symm
      refine ⟨hF_fin.toFinset.sup id + 1, (Nat.lt_add_one s).trans_le
        (hFf_card ▸ Finset.card_le_card fun t ht ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) ht)),
            hF_sub ((Set.Finite.mem_toFinset hF_fin).mp ht)⟩)⟩
    · rintro ⟨M, hM⟩
      exact (Nat.cast_lt.mpr hM).trans_le ((Set.encard_coe_eq_coe_finsetCard _).symm ▸
        Set.encard_le_encard fun t ht ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2)
  rw [hset]
  refine MeasurableSet.iUnion fun M ↦ ?_
  have heq : (fun ω : Ω ↦ ((Finset.range M).filter
      (fun t ↦ levelNat φ ε (Pseq t ω) = k)).card) =
      fun ω ↦ ∑ t ∈ Finset.range M, if levelNat φ ε (Pseq t ω) = k then 1 else 0 := by
    ext ω; rw [Finset.card_filter]
  have hmeas_card : Measurable (fun ω : Ω ↦ ((Finset.range M).filter
      (fun t ↦ levelNat φ ε (Pseq t ω) = k)).card) := by
    rw [heq]
    exact Finset.measurable_sum (Finset.range M) fun t _ ↦
      (Measurable.of_discrete (f := fun P : Population X N ↦
        if levelNat φ ε P = k then (1 : ℕ) else 0)).comp (hP t)
  exact measurableSet_Ioi.preimage hmeas_card

/-- For any monotone sequence `L : ℕ → ℕ` whose hitting time of `[k + 1, ∞)` is finite, the
sojourn time at value `k` equals `τ_{k+1} - τ_k`. -/
theorem encard_eq_hittingAfter_sub {L : ℕ → ℕ} (hmono : Monotone L) (k : ℕ)
    (hfin : MeasureTheory.hittingAfter (fun t (_ : Unit) ↦ L t) (Set.Ici (k + 1)) 0 () < ⊤) :
    {t : ℕ | L t = k}.encard =
      ((ENat.toNat (MeasureTheory.hittingAfter (fun t (_ : Unit) ↦ L t) (Set.Ici (k + 1)) 0 ()) -
        ENat.toNat (MeasureTheory.hittingAfter (fun t (_ : Unit) ↦ L t) (Set.Ici k) 0 ()) : ℕ) :
        ℕ∞) := by
  let u : ℕ → Unit → ℕ := fun t _ ↦ L t
  let τk : WithTop ℕ := MeasureTheory.hittingAfter u (Set.Ici k) 0 ()
  let τk1 : WithTop ℕ := MeasureTheory.hittingAfter u (Set.Ici (k + 1)) 0 ()
  have hτk_lt : τk < ⊤ :=
    (MeasureTheory.hittingAfter_anti u 0 (Set.Ici_subset_Ici.mpr (Nat.le_succ k)) ()).trans_lt hfin
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hτk_lt.ne
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
  have ha' : τk = WithTop.some a := ha.symm
  have hb' : τk1 = WithTop.some b := hb.symm
  have hLa : k ≤ L a := by
    obtain ⟨j, ⟨_, hja⟩, hj⟩ := MeasureTheory.hittingAfter_le_iff.mp (le_of_eq ha')
    exact (Set.mem_Ici.mp hj).trans (hmono hja)
  have hLb : k + 1 ≤ L b := by
    obtain ⟨j, ⟨_, hjb⟩, hj⟩ := MeasureTheory.hittingAfter_le_iff.mp (le_of_eq hb')
    exact (Set.mem_Ici.mp hj).trans (hmono hjb)
  have hset : {t : ℕ | L t = k} = Set.Ico a b := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    constructor
    · intro hLt; refine ⟨?_, ?_⟩
      · have hle : τk ≤ WithTop.some t :=
          MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le t) (Set.mem_Ici.mpr (hLt ▸ le_rfl))
        rw [ha', WithTop.coe_le_coe] at hle; exact hle
      · by_contra! hbt; have := hLb.trans (hmono hbt); omega
    · rintro ⟨hat, htb⟩
      have hge : k ≤ L t := hLa.trans (hmono hat)
      have hlt_wt : WithTop.some t < τk1 := by rw [hb', WithTop.coe_lt_coe]; exact htb
      have hnot := MeasureTheory.notMem_of_lt_hittingAfter hlt_wt (Nat.zero_le t)
      simp only [u, Set.mem_Ici, not_le] at hnot
      exact le_antisymm (Nat.lt_succ_iff.mp hnot) hge
  have ha_nat : ENat.toNat τk = a := by rw [ha']; exact WithTop.untopD_coe 0 a
  have hb_nat : ENat.toNat τk1 = b := by rw [hb']; exact WithTop.untopD_coe 0 b
  rw [hset, ← Finset.coe_Ico, Set.encard_coe_eq_coe_finsetCard, Nat.card_Ico, ha_nat, hb_nat]

/-- Decomposition of a finite hitting time `hittingAfter L (Set.Ici K) 0` as the sum of level
sojourns for `k ∈ Finset.Ico (L 0) K`. -/
theorem hittingAfter_eq_sum_sojourn {L : ℕ → ℕ} (hmono : Monotone L) {K : ℕ}
    (hfin : MeasureTheory.hittingAfter (fun t (_ : Unit) ↦ L t) (Set.Ici K) 0 () < ⊤) :
    (ENat.toNat (MeasureTheory.hittingAfter (fun t (_ : Unit) ↦ L t) (Set.Ici K) 0 ()) : ℕ∞) =
      ∑ k ∈ Finset.Ico (L 0) K, ({t : ℕ | L t = k}.encard : ℕ∞) := by
  let u : ℕ → Unit → ℕ := fun t _ ↦ L t
  have hzero : ∀ {j : ℕ}, j ≤ L 0 → MeasureTheory.hittingAfter u (Set.Ici j) 0 () = 0 :=
    fun hj ↦ le_antisymm (MeasureTheory.hittingAfter_le_of_mem le_rfl (Set.mem_Ici.mpr hj))
      (MeasureTheory.le_hittingAfter ())
  have h0_nat : ENat.toNat (0 : WithTop ℕ) = 0 := ENat.toNat_zero
  by_cases hLK : L 0 ≤ K
  · induction K, hLK using Nat.le_induction with
    | base =>
      rw [Finset.Ico_self, Finset.sum_empty]
      change (ENat.toNat (MeasureTheory.hittingAfter u (Set.Ici (L 0)) 0 ()) : ℕ∞) = 0
      rw [hzero le_rfl, h0_nat, Nat.cast_zero]
    | succ k hLk ih =>
      have hk_fin : MeasureTheory.hittingAfter u (Set.Ici k) 0 () < ⊤ :=
        (MeasureTheory.hittingAfter_anti u 0 (Set.Ici_subset_Ici.mpr (Nat.le_succ k)) ()).trans_lt
          hfin
      have hle : ENat.toNat (MeasureTheory.hittingAfter u (Set.Ici k) 0 ()) ≤
          ENat.toNat (MeasureTheory.hittingAfter u (Set.Ici (k + 1)) 0 ()) :=
        ENat.toNat_le_toNat
          (MeasureTheory.hittingAfter_anti u 0 (Set.Ici_subset_Ici.mpr (Nat.le_succ k)) ()) hfin.ne
      rw [Finset.sum_Ico_succ_top hLk, ← ih hk_fin, encard_eq_hittingAfter_sub hmono k hfin,
        ← Nat.cast_add, Nat.add_sub_of_le hle]
  · have hK : K < L 0 := lt_of_not_ge hLK
    rw [Finset.Ico_eq_empty_of_le hK.le, Finset.sum_empty]
    change (ENat.toNat (MeasureTheory.hittingAfter u (Set.Ici K) 0 ()) : ℕ∞) = 0
    rw [hzero hK.le, h0_nat, Nat.cast_zero]

theorem levelSojourn_eq_hittingTime_sub {Ω : Type*} (φ : X → ℝ) (ε : ℝ)
    (Pseq : ℕ → Ω → Population X N) (k : ℕ) (ω : Ω)
    (hmono : Monotone (fun t ↦ levelNat φ ε (Pseq t ω)))
    (hfin : levelHittingTime φ ε Pseq (k + 1) ω < ⊤) :
    levelSojourn φ ε Pseq k ω =
      ((ENat.toNat (levelHittingTime φ ε Pseq (k + 1) ω) -
        ENat.toNat (levelHittingTime φ ε Pseq k ω) : ℕ) : ℕ∞) := by
  have h1 : ∀ j, levelHittingTime φ ε Pseq j ω =
      MeasureTheory.hittingAfter (fun t (_ : Unit) ↦ levelNat φ ε (Pseq t ω)) (Set.Ici j) 0 () :=
    fun j ↦ by simp [levelHittingTime_apply, MeasureTheory.hittingAfter_def]
  rw [levelSojourn_apply, h1 (k + 1), h1 k]
  exact encard_eq_hittingAfter_sub hmono k (by rw [← h1 (k + 1)]; exact hfin)

theorem levelSojourn_toNat_eq_hittingTime_sub {Ω : Type*} (φ : X → ℝ) (ε : ℝ)
    (Pseq : ℕ → Ω → Population X N) (k : ℕ) (ω : Ω)
    (hmono : Monotone (fun t ↦ levelNat φ ε (Pseq t ω)))
    (hfin : levelHittingTime φ ε Pseq (k + 1) ω < ⊤) :
    ((levelSojourn φ ε Pseq k ω).toNat : ℝ) =
      (ENat.toNat (levelHittingTime φ ε Pseq (k + 1) ω) : ℝ) -
        (ENat.toNat (levelHittingTime φ ε Pseq k ω) : ℝ) := by
  have hle : ENat.toNat (levelHittingTime φ ε Pseq k ω) ≤
      ENat.toNat (levelHittingTime φ ε Pseq (k + 1) ω) :=
    ENat.toNat_le_toNat (by
      simp only [levelHittingTime_apply]
      exact MeasureTheory.hittingAfter_anti _ 0 (Set.Ici_subset_Ici.mpr (Nat.le_succ k)) ω) hfin.ne
  have hnat : (levelSojourn φ ε Pseq k ω).toNat =
      ENat.toNat (levelHittingTime φ ε Pseq (k + 1) ω) -
        ENat.toNat (levelHittingTime φ ε Pseq k ω) := by
    rw [levelSojourn_eq_hittingTime_sub φ ε Pseq k ω hmono hfin, ENat.toNat_natCast]
  rw [hnat, Nat.cast_sub hle]

theorem hittingTime_eq_sum_levelSojourn {Ω : Type*} (φ : X → ℝ) (ε : ℝ)
    (Pseq : ℕ → Ω → Population X N) (ω : Ω)
    (hmono : Monotone (fun t ↦ levelNat φ ε (Pseq t ω)))
    (hfin : hittingTime φ ε Pseq ω < ⊤) :
    (ENat.toNat (hittingTime φ ε Pseq ω) : ℝ) =
      ∑ k ∈ Finset.Ico (levelNat φ ε (Pseq 0 ω)) (targetLevel φ ε).1,
        ((levelSojourn φ ε Pseq k ω).toNat : ℝ) := by
  have htau : hittingTime φ ε Pseq ω = levelHittingTime φ ε Pseq (targetLevel φ ε).1 ω := by
    rw [hittingTime_eq_levelHittingTime_targetLevel]
  have hfinK : levelHittingTime φ ε Pseq (targetLevel φ ε).1 ω < ⊤ := htau ▸ hfin
  have h1 : ∀ j, levelHittingTime φ ε Pseq j ω =
      MeasureTheory.hittingAfter (fun t (_ : Unit) ↦ levelNat φ ε (Pseq t ω)) (Set.Ici j) 0 () :=
    fun j ↦ by simp [levelHittingTime_apply, MeasureTheory.hittingAfter_def]
  have hsum_enat :=
    hittingAfter_eq_sum_sojourn hmono (by rw [← h1 (targetLevel φ ε).1]; exact hfinK)
  rw [← h1 (targetLevel φ ε).1, ← htau] at hsum_enat
  have hmem_fin : ∀ k ∈ Finset.Ico (levelNat φ ε (Pseq 0 ω)) (targetLevel φ ε).1,
      levelSojourn φ ε Pseq k ω ≠ ⊤ := fun k hk htop ↦ by
    have hle : levelSojourn φ ε Pseq k ω ≤
        ∑ j ∈ Finset.Ico (levelNat φ ε (Pseq 0 ω)) (targetLevel φ ε).1,
          levelSojourn φ ε Pseq j ω :=
      Finset.single_le_sum (fun j _ ↦ bot_le (a := levelSojourn φ ε Pseq j ω)) hk
    exact ENat.natCast_ne_top _ (hsum_enat ▸ top_unique (htop ▸ hle))
  have heq_toNat : ENat.toNat (hittingTime φ ε Pseq ω) =
      ∑ k ∈ Finset.Ico (levelNat φ ε (Pseq 0 ω)) (targetLevel φ ε).1,
        (levelSojourn φ ε Pseq k ω).toNat := by
    apply Nat.cast_injective (R := ℕ∞); rw [hsum_enat, Nat.cast_sum]
    exact Finset.sum_congr rfl fun k hk ↦ (ENat.natCast_toNat (hmem_fin k hk)).symm
  rw [heq_toNat, Nat.cast_sum]

end DeterministicSojourn

/-- Generic conversion from a summable tail bound `μ.real {s < N} ≤ a s` on a `WithTop ℕ` random
variable `N` to a.s. finiteness, `lintegral` bound, integrability, and expectation bound. -/
private theorem withTop_tail_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (N : Ω → WithTop ℕ)
    (hN : ∀ s : ℕ, MeasurableSet {ω : Ω | (s : WithTop ℕ) < N ω})
    (a : ℕ → ℝ) (ha0 : ∀ s : ℕ, 0 ≤ a s) (ha_sum : Summable a)
    (htail : ∀ s : ℕ, μ.real {ω : Ω | (s : WithTop ℕ) < N ω} ≤ a s) :
    (∀ᵐ ω ∂μ, N ω < ⊤) ∧
      (∫⁻ ω, (ENat.toNat (N ω) : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (∑' s : ℕ, a s)) ∧
      Integrable (fun ω ↦ (ENat.toNat (N ω) : ℝ)) μ ∧
      (∫ ω, (ENat.toNat (N ω) : ℝ) ∂μ ≤ ∑' s : ℕ, a s) := by
  have htop_eq : {ω : Ω | N ω = ⊤} = ⋂ s : ℕ, {ω : Ω | (s : WithTop ℕ) < N ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h s; rw [h, ← WithTop.coe_natCast s]; exact WithTop.coe_lt_top s
    · intro h; by_contra hne; obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
      have hn' := h n; rw [← hn, ← WithTop.coe_natCast n, WithTop.coe_lt_coe] at hn'
      exact lt_irrefl n hn'
  have htop_le : ∀ s : ℕ, μ {ω : Ω | N ω = ⊤} ≤ ENNReal.ofReal (a s) := fun s ↦ by
    calc μ {ω : Ω | N ω = ⊤} ≤ μ {ω : Ω | (s : WithTop ℕ) < N ω} :=
          measure_mono (htop_eq ▸ Set.iInter_subset _ s)
      _ = ENNReal.ofReal (μ.real {ω : Ω | (s : WithTop ℕ) < N ω}) :=
          (MeasureTheory.ofReal_measureReal).symm
      _ ≤ ENNReal.ofReal (a s) := ENNReal.ofReal_le_ofReal (htail s)
  have htend : Tendsto (fun s : ℕ ↦ ENNReal.ofReal (a s)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuous_ofReal.continuousAt (x := 0)).tendsto.comp ha_sum.tendsto_atTop_zero
  have htop_zero : μ {ω : Ω | N ω = ⊤} = 0 := le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall htop_le)) bot_le
  have hae_lt : ∀ᵐ ω ∂μ, N ω < ⊤ := by
    rw [ae_iff]; simpa [not_lt, top_le_iff] using htop_zero
  have hlint_eq : ∫⁻ ω, (ENat.toNat (N ω) : ℝ≥0∞) ∂μ =
      ∑' s : ℕ, μ {ω : Ω | (s : WithTop ℕ) < N ω} := by
    have hae_sum : (fun ω ↦ (ENat.toNat (N ω) : ℝ≥0∞)) =ᵐ[μ] fun ω ↦
        ∑' s : ℕ, ({ω' : Ω | (s : WithTop ℕ) < N ω'}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
      filter_upwards [hae_lt] with ω hω
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hω.ne
      have hto : ENat.toNat (N ω) = n := by rw [← hn]; exact WithTop.untopD_coe 0 n
      have hterm : ∀ s : ℕ, ({ω' : Ω | (s : WithTop ℕ) < N ω'}).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) ω = if s < n then (1 : ℝ≥0∞) else 0 := fun s ↦ by
        simp only [Set.indicator, Set.mem_ofPred_eq, ← hn, ← WithTop.coe_natCast s,
          WithTop.coe_lt_coe]
        by_cases hsn : s < n <;> simp [hsn]
      simp_rw [hterm, hto]
      rw [tsum_eq_sum (s := Finset.range n) (fun s hs ↦ by simp [Finset.mem_range.not.mp hs]),
        Finset.sum_congr rfl (fun s hs ↦ ite_eq_left_iff.mpr fun h ↦
          absurd (Finset.mem_range.mp hs) h),
        Finset.sum_const, Finset.card_range, nsmul_one]
    rw [lintegral_congr_ae hae_sum,
      lintegral_tsum fun s ↦ (measurable_const.indicator (hN s)).aemeasurable]
    exact tsum_congr fun s ↦ lintegral_indicator_one (hN s)
  have hlint_le : ∫⁻ ω, (ENat.toNat (N ω) : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (∑' s : ℕ, a s) := by
    rw [hlint_eq, ENNReal.ofReal_tsum_of_nonneg ha0 ha_sum]
    refine tsum_le_tsum fun s ↦ ?_
    rw [← MeasureTheory.ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (htail s)
  have hmeas_nat : Measurable (fun ω ↦ ENat.toNat (N ω)) := by
    intro S _
    rw [show (fun ω ↦ ENat.toNat (N ω)) ⁻¹' S =
      ⋃ n ∈ S, {ω : Ω | ENat.toNat (N ω) = n} by ext ω; simp]
    refine MeasurableSet.biUnion (Set.to_countable S) fun n _ ↦ ?_
    cases n with
    | zero =>
      have heq : {ω : Ω | ENat.toNat (N ω) = 0} =
          {ω : Ω | (0 : WithTop ℕ) < N ω}ᶜ ∪ {ω : Ω | N ω = ⊤} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, not_lt]
        by_cases h : N ω = ⊤
        · rw [h]; exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ WithTop.untopD_top (0 : ℕ)⟩
        · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp h
          have hto : ENat.toNat (WithTop.some k) = k := WithTop.untopD_coe 0 k
          rw [← hk, hto, ← WithTop.coe_zero, WithTop.coe_le_coe]
          simp
      rw [heq]; exact (hN 0).compl.union (htop_eq ▸ MeasurableSet.iInter hN)
    | succ m =>
      have heq : {ω : Ω | ENat.toNat (N ω) = m + 1} =
          {ω : Ω | (m : WithTop ℕ) < N ω} \ {ω : Ω | ((m + 1 : ℕ) : WithTop ℕ) < N ω} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_lt]
        by_cases h : N ω = ⊤
        · rw [h]
          refine ⟨fun h0 ↦ absurd h0 ?_, fun htop ↦ absurd htop.2 ?_⟩
          · change WithTop.untopD (0 : ℕ) ⊤ ≠ m + 1
            rw [WithTop.untopD_top]; exact (Nat.succ_ne_zero m).symm
          · exact not_le_of_gt (by rw [← WithTop.coe_natCast (m + 1)]; exact WithTop.coe_lt_top _)
        · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp h
          have hto : ENat.toNat (WithTop.some k) = k := WithTop.untopD_coe 0 k
          have hm1 : ((m + 1 : ℕ) : WithTop ℕ) = WithTop.some (m + 1) := WithTop.coe_natCast _
          have hm0 : (m : WithTop ℕ) = WithTop.some m := WithTop.coe_natCast _
          rw [← hk, hto, hm1, hm0, WithTop.coe_lt_coe, WithTop.coe_le_coe]
          omega
      rw [heq]; exact (hN m).diff (hN (m + 1))
  have hmeas_real : Measurable (fun ω ↦ (ENat.toNat (N ω) : ℝ)) :=
    (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp hmeas_nat
  have hint : Integrable (fun ω ↦ (ENat.toNat (N ω) : ℝ)) μ := by
    refine ⟨hmeas_real.aestronglyMeasurable, ?_⟩
    have heq : (fun ω ↦ ‖(ENat.toNat (N ω) : ℝ)‖ₑ) = fun ω ↦ (ENat.toNat (N ω) : ℝ≥0∞) := by
      ext ω; simp
    change ∫⁻ ω, ‖(ENat.toNat (N ω) : ℝ)‖ₑ ∂μ < ⊤
    rw [heq]; exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  have hint_le : ∫ ω, (ENat.toNat (N ω) : ℝ) ∂μ ≤ ∑' s : ℕ, a s := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω ↦ Nat.cast_nonneg _)
      hmeas_real.aestronglyMeasurable]
    have heq : (fun ω ↦ ENNReal.ofReal (ENat.toNat (N ω) : ℝ)) =
        fun ω ↦ (ENat.toNat (N ω) : ℝ≥0∞) := by ext ω; simp
    rw [heq]; exact ENNReal.toReal_le_of_le_ofReal (tsum_nonneg ha0) hlint_le
  exact ⟨hae_lt, hlint_le, hint, hint_le⟩

private theorem enat_tail_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (N : Ω → ℕ∞) (hN : ∀ s : ℕ, MeasurableSet {ω : Ω | (s : ℕ∞) < N ω})
    (a : ℕ → ℝ) (ha0 : ∀ s : ℕ, 0 ≤ a s) (ha_sum : Summable a)
    (htail : ∀ s : ℕ, μ.real {ω : Ω | (s : ℕ∞) < N ω} ≤ a s) :
    (∀ᵐ ω ∂μ, N ω < ⊤) ∧
      (∫⁻ ω, ((N ω).toNat : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (∑' s : ℕ, a s)) ∧
      Integrable (fun ω ↦ ((N ω).toNat : ℝ)) μ ∧
      (∫ ω, ((N ω).toNat : ℝ) ∂μ ≤ ∑' s : ℕ, a s) :=
  withTop_tail_bound μ N hN a ha0 ha_sum htail

section FilteredTailAndSojourn
variable {X : Type*} [Fintype X] [Nonempty X] {N : ℕ} [NeZero N]

/-- General filtered geometric-tail, a.s. finiteness, `lintegral`, and expected hitting-time
bound (`\label{thm:base-conv}` engine). -/
theorem geometric_tail_hittingTime {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (φ : X → ℝ) (ε : ℝ)
    (Pseq : ℕ → Ω → Population X N) (hP : Adapted ℱ Pseq) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hstep : ∀ (t : ℕ) (B : Set Ω), MeasurableSet[ℱ t] B →
      B ⊆ {ω : Ω | Pseq t ω ∈ OmegaTrans φ ε N} →
      μ.real (B ∩ {ω : Ω | Pseq (t + 1) ω ∈ OmegaTrans φ ε N}) ≤ (1 - β) * μ.real B) :
    (∀ T : ℕ, μ.real {ω : Ω | (T : WithTop ℕ) < hittingTime φ ε Pseq ω} ≤ (1 - β) ^ T) ∧
      (∀ᵐ ω ∂μ, hittingTime φ ε Pseq ω < ⊤) ∧
      (∫⁻ ω, (ENat.toNat (hittingTime φ ε Pseq ω) : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (1 / β)) ∧
      Integrable (fun ω ↦ (ENat.toNat (hittingTime φ ε Pseq ω) : ℝ)) μ ∧
      (∫ ω, (ENat.toNat (hittingTime φ ε Pseq ω) : ℝ) ∂μ ≤ 1 / β) := by
  have hE_eq : ∀ T : ℕ, {ω : Ω | (T : WithTop ℕ) < hittingTime φ ε Pseq ω} =
      ⋂ j ∈ Finset.range (T + 1), {ω : Ω | Pseq j ω ∈ OmegaTrans φ ε N} := fun T ↦ by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff,
      mem_OmegaTrans_iff]
    rw [← not_le (a := hittingTime φ ε Pseq ω) (b := (T : WithTop ℕ)), hittingTime_apply,
      ← WithTop.coe_natCast T, MeasureTheory.hittingAfter_le_iff]
    simp [mem_OmegaStar_iff]
  have hE_meas : ∀ T : ℕ,
      MeasurableSet[ℱ T] {ω : Ω | (T : WithTop ℕ) < hittingTime φ ε Pseq ω} := fun T ↦ by
    rw [hE_eq T]
    exact MeasurableSet.biInter (Finset.range (T + 1)).countable_toSet fun j hj ↦
      ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) _ (hP j MeasurableSet.of_discrete)
  have htail : ∀ T : ℕ, μ.real {ω : Ω | (T : WithTop ℕ) < hittingTime φ ε Pseq ω} ≤
      (1 - β) ^ T := fun T ↦ by
    induction T with
    | zero => rw [pow_zero]; exact measureReal_le_one
    | succ T ih =>
      have hsucc : {ω : Ω | ((T + 1 : ℕ) : WithTop ℕ) < hittingTime φ ε Pseq ω} =
          {ω : Ω | (T : WithTop ℕ) < hittingTime φ ε Pseq ω} ∩
            {ω : Ω | Pseq (T + 1) ω ∈ OmegaTrans φ ε N} := by
        rw [hE_eq (T + 1), hE_eq T]; ext ω
        simp only [Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff, Set.mem_inter_iff,
          Set.mem_ofPred_eq]
        refine ⟨fun h ↦ ⟨fun j hj ↦ h j (hj.trans (Nat.le_succ T)), h (T + 1) le_rfl⟩,
          fun ⟨h1, h2⟩ j hj ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le hj with hjlt | rfl
        · exact h1 j (Nat.le_of_lt_succ hjlt)
        · exact h2
      have hsub : {ω : Ω | (T : WithTop ℕ) < hittingTime φ ε Pseq ω} ⊆
          {ω : Ω | Pseq T ω ∈ OmegaTrans φ ε N} := by
        rw [hE_eq T]
        exact fun ω hω ↦ Set.mem_iInter₂.mp hω T (Finset.mem_range.mpr (Nat.lt_succ_self T))
      rw [hsucc, pow_succ']
      exact (hstep T _ (hE_meas T) hsub).trans (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hβ1))
  have ha0 : ∀ T : ℕ, 0 ≤ (1 - β) ^ T := fun T ↦ pow_nonneg (sub_nonneg.mpr hβ1) T
  have ha_sum : Summable (fun T : ℕ ↦ (1 - β) ^ T) :=
    summable_geometric_of_lt_one (sub_nonneg.mpr hβ1) (by linarith)
  have htsum : ∑' T : ℕ, (1 - β) ^ T = 1 / β := by
    rw [tsum_geometric_of_lt_one (sub_nonneg.mpr hβ1) (by linarith), one_div]; ring_nf
  obtain ⟨hae, hlint, hint, hint_le⟩ := withTop_tail_bound μ (hittingTime φ ε Pseq)
    (fun s ↦ ℱ.le s _ (hE_meas s)) (fun T ↦ (1 - β) ^ T) ha0 ha_sum htail
  rw [htsum] at hlint hint_le; exact ⟨htail, hae, hlint, hint, hint_le⟩

/-- Inhomogeneous sojourn tail bound (`∏_{j < s} (1 - r j)`) for a monotone level sequence. -/
theorem inhomogeneous_sojourn_tail_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (φ : X → ℝ) (ε : ℝ)
    (Pseq : ℕ → Ω → Population X N) (hP : Adapted ℱ Pseq) (k : ℕ)
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun t ↦ levelNat φ ε (Pseq t ω)))
    (r : ℕ → ℝ) (hr : ∀ s : ℕ, 0 ≤ r s ∧ r s ≤ 1)
    (hstep : ∀ (t₀ s : ℕ) (B : Set Ω), MeasurableSet[ℱ (t₀ + s)] B →
      B ⊆ {ω : Ω | levelHittingTime φ ε Pseq k ω = (t₀ : WithTop ℕ) ∧
        levelNat φ ε (Pseq (t₀ + s) ω) = k} →
      μ.real (B ∩ {ω : Ω | levelNat φ ε (Pseq (t₀ + s + 1) ω) ≤ k}) ≤ (1 - r s) * μ.real B) :
    ∀ s : ℕ, μ.real {ω : Ω | (s : ℕ∞) < levelSojourn φ ε Pseq k ω} ≤
      ∏ j ∈ Finset.range s, (1 - r j) := by
  let L : ℕ → Ω → ℕ := fun t ω ↦ levelNat φ ε (Pseq t ω)
  have hL_adapt : Adapted ℱ L := fun t ↦ (measurable_of_countable (levelNat φ ε)).comp (hP t)
  have hstop : IsStoppingTime ℱ (levelHittingTime φ ε Pseq k) := by
    rw [levelHittingTime_def]; exact hL_adapt.isStoppingTime_hittingAfter MeasurableSet.of_discrete
  let M_mono : Set Ω := {ω : Ω | Monotone (fun t ↦ L t ω)}
  let B : ℕ → ℕ → Set Ω := fun s t₀ ↦
    {ω : Ω | levelHittingTime φ ε Pseq k ω = (t₀ : WithTop ℕ) ∧ L (t₀ + s) ω = k}
  have hB_meas : ∀ s t₀ : ℕ, MeasurableSet[ℱ (t₀ + s)] (B s t₀) := fun s t₀ ↦
    (ℱ.mono (Nat.le_add_right t₀ s) _ (hstop.measurableSet_eq t₀)).inter
      (hL_adapt (t₀ + s) (MeasurableSet.of_discrete (s := {k})))
  have hB_disj : ∀ s : ℕ, Pairwise (fun t₁ t₂ ↦ Disjoint (B s t₁) (B s t₂)) := fun s t₁ t₂ hne ↦ by
    dsimp only; rw [Set.disjoint_left]; intro ω h1 h2; apply hne
    exact Nat.cast_injective (R := WithTop ℕ) (h1.1.symm.trans h2.1)
  have hLt₀_ge : ∀ {ω : Ω} {t₀ : ℕ}, Monotone (fun t ↦ L t ω) →
      levelHittingTime φ ε Pseq k ω = (t₀ : WithTop ℕ) → k ≤ L t₀ ω := fun {ω t₀} hω ht₀ ↦ by
    have hle : levelHittingTime φ ε Pseq k ω ≤ WithTop.some t₀ :=
      ht₀ ▸ (WithTop.coe_natCast t₀).le
    rw [levelHittingTime_apply, MeasureTheory.hittingAfter_le_iff] at hle
    obtain ⟨j, ⟨_, hjt⟩, hj⟩ := hle; exact (Set.mem_Ici.mp hj).trans (hω hjt)
  have hA_ae_eq : ∀ s : ℕ,
      {ω : Ω | (s : ℕ∞) < levelSojourn φ ε Pseq k ω} =ᵐ[μ] ⋃ t₀ : ℕ, B s t₀ := fun s ↦ by
    filter_upwards [hmono] with ω hω
    simp only [Set.mem_iUnion, B, Set.mem_ofPred_eq, levelSojourn_apply]
    constructor
    · intro hs
      obtain ⟨t_hit, ht_hit⟩ := Set.encard_pos.mp (lt_of_le_of_lt zero_le hs)
      have hτ_ne : levelHittingTime φ ε Pseq k ω ≠ ⊤ := fun htop ↦ by
        have hk_mem : levelNat φ ε (Pseq t_hit ω) ∈ Set.Ici k := Set.mem_Ici.mpr ht_hit.symm.le
        have hle : levelHittingTime φ ε Pseq k ω ≤ WithTop.some t_hit := by
          rw [levelHittingTime_apply]
          exact MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le t_hit) hk_mem
        rw [htop] at hle
        exact not_lt_of_ge hle (WithTop.coe_lt_top t_hit)
      obtain ⟨t₀, ht₀⟩ := WithTop.ne_top_iff_exists.mp hτ_ne
      have ht₀' : levelHittingTime φ ε Pseq k ω = (t₀ : WithTop ℕ) :=
        ht₀.symm.trans (WithTop.coe_natCast t₀).symm
      refine ⟨t₀, ht₀', ?_⟩
      have hLt₀ := hLt₀_ge hω ht₀'
      by_contra hne_k
      have hgt_k : k + 1 ≤ L (t₀ + s) ω := by
        have := hω (Nat.le_add_right t₀ s); dsimp [L] at *; omega
      have hsub_ico : {t : ℕ | L t ω = k} ⊆ Set.Ico t₀ (t₀ + s) := fun t ht ↦ by
        refine ⟨?_, ?_⟩
        · have hle : levelHittingTime φ ε Pseq k ω ≤ WithTop.some t := by
            rw [levelHittingTime_apply]
            exact MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le t)
              (Set.mem_Ici.mpr (le_of_eq (Set.mem_ofPred_eq.mp ht).symm))
          rw [← ht₀, WithTop.coe_le_coe] at hle; exact hle
        · by_contra! hts; have := hgt_k.trans (hω hts); dsimp [L] at *; omega
      have hcard_le : {t : ℕ | L t ω = k}.encard ≤ (s : ℕ∞) :=
        (Set.encard_le_encard hsub_ico).trans_eq
          (by rw [← Finset.coe_Ico, Set.encard_coe_eq_coe_finsetCard, Nat.card_Ico]; simp)
      exact (not_le_of_gt hs) hcard_le
    · rintro ⟨t₀, ht₀, hLs⟩
      have hLt₀ := hLt₀_ge hω ht₀
      have hsub_icc : (Finset.Icc t₀ (t₀ + s) : Set ℕ) ⊆ {t : ℕ | L t ω = k} := fun t ht ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc] at ht
        exact le_antisymm (hLs ▸ hω ht.2) (hLt₀.trans (hω ht.1))
      have hcard : (s : ℕ∞) < ((Finset.Icc t₀ (t₀ + s)).card : ℕ∞) := by
        rw [Nat.card_Icc]; norm_cast; omega
      exact hcard.trans_le
        ((Set.encard_coe_eq_coe_finsetCard _).symm ▸ Set.encard_le_encard hsub_icc)
  have hmeas_union : ∀ s : ℕ, μ {ω : Ω | (s : ℕ∞) < levelSojourn φ ε Pseq k ω} =
      ∑' t₀ : ℕ, μ (B s t₀) := fun s ↦ by
    rw [measure_congr (hA_ae_eq s),
      measure_iUnion (hB_disj s) (fun t₀ ↦ ℱ.le (t₀ + s) _ (hB_meas s t₀))]
  intro s; induction s with
  | zero => rw [Finset.range_zero, Finset.prod_empty]; exact measureReal_le_one
  | succ s ih =>
    have hstep_enn : ∀ t₀ : ℕ, μ (B (s + 1) t₀) ≤ ENNReal.ofReal (1 - r s) * μ (B s t₀) :=
      fun t₀ ↦ by
      have hsub_mono : B (s + 1) t₀ ∩ M_mono ⊆ B s t₀ ∩ {ω : Ω | L (t₀ + s + 1) ω ≤ k} := by
        rintro ω ⟨⟨ht₀, hL1⟩, hω⟩
        refine ⟨⟨ht₀, ?_⟩, le_of_eq (by simpa [Nat.add_assoc] using hL1)⟩
        exact le_antisymm (hL1 ▸ hω (by omega))
          ((hLt₀_ge hω ht₀).trans (hω (Nat.le_add_right t₀ s)))
      have hsub_u : B (s + 1) t₀ ⊆ (B (s + 1) t₀ ∩ M_mono) ∪ M_monoᶜ := fun ω hω ↦ by
        by_cases hm : ω ∈ M_mono
        · exact Or.inl ⟨hω, hm⟩
        · exact Or.inr hm
      have hcompl : μ M_monoᶜ = 0 := ae_iff.mp hmono
      have hle_inter : μ (B (s + 1) t₀) ≤ μ (B (s + 1) t₀ ∩ M_mono) :=
        (measure_mono hsub_u).trans ((measure_union_le _ _).trans_eq (by rw [hcompl, add_zero]))
      calc μ (B (s + 1) t₀) ≤ μ (B (s + 1) t₀ ∩ M_mono) := hle_inter
        _ ≤ μ (B s t₀ ∩ {ω : Ω | L (t₀ + s + 1) ω ≤ k}) := measure_mono hsub_mono
        _ = ENNReal.ofReal (μ.real (B s t₀ ∩ {ω : Ω | L (t₀ + s + 1) ω ≤ k})) :=
          (MeasureTheory.ofReal_measureReal).symm
        _ ≤ ENNReal.ofReal ((1 - r s) * μ.real (B s t₀)) :=
          ENNReal.ofReal_le_ofReal (hstep t₀ s (B s t₀) (hB_meas s t₀) Set.Subset.rfl)
        _ = ENNReal.ofReal (1 - r s) * μ (B s t₀) := by
          rw [ENNReal.ofReal_mul (sub_nonneg.mpr (hr s).2), MeasureTheory.ofReal_measureReal]
    have hsucc_enn : μ {ω : Ω | ((s + 1 : ℕ) : ℕ∞) < levelSojourn φ ε Pseq k ω} ≤
        ENNReal.ofReal (1 - r s) * μ {ω : Ω | (s : ℕ∞) < levelSojourn φ ε Pseq k ω} := by
      rw [hmeas_union (s + 1), hmeas_union s, ← ENNReal.tsum_mul_left]
      exact tsum_le_tsum hstep_enn
    have hsucc_real : μ.real {ω : Ω | ((s + 1 : ℕ) : ℕ∞) < levelSojourn φ ε Pseq k ω} ≤
        (1 - r s) * μ.real {ω : Ω | (s : ℕ∞) < levelSojourn φ ε Pseq k ω} := by
      simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr (hr s).2)]
        using ENNReal.toReal_mono (by finiteness) hsucc_enn
    rw [Finset.prod_range_succ, mul_comm]
    exact hsucc_real.trans (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hr s).2))

/-- Expectation and integrability bound for level sojourn under a summable inhomogeneous survival
product. -/
theorem inhomogeneous_sojourn_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (φ : X → ℝ) (ε : ℝ)
    (Pseq : ℕ → Ω → Population X N) (hP : Adapted ℱ Pseq) (k : ℕ)
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun t ↦ levelNat φ ε (Pseq t ω)))
    (r : ℕ → ℝ) (hr : ∀ s : ℕ, 0 ≤ r s ∧ r s ≤ 1)
    (hsum : Summable (fun s : ℕ ↦ ∏ j ∈ Finset.range s, (1 - r j)))
    (hstep : ∀ (t₀ s : ℕ) (B : Set Ω), MeasurableSet[ℱ (t₀ + s)] B →
      B ⊆ {ω : Ω | levelHittingTime φ ε Pseq k ω = (t₀ : WithTop ℕ) ∧
        levelNat φ ε (Pseq (t₀ + s) ω) = k} →
      μ.real (B ∩ {ω : Ω | levelNat φ ε (Pseq (t₀ + s + 1) ω) ≤ k}) ≤ (1 - r s) * μ.real B) :
    (∀ s : ℕ, μ.real {ω : Ω | (s : ℕ∞) < levelSojourn φ ε Pseq k ω} ≤
        ∏ j ∈ Finset.range s, (1 - r j)) ∧
      (∀ᵐ ω ∂μ, levelSojourn φ ε Pseq k ω < ⊤) ∧
      Integrable (fun ω ↦ ((levelSojourn φ ε Pseq k ω).toNat : ℝ)) μ ∧
      (∫ ω, ((levelSojourn φ ε Pseq k ω).toNat : ℝ) ∂μ ≤
        ∑' s : ℕ, ∏ j ∈ Finset.range s, (1 - r j)) := by
  have htail := inhomogeneous_sojourn_tail_le μ ℱ φ ε Pseq hP k hmono r hr hstep
  have hN_meas := measurableSet_lt_levelSojourn φ ε Pseq (fun t ↦ (hP t).mono (ℱ.le t) le_rfl) k
  have ha0 : ∀ s : ℕ, 0 ≤ ∏ j ∈ Finset.range s, (1 - r j) :=
    fun s ↦ Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hr j).2
  obtain ⟨hae, _, hint, hint_le⟩ := enat_tail_bound μ (levelSojourn φ ε Pseq k) hN_meas
    (fun s ↦ ∏ j ∈ Finset.range s, (1 - r j)) ha0 hsum htail
  exact ⟨htail, hae, hint, hint_le⟩

/-- Sojourn domination: a uniform lower bound `p_k ∈ (0, 1]` on the
one-step conditional escape probability out of level `k` bounds the expected sojourn at level `k`
by `1 / p_k`. -/
theorem sojourn_domination {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (φ : X → ℝ) (ε : ℝ)
    (Pseq : ℕ → Ω → Population X N) (hP : Adapted ℱ Pseq) (k : ℕ)
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun t ↦ levelNat φ ε (Pseq t ω)))
    {p_k : ℝ} (hp0 : 0 < p_k) (hp1 : p_k ≤ 1)
    (hesc : ∀ t : ℕ, ∀ᵐ ω ∂μ, levelNat φ ε (Pseq t ω) = k →
      p_k ≤ (μ[({ω' : Ω | k + 1 ≤ levelNat φ ε (Pseq (t + 1) ω')}).indicator
        (fun _ ↦ (1 : ℝ)) | ℱ t]) ω) :
    (∀ᵐ ω ∂μ, levelSojourn φ ε Pseq k ω < ⊤) ∧
      Integrable (fun ω ↦ ((levelSojourn φ ε Pseq k ω).toNat : ℝ)) μ ∧
      (∫ ω, ((levelSojourn φ ε Pseq k ω).toNat : ℝ) ∂μ ≤ 1 / p_k) := by
  have hstep : ∀ (t₀ s : ℕ) (B : Set Ω), MeasurableSet[ℱ (t₀ + s)] B →
      B ⊆ {ω : Ω | levelHittingTime φ ε Pseq k ω = (t₀ : WithTop ℕ) ∧
        levelNat φ ε (Pseq (t₀ + s) ω) = k} →
      μ.real (B ∩ {ω : Ω | levelNat φ ε (Pseq (t₀ + s + 1) ω) ≤ k}) ≤
        (1 - p_k) * μ.real B := fun t₀ s B hB hBsub ↦ by
    let t := t₀ + s
    let E : Set Ω := {ω : Ω | k + 1 ≤ levelNat φ ε (Pseq (t + 1) ω)}
    have hE_meas : MeasurableSet E :=
      (measurable_of_countable (levelNat φ ε)).comp ((hP (t + 1)).mono (ℱ.le (t + 1)) le_rfl)
        (MeasurableSet.of_discrete (s := Set.Ici (k + 1)))
    have hBE_eq : μ.real (B ∩ E) = ∫ ω in B, (μ[E.indicator (fun _ ↦ (1 : ℝ)) | ℱ t]) ω ∂μ := by
      rw [setIntegral_condExp (ℱ.le t) ((integrable_const (1 : ℝ)).indicator hE_meas) hB,
        setIntegral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
    have hae_B : ∀ᵐ ω ∂(μ.restrict B), p_k ≤ (μ[E.indicator (fun _ ↦ (1 : ℝ)) | ℱ t]) ω := by
      rw [ae_restrict_iff' (ℱ.le t _ hB)]
      filter_upwards [hesc t] with ω hω hωB; exact hω (hBsub hωB).2
    have hle_BE : p_k * μ.real B ≤ μ.real (B ∩ E) := by
      rw [hBE_eq, show p_k * μ.real B = ∫ _ in B, p_k ∂μ by
        rw [setIntegral_const, smul_eq_mul, mul_comm]]
      exact setIntegral_mono_ae_restrict integrableOn_const integrable_condExp.integrableOn hae_B
    have hcompl_eq : μ.real (B ∩ E) + μ.real (B ∩ Eᶜ) = μ.real B := by
      simpa [Set.sdiff_eq] using measureReal_inter_add_sdiff₀ (s := B) (t := E)
        hE_meas.nullMeasurableSet
    have hEc : {ω : Ω | levelNat φ ε (Pseq (t₀ + s + 1) ω) ≤ k} = Eᶜ := by
      ext ω; simp [E, t]
    rw [hEc]; linarith
  have hsum : Summable (fun s : ℕ ↦ ∏ _j ∈ Finset.range s, (1 - p_k)) := by
    simp_rw [Finset.prod_const, Finset.card_range]
    exact summable_geometric_of_lt_one (sub_nonneg.mpr hp1) (by linarith)
  have htsum : (∑' s : ℕ, ∏ _j ∈ Finset.range s, (1 - p_k)) = 1 / p_k := by
    simp_rw [Finset.prod_const, Finset.card_range,
      tsum_geometric_of_lt_one (sub_nonneg.mpr hp1) (by linarith), one_div]; ring_nf
  obtain ⟨_, hae, hint, hint_le⟩ := inhomogeneous_sojourn_le μ ℱ φ ε Pseq hP k hmono
    (fun _ ↦ p_k) (fun _ ↦ ⟨hp0.le, hp1⟩) hsum hstep
  rw [htsum] at hint_le; exact ⟨hae, hint, hint_le⟩

/-- Hitting-time difference form of `sojourn_domination`. -/
theorem sojourn_domination_hittingTime {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (φ : X → ℝ) (ε : ℝ)
    (Pseq : ℕ → Ω → Population X N) (hP : Adapted ℱ Pseq) (k : ℕ)
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun t ↦ levelNat φ ε (Pseq t ω)))
    (hfin_k : ∀ᵐ ω ∂μ, levelHittingTime φ ε Pseq k ω < ⊤)
    {p_k : ℝ} (hp0 : 0 < p_k) (hp1 : p_k ≤ 1)
    (hesc : ∀ t : ℕ, ∀ᵐ ω ∂μ, levelNat φ ε (Pseq t ω) = k →
      p_k ≤ (μ[({ω' : Ω | k + 1 ≤ levelNat φ ε (Pseq (t + 1) ω')}).indicator
        (fun _ ↦ (1 : ℝ)) | ℱ t]) ω) :
    (∀ᵐ ω ∂μ, levelHittingTime φ ε Pseq (k + 1) ω < ⊤) ∧
      Integrable (fun ω ↦ (ENat.toNat (levelHittingTime φ ε Pseq (k + 1) ω) : ℝ) -
        (ENat.toNat (levelHittingTime φ ε Pseq k ω) : ℝ)) μ ∧
      (∫ ω, ((ENat.toNat (levelHittingTime φ ε Pseq (k + 1) ω) : ℝ) -
        (ENat.toNat (levelHittingTime φ ε Pseq k ω) : ℝ)) ∂μ ≤ 1 / p_k) := by
  obtain ⟨hae_soj, hint_soj, hint_le⟩ := sojourn_domination μ ℱ φ ε Pseq hP k hmono hp0 hp1 hesc
  have hae_fin : ∀ᵐ ω ∂μ, levelHittingTime φ ε Pseq (k + 1) ω < ⊤ := by
    filter_upwards [hmono, hfin_k, hae_soj] with ω hω hτk hsoj
    by_contra htop
    have hτ_eq : levelHittingTime φ ε Pseq (k + 1) ω = ⊤ := top_unique (not_lt.mp htop)
    obtain ⟨t₀, ht₀⟩ := WithTop.ne_top_iff_exists.mp hτk.ne
    have hLt₀ : k ≤ levelNat φ ε (Pseq t₀ ω) := by
      have hle : levelHittingTime φ ε Pseq k ω ≤ WithTop.some t₀ := le_of_eq ht₀.symm
      rw [levelHittingTime_apply, MeasureTheory.hittingAfter_le_iff] at hle
      obtain ⟨j, ⟨_, hjt⟩, hj⟩ := hle; exact (Set.mem_Ici.mp hj).trans (hω hjt)
    have hlt_all : ∀ t : ℕ, levelNat φ ε (Pseq t ω) < k + 1 := fun t ↦ by
      simpa using MeasureTheory.hittingAfter_eq_top_iff.mp hτ_eq t (Nat.zero_le t)
    have hsub : Set.Ici t₀ ⊆ {t : ℕ | levelNat φ ε (Pseq t ω) = k} := fun t ht ↦
      le_antisymm (Nat.lt_succ_iff.mp (hlt_all t)) (hLt₀.trans (hω ht))
    exact hsoj.ne (by rw [levelSojourn_apply, ((Set.Ici_infinite t₀).mono hsub).encard_eq])
  have hae_diff : (fun ω ↦ ((levelSojourn φ ε Pseq k ω).toNat : ℝ)) =ᵐ[μ]
      fun ω ↦ (ENat.toNat (levelHittingTime φ ε Pseq (k + 1) ω) : ℝ) -
        (ENat.toNat (levelHittingTime φ ε Pseq k ω) : ℝ) := by
    filter_upwards [hmono, hae_fin] with ω hω hfin1
    exact levelSojourn_toNat_eq_hittingTime_sub φ ε Pseq k ω hω hfin1
  refine ⟨hae_fin, hint_soj.congr hae_diff, ?_⟩
  rw [← integral_congr_ae hae_diff]; exact hint_le

/-- General layered hitting-time bound on `ℕ → Population X N` combining sojourn decomposition
with per-level `sojourn_domination`. -/
theorem layered_hittingTime_bound (μ : Measure (ℕ → Population X N)) [IsProbabilityMeasure μ]
    (φ : X → ℝ) (ε : ℝ) (P₀ : Population X N) (p : Fin (numLevels φ) → ℝ)
    (hae_init : ∀ᵐ ω ∂μ, ω 0 = P₀)
    (hae_mono : ∀ᵐ ω ∂μ, Monotone (fun t ↦ levelNat φ ε (ω t)))
    (hae_fin : ∀ᵐ ω ∂μ, hittingTime φ ε (fun t (ω' : ℕ → Population X N) ↦ ω' t) ω < ⊤)
    (hp0 : ∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε), 0 < p k)
    (hp1 : ∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε), p k ≤ 1)
    (hesc : ∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε), ∀ t : ℕ, ∀ᵐ ω ∂μ,
      levelNat φ ε (ω t) = k.1 →
      p k ≤ (μ[({ω' : ℕ → Population X N | k.1 + 1 ≤ levelNat φ ε (ω' (t + 1))}).indicator
        (fun _ ↦ (1 : ℝ)) | Filtration.piLE t]) ω) :
    ∫ ω, (ENat.toNat (hittingTime φ ε (fun t (ω' : ℕ → Population X N) ↦ ω' t) ω) : ℝ) ∂μ ≤
      ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε), 1 / p k := by
  let Pseq : ℕ → (ℕ → Population X N) → Population X N := fun t ω' ↦ ω' t
  have hae_sum : (fun ω ↦ (ENat.toNat (hittingTime φ ε Pseq ω) : ℝ)) =ᵐ[μ]
      fun ω ↦ ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        ((levelSojourn φ ε Pseq k.1 ω).toNat : ℝ) := by
    filter_upwards [hae_init, hae_mono, hae_fin] with ω h0 hm hf
    have heq := hittingTime_eq_sum_levelSojourn (Ω := ℕ → Population X N) φ ε Pseq ω hm hf
    rw [show Pseq 0 ω = P₀ from h0] at heq; rw [heq]; symm
    rw [sum_Ico_fin_eq_sum_Ico_nat (level φ ε P₀) (targetLevel φ ε)]
    exact Finset.sum_congr rfl fun k hk ↦ by
      simp [Fin.ofNat, Nat.mod_eq_of_lt ((Finset.mem_Ico.mp hk).2.trans (targetLevel φ ε).isLt)]
  have hper_level : ∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
      Integrable (fun ω ↦ ((levelSojourn φ ε Pseq k.1 ω).toNat : ℝ)) μ ∧
      (∫ ω, ((levelSojourn φ ε Pseq k.1 ω).toNat : ℝ) ∂μ ≤ 1 / p k) := fun k hk ↦ by
    obtain ⟨_, hint_k, hle_k⟩ := sojourn_domination (Ω := ℕ → Population X N)
      μ Filtration.piLE φ ε Pseq Filtration.adapted_piLE k.1 hae_mono (hp0 k hk) (hp1 k hk)
      (hesc k hk)
    exact ⟨hint_k, hle_k⟩
  have hint_sum : ∀ s : Finset (Fin (numLevels φ)),
      (∀ k ∈ s, Integrable (fun ω ↦ ((levelSojourn φ ε Pseq k.1 ω).toNat : ℝ)) μ) →
      Integrable (fun ω ↦ ∑ k ∈ s, ((levelSojourn φ ε Pseq k.1 ω).toNat : ℝ)) μ ∧
        ∫ ω, (∑ k ∈ s, ((levelSojourn φ ε Pseq k.1 ω).toNat : ℝ)) ∂μ =
          ∑ k ∈ s, ∫ ω, ((levelSojourn φ ε Pseq k.1 ω).toNat : ℝ) ∂μ := by
    intro s; induction s using Finset.cons_induction with
    | empty => intro _; simp
    | cons a s _ ih =>
      intro hs
      obtain ⟨hint_s, heq_s⟩ := ih fun k hk ↦ hs k (Finset.mem_cons_of_mem hk)
      have ha := hs a (Finset.mem_cons_self a s)
      simp_rw [Finset.sum_cons]
      exact ⟨ha.add hint_s, by rw [integral_add ha hint_s, heq_s]⟩
  rw [integral_congr_ae hae_sum,
    (hint_sum (Finset.Ico (level φ ε P₀) (targetLevel φ ε)) fun k hk ↦ (hper_level k hk).1).2]
  exact Finset.sum_le_sum fun k hk ↦ (hper_level k hk).2

end FilteredTailAndSojourn

section PathLawTransitions
variable {X : Type*} [Fintype X] {N M : ℕ}

/-- Exact one-step joint event probability for `adaptivePathLaw`. -/
theorem adaptivePathLaw_inter_succ (ν₀ : Measure (Population X N)) [SFinite ν₀]
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X))
    (sel : Population X N → (Fin M → X) → Population X N)
    (t : ℕ) {B : Set (ℕ → Population X N)} (hB : MeasurableSet[Filtration.piLE t] B)
    (C : Set (Population X N)) :
    adaptivePathLaw ν₀ F M sel (B ∩ (fun ω : ℕ → Population X N ↦ ω (t + 1)) ⁻¹' C) =
      ∫⁻ ω in B, (stepPMF M sel (F t (fun i ↦ ω i.1)) (ω t)).toMeasure C
        ∂adaptivePathLaw ν₀ F M sel := by
  rw [Filtration.piLE_eq_comap_frestrictLe] at hB; obtain ⟨A, hA, rfl⟩ := hB
  have hC : MeasurableSet C := MeasurableSet.of_discrete
  have hpre : Measurable (Preorder.frestrictLe (π := fun _ : ℕ ↦ Population X N) t) :=
    Preorder.measurable_frestrictLe t
  have hpair : Measurable (fun ω : ℕ → Population X N ↦
      (Preorder.frestrictLe t ω, ω (t + 1))) := hpre.prodMk (measurable_pi_apply (t + 1))
  have hfib : Preorder.frestrictLe t ⁻¹' A ∩ (fun ω : ℕ → Population X N ↦ ω (t + 1)) ⁻¹' C =
      (fun ω : ℕ → Population X N ↦ (Preorder.frestrictLe t ω, ω (t + 1))) ⁻¹' (A ×ˢ C) := rfl
  rw [hfib, ← Measure.map_apply hpair (hA.prod hC), adaptivePathLaw_def,
    ← ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite,
    Measure.compProd_apply_prod hA hC, setLIntegral_map hA (Kernel.measurable_coe _ hC) hpre]
  refine setLIntegral_congr_fun (hA.preimage hpre) fun ω _ ↦ ?_
  rw [adaptiveStepKernel_apply]; rfl

theorem adaptivePathLaw_inter_succ_le_real (ν₀ : Measure (Population X N)) [IsFiniteMeasure ν₀]
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X))
    (sel : Population X N → (Fin M → X) → Population X N)
    (t : ℕ) {B : Set (ℕ → Population X N)} (hB : MeasurableSet[Filtration.piLE t] B)
    (C : Set (Population X N)) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ ω ∈ B, (stepPMF M sel (F t (fun i ↦ ω i.1)) (ω t)).toMeasure C ≤ ENNReal.ofReal c) :
    (adaptivePathLaw ν₀ F M sel).real (B ∩ (fun ω : ℕ → Population X N ↦ ω (t + 1)) ⁻¹' C) ≤
      c * (adaptivePathLaw ν₀ F M sel).real B := by
  have hle : adaptivePathLaw ν₀ F M sel (B ∩ (fun ω : ℕ → Population X N ↦ ω (t + 1)) ⁻¹' C) ≤
      ENNReal.ofReal c * adaptivePathLaw ν₀ F M sel B := by
    rw [adaptivePathLaw_inter_succ ν₀ F sel t hB C]
    exact (setLIntegral_mono' (Filtration.piLE.le t _ hB) hc).trans_eq
      (setLIntegral_const B (ENNReal.ofReal c))
  simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0] using
    ENNReal.toReal_mono (by finiteness) hle

theorem adaptivePathLaw_inter_succ_ge_real (ν₀ : Measure (Population X N)) [IsFiniteMeasure ν₀]
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X))
    (sel : Population X N → (Fin M → X) → Population X N)
    (t : ℕ) {B : Set (ℕ → Population X N)} (hB : MeasurableSet[Filtration.piLE t] B)
    (C : Set (Population X N)) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ ω ∈ B, ENNReal.ofReal c ≤ (stepPMF M sel (F t (fun i ↦ ω i.1)) (ω t)).toMeasure C) :
    c * (adaptivePathLaw ν₀ F M sel).real B ≤
      (adaptivePathLaw ν₀ F M sel).real (B ∩ (fun ω : ℕ → Population X N ↦ ω (t + 1)) ⁻¹' C) := by
  have hle : ENNReal.ofReal c * adaptivePathLaw ν₀ F M sel B ≤
      adaptivePathLaw ν₀ F M sel (B ∩ (fun ω : ℕ → Population X N ↦ ω (t + 1)) ⁻¹' C) := by
    rw [adaptivePathLaw_inter_succ ν₀ F sel t hB C]
    exact (setLIntegral_const B (ENNReal.ofReal c)).symm.trans_le
      (setLIntegral_mono' (Filtration.piLE.le t _ hB) hc)
  simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0] using
    ENNReal.toReal_mono (by finiteness) hle

/-- Exact one-step conditional probability under `adaptivePathLaw`. -/
theorem adaptivePathLaw_condExp_succ (ν₀ : Measure (Population X N)) [IsFiniteMeasure ν₀]
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X))
    (sel : Population X N → (Fin M → X) → Population X N) (t : ℕ) (C : Set (Population X N)) :
    (adaptivePathLaw ν₀ F M sel)[((fun ω : ℕ → Population X N ↦ ω (t + 1)) ⁻¹' C).indicator
        (fun _ ↦ (1 : ℝ)) | Filtration.piLE t] =ᵐ[adaptivePathLaw ν₀ F M sel]
      fun ω ↦ (stepPMF M sel (F t (fun i ↦ ω i.1)) (ω t)).toMeasure.real C := by
  let μ := adaptivePathLaw ν₀ F M sel
  let g : (ℕ → Population X N) → ℝ :=
    fun ω ↦ (stepPMF M sel (F t (fun i ↦ ω i.1)) (ω t)).toMeasure.real C
  have hC : MeasurableSet C := MeasurableSet.of_discrete
  have hg_eq : g = (fun u ↦ (adaptiveStepKernel F M sel t u).real C) ∘ Preorder.frestrictLe t := by
    ext ω; simp [g, adaptiveStepKernel_apply]
  have hg_meas : StronglyMeasurable[Filtration.piLE t] g := by
    rw [hg_eq]
    refine ((Kernel.measurable_coe _ hC).ennreal_toReal.comp ?_).stronglyMeasurable
    rw [Filtration.piLE_eq_comap_frestrictLe]; exact comap_measurable _
  have hint_ind : Integrable
      (((fun ω : ℕ → Population X N ↦ ω (t + 1)) ⁻¹' C).indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator ((measurable_pi_apply (t + 1)) hC)
  have hg_int : Integrable g μ :=
    ⟨(hg_meas.mono (Filtration.piLE.le t)).aestronglyMeasurable, .of_bounded (C := 1)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (Filtration.piLE.le t) hint_ind
    (fun _ _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hg_meas.aestronglyMeasurable).symm
  have hset_g : ∫ ω in s, g ω ∂μ = (∫⁻ ω in s, ENNReal.ofReal (g ω) ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (hg_meas.mono (Filtration.piLE.le t)).aestronglyMeasurable.restrict]
  have hofReal_g : ∀ ω, ENNReal.ofReal (g ω) =
      (stepPMF M sel (F t (fun i ↦ ω i.1)) (ω t)).toMeasure C := fun ω ↦ by
    rw [show g ω = ((stepPMF M sel (F t (fun i ↦ ω i.1)) (ω t)).toMeasure C).toReal from rfl,
      ENNReal.ofReal_toReal (measure_ne_top ((stepPMF M sel (F t (fun i ↦ ω i.1)) (ω t)).toMeasure)
        C)]
  simp_rw [hofReal_g] at hset_g
  rw [hset_g, ← adaptivePathLaw_inter_succ ν₀ F sel t hs C,
    setIntegral_indicator ((measurable_pi_apply (t + 1)) hC),
    setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
  rfl

theorem adaptivePathLaw_condExp_succ_ge (ν₀ : Measure (Population X N)) [IsFiniteMeasure ν₀]
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X))
    (sel : Population X N → (Fin M → X) → Population X N)
    (t : ℕ) (S : Set (ℕ → Population X N)) (C : Set (Population X N)) {c : ℝ}
    (hc : ∀ ω ∈ S, ENNReal.ofReal c ≤ (stepPMF M sel (F t (fun i ↦ ω i.1)) (ω t)).toMeasure C) :
    ∀ᵐ ω ∂(adaptivePathLaw ν₀ F M sel), ω ∈ S →
      c ≤ ((adaptivePathLaw ν₀ F M sel)[((fun ω' : ℕ → Population X N ↦ ω' (t + 1)) ⁻¹' C).indicator
        (fun _ ↦ (1 : ℝ)) | Filtration.piLE t]) ω := by
  filter_upwards [adaptivePathLaw_condExp_succ ν₀ F sel t C] with ω hω hωS; rw [hω]
  exact (ENNReal.ofReal_le_iff_le_toReal
    (measure_ne_top ((stepPMF M sel (F t (fun i ↦ ω i.1)) (ω t)).toMeasure) C)).mp (hc ω hωS)

theorem staticChainLaw_inter_succ_le_real (ν₀ : Measure (Population X N)) [IsFiniteMeasure ν₀]
    (G : Population X N → PMF X) (sel : Population X N → (Fin M → X) → Population X N)
    (t : ℕ) {B : Set (ℕ → Population X N)} (hB : MeasurableSet[Filtration.piLE t] B)
    (C : Set (Population X N)) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ ω ∈ B, (stepPMF M sel G (ω t)).toMeasure C ≤ ENNReal.ofReal c) :
    (staticChainLaw ν₀ G M sel).real (B ∩ (fun ω : ℕ → Population X N ↦ ω (t + 1)) ⁻¹' C) ≤
      c * (staticChainLaw ν₀ G M sel).real B := by
  have hle : staticChainLaw ν₀ G M sel (B ∩ (fun ω : ℕ → Population X N ↦ ω (t + 1)) ⁻¹' C) ≤
      ENNReal.ofReal c * staticChainLaw ν₀ G M sel B := by
    rw [staticChainLaw_def, Measure.markovChainLaw_inter_preimage_eval_succ ν₀
      (stepKernel G M sel) t hB MeasurableSet.of_discrete]
    calc ∫⁻ ω in B, stepKernel G M sel (ω t) C ∂staticChainLaw ν₀ G M sel
        ≤ ∫⁻ _ in B, ENNReal.ofReal c ∂staticChainLaw ν₀ G M sel :=
          setLIntegral_mono' (Filtration.piLE.le t _ hB) fun ω hω ↦
            (stepKernel_apply G M sel (ω t)).symm ▸ hc ω hω
      _ = ENNReal.ofReal c * staticChainLaw ν₀ G M sel B := setLIntegral_const B (ENNReal.ofReal c)
  simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0] using
    ENNReal.toReal_mono (by finiteness) hle

theorem staticChainLaw_condExp_succ_ge (ν₀ : Measure (Population X N)) [IsFiniteMeasure ν₀]
    (G : Population X N → PMF X) (sel : Population X N → (Fin M → X) → Population X N)
    (t : ℕ) (S : Set (ℕ → Population X N)) (C : Set (Population X N)) {c : ℝ}
    (hc : ∀ ω ∈ S, ENNReal.ofReal c ≤ (stepPMF M sel G (ω t)).toMeasure C) :
    ∀ᵐ ω ∂(staticChainLaw ν₀ G M sel), ω ∈ S →
      c ≤ ((staticChainLaw ν₀ G M sel)[((fun ω' : ℕ → Population X N ↦ ω' (t + 1)) ⁻¹' C).indicator
        (fun _ ↦ (1 : ℝ)) | Filtration.piLE t]) ω := by
  filter_upwards [(isMarkovChain_staticChain ν₀ G M sel).condExp_indicator_add t 1
    (MeasurableSet.of_discrete (s := C))] with ω hω hωS
  have hval : ((stepKernel G M sel ^ 1) (ω t)).real C =
      (stepPMF M sel G (ω t)).toMeasure.real C := by
    rw [pow_one, stepKernel_apply]
  rw [hω, hval]
  exact (ENNReal.ofReal_le_iff_le_toReal
    (measure_ne_top ((stepPMF M sel G (ω t)).toMeasure) C)).mp (hc ω hωS)

end PathLawTransitions

end FilteredEngine

/-! ### 3. Baseline convergence and layered hitting-time theorems -/

section BaselineTheorems
variable {X : Type*} {N M : ℕ}

private lemma batchEscapeProb_pos_of_witness [Finite X] [Nonempty X] {α : ℝ} (hM : 1 ≤ M)
    (ν₀ : Measure (Population X N)) [IsProbabilityMeasure ν₀]
    (p_wit : Population X N → PMF X) (hp : ∀ P, HasUniformFloor α (p_wit P)) :
    0 < batchEscapeProb α M ∧ batchEscapeProb α M ≤ 1 := by
  let _ := Fintype.ofFinite X
  have hne : Nonempty (Population X N) := by
    by_contra h; rw [not_nonempty_iff] at h
    have h1 : ν₀ Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1; exact zero_ne_one h1
  obtain ⟨P⟩ := hne
  have hα1 : α ≤ 1 := (hp P).le_inv_card.trans
    (inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos (α := X)))
  exact ⟨batchEscapeProb_pos (hp P).pos hα1 hM, batchEscapeProb_le_one hα1 M⟩

variable [Fintype X]

lemma adaptivePathLaw_pool_dependent_eq (ν₀ : Measure (Population X N))
    (Gseq : ℕ → Population X N → PMF X) (sel : Population X N → (Fin M → X) → Population X N) :
    adaptivePathLaw ν₀ (fun t _ ↦ Gseq t) M sel =
      adaptivePathLaw ν₀ (fun t hist _ ↦ Gseq t (hist (Fin.last t))) M sel := (rfl)

variable [Nonempty X] [DecidableEq X] [NeZero N]

/-- Theorem (`\label{thm:base-conv}`, adaptive history-dependent form): under elitism and uniform
positivity `α` with `1 ≤ M`, the hitting time `τ_ε` satisfies a geometric tail with rate
`β = 1 - (1 - α)^M > 0`, is almost surely finite, and has expectation at most `1 / β`. -/
theorem base_conv_adaptive (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε) (hM : 1 ≤ M)
    (ν₀ : Measure (Population X N)) [IsProbabilityMeasure ν₀]
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X))
    (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsTopN φ P c (sel P c)) (hpos : ∀ t hist P, HasUniformFloor α (F t hist P)) :
    let β : ℝ := batchEscapeProb α M
    0 < β ∧ β ≤ 1 ∧
      (∀ T : ℕ, (adaptivePathLaw ν₀ F M sel).real
        {ω : ℕ → Population X N | (T : WithTop ℕ) < hittingTime φ ε (fun t ω ↦ ω t) ω} ≤
        (1 - β) ^ T) ∧
      (∀ᵐ ω ∂(adaptivePathLaw ν₀ F M sel), hittingTime φ ε (fun t ω ↦ ω t) ω < ⊤) ∧
      Integrable (fun ω ↦ (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ))
        (adaptivePathLaw ν₀ F M sel) ∧
      (∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ)
        ∂(adaptivePathLaw ν₀ F M sel) ≤ 1 / β) := by
  let β : ℝ := batchEscapeProb α M
  obtain ⟨hβ0, hβ1⟩ := batchEscapeProb_pos_of_witness (M := M) hM ν₀
    (fun P ↦ F 0 (fun _ ↦ P) P) (fun P ↦ hpos 0 (fun _ ↦ P) P)
  have hstep : ∀ (t : ℕ) (B : Set (ℕ → Population X N)), MeasurableSet[Filtration.piLE t] B →
      B ⊆ {ω : ℕ → Population X N | ω t ∈ OmegaTrans φ ε N} →
      (adaptivePathLaw ν₀ F M sel).real
        (B ∩ {ω : ℕ → Population X N | ω (t + 1) ∈ OmegaTrans φ ε N}) ≤
        (1 - β) * (adaptivePathLaw ν₀ F M sel).real B := fun t B hB _ ↦
    adaptivePathLaw_inter_succ_le_real ν₀ F sel t hB (OmegaTrans φ ε N)
      (sub_nonneg.mpr hβ1) fun ω _ ↦ by
      rw [show 1 - β = (1 - α) ^ M by simp [β, batchEscapeProb_def]]
      exact stepPMF_toMeasure_omegaTrans_le φ hε M sel (ω t) (hsel (ω t))
        (hpos t (fun i ↦ ω i.1) (ω t))
  obtain ⟨htail, hae, _, hint, hint_le⟩ := geometric_tail_hittingTime
    (adaptivePathLaw ν₀ F M sel) Filtration.piLE φ ε (fun t ω ↦ ω t)
    Filtration.adapted_piLE hβ0 hβ1 hstep
  exact ⟨hβ0, hβ1, htail, hae, hint, hint_le⟩

/-- Theorem (`\label{thm:base-conv}`, static-kernel Markov-chain form). -/
theorem base_conv_static (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε) (hM : 1 ≤ M)
    (ν₀ : Measure (Population X N)) [IsProbabilityMeasure ν₀]
    (G : Population X N → PMF X) (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsTopN φ P c (sel P c)) (hpos : ∀ P, HasUniformFloor α (G P)) :
    let β : ℝ := batchEscapeProb α M
    0 < β ∧ β ≤ 1 ∧
      (∀ T : ℕ, (staticChainLaw ν₀ G M sel).real
        {ω : ℕ → Population X N | (T : WithTop ℕ) < hittingTime φ ε (fun t ω ↦ ω t) ω} ≤
        (1 - β) ^ T) ∧
      (∀ᵐ ω ∂(staticChainLaw ν₀ G M sel), hittingTime φ ε (fun t ω ↦ ω t) ω < ⊤) ∧
      Integrable (fun ω ↦ (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ))
        (staticChainLaw ν₀ G M sel) ∧
      (∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ)
        ∂(staticChainLaw ν₀ G M sel) ≤ 1 / β) := by
  let β : ℝ := batchEscapeProb α M
  obtain ⟨hβ0, hβ1⟩ := batchEscapeProb_pos_of_witness (M := M) hM ν₀ G hpos
  have hstep : ∀ (t : ℕ) (B : Set (ℕ → Population X N)), MeasurableSet[Filtration.piLE t] B →
      B ⊆ {ω : ℕ → Population X N | ω t ∈ OmegaTrans φ ε N} →
      (staticChainLaw ν₀ G M sel).real
        (B ∩ {ω : ℕ → Population X N | ω (t + 1) ∈ OmegaTrans φ ε N}) ≤
        (1 - β) * (staticChainLaw ν₀ G M sel).real B := fun t B hB _ ↦
    staticChainLaw_inter_succ_le_real ν₀ G sel t hB (OmegaTrans φ ε N)
      (sub_nonneg.mpr hβ1) fun ω _ ↦ by
      rw [show 1 - β = (1 - α) ^ M by simp [β, batchEscapeProb_def]]
      exact stepPMF_toMeasure_omegaTrans_le φ hε M sel (ω t) (hsel (ω t)) (hpos (ω t))
  obtain ⟨htail, hae, _, hint, hint_le⟩ := geometric_tail_hittingTime
    (staticChainLaw ν₀ G M sel) Filtration.piLE φ ε (fun t ω ↦ ω t)
    Filtration.adapted_piLE hβ0 hβ1 hstep
  exact ⟨hβ0, hβ1, htail, hae, hint, hint_le⟩

/-- Theorem (`\label{thm:base-htb}`, pool-dependent time-varying kernel form): under elitism and
uniform positivity, the expected hitting time starting from `P₀` is bounded by
`∑_{k = ℓ(P₀)}^{K(ε)-1} 1 / (1 - (1 - q_k)^M)`. -/
theorem base_htb_pool_dependent (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε) (hM : 1 ≤ M)
    (P₀ : Population X N) (Gseq : ℕ → Population X N → PMF X)
    (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsTopN φ P c (sel P c)) (hpos : ∀ t P, HasUniformFloor α (Gseq t P)) :
    let μ := adaptivePathLaw (Measure.dirac P₀) (fun t _ ↦ Gseq t) M sel
    ∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ) ∂μ ≤
      ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        1 / batchEscapeProb (singleEscapeProb φ ε Gseq k) M := by
  let F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X) := fun t _ ↦ Gseq t
  have hae_init : ∀ᵐ ω ∂(adaptivePathLaw (Measure.dirac P₀) F M sel), ω 0 = P₀ := by
    rw [ae_iff, show (adaptivePathLaw (Measure.dirac P₀) F M sel)
        {ω : ℕ → Population X N | ¬ ω 0 = P₀} =
        ((adaptivePathLaw (Measure.dirac P₀) F M sel).map (fun ω ↦ ω 0)) {P₀}ᶜ by
      rw [Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete]; rfl,
      adaptivePathLaw_map_eval_zero, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp
  have hae_mono : ∀ᵐ ω ∂(adaptivePathLaw (Measure.dirac P₀) F M sel),
      Monotone (fun t ↦ levelNat φ ε (ω t)) :=
    (monotone_level_and_absorbing_adaptivePathLaw φ ε (Measure.dirac P₀) F sel hsel).mono
      fun _ h ↦ h.1
  obtain ⟨_, _, _, hae_fin, _, _⟩ :=
    base_conv_adaptive φ hε hM (Measure.dirac P₀) F sel hsel (fun t _ P ↦ hpos t P)
  refine layered_hittingTime_bound (adaptivePathLaw (Measure.dirac P₀) F M sel) φ ε P₀
    (fun k ↦ batchEscapeProb (singleEscapeProb φ ε Gseq k) M) hae_init hae_mono hae_fin
    (fun k hk ↦ ?_) (fun k _ ↦ batchEscapeProb_le_one (singleEscapeProb_le_one φ ε Gseq k) M)
    (fun k hk t ↦ ?_)
  · rw [Finset.mem_Ico] at hk
    exact batchEscapeProb_pos (singleEscapeProb_pos φ hε Gseq hpos hk.2
      (exists_population_at_level_of_le φ ε hk.1 hk.2.le)) (singleEscapeProb_le_one φ ε Gseq k) hM
  · rw [Finset.mem_Ico] at hk
    refine (adaptivePathLaw_condExp_succ_ge (Measure.dirac P₀) F sel t
      {ω | levelNat φ ε (ω t) = k.1} {P' : Population X N | k.1 + 1 ≤ levelNat φ ε P'}
      fun ω hω ↦ ?_).mono fun _ h hω' ↦ h hω'
    have hp_le := batchEscapeProb_mono (singleEscapeProb_le_pmfSetProb φ ε Gseq k t (Fin.ext hω))
      (pmfSetProb_le_one _ _) M
    exact (ENNReal.ofReal_le_ofReal hp_le).trans
      (stepPMF_toMeasure_level_ge_succ φ ε M sel (ω t) (hsel (ω t)) (Gseq t (ω t)) hk.2)

/-- Theorem (`\label{thm:base-htb}`, static-kernel form): expected hitting-time bound for
`staticChainLaw (Measure.dirac P₀) G M sel`. -/
theorem base_htb_static (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε) (hM : 1 ≤ M)
    (P₀ : Population X N) (G : Population X N → PMF X)
    (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsTopN φ P c (sel P c)) (hpos : ∀ P, HasUniformFloor α (G P)) :
    let μ := staticChainLaw (Measure.dirac P₀) G M sel
    ∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ) ∂μ ≤
      ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        1 / batchEscapeProb (staticSingleEscapeProb φ ε G k) M := by
  have hae_init : ∀ᵐ ω ∂(staticChainLaw (Measure.dirac P₀) G M sel), ω 0 = P₀ := by
    rw [ae_iff, show (staticChainLaw (Measure.dirac P₀) G M sel)
        {ω : ℕ → Population X N | ¬ ω 0 = P₀} =
        ((staticChainLaw (Measure.dirac P₀) G M sel).map (fun ω ↦ ω 0)) {P₀}ᶜ by
      rw [Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete]; rfl,
      staticChainLaw_def, TauCeti.Probability.markovChainLaw_map_eval_zero,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp
  have hae_step : ∀ t : ℕ, ∀ᵐ ω ∂(staticChainLaw (Measure.dirac P₀) G M sel),
      eliteFitness φ (ω t) ≤ eliteFitness φ (ω (t + 1)) := fun t ↦ by
    let bad : Set (Population X N × Population X N) :=
      {p | ¬ eliteFitness φ p.1 ≤ eliteFitness φ p.2}
    have hpair : Measurable (fun ω : ℕ → Population X N ↦ (ω t, ω (t + 1))) :=
      (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))
    rw [ae_iff]
    change (staticChainLaw (Measure.dirac P₀) G M sel)
      ((fun ω ↦ (ω t, ω (t + 1))) ⁻¹' bad) = 0
    rw [← Measure.map_apply hpair MeasurableSet.of_discrete, staticChainLaw_def,
      TauCeti.Probability.markovChainLaw_map_pair_succ (Measure.dirac P₀) (stepKernel G M sel) t,
      Measure.compProd_apply MeasurableSet.of_discrete]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun P ↦ ?_)
    change (stepKernel G M sel P) (Prod.mk P ⁻¹' bad) = 0
    rw [stepKernel_apply, PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete]
    refine Set.disjoint_left.mpr fun P' hmem hnot ↦ ?_
    rw [stepPMF_def, PMF.mem_support_map_iff] at hmem
    obtain ⟨c, -, rfl⟩ := hmem
    exact hnot (eliteFitness_le_of_isTopN (hsel P c))
  have hae_mono : ∀ᵐ ω ∂(staticChainLaw (Measure.dirac P₀) G M sel),
      Monotone (fun t ↦ levelNat φ ε (ω t)) :=
    (monotone_level_and_absorbing (Ω := ℕ → Population X N) φ ε (fun t ω ↦ ω t) hae_step).mono
      fun _ h ↦ h.1
  obtain ⟨_, _, _, hae_fin, _, _⟩ :=
    base_conv_static φ hε hM (Measure.dirac P₀) G sel hsel hpos
  refine layered_hittingTime_bound (staticChainLaw (Measure.dirac P₀) G M sel) φ ε P₀
    (fun k ↦ batchEscapeProb (staticSingleEscapeProb φ ε G k) M) hae_init hae_mono hae_fin
    (fun k hk ↦ ?_) (fun k _ ↦ batchEscapeProb_le_one (staticSingleEscapeProb_le_one φ ε G k) M)
    (fun k hk t ↦ ?_)
  · rw [Finset.mem_Ico] at hk
    exact batchEscapeProb_pos (staticSingleEscapeProb_pos φ hε G hpos hk.2
      (exists_population_at_level_of_le φ ε hk.1 hk.2.le))
      (staticSingleEscapeProb_le_one φ ε G k) hM
  · rw [Finset.mem_Ico] at hk
    refine (staticChainLaw_condExp_succ_ge (Measure.dirac P₀) G sel t
      {ω | levelNat φ ε (ω t) = k.1} {P' : Population X N | k.1 + 1 ≤ levelNat φ ε P'}
      fun ω hω ↦ ?_).mono fun _ h hω' ↦ h hω'
    have hp_le := batchEscapeProb_mono (staticSingleEscapeProb_le_pmfSetProb φ ε G k (Fin.ext hω))
      (pmfSetProb_le_one _ _) M
    exact (ENNReal.ofReal_le_ofReal hp_le).trans
      (stepPMF_toMeasure_level_ge_succ φ ε M sel (ω t) (hsel (ω t)) (G (ω t)) hk.2)

/-- Single-proposal specialization `M = 1` of `base_htb_static` (`\ref{rem:fitness-level}`),
reducing the layered upper bound verbatim to `landscapeDifficulty`. -/
theorem base_htb_static_one (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε)
    (P₀ : Population X N) (G : Population X N → PMF X)
    (sel : Population X N → (Fin 1 → X) → Population X N)
    (hsel : ∀ P c, IsTopN φ P c (sel P c)) (hpos : ∀ P, HasUniformFloor α (G P)) :
    ∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ)
        ∂(staticChainLaw (Measure.dirac P₀) G 1 sel) ≤
      landscapeDifficulty φ ε P₀ (fun _ ↦ G) := by
  have h := base_htb_static φ hε le_rfl P₀ G sel hsel hpos
  simpa [batchEscapeProb_one, staticSingleEscapeProb_def, landscapeDifficulty_def] using h

end BaselineTheorems

end Papers.arxiv_2607_22211
