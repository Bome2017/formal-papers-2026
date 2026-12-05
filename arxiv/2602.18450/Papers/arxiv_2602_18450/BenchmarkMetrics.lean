module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Bugra Kilictas, "Asymptotic
   Semantic Collapse in Hierarchical Optimization", arXiv:2602.18450 (v1),
   https://arxiv.org/abs/2602.18450. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Probability Simplex Metrics and Benchmark Protocol Quantities

Formalizes the mathematical definitions and metric inequalities of Appendix A
(Sections A.2–A.3, Algorithms 2 and 5–7) of Faruk Alpay and
Bugra Kilictas, *Asymptotic Semantic Collapse in Hierarchical Optimization* (`arXiv:2602.18450v1`):

1. **Probability simplex and Shannon entropy (Algorithm 5)**: finite next-token
   distributions `IsSimplexDist p` on `V`, Shannon entropy
   `simplexEntropy p = -∑ j, p j * Real.log (p j)` (`0 ≤ simplexEntropy p ≤ Real.log |V|`), and
   top-1 probability `topOneProb p` (`|V|⁻¹ ≤ topOneProb p ≤ 1`).
2. **Kullback–Leibler divergence (Algorithm 5)**:
   `simplexKL p q = ∑ j, p j * log (p j / q j)`, proving Gibbs' nonnegativity inequality
   `0 ≤ simplexKL p q` and equality characterization `simplexKL p q = 0 ↔ p = q`.
3. **Fisher–Rao simplex distance via Hellinger embedding (Algorithm 5)**:
   `hellingerInner p q = ∑ j, √(p j) * √(q j)` (`∈ [0, 1]` by Cauchy–Schwarz) and
   `fisherRaoDist p q = 2 * Real.arccos (hellingerInner p q)`, proving
   `0 ≤ fisherRaoDist p q ≤ π`, symmetry, `fisherRaoDist p p = 0`, and identity of indiscernibles
   `fisherRaoDist p q = 0 ↔ p = q`.
4. **Compliance score, Jaccard similarity, and nucleus top-`p` renormalization
   (Algorithms 6, 2, and 7)**: normalized checklist
   compliance in `[0, 1]`, finite-set Jaccard similarity in `[0, 1]`, and top-`p` subset
   renormalization preserving simplex membership.

## Main declarations

* `Papers.arxiv_2602_18450.IsSimplexDist`, `Papers.arxiv_2602_18450.simplexEntropy`,
  `Papers.arxiv_2602_18450.simplexEntropy_nonneg`,
  `Papers.arxiv_2602_18450.simplexEntropy_le_log_card`,
  `Papers.arxiv_2602_18450.topOneProb`, `Papers.arxiv_2602_18450.inv_card_le_topOneProb`.
* `Papers.arxiv_2602_18450.simplexKL`, `Papers.arxiv_2602_18450.simplexKL_nonneg`,
  `Papers.arxiv_2602_18450.simplexKL_eq_zero_iff`.
* `Papers.arxiv_2602_18450.hellingerInner`, `Papers.arxiv_2602_18450.hellingerInner_mem_Icc`,
  `Papers.arxiv_2602_18450.fisherRaoDist`, `Papers.arxiv_2602_18450.fisherRaoDist_nonneg`,
  `Papers.arxiv_2602_18450.fisherRaoDist_le_pi`, `Papers.arxiv_2602_18450.fisherRaoDist_comm`,
  `Papers.arxiv_2602_18450.fisherRaoDist_eq_zero_iff`.
* `Papers.arxiv_2602_18450.complianceScore`, `Papers.arxiv_2602_18450.jaccardSim`,
  `Papers.arxiv_2602_18450.nucleusRenorm`,
  `Papers.arxiv_2602_18450.isSimplexDist_nucleusRenorm`.

## Source correspondence

* Appendix A.2 & Algorithm 5: `IsSimplexDist`, `simplexEntropy`,
  `topOneProb`, `simplexKL`, `hellingerInner`, `fisherRaoDist`.
* Algorithm 6: `complianceScore`.
* Appendix A.2 & Algorithm 2: `jaccardSim`.
* Algorithm 7: `nucleusRenorm`.
-/

public section

open Finset Real Set

noncomputable section

namespace Papers.arxiv_2602_18450

/-! ### 1. Probability Simplex, Shannon Entropy, and Top-1 Probability -/

section Simplex

variable {V : Type*} [Fintype V]

/-- A vector `p : V → ℝ` lies on the probability simplex `Δ^{|V|-1}` if `p j ≥ 0` for every token
`j` and `∑ j, p j = 1`. -/
@[expose]
def IsSimplexDist (p : V → ℝ) : Prop :=
  (∀ j : V, 0 ≤ p j) ∧ ∑ j : V, p j = 1

/-- Definitional unfolding of `IsSimplexDist`. -/
theorem isSimplexDist_def (p : V → ℝ) :
    IsSimplexDist p = ((∀ j : V, 0 ≤ p j) ∧ ∑ j : V, p j = 1) := rfl

/-- Characterization of `IsSimplexDist`. -/
@[grind =]
theorem isSimplexDist_iff {p : V → ℝ} :
    IsSimplexDist p ↔ (∀ j : V, 0 ≤ p j) ∧ ∑ j : V, p j = 1 := Iff.rfl

/-- Nonnegativity of each coordinate of a simplex distribution. -/
theorem IsSimplexDist.nonneg {p : V → ℝ} (hp : IsSimplexDist p) (j : V) : 0 ≤ p j :=
  hp.1 j

/-- Unit-sum property of a simplex distribution. -/
theorem IsSimplexDist.sum_eq_one {p : V → ℝ} (hp : IsSimplexDist p) : ∑ j : V, p j = 1 :=
  hp.2

/-- Every coordinate of a simplex distribution is at most `1`. -/
theorem IsSimplexDist.le_one {p : V → ℝ} (hp : IsSimplexDist p) (j : V) : p j ≤ 1 := by
  rw [← hp.sum_eq_one]
  exact single_le_sum (fun i _ ↦ hp.nonneg i) (mem_univ j)

/-- Any simplex distribution implies `Nonempty V`. -/
theorem IsSimplexDist.nonempty {p : V → ℝ} (hp : IsSimplexDist p) : Nonempty V := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hsum := hp.sum_eq_one
  simp at hsum

/-- Shannon entropy `H(p) = -∑ j, p_j log p_j` (in nats) of a finite probability vector. -/
@[expose]
def simplexEntropy (p : V → ℝ) : ℝ :=
  -∑ j : V, p j * Real.log (p j)

/-- Definitional unfolding of `simplexEntropy`. -/
theorem simplexEntropy_def (p : V → ℝ) :
    simplexEntropy p = -∑ j : V, p j * Real.log (p j) := rfl

/-- Expression of `simplexEntropy` via `Real.negMulLog`. -/
theorem simplexEntropy_eq_sum_negMulLog (p : V → ℝ) :
    simplexEntropy p = ∑ j : V, Real.negMulLog (p j) := by
  simp [simplexEntropy_def, Real.negMulLog, Finset.sum_neg_distrib]

/-- **Nonnegativity of Shannon entropy** on the probability simplex: `0 ≤ H(p)`. -/
theorem simplexEntropy_nonneg {p : V → ℝ} (hp : IsSimplexDist p) : 0 ≤ simplexEntropy p := by
  rw [simplexEntropy_eq_sum_negMulLog]
  exact Finset.sum_nonneg fun j _ ↦ Real.negMulLog_nonneg (hp.nonneg j) (hp.le_one j)

/-- **Maximum-entropy upper bound**: `H(p) ≤ log |V|` on the probability simplex. -/
theorem simplexEntropy_le_log_card {p : V → ℝ} (hp : IsSimplexDist p) :
    simplexEntropy p ≤ Real.log (Fintype.card V) := by
  have := hp.nonempty
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hconc := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
    (w := fun _ : V ↦ (Fintype.card V : ℝ)⁻¹) (p := p)
    (fun _ _ ↦ inv_nonneg.mpr hcard_pos.le)
    (by simp [Finset.sum_const])
    (fun j _ ↦ hp.nonneg j)
  simp only [smul_eq_mul, ← Finset.mul_sum, hp.sum_eq_one, mul_one,
    Real.negMulLog, Real.log_inv] at hconc
  have hmul := mul_le_mul_of_nonneg_left hconc hcard_pos.le
  have hlhs : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ)⁻¹ * ∑ i : V, -p i * Real.log (p i)) =
      simplexEntropy p := by
    simp only [simplexEntropy_def, Finset.sum_neg_distrib, neg_mul]
    field_simp [hcard_pos.ne']
  have hrhs : (Fintype.card V : ℝ) * -((Fintype.card V : ℝ)⁻¹ * -Real.log (Fintype.card V)) =
      Real.log (Fintype.card V) := by
    field_simp [hcard_pos.ne']
  linarith

/-- Top-1 probability `max_j p_j` of a simplex distribution on a nonempty vocabulary `V`. -/
@[expose]
def topOneProb [Nonempty V] (p : V → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty p

/-- Definitional unfolding of `topOneProb`. -/
theorem topOneProb_def [Nonempty V] (p : V → ℝ) :
    topOneProb p = Finset.univ.sup' Finset.univ_nonempty p := rfl

/-- Every coordinate `p j` is bounded above by `topOneProb p`. -/
theorem le_topOneProb [Nonempty V] (p : V → ℝ) (j : V) : p j ≤ topOneProb p :=
  Finset.le_sup' p (Finset.mem_univ j)

/-- On the simplex, `topOneProb p ≤ 1`. -/
theorem topOneProb_le_one [Nonempty V] {p : V → ℝ} (hp : IsSimplexDist p) : topOneProb p ≤ 1 := by
  rw [topOneProb_def, Finset.sup'_le_iff]
  exact fun j _ ↦ hp.le_one j

/-- Pigeonhole lower bound `|V|⁻¹ ≤ topOneProb p` on the probability simplex. -/
theorem inv_card_le_topOneProb [Nonempty V] {p : V → ℝ} (hp : IsSimplexDist p) :
    (Fintype.card V : ℝ)⁻¹ ≤ topOneProb p := by
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (1 : ℝ) ≤ topOneProb p * (Fintype.card V : ℝ) := by
    calc
      (1 : ℝ) = ∑ j : V, p j := hp.sum_eq_one.symm
      _ ≤ ∑ _j : V, topOneProb p := Finset.sum_le_sum fun j _ ↦ le_topOneProb p j
      _ = topOneProb p * (Fintype.card V : ℝ) := by simp [Finset.sum_const, mul_comm]
  rw [inv_le_iff_one_le_mul₀ hcard_pos]
  exact hsum

end Simplex

/-! ### 2. Kullback–Leibler Divergence and Gibbs' Inequality -/

section KLDivergence

variable {V : Type*} [Fintype V]

/-- Kullback–Leibler divergence `KL(p ‖ q) = ∑ j, p_j log(p_j / q_j)` on a finite vocabulary. -/
@[expose]
def simplexKL (p q : V → ℝ) : ℝ :=
  ∑ j : V, p j * Real.log (p j / q j)

/-- Definitional unfolding of `simplexKL`. -/
theorem simplexKL_def (p q : V → ℝ) :
    simplexKL p q = ∑ j : V, p j * Real.log (p j / q j) := rfl

/-- Self-divergence vanishes: `KL(p ‖ p) = 0`. -/
@[simp, grind =]
theorem simplexKL_self (p : V → ℝ) : simplexKL p p = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rcases eq_or_ne (p j) 0 with hj | hj
  · simp [hj]
  · rw [div_self hj, Real.log_one, mul_zero]

private lemma term_sub_le_mul_log_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a - b ≤ a * Real.log (a / b) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp; linarith
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha_pos)
    have hinv : Real.log (b / a) = -Real.log (a / b) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog ha_pos.le
    rw [mul_sub, mul_div_cancel₀ _ ha_pos.ne', mul_one, mul_neg] at hmul
    linarith

private lemma term_sub_eq_mul_log_div_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a - b = a * Real.log (a / b) ↔ a = b := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rw [div_self hb.ne', Real.log_one]; ring⟩
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp at heq; linarith
  · have hlog_eq : Real.log (b / a) = b / a - 1 := by
      have hinv : Real.log (b / a) = -Real.log (a / b) := by rw [← Real.log_inv, inv_div]
      rw [hinv]
      apply mul_left_cancel₀ ha_pos.ne'
      calc
        a * -Real.log (a / b) = -(a * Real.log (a / b)) := by ring
        _ = -(a - b) := by rw [heq]
        _ = a * (b / a - 1) := by field_simp [ha_pos.ne']; ring
    have hba : b / a = 1 := by
      by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos (div_pos hb ha_pos) hne
      linarith
    exact ((div_eq_one_iff_eq ha_pos.ne').mp hba).symm

/-- **Gibbs' inequality**: for simplex distributions `p, q` with `q j > 0` whenever `p j ≠ 0`,
`0 ≤ KL(p ‖ q)`. -/
theorem simplexKL_nonneg {p q : V → ℝ} (hp : IsSimplexDist p) (hq : IsSimplexDist q)
    (hac : ∀ j : V, p j ≠ 0 → 0 < q j) :
    0 ≤ simplexKL p q := by
  have hsum : ∑ j : V, (p j - q j) ≤ simplexKL p q := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rcases eq_or_ne (p j) 0 with hpj | hpj
    · simp [hpj, hq.nonneg j]
    · exact term_sub_le_mul_log_div (hp.nonneg j) (hac j hpj)
  rw [Finset.sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one, sub_self] at hsum
  exact hsum

/-- **Equality case of Gibbs' inequality**: for strictly positive `q`, `KL(p ‖ q) = 0 ↔ p = q`. -/
theorem simplexKL_eq_zero_iff {p q : V → ℝ} (hp : IsSimplexDist p) (hq : IsSimplexDist q)
    (hq_pos : ∀ j : V, 0 < q j) :
    simplexKL p q = 0 ↔ p = q := by
  refine ⟨fun hzero ↦ ?_, fun h ↦ by subst h; exact simplexKL_self p⟩
  have hle : ∀ j ∈ (Finset.univ : Finset V), p j - q j ≤ p j * Real.log (p j / q j) :=
    fun j _ ↦ term_sub_le_mul_log_div (hp.nonneg j) (hq_pos j)
  have hsum_eq : ∑ j : V, (p j - q j) = ∑ j : V, p j * Real.log (p j / q j) := by
    rw [Finset.sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one, sub_self, ← simplexKL_def, hzero]
  have hall := (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq
  ext j
  exact (term_sub_eq_mul_log_div_iff (hp.nonneg j) (hq_pos j)).mp (hall j (Finset.mem_univ j))

end KLDivergence

/-! ### 3. Fisher–Rao Simplex Distance via Hellinger Embedding -/

section FisherRao

variable {V : Type*} [Fintype V]

/-- Hellinger inner product `⟨√p, √q⟩ = ∑ j, √(p_j) √(q_j)` on the probability simplex. -/
@[expose]
def hellingerInner (p q : V → ℝ) : ℝ :=
  ∑ j : V, Real.sqrt (p j) * Real.sqrt (q j)

/-- Definitional unfolding of `hellingerInner`. -/
theorem hellingerInner_def (p q : V → ℝ) :
    hellingerInner p q = ∑ j : V, Real.sqrt (p j) * Real.sqrt (q j) := rfl

/-- Symmetry of the Hellinger inner product. -/
theorem hellingerInner_comm (p q : V → ℝ) : hellingerInner p q = hellingerInner q p := by
  simp only [hellingerInner_def, mul_comm]

/-- Self-affinity on the simplex equals `1`: `⟨√p, √p⟩ = 1`. -/
theorem hellingerInner_self {p : V → ℝ} (hp : IsSimplexDist p) : hellingerInner p p = 1 := by
  simp only [hellingerInner_def, Real.mul_self_sqrt (hp.nonneg _)]
  exact hp.sum_eq_one

/-- Nonnegativity of the Hellinger inner product. -/
theorem hellingerInner_nonneg (p q : V → ℝ) : 0 ≤ hellingerInner p q :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Cauchy–Schwarz upper bound `⟨√p, √q⟩ ≤ 1` on the probability simplex. -/
theorem hellingerInner_le_one {p q : V → ℝ} (hp : IsSimplexDist p) (hq : IsSimplexDist q) :
    hellingerInner p q ≤ 1 := by
  have hsq : hellingerInner p q ^ 2 ≤
      (∑ j : V, Real.sqrt (p j) ^ 2) * (∑ j : V, Real.sqrt (q j) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ Real.sqrt (p j)) (fun j ↦ Real.sqrt (q j))
  simp only [Real.sq_sqrt (hp.nonneg _), Real.sq_sqrt (hq.nonneg _),
    hp.sum_eq_one, hq.sum_eq_one, mul_one] at hsq
  nlinarith [hellingerInner_nonneg p q]

/-- The Hellinger inner product of two simplex distributions lies in `[0, 1]`. -/
theorem hellingerInner_mem_Icc {p q : V → ℝ} (hp : IsSimplexDist p) (hq : IsSimplexDist q) :
    hellingerInner p q ∈ Icc (0 : ℝ) 1 :=
  ⟨hellingerInner_nonneg p q, hellingerInner_le_one hp hq⟩

/-- **Fisher–Rao geodesic distance** `d_FR(p, q) = 2 arccos(⟨√p, √q⟩)` on the probability simplex
(Appendix A.2, Algorithm 5). -/
@[expose]
def fisherRaoDist (p q : V → ℝ) : ℝ :=
  2 * Real.arccos (hellingerInner p q)

/-- Definitional unfolding of `fisherRaoDist`. -/
theorem fisherRaoDist_def (p q : V → ℝ) :
    fisherRaoDist p q = 2 * Real.arccos (hellingerInner p q) := rfl

/-- Symmetry of the Fisher–Rao distance. -/
theorem fisherRaoDist_comm (p q : V → ℝ) : fisherRaoDist p q = fisherRaoDist q p := by
  rw [fisherRaoDist_def, fisherRaoDist_def, hellingerInner_comm]

/-- Self-distance vanishes on the simplex: `d_FR(p, p) = 0`. -/
theorem fisherRaoDist_self {p : V → ℝ} (hp : IsSimplexDist p) : fisherRaoDist p p = 0 := by
  simp [fisherRaoDist_def, hellingerInner_self hp]

/-- Nonnegativity `0 ≤ d_FR(p, q)`. -/
theorem fisherRaoDist_nonneg (p q : V → ℝ) : 0 ≤ fisherRaoDist p q := by
  rw [fisherRaoDist_def]
  exact mul_nonneg zero_le_two (Real.arccos_nonneg _)

/-- Upper bound `d_FR(p, q) ≤ π` on the probability simplex (attained for orthogonal supports). -/
theorem fisherRaoDist_le_pi (p q : V → ℝ) : fisherRaoDist p q ≤ Real.pi := by
  rw [fisherRaoDist_def]
  have h : Real.arccos (hellingerInner p q) ≤ Real.arccos 0 :=
    Real.antitone_arccos (hellingerInner_nonneg p q)
  rw [Real.arccos_zero] at h
  linarith

/-- **Identity of indiscernibles**: on the probability simplex, `d_FR(p, q) = 0 ↔ p = q`. -/
theorem fisherRaoDist_eq_zero_iff {p q : V → ℝ} (hp : IsSimplexDist p) (hq : IsSimplexDist q) :
    fisherRaoDist p q = 0 ↔ p = q := by
  refine ⟨fun hzero ↦ ?_, fun h ↦ by subst h; exact fisherRaoDist_self hp⟩
  have hacos : Real.arccos (hellingerInner p q) = 0 := by
    rw [fisherRaoDist_def] at hzero
    linarith
  have hinner : hellingerInner p q = 1 := by
    have hcos := congrArg Real.cos hacos
    rw [Real.cos_arccos (by linarith [hellingerInner_nonneg p q]) (hellingerInner_le_one hp hq),
      Real.cos_zero] at hcos
    exact hcos
  have hdiff_sum : ∑ j : V, (Real.sqrt (p j) - Real.sqrt (q j)) ^ 2 = 0 := by
    calc
      ∑ j : V, (Real.sqrt (p j) - Real.sqrt (q j)) ^ 2
        = ∑ j : V, (Real.sqrt (p j) ^ 2 + Real.sqrt (q j) ^ 2 -
            2 * (Real.sqrt (p j) * Real.sqrt (q j))) := by
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j : V, p j) + (∑ j : V, q j) - 2 * hellingerInner p q := by
          simp only [Real.sq_sqrt (hp.nonneg _), Real.sq_sqrt (hq.nonneg _),
            Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hellingerInner_def]
      _ = 0 := by rw [hp.sum_eq_one, hq.sum_eq_one, hinner]; ring
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hdiff_sum
  ext j
  have hsq_eq : Real.sqrt (p j) = Real.sqrt (q j) :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (hall j (mem_univ j)))
  have hsq := congrArg (fun x : ℝ ↦ x * x) hsq_eq
  simpa [Real.mul_self_sqrt (hp.nonneg j), Real.mul_self_sqrt (hq.nonneg j)] using hsq

end FisherRao

/-! ### 4. Compliance Score, Jaccard Similarity, and Top-`p` Renormalization -/

section ProtocolHelpers

/-- Deterministic compliance score (Algorithm 6) for a checklist of `m` constraints
where `sat` constraints are satisfied (`0` when `m = 0`). -/
@[expose]
def complianceScore (sat m : ℕ) : ℝ :=
  if m = 0 then 0 else (sat : ℝ) / (m : ℝ)

/-- Definitional unfolding of `complianceScore`. -/
theorem complianceScore_def (sat m : ℕ) :
    complianceScore sat m = if m = 0 then 0 else (sat : ℝ) / (m : ℝ) := rfl

/-- Compliance score lies in `[0, 1]` whenever `sat ≤ m`. -/
theorem complianceScore_mem_Icc {sat m : ℕ} (hsat : sat ≤ m) :
    complianceScore sat m ∈ Icc (0 : ℝ) 1 := by
  rw [complianceScore_def]
  split_ifs with hm
  · exact ⟨le_rfl, zero_le_one⟩
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    exact ⟨div_nonneg (Nat.cast_nonneg sat) hm_pos.le,
      (div_le_one hm_pos).mpr (Nat.cast_le.mpr hsat)⟩

/-- Word-set Jaccard similarity `|A ∩ B| / |A ∪ B|` (`1` when both sets are empty). -/
@[expose]
def jaccardSim {α : Type*} [DecidableEq α] (A B : Finset α) : ℝ :=
  if (A ∪ B).card = 0 then 1 else ((A ∩ B).card : ℝ) / ((A ∪ B).card : ℝ)

/-- Definitional unfolding of `jaccardSim`. -/
theorem jaccardSim_def {α : Type*} [DecidableEq α] (A B : Finset α) :
    jaccardSim A B = if (A ∪ B).card = 0 then 1 else ((A ∩ B).card : ℝ) / ((A ∪ B).card : ℝ) := rfl

/-- Symmetry of Jaccard similarity. -/
theorem jaccardSim_comm {α : Type*} [DecidableEq α] (A B : Finset α) :
    jaccardSim A B = jaccardSim B A := by
  simp only [jaccardSim_def, Finset.inter_comm, Finset.union_comm]

/-- Self-similarity equals `1`: `jaccardSim A A = 1`. -/
@[simp, grind =]
theorem jaccardSim_self {α : Type*} [DecidableEq α] (A : Finset α) : jaccardSim A A = 1 := by
  rw [jaccardSim_def, Finset.inter_self, Finset.union_self]
  split_ifs with h
  · rfl
  · exact div_self (Nat.cast_ne_zero.mpr h)

/-- Jaccard similarity always lies in `[0, 1]`. -/
theorem jaccardSim_mem_Icc {α : Type*} [DecidableEq α] (A B : Finset α) :
    jaccardSim A B ∈ Icc (0 : ℝ) 1 := by
  rw [jaccardSim_def]
  split_ifs with h
  · exact ⟨zero_le_one, le_rfl⟩
  · have hpos : (0 : ℝ) < (A ∪ B).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have hsub : (A ∩ B).card ≤ (A ∪ B).card :=
      Finset.card_le_card (Finset.inter_subset_union)
    exact ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_one hpos).mpr (Nat.cast_le.mpr hsub)⟩

/-- Nucleus / top-`p` probability renormalization (Algorithm 7, step 15): restricts `p`
to candidate token set `S` and divides by `∑ j ∈ S, p j`. -/
@[expose]
def nucleusRenorm {V : Type*} [DecidableEq V] (p : V → ℝ) (S : Finset V) (j : V) : ℝ :=
  if j ∈ S then p j / ∑ i ∈ S, p i else 0

/-- Definitional unfolding of `nucleusRenorm`. -/
theorem nucleusRenorm_def {V : Type*} [DecidableEq V]
    (p : V → ℝ) (S : Finset V) (j : V) :
    nucleusRenorm p S j = if j ∈ S then p j / ∑ i ∈ S, p i else 0 := rfl

/-- Nucleus renormalization over any subset `S` carrying strictly positive probability mass
produces a valid simplex distribution supported on `S`. -/
theorem isSimplexDist_nucleusRenorm {V : Type*} [Fintype V] [DecidableEq V]
    {p : V → ℝ} (hp : IsSimplexDist p) {S : Finset V} (hS : 0 < ∑ i ∈ S, p i) :
    IsSimplexDist (nucleusRenorm p S) := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [nucleusRenorm_def]
    split_ifs with hj
    · exact div_nonneg (hp.nonneg j) hS.le
    · exact le_rfl
  · simp only [nucleusRenorm_def, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, ← Finset.sum_div]
    exact div_self hS.ne'

end ProtocolHelpers

end Papers.arxiv_2602_18450

end
