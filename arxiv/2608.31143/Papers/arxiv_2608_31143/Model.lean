module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Hong,
   "On the problem of assigning multiple interceptors over multiple aerial threats",
   arXiv:2608.31143 (v1), https://arxiv.org/abs/2608.31143v1.
   Original paper copyright (c) 2026 Liang Hong, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied.
   See README.md. -/

public import PaperLib.Order.Monotone.BalancingExtrema
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import Mathlib.Order.Interval.Set.ProjIcc
public import TauCeti.Probability.Distributions.Multinomial.Basic

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.Distributions.Multinomial.Sampling
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Probabilistic Salvo Assignment Model (`arXiv:2608.31143v1`)

Discrete probabilistic model for assigning $m$ identical interceptors to $n$ identical aerial
threats in a single salvo without feedback, where each interceptor independently hits its assigned
threat with probability $p$:

- **Single-interceptor and salvo hit laws**: unit-interval clamping `clampedHitProb`, single-shot
  Bernoulli hit distribution `bernoulliHitPMF`, and independent $m$-shot product distribution
  `salvoHitsPMF` on $\mathrm{Fin}\,m \to \mathrm{Bool}$.
- **Deterministic and randomized salvo assignments**: per-threat interceptor counts `shotCounts`
  with fixed-sum surjectivity `exists_shotCounts_eq`, round-robin balanced assignment
  `evenAssignment` (Strategy A) identified with `balancedFinTuple`, Dirac strategy `evenSalvoPMF`,
  uniform random strategy `randomSalvoPMF` (Strategy B), and the occupancy pushforward bridge
  `map_shotCounts_randomSalvoPMF_eq_multinomialMeasure` to
  `TauCeti.Probability.multinomialMeasure` at `uniformStdSimplex`.
- **Joint salvo outcome law, missed-threat indicators, and Bochner expectations**: single-threat
  penetration indicator `threatMissedInd` and marginal Bernoulli law
  (`toReal_map_threatMissedInd_one`, `toReal_map_threatMissedInd_zero`), total missed threats
  `missedThreatsCount`, joint assignment–hit law `salvoOutcomePMF`, and genuine Bochner integral
  expectation `expectedMissed` (`expectedMissed_pure`, `expectedMissed_eq_sum`).
- **Distributions and closed-form means of $X_A$ and $X_B$, and per-threat efficiency gain $D$**:
  marginal missed-threat laws `missedLawA` and `missedLawB`, Bochner expectations
  `expectedMissedA` and `expectedMissedB`, closed-form expectation identities
  (`expectedMissedA_eq_sum_balancedFinTuple`, `expectedMissedA_eq_div_mod`,
  `expectedMissedA_eq_of_div_mod`, `expectedMissedB_eq`), per-threat efficiency gain
  `efficiencyGain`, and unit-interval bounds (`expectedMissedA_div_mem_Icc`,
  `expectedMissedB_div_mem_Icc`).

## Main declarations

- `Papers.arxiv_2608_31143.clampedHitProb`, `Papers.arxiv_2608_31143.bernoulliHitPMF`,
  `Papers.arxiv_2608_31143.salvoHitsPMF`.
- `Papers.arxiv_2608_31143.shotCounts`, `Papers.arxiv_2608_31143.exists_shotCounts_eq`,
  `Papers.arxiv_2608_31143.evenAssignment`, `Papers.arxiv_2608_31143.shotCounts_evenAssignment`,
  `Papers.arxiv_2608_31143.isBalancedFin_shotCounts_evenAssignment`,
  `Papers.arxiv_2608_31143.evenSalvoPMF`, `Papers.arxiv_2608_31143.randomSalvoPMF`,
  `Papers.arxiv_2608_31143.uniformStdSimplex`,
  `Papers.arxiv_2608_31143.map_shotCounts_randomSalvoPMF_eq_multinomialMeasure`.
- `Papers.arxiv_2608_31143.threatMissedInd`, `Papers.arxiv_2608_31143.missedThreatsCount`,
  `Papers.arxiv_2608_31143.toReal_map_threatMissedInd_one`,
  `Papers.arxiv_2608_31143.toReal_map_threatMissedInd_zero`,
  `Papers.arxiv_2608_31143.salvoOutcomePMF`, `Papers.arxiv_2608_31143.expectedMissed`,
  `Papers.arxiv_2608_31143.expectedMissed_pure`, `Papers.arxiv_2608_31143.expectedMissed_eq_sum`.
- `Papers.arxiv_2608_31143.missedLawA`, `Papers.arxiv_2608_31143.missedLawB`,
  `Papers.arxiv_2608_31143.expectedMissedA`, `Papers.arxiv_2608_31143.expectedMissedB`,
  `Papers.arxiv_2608_31143.expectedMissedA_eq_sum_balancedFinTuple`,
  `Papers.arxiv_2608_31143.expectedMissedA_eq_div_mod`,
  `Papers.arxiv_2608_31143.expectedMissedA_eq_of_div_mod`,
  `Papers.arxiv_2608_31143.expectedMissedB_eq`, `Papers.arxiv_2608_31143.efficiencyGain`,
  `Papers.arxiv_2608_31143.expectedMissedA_div_mem_Icc`,
  `Papers.arxiv_2608_31143.expectedMissedB_div_mem_Icc`.

## Source correspondence

Source file: `DefenseMultipleTargets_v1.0.tex` (`arXiv:2608.31143v1`)

- Section 1 (salvo model, Strategies A and B, and Equation `(1)` `eq:mean`, lines 122–136):
  `Papers.arxiv_2608_31143.clampedHitProb`, `Papers.arxiv_2608_31143.bernoulliHitPMF`,
  `Papers.arxiv_2608_31143.salvoHitsPMF`, `Papers.arxiv_2608_31143.shotCounts`,
  `Papers.arxiv_2608_31143.evenAssignment`, `Papers.arxiv_2608_31143.evenSalvoPMF`,
  `Papers.arxiv_2608_31143.randomSalvoPMF`, `Papers.arxiv_2608_31143.uniformStdSimplex`,
  `Papers.arxiv_2608_31143.map_shotCounts_randomSalvoPMF_eq_multinomialMeasure`,
  `Papers.arxiv_2608_31143.missedLawA`, `Papers.arxiv_2608_31143.missedLawB`,
  `Papers.arxiv_2608_31143.expectedMissedA`, `Papers.arxiv_2608_31143.expectedMissedB`,
  `Papers.arxiv_2608_31143.expectedMissedA_eq_sum_balancedFinTuple`,
  `Papers.arxiv_2608_31143.expectedMissedA_eq_div_mod`,
  `Papers.arxiv_2608_31143.expectedMissedA_eq_of_div_mod`,
  `Papers.arxiv_2608_31143.expectedMissedB_eq`.
- Section 2.1 (per-threat efficiency difference $D = \mathsf{E}[X_B]/n - \mathsf{E}[X_A]/n$ and
  normalized bounds, lines 196–200):
  `Papers.arxiv_2608_31143.efficiencyGain`, `Papers.arxiv_2608_31143.expectedMissedA_div_mem_Icc`,
  `Papers.arxiv_2608_31143.expectedMissedB_div_mem_Icc`.
- Sections 2.1–2.2 (arbitrary salvo strategy $S$, indicator decomposition $X_S = X_1 + \dots + X_n$,
  and marginal $X_i \sim \mathsf{Ber}((1 - p)^{m_i})$, lines 223–236 and 321–334):
  `Papers.arxiv_2608_31143.exists_shotCounts_eq`, `Papers.arxiv_2608_31143.threatMissedInd`,
  `Papers.arxiv_2608_31143.threatMissedInd_eq_one_of_shotCounts_eq_zero`,
  `missedThreatsCount`, `toReal_map_threatMissedInd_one`,
  `toReal_map_threatMissedInd_zero`, `salvoOutcomePMF`,
  `Papers.arxiv_2608_31143.expectedMissed`, `Papers.arxiv_2608_31143.expectedMissed_pure`,
  `Papers.arxiv_2608_31143.expectedMissed_eq_sum`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2608_31143

/-! ### 1. Single-Interceptor Hit Law and Independent Salvo Hit Product Law -/

section HitLaws

/-- Clamps a real parameter $p \in \mathbb{R}$ onto $[0, 1] \subseteq \mathbb{R}_{\ge 0}$ via
`Set.projIcc`. -/
noncomputable def clampedHitProb (p : ℝ) : ℝ≥0 :=
  ⟨(Set.projIcc (0 : ℝ) 1 zero_le_one p : ℝ), (Set.projIcc 0 1 zero_le_one p).2.1⟩

/-- Definitional unfolding of `ProbabilityTheory.clampedHitProb`. -/
lemma clampedHitProb_def (p : ℝ) :
    clampedHitProb p =
      ⟨(Set.projIcc (0 : ℝ) 1 zero_le_one p : ℝ), (Set.projIcc 0 1 zero_le_one p).2.1⟩ :=
  rfl

/-- For every $p \in \mathbb{R}$, the clamped hit probability `clampedHitProb p` is at most $1$. -/
lemma clampedHitProb_le_one (p : ℝ) : clampedHitProb p ≤ 1 := by
  exact_mod_cast (Set.projIcc (0 : ℝ) 1 zero_le_one p).2.2

/-- When $p \in [0, 1]$, `clampedHitProb p` coerces back to $p$ in $\mathbb{R}$. -/
@[simp, grind =]
lemma coe_clampedHitProb_of_mem_Icc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (clampedHitProb p : ℝ) = p := by
  change (Set.projIcc (0 : ℝ) 1 zero_le_one p : ℝ) = p
  rw [Set.projIcc_of_mem zero_le_one ⟨hp0, hp1⟩]

/-- Single-interceptor Bernoulli hit probability mass function on `Bool`, assigning probability
`clampedHitProb p` to a hit (`true`) and `1 - clampedHitProb p` to a miss (`false`). -/
noncomputable def bernoulliHitPMF (p : ℝ) : PMF Bool :=
  PMF.ofFintype
    (fun b ↦ _root_.cond b (clampedHitProb p : ℝ≥0∞) ((1 - clampedHitProb p : ℝ≥0) : ℝ≥0∞))
    (by
      rw [Fintype.sum_bool]
      simp only [Bool.cond_true, Bool.cond_false, ← ENNReal.coe_add,
        add_tsub_cancel_of_le (clampedHitProb_le_one p), ENNReal.coe_one])

/-- Definitional unfolding of `ProbabilityTheory.bernoulliHitPMF`. -/
lemma bernoulliHitPMF_def (p : ℝ) :
    bernoulliHitPMF p =
      PMF.ofFintype
        (fun b ↦ _root_.cond b (clampedHitProb p : ℝ≥0∞) ((1 - clampedHitProb p : ℝ≥0) : ℝ≥0∞))
        (by
          rw [Fintype.sum_bool]
          simp only [Bool.cond_true, Bool.cond_false, ← ENNReal.coe_add,
            add_tsub_cancel_of_le (clampedHitProb_le_one p), ENNReal.coe_one]) :=
  rfl

/-- Evaluation of `bernoulliHitPMF p` at `true` when $0 \le p \le 1$. -/
@[simp, grind =]
lemma bernoulliHitPMF_apply_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliHitPMF p true = ENNReal.ofReal p := by
  rw [bernoulliHitPMF_def, PMF.ofFintype_apply, Bool.cond_true, ← ENNReal.ofReal_coe_nnreal,
    coe_clampedHitProb_of_mem_Icc hp0 hp1]

/-- Evaluation of `bernoulliHitPMF p` at `false` when $0 \le p \le 1$. -/
@[simp, grind =]
lemma bernoulliHitPMF_apply_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliHitPMF p false = ENNReal.ofReal (1 - p) := by
  rw [bernoulliHitPMF_def, PMF.ofFintype_apply, Bool.cond_false, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_sub (clampedHitProb_le_one p), NNReal.coe_one,
    coe_clampedHitProb_of_mem_Icc hp0 hp1]

/-- Real hit probability `(bernoulliHitPMF p true).toReal = p` when $0 \le p \le 1$. -/
@[grind =]
lemma toReal_bernoulliHitPMF_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliHitPMF p true).toReal = p := by
  rw [bernoulliHitPMF_apply_true hp0 hp1, ENNReal.toReal_ofReal hp0]

/-- Real miss probability `(bernoulliHitPMF p false).toReal = 1 - p` when $0 \le p \le 1$. -/
@[grind =]
lemma toReal_bernoulliHitPMF_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliHitPMF p false).toReal = 1 - p := by
  rw [bernoulliHitPMF_apply_false hp0 hp1, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

/-- Independent product probability mass function on `Fin m → Bool` governing the hit outcomes of
$m$ interceptors fired in a single salvo with single-shot hit probability $p$. -/
noncomputable def salvoHitsPMF (m : ℕ) (p : ℝ) : PMF (Fin m → Bool) :=
  prodPMF (fun _ : Fin m ↦ bernoulliHitPMF p)

/-- Definitional unfolding of `ProbabilityTheory.salvoHitsPMF`. -/
lemma salvoHitsPMF_def (m : ℕ) (p : ℝ) :
    salvoHitsPMF m p = prodPMF (fun _ : Fin m ↦ bernoulliHitPMF p) :=
  rfl

/-- Pointwise evaluation of `salvoHitsPMF m p` as the product of single-interceptor masses. -/
@[simp, grind =]
lemma salvoHitsPMF_apply (m : ℕ) (p : ℝ) (h : Fin m → Bool) :
    salvoHitsPMF m p h = ∏ j : Fin m, bernoulliHitPMF p (h j) :=
  prodPMF_apply _ h

/-- Real point mass of `salvoHitsPMF m p` at a salvo outcome profile `h : Fin m → Bool`. -/
lemma toReal_salvoHitsPMF_apply (m : ℕ) (p : ℝ) (h : Fin m → Bool) :
    (salvoHitsPMF m p h).toReal = ∏ j : Fin m, (bernoulliHitPMF p (h j)).toReal :=
  toReal_prodPMF_apply _ h

end HitLaws

/-! ### 2. Assignments, Shot Counts, Strategy A, Strategy B, and Multinomial Occupancy -/

section Assignments

/-- Number of interceptors $m_i = |\{j \in \mathrm{Fin}\,m \mid \alpha(j) = i\}|$ assigned to
threat $i \in \mathrm{Fin}\,n$ under a deterministic assignment $\alpha : \mathrm{Fin}\,m \to
\mathrm{Fin}\,n$. -/
def shotCounts {m n : ℕ} (α : Fin m → Fin n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin m ↦ α j = i).card

/-- Definitional unfolding of `ProbabilityTheory.shotCounts`. -/
lemma shotCounts_def {m n : ℕ} (α : Fin m → Fin n) :
    shotCounts α = fun i : Fin n ↦ (Finset.univ.filter fun j : Fin m ↦ α j = i).card :=
  rfl

/-- Pointwise evaluation of `shotCounts α i`. -/
@[grind =]
lemma shotCounts_apply {m n : ℕ} (α : Fin m → Fin n) (i : Fin n) :
    shotCounts α i = (Finset.univ.filter fun j : Fin m ↦ α j = i).card :=
  rfl

/-- The per-threat interceptor counts of any assignment $\alpha : \mathrm{Fin}\,m \to
\mathrm{Fin}\,n$ sum to the total salvo size $m$. -/
@[simp]
theorem sum_shotCounts {m n : ℕ} (α : Fin m → Fin n) :
    ∑ i : Fin n, shotCounts α i = m := by
  simp only [shotCounts_apply, ← Finset.card_eq_sum_card_fiberwise
    (f := α) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

/-- Every threat receives at most $m$ interceptors under any $m$-interceptor assignment. -/
theorem shotCounts_le {m n : ℕ} (α : Fin m → Fin n) (i : Fin n) :
    shotCounts α i ≤ m := by
  simpa only [shotCounts_apply, Finset.card_univ, Fintype.card_fin] using
    Finset.card_le_univ (Finset.univ.filter fun j : Fin m ↦ α j = i)

/-- Every nonnegative integer count vector $v : \mathrm{Fin}\,n \to \mathbb{N}$ of total sum $m$
($n > 0$) is realized as `shotCounts α` for an explicit contiguous-block assignment
$\alpha : \mathrm{Fin}\,m \to \mathrm{Fin}\,n$. -/
theorem exists_shotCounts_eq {m n : ℕ} (hn : 0 < n) {v : Fin n → ℕ}
    (hv : ∑ i : Fin n, v i = m) : ∃ α : Fin m → Fin n, shotCounts α = v := by
  let lastThreat : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hIic_last : Finset.Iic lastThreat = Finset.univ := by
    ext i
    simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def, lastThreat]
    omega
  have hmem_last : ∀ j : Fin m,
      lastThreat ∈ Finset.univ.filter (fun i : Fin n ↦ j.1 < ∑ k ∈ Finset.Iic i, v k) := by
    intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hIic_last, hv]
    exact j.2
  let α : Fin m → Fin n := fun j ↦
    (Finset.univ.filter fun i : Fin n ↦ j.1 < ∑ k ∈ Finset.Iic i, v k).min'
      ⟨lastThreat, hmem_last j⟩
  have hα_iff : ∀ (j : Fin m) (i : Fin n),
      α j = i ↔ (∑ k ∈ Finset.Iio i, v k ≤ j.1 ∧ j.1 < ∑ k ∈ Finset.Iic i, v k) := by
    intro j i
    set B := Finset.univ.filter fun t : Fin n ↦ j.1 < ∑ k ∈ Finset.Iic t, v k
    have hmin_mem : α j ∈ B := Finset.min'_mem B ⟨lastThreat, hmem_last j⟩
    constructor
    · intro hαi
      rw [← hαi]
      refine ⟨?_, (Finset.mem_filter.mp hmin_mem).2⟩
      by_contra! hlt
      have hi_pos : 0 < (α j).1 := by
        by_contra hi0
        have hIio : Finset.Iio (α j) = ∅ := by
          ext k
          simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, Fin.lt_def]
          omega
        simp only [hIio, Finset.sum_empty, not_lt_zero] at hlt
      let iPrev : Fin n := ⟨(α j).1 - 1, by omega⟩
      have hIic_prev : Finset.Iic iPrev = Finset.Iio (α j) := by
        ext k
        simp only [Finset.mem_Iic, Finset.mem_Iio, Fin.le_def, Fin.lt_def, iPrev]
        omega
      have hprev_mem : iPrev ∈ B := by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, hIic_prev]
        exact hlt
      have hle : α j ≤ iPrev := Finset.min'_le B iPrev hprev_mem
      simp only [Fin.le_def, iPrev] at hle
      omega
    · rintro ⟨hlo, hhi⟩
      have hi_mem : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hhi⟩
      apply le_antisymm (Finset.min'_le B i hi_mem)
      by_contra! hlt
      have hsub : Finset.Iic (α j) ⊆ Finset.Iio i := fun k hk ↦
        Finset.mem_Iio.mpr (lt_of_le_of_lt (Finset.mem_Iic.mp hk) hlt)
      have hsum_le : ∑ k ∈ Finset.Iic (α j), v k ≤ ∑ k ∈ Finset.Iio i, v k :=
        Finset.sum_le_sum_of_subset hsub
      have hj_lt : j.1 < ∑ k ∈ Finset.Iic (α j), v k := (Finset.mem_filter.mp hmin_mem).2
      omega
  refine ⟨α, funext fun i ↦ ?_⟩
  rw [shotCounts_apply]
  have hIic_eq : ∑ k ∈ Finset.Iic i, v k = ∑ k ∈ Finset.Iio i, v k + v i := by
    have hins : Finset.Iic i = insert i (Finset.Iio i) := by
      ext k
      simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio, le_iff_eq_or_lt, eq_comm]
    rw [hins, Finset.sum_insert (by simp), add_comm]
  have hle_m : ∑ k ∈ Finset.Iio i, v k + v i ≤ m := by
    rw [← hIic_eq, ← hv]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  set a := ∑ k ∈ Finset.Iio i, v k
  symm
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.card_bij (s := Finset.univ)
      (t := Finset.univ.filter fun j : Fin m ↦ α j = i)
      (i := fun (t : Fin (v i)) _ ↦ (⟨a + t.1, by omega⟩ : Fin m))
      (fun t _ ↦ by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, (hα_iff _ i).mpr ⟨Nat.le_add_right a t.1, ?_⟩⟩
        rw [hIic_eq]
        exact Nat.add_lt_add_left t.2 a)
      (fun t₁ _ t₂ _ h ↦ Fin.ext (Nat.add_left_cancel (Fin.mk.inj h)))
      (fun j hj ↦ by
        obtain ⟨hlo, hhi⟩ := (hα_iff j i).mp (Finset.mem_filter.mp hj).2
        rw [hIic_eq] at hhi
        exact ⟨⟨j.1 - a, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)

/-- Canonical round-robin even assignment (Strategy A) sending interceptor $j \in \mathrm{Fin}\,m$
to threat $j \bmod n \in \mathrm{Fin}\,n$. -/
def evenAssignment (m n : ℕ) [NeZero n] : Fin m → Fin n :=
  fun j ↦ ⟨j.1 % n, Nat.mod_lt j.1 (NeZero.pos n)⟩

/-- Definitional unfolding of `ProbabilityTheory.evenAssignment`. -/
lemma evenAssignment_def (m n : ℕ) [NeZero n] :
    evenAssignment m n = fun j : Fin m ↦ ⟨j.1 % n, Nat.mod_lt j.1 (NeZero.pos n)⟩ :=
  rfl

/-- Pointwise evaluation of `evenAssignment m n`. -/
@[simp, grind =]
lemma evenAssignment_apply (m n : ℕ) [NeZero n] (j : Fin m) :
    evenAssignment m n j = ⟨j.1 % n, Nat.mod_lt j.1 (NeZero.pos n)⟩ :=
  rfl

/-- The per-threat shot-count profile of the round-robin assignment `evenAssignment m n` coincides
with `balancedFinTuple n m`. -/
theorem shotCounts_evenAssignment (m n : ℕ) [NeZero n] :
    shotCounts (evenAssignment m n) = balancedFinTuple n m := by
  have hn : 0 < n := NeZero.pos n
  have hm_div : n * (m / n) + m % n = m := Nat.div_add_mod m n
  have hmod_lt : m % n < n := Nat.mod_lt m hn
  funext i
  rw [shotCounts_apply, balancedFinTuple_apply]
  set c := m / n + if i.1 < m % n then 1 else 0
  have hbound : ∀ t : Fin c, n * t.1 + i.1 < m := by
    intro t
    have ht : t.1 < m / n + if i.1 < m % n then 1 else 0 := t.2
    by_cases hi : i.1 < m % n
    · simp only [hi, ↓reduceIte] at ht
      have hmul : n * t.1 ≤ n * (m / n) := Nat.mul_le_mul_left n (by omega)
      omega
    · simp only [hi, ↓reduceIte, add_zero] at ht
      have hmul : n * (t.1 + 1) ≤ n * (m / n) := Nat.mul_le_mul_left n (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      have := i.2
      omega
  symm
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.card_bij (s := Finset.univ)
      (t := Finset.univ.filter fun j : Fin m ↦ evenAssignment m n j = i)
      (i := fun (t : Fin c) _ ↦ (⟨n * t.1 + i.1, hbound t⟩ : Fin m))
      (fun t _ ↦ by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Fin.ext ?_⟩
        simp only [evenAssignment_apply, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2])
      (fun t₁ _ t₂ _ h ↦ by
        have heq : n * t₁.1 = n * t₂.1 := Nat.add_right_cancel (Fin.mk.inj h)
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left hn heq))
      (fun j hj ↦ by
        have hjmod : j.1 % n = i.1 := Fin.mk.inj (Finset.mem_filter.mp hj).2
        have hj_div : n * (j.1 / n) + i.1 = j.1 := by
          rw [← hjmod]
          exact Nat.div_add_mod j.1 n
        have hq_lt : j.1 / n < c := by
          dsimp only [c]
          by_cases hi : i.1 < m % n
          · simp only [hi, ↓reduceIte]
            by_contra! hge
            have hmul : n * (m / n + 1) ≤ n * (j.1 / n) := Nat.mul_le_mul_left n hge
            rw [Nat.mul_add, Nat.mul_one] at hmul
            have := j.2
            omega
          · simp only [hi, ↓reduceIte, add_zero]
            by_contra! hge
            have hmul : n * (m / n) ≤ n * (j.1 / n) := Nat.mul_le_mul_left n hge
            have := j.2
            omega
        exact ⟨⟨j.1 / n, hq_lt⟩, Finset.mem_univ _, Fin.ext hj_div⟩)

/-- The round-robin shot-count vector `shotCounts (evenAssignment m n)` is balanced: any two
threats receive interceptor counts differing by at most $1$. -/
theorem isBalancedFin_shotCounts_evenAssignment (m n : ℕ) [NeZero n] :
    IsBalancedFin (shotCounts (evenAssignment m n)) := by
  rw [shotCounts_evenAssignment]
  exact isBalancedFin_balancedFinTuple n m

/-- Strategy A as a salvo probability mass function on `Fin m → Fin n`, concentrated at
`evenAssignment m n`. -/
noncomputable def evenSalvoPMF (m n : ℕ) [NeZero n] : PMF (Fin m → Fin n) :=
  PMF.pure (evenAssignment m n)

/-- Definitional unfolding of `ProbabilityTheory.evenSalvoPMF`. -/
lemma evenSalvoPMF_def (m n : ℕ) [NeZero n] :
    evenSalvoPMF m n = PMF.pure (evenAssignment m n) :=
  rfl

/-- Pointwise evaluation of `evenSalvoPMF m n`. -/
@[simp]
lemma evenSalvoPMF_apply (m n : ℕ) [NeZero n] (α : Fin m → Fin n) :
    evenSalvoPMF m n α = if α = evenAssignment m n then 1 else 0 := by
  simp [evenSalvoPMF_def, PMF.pure_apply]

/-- Strategy B as the uniform probability mass function on `Fin m → Fin n`, assigning equal mass
$(n^m)^{-1}$ to every assignment $\alpha : \mathrm{Fin}\,m \to \mathrm{Fin}\,n$. -/
noncomputable def randomSalvoPMF (m n : ℕ) [NeZero n] : PMF (Fin m → Fin n) :=
  PMF.ofFintype (fun _ ↦ ((n : ℝ≥0∞) ^ m)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    exact ENNReal.mul_inv_cancel (pow_ne_zero m (Nat.cast_ne_zero.mpr (NeZero.ne n)))
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top n)))

/-- Definitional unfolding of `ProbabilityTheory.randomSalvoPMF`. -/
lemma randomSalvoPMF_def (m n : ℕ) [NeZero n] :
    randomSalvoPMF m n =
      PMF.ofFintype (fun _ ↦ ((n : ℝ≥0∞) ^ m)⁻¹) (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow]
        exact ENNReal.mul_inv_cancel (pow_ne_zero m (Nat.cast_ne_zero.mpr (NeZero.ne n)))
          (ENNReal.pow_ne_top (ENNReal.natCast_ne_top n))) :=
  rfl

/-- Pointwise evaluation of `randomSalvoPMF m n` at any assignment $\alpha$. -/
@[simp]
lemma randomSalvoPMF_apply (m n : ℕ) [NeZero n] (α : Fin m → Fin n) :
    randomSalvoPMF m n α = ((n : ℝ≥0∞) ^ m)⁻¹ :=
  rfl

/-- Real point mass of `randomSalvoPMF m n` at any assignment $\alpha$. -/
lemma toReal_randomSalvoPMF_apply (m n : ℕ) [NeZero n] (α : Fin m → Fin n) :
    (randomSalvoPMF m n α).toReal = ((n : ℝ) ^ m)⁻¹ := by
  rw [randomSalvoPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast]

/-- Uniform probability vector in `Convexity.StdSimplex ℝ≥0 (Fin n)` assigning weight $1 / n$ to
each of the $n$ threats. -/
noncomputable def uniformStdSimplex (n : ℕ) [NeZero n] : Convexity.StdSimplex ℝ≥0 (Fin n) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ 1 / (n : ℝ≥0)
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    have hn_ne : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    simp only [Finsupp.coe_equivFunOnFinite_symm, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hn_ne]

/-- Definitional unfolding of `ProbabilityTheory.uniformStdSimplex`. -/
lemma uniformStdSimplex_def (n : ℕ) [NeZero n] :
    uniformStdSimplex n =
      { weights := Finsupp.equivFunOnFinite.symm fun _ ↦ 1 / (n : ℝ≥0)
        nonneg := fun _ ↦ bot_le
        total := by
          rw [Finsupp.sum_fintype _ _ (by simp)]
          have hn_ne : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
          simp only [Finsupp.coe_equivFunOnFinite_symm, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hn_ne] } :=
  rfl

/-- Each coordinate weight of `uniformStdSimplex n` equals $n^{-1}$. -/
@[simp, grind =]
lemma weights_uniformStdSimplex_apply (n : ℕ) [NeZero n] (i : Fin n) :
    (uniformStdSimplex n).weights i = (n : ℝ≥0)⁻¹ := by
  simp [uniformStdSimplex_def]

/-- Pushing the uniform random salvo strategy `(randomSalvoPMF m n).toMeasure` forward along
`shotCounts` yields the uniform `m`-trial multinomial law on `Fin n → ℕ`. -/
theorem map_shotCounts_randomSalvoPMF_eq_multinomialMeasure (m n : ℕ) [NeZero n] :
    (randomSalvoPMF m n).toMeasure.map shotCounts =
      TauCeti.Probability.multinomialMeasure m (uniformStdSimplex n) := by
  have hmeas_eq : (randomSalvoPMF m n).toMeasure =
      Measure.pi
        (fun _ : Fin m ↦ TauCeti.Probability.categoricalMeasure (uniformStdSimplex n)) := by
    apply Measure.ext_of_singleton
    intro α
    rw [PMF.toMeasure_apply_singleton _ α (MeasurableSet.singleton α), randomSalvoPMF_apply]
    have hsing : ({α} : Set (Fin m → Fin n)) = Set.univ.pi (fun j : Fin m ↦ {α j}) := by
      ext β
      simp [funext_iff]
    rw [hsing, Measure.pi_pi]
    simp only [TauCeti.Probability.categoricalMeasure_singleton, weights_uniformStdSimplex_apply,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr (NeZero.ne n)), ENNReal.coe_natCast, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]
  have hsc : (shotCounts : (Fin m → Fin n) → (Fin n → ℕ)) =
      fun α i ↦ (Finset.univ.filter fun j ↦ α j = i).card :=
    rfl
  rw [hmeas_eq, hsc]
  simpa only [Fintype.card_fin] using
    TauCeti.Probability.map_card_filter_pi_categoricalMeasure (J := Fin m) (uniformStdSimplex n)

end Assignments

/-! ### 3. Joint Salvo Outcome Law, Missed-Threat Indicators, and Bochner Expectations -/

section OutcomesAndExpectations

/-- Indicator $X_i \in \{0, 1\}$ that threat $i \in \mathrm{Fin}\,n$ penetrates the interceptor
defense under assignment $\alpha$ and hit vector $h$: equals $1$ if every interceptor assigned to
threat $i$ misses, and $0$ otherwise. -/
def threatMissedInd {m n : ℕ} (α : Fin m → Fin n) (h : Fin m → Bool) (i : Fin n) : ℕ :=
  if ∀ j : Fin m, α j = i → h j = false then 1 else 0

/-- Definitional unfolding of `ProbabilityTheory.threatMissedInd`. -/
lemma threatMissedInd_def {m n : ℕ} (α : Fin m → Fin n) (h : Fin m → Bool) (i : Fin n) :
    threatMissedInd α h i = if ∀ j : Fin m, α j = i → h j = false then 1 else 0 :=
  rfl

/-- `threatMissedInd α h i` equals $1$ if and only if every interceptor assigned to threat $i$
misses (`false`). -/
@[simp, grind =]
lemma threatMissedInd_eq_one_iff {m n : ℕ} {α : Fin m → Fin n} {h : Fin m → Bool} {i : Fin n} :
    threatMissedInd α h i = 1 ↔ ∀ j : Fin m, α j = i → h j = false := by
  rw [threatMissedInd_def]
  split_ifs with hall
  · exact iff_of_true rfl hall
  · exact iff_of_false not_false hall

/-- `threatMissedInd α h i` equals $0$ if and only if at least one interceptor assigned to threat
$i$ hits (`true`). -/
@[simp, grind =]
lemma threatMissedInd_eq_zero_iff {m n : ℕ} {α : Fin m → Fin n} {h : Fin m → Bool} {i : Fin n} :
    threatMissedInd α h i = 0 ↔ ∃ j : Fin m, α j = i ∧ h j = true := by
  rw [threatMissedInd_def]
  split_ifs with hall
  · refine iff_of_false not_false ?_
    rintro ⟨j, hj, htrue⟩
    exact Bool.false_ne_true ((hall j hj).symm.trans htrue)
  · refine iff_of_true rfl ?_
    push Not at hall
    obtain ⟨j, hj, hne⟩ := hall
    exact ⟨j, hj, Bool.eq_true_of_ne_false hne⟩

/-- Every missed-threat indicator `threatMissedInd α h i` is bounded above by $1$. -/
lemma threatMissedInd_le_one {m n : ℕ} (α : Fin m → Fin n) (h : Fin m → Bool) (i : Fin n) :
    threatMissedInd α h i ≤ 1 := by
  rw [threatMissedInd_def]
  split_ifs <;> omega

/-- If no interceptors are assigned to threat $i$ (`shotCounts α i = 0`), then threat $i$ is
missed with certainty (`threatMissedInd α h i = 1`) for every hit vector $h$. -/
theorem threatMissedInd_eq_one_of_shotCounts_eq_zero {m n : ℕ} {α : Fin m → Fin n}
    (h : Fin m → Bool) {i : Fin n} (hi : shotCounts α i = 0) :
    threatMissedInd α h i = 1 := by
  rw [threatMissedInd_eq_one_iff]
  rw [shotCounts_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hi
  exact fun j hj ↦ absurd hj (hi (Finset.mem_univ j))

/-- Total number of missed threats $X_S = \sum_{i=1}^n X_i$ under assignment $\alpha$ and hit
outcome profile $h$. -/
def missedThreatsCount {m n : ℕ} (α : Fin m → Fin n) (h : Fin m → Bool) : ℕ :=
  ∑ i : Fin n, threatMissedInd α h i

/-- Definitional unfolding of `ProbabilityTheory.missedThreatsCount`. -/
lemma missedThreatsCount_def {m n : ℕ} (α : Fin m → Fin n) (h : Fin m → Bool) :
    missedThreatsCount α h = ∑ i : Fin n, threatMissedInd α h i :=
  rfl

/-- The total number of missed threats never exceeds the total number of threats $n$. -/
theorem missedThreatsCount_le {m n : ℕ} (α : Fin m → Fin n) (h : Fin m → Bool) :
    missedThreatsCount α h ≤ n := by
  rw [missedThreatsCount_def]
  calc
    ∑ i : Fin n, threatMissedInd α h i ≤ ∑ _i : Fin n, 1 :=
      Finset.sum_le_sum fun i _ ↦ threatMissedInd_le_one α h i
    _ = n := by simp

private lemma sum_salvoHitsPMF_all_false_on_finset {m : ℕ} (S : Finset (Fin m)) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ h : Fin m → Bool, if ∀ j ∈ S, h j = false then (salvoHitsPMF m p h).toReal else 0) =
      (1 - p) ^ S.card := by
  classical
  let g : Fin m → Bool → ℝ := fun j b ↦
    if j ∈ S ∧ b = true then 0 else (bernoulliHitPMF p b).toReal
  have hprod : ∀ h : Fin m → Bool,
      (if ∀ j ∈ S, h j = false then (salvoHitsPMF m p h).toReal else 0) =
        ∏ j : Fin m, g j (h j) := by
    intro h
    split_ifs with hall
    · rw [toReal_salvoHitsPMF_apply]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [g]
      split_ifs with hc
      · exact absurd (hall j hc.1 ▸ hc.2) Bool.false_ne_true
      · rfl
    · push Not at hall
      obtain ⟨j₀, hj₀S, hj₀⟩ := hall
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      simp [g, hj₀S, Bool.eq_true_of_ne_false hj₀]
  simp_rw [hprod]
  rw [← Fintype.prod_sum]
  have hfactor : ∀ j : Fin m, (∑ b : Bool, g j b) = if j ∈ S then 1 - p else 1 := by
    intro j
    rw [Fintype.sum_bool]
    by_cases hj : j ∈ S <;>
      simp [g, hj, toReal_bernoulliHitPMF_true hp0 hp1, toReal_bernoulliHitPMF_false hp0 hp1]
  simp_rw [hfactor]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, Finset.filter_univ_mem]

/-- Under a fixed assignment $\alpha$ and hit probability $p \in [0, 1]$, the probability that
threat $i$ is missed (`threatMissedInd α h i = 1`) equals $(1 - p)^{m_i}$. -/
theorem toReal_map_threatMissedInd_one {m n : ℕ} (α : Fin m → Fin n) (i : Fin n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (((salvoHitsPMF m p).map fun h ↦ threatMissedInd α h i) 1).toReal =
      (1 - p) ^ shotCounts α i := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun h _ ↦ by
      split_ifs
      exacts [(salvoHitsPMF m p).apply_ne_top h, ENNReal.zero_ne_top]]
  refine (Finset.sum_congr rfl fun h _ ↦ ?_).trans
    (sum_salvoHitsPMF_all_false_on_finset _ hp0 hp1)
  rw [threatMissedInd_def]
  grind [ENNReal.toReal_zero]

/-- Under a fixed assignment $\alpha$ and hit probability $p \in [0, 1]$, the probability that
threat $i$ is neutralized (`threatMissedInd α h i = 0`) equals $1 - (1 - p)^{m_i}$. -/
theorem toReal_map_threatMissedInd_zero {m n : ℕ} (α : Fin m → Fin n) (i : Fin n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (((salvoHitsPMF m p).map fun h ↦ threatMissedInd α h i) 0).toReal =
      1 - (1 - p) ^ shotCounts α i := by
  have h01 :
      (((salvoHitsPMF m p).map fun h ↦ threatMissedInd α h i) 0).toReal +
        (((salvoHitsPMF m p).map fun h ↦ threatMissedInd α h i) 1).toReal = 1 := by
    rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype,
      ENNReal.toReal_sum fun h _ ↦ by
        split_ifs
        exacts [(salvoHitsPMF m p).apply_ne_top h, ENNReal.zero_ne_top],
      ENNReal.toReal_sum fun h _ ↦ by
        split_ifs
        exacts [(salvoHitsPMF m p).apply_ne_top h, ENNReal.zero_ne_top],
      ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun h _ ↦ ?_).trans (salvoHitsPMF m p).sum_toReal_eq_one
    rw [threatMissedInd_def]
    grind [ENNReal.toReal_zero]
  linarith [toReal_map_threatMissedInd_one α i hp0 hp1]

/-- Joint salvo outcome probability mass function on `(Fin m → Fin n) × (Fin m → Bool)` induced by
a salvo assignment strategy $\sigma$ and independent interceptor hits with parameter $p$. -/
noncomputable def salvoOutcomePMF {m n : ℕ} (σ : PMF (Fin m → Fin n)) (p : ℝ) :
    PMF ((Fin m → Fin n) × (Fin m → Bool)) :=
  σ.bind fun α ↦ (salvoHitsPMF m p).map fun h ↦ (α, h)

/-- Definitional unfolding of `ProbabilityTheory.salvoOutcomePMF`. -/
lemma salvoOutcomePMF_def {m n : ℕ} (σ : PMF (Fin m → Fin n)) (p : ℝ) :
    salvoOutcomePMF σ p = σ.bind fun α ↦ (salvoHitsPMF m p).map fun h ↦ (α, h) :=
  rfl

/-- Pointwise mass of `salvoOutcomePMF σ p` at a pair $(\alpha, h)$. -/
@[simp, grind =]
lemma salvoOutcomePMF_apply {m n : ℕ} (σ : PMF (Fin m → Fin n)) (p : ℝ)
    (ω : (Fin m → Fin n) × (Fin m → Bool)) :
    salvoOutcomePMF σ p ω = σ ω.1 * salvoHitsPMF m p ω.2 := by
  classical
  rw [salvoOutcomePMF_def, PMF.bind_apply, tsum_eq_single ω.1]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single ω.2]
    · simp
    · intro h' hh'
      split_ifs with heq
      · exact absurd (congrArg Prod.snd heq).symm hh'
      · rfl
  · intro α' hα'
    suffices ((salvoHitsPMF m p).map (fun h ↦ (α', h))) ω = 0 by simp [this]
    rw [PMF.map_apply, tsum_fintype]
    refine Finset.sum_eq_zero fun h' _ ↦ ?_
    split_ifs with heq
    · exact absurd (congrArg Prod.fst heq).symm hα'
    · rfl

/-- Real point mass of `salvoOutcomePMF σ p` at a pair $(\alpha, h)$. -/
lemma toReal_salvoOutcomePMF_apply {m n : ℕ} (σ : PMF (Fin m → Fin n)) (p : ℝ)
    (ω : (Fin m → Fin n) × (Fin m → Bool)) :
    (salvoOutcomePMF σ p ω).toReal = (σ ω.1).toReal * (salvoHitsPMF m p ω.2).toReal := by
  rw [salvoOutcomePMF_apply, ENNReal.toReal_mul]

/-- Expected number of missed threats $\mathsf{E}[X_\sigma]$ under any salvo assignment strategy
$\sigma : \mathrm{PMF}(\mathrm{Fin}\,m \to \mathrm{Fin}\,n)$, defined as the Bochner integral of
`missedThreatsCount` against `(salvoOutcomePMF σ p).toMeasure`. -/
noncomputable def expectedMissed {m n : ℕ} (σ : PMF (Fin m → Fin n)) (p : ℝ) : ℝ :=
  ∫ ω, (missedThreatsCount ω.1 ω.2 : ℝ) ∂(salvoOutcomePMF σ p).toMeasure

/-- Definitional unfolding of `ProbabilityTheory.expectedMissed`. -/
lemma expectedMissed_def {m n : ℕ} (σ : PMF (Fin m → Fin n)) (p : ℝ) :
    expectedMissed σ p =
      ∫ ω, (missedThreatsCount ω.1 ω.2 : ℝ) ∂(salvoOutcomePMF σ p).toMeasure :=
  rfl

/-- For any salvo strategy $\sigma$ and $p \in [0, 1]$, the expected number of missed threats
decomposes as $\sum_\alpha \sigma(\alpha) \sum_{i=1}^n (1 - p)^{m_i(\alpha)}$. -/
theorem expectedMissed_eq_sum {m n : ℕ} (σ : PMF (Fin m → Fin n)) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expectedMissed σ p =
      ∑ α : Fin m → Fin n, (σ α).toReal * ∑ i : Fin n, (1 - p) ^ shotCounts α i := by
  rw [expectedMissed_def, PMF.integral_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hinner :
      (∑ h : Fin m → Bool, (salvoHitsPMF m p h).toReal * (missedThreatsCount α h : ℝ)) =
        ∑ i : Fin n, (1 - p) ^ shotCounts α i := by
    simp only [missedThreatsCount_def, Nat.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm : ∀ h : Fin m → Bool,
        (salvoHitsPMF m p h).toReal * (threatMissedInd α h i : ℝ) =
          if ∀ j ∈ Finset.univ.filter (fun j : Fin m ↦ α j = i), h j = false then
            (salvoHitsPMF m p h).toReal
          else 0 := by
      intro h
      simp only [threatMissedInd_def, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> simp
    simp_rw [hterm]
    exact sum_salvoHitsPMF_all_false_on_finset _ hp0 hp1
  rw [← hinner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [toReal_salvoOutcomePMF_apply, smul_eq_mul, mul_assoc]

/-- Under a deterministic assignment $\alpha : \mathrm{Fin}\,m \to \mathrm{Fin}\,n$ and hit
probability $p \in [0, 1]$, the expected number of missed threats equals
$\sum_{i=1}^n (1 - p)^{m_i(\alpha)}$. -/
theorem expectedMissed_pure {m n : ℕ} (α : Fin m → Fin n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expectedMissed (PMF.pure α) p = ∑ i : Fin n, (1 - p) ^ shotCounts α i := by
  classical
  rw [expectedMissed_eq_sum (PMF.pure α) hp0 hp1, Finset.sum_eq_single α]
  · simp
  · intro β _ hβ
    simp [PMF.pure_apply, hβ]
  · simp

end OutcomesAndExpectations

/-! ### 4. Laws and Expectations of $X_A$ and $X_B$, Closed Forms, and Efficiency Gain $D$ -/

section StrategyLawsAndMeans

/-- Probability mass function of the number of missed threats $X_A$ on $\mathbb{N}$ under Strategy
A (`evenSalvoPMF m n` for $n > 0$, and point mass at $0$ when $n = 0$). -/
noncomputable def missedLawA (m n : ℕ) (p : ℝ) : PMF ℕ :=
  if hn : 0 < n then
    let _ : NeZero n := ⟨hn.ne'⟩
    (salvoOutcomePMF (evenSalvoPMF m n) p).map (fun ω ↦ missedThreatsCount ω.1 ω.2)
  else
    PMF.pure 0

/-- Definitional unfolding of `ProbabilityTheory.missedLawA`. -/
lemma missedLawA_def (m n : ℕ) (p : ℝ) :
    missedLawA m n p =
      if hn : 0 < n then
        let _ : NeZero n := ⟨hn.ne'⟩
        (salvoOutcomePMF (evenSalvoPMF m n) p).map (fun ω ↦ missedThreatsCount ω.1 ω.2)
      else
        PMF.pure 0 :=
  rfl

/-- Probability mass function of the number of missed threats $X_B$ on $\mathbb{N}$ under Strategy
B (`randomSalvoPMF m n` for $n > 0$, and point mass at $0$ when $n = 0$). -/
noncomputable def missedLawB (m n : ℕ) (p : ℝ) : PMF ℕ :=
  if hn : 0 < n then
    let _ : NeZero n := ⟨hn.ne'⟩
    (salvoOutcomePMF (randomSalvoPMF m n) p).map (fun ω ↦ missedThreatsCount ω.1 ω.2)
  else
    PMF.pure 0

/-- Definitional unfolding of `ProbabilityTheory.missedLawB`. -/
lemma missedLawB_def (m n : ℕ) (p : ℝ) :
    missedLawB m n p =
      if hn : 0 < n then
        let _ : NeZero n := ⟨hn.ne'⟩
        (salvoOutcomePMF (randomSalvoPMF m n) p).map (fun ω ↦ missedThreatsCount ω.1 ω.2)
      else
        PMF.pure 0 :=
  rfl

/-- Expected number of missed threats $\mathsf{E}[X_A]$ under Strategy A, defined as the Bochner
integral of $x \mapsto (x : \mathbb{R})$ against `(missedLawA m n p).toMeasure`. -/
noncomputable def expectedMissedA (m n : ℕ) (p : ℝ) : ℝ :=
  ∫ x : ℕ, (x : ℝ) ∂(missedLawA m n p).toMeasure

/-- Definitional unfolding of `ProbabilityTheory.expectedMissedA`. -/
lemma expectedMissedA_def (m n : ℕ) (p : ℝ) :
    expectedMissedA m n p = ∫ x : ℕ, (x : ℝ) ∂(missedLawA m n p).toMeasure :=
  rfl

/-- Expected number of missed threats $\mathsf{E}[X_B]$ under Strategy B, defined as the Bochner
integral of $x \mapsto (x : \mathbb{R})$ against `(missedLawB m n p).toMeasure`. -/
noncomputable def expectedMissedB (m n : ℕ) (p : ℝ) : ℝ :=
  ∫ x : ℕ, (x : ℝ) ∂(missedLawB m n p).toMeasure

/-- Definitional unfolding of `ProbabilityTheory.expectedMissedB`. -/
lemma expectedMissedB_def (m n : ℕ) (p : ℝ) :
    expectedMissedB m n p = ∫ x : ℕ, (x : ℝ) ∂(missedLawB m n p).toMeasure :=
  rfl

private lemma integral_map_missedThreatsCount {m n : ℕ} (σ : PMF (Fin m → Fin n)) (p : ℝ) :
    (∫ x : ℕ, (x : ℝ) ∂((salvoOutcomePMF σ p).map
      (fun ω ↦ missedThreatsCount ω.1 ω.2)).toMeasure) = expectedMissed σ p := by
  let f : (Fin m → Fin n) × (Fin m → Bool) → ℕ := fun ω ↦ missedThreatsCount ω.1 ω.2
  have hf : Measurable f := measurable_of_finite f
  rw [← PMF.toMeasure_map f (salvoOutcomePMF σ p) hf,
    integral_map hf.aemeasurable (measurable_of_countable _).aestronglyMeasurable,
    expectedMissed_def]

/-- For nonzero threat count `[NeZero n]`, `expectedMissedA m n p` agrees with
`expectedMissed (evenSalvoPMF m n) p`. -/
theorem expectedMissedA_eq_expectedMissed_evenSalvoPMF (m n : ℕ) [NeZero n] (p : ℝ) :
    expectedMissedA m n p = expectedMissed (evenSalvoPMF m n) p := by
  rw [expectedMissedA_def, missedLawA_def]
  split_ifs with hn
  · have hinst : (⟨hn.ne'⟩ : NeZero n) = ‹NeZero n› := Subsingleton.elim _ _
    dsimp only
    rw [hinst]
    exact integral_map_missedThreatsCount (evenSalvoPMF m n) p
  · exact absurd (NeZero.pos n) hn

/-- For nonzero threat count `[NeZero n]`, `expectedMissedB m n p` agrees with
`expectedMissed (randomSalvoPMF m n) p`. -/
theorem expectedMissedB_eq_expectedMissed_randomSalvoPMF (m n : ℕ) [NeZero n] (p : ℝ) :
    expectedMissedB m n p = expectedMissed (randomSalvoPMF m n) p := by
  rw [expectedMissedB_def, missedLawB_def]
  split_ifs with hn
  · have hinst : (⟨hn.ne'⟩ : NeZero n) = ‹NeZero n› := Subsingleton.elim _ _
    dsimp only
    rw [hinst]
    exact integral_map_missedThreatsCount (randomSalvoPMF m n) p
  · exact absurd (NeZero.pos n) hn

/-- For $n \ge 1$ and $p \in [0, 1]$, the expected number of missed threats under Strategy A equals
$\sum_{i \in \mathrm{Fin}\,n} (1 - p)^{\mathrm{balancedFinTuple}(n, m)_i}$. -/
theorem expectedMissedA_eq_sum_balancedFinTuple {m n : ℕ} {p : ℝ} (hn : 1 ≤ n)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expectedMissedA m n p = ∑ i : Fin n, (1 - p) ^ balancedFinTuple n m i := by
  let _ : NeZero n := ⟨by omega⟩
  rw [expectedMissedA_eq_expectedMissed_evenSalvoPMF, evenSalvoPMF_def,
    expectedMissed_pure _ hp0 hp1, shotCounts_evenAssignment]

/-- Closed-form quotient–remainder formula for $\mathsf{E}[X_A]$ for all $m \in \mathbb{N}$,
$n \ge 1$, and $p \in [0, 1]$:
$\mathsf{E}[X_A] = (n - (m \bmod n))(1 - p)^{\lfloor m / n \rfloor}
  + (m \bmod n)(1 - p)^{\lfloor m / n \rfloor + 1}$. -/
theorem expectedMissedA_eq_div_mod {m n : ℕ} {p : ℝ} (hn : 1 ≤ n)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expectedMissedA m n p =
      ((n - m % n : ℕ) : ℝ) * (1 - p) ^ (m / n) + ((m % n : ℕ) : ℝ) * (1 - p) ^ (m / n + 1) := by
  rw [expectedMissedA_eq_sum_balancedFinTuple hn hp0 hp1]
  have hterm : ∀ i : Fin n,
      (1 - p) ^ balancedFinTuple n m i =
        if i.1 < m % n then (1 - p) ^ (m / n + 1) else (1 - p) ^ (m / n) := by
    intro i
    rw [balancedFinTuple_apply]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hmod : m % n < n := Nat.mod_lt m hn
  have hcard_lt : (Finset.univ.filter fun i : Fin n ↦ i.1 < m % n).card = m % n := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (m % n)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun b _ ↦ ⟨⟨b.1, lt_trans b.2 hmod⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
  have hcompl :
      (Finset.univ.filter fun i : Fin n ↦ ¬ i.1 < m % n) =
        (Finset.univ.filter fun i : Fin n ↦ i.1 < m % n)ᶜ := by
    ext i
    simp
  rw [hcompl, Finset.card_compl, Fintype.card_fin, hcard_lt, add_comm]

/-- Closed-form formula for $\mathsf{E}[X_A]$ when $m = nk + r$ with $k \ge 1$, $0 \le r < n$, and
$0 < p < 1$: $\mathsf{E}[X_A] = (n - r)(1 - p)^k + r(1 - p)^{k + 1}$. -/
theorem expectedMissedA_eq_of_div_mod {m n k r : ℕ} {p : ℝ} (hm : m = n * k + r)
    (hk : 1 ≤ k) (hr : r < n) (hp0 : 0 < p) (hp1 : p < 1) :
    expectedMissedA m n p = ((n : ℝ) - (r : ℝ)) * (1 - p) ^ k + (r : ℝ) * (1 - p) ^ (k + 1) := by
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hr
  have hk_succ : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hdiv : m / n = k - 1 + 1 := by
    rw [hk_succ, hm, add_comm, Nat.add_mul_div_left r k hn_pos, Nat.div_eq_of_lt hr, zero_add]
  have hmod : m % n = r := by
    rw [hm, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  rw [expectedMissedA_eq_div_mod hn_pos hp0.le hp1.le, hdiv, hk_succ, hmod, Nat.cast_sub hr.le]

/-- Closed-form formula for $\mathsf{E}[X_B]$ for all $m \in \mathbb{N}$, $n \ge 1$, and
$p \in [0, 1]$: $\mathsf{E}[X_B] = n (1 - p / n)^m$. -/
theorem expectedMissedB_eq {m n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expectedMissedB m n p = (n : ℝ) * (1 - p / (n : ℝ)) ^ m := by
  let _ : NeZero n := ⟨by omega⟩
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [expectedMissedB_eq_expectedMissed_randomSalvoPMF,
    expectedMissed_eq_sum (randomSalvoPMF m n) hp0 hp1]
  simp_rw [toReal_randomSalvoPMF_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hthreat : ∀ i : Fin n,
      (∑ α : Fin m → Fin n, ((n : ℝ) ^ m)⁻¹ * (1 - p) ^ shotCounts α i) =
        (1 - p / (n : ℝ)) ^ m := by
    intro i
    rw [← Finset.mul_sum]
    have hpow : ∀ α : Fin m → Fin n,
        (1 - p) ^ shotCounts α i = ∏ j : Fin m, (if α j = i then 1 - p else 1) := by
      intro α
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, shotCounts_apply]
    simp_rw [hpow]
    rw [← Fintype.prod_sum (fun (_ : Fin m) (t : Fin n) ↦ if t = i then (1 - p : ℝ) else 1)]
    have hinner : (∑ t : Fin n, if t = i then (1 - p : ℝ) else 1) = (n : ℝ) - p := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have herase :
          (∑ t ∈ Finset.univ.erase i, if t = i then (1 - p : ℝ) else 1) =
            ((n - 1 : ℕ) : ℝ) := by
        rw [Finset.sum_congr rfl fun t ht ↦ by
          split_ifs with hti
          · exact absurd hti (Finset.mem_erase.mp ht).1
          · rfl]
        simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
      rw [herase, Nat.cast_sub hn]
      ring
    simp_rw [hinner]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_mul_eq_div, ← div_pow]
    congr 1
    field_simp [hn_ne]
  simp_rw [hthreat]
  simp

/-- Per-threat efficiency gain $D = \mathsf{E}[X_B] / n - \mathsf{E}[X_A] / n$ of Strategy A over
Strategy B. -/
noncomputable def efficiencyGain (m n : ℕ) (p : ℝ) : ℝ :=
  expectedMissedB m n p / (n : ℝ) - expectedMissedA m n p / (n : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.efficiencyGain`. -/
lemma efficiencyGain_def (m n : ℕ) (p : ℝ) :
    efficiencyGain m n p = expectedMissedB m n p / (n : ℝ) - expectedMissedA m n p / (n : ℝ) :=
  rfl

/-- For $n \ge 1$ and $p \in [0, 1]$, the normalized mean number of missed threats per threat under
Strategy A lies in $[0, 1]$. -/
theorem expectedMissedA_div_mem_Icc {m n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ expectedMissedA m n p / (n : ℝ) ∧ expectedMissedA m n p / (n : ℝ) ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [expectedMissedA_eq_sum_balancedFinTuple hn hp0 hp1]
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h1p1 : 1 - p ≤ 1 := by linarith
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ pow_nonneg h1p0 _) hn_pos.le,
    (div_le_one hn_pos).mpr ?_⟩
  calc
    (∑ i : Fin n, (1 - p) ^ balancedFinTuple n m i) ≤ ∑ _i : Fin n, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ pow_le_one₀ h1p0 h1p1
    _ = (n : ℝ) := by simp

/-- For $n \ge 1$ and $p \in [0, 1]$, the normalized mean number of missed threats per threat under
Strategy B lies in $[0, 1]$. -/
theorem expectedMissedB_div_mem_Icc {m n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ expectedMissedB m n p / (n : ℝ) ∧ expectedMissedB m n p / (n : ℝ) ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  rw [expectedMissedB_eq hn hp0 hp1, mul_div_cancel_left₀ _ hn_pos.ne']
  have hpn_nonneg : 0 ≤ p / (n : ℝ) := div_nonneg hp0 hn_pos.le
  have hpn_le_one : p / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (hp1.trans hn1)
  exact ⟨pow_nonneg (sub_nonneg.mpr hpn_le_one) m,
    pow_le_one₀ (sub_nonneg.mpr hpn_le_one) (sub_le_self 1 hpn_nonneg)⟩

end StrategyLawsAndMeans

end Papers.arxiv_2608_31143
