module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Labouriau, "Markov Properties of
   $k$-Record Processes via Order Statistics", arXiv:2607.11283v2,
   https://arxiv.org/abs/2607.11283. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Disintegration
public import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# Preliminaries, Order-Statistic Processes, Update Mechanism, and Record Times

This module formalizes Section 2 (`\label{sec:preliminaries}`), the deterministic update
mechanism and Lemma 3.1 (`\label{lem:psi-measurable}`) of Section 3.1
(`\label{subsec:vector-process}`), the record-time definitions and remarks of Sections 4.1–4.2
(`\label{subsec:type2-k-record-times}`, `\label{subsec:record-times-Un}`), and the transformed
distribution functions $F_x$ and $F_{1:k}$ from Sections 3.2 and 6.1 of Rodrigo Labouriau,
*Markov Properties of $k$-Record Processes via Order Statistics* (`arXiv:2607.11283v2`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open PaperLib.ProbabilityTheory (seqOrderStatistic seqOrderStatistic_of_mem
  measurable_seqOrderStatistic sortTuple_apply monotone_sortTuple)
open scoped ENNReal Topology Finset

namespace Papers.arxiv_2607_11283

/-! ### 1. State Space $\mathcal{E}_k$ and Running Upper Order Statistics -/

/-- The ordered chamber
$\mathcal{E}_k = \{(y_1, \dots, y_k) \in \mathbb{R}^k : y_1 \le \cdots \le y_k\}$
as a subset of `Fin k → ℝ` (Section 3.1). -/
def orderedChamber (k : ℕ) : Set (Fin k → ℝ) :=
  {y : Fin k → ℝ | Monotone y}

theorem orderedChamber_def (k : ℕ) :
    orderedChamber k = {y : Fin k → ℝ | Monotone y} := by rfl

@[simp]
theorem mem_orderedChamber_iff {k : ℕ} {y : Fin k → ℝ} :
    y ∈ orderedChamber k ↔ Monotone y := by rfl

/-- The ordered state space
$\mathcal{E}_k = \{(y_1, \dots, y_k) \in \mathbb{R}^k : y_1 \le \cdots \le y_k\}$
as a subtype of `Fin k → ℝ` endowed with the Borel $\sigma$-algebra inherited from $\mathbb{R}^k$
(Section 3.1). -/
abbrev OrderedTuple (k : ℕ) : Type :=
  {y : Fin k → ℝ // Monotone y}

/-- The running $k$-th largest observation $U_n = X_{n-k+1:n}$ among the first $n$ observations
$X_0, \dots, X_{n-1}$ (Section 2 and Section 3.2). -/
noncomputable def runningKthOrderStat {Ω : Type*} (X : ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω) : ℝ :=
  seqOrderStatistic (fun j ↦ X j ω) n (n - k + 1)

theorem runningKthOrderStat_def {Ω : Type*} (X : ℕ → Ω → ℝ) (k n : ℕ) :
    runningKthOrderStat X k n = fun ω ↦ seqOrderStatistic (fun j ↦ X j ω) n (n - k + 1) := by
  rfl

@[simp]
theorem runningKthOrderStat_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω) :
    runningKthOrderStat X k n ω = seqOrderStatistic (fun j ↦ X j ω) n (n - k + 1) := by
  rfl

/-- For $1 \le k \le n$, $U_n = X_{n-k+1:n}$ coincides with the canonical upstream carrier
`ProbabilityTheory.thresholdOrderStat X n (k - 1)`. -/
theorem runningKthOrderStat_eq_thresholdOrderStat {Ω : Type*} (X : ℕ → Ω → ℝ)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (ω : Ω) :
    runningKthOrderStat X k n ω = thresholdOrderStat X n (k - 1) ω := by
  rw [runningKthOrderStat_apply, thresholdOrderStat_apply]
  congr 1
  omega

/-- For $1 \le k \le n$, $U_n = X_{n-k+1:n}$ equals `TauCeti.orderStatistic ⟨n - k, _⟩` of the
prefix sample `(X 0 ω, …, X (n - 1) ω)`. -/
theorem runningKthOrderStat_eq_orderStatistic {Ω : Type*} (X : ℕ → Ω → ℝ)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (ω : Ω) :
    runningKthOrderStat X k n ω =
      TauCeti.orderStatistic ⟨n - k, by omega⟩ (fun j : Fin n ↦ X j ω) := by
  rw [runningKthOrderStat_apply, seqOrderStatistic_of_mem _ ⟨by omega, by omega⟩]
  congr 1

@[fun_prop]
theorem measurable_runningKthOrderStat {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (k n : ℕ) :
    Measurable (runningKthOrderStat X k n) :=
  (measurable_seqOrderStatistic n (n - k + 1)).comp (measurable_pi_iff.mpr hX)

/-- The vector process $Y_n = (X_{n-k+1:n}, \dots, X_{n:n})$ of the largest $k$ order statistics
among the first $n$ observations, taking values in $\mathbb{R}^k$ (`Fin k → ℝ`) (Section 3.1). -/
noncomputable def upperOrderStatVec {Ω : Type*} (X : ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω) : Fin k → ℝ :=
  upperOrderStats X n k ω

theorem upperOrderStatVec_def {Ω : Type*} (X : ℕ → Ω → ℝ) (k n : ℕ) :
    upperOrderStatVec X k n = upperOrderStats X n k := by rfl

@[simp]
theorem upperOrderStatVec_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω) (i : Fin k) :
    upperOrderStatVec X k n ω i = seqOrderStatistic (fun j ↦ X j ω) n (n - k + 1 + i.1) := by
  rw [upperOrderStatVec_def, upperOrderStats_apply]

theorem upperOrderStatVec_eq_orderStatistic {Ω : Type*} (X : ℕ → Ω → ℝ)
    {k n : ℕ} (hkn : k ≤ n) (ω : Ω) (i : Fin k) :
    upperOrderStatVec X k n ω i =
      TauCeti.orderStatistic ⟨n - k + i.1, by omega⟩ (fun j : Fin n ↦ X j ω) :=
  upperOrderStats_eq_orderStatistic X hkn ω i

theorem upperOrderStatVec_zero {Ω : Type*} (X : ℕ → Ω → ℝ)
    {k n : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    upperOrderStatVec X k n ω ⟨0, hk⟩ = runningKthOrderStat X k n ω := by
  simp [upperOrderStatVec_apply, runningKthOrderStat_apply]

theorem monotone_upperOrderStatVec {Ω : Type*} (X : ℕ → Ω → ℝ)
    {k n : ℕ} (hkn : k ≤ n) (ω : Ω) :
    Monotone (upperOrderStatVec X k n ω) :=
  monotone_upperOrderStats X hkn ω

theorem upperOrderStatVec_mem_orderedChamber {Ω : Type*} (X : ℕ → Ω → ℝ)
    {k n : ℕ} (hkn : k ≤ n) (ω : Ω) :
    upperOrderStatVec X k n ω ∈ orderedChamber k :=
  monotone_upperOrderStatVec X hkn ω

@[fun_prop]
theorem measurable_upperOrderStatVec {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (k n : ℕ) :
    Measurable (upperOrderStatVec X k n) :=
  measurable_upperOrderStats hX n k

/-- The vector process $Y_n = (X_{n-k+1:n}, \dots, X_{n:n})$ viewed as a random element of the
ordered state space $\mathcal{E}_k = \text{OrderedTuple } k$ for $n \ge k$ (Section 3.1). -/
noncomputable def upperOrderStatElem {Ω : Type*} (X : ℕ → Ω → ℝ)
    (k n : ℕ) (hkn : k ≤ n) (ω : Ω) : OrderedTuple k :=
  ⟨upperOrderStatVec X k n ω, monotone_upperOrderStatVec X hkn ω⟩

@[simp]
theorem coe_upperOrderStatElem {Ω : Type*} (X : ℕ → Ω → ℝ)
    (k n : ℕ) (hkn : k ≤ n) (ω : Ω) :
    (upperOrderStatElem X k n hkn ω : Fin k → ℝ) = upperOrderStatVec X k n ω := by rfl

@[fun_prop]
theorem measurable_upperOrderStatElem {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (k n : ℕ) (hkn : k ≤ n) :
    Measurable (upperOrderStatElem X k n hkn) :=
  (measurable_upperOrderStatVec hX k n).subtype_mk

/-- The vector $(X_{n-k+2:n}, \dots, X_{n:n}) \in \mathbb{R}^{k-1}$ of the $k - 1$ order statistics
strictly above $U_n = X_{n-k+1:n}$ (Section 3.2, Lemmas 3.4 and 3.5). -/
noncomputable def strictlyUpperOrderStatVec {Ω : Type*} (X : ℕ → Ω → ℝ)
    (k n : ℕ) (ω : Ω) : Fin (k - 1) → ℝ :=
  upperOrderStats X n (k - 1) ω

theorem strictlyUpperOrderStatVec_def {Ω : Type*} (X : ℕ → Ω → ℝ) (k n : ℕ) :
    strictlyUpperOrderStatVec X k n = upperOrderStats X n (k - 1) := by rfl

@[simp]
theorem strictlyUpperOrderStatVec_apply {Ω : Type*} (X : ℕ → Ω → ℝ)
    (k n : ℕ) (ω : Ω) (i : Fin (k - 1)) :
    strictlyUpperOrderStatVec X k n ω i =
      seqOrderStatistic (fun j ↦ X j ω) n (n - (k - 1) + 1 + i.1) := by
  rw [strictlyUpperOrderStatVec_def, upperOrderStats_apply]

theorem strictlyUpperOrderStatVec_eq_upperOrderStatVec_succ {Ω : Type*} (X : ℕ → Ω → ℝ)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (ω : Ω) (i : Fin (k - 1)) :
    strictlyUpperOrderStatVec X k n ω i =
      upperOrderStatVec X k n ω ⟨i.1 + 1, by omega⟩ := by
  have hi : i.1 < k - 1 := i.isLt
  rw [strictlyUpperOrderStatVec_apply, upperOrderStatVec_apply]
  congr 1
  dsimp
  omega

theorem strictlyUpperOrderStatVec_eq_orderStatistic {Ω : Type*} (X : ℕ → Ω → ℝ)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (ω : Ω) (i : Fin (k - 1)) :
    strictlyUpperOrderStatVec X k n ω i =
      TauCeti.orderStatistic ⟨n - k + 1 + i.1, by omega⟩ (fun j : Fin n ↦ X j ω) := by
  rw [strictlyUpperOrderStatVec_eq_upperOrderStatVec_succ X hk hkn ω i,
    upperOrderStatVec_eq_orderStatistic X hkn ω]
  congr 1
  ext
  dsimp
  omega

@[fun_prop]
theorem measurable_strictlyUpperOrderStatVec {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (k n : ℕ) :
    Measurable (strictlyUpperOrderStatVec X k n) :=
  measurable_upperOrderStats hX n (k - 1)

/-! ### 2. The Deterministic Update Mapping $\psi_k$ and Recursion (Equation 1) -/

/-- The update mapping $\Phi_k : \mathbb{R}^k \times \mathbb{R} \to \mathbb{R}^k$ (Proposition 3.3)
that takes $y = (y_1, \dots, y_k) \in \mathbb{R}^k$ and $x \in \mathbb{R}$ and returns the $k$
largest elements $(z_2, \dots, z_{k+1})$ of the non-decreasing rearrangement $(z_1, \dots, z_{k+1})$
of $(y_1, \dots, y_k, x)$. -/
noncomputable def updateUpperVec (k : ℕ) (p : (Fin k → ℝ) × ℝ) : Fin k → ℝ :=
  fun i : Fin k ↦ TauCeti.orderStatistic i.succ (Fin.snoc p.1 p.2)

theorem updateUpperVec_def (k : ℕ) :
    updateUpperVec k =
      fun p : (Fin k → ℝ) × ℝ ↦ fun i : Fin k ↦
        TauCeti.orderStatistic i.succ (Fin.snoc p.1 p.2) := by rfl

@[simp]
theorem updateUpperVec_apply (k : ℕ) (p : (Fin k → ℝ) × ℝ) (i : Fin k) :
    updateUpperVec k p i = TauCeti.orderStatistic i.succ (Fin.snoc p.1 p.2) := by rfl

theorem monotone_updateUpperVec (k : ℕ) (p : (Fin k → ℝ) × ℝ) :
    Monotone (updateUpperVec k p) := by
  intro i j hij
  rw [updateUpperVec_apply, updateUpperVec_apply, ← sortTuple_apply, ← sortTuple_apply]
  exact monotone_sortTuple (k + 1) (Fin.snoc p.1 p.2) (Fin.succ_le_succ_iff.mpr hij)

/-- The update mapping $\psi_k : \mathcal{E}_k \times \mathbb{R} \to \mathcal{E}_k$ (Section 3.1,
lines 198–203) obtained by taking the $k$ largest elements of $\{y_1, \dots, y_k, x\}$ in
non-decreasing order. -/
noncomputable def psiUpdate (k : ℕ) (p : OrderedTuple k × ℝ) : OrderedTuple k :=
  ⟨updateUpperVec k (p.1.1, p.2), monotone_updateUpperVec k (p.1.1, p.2)⟩

theorem psiUpdate_def (k : ℕ) :
    psiUpdate k = fun p : OrderedTuple k × ℝ ↦
      ⟨updateUpperVec k (p.1.1, p.2), monotone_updateUpperVec k (p.1.1, p.2)⟩ := by rfl

@[simp]
theorem coe_psiUpdate (k : ℕ) (p : OrderedTuple k × ℝ) :
    (psiUpdate k p : Fin k → ℝ) = updateUpperVec k (p.1.1, p.2) := by rfl

@[fun_prop]
theorem measurable_updateUpperVec (k : ℕ) :
    Measurable (updateUpperVec k) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have hsnoc : Measurable (fun p : (Fin k → ℝ) × ℝ ↦ (Fin.snoc p.1 p.2 : Fin (k + 1) → ℝ)) := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    refine Fin.lastCases ?_ (fun r ↦ ?_) j
    · simp only [Fin.snoc_last]
      exact measurable_snd
    · simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply r).comp measurable_fst
  exact (TauCeti.measurable_orderStatistic i.succ).comp hsnoc

/-- **Lemma 3.1 (`\label{lem:psi-measurable}`)**:
The mapping $\psi_k : \mathcal{E}_k \times \mathbb{R} \to \mathcal{E}_k$ is Borel measurable. -/
@[fun_prop]
theorem measurable_psiUpdate (k : ℕ) :
    Measurable (psiUpdate k) := by
  have hpair : Measurable (fun p : OrderedTuple k × ℝ ↦ (p.1.1, p.2)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  exact ((measurable_updateUpperVec k).comp hpair).subtype_mk

private lemma card_filter_snoc_le {n : ℕ} (v : Fin n → ℝ) (x t : ℝ) :
    #{j | Fin.snoc (α := fun _ ↦ ℝ) v x j ≤ t} =
      #{j | v j ≤ t} + (if x ≤ t then 1 else 0) := by
  change (Finset.filter (fun j : Fin (n + 1) ↦ Fin.snoc (α := fun _ ↦ ℝ) v x j ≤ t)
    Finset.univ).card = _
  rw [Fin.univ_castSuccEmb, Finset.filter_cons, Fin.snoc_last]
  split_ifs with hlast
  · rw [Finset.card_cons, Finset.filter_map, Finset.card_map]
    simp only [Function.comp_def, Fin.coe_castSuccEmb, Fin.snoc_castSucc]
  · rw [Finset.filter_map, Finset.card_map]
    simp only [Function.comp_def, Fin.coe_castSuccEmb, Fin.snoc_castSucc, Nat.add_zero]

private lemma card_filter_orderStatistic_upper_le {n k : ℕ} (hkn : k ≤ n)
    (v : Fin n → ℝ) (t : ℝ) :
    #{i | TauCeti.orderStatistic ⟨n - k + (i : Fin k).1, by omega⟩ v ≤ t} =
      #{j | v j ≤ t} - (n - k) := by
  let w : Fin n → ℝ := fun r ↦ TauCeti.orderStatistic r v
  have hcard_w (r : Fin n) : w r ≤ t ↔ (r : ℕ) < #{j | v j ≤ t} :=
    TauCeti.orderStatistic_le_iff r v t
  let c := #{j | v j ≤ t}
  have hc_le : c ≤ n := by
    simpa [c] using Finset.card_le_univ (Finset.filter (fun j : Fin n ↦ v j ≤ t) Finset.univ)
  have hfilter_eq :
      Finset.filter (fun i : Fin k ↦ w ⟨n - k + i.1, by omega⟩ ≤ t) Finset.univ =
        Finset.filter (fun i : Fin k ↦ i.1 < c - (n - k)) Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcard_w]
    change n - k + i.1 < c ↔ i.1 < c - (n - k)
    omega
  change (Finset.filter (fun i : Fin k ↦ w ⟨n - k + i.1, by omega⟩ ≤ t) Finset.univ).card =
    c - (n - k)
  rw [hfilter_eq]
  have hlt_le : c - (n - k) ≤ k := by omega
  have hbij :
      (Finset.filter (fun i : Fin k ↦ i.1 < c - (n - k)) Finset.univ).card =
        (Finset.range (c - (n - k))).card := by
    refine Finset.card_bij (fun (i : Fin k) _ ↦ i.1) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro m hm
      rw [Finset.mem_range] at hm
      exact ⟨⟨m, by omega⟩, by simp [hm], rfl⟩
  rw [hbij, Finset.card_range]

/-- Deterministic tuple version of Equation (1) (`\label{eq:Yn-recursion}`):
retaining the $k$ largest order statistics of `Fin.snoc v x` coincides with applying
`updateUpperVec k` to the $k$ largest order statistics of `v` and the new observation `x`. -/
theorem orderStatistic_upper_snoc_eq_updateUpperVec {n k : ℕ} (hkn : k ≤ n)
    (v : Fin n → ℝ) (x : ℝ) (i : Fin k) :
    TauCeti.orderStatistic ⟨n + 1 - k + i.1, by omega⟩ (Fin.snoc v x) =
      updateUpperVec k
        (fun m : Fin k ↦ TauCeti.orderStatistic ⟨n - k + m.1, by omega⟩ v, x) i := by
  apply le_antisymm
  · rw [updateUpperVec_apply]
    by_contra hlt
    push Not at hlt
    set t := TauCeti.orderStatistic i.succ
      (Fin.snoc (fun m : Fin k ↦ TauCeti.orderStatistic ⟨n - k + m.1, by omega⟩ v) x)
    have ht1 := (TauCeti.orderStatistic_le_iff i.succ
      (Fin.snoc (fun m : Fin k ↦ TauCeti.orderStatistic ⟨n - k + m.1, by omega⟩ v) x) t).mp le_rfl
    have ht2 := mt (TauCeti.orderStatistic_le_iff
      ⟨n + 1 - k + i.1, by omega⟩ (Fin.snoc v x) t).mpr (not_le.mpr hlt)
    rw [card_filter_snoc_le, card_filter_orderStatistic_upper_le hkn v t] at ht1
    rw [card_filter_snoc_le] at ht2
    change i.1 + 1 < _ at ht1
    change ¬ (n + 1 - k + i.1 < _) at ht2
    split_ifs at ht1 ht2 with hxt <;> omega
  · rw [updateUpperVec_apply]
    by_contra hlt
    push Not at hlt
    set t := TauCeti.orderStatistic ⟨n + 1 - k + i.1, by omega⟩ (Fin.snoc v x)
    have ht1 := (TauCeti.orderStatistic_le_iff
      ⟨n + 1 - k + i.1, by omega⟩ (Fin.snoc v x) t).mp le_rfl
    have ht2 := mt (TauCeti.orderStatistic_le_iff i.succ
      (Fin.snoc (fun m : Fin k ↦ TauCeti.orderStatistic ⟨n - k + m.1, by omega⟩ v) x) t).mpr
      (not_le.mpr hlt)
    rw [card_filter_snoc_le] at ht1
    rw [card_filter_snoc_le, card_filter_orderStatistic_upper_le hkn v t] at ht2
    change n + 1 - k + i.1 < _ at ht1
    change ¬ (i.1 + 1 < _) at ht2
    split_ifs at ht1 ht2 with hxt <;> omega

/-- **Equation (1) (`\label{eq:Yn-recursion}`)** in $\mathbb{R}^k$:
for all $n \ge k$, $Y_{n+1} = \Phi_k(Y_n, X_{n+1})$. -/
theorem upperOrderStatVec_add_one {Ω : Type*} (X : ℕ → Ω → ℝ)
    {k n : ℕ} (hkn : k ≤ n) (ω : Ω) :
    upperOrderStatVec X k (n + 1) ω =
      updateUpperVec k (upperOrderStatVec X k n ω, X n ω) := by
  funext i
  have hsnoc : (fun j : Fin (n + 1) ↦ X j ω) = Fin.snoc (fun j : Fin n ↦ X j ω) (X n ω) := by
    funext j
    refine Fin.lastCases ?_ (fun r ↦ ?_) j <;> simp
  rw [upperOrderStatVec_eq_orderStatistic X (by omega : k ≤ n + 1) ω i, hsnoc,
    orderStatistic_upper_snoc_eq_updateUpperVec hkn (fun j : Fin n ↦ X j ω) (X n ω) i]
  have hvec : (fun m : Fin k ↦ TauCeti.orderStatistic ⟨n - k + m.1, by omega⟩
      (fun j : Fin n ↦ X j ω)) = upperOrderStatVec X k n ω := by
    funext m
    exact (upperOrderStatVec_eq_orderStatistic X hkn ω m).symm
  rw [hvec]

/-- **Equation (1) (`\label{eq:Yn-recursion}`)** on $\mathcal{E}_k$:
for all $n \ge k$, $Y_{n+1} = \psi_k(Y_n, X_{n+1})$. -/
theorem upperOrderStatElem_add_one {Ω : Type*} (X : ℕ → Ω → ℝ)
    {k n : ℕ} (hkn : k ≤ n) (ω : Ω) :
    upperOrderStatElem X k (n + 1) (by omega) ω =
      psiUpdate k (upperOrderStatElem X k n hkn ω, X n ω) :=
  Subtype.ext (upperOrderStatVec_add_one X hkn ω)

/-- One-step monotonicity of the first coordinate of $\psi_k(y, x)$: for any ordered tuple
$y \in \mathcal{E}_k$ and $x \in \mathbb{R}$, $y_1 \le \psi_k(y, x)_1$. -/
theorem le_updateUpperVec_zero {k : ℕ} (hk : 1 ≤ k) {y : Fin k → ℝ} (hy : Monotone y) (x : ℝ) :
    y ⟨0, hk⟩ ≤ updateUpperVec k (y, x) ⟨0, hk⟩ := by
  by_contra hlt
  push Not at hlt
  set t := updateUpperVec k (y, x) ⟨0, hk⟩
  have ht := (TauCeti.orderStatistic_le_iff (⟨0, hk⟩ : Fin k).succ (Fin.snoc y x) t).mp le_rfl
  rw [card_filter_snoc_le] at ht
  have hy_empty : #{j | y j ≤ t} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hle
    have h0j : y ⟨0, hk⟩ ≤ y j := hy (Nat.zero_le j.1)
    linarith
  rw [hy_empty] at ht
  change 1 < _ at ht
  split_ifs at ht <;> omega

/-- If $x \le y_1$ for $y \in \mathcal{E}_k$, then $\psi_k(y, x) = y$. -/
theorem updateUpperVec_eq_self_of_le {k : ℕ} (hk : 1 ≤ k) {y : Fin k → ℝ}
    (hy : Monotone y) {x : ℝ} (hx : x ≤ y ⟨0, hk⟩) :
    updateUpperVec k (y, x) = y := by
  funext i
  apply le_antisymm
  · rw [updateUpperVec_apply]
    dsimp only
    rw [TauCeti.orderStatistic_le_iff, card_filter_snoc_le]
    have hxi : x ≤ y i := hx.trans (hy (Nat.zero_le i.1))
    simp only [hxi, ↓reduceIte]
    have hi_le : i.1 + 1 ≤ #{j | y j ≤ y i} := by
      have hsub : Finset.filter (fun j : Fin k ↦ j.1 ≤ i.1) Finset.univ ⊆
          Finset.filter (fun j : Fin k ↦ y j ≤ y i) Finset.univ := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hy hj
      have hcard : (Finset.filter (fun j : Fin k ↦ j.1 ≤ i.1) Finset.univ).card = i.1 + 1 := by
        have hbij : (Finset.filter (fun j : Fin k ↦ j.1 ≤ i.1) Finset.univ).card =
            (Finset.range (i.1 + 1)).card := by
          refine Finset.card_bij (fun (j : Fin k) _ ↦ j.1) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro m hm
            rw [Finset.mem_range] at hm
            refine ⟨⟨m, by omega⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact Nat.le_of_lt_succ hm
        rw [hbij, Finset.card_range]
      calc i.1 + 1 = (Finset.filter (fun j : Fin k ↦ j.1 ≤ i.1) Finset.univ).card := hcard.symm
        _ ≤ (Finset.filter (fun j : Fin k ↦ y j ≤ y i) Finset.univ).card :=
          Finset.card_le_card hsub
    change i.1 + 1 < #{j | y j ≤ y i} + 1
    omega
  · by_contra hlt
    push Not at hlt
    set t := updateUpperVec k (y, x) i
    have ht := (TauCeti.orderStatistic_le_iff i.succ (Fin.snoc y x) t).mp le_rfl
    rw [card_filter_snoc_le] at ht
    have hcard_le : #{j | y j ≤ t} ≤ i.1 := by
      have hsub : Finset.filter (fun j : Fin k ↦ y j ≤ t) Finset.univ ⊆
          Finset.filter (fun j : Fin k ↦ j.1 < i.1) Finset.univ := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hge
        push Not at hge
        have hij : y i ≤ y j := hy hge
        linarith
      have hcard : (Finset.filter (fun j : Fin k ↦ j.1 < i.1) Finset.univ).card = i.1 := by
        refine (Finset.card_bij (fun (j : Fin k) _ ↦ j.1) ?_ ?_ ?_).trans (Finset.card_range i.1)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr hj
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro m hm
          rw [Finset.mem_range] at hm
          refine ⟨⟨m, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hm
      exact (Finset.card_le_card hsub).trans hcard.le
    change i.1 + 1 < _ at ht
    split_ifs at ht <;> omega

/-- For any $y \in \mathbb{R}^k$, $x \in \mathbb{R}$, and $t \ge y_1$, the new first coordinate
$\Phi_k(y, x)_1$ strictly exceeds $t$ if and only if $x > t$ and every remaining coordinate
$y_2, \dots, y_k$ strictly exceeds $t$ (Theorem 3.6 proof, lines 462–476). -/
theorem lt_updateUpperVec_zero_iff {k : ℕ} (hk : 1 ≤ k) {y : Fin k → ℝ}
    {x t : ℝ} (ht : y ⟨0, hk⟩ ≤ t) :
    t < updateUpperVec k (y, x) ⟨0, hk⟩ ↔
      t < x ∧ ∀ i : Fin (k - 1), t < y ⟨i.1 + 1, by omega⟩ := by
  rw [← not_iff_not]
  push Not
  rw [updateUpperVec_apply]
  dsimp only
  rw [TauCeti.orderStatistic_le_iff, card_filter_snoc_le]
  change 1 < #{j | y j ≤ t} + (if x ≤ t then 1 else 0) ↔ _
  have h0 : (⟨0, hk⟩ : Fin k) ∈ Finset.filter (fun j : Fin k ↦ y j ≤ t) Finset.univ := by
    simp [ht]
  constructor
  · intro hcard
    by_cases hxt : x ≤ t
    · exact fun hlt ↦ absurd hxt (not_le.mpr hlt)
    · simp only [hxt, ↓reduceIte, Nat.add_zero] at hcard
      have hex : ∃ j : Fin k, j ≠ ⟨0, hk⟩ ∧ y j ≤ t := by
        obtain ⟨j, hj_mem, hj_ne⟩ := Finset.exists_mem_ne hcard ⟨0, hk⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj_mem
        exact ⟨j, hj_ne, hj_mem⟩
      rcases hex with ⟨j, hj_ne, hjt⟩
      have hj_pos : 1 ≤ j.1 := by
        have : j.1 ≠ 0 := fun h ↦ hj_ne (Fin.ext h)
        omega
      intro _
      refine ⟨⟨j.1 - 1, by omega⟩, ?_⟩
      have hidx : (⟨j.1 - 1 + 1, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
      simpa only [hidx] using hjt
  · intro hcond
    by_cases hxt : x ≤ t
    · simp only [hxt, ↓reduceIte]
      have hpos : 1 ≤ #{j | y j ≤ t} := Finset.card_pos.mpr ⟨⟨0, hk⟩, h0⟩
      omega
    · obtain ⟨i, hi⟩ := hcond (not_le.mp hxt)
      have hi_lt : i.1 < k - 1 := i.isLt
      have hi_mem : (⟨i.1 + 1, by omega⟩ : Fin k) ∈
          Finset.filter (fun j : Fin k ↦ y j ≤ t) Finset.univ := by
        simp [hi]
      have hne : (⟨0, hk⟩ : Fin k) ≠ ⟨i.1 + 1, by omega⟩ := by
        intro h
        have := congrArg Fin.val h
        dsimp at this
        omega
      have htwo : 2 ≤ #{j | y j ≤ t} :=
        Finset.one_lt_card.mpr ⟨⟨0, hk⟩, h0, ⟨i.1 + 1, by omega⟩, hi_mem, hne⟩
      omega

/-- The process $(U_n)_{n \ge k}$ is non-decreasing: $U_n \le U_{n+1}$ for all $n \ge k \ge 1$. -/
theorem runningKthOrderStat_le_add_one {Ω : Type*} (X : ℕ → Ω → ℝ)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (ω : Ω) :
    runningKthOrderStat X k n ω ≤ runningKthOrderStat X k (n + 1) ω := by
  rw [← upperOrderStatVec_zero X hk ω, ← upperOrderStatVec_zero X hk ω,
    upperOrderStatVec_add_one X hkn ω]
  exact le_updateUpperVec_zero hk (monotone_upperOrderStatVec X hkn ω) (X n ω)

/-- If the new observation $X_{n+1}$ (`X n ω`) satisfies $X_{n+1} \le U_n$, then
$U_{n+1} = U_n$ (Theorem 3.6 proof, line 464). -/
theorem runningKthOrderStat_add_one_eq_self_of_le {Ω : Type*} (X : ℕ → Ω → ℝ)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {ω : Ω}
    (hle : X n ω ≤ runningKthOrderStat X k n ω) :
    runningKthOrderStat X k (n + 1) ω = runningKthOrderStat X k n ω := by
  rw [← upperOrderStatVec_zero X hk ω, ← upperOrderStatVec_zero X hk ω,
    upperOrderStatVec_add_one X hkn ω,
    updateUpperVec_eq_self_of_le hk (monotone_upperOrderStatVec X hkn ω)]
  simpa only [upperOrderStatVec_zero X hk ω] using hle

/-- For $1 \le k \le n$ and $y \ge U_n(\omega)$, $U_{n+1}(\omega) > y$ if and only if
$X_{n+1}(\omega) > y$ and $X_{n-k+2+i:n}(\omega) > y$ for all $i \in \text{Fin }(k - 1)$
(Theorem 3.6 proof, lines 465–476). -/
theorem lt_runningKthOrderStat_add_one_iff {Ω : Type*} (X : ℕ → Ω → ℝ)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {ω : Ω} {y : ℝ}
    (hy : runningKthOrderStat X k n ω ≤ y) :
    y < runningKthOrderStat X k (n + 1) ω ↔
      y < X n ω ∧ ∀ i : Fin (k - 1), y < strictlyUpperOrderStatVec X k n ω i := by
  rw [← upperOrderStatVec_zero X hk ω, upperOrderStatVec_add_one X hkn ω]
  have hy' : upperOrderStatVec X k n ω ⟨0, hk⟩ ≤ y := by
    simpa only [upperOrderStatVec_zero X hk ω] using hy
  rw [lt_updateUpperVec_zero_iff hk hy']
  simp_rw [strictlyUpperOrderStatVec_eq_upperOrderStatVec_succ X hk hkn ω]

/-- If $U_n(\omega) < U_{n+1}(\omega)$ for $1 \le k \le n$, then the new observation $X_{n+1}$
(`X n ω`) satisfies $U_{n+1}(\omega) \le X_{n+1}(\omega)$ (used in Lemma 4.5, line 635). -/
theorem runningKthOrderStat_add_one_le_obs_of_lt {Ω : Type*} (X : ℕ → Ω → ℝ)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {ω : Ω}
    (hlt : runningKthOrderStat X k n ω < runningKthOrderStat X k (n + 1) ω) :
    runningKthOrderStat X k (n + 1) ω ≤ X n ω := by
  by_contra hgt
  push Not at hgt
  by_cases hle : X n ω ≤ runningKthOrderStat X k n ω
  · have heq := runningKthOrderStat_add_one_eq_self_of_le X hk hkn hle
    linarith
  · push Not at hle
    exact lt_irrefl (X n ω) ((lt_runningKthOrderStat_add_one_iff X hk hkn hle.le).mp hgt).1

/-! ### 3. Type 2 $k$-Record Times and Record Times of $(U_n)$ (Definitions 2.1, 2.2, 4.1, 4.3) -/

/-- **Definition 2.1 & Definition 4.1 (`\label{def:type2-k-record-times}`,
`\label{def:type2-k-record-times-section4}`)**:
Type 2 $k$-record times $v_n^{(k)}$ for $n \ge 1$, defined recursively by $v_1^{(k)} = k$ and
$v_{n+1}^{(k)} = \inf\{j > v_n^{(k)} : X_j > U_{v_n^{(k)}}\}$ (where the $j$-th observation in
0-based `X : ℕ → Ω → ℝ` is `X (j - 1)`). -/
noncomputable def type2RecordTime {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ) : ℕ → Ω → ℕ
  | 0, _ => 0
  | 1, _ => k
  | n + 2, ω =>
      sInf {j : ℕ | type2RecordTime X k (n + 1) ω < j ∧
        runningKthOrderStat X k (type2RecordTime X k (n + 1) ω) ω < X (j - 1) ω}

@[simp]
theorem type2RecordTime_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    type2RecordTime X k 0 ω = 0 := by rfl

@[simp]
theorem type2RecordTime_one {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    type2RecordTime X k 1 ω = k := by rfl

theorem type2RecordTime_add_one {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    type2RecordTime X k (n + 1) ω =
      sInf {j : ℕ | type2RecordTime X k n ω < j ∧
        runningKthOrderStat X k (type2RecordTime X k n ω) ω < X (j - 1) ω} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rfl

/-- **Definition 2.1 & Definition 4.1 (`\label{def:type2-k-record-times}`,
`\label{def:type2-k-record-times-section4}`)**:
The Type 2 $k$-record values $R_n^{(k)} = U_{v_n^{(k)}} = X_{v_n^{(k)}-k+1:v_n^{(k)}}$ for
$n \ge 1$. -/
noncomputable def kRecordValue {Ω : Type*} (X : ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω) : ℝ :=
  runningKthOrderStat X k (type2RecordTime X k n ω) ω

theorem kRecordValue_def {Ω : Type*} (X : ℕ → Ω → ℝ) (k n : ℕ) :
    kRecordValue X k n = fun ω ↦ runningKthOrderStat X k (type2RecordTime X k n ω) ω := by rfl

@[simp]
theorem kRecordValue_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω) :
    kRecordValue X k n ω = runningKthOrderStat X k (type2RecordTime X k n ω) ω := by rfl

theorem kRecordValue_one {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    kRecordValue X k 1 ω = runningKthOrderStat X k k ω := by
  simp [kRecordValue_apply]

/-- **Definition 2.2 & Definition 4.3 (`\label{def:record-times-Un}`,
`\label{def:record-times-Un-section4}`)**:
Ordinary record times $\mu_n^{(k)}$ of the process $(U_n)_{n \ge k}$ for $n \ge 1$, defined
recursively by $\mu_1^{(k)} = k$ and
$\mu_{n+1}^{(k)} = \inf\{j > \mu_n^{(k)} : U_j > U_{\mu_n^{(k)}}\}$. -/
noncomputable def ordRecordTimeUn {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ) : ℕ → Ω → ℕ
  | 0, _ => 0
  | 1, _ => k
  | n + 2, ω =>
      sInf {j : ℕ | ordRecordTimeUn X k (n + 1) ω < j ∧
        runningKthOrderStat X k (ordRecordTimeUn X k (n + 1) ω) ω < runningKthOrderStat X k j ω}

@[simp]
theorem ordRecordTimeUn_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    ordRecordTimeUn X k 0 ω = 0 := by rfl

@[simp]
theorem ordRecordTimeUn_one {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    ordRecordTimeUn X k 1 ω = k := by rfl

theorem ordRecordTimeUn_add_one {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    ordRecordTimeUn X k (n + 1) ω =
      sInf {j : ℕ | ordRecordTimeUn X k n ω < j ∧
        runningKthOrderStat X k (ordRecordTimeUn X k n ω) ω < runningKthOrderStat X k j ω} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rfl

/-- **Definition 2.2 & Definition 4.3 (`\label{def:record-times-Un}`)**:
The ordinary record values $U_{\mu_n^{(k)}}$ associated with the process $(U_n)_{n \ge k}$ for
$n \ge 1$. -/
noncomputable def ordRecordValueUn {Ω : Type*} (X : ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω) : ℝ :=
  runningKthOrderStat X k (ordRecordTimeUn X k n ω) ω

theorem ordRecordValueUn_def {Ω : Type*} (X : ℕ → Ω → ℝ) (k n : ℕ) :
    ordRecordValueUn X k n = fun ω ↦ runningKthOrderStat X k (ordRecordTimeUn X k n ω) ω := by
  rfl

@[simp]
theorem ordRecordValueUn_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω) :
    ordRecordValueUn X k n ω = runningKthOrderStat X k (ordRecordTimeUn X k n ω) ω := by rfl

theorem ordRecordValueUn_one {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    ordRecordValueUn X k 1 ω = runningKthOrderStat X k k ω := by
  simp [ordRecordValueUn_apply]

/-! ### 4. Filtrations $(\mathcal{F}_n)$ and $(\mathcal{G}_n)$ and Transformed CDFs -/

/-- The natural $\sigma$-algebra $\mathcal{F}_n = \sigma(X_1, \dots, X_n)$ generated by the first
$n$ observations $X_0, \dots, X_{n-1}$ (Section 3.1, line 190). -/
@[instance_reducible]
def obsSigma {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (i : Fin n) ↦ X i ω) inferInstance

theorem obsSigma_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (n : ℕ) :
    obsSigma X n ≤ mΩ :=
  Measurable.comap_le (measurable_pi_iff.mpr fun i ↦ hX i)

theorem obsSigma_mono {Ω : Type*} (X : ℕ → Ω → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    obsSigma X m ≤ obsSigma X n := by
  have hcomp : (fun ω (i : Fin m) ↦ X i ω) =
      (fun (w : Fin n → ℝ) (i : Fin m) ↦ w (Fin.castLE hmn i)) ∘
        (fun ω (j : Fin n) ↦ X j ω) := rfl
  rw [obsSigma, hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (Measurable.comap_le (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _))

/-- The shifted observation filtration $m \mapsto \mathcal{F}_{k+m}$ for $m \ge 0$
(Section 3.1, Propositions 3.2 and 3.3). -/
def obsFiltrationShift {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hX : ∀ j, Measurable (X j)) (k : ℕ) : Filtration ℕ mΩ where
  seq m := obsSigma X (k + m)
  mono' _ _ hmn := obsSigma_mono X (Nat.add_le_add_left hmn k)
  le' m := obsSigma_le hX (k + m)

@[simp]
theorem obsFiltrationShift_apply {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hX : ∀ j, Measurable (X j)) (k m : ℕ) :
    obsFiltrationShift X hX k m = obsSigma X (k + m) := by rfl

/-- The natural $\sigma$-algebra $\mathcal{G}_n = \sigma(U_k, \dots, U_n)$ of the process
$(U_m)_{m \ge k}$ up to time $n \ge k$ (Theorem 3.6, line 440). -/
@[instance_reducible]
noncomputable def runningOrderStatSigma {Ω : Type*} (X : ℕ → Ω → ℝ) (k n : ℕ) :
    MeasurableSpace Ω :=
  MeasurableSpace.comap
    (fun ω (i : Fin (n - k + 1)) ↦ runningKthOrderStat X k (k + i.1) ω) inferInstance

theorem runningOrderStatSigma_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (k n : ℕ) :
    runningOrderStatSigma X k n ≤ mΩ :=
  Measurable.comap_le
    (measurable_pi_iff.mpr fun i ↦ measurable_runningKthOrderStat hX k (k + i.1))

theorem runningOrderStatSigma_mono {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ)
    {m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    runningOrderStatSigma X k m ≤ runningOrderStatSigma X k n := by
  have hlen : m - k + 1 ≤ n - k + 1 := by omega
  have hcomp :
      (fun ω (i : Fin (m - k + 1)) ↦ runningKthOrderStat X k (k + i.1) ω) =
        (fun (w : Fin (n - k + 1) → ℝ) (i : Fin (m - k + 1)) ↦ w (Fin.castLE hlen i)) ∘
          (fun ω (j : Fin (n - k + 1)) ↦ runningKthOrderStat X k (k + j.1) ω) := rfl
  rw [runningOrderStatSigma, hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (Measurable.comap_le (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _))

/-- The shifted natural filtration $m \mapsto \mathcal{G}_{k+m} = \sigma(U_k, \dots, U_{k+m})$
of the process $(U_{k+m})_{m \ge 0}$ (Theorem 3.6). -/
noncomputable def runningOrderStatFiltrationShift {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hX : ∀ j, Measurable (X j)) (k : ℕ) : Filtration ℕ mΩ where
  seq m := MeasurableSpace.comap
    (fun ω (i : Fin (m + 1)) ↦ runningKthOrderStat X k (k + i.1) ω) inferInstance
  mono' m₁ m₂ hm := by
    dsimp only
    have hlen : m₁ + 1 ≤ m₂ + 1 := Nat.add_le_add_right hm 1
    have hcomp :
        (fun ω (i : Fin (m₁ + 1)) ↦ runningKthOrderStat X k (k + i.1) ω) =
          (fun (w : Fin (m₂ + 1) → ℝ) (i : Fin (m₁ + 1)) ↦ w (Fin.castLE hlen i)) ∘
            (fun ω (j : Fin (m₂ + 1)) ↦ runningKthOrderStat X k (k + j.1) ω) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (Measurable.comap_le (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _))
  le' m := Measurable.comap_le
    (measurable_pi_iff.mpr fun i ↦ measurable_runningKthOrderStat hX k (k + i.1))

/-- The left-truncated distribution function
$F_x(y) = \frac{F(y) - F(x)}{1 - F(x)}$ for $y \ge x$ (and $0$ for $y < x$)
from Lemma 3.5 (`\label{lem:conditional-upper-order-stats}`). -/
noncomputable def truncatedCdf (F : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if y ≤ x then 0 else (F y - F x) / (1 - F x)

theorem truncatedCdf_def (F : ℝ → ℝ) (x : ℝ) :
    truncatedCdf F x = fun y ↦ if y ≤ x then 0 else (F y - F x) / (1 - F x) := by rfl

@[simp]
theorem truncatedCdf_apply (F : ℝ → ℝ) (x y : ℝ) :
    truncatedCdf F x y = if y ≤ x then 0 else (F y - F x) / (1 - F x) := by rfl

theorem truncatedCdf_of_lt (F : ℝ → ℝ) {x y : ℝ} (hxy : x < y) :
    truncatedCdf F x y = (F y - F x) / (1 - F x) := by
  rw [truncatedCdf_apply]
  split_ifs with h
  · exfalso; linarith
  · rfl

theorem truncatedCdf_eq_div_of_le {F : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y) :
    truncatedCdf F x y = (F y - F x) / (1 - F x) := by
  by_cases h : y ≤ x
  · have hyx : y = x := le_antisymm h hxy
    simp [hyx]
  · exact truncatedCdf_of_lt F (not_le.mp h)

/-- For a probability measure $\mu$ on $\mathbb{R}$ and $x$ with $F(x) = \text{cdf }\mu(x) < 1$,
`truncatedCdf (cdf μ) x` is the CDF of the conditional measure `cond μ (Set.Ioi x)`. -/
theorem cdf_cond_Ioi_eq_truncatedCdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {x : ℝ} (hx : cdf μ x < 1) (y : ℝ) :
    cdf (cond μ (Set.Ioi x)) y = truncatedCdf (cdf μ) x y := by
  rw [cdf_cond_Ioi hx y, truncatedCdf_apply]

/-- The transformed distribution function $F_{1:k}(x) = 1 - (1 - F(x))^k$ from the abstract,
Section 1, Remark 5.5, and Proposition 6.1 (`\label{prop:F1k-kernel}`). -/
def transformedRecordCdf (F : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  1 - (1 - F x) ^ k

theorem transformedRecordCdf_def (F : ℝ → ℝ) (k : ℕ) :
    transformedRecordCdf F k = fun x ↦ 1 - (1 - F x) ^ k := by rfl

@[simp]
theorem transformedRecordCdf_apply (F : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    transformedRecordCdf F k x = 1 - (1 - F x) ^ k := by rfl

theorem one_sub_transformedRecordCdf (F : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    1 - transformedRecordCdf F k x = (1 - F x) ^ k := by
  simp [transformedRecordCdf_apply]

end Papers.arxiv_2607_11283
