module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brieuc Le roux Tardif, "Price Information
   Is Not Enough: Ordering and Decision Rules in Storage Bidding", arXiv:2608.08377 (v1),
   https://arxiv.org/abs/2608.08377. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08377.DecisionProblem
public import Papers.arxiv_2608_08377.RelaxedTransport

/-!
# Ordinal Sufficiency, Rank Sufficiency, and Inversion Loss in the Relaxation

This module formalizes Section IV.C (Proposition 3, , and Corollary 4,
), the MSE-vs-ordering separation of Section VI.C, and Appendix B of Brieuc Le
Roux-Tardif, *Price Information Is Not Enough: Ordering and Decision Rules in Storage Bidding*
(`arXiv:2608.08377v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_08377.revenue_le_greedyPairSchedule`,
  `Papers.arxiv_2608_08377.revenue_greedyPairSchedule_eq_supportFun`,
  `Papers.arxiv_2608_08377.revenue_canonicalGreedySchedule_eq_supportFun`: continuous-knapsack
  optimality of greedy pairing on `relaxedStorageSet`.
* `Papers.arxiv_2608_08377.measurable_canonicalGreedySchedule`: Borel measurability of
  `canonicalGreedySchedule` on `Fin n → ℝ`.
* `Papers.arxiv_2608_08377.ordinal_sufficiency_relaxed`,
  `ordinal_sufficiency_strictMono`: **Proposition 3**, common optimal schedules from shared
  orderings and profitable pairs.
* `Papers.arxiv_2608_08377.expectedRevenue_canonicalGreedySchedule_eq_clairvoyantValue`,
  `Papers.arxiv_2608_08377.rank_sufficiency_relaxed`: **Corollary 4**,
  attaining $V_\star$ on `relaxedStorageSet` over the native space $(\Omega, P)$.
* `Papers.arxiv_2608_08377.singlePairTransport`, `Papers.arxiv_2608_08377.pairTradeSchedule`,
  `Papers.arxiv_2608_08377.inversion_loss_exact`,
  `Papers.arxiv_2608_08377.mismatched_transfer_loss`,
  `Papers.arxiv_2608_08377.exists_mse_vs_order_separation_witness`: exact inversion loss
  $\delta(1 + 1/\eta^2)(p_j - p_i)$, mismatched-transfer bounds, and MSE-vs-order separation.

## Source correspondence

* Section IV.C (, lines 348–357) & Appendix B (lines 928–949):
  `revenue_le_greedyPairSchedule`, `revenue_greedyPairSchedule_eq_supportFun`,
  `revenue_canonicalGreedySchedule_eq_supportFun`, `ordinal_sufficiency_relaxed`,
  `ordinal_sufficiency_strictMono`.
* Section IV.C (, lines 371–377) & Appendix B (lines 949–953):
  `measurable_canonicalGreedySchedule`, `rank_sufficiency_relaxed`, `inversion_loss_exact`,
  `supportFun_sub_revenue_transportSchedule`, `unprofitable_transfers_le_suboptimality`,
  `mismatched_transfer_loss`.
* Section VI.C (lines 563–571): `exists_mse_vs_order_separation_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_08377

open MeasureTheory ProbabilityTheory Set Filter PaperLib
open scoped ENNReal NNReal Topology BigOperators

/-! ### Continuous-knapsack optimality of greedy sorted-pairing schedules -/

section ContinuousKnapsackOptimality

variable {n : ℕ}

/-- **Continuous-knapsack optimality** (Proposition 3, , lines 348–353 &
Appendix B, lines 928–944): for any descending permutation $\sigma$ and ascending permutation
$\tau$ of price vector $p$, `greedyPairSchedule Pmax Δt η B σ τ p` earns at least as much
settlement revenue as every schedule $x \in \tilde X$. -/
theorem revenue_le_greedyPairSchedule {Pmax Δt η B : ℝ}
    (hP : 0 ≤ Pmax * Δt) (hη : 0 < η)
    {p : Fin n → ℝ} {σ τ : Equiv.Perm (Fin n)} (hσ : SortDesc p σ) (hτ : SortAsc p τ)
    {x : Fin n → ℝ} (hx : x ∈ relaxedStorageSet Pmax Δt η B) :
    revenue x p ≤ revenue (greedyPairSchedule Pmax Δt η B σ τ p) p := by
  obtain ⟨m, hm, rfl⟩ := exists_isValidTransport_transportSchedule_eq hη hx
  exact revenue_transportSchedule_le_greedyPairSchedule hP hη hm hσ hτ

/-- `greedyPairSchedule` attains the support function $h_{\tilde X}(p)$ on `relaxedStorageSet`. -/
theorem revenue_greedyPairSchedule_eq_supportFun {Pmax Δt η B : ℝ}
    (hP : 0 ≤ Pmax * Δt) (hη : 0 < η) (hB : 0 ≤ B)
    {p : Fin n → ℝ} {σ τ : Equiv.Perm (Fin n)} (hσ : SortDesc p σ) (hτ : SortAsc p τ) :
    revenue (greedyPairSchedule Pmax Δt η B σ τ p) p =
      supportFun (relaxedStorageSet Pmax Δt η B) p := by
  refine le_antisymm
    (revenue_le_supportFun (isCompact_relaxedStorageSet Pmax Δt η B)
      (greedyPairSchedule_mem_relaxedStorageSet hP hη hB σ τ p) p) ?_
  rw [supportFun_le_iff (isCompact_relaxedStorageSet Pmax Δt η B)
    (relaxedStorageSet_nonempty hP hB)]
  exact fun _ hx ↦ revenue_le_greedyPairSchedule hP hη hσ hτ hx

/-- `greedyPairTransport` attains the support function $h_{\tilde X}(p)$ over valid transport
plans. -/
theorem revenue_greedyPairTransport_eq_supportFun {Pmax Δt η B : ℝ}
    (hP : 0 ≤ Pmax * Δt) (hη : 0 < η) (hB : 0 ≤ B)
    {p : Fin n → ℝ} {σ τ : Equiv.Perm (Fin n)} (hσ : SortDesc p σ) (hτ : SortAsc p τ) :
    revenue (transportSchedule η (greedyPairTransport Pmax Δt η B σ τ p)) p =
      supportFun (relaxedStorageSet Pmax Δt η B) p := by
  simpa only [← greedyPairSchedule_def] using
    revenue_greedyPairSchedule_eq_supportFun hP hη hB hσ hτ

/-- `greedyPairTransport` achieves the supremum of transport revenue across all valid transport
plans `IsValidTransport Pmax Δt η B`, and this supremum equals $h_{\tilde X}(p)$. -/
theorem revenue_greedyPairTransport_eq_sSup {Pmax Δt η B : ℝ}
    (hP : 0 ≤ Pmax * Δt) (hη : 0 < η) (hB : 0 ≤ B)
    {p : Fin n → ℝ} {σ τ : Equiv.Perm (Fin n)} (hσ : SortDesc p σ) (hτ : SortAsc p τ) :
    revenue (transportSchedule η (greedyPairTransport Pmax Δt η B σ τ p)) p =
      sSup {r : ℝ | ∃ m : Fin n → Fin n → ℝ,
        IsValidTransport Pmax Δt η B m ∧ r = revenue (transportSchedule η m) p} := by
  let S := {r : ℝ | ∃ m : Fin n → Fin n → ℝ,
    IsValidTransport Pmax Δt η B m ∧ r = revenue (transportSchedule η m) p}
  have hmem : revenue (transportSchedule η (greedyPairTransport Pmax Δt η B σ τ p)) p ∈ S :=
    ⟨greedyPairTransport Pmax Δt η B σ τ p, isValidTransport_greedyPairTransport hP hB σ τ p, rfl⟩
  have hub : ∀ r ∈ S,
      r ≤ revenue (transportSchedule η (greedyPairTransport Pmax Δt η B σ τ p)) p :=
    fun _ ⟨_, hm, hr⟩ ↦ hr.symm ▸ by
      simpa only [greedyPairSchedule_def] using
        revenue_transportSchedule_le_greedyPairSchedule hP hη hm hσ hτ
  exact le_antisymm (le_csSup ⟨_, hub⟩ hmem) (csSup_le ⟨_, hmem⟩ hub)

/-- Any schedule $x \in \tilde X$ earns at most the revenue of `canonicalGreedySchedule`. -/
theorem revenue_le_canonicalGreedySchedule {Pmax Δt η B : ℝ}
    (hP : 0 ≤ Pmax * Δt) (hη : 0 < η) {p x : Fin n → ℝ}
    (hx : x ∈ relaxedStorageSet Pmax Δt η B) :
    revenue x p ≤ revenue (canonicalGreedySchedule Pmax Δt η B p) p := by
  rw [canonicalGreedySchedule_def]
  exact revenue_le_greedyPairSchedule hP hη (sortDesc_tupleSortDesc p) (sortAsc_tupleSort p) hx

/-- `canonicalGreedySchedule` attains the support function $h_{\tilde X}(p)$ on
`relaxedStorageSet`. -/
@[simp, grind =]
theorem revenue_canonicalGreedySchedule_eq_supportFun {Pmax Δt η B : ℝ}
    (hP : 0 ≤ Pmax * Δt) (hη : 0 < η) (hB : 0 ≤ B) (p : Fin n → ℝ) :
    revenue (canonicalGreedySchedule Pmax Δt η B p) p =
      supportFun (relaxedStorageSet Pmax Δt η B) p := by
  rw [canonicalGreedySchedule_def]
  exact revenue_greedyPairSchedule_eq_supportFun hP hη hB
    (sortDesc_tupleSortDesc p) (sortAsc_tupleSort p)

/-- At lossless efficiency $\eta = 1$, the diagonal overlap mass `pairCellCap` at rank $k$
equals the slot capacity `slotMass (Pmax * Δt) M k`. -/
theorem pairCellCap_eta_one_diag {Pmax Δt : ℝ} (hP : 0 ≤ Pmax * Δt) (M : ℝ) (k : Fin n) :
    pairCellCap Pmax Δt 1 M k k = slotMass (Pmax * Δt) M k.val := by
  rw [pairCellCap_apply, slotMass_apply]
  simp only [one_pow, one_mul, min_self, max_self, slotCumCap_apply]
  exact max_eq_right (sub_nonneg.mpr (min_le_min_left M
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) hP)))

/-- At lossless efficiency $\eta = 1$, `greedyPairSchedule` pairs the $k$-th cheapest interval
$\tau(k)$ directly with the $k$-th dearest interval $\sigma(k)$ whenever
$p(\tau(k)) < p(\sigma(k))$ (Section IV.C, lines 349–352). -/
theorem revenue_greedyPairSchedule_eta_one {Pmax Δt B : ℝ} (hP : 0 ≤ Pmax * Δt)
    (σ τ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) :
    revenue (greedyPairSchedule Pmax Δt 1 B σ τ p) p =
      ∑ k : Fin n,
        (if p (τ k) < p (σ k)
          then slotMass (Pmax * Δt) (maxTradedMass n Pmax Δt 1 B) k.val else 0) *
          (p (σ k) - p (τ k)) := by
  rw [revenue_greedyPairSchedule]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp only [one_pow, div_one, sub_pos, pairCellCap_eta_one_diag hP]
  · exact fun j _ hji ↦ by rw [pairCellCap_eta_one_of_ne hP _ hji.symm]; simp

end ContinuousKnapsackOptimality

/-! ### Borel measurability of `canonicalGreedySchedule` -/

section CanonicalGreedyMeasurability

variable {n : ℕ}

private theorem measurableSet_isStable (π : Equiv.Perm (Fin n)) (a b : Fin n) :
    MeasurableSet {p : Fin n → ℝ | a ≤ b → p (π a) = p (π b) → π a ≤ π b} := by
  by_cases h : a ≤ b ∧ ¬π a ≤ π b
  · have hset : {p : Fin n → ℝ | a ≤ b → p (π a) = p (π b) → π a ≤ π b} =
        {p : Fin n → ℝ | p (π a) = p (π b)}ᶜ := by ext p; simp [h.1, h.2]
    rw [hset]
    exact (measurableSet_eq_fun (measurable_pi_apply (π a)) (measurable_pi_apply (π b))).compl
  · simp only [not_and_or, not_not] at h
    rcases h with h | h <;> simp [h]

private theorem measurableSet_tupleSort_eq (τ : Equiv.Perm (Fin n)) :
    MeasurableSet {p : Fin n → ℝ | Tuple.sort p = τ} := by
  have heq : {p : Fin n → ℝ | Tuple.sort p = τ} =
      (⋂ a : Fin n, ⋂ b : Fin n, {p : Fin n → ℝ | a ≤ b → p (τ a) ≤ p (τ b)}) ∩
      (⋂ a : Fin n, ⋂ b : Fin n, {p : Fin n → ℝ | a ≤ b → p (τ a) = p (τ b) → τ a ≤ τ b}) := by
    ext p; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, eq_comm (a := Tuple.sort p),
      Tuple.eq_sort_iff, Monotone, _root_.IsStable, Function.comp_apply]
  rw [heq]
  refine (MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ ?_).inter
    (MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ measurableSet_isStable τ a b)
  by_cases hab : a ≤ b
  · simpa [hab] using measurableSet_le (measurable_pi_apply (τ a)) (measurable_pi_apply (τ b))
  · simp [hab]

private theorem measurableSet_tupleSortDesc_eq (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {p : Fin n → ℝ | Tuple.sortDesc p = σ} := by
  have heq : {p : Fin n → ℝ | Tuple.sortDesc p = σ} =
      (⋂ a : Fin n, ⋂ b : Fin n, {p : Fin n → ℝ | a ≤ b → p (σ b) ≤ p (σ a)}) ∩
      (⋂ a : Fin n, ⋂ b : Fin n, {p : Fin n → ℝ | a ≤ b → p (σ a) = p (σ b) → σ a ≤ σ b}) := by
    ext p; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, eq_comm (a := Tuple.sortDesc p),
      Tuple.eq_sortDesc_iff, Antitone, _root_.IsStable, Function.comp_apply]
  rw [heq]
  refine (MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ ?_).inter
    (MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ measurableSet_isStable σ a b)
  by_cases hab : a ≤ b
  · simpa [hab] using measurableSet_le (measurable_pi_apply (σ b)) (measurable_pi_apply (σ a))
  · simp [hab]

private theorem measurable_greedyPairTransport_canonical (Pmax Δt η B : ℝ) (a b : Fin n) :
    Measurable (fun p : Fin n → ℝ ↦
      greedyPairTransport Pmax Δt η B (Tuple.sortDesc p) (Tuple.sort p) p a b) := by
  classical
  let Mmax := maxTradedMass n Pmax Δt η B
  let cellFn : (Fin n → ℝ) → ℝ := fun p ↦
    ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
      ({q : Fin n → ℝ | Tuple.sortDesc q = σ} ∩ {q : Fin n → ℝ | Tuple.sort q = τ}).indicator
        (fun _ ↦ pairCellCap Pmax Δt η Mmax (τ.symm a) (σ.symm b)) p
  have hfun_eq : (fun p : Fin n → ℝ ↦
        greedyPairTransport Pmax Δt η B (Tuple.sortDesc p) (Tuple.sort p) p a b) =
      fun p ↦ if 0 < p b - p a / η ^ 2 then cellFn p else 0 := by
    ext p
    rw [greedyPairTransport_apply]
    have hcell : pairCellCap Pmax Δt η Mmax ((Tuple.sort p).symm a) ((Tuple.sortDesc p).symm b) =
        cellFn p := by
      dsimp [cellFn]
      rw [Finset.sum_eq_single_of_mem (Tuple.sortDesc p) (Finset.mem_univ _)]
      · rw [Finset.sum_eq_single_of_mem (Tuple.sort p) (Finset.mem_univ _)]
        · simp [indicator_of_mem]
        · exact fun τ _ hτ ↦ by simp [indicator_of_notMem, hτ.symm]
      · exact fun σ _ hσ ↦ Finset.sum_eq_zero fun τ _ ↦ by simp [indicator_of_notMem, hσ.symm]
    rw [hcell]
  have hcell_meas : Measurable cellFn :=
    Finset.measurable_sum Finset.univ fun σ _ ↦ Finset.measurable_sum Finset.univ fun τ _ ↦
      measurable_const.indicator
        ((measurableSet_tupleSortDesc_eq σ).inter (measurableSet_tupleSort_eq τ))
  rw [hfun_eq]
  exact hcell_meas.ite (measurableSet_lt measurable_const (by fun_prop :
    Continuous (fun p : Fin n → ℝ ↦ p b - p a / η ^ 2)).measurable) measurable_const

/-- Borel measurability of the canonical greedy optimal schedule map
`p ↦ canonicalGreedySchedule Pmax Δt η B p` on `Fin n → ℝ`. -/
theorem measurable_canonicalGreedySchedule (Pmax Δt η B : ℝ) :
    Measurable (canonicalGreedySchedule (n := n) Pmax Δt η B) := by
  refine Measurable.of_eval fun t ↦ ?_
  have heq : (fun p : Fin n → ℝ ↦ canonicalGreedySchedule Pmax Δt η B p t) =
      fun p ↦
        (∑ i : Fin n, greedyPairTransport Pmax Δt η B (Tuple.sortDesc p) (Tuple.sort p) p i t) -
        (∑ j : Fin n, greedyPairTransport Pmax Δt η B (Tuple.sortDesc p) (Tuple.sort p) p t j) /
          η ^ 2 := by
    ext p; rw [canonicalGreedySchedule_def, greedyPairSchedule_def, transportSchedule_apply]
  rw [heq]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_greedyPairTransport_canonical Pmax Δt η B i t).sub
    ((Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_greedyPairTransport_canonical Pmax Δt η B t j).div_const (η ^ 2))

end CanonicalGreedyMeasurability

/-! ### Proposition 3: Ordinal sufficiency in the relaxation -/

section Proposition3OrdinalSufficiency

variable {n : ℕ}

/-- Any two price vectors inducing the same interval ordering and the same set of strictly
profitable pairs make `canonicalGreedySchedule Pmax Δt η B p` simultaneously optimal for $q$. -/
theorem revenue_canonicalGreedySchedule_of_ord_prof {Pmax Δt η B : ℝ}
    (hP : 0 ≤ Pmax * Δt) (hη : 0 < η) (hB : 0 ≤ B) {p q : Fin n → ℝ}
    (h_ord : ∀ i j : Fin n, p i ≤ p j ↔ q i ≤ q j)
    (h_prof : ∀ i j : Fin n, 0 < p j - p i / η ^ 2 ↔ 0 < q j - q i / η ^ 2) :
    revenue (canonicalGreedySchedule Pmax Δt η B p) q =
      supportFun (relaxedStorageSet Pmax Δt η B) q := by
  rw [canonicalGreedySchedule_congr Pmax Δt η B h_ord h_prof]
  exact revenue_canonicalGreedySchedule_eq_supportFun hP hη hB q

/-- **Proposition 3: Ordinal sufficiency in the relaxation** (, Section IV.C,
lines 348–357 & Appendix B, lines 945–949): any two price vectors $p, q : \mathrm{Fin}\,n \to
\mathbb{R}$ inducing the same interval ordering and the same set of strictly profitable pairs
$p_j - p_i / \eta^2 > 0$ admit a common optimal schedule $x^\star \in \tilde X$ simultaneously
attaining $h_{\tilde X}(p)$ and $h_{\tilde X}(q)$, whatever their magnitudes. -/
theorem ordinal_sufficiency_relaxed {Pmax Δt η B : ℝ}
    (hP : 0 ≤ Pmax * Δt) (hη : 0 < η) (hB : 0 ≤ B)
    {p q : Fin n → ℝ}
    (h_ord : ∀ i j : Fin n, p i ≤ p j ↔ q i ≤ q j)
    (h_prof : ∀ i j : Fin n, 0 < p j - p i / η ^ 2 ↔ 0 < q j - q i / η ^ 2) :
    ∃ x_star ∈ relaxedStorageSet Pmax Δt η B,
      revenue x_star p = supportFun (relaxedStorageSet Pmax Δt η B) p ∧
      revenue x_star q = supportFun (relaxedStorageSet Pmax Δt η B) q :=
  ⟨canonicalGreedySchedule Pmax Δt η B p,
    canonicalGreedySchedule_mem_relaxedStorageSet hP hη hB p,
    revenue_canonicalGreedySchedule_eq_supportFun hP hη hB p,
    revenue_canonicalGreedySchedule_of_ord_prof hP hη hB h_ord h_prof⟩

/-- Lossless ($\eta = 1$) specialization of Proposition 3 for any two price vectors sharing the
same interval ordering, requiring no separate profitable-pair condition. -/
theorem ordinal_sufficiency_relaxed_one {Pmax Δt B : ℝ}
    (hP : 0 ≤ Pmax * Δt) (hB : 0 ≤ B) {p q : Fin n → ℝ}
    (h_ord : ∀ i j : Fin n, p i ≤ p j ↔ q i ≤ q j) :
    let x_star := canonicalGreedySchedule Pmax Δt 1 B p
    canonicalGreedySchedule Pmax Δt 1 B q = x_star ∧
    x_star ∈ relaxedStorageSet Pmax Δt 1 B ∧
    revenue x_star p = supportFun (relaxedStorageSet Pmax Δt 1 B) p ∧
    revenue x_star q = supportFun (relaxedStorageSet Pmax Δt 1 B) q := by
  have h_prof : ∀ i j : Fin n, 0 < q j - q i / 1 ^ 2 ↔ 0 < p j - p i / 1 ^ 2 := by
    intro i j
    simp only [one_pow, div_one]
    rw [sub_pos, sub_pos, lt_iff_not_ge, lt_iff_not_ge, h_ord]
  refine ⟨canonicalGreedySchedule_congr Pmax Δt 1 B (fun i j ↦ (h_ord i j).symm) h_prof,
    canonicalGreedySchedule_mem_relaxedStorageSet hP one_pos hB p,
    revenue_canonicalGreedySchedule_eq_supportFun hP one_pos hB p,
    revenue_canonicalGreedySchedule_of_ord_prof hP one_pos hB h_ord
      (fun i j ↦ (h_prof i j).symm)⟩

/-- **Lossless strictly-monotone invariance** (Proposition 3 at $\eta = 1$): any strictly
increasing transformation $f : \mathbb{R} \to \mathbb{R}$ induces the exact same canonical greedy
schedule and common optimality for $p$ and $f \circ p$ on `relaxedStorageSet`. -/
theorem ordinal_sufficiency_strictMono {Pmax Δt B : ℝ}
    (hP : 0 ≤ Pmax * Δt) (hB : 0 ≤ B) {f : ℝ → ℝ} (hf : StrictMono f) (p : Fin n → ℝ) :
    let x_star := canonicalGreedySchedule Pmax Δt 1 B p
    canonicalGreedySchedule Pmax Δt 1 B (f ∘ p) = x_star ∧
    x_star ∈ relaxedStorageSet Pmax Δt 1 B ∧
    revenue x_star p = supportFun (relaxedStorageSet Pmax Δt 1 B) p ∧
    revenue x_star (f ∘ p) = supportFun (relaxedStorageSet Pmax Δt 1 B) (f ∘ p) := by
  exact ordinal_sufficiency_relaxed_one hP hB fun _ _ ↦ hf.le_iff_le.symm

end Proposition3OrdinalSufficiency

/-! ### Corollary 4 (Part 1): Rank sufficiency on the native probability space -/

section RankSufficiency

variable {n : ℕ} {Ω γ α : Type*} {mΩ : MeasurableSpace Ω}

/-- **Expected revenue attainment of $V_\star$**: if a bid vector $b(C(\omega), S(\omega))$
shares the interval ordering and profitable-pair set with $\Pi(\omega)$ almost surely under $P$,
then executing `canonicalGreedySchedule Pmax Δt η B (b (C ω, S ω))` attains the full
perfect-foresight value `clairvoyantValue (relaxedStorageSet Pmax Δt η B) P π`. -/
theorem expectedRevenue_canonicalGreedySchedule_eq_clairvoyantValue
    {Pmax Δt η B : ℝ} (hP : 0 ≤ Pmax * Δt) (hη : 0 < η) (hB : 0 ≤ B)
    {P : Measure[mΩ] Ω} {C : Ω → γ} {S : Ω → α} {π : Ω → Fin n → ℝ}
    (b : γ × α → Fin n → ℝ)
    (h_ord_prof : ∀ᵐ ω ∂P,
      (∀ i j : Fin n, b (C ω, S ω) i ≤ b (C ω, S ω) j ↔ π ω i ≤ π ω j) ∧
      (∀ i j : Fin n, 0 < b (C ω, S ω) j - b (C ω, S ω) i / η ^ 2 ↔
        0 < π ω j - π ω i / η ^ 2)) :
    expectedRevenue P (fun ω ↦ canonicalGreedySchedule Pmax Δt η B (b (C ω, S ω))) π =
      clairvoyantValue (relaxedStorageSet Pmax Δt η B) P π := by
  rw [expectedRevenue_def, clairvoyantValue_def]
  exact integral_congr_ae (h_ord_prof.mono fun _ ⟨h_ord, h_prof⟩ ↦
    revenue_canonicalGreedySchedule_of_ord_prof hP hη hB h_ord h_prof)

section

variable [MeasurableSpace γ] [MeasurableSpace α]

/-- **Corollary 4 (Part 1): Rank sufficiency at fixed spread** (,
Section IV.C, lines 371–374): on the native probability space $(\Omega, P)$ of `DecisionProblem`,
if a Borel measurable bid rule $b : \gamma \times \alpha \to \mathbb{R}^n$ induces the same
interval ordering and profitable-pair set as $\Pi$ almost surely, then the Borel measurable
$(C, S)$-rule `fun p ↦ canonicalGreedySchedule Pmax Δt η B (b p)` takes values in
`relaxedStorageSet`, attains `clairvoyantValue (relaxedStorageSet Pmax Δt η B) P π` ($V_\star$),
and forces $V(S \mid C) = V_\star$ on $\tilde X$ regardless of price-level errors. -/
theorem rank_sufficiency_relaxed {Pmax Δt η B : ℝ}
    (hP : 0 ≤ Pmax * Δt) (hη : 0 < η) (hB : 0 ≤ B)
    {P : Measure[mΩ] Ω} [IsFiniteMeasure P] {C : Ω → γ} {S : Ω → α}
    (hC : Measurable C) (hS : Measurable S) {π : Ω → Fin n → ℝ} (hInt : Integrable π P)
    {b : γ × α → Fin n → ℝ} (hb : Measurable b)
    (h_ord_prof : ∀ᵐ ω ∂P,
      (∀ i j : Fin n, b (C ω, S ω) i ≤ b (C ω, S ω) j ↔ π ω i ≤ π ω j) ∧
      (∀ i j : Fin n, 0 < b (C ω, S ω) j - b (C ω, S ω) i / η ^ 2 ↔
        0 < π ω j - π ω i / η ^ 2)) :
    let g : γ × α → Fin n → ℝ := fun p ↦ canonicalGreedySchedule Pmax Δt η B (b p)
    Measurable g ∧
    (∀ p : γ × α, g p ∈ relaxedStorageSet Pmax Δt η B) ∧
    expectedRevenue P (fun ω ↦ g (C ω, S ω)) π =
      clairvoyantValue (relaxedStorageSet Pmax Δt η B) P π ∧
    bayesValue (relaxedStorageSet Pmax Δt η B) P C S π =
      clairvoyantValue (relaxedStorageSet Pmax Δt η B) P π := by
  let g : γ × α → Fin n → ℝ := fun p ↦ canonicalGreedySchedule Pmax Δt η B (b p)
  have hg_meas : Measurable g := (measurable_canonicalGreedySchedule Pmax Δt η B).comp hb
  have hg_mem : ∀ p, g p ∈ relaxedStorageSet Pmax Δt η B :=
    fun p ↦ canonicalGreedySchedule_mem_relaxedStorageSet hP hη hB (b p)
  have hexp := expectedRevenue_canonicalGreedySchedule_eq_clairvoyantValue hP hη hB b h_ord_prof
  exact ⟨hg_meas, hg_mem, hexp, le_antisymm
    (bayesValue_le_clairvoyantValue (isCompact_relaxedStorageSet Pmax Δt η B)
      (relaxedStorageSet_nonempty hP hB) hC hS hInt)
    (hexp.symm.trans_le (expectedRevenue_rule_le_bayesValue
      (isCompact_relaxedStorageSet Pmax Δt η B) hC hS hg_meas hg_mem hInt))⟩

/-- Lossless ($\eta = 1$) rank sufficiency on $(\Omega, P)$: matching the interval ordering of
$\Pi$ almost surely suffices to attain $V_\star$ on `relaxedStorageSet Pmax Δt 1 B`. -/
theorem rank_sufficiency_relaxed_one {Pmax Δt B : ℝ} (hP : 0 ≤ Pmax * Δt) (hB : 0 ≤ B)
    {P : Measure[mΩ] Ω} [IsFiniteMeasure P] {C : Ω → γ} {S : Ω → α}
    (hC : Measurable C) (hS : Measurable S) {π : Ω → Fin n → ℝ} (hInt : Integrable π P)
    {b : γ × α → Fin n → ℝ} (hb : Measurable b)
    (h_ord : ∀ᵐ ω ∂P, ∀ i j : Fin n, b (C ω, S ω) i ≤ b (C ω, S ω) j ↔ π ω i ≤ π ω j) :
    let g : γ × α → Fin n → ℝ := fun p ↦ canonicalGreedySchedule Pmax Δt 1 B (b p)
    Measurable g ∧
    (∀ p : γ × α, g p ∈ relaxedStorageSet Pmax Δt 1 B) ∧
    expectedRevenue P (fun ω ↦ g (C ω, S ω)) π =
      clairvoyantValue (relaxedStorageSet Pmax Δt 1 B) P π ∧
    bayesValue (relaxedStorageSet Pmax Δt 1 B) P C S π =
      clairvoyantValue (relaxedStorageSet Pmax Δt 1 B) P π := by
  refine rank_sufficiency_relaxed hP one_pos hB hC hS hInt hb (h_ord.mono fun ω hω ↦ ⟨hω, ?_⟩)
  intro i j; simp only [one_pow, div_one]; rw [sub_pos, sub_pos, lt_iff_not_ge, lt_iff_not_ge, hω]

end

end RankSufficiency

/-! ### Corollary 4 (Part 2): Exact inversion loss and mismatched-transfer bounds -/

section InversionLossAndMismatch

variable {n : ℕ}

/-- Transport matrix placing traded mass $\delta$ solely on the single pair $(i, j)$ (buying
$\delta / \eta^2$ in interval $i$ and selling $\delta$ in interval $j$). -/
def singlePairTransport (δ : ℝ) (i j : Fin n) : Fin n → Fin n → ℝ :=
  fun a b ↦ if a = i ∧ b = j then δ else 0

/-- Definitional unfolding of `singlePairTransport`. -/
theorem singlePairTransport_def (δ : ℝ) (i j : Fin n) :
    singlePairTransport δ i j = fun a b ↦ if a = i ∧ b = j then δ else 0 := by rfl

/-- Coordinate evaluation of `singlePairTransport`. -/
@[simp, grind =]
theorem singlePairTransport_apply (δ : ℝ) (i j a b : Fin n) :
    singlePairTransport δ i j a b = if a = i ∧ b = j then δ else 0 := by rfl

/-- Elementary single-pair trade schedule buying $\delta / \eta^2$ in interval $i$ and discharging
$\delta$ in interval $j$. -/
noncomputable def pairTradeSchedule (η δ : ℝ) (i j : Fin n) : Fin n → ℝ :=
  transportSchedule η (singlePairTransport δ i j)

/-- Definitional unfolding of `pairTradeSchedule`. -/
theorem pairTradeSchedule_def (η δ : ℝ) (i j : Fin n) :
    pairTradeSchedule η δ i j = transportSchedule η (singlePairTransport δ i j) := by rfl

/-- Coordinate evaluation of `pairTradeSchedule`. -/
theorem pairTradeSchedule_apply (η δ : ℝ) (i j t : Fin n) :
    pairTradeSchedule η δ i j t = transportSchedule η (singlePairTransport δ i j) t := by rfl

/-- Feasibility of a single-pair trade `pairTradeSchedule η δ i j` in `relaxedStorageSet`. -/
theorem pairTradeSchedule_mem_relaxedStorageSet {Pmax Δt η B δ : ℝ}
    (hη : 0 < η) (hδ0 : 0 ≤ δ) (hδB : δ ≤ B) (hδD : δ ≤ Pmax * Δt)
    (hδC : δ ≤ η ^ 2 * (Pmax * Δt)) (i j : Fin n) :
    pairTradeSchedule η δ i j ∈ relaxedStorageSet Pmax Δt η B := by
  refine transportSchedule_mem_relaxedStorageSet hη (isValidTransport_iff.mpr ⟨?_, ?_, ?_, ?_⟩)
  · intro a b; rw [singlePairTransport_apply]; split_ifs <;> linarith
  · simpa [singlePairTransport_apply, ite_and] using hδB
  · intro b; simp [singlePairTransport_apply, ite_and]; split_ifs <;> linarith
  · intro a; simp [singlePairTransport_apply, ite_and]; split_ifs <;> linarith

/-- Exact settlement revenue $\delta (p_j - p_i / \eta^2)$ of `pairTradeSchedule η δ i j`. -/
@[simp, grind =]
theorem revenue_pairTradeSchedule {η : ℝ} (hη : 0 < η) (δ : ℝ) (i j : Fin n)
    (p : Fin n → ℝ) :
    revenue (pairTradeSchedule η δ i j) p = δ * (p j - p i / η ^ 2) := by
  rw [revenue_eq_sum]
  have hrow (t : Fin n) :
      (∑ b : Fin n, singlePairTransport δ i j t b) = if t = i then δ else 0 := by
    simp [singlePairTransport_apply, ite_and]
  have hcol (t : Fin n) :
      (∑ a : Fin n, singlePairTransport δ i j a t) = if t = j then δ else 0 := by
    simp [singlePairTransport_apply, ite_and]
  simp only [pairTradeSchedule_apply, transportSchedule_apply, hrow, hcol, sub_mul,
    div_mul_eq_mul_div, Finset.sum_sub_distrib, ← Finset.sum_div, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  field_simp [hη.ne']

/-- **Corollary 4 (Part 2): Exact single-pair inversion loss** (,
Section IV.C, lines 374–376): reversing a scheduled trade of delivered mass $\delta$ between
intervals $i$ and $j$ incurs an exact revenue loss $\delta (1 + 1/\eta^2)(p_j - p_i)$ scaling with
the traded mass, efficiency factor $1 + 1/\eta^2$, and true price spread $p_j - p_i$. -/
theorem inversion_loss_exact {η : ℝ} (hη : 0 < η) (δ : ℝ) (i j : Fin n) (p : Fin n → ℝ) :
    revenue (pairTradeSchedule η δ i j) p - revenue (pairTradeSchedule η δ j i) p =
      δ * (1 + 1 / η ^ 2) * (p j - p i) := by
  rw [revenue_pairTradeSchedule hη, revenue_pairTradeSchedule hη]; ring

/-- Additivity of `transportSchedule η` in the transport matrix. -/
theorem transportSchedule_add (η : ℝ) (m₁ m₂ : Fin n → Fin n → ℝ) :
    transportSchedule η (m₁ + m₂) = transportSchedule η m₁ + transportSchedule η m₂ := by
  ext t; simp only [transportSchedule_apply, Pi.add_apply, Finset.sum_add_distrib]; ring

/-- Subtractivity of `transportSchedule η` in the transport matrix. -/
theorem transportSchedule_sub (η : ℝ) (m₁ m₂ : Fin n → Fin n → ℝ) :
    transportSchedule η (m₁ - m₂) = transportSchedule η m₁ - transportSchedule η m₂ := by
  ext t; simp only [transportSchedule_apply, Pi.sub_apply, Finset.sum_sub_distrib]; ring

/-- Exact revenue loss when reversing mass $\delta$ from $(i, j)$ to $(j, i)$ inside any
background transport plan $m$. -/
theorem revenue_transportSchedule_sub_swap_pair {η : ℝ} (hη : 0 < η) (δ : ℝ) (i j : Fin n)
    (m : Fin n → Fin n → ℝ) (p : Fin n → ℝ) :
    revenue (transportSchedule η m) p -
        revenue (transportSchedule η (m - singlePairTransport δ i j + singlePairTransport δ j i))
          p =
      δ * (1 + 1 / η ^ 2) * (p j - p i) := by
  rw [transportSchedule_add, transportSchedule_sub, revenue_add_left, revenue_sub_left,
    ← pairTradeSchedule_def, ← pairTradeSchedule_def]
  linarith [inversion_loss_exact hη δ i j p]

/-- **Exact transport-level suboptimality identity on $\tilde X$** (Appendix B, lines 949–951):
for any transport matrix $m$, the optimality gap $h_{\tilde X}(p) - \langle x(m), p \rangle$
equals the mismatched-transfer sum $\sum_{i,j} (m^\star_{ij} - m_{ij})(p_j - p_i/\eta^2)$. -/
theorem supportFun_sub_revenue_transportSchedule {Pmax Δt η B : ℝ}
    (hP : 0 ≤ Pmax * Δt) (hη : 0 < η) (hB : 0 ≤ B)
    (m : Fin n → Fin n → ℝ) (p : Fin n → ℝ) :
    supportFun (relaxedStorageSet Pmax Δt η B) p - revenue (transportSchedule η m) p =
      ∑ i : Fin n, ∑ j : Fin n,
        (greedyPairTransport Pmax Δt η B (Tuple.sortDesc p) (Tuple.sort p) p i j - m i j) *
          (p j - p i / η ^ 2) := by
  rw [← revenue_canonicalGreedySchedule_eq_supportFun hP hη hB p,
    canonicalGreedySchedule_def, greedyPairSchedule_def,
    revenue_transportSchedule, revenue_transportSchedule, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_sub_distrib _ _).symm.trans
    (Finset.sum_congr rfl fun j _ ↦ (sub_mul _ _ _).symm)

/-- **Mismatched-transfer upper bound** (Appendix B, lines 950–951): each mismatched transfer
in $m^\star - m$ contributes at most $|m^\star_{ij} - m_{ij}| \cdot |p_j - p_i / \eta^2|$ to
the optimality gap on $\tilde X$. -/
theorem supportFun_sub_revenue_transportSchedule_le {Pmax Δt η B : ℝ}
    (hP : 0 ≤ Pmax * Δt) (hη : 0 < η) (hB : 0 ≤ B)
    (m : Fin n → Fin n → ℝ) (p : Fin n → ℝ) :
    supportFun (relaxedStorageSet Pmax Δt η B) p - revenue (transportSchedule η m) p ≤
      ∑ i : Fin n, ∑ j : Fin n,
        |greedyPairTransport Pmax Δt η B (Tuple.sortDesc p) (Tuple.sort p) p i j - m i j| *
          |p j - p i / η ^ 2| := by
  rw [supportFun_sub_revenue_transportSchedule hP hη hB m p]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    (le_abs_self _).trans_eq (abs_mul _ _)

/-- **Unprofitable-transfer lower bound on lost revenue** (Corollary 4, ):
for any valid transport plan $m$ and any subset $S$ of pairs (including any collection of
unprofitable pairs $p_j \le p_i / \eta^2$), the lost revenue
$h_{\tilde X}(p) - \langle x(m), p \rangle$ is at least
$\sum_{(i,j)\in S} m_{ij}(p_i/\eta^2 - p_j)$. -/
theorem unprofitable_transfers_le_suboptimality {Pmax Δt η B : ℝ} (hη : 0 < η)
    {m : Fin n → Fin n → ℝ} (hm : IsValidTransport Pmax Δt η B m) (p : Fin n → ℝ)
    (S : Finset (Fin n × Fin n)) :
    ∑ x ∈ S, m x.1 x.2 * (p x.1 / η ^ 2 - p x.2) ≤
      supportFun (relaxedStorageSet Pmax Δt η B) p - revenue (transportSchedule η m) p := by
  classical
  rcases isValidTransport_iff.mp hm with ⟨hm0, hmB, hmD, hmC⟩
  let m' : Fin n → Fin n → ℝ := fun a b ↦ if (a, b) ∈ S then 0 else m a b
  have hm'_le (a b) : m' a b ≤ m a b := by dsimp [m']; split_ifs <;> [exact hm0 a b; rfl]
  have hm'_valid : IsValidTransport Pmax Δt η B m' := isValidTransport_iff.mpr
    ⟨fun a b ↦ by dsimp [m']; split_ifs <;> [rfl; exact hm0 a b],
     (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hm'_le a b).trans hmB,
     fun b ↦ (Finset.sum_le_sum fun a _ ↦ hm'_le a b).trans (hmD b),
     fun a ↦ (Finset.sum_le_sum fun b _ ↦ hm'_le a b).trans (hmC a)⟩
  have hrev := revenue_le_supportFun (isCompact_relaxedStorageSet Pmax Δt η B)
    (transportSchedule_mem_relaxedStorageSet hη hm'_valid) p
  have hgap : revenue (transportSchedule η m') p - revenue (transportSchedule η m) p =
      ∑ x ∈ S, m x.1 x.2 * (p x.1 / η ^ 2 - p x.2) := by
    rw [revenue_transportSchedule, revenue_transportSchedule, ← Finset.sum_sub_distrib]
    trans ∑ x : Fin n × Fin n, if x ∈ S then m x.1 x.2 * (p x.1 / η ^ 2 - p x.2) else 0
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ (Finset.sum_sub_distrib _ _).symm.trans
        (Finset.sum_congr rfl fun b _ ↦ by dsimp [m']; split_ifs <;> ring)
    · simp [Finset.sum_ite_mem]
  linarith

/-- Sufficient slack conditions under which reversing mass $\delta$ from $(j, i)$ back to
$(i, j)$ in a valid transport plan preserves `IsValidTransport`. -/
theorem isValidTransport_reversePair {Pmax Δt η B : ℝ} {m : Fin n → Fin n → ℝ}
    (hm : IsValidTransport Pmax Δt η B m) {i j : Fin n} (hij : i ≠ j) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδm : δ ≤ m j i)
    (hcol_j : (∑ a : Fin n, m a j) + δ ≤ Pmax * Δt)
    (hrow_i : (∑ b : Fin n, m i b) + δ ≤ η ^ 2 * (Pmax * Δt)) :
    IsValidTransport Pmax Δt η B
      (m - singlePairTransport δ j i + singlePairTransport δ i j) := by
  rcases isValidTransport_iff.mp hm with ⟨hm0, hmB, hmD, hmC⟩
  have hsum (x y : Fin n) : (∑ a, ∑ b, singlePairTransport δ x y a b) = δ := by
    simp [singlePairTransport_apply, ite_and]
  have hcol (x y b : Fin n) : (∑ a, singlePairTransport δ x y a b) =
      if b = y then δ else 0 := by simp [singlePairTransport_apply, ite_and]
  have hrow (x y a : Fin n) : (∑ b, singlePairTransport δ x y a b) =
      if a = x then δ else 0 := by simp [singlePairTransport_apply, ite_and]
  refine isValidTransport_iff.mpr ⟨fun a b ↦ ?_, ?_, fun b ↦ ?_, fun a ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.sub_apply, singlePairTransport_apply]
    split_ifs with h1 h2
    · exact absurd (h1.1.symm.trans h2.1) hij.symm
    · rw [h1.1, h1.2]; linarith
    all_goals linarith [hm0 a b]
  · simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum]
    linarith
  · simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, hcol]
    split_ifs with h1 h2 h3
    · exact absurd (h1.symm.trans h2) hij
    · linarith [hmD b]
    · rw [h3]; linarith
    · linarith [hmD b]
  · simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, hrow]
    split_ifs with h1 h2 h3
    · exact absurd (h1.symm.trans h2) hij.symm
    · linarith [hmC a]
    · rw [h3]; linarith
    · linarith [hmC a]

/-- **Mismatched-transfer inversion lower bound on lost revenue** (Corollary 4,
, Section IV.C, lines 374–376): whenever correcting an inverted trade of mass
$\delta$ from $(j, i)$ back to $(i, j)$ in a transport plan $m$ yields a valid transport plan,
the lost revenue $h_{\tilde X}(p) - \langle x(m), p \rangle$ is at least the exact inversion
loss $\delta (1 + 1/\eta^2)(p_j - p_i)$. -/
theorem mismatched_transfer_loss {Pmax Δt η B : ℝ} (hη : 0 < η)
    (m : Fin n → Fin n → ℝ) {i j : Fin n} {δ : ℝ}
    (hm' : IsValidTransport Pmax Δt η B
      (m - singlePairTransport δ j i + singlePairTransport δ i j))
    (p : Fin n → ℝ) :
    δ * (1 + 1 / η ^ 2) * (p j - p i) ≤
      supportFun (relaxedStorageSet Pmax Δt η B) p - revenue (transportSchedule η m) p := by
  have hrev := revenue_le_supportFun (isCompact_relaxedStorageSet Pmax Δt η B)
    (transportSchedule_mem_relaxedStorageSet hη hm') p
  rw [transportSchedule_add, transportSchedule_sub, revenue_add_left, revenue_sub_left,
    ← pairTradeSchedule_def, ← pairTradeSchedule_def] at hrev
  linarith [inversion_loss_exact hη δ i j p]

/-- Expected-revenue shortfall lower bound on $(\Omega, P)$: if a measurable valid transport
policy $m(\omega)$ places positive mass on an almost-everywhere unprofitable pair $(j, i)$, the
gap $V_\star - \mathbb{E}[\langle x(m), \Pi \rangle]$ is bounded below by the expected realized
loss $\mathbb{E}[m_{ji}(\Pi_j / \eta^2 - \Pi_i)]$. -/
theorem clairvoyantValue_sub_expectedRevenue_ge_of_pair {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Pmax Δt η B : ℝ} (hP : 0 ≤ Pmax * Δt) (hη : 0 < η) (hB : 0 ≤ B)
    {P : Measure[mΩ] Ω} {π : Ω → Fin n → ℝ} (hInt : Integrable π P)
    {m : Ω → Fin n → Fin n → ℝ}
    (hm_meas : AEStronglyMeasurable (fun ω ↦ transportSchedule η (m ω)) P)
    (hm_valid : ∀ᵐ ω ∂P, IsValidTransport Pmax Δt η B (m ω))
    (j i : Fin n)
    (hInt_loss : Integrable (fun ω ↦ m ω j i * (π ω j / η ^ 2 - π ω i)) P) :
    (∫ ω, m ω j i * (π ω j / η ^ 2 - π ω i) ∂P) ≤
      clairvoyantValue (relaxedStorageSet Pmax Δt η B) P π -
        expectedRevenue P (fun ω ↦ transportSchedule η (m ω)) π := by
  have hX := isCompact_relaxedStorageSet (n := n) Pmax Δt η B
  have hInt_rev := integrable_revenue_of_ae_mem_isCompact hX hm_meas
    (hm_valid.mono fun _ hω ↦ transportSchedule_mem_relaxedStorageSet hη hω) hInt
  have hInt_sup := integrable_supportFun_of_integrable hX
    (relaxedStorageSet_nonempty (n := n) (η := η) hP hB) hInt
  rw [clairvoyantValue_def, expectedRevenue_def, ← integral_sub hInt_sup hInt_rev]
  refine integral_mono_ae hInt_loss (hInt_sup.sub hInt_rev) (hm_valid.mono fun ω hω ↦ ?_)
  simpa only [Finset.sum_singleton] using
    unprofitable_transfers_le_suboptimality hη hω (π ω) {(j, i)}

end InversionLossAndMismatch

/-! ### Corollary 4 (Part 3): Explicit MSE-vs-order separation witness -/

section MseVsOrderSeparation

private theorem mse_witness_opt_eq_of_gt {p : Fin 2 → ℝ} (hp : p 1 < p 0) {x : Fin 2 → ℝ}
    (hx : x ∈ relaxedStorageSet (n := 2) 1 1 1 1)
    (hrev : revenue x p = supportFun (relaxedStorageSet (n := 2) 1 1 1 1) p) :
    x = ![1, -1] := by
  have hmem : (![1, -1] : Fin 2 → ℝ) ∈ relaxedStorageSet (n := 2) 1 1 1 1 :=
    mem_relaxedStorageSet_one_iff.mpr ⟨by norm_num [Fin.sum_univ_two],
      by norm_num [Optimization.l1Norm_def, Fin.sum_univ_two],
      fun t ↦ by fin_cases t <;> norm_num⟩
  have hle := revenue_le_supportFun (isCompact_relaxedStorageSet 1 1 1 1) hmem p
  rw [← hrev] at hle; norm_num [revenue_eq_sum, Fin.sum_univ_two] at hle
  rcases mem_relaxedStorageSet_one_iff.mp hx with ⟨hsum, _, hbd⟩
  simp only [Fin.sum_univ_two] at hsum
  have h1 : x 0 * p 0 + x 1 * p 1 = x 0 * (p 0 - p 1) := by linear_combination p 1 * hsum
  have hx0 : 1 ≤ x 0 :=
    le_of_mul_le_mul_right (by linarith : (1 : ℝ) * (p 0 - p 1) ≤ _) (sub_pos.mpr hp)
  have := (abs_le.mp (hbd 0)).2; ext t; fin_cases t <;> simp <;> linarith

private theorem mse_witness_opt_eq_of_lt {p : Fin 2 → ℝ} (hp : p 0 < p 1) {x : Fin 2 → ℝ}
    (hx : x ∈ relaxedStorageSet (n := 2) 1 1 1 1)
    (hrev : revenue x p = supportFun (relaxedStorageSet (n := 2) 1 1 1 1) p) :
    x = ![-1, 1] := by
  have hmem : (![-1, 1] : Fin 2 → ℝ) ∈ relaxedStorageSet (n := 2) 1 1 1 1 :=
    mem_relaxedStorageSet_one_iff.mpr ⟨by norm_num [Fin.sum_univ_two],
      by norm_num [Optimization.l1Norm_def, Fin.sum_univ_two],
      fun t ↦ by fin_cases t <;> norm_num⟩
  have hle := revenue_le_supportFun (isCompact_relaxedStorageSet 1 1 1 1) hmem p
  rw [← hrev] at hle; norm_num [revenue_eq_sum, Fin.sum_univ_two] at hle
  rcases mem_relaxedStorageSet_one_iff.mp hx with ⟨hsum, _, hbd⟩
  simp only [Fin.sum_univ_two] at hsum
  have h1 : x 0 * p 0 + x 1 * p 1 = x 1 * (p 1 - p 0) := by linear_combination p 0 * hsum
  have hx1 : 1 ≤ x 1 :=
    le_of_mul_le_mul_right (by linarith : (1 : ℝ) * (p 1 - p 0) ≤ _) (sub_pos.mpr hp)
  have := (abs_le.mp (hbd 1)).2; ext t; fin_cases t <;> simp <;> linarith

/-- **MSE-vs-order separation witness** (Corollary 4,  & Section VI.C,
lines 563–571): on `relaxedStorageSet (n := 2) 1 1 1 1`, there exist strictly positive price
vectors `p_true`, `p_low`, and `p_high` such that `p_low` has strictly smaller mean squared error
relative to `p_true` than `p_high`, yet reverses the interval ordering and earns strictly negative
true revenue (`< 0`), whereas `p_high` preserves the ordering and attains the full support
function $h_{\tilde X}(p_{\mathrm{true}}) > 0$ despite its large MSE. -/
theorem exists_mse_vs_order_separation_witness :
    let X := relaxedStorageSet (n := 2) 1 1 1 1
    ∃ p_true p_low p_high : Fin 2 → ℝ,
      (∀ t : Fin 2, 0 < p_true t ∧ 0 < p_low t ∧ 0 < p_high t) ∧
      (∑ t : Fin 2, (p_low t - p_true t) ^ 2) / 2 <
        (∑ t : Fin 2, (p_high t - p_true t) ^ 2) / 2 ∧
      p_true 0 < p_true 1 ∧ p_low 1 < p_low 0 ∧
      (∀ i j : Fin 2, p_high i ≤ p_high j ↔ p_true i ≤ p_true j) ∧
      revenue (canonicalGreedySchedule 1 1 1 1 p_low) p_true < 0 ∧
      0 < revenue (canonicalGreedySchedule 1 1 1 1 p_high) p_true ∧
      revenue (canonicalGreedySchedule 1 1 1 1 p_high) p_true = supportFun X p_true ∧
      revenue (optSchedule X p_low) p_true < 0 ∧
      revenue (optSchedule X p_high) p_true = supportFun X p_true := by
  let X := relaxedStorageSet (n := 2) 1 1 1 1
  let p_true : Fin 2 → ℝ := ![10, 11]; let p_low : Fin 2 → ℝ := ![11, 10]
  let p_high : Fin 2 → ℝ := ![1, 100]
  have hXc := isCompact_relaxedStorageSet (n := 2) 1 1 1 1
  have hXne : X.Nonempty := relaxedStorageSet_nonempty (by norm_num) (by norm_num)
  have hcan_low : canonicalGreedySchedule 1 1 1 1 p_low = ![1, -1] := mse_witness_opt_eq_of_gt
    (by norm_num [p_low]) (canonicalGreedySchedule_mem_relaxedStorageSet (by norm_num) one_pos
      (by norm_num) p_low) (revenue_canonicalGreedySchedule_eq_supportFun (by norm_num) one_pos
      (by norm_num) p_low)
  have hopt_low : optSchedule X p_low = ![1, -1] := mse_witness_opt_eq_of_gt
    (by norm_num [p_low]) (optSchedule_mem hXc hXne p_low) (revenue_optSchedule hXc hXne p_low)
  have hcan_high : canonicalGreedySchedule 1 1 1 1 p_high = ![-1, 1] := mse_witness_opt_eq_of_lt
    (by norm_num [p_high]) (canonicalGreedySchedule_mem_relaxedStorageSet (by norm_num) one_pos
      (by norm_num) p_high) (revenue_canonicalGreedySchedule_eq_supportFun (by norm_num) one_pos
      (by norm_num) p_high)
  have hopt_high : optSchedule X p_high = ![-1, 1] := mse_witness_opt_eq_of_lt
    (by norm_num [p_high]) (optSchedule_mem hXc hXne p_high) (revenue_optSchedule hXc hXne p_high)
  have h_ord : ∀ i j : Fin 2, p_high i ≤ p_high j ↔ p_true i ≤ p_true j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [p_high, p_true]
  have h_sup : revenue (canonicalGreedySchedule 1 1 1 1 p_high) p_true = supportFun X p_true :=
    (ordinal_sufficiency_relaxed_one (by norm_num) (by norm_num) h_ord).2.2.2
  refine ⟨p_true, p_low, p_high, fun t ↦ by fin_cases t <;> norm_num [p_true, p_low, p_high],
    by norm_num [Fin.sum_univ_two, p_true, p_low, p_high], by norm_num [p_true],
    by norm_num [p_low], h_ord, ?_, ?_, h_sup, ?_, ?_⟩
  · rw [hcan_low]; norm_num [revenue_eq_sum, Fin.sum_univ_two, p_true]
  · rw [hcan_high]; norm_num [revenue_eq_sum, Fin.sum_univ_two, p_true]
  · rw [hopt_low]; norm_num [revenue_eq_sum, Fin.sum_univ_two, p_true]
  · rw [hopt_high, ← hcan_high]; exact h_sup

end MseVsOrderSeparation

end Papers.arxiv_2608_08377
