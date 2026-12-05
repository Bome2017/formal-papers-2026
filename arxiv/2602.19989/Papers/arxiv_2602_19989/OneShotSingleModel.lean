module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Stefano Della Fiore, "New
   bounds for (weak) sequenceability in $\mathbb{Z}_k$", arXiv:2602.19989,
   https://arxiv.org/abs/2602.19989v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SubsetSequencing.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2602_19989.Acceptability
public import Papers.arxiv_2602_19989.OneShotBlocks
public import Papers.arxiv_2602_19989.OneShotIntervalSlicing

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# One-Shot Single-Block Model and Deterministic Exclusions (`s = 1`)

Constructs the single-block (`s = 1`) one-shot probability space, realized sequence ordering, and
deterministic zero-sum exclusion lemma (`arXiv:2602.19989v1`, Section 2.3):

1. **Single-block sample space and measure (`SingleVal`, `singleGoodSupport`, `singleMeasure`,
   `oneShotSeqSingle`)**: single-permutation conditioned space enforcing simultaneous head
   acceptability on `[0, q)` and reversed tail acceptability on `[3 * q, 4 * q)`, with support
   cardinality lower bound (`≥ (m!) / 2`), probability-measure proof, and `Finset.IsOrdering`
   preservation.
2. **Deterministic non-vanishing (`oneShotSeqSingle_deterministic_ne_zero`)**: shows every proper
   nonempty subinterval with block slice count `cnt = 0`, `cnt = m`, interior to `D₀`, `cnt ≤ K`,
   or `m - K ≤ cnt` has nonzero sum for every `c ∈ singleGoodSupport`.

## Main declarations

* `Papers.arxiv_2602_19989.SingleVal`, `Papers.arxiv_2602_19989.singleGoodSupport`,
  `Papers.arxiv_2602_19989.mem_singleGoodSupport_iff`,
  `Papers.arxiv_2602_19989.card_singleGoodSupport_ge`: `s = 1` sample type and good support.
* `Papers.arxiv_2602_19989.singleMeasure`, `Papers.arxiv_2602_19989.singleMeasure_def`,
  `Papers.arxiv_2602_19989.isProbabilityMeasure_singleMeasure`: uniform measure on
  `singleGoodSupport`.
* `Papers.arxiv_2602_19989.oneShotSeqSingle`, `Papers.arxiv_2602_19989.oneShotSeqSingle_eq`,
  `Papers.arxiv_2602_19989.oneShotSeqSingle_isOrdering`,
  `Papers.arxiv_2602_19989.oneShotSeqSingle_deterministic_ne_zero`: realized `s = 1` ordering and
  deterministic interval non-vanishing.

## Source correspondence

* Section 2.3 of
  `new.tex` (`arXiv:2602.19989v1`).

## Formalization Notes

* Uses `IsAcceptableTail` on the reversed fourth quarter `bt_{3} ∘ Fin.rev` in the `s = 1` regime
  (erratum 3 of `Papers.arxiv_2602_19989.Errata`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2602_19989

open SubsetSequencing

/-! ### 1. Single-Block Sample Space, Measure, and Ordering (`s = 1`) -/

/-- Wrapped permutation sample for the `s = 1` regime so `MeasurableSpace` and
`MeasurableSingletonClass` instances are non-orphan. -/
structure SingleVal (m : ℕ) : Type where
  /-- The underlying permutation of `Fin m`. -/
  raw : Equiv.Perm (Fin m)
  deriving DecidableEq

instance instFintypeSingleVal (m : ℕ) : Fintype (SingleVal m) :=
  Fintype.ofEquiv (Equiv.Perm (Fin m)) ⟨SingleVal.mk, SingleVal.raw, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instMeasurableSpaceSingleVal (m : ℕ) : MeasurableSpace (SingleVal m) := ⊤

instance instMeasurableSingletonClassSingleVal (m : ℕ) :
    MeasurableSingletonClass (SingleVal m) :=
  ⟨fun _ ↦ trivial⟩

/-- Good permutations in the `s = 1` regime: first quarter acceptable head and reversed fourth
quarter acceptable tail. -/
noncomputable def singleGoodSupport {G : Type*} [AddCommGroup G] [DecidableEq G]
    {m q m_p m_n : ℕ} (hq : m = 4 * q) {D₀ : Finset G} (e₀ : Fin m ≃ D₀)
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G) (K : ℕ) : Finset (SingleVal m) :=
  Finset.univ.filter fun c : SingleVal m ↦
    IsAcceptableHead p n δ K (fun i : Fin q ↦ (e₀ (c.raw ⟨i.1, by omega⟩)).1) ∧
      IsAcceptableTail p n δ K
        ((fun r : Fin q ↦ (e₀ (c.raw ⟨3 * q + r.1, by omega⟩)).1) ∘ Fin.rev)

@[simp, grind =]
theorem mem_singleGoodSupport_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    {m q m_p m_n : ℕ} {hq : m = 4 * q} {D₀ : Finset G} {e₀ : Fin m ≃ D₀}
    {p : Fin m_p → G} {n : Fin m_n → G} {δ : G} {K : ℕ} {c : SingleVal m} :
    c ∈ singleGoodSupport hq e₀ p n δ K ↔
      IsAcceptableHead p n δ K (fun i : Fin q ↦ (e₀ (c.raw ⟨i.1, by omega⟩)).1) ∧
        IsAcceptableTail p n δ K
          ((fun r : Fin q ↦ (e₀ (c.raw ⟨3 * q + r.1, by omega⟩)).1) ∘ Fin.rev) := by
  simp [singleGoodSupport]

theorem card_singleGoodSupport_ge {G : Type*} [AddCommGroup G] [DecidableEq G]
    {m q K m_p m_n : ℕ} (hq : m = 4 * q) (hK_pos : 1 ≤ K) (hKm : 4 * K ≤ m)
    (hK_sqrt : (K : ℝ) ≤ (1 / 2000 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ))
    {D₀ : Finset G} (hD₀ : AddDissociated (D₀ : Set G)) (e₀ : Fin m ≃ D₀)
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G)
    (hp : let Y_p : Fin K → Finset G := fun j ↦
        (subsetSumsEq (j.1 + 1) D₀).image (-·) ∪
          (subsetSumsEq (j.1 + 1) D₀).image (fun z ↦ -δ + z)
      ∀ (j : Fin K) (L : ℕ), 0 < L →
        (#(initialSegmentSums p ∩ Y_p j) : ℝ) ≤
          (#(Y_p j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_p i) : ℝ))
    (hn : let Y_n : Fin K → Finset G := fun j ↦
        (subsetSumsEq (j.1 + 1) D₀).image (-·) ∪
          (subsetSumsEq (j.1 + 1) D₀).image (fun z ↦ -δ + z)
      ∀ (j : Fin K) (L : ℕ), 0 < L →
        (#(initialSegmentSums n ∩ Y_n j) : ℝ) ≤
          (#(Y_n j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_n i) : ℝ)) :
    Nat.factorial m ≤ 2 * #(singleGoodSupport hq e₀ p n δ K) ∧
      (singleGoodSupport hq e₀ p n δ K).Nonempty := by
  have hboth := card_acceptableHead_and_tail_ge hq hK_pos hKm hK_sqrt hD₀ e₀ p n δ hp hn
  have hcard : #(singleGoodSupport hq e₀ p n δ K) =
      #(Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
        IsAcceptableHead p n δ K (fun i : Fin q ↦ (e₀ (π ⟨i.1, by omega⟩)).1) ∧
          IsAcceptableTail p n δ K
            ((fun r : Fin q ↦ (e₀ (π ⟨3 * q + r.1, by omega⟩)).1) ∘ Fin.rev))) :=
    Finset.card_bij (fun c _ ↦ c.raw)
      (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_singleGoodSupport_iff.mp hc⟩)
      (fun c₁ _ c₂ _ h ↦ by cases c₁; cases c₂; simp_all)
      (fun π hπ ↦ ⟨⟨π⟩, mem_singleGoodSupport_iff.mpr (Finset.mem_filter.mp hπ).2, rfl⟩)
  rw [hcard]
  obtain ⟨π, hπ⟩ := hboth.2.2
  exact ⟨hboth.2.1, ⟨⟨π⟩, mem_singleGoodSupport_iff.mpr (Finset.mem_filter.mp hπ).2⟩⟩

/-- The uniform probability measure on `singleGoodSupport` for `s = 1`. -/
noncomputable def singleMeasure {G : Type*} [AddCommGroup G] [DecidableEq G]
    {m q m_p m_n : ℕ} (hq : m = 4 * q) {D₀ : Finset G} (e₀ : Fin m ≃ D₀)
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G) (K : ℕ) :
    MeasureTheory.Measure (SingleVal m) :=
  ProbabilityTheory.uniformOn (singleGoodSupport hq e₀ p n δ K : Set (SingleVal m))

/-- Definitional unfolding of `singleMeasure`. -/
theorem singleMeasure_def {G : Type*} [AddCommGroup G] [DecidableEq G]
    {m q m_p m_n : ℕ} (hq : m = 4 * q) {D₀ : Finset G} (e₀ : Fin m ≃ D₀)
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G) (K : ℕ) :
    singleMeasure hq e₀ p n δ K =
      ProbabilityTheory.uniformOn (singleGoodSupport hq e₀ p n δ K : Set (SingleVal m)) := by
  simp only [singleMeasure]

theorem isProbabilityMeasure_singleMeasure {G : Type*} [AddCommGroup G] [DecidableEq G]
    {m q K m_p m_n : ℕ} (hq : m = 4 * q) {D₀ : Finset G} (e₀ : Fin m ≃ D₀)
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G)
    (hne : (singleGoodSupport hq e₀ p n δ K).Nonempty) :
    MeasureTheory.IsProbabilityMeasure (singleMeasure hq e₀ p n δ K) := by
  dsimp only [singleMeasure]
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn (Finset.finite_toSet _) hne

/-- The realized sequence `rev p, π(D₀), n` in the `s = 1` regime (`M = 1` block of length `m`).
-/
noncomputable def oneShotSeqSingle {G : Type*} {m m_p m_n : ℕ} {D₀ : Finset G}
    (e₀ : Fin m ≃ D₀) (p : Fin m_p → G) (n : Fin m_n → G) (c : SingleVal m) :
    Fin (m_p + 1 * m + m_n) → G :=
  revConcatBlocks p (fun (_ : Fin 1) j ↦ (e₀ (c.raw j)).1) n

/-- Definitional unfolding of `oneShotSeqSingle`. -/
theorem oneShotSeqSingle_eq {G : Type*} {m m_p m_n : ℕ} {D₀ : Finset G}
    (e₀ : Fin m ≃ D₀) (p : Fin m_p → G) (n : Fin m_n → G) (c : SingleVal m) :
    oneShotSeqSingle e₀ p n c =
      revConcatBlocks p (fun (_ : Fin 1) j ↦ (e₀ (c.raw j)).1) n := by
  simp only [oneShotSeqSingle]

theorem oneShotSeqSingle_isOrdering {G : Type*} [DecidableEq G] {m : ℕ}
    {P N D₀ A : Finset G} (e₀ : Fin m ≃ D₀) {p : Fin #P → G} {n : Fin #N → G}
    (hp : P.IsOrdering p) (hn : N.IsOrdering n) (hPN : Disjoint P N)
    (hPD : Disjoint P D₀) (hND : Disjoint N D₀)
    (hunion : P ∪ N ∪ D₀ = A) (hcard : #P + 1 * m + #N = #A) (c : SingleVal m) :
    A.IsOrdering (oneShotSeqSingle e₀ p n c ∘ Fin.cast hcard.symm) := by
  have hunion' : P ∪ N ∪ Finset.univ.biUnion (fun _ : Fin 1 ↦ D₀) = A := by
    simpa using hunion
  rw [oneShotSeqSingle_eq]
  refine revConcatBlocks_isOrdering hp (fun _ ↦ ⟨?_, fun j ↦ (e₀ (c.raw j)).2⟩) hn hPN
    (fun _ ↦ hPD) (fun _ ↦ hND) (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
    hunion' hcard
  intro j₁ j₂ hEq
  exact c.raw.injective (e₀.injective (Subtype.ext hEq))

/-! ### 2. Deterministic Non-Vanishing (`s = 1`) -/

private lemma filter_P_empty_of_le (m_p l r : ℕ) (hl : m_p ≤ l) :
    Finset.univ.filter (fun i : Fin m_p ↦ l ≤ m_p - 1 - i.1 ∧ m_p - 1 - i.1 ≤ r) = ∅ := by
  ext i
  have := i.2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  omega

private lemma filter_P_eq_of_le (m_p l r : ℕ) (hr : m_p ≤ r) :
    Finset.univ.filter (fun i : Fin m_p ↦ l ≤ m_p - 1 - i.1 ∧ m_p - 1 - i.1 ≤ r) =
      Finset.univ.filter (fun i : Fin m_p ↦ l ≤ m_p - 1 - i.1) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
  intro _
  omega

private lemma filter_N_empty_of_lt (m_p m m_n l r : ℕ) (hr : r < m_p + m) :
    Finset.univ.filter (fun j : Fin m_n ↦
      l ≤ m_p + 1 * m + j.1 ∧ m_p + 1 * m + j.1 ≤ r) = ∅ := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  omega

private lemma filter_N_eq_of_le (m_p m m_n l r : ℕ) (hl : l ≤ m_p + m) :
    Finset.univ.filter (fun j : Fin m_n ↦
        l ≤ m_p + 1 * m + j.1 ∧ m_p + 1 * m + j.1 ≤ r) =
      Finset.univ.filter (fun j : Fin m_n ↦ m_p + 1 * m + j.1 ≤ r) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro _
  omega

private lemma sum_single_perm_eq_delta {G : Type*} [AddCommGroup G] {m : ℕ}
    {D₀ : Finset G} (e₀ : Fin m ≃ D₀) {δ : G} (hδ_def : δ = ∑ d ∈ D₀, d) (c : SingleVal m) :
    ∑ j : Fin m, (e₀ (c.raw j)).1 = δ := by
  rw [hδ_def, ← Finset.sum_coe_sort D₀]
  exact Fintype.sum_equiv (c.raw.trans e₀) _ (fun d : D₀ ↦ d.1) (fun _ ↦ rfl)

private lemma single_zero_slice_ne_zero {G : Type*} [AddCommGroup G] {m m_p m_n t_weak : ℕ}
    (hm_pos : 0 < m) {p : Fin m_p → G} {t : Fin 1 → Fin m → G} {n : Fin m_n → G} {δ : G}
    (hseq : IsWeakPartialSumSequencing t_weak (revConcatMid p δ n)) {l r : ℕ} (hlr : l ≤ r)
    (hr : r < m_p + 1 * m + m_n) (ht : r - l + 1 ≤ t_weak)
    (h0 : intervalSliceCount m_p m l r (0 : Fin 1) = 0) :
    revConcatBlocksIntervalSum p t n l r ≠ 0 := by
  refine sum_revConcatBlocks_inside_P_or_N_ne_zero
    ((one_mul m).symm ▸ hm_pos : 0 < 1 * m) hseq hlr hr ht fun idx ↦ ?_
  rw [Subsingleton.elim idx 0]
  exact h0

private lemma single_full_slice_ne_zero {G : Type*} [AddCommGroup G] {m m_p m_n t_weak : ℕ}
    (hm_pos : 0 < m) {p : Fin m_p → G} {t : Fin 1 → Fin m → G} {n : Fin m_n → G} {δ : G}
    (hseq : IsWeakPartialSumSequencing t_weak (revConcatMid p δ n))
    (hsum_δ : ∑ idx : Fin 1, ∑ j : Fin m, t idx j = δ) {l r : ℕ}
    (hr : r < m_p + 1 * m + m_n) (hlen : r - l + 1 < m_p + 1 * m + m_n)
    (ht : r - l + 1 ≤ t_weak) (hm : intervalSliceCount m_p m l r (0 : Fin 1) = m) :
    revConcatBlocksIntervalSum p t n l r ≠ 0 := by
  rw [intervalSliceCount_eq_q_iff m_p m l r (0 : Fin 1) hm_pos] at hm
  exact sum_revConcatBlocks_all_blocks_ne_zero ((one_mul m).symm ▸ hm_pos : 0 < 1 * m)
    hseq hsum_δ (by simpa using hm.1) (by simpa using hm.2) hr hlen ht

private lemma single_interior_ne_zero {G : Type*} [AddCommGroup G]
    {m m_p m_n : ℕ} {D₀ : Finset G} (hD₀ : AddDissociated (D₀ : Set G)) (e₀ : Fin m ≃ D₀)
    {p : Fin m_p → G} {n : Fin m_n → G} (c : SingleVal m)
    {l r : ℕ} (hlr : l ≤ r) (hl_in : m_p ≤ l) (hr_in : r < m_p + m) :
    revConcatBlocksIntervalSum p (fun (_ : Fin 1) j ↦ (e₀ (c.raw j)).1) n l r ≠ 0 := by
  classical
  rw [revConcatBlocksIntervalSum_decomp, filter_P_empty_of_le m_p l r hl_in, Finset.sum_empty,
    zero_add, filter_N_empty_of_lt m_p m m_n l r hr_in, Finset.sum_empty, add_zero,
    Fin.sum_univ_one]
  let f : Fin m → G := fun j ↦ (e₀ (c.raw j)).1
  let S := (intervalSliceFinset m_p m l r (0 : Fin 1)).image f
  have hS_sub : S ⊆ D₀ := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact (e₀ _).2
  have hS_ne : S.Nonempty := by
    have hk : (intervalSliceFinset m_p m l r (0 : Fin 1)).Nonempty := by
      rw [← Finset.card_pos, card_intervalSliceFinset_eq]
      rw [intervalSliceCount_def]
      omega
    exact Finset.Nonempty.image hk _
  have hsum_eq : ∑ j ∈ intervalSliceFinset m_p m l r (0 : Fin 1), f j = ∑ x ∈ S, x := by
    dsimp only [S]
    exact (Finset.sum_image (f := id) fun j₁ _ j₂ _ h ↦
      c.raw.injective (e₀.injective (Subtype.ext h))).symm
  change ∑ j ∈ intervalSliceFinset m_p m l r (0 : Fin 1), f j ≠ 0
  rw [hsum_eq]
  exact addDissociated_sum_ne_zero hD₀ hS_sub hS_ne

private lemma partialSum_prefix_congr {G : Type*} [AddCommGroup G] {m q : ℕ} (hq : m = 4 * q)
    (f : Fin m → G) (g : Fin q → G)
    (hfg : ∀ (u : Fin m) (i : Fin q), u.1 = i.1 → u.1 < q → f u = g i)
    {k : ℕ} (hk1 : 1 ≤ k) (hkq : k ≤ q) :
    partialSum f ⟨k - 1, by omega⟩ = partialSum g ⟨k - 1, by omega⟩ := by
  simp only [partialSum_eq_sum_filter]
  refine Finset.sum_bij (fun u hu ↦ ⟨u.1, by
      have hm := (Finset.mem_filter.mp hu).2; simp only [Fin.le_def] at hm; omega⟩)
    (fun u hu ↦ by
      have hm := (Finset.mem_filter.mp hu).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [Fin.le_def] at hm ⊢; omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i hi ↦ by
      have hm := (Finset.mem_filter.mp hi).2
      refine ⟨⟨i.1, by have := i.2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [Fin.le_def] at hm ⊢; omega⟩,
        Fin.ext rfl⟩)
    (fun u hu ↦ by
      have hm := (Finset.mem_filter.mp hu).2
      simp only [Fin.le_def] at hm
      exact hfg u _ rfl (by omega))

private lemma partialSum_head_eq {G : Type*} [AddCommGroup G] {m q : ℕ} (hq : m = 4 * q)
    {D₀ : Finset G} (e₀ : Fin m ≃ D₀) (c : SingleVal m)
    {k : ℕ} (hk1 : 1 ≤ k) (hkq : k ≤ q) :
    partialSum (fun j : Fin m ↦ (e₀ (c.raw j)).1) ⟨k - 1, by omega⟩ =
      partialSum (fun i : Fin q ↦ (e₀ (c.raw ⟨i.1, by omega⟩)).1) ⟨k - 1, by omega⟩ :=
  partialSum_prefix_congr hq _ _ (fun _ _ hij _ ↦ by
    congr 3
    exact Fin.ext hij) hk1 hkq

private lemma partialSum_tail_eq {G : Type*} [AddCommGroup G] {m q : ℕ} (hq : m = 4 * q)
    {D₀ : Finset G} (e₀ : Fin m ≃ D₀) (c : SingleVal m)
    {k : ℕ} (hk1 : 1 ≤ k) (hkq : k ≤ q) :
    partialSum (fun u : Fin m ↦ (e₀ (c.raw u.rev)).1) ⟨k - 1, by omega⟩ =
      partialSum ((fun u : Fin q ↦ (e₀ (c.raw ⟨3 * q + u.1, by omega⟩)).1) ∘ Fin.rev)
        ⟨k - 1, by omega⟩ :=
  partialSum_prefix_congr hq _ _ (fun u i hij huq ↦ by
    dsimp [Fin.rev]
    congr 3
    exact Fin.ext (by dsimp; omega)) hk1 hkq

private lemma sum_filter_ge_eq_partialSum_rev {G : Type*} [AddCommGroup G] {m : ℕ}
    (f : Fin m → G) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - k ≤ j.1), f j =
      partialSum (fun u : Fin m ↦ f u.rev) ⟨k - 1, by omega⟩ := by
  rw [partialSum_eq_sum_filter]
  refine Finset.sum_bij (fun j _ ↦ j.rev)
    (fun j hj ↦ by
      have hm := (Finset.mem_filter.mp hj).2
      have hrev := Fin.val_rev j
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [Fin.le_def]; omega⟩)
    (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun u hu ↦ by
      have hm := (Finset.mem_filter.mp hu).2
      simp only [Fin.le_def] at hm
      have hrev := Fin.val_rev u
      exact ⟨u.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, Fin.rev_rev u⟩)
    (fun j _ ↦ by simp)

/-- In the `s = 1` regime, every proper nonempty subinterval with `cnt = 0`, `cnt = m`,
entirely inside `D₀`, `cnt ≤ K`, or `m - K ≤ cnt` deterministically has nonzero sum for
`c ∈ singleGoodSupport`. -/
theorem oneShotSeqSingle_deterministic_ne_zero {G : Type*} [AddCommGroup G] [DecidableEq G]
    {m q K m_p m_n t_weak : ℕ} (hq : m = 4 * q) (hK1 : 1 ≤ K) (hKq : 4 * K ≤ q)
    {D₀ : Finset G} (hD₀ : AddDissociated (D₀ : Set G)) (e₀ : Fin m ≃ D₀)
    {p : Fin m_p → G} {n : Fin m_n → G} {δ : G} (hδ_def : δ = ∑ d ∈ D₀, d)
    (hseq : IsWeakPartialSumSequencing t_weak (revConcatMid p δ n))
    (c : SingleVal m) (hc : c ∈ singleGoodSupport hq e₀ p n δ K)
    {l r : ℕ} (hlr : l ≤ r) (hr : r < m_p + 1 * m + m_n)
    (hlen : r - l + 1 < m_p + 1 * m + m_n) (ht : r - l + 1 ≤ t_weak)
    (hdet : let cnt := intervalSliceCount m_p m l r (0 : Fin 1)
      cnt = 0 ∨ cnt = m ∨ (m_p ≤ l ∧ r < m_p + m) ∨ cnt ≤ K ∨ m - K ≤ cnt) :
    revConcatBlocksIntervalSum p (fun (_ : Fin 1) j ↦ (e₀ (c.raw j)).1) n l r ≠ 0 := by
  let t : Fin 1 → Fin m → G := fun _ j ↦ (e₀ (c.raw j)).1
  change revConcatBlocksIntervalSum p t n l r ≠ 0
  have hm_pos : 0 < m := by omega
  have htot_δ : ∑ j : Fin m, t 0 j = δ := sum_single_perm_eq_delta e₀ hδ_def c
  have hsum_δ : ∑ idx : Fin 1, ∑ j : Fin m, t idx j = δ := by
    rw [Fin.sum_univ_one]; exact htot_δ
  have hcond := mem_singleGoodSupport_iff.mp hc
  rcases hdet with h0 | hm | ⟨hl_in, hr_in⟩ | hleK | hge_mK
  · exact single_zero_slice_ne_zero hm_pos hseq hlr hr ht h0
  · exact single_full_slice_ne_zero hm_pos hseq hsum_δ hr hlen ht hm
  · exact single_interior_ne_zero hD₀ e₀ c hlr hl_in hr_in
  · by_cases hcnt0 : intervalSliceCount m_p m l r (0 : Fin 1) = 0
    · exact single_zero_slice_ne_zero hm_pos hseq hlr hr ht hcnt0
    have hcnt_pos : 0 < intervalSliceCount m_p m l r (0 : Fin 1) := Nat.pos_of_ne_zero hcnt0
    by_cases hl_lt : l < m_p
    · by_cases hr_ge : m_p + m ≤ r
      · have hm_cnt : intervalSliceCount m_p m l r (0 : Fin 1) = m := by
          rw [intervalSliceCount_eq_q_iff m_p m l r (0 : Fin 1) hm_pos]; dsimp; omega
        omega
      · have hr_lt : r < m_p + m := Nat.lt_of_not_le hr_ge
        have hr_ge_mp : m_p ≤ r := by
          have := (intervalSliceCount_pos_iff m_p m l r (0 : Fin 1)).mp hcnt_pos
          dsimp at this; omega
        rw [revConcatBlocksIntervalSum_decomp, filter_P_eq_of_le m_p l r hr_ge_mp,
          filter_N_empty_of_lt m_p m m_n l r hr_lt, Finset.sum_empty, add_zero, Fin.sum_univ_one,
          sum_intervalSliceFinset_prefix_eq_partialSum (t := t)
            (by simp; omega) (by simp; omega) (by simp; omega)]
        let cnt := r + 1 - m_p
        have hcnt_eq : intervalSliceCount m_p m l r (0 : Fin 1) = cnt := by
          rw [intervalSliceCount_def]
          dsimp only [cnt]
          omega
        have hidx_eq : (⟨r - (m_p + (0 : Fin 1).1 * m), by simp; omega⟩ : Fin m) =
            ⟨cnt - 1, by omega⟩ :=
          Fin.ext (by simp [cnt]; omega)
        rw [hidx_eq, partialSum_head_eq hq e₀ c (by omega) (by omega)]
        have hsp_mem := suffix_rev_sum_mem_initialSegmentSums p hl_lt.le
        have hacc := (isAcceptableHead_def p n δ K _).mp hcond.1 cnt (by omega)
          (le_min (by omega) (by omega))
        intro heq0
        exact hacc (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨_, hsp_mem, (eq_neg_of_add_eq_zero_right heq0).symm⟩))
    · have hl_ge : m_p ≤ l := Nat.le_of_not_lt hl_lt
      by_cases hr_lt : r < m_p + m
      · exact single_interior_ne_zero hD₀ e₀ c hlr hl_ge hr_lt
      · have hr_ge : m_p + m ≤ r := Nat.le_of_not_lt hr_lt
        have hl_lt_top : l < m_p + m := by
          have := (intervalSliceCount_pos_iff m_p m l r (0 : Fin 1)).mp hcnt_pos
          dsimp at this; omega
        rw [revConcatBlocksIntervalSum_decomp, filter_P_empty_of_le m_p l r hl_ge, Finset.sum_empty,
          zero_add, filter_N_eq_of_le m_p m m_n l r hl_lt_top.le, Fin.sum_univ_one,
          sum_intervalSliceFinset_suffix_eq_partialSum_rev (t := t)
            (by simp; omega) (by simp; omega) (by simp; omega)]
        let cnt := m_p + m - l
        have hcnt_eq : intervalSliceCount m_p m l r (0 : Fin 1) = cnt := by
          rw [intervalSliceCount_def]
          dsimp only [cnt]
          omega
        have hidx_eq : (⟨m_p + ((0 : Fin 1).1 + 1) * m - 1 - l, by simp; omega⟩ : Fin m) =
            ⟨cnt - 1, by omega⟩ :=
          Fin.ext (by simp [cnt]; omega)
        rw [hidx_eq, partialSum_tail_eq hq e₀ c (by omega) (by omega)]
        have hsn_mem := prefix_n_sum_mem_initialSegmentSums (M := 1) (q := m) (m_p := m_p) n hr
        have hacc := (isAcceptableTail_def p n δ K _).mp hcond.2 cnt (by omega)
          (le_min (by omega) (by omega))
        intro heq0
        exact hacc (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨_, hsn_mem, (eq_neg_of_add_eq_zero_left heq0).symm⟩))
  · by_cases hcnt_full : intervalSliceCount m_p m l r (0 : Fin 1) = m
    · exact single_full_slice_ne_zero hm_pos hseq hsum_δ hr hlen ht hcnt_full
    have hcnt_lt : intervalSliceCount m_p m l r (0 : Fin 1) < m :=
      lt_of_le_of_ne (intervalSliceCount_le_q _ _ _ _ _) hcnt_full
    by_cases hl_le : l ≤ m_p
    · by_cases hr_ge : m_p + m ≤ r + 1
      · have hcnt_full : intervalSliceCount m_p m l r (0 : Fin 1) = m := by
          rw [intervalSliceCount_eq_q_iff m_p m l r (0 : Fin 1) hm_pos]; dsimp; omega
        exact absurd hcnt_full hcnt_lt.ne
      · have hr_lt : r + 1 < m_p + m := Nat.lt_of_not_le hr_ge
        have hr_ge_mp : m_p ≤ r := by
          have hpos : 0 < intervalSliceCount m_p m l r (0 : Fin 1) := by omega
          have := (intervalSliceCount_pos_iff m_p m l r (0 : Fin 1)).mp hpos
          dsimp at this; omega
        let k₂ := m_p + m - (r + 1)
        have hcnt_eq : intervalSliceCount m_p m l r (0 : Fin 1) = r + 1 - m_p := by
          rw [intervalSliceCount_def]; omega
        have hk₂_pos : 1 ≤ k₂ := by dsimp [k₂]; omega
        have hk₂_le : k₂ ≤ K := by dsimp [k₂]; omega
        have hslice_eq : ∑ j ∈ intervalSliceFinset m_p m l r (0 : Fin 1), t 0 j =
            δ - partialSum ((fun u : Fin q ↦ (e₀ (c.raw ⟨3 * q + u.1, by omega⟩)).1) ∘ Fin.rev)
              ⟨k₂ - 1, by omega⟩ := by
          rw [eq_sub_of_add_eq ((Finset.sum_add_sum_compl
            (intervalSliceFinset m_p m l r (0 : Fin 1)) (t 0)).trans htot_δ)]
          congr 1
          have hcompl : (intervalSliceFinset m_p m l r (0 : Fin 1))ᶜ =
              Finset.univ.filter (fun j : Fin m ↦ m - k₂ ≤ j.1) := by
            ext j
            simp only [Finset.mem_compl, mem_intervalSliceFinset_iff, Finset.mem_filter,
              Finset.mem_univ, true_and, k₂]
            omega
          rw [hcompl, sum_filter_ge_eq_partialSum_rev (t 0) hk₂_pos (by omega),
            partialSum_tail_eq hq e₀ c hk₂_pos (hk₂_le.trans (by omega))]
        rw [revConcatBlocksIntervalSum_decomp, filter_P_eq_of_le m_p l r hr_ge_mp,
          filter_N_empty_of_lt m_p m m_n l r (by omega), Finset.sum_empty, add_zero,
          Fin.sum_univ_one, hslice_eq]
        have hsp_mem := suffix_rev_sum_mem_initialSegmentSums p hl_le
        have hacc := (isAcceptableTail_def p n δ K _).mp hcond.2 k₂ hk₂_pos
          (le_min hk₂_le (by omega))
        intro heq0
        exact hacc (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hsp_mem,
          eq_of_sub_eq_zero (by rw [add_comm δ _, add_sub_assoc]; exact heq0)⟩))
    · have hl_lt : m_p < l := Nat.lt_of_not_le hl_le
      by_cases hr_lt : r < m_p + m
      · exact single_interior_ne_zero hD₀ e₀ c hlr hl_lt.le hr_lt
      · have hr_ge : m_p + m ≤ r := Nat.le_of_not_lt hr_lt
        let k₁ := l - m_p
        have hcnt_eq : intervalSliceCount m_p m l r (0 : Fin 1) = m_p + m - l := by
          rw [intervalSliceCount_def]; omega
        have hk₁_pos : 1 ≤ k₁ := by dsimp [k₁]; omega
        have hk₁_le : k₁ ≤ K := by dsimp [k₁]; omega
        have hslice_eq : ∑ j ∈ intervalSliceFinset m_p m l r (0 : Fin 1), t 0 j =
            δ - partialSum (fun i : Fin q ↦ (e₀ (c.raw ⟨i.1, by omega⟩)).1)
              ⟨k₁ - 1, by omega⟩ := by
          rw [eq_sub_of_add_eq ((Finset.sum_add_sum_compl
            (intervalSliceFinset m_p m l r (0 : Fin 1)) (t 0)).trans htot_δ)]
          congr 1
          rw [← partialSum_head_eq hq e₀ c hk₁_pos (hk₁_le.trans (by omega)),
            partialSum_eq_sum_filter]
          refine Finset.sum_congr (Finset.ext fun j ↦ ?_) fun _ _ ↦ rfl
          have := j.2
          simp only [Finset.mem_compl, mem_intervalSliceFinset_iff, Finset.mem_filter,
            Finset.mem_univ, true_and, Fin.le_def, k₁]
          omega
        rw [revConcatBlocksIntervalSum_decomp, filter_P_empty_of_le m_p l r hl_lt.le,
          Finset.sum_empty, zero_add, filter_N_eq_of_le m_p m m_n l r (by omega),
          Fin.sum_univ_one, hslice_eq]
        have hsn_mem := prefix_n_sum_mem_initialSegmentSums (M := 1) (q := m) (m_p := m_p) n hr
        have hacc := (isAcceptableHead_def p n δ K _).mp hcond.1 k₁ hk₁_pos
          (le_min hk₁_le (by omega))
        intro heq0
        exact hacc (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hsn_mem,
          eq_of_sub_eq_zero (by rw [← sub_add_eq_add_sub]; exact heq0)⟩))

end Papers.arxiv_2602_19989
