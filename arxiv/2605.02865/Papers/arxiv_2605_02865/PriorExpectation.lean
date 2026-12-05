module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zalán Gyenis, Miklós Rédei, Leszek
   Wroński, "Uncountably many conditionally inaccessible decisions exist in every finite
   probability space", arXiv:2605.02865, https://arxiv.org/abs/2605.02865. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02865.Defs
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prior Expectation Under Conditional Inaccessibility

Formalizes Theorem 2.4 and its Appendix proof from Zalán Gyenis, Miklós Rédei, and Leszek
Wroński, *Uncountably many conditionally inaccessible decisions exist in every finite
probability space* (`arXiv:2605.02865`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.02865».injective_ratio_of_condInaccessible`: Injectivity of the likelihood
  ratio $i \mapsto p(i)/p^*(i)$ for a conditionally $p$-inaccessible decision with nowhere-zero
  $p^*$.
- `Papers.«arxiv-2605.02865».adjacentPairPartition`: The proper non-trivial partition $\Pi_m$ of
  $\mathrm{Fin}\,n$ having $\{m, m+1\}$ as its unique $2$-element block and singletons elsewhere.
- `Papers.«arxiv-2605.02865».prefixMassDiff` and `Papers.«arxiv-2605.02865».prefixMassDiff_pos`:
  Cumulative mass differences $S_m = \sum_{i \le m} (p^*(i) - p(i)) > 0$.
- `Papers.«arxiv-2605.02865».exists_pos_weights_sub_eq_sum_adjacent`: Decomposition
  $p - p^* = \sum_{m=1}^{n-1} t_m (q_{\Pi_m} - p^*)$ with $t_m \ge 1$ and $\sum_m t_m > 1$.
- `Papers.«arxiv-2605.02865».expectedUtility_prior_lt_zero`: Theorem 2.4 — if a decision
  $\mathbb{E}_{p^*}[f_1 - f_2] > 0$ is conditionally $p$-inaccessible on a finite space with at
  least $3$ states and strictly positive prior $p$, then $\mathbb{E}_p[f_1 - f_2] < 0$.
-/

public section

namespace Papers.arxiv_2605_02865

open Finset

section TwoBlockPartitions

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The finset of blocks consisting of `{a, b}` and all singletons `{x}` for `x ∉ {a, b}`. -/
def pairPartitionParts (a b : X) : Finset (Finset X) :=
  insert ({a, b} : Finset X) ((Finset.univ \ {a, b}).image singleton)

/-- Unfolding lemma for `pairPartitionParts`. -/
lemma pairPartitionParts_def (a b : X) :
    pairPartitionParts a b =
      insert ({a, b} : Finset X) ((Finset.univ \ {a, b}).image singleton) := by
  unfold pairPartitionParts; rfl

/-- Membership characterization for `pairPartitionParts`. -/
@[simp, grind =]
lemma mem_pairPartitionParts {a b : X} {B : Finset X} :
    B ∈ pairPartitionParts a b ↔ B = {a, b} ∨ ∃ x ∉ ({a, b} : Finset X), B = {x} := by
  simp only [pairPartitionParts, Finset.mem_insert, Finset.mem_image, Finset.mem_sdiff,
    Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨x, hx, rfl⟩
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨x, hx, rfl⟩

private lemma pairPartitionParts_supIndep (a b : X) :
    (pairPartitionParts a b).SupIndep id := by
  rw [Finset.supIndep_iff_pairwiseDisjoint]
  intro B hB C hC hBC
  rw [Finset.mem_coe, mem_pairPartitionParts] at hB hC
  rw [Function.onFun, Finset.disjoint_left]
  intro x hxB hxC
  rcases hB with rfl | ⟨u, hu, rfl⟩ <;> rcases hC with rfl | ⟨v, hv, rfl⟩
  · exact hBC rfl
  · simp only [id_eq, Finset.mem_singleton] at hxC
    subst hxC
    exact hv hxB
  · simp only [id_eq, Finset.mem_singleton] at hxB
    subst hxB
    exact hu hxC
  · simp only [id_eq, Finset.mem_singleton] at hxB hxC
    subst hxB hxC
    exact hBC rfl

private lemma pairPartitionParts_sup (a b : X) :
    (pairPartitionParts a b).sup id = Finset.univ := by
  ext x
  simp only [Finset.mem_sup, id_eq, mem_pairPartitionParts, Finset.mem_univ, iff_true]
  by_cases hx : x ∈ ({a, b} : Finset X)
  · exact ⟨{a, b}, Or.inl rfl, hx⟩
  · exact ⟨{x}, Or.inr ⟨x, hx, rfl⟩, Finset.mem_singleton_self x⟩

private lemma bot_notMem_pairPartitionParts (a b : X) :
    (⊥ : Finset X) ∉ pairPartitionParts a b := by
  rw [mem_pairPartitionParts]
  rintro (h | ⟨x, _, h⟩)
  · have ha : a ∈ (⊥ : Finset X) := h ▸ Finset.mem_insert_self a {b}
    simp at ha
  · have hx : x ∈ (⊥ : Finset X) := h ▸ Finset.mem_singleton_self x
    simp at hx

/-- The partition of `Finset.univ` consisting of `{a, b}` (for `a ≠ b`) and singletons `{x}`
for `x ∉ {a, b}`. -/
def pairPartition (a b : X) (_hab : a ≠ b) : Finpartition (Finset.univ : Finset X) where
  parts := pairPartitionParts a b
  supIndep := pairPartitionParts_supIndep a b
  sup_parts := pairPartitionParts_sup a b
  bot_notMem := bot_notMem_pairPartitionParts a b

/-- The parts of `pairPartition a b hab` are `pairPartitionParts a b`. -/
@[simp, grind =]
lemma parts_pairPartition (a b : X) (hab : a ≠ b) :
    (pairPartition a b hab).parts = pairPartitionParts a b := by
  unfold pairPartition; rfl

/-- Cardinality of `(pairPartition a b hab).parts` is `Fintype.card X - 1`. -/
lemma card_parts_pairPartition (a b : X) (hab : a ≠ b) :
    (pairPartition a b hab).parts.card = Fintype.card X - 1 := by
  rw [parts_pairPartition, pairPartitionParts_def]
  have hpair_card : ({a, b} : Finset X).card = 2 := Finset.card_pair hab
  have hnot_mem : ({a, b} : Finset X) ∉ (Finset.univ \ {a, b}).image singleton := by
    simp only [Finset.mem_image]
    rintro ⟨x, _, hx⟩
    have hc := congrArg Finset.card hx
    simp [hpair_card] at hc
  rw [Finset.card_insert_of_notMem hnot_mem,
    Finset.card_image_of_injective _ Finset.singleton_injective,
    Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hpair_card]
  have h2 : 2 ≤ Fintype.card X := by
    rw [← Finset.card_univ, ← hpair_card]
    exact Finset.card_le_card (Finset.subset_univ _)
  omega

/-- For `3 ≤ Fintype.card X`, `pairPartition a b hab` belongs to `properPartitions X`. -/
lemma pairPartition_mem_properPartitions (hX : 3 ≤ Fintype.card X) {a b : X} (hab : a ≠ b) :
    pairPartition a b hab ∈ properPartitions X := by
  rw [mem_properPartitions, card_parts_pairPartition]
  omega

/-- Point-mass formula for `jeffreyPosterior pStar p (pairPartition a b hab)` at `i ∉ {a, b}`. -/
lemma toReal_jeffreyPosterior_pairPartition_of_ne {pStar p : PMF X}
    (hp : ∀ i, 0 < (p i).toReal) {a b : X} (hab : a ≠ b) {i : X} (hia : i ≠ a) (hib : i ≠ b) :
    (jeffreyPosterior pStar p (pairPartition a b hab) i).toReal = (pStar i).toReal := by
  have hi_not : i ∉ ({a, b} : Finset X) := by
    simp [hia, hib]
  have hmem : ({i} : Finset X) ∈ (pairPartition a b hab).parts := by
    rw [parts_pairPartition, mem_pairPartitionParts]
    exact Or.inr ⟨i, hi_not, rfl⟩
  rw [toReal_jeffreyPosterior_apply_of_mem hp _ hmem (Finset.mem_singleton_self i)]
  simp only [eventProb_def, Finset.sum_singleton]
  have hpi : (p i).toReal ≠ 0 := (hp i).ne'
  field_simp [hpi]

/-- Point-mass formula for `jeffreyPosterior pStar p (pairPartition a b hab)` at `i ∈ {a, b}`. -/
lemma toReal_jeffreyPosterior_pairPartition_of_mem {pStar p : PMF X}
    (hp : ∀ i, 0 < (p i).toReal) {a b : X} (hab : a ≠ b) {i : X} (hi : i = a ∨ i = b) :
    (jeffreyPosterior pStar p (pairPartition a b hab) i).toReal =
      ((pStar a).toReal + (pStar b).toReal) / ((p a).toReal + (p b).toReal) * (p i).toReal := by
  have hi_pair : i ∈ ({a, b} : Finset X) := by
    simp [hi]
  have hmem : ({a, b} : Finset X) ∈ (pairPartition a b hab).parts := by
    rw [parts_pairPartition, mem_pairPartitionParts]
    exact Or.inl rfl
  rw [toReal_jeffreyPosterior_apply_of_mem hp _ hmem hi_pair]
  simp only [eventProb_def, Finset.sum_pair hab]
  ring

end TwoBlockPartitions

section BlindSpotAndInjectivity

private lemma pmf_eq_iff_toReal_eq {X : Type*} (q₁ q₂ : PMF X) :
    q₁ = q₂ ↔ ∀ i : X, (q₁ i).toReal = (q₂ i).toReal := by
  constructor
  · rintro rfl _; rfl
  · intro h
    ext i
    exact (ENNReal.toReal_eq_toReal_iff' (q₁.apply_ne_top i) (q₂.apply_ne_top i)).mp (h i)

variable {X : Type*} [Fintype X] [DecidableEq X]

private lemma jeffreyPosterior_eq_iff_invRatioConstOnParts {pStar p : PMF X}
    (hp : ∀ i, 0 < (p i).toReal) (hpStar : ∀ i, 0 < (pStar i).toReal)
    (P : Finpartition (Finset.univ : Finset X)) :
    jeffreyPosterior pStar p P = pStar ↔
      ∀ B ∈ P.parts, ∀ i ∈ B, ∀ j ∈ B,
        (p i).toReal / (pStar i).toReal = (p j).toReal / (pStar j).toReal := by
  rw [pmf_eq_iff_toReal_eq]
  constructor
  · intro hq B hB i hi j hj
    have hqi := hq i
    have hqj := hq j
    rw [toReal_jeffreyPosterior_apply_of_mem hp P hB hi] at hqi
    rw [toReal_jeffreyPosterior_apply_of_mem hp P hB hj] at hqj
    have hpB : eventProb p B ≠ 0 := (eventProb_pos hp (P.nonempty_of_mem_parts hB)).ne'
    have hpSB : eventProb pStar B ≠ 0 :=
      (eventProb_pos hpStar (P.nonempty_of_mem_parts hB)).ne'
    have hpi : (pStar i).toReal ≠ 0 := (hpStar i).ne'
    have hpj : (pStar j).toReal ≠ 0 := (hpStar j).ne'
    have hri : (p i).toReal / (pStar i).toReal = eventProb p B / eventProb pStar B := by
      field_simp [hpB, hpSB, hpi] at hqi ⊢
      linarith
    have hrj : (p j).toReal / (pStar j).toReal = eventProb p B / eventProb pStar B := by
      field_simp [hpB, hpSB, hpj] at hqj ⊢
      linarith
    exact hri.trans hrj.symm
  · intro hconst i
    have hB : P.part i ∈ P.parts := P.part_mem.mpr (Finset.mem_univ i)
    have hi : i ∈ P.part i := P.mem_part_self.mpr (Finset.mem_univ i)
    rw [toReal_jeffreyPosterior_apply_of_mem hp P hB hi]
    set c : ℝ := (p i).toReal / (pStar i).toReal
    have hpi_eq : (p i).toReal = c * (pStar i).toReal := by
      have hne : (pStar i).toReal ≠ 0 := (hpStar i).ne'
      simp only [c]
      field_simp [hne]
    have hpB_eq : eventProb p (P.part i) = c * eventProb pStar (P.part i) := by
      simp only [eventProb_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjc : (p j).toReal / (pStar j).toReal = c := hconst (P.part i) hB j hj i hi
      have hne : (pStar j).toReal ≠ 0 := (hpStar j).ne'
      rw [← hjc]
      field_simp [hne]
    have hpB : eventProb p (P.part i) ≠ 0 :=
      (eventProb_pos hp (P.nonempty_of_mem_parts hB)).ne'
    have hpSB : eventProb pStar (P.part i) ≠ 0 :=
      (eventProb_pos hpStar (P.nonempty_of_mem_parts hB)).ne'
    have hc_ne : c ≠ 0 := div_ne_zero (hp i).ne' (hpStar i).ne'
    rw [hpi_eq, hpB_eq]
    field_simp [hpSB, hc_ne]

/-- If a decision `0 < expectedUtility pStar d` is conditionally `p`-inaccessible with strictly
positive `p` and `pStar` on a space with at least `3` states, then
`i ↦ (p i).toReal / (pStar i).toReal` is injective. -/
theorem injective_ratio_of_condInaccessible (hX : 3 ≤ Fintype.card X) {pStar p : PMF X}
    (hp : ∀ i, 0 < (p i).toReal) (hpStar : ∀ i, 0 < (pStar i).toReal) {d : X → ℝ}
    (hd : 0 < expectedUtility pStar d)
    (hinacc : ∀ P ∈ properPartitions X, expectedUtility (jeffreyPosterior pStar p P) d ≤ 0) :
    Function.Injective (fun i : X ↦ (p i).toReal / (pStar i).toReal) := by
  intro a b hab
  by_contra hne
  have hmem : pairPartition a b hne ∈ properPartitions X :=
    pairPartition_mem_properPartitions hX hne
  have hconst : ∀ B ∈ (pairPartition a b hne).parts, ∀ i ∈ B, ∀ j ∈ B,
      (p i).toReal / (pStar i).toReal = (p j).toReal / (pStar j).toReal := by
    intro B hB i hi j hj
    rw [parts_pairPartition, mem_pairPartitionParts] at hB
    rcases hB with rfl | ⟨x, _, rfl⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · rfl
      · exact hab
      · exact hab.symm
      · rfl
    · simp only [Finset.mem_singleton] at hi hj
      subst hi hj
      rfl
  have hq : jeffreyPosterior pStar p (pairPartition a b hne) = pStar :=
    (jeffreyPosterior_eq_iff_invRatioConstOnParts hp hpStar _).mpr hconst
  have hle := hinacc _ hmem
  rw [hq] at hle
  linarith

end BlindSpotAndInjectivity

section AdjacentPartitionsAndTelescoping

/-- Lower element `⟨m, _⟩ : Fin n` of the `m`-th adjacent pair (`m : Fin (n - 1)`). -/
def adjLeft {n : ℕ} (hn : 3 ≤ n) (m : Fin (n - 1)) : Fin n :=
  ⟨m.1, by omega⟩

/-- Upper element `⟨m + 1, _⟩ : Fin n` of the `m`-th adjacent pair (`m : Fin (n - 1)`). -/
def adjRight {n : ℕ} (hn : 3 ≤ n) (m : Fin (n - 1)) : Fin n :=
  ⟨m.1 + 1, by omega⟩

/-- Distinctness of `adjLeft hn m` and `adjRight hn m`. -/
lemma adjLeft_ne_adjRight {n : ℕ} (hn : 3 ≤ n) (m : Fin (n - 1)) :
    adjLeft hn m ≠ adjRight hn m := by
  intro h
  have hv := congrArg Fin.val h
  simp only [adjLeft, adjRight] at hv
  omega

/-- Strict order `adjLeft hn m < adjRight hn m`. -/
lemma adjLeft_lt_adjRight {n : ℕ} (hn : 3 ≤ n) (m : Fin (n - 1)) :
    adjLeft hn m < adjRight hn m := by
  simp [Fin.lt_def, adjLeft, adjRight]

/-- The adjacent-pair partition $\Pi_m$ of $\mathrm{Fin}\,n$ (`3 ≤ n`, `m : Fin (n - 1)`)
whose blocks are `{adjLeft hn m, adjRight hn m}` and singletons `{i}` outside that pair. -/
def adjacentPairPartition (n : ℕ) (hn : 3 ≤ n) (m : Fin (n - 1)) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  pairPartition (adjLeft hn m) (adjRight hn m) (adjLeft_ne_adjRight hn m)

/-- Unfolding lemma for `adjacentPairPartition`. -/
lemma adjacentPairPartition_def (n : ℕ) (hn : 3 ≤ n) (m : Fin (n - 1)) :
    adjacentPairPartition n hn m =
      pairPartition (adjLeft hn m) (adjRight hn m) (adjLeft_ne_adjRight hn m) := by
  unfold adjacentPairPartition; rfl

/-- Every adjacent-pair partition belongs to `properPartitions (Fin n)`. -/
lemma adjacentPairPartition_mem_properPartitions (n : ℕ) (hn : 3 ≤ n) (m : Fin (n - 1)) :
    adjacentPairPartition n hn m ∈ properPartitions (Fin n) := by
  rw [adjacentPairPartition_def]
  exact pairPartition_mem_properPartitions (by simpa using hn) (adjLeft_ne_adjRight hn m)

/-- Coordinate formula for `jeffreyPosterior pStar p (adjacentPairPartition n hn m)` away from
`{adjLeft hn m, adjRight hn m}`. -/
lemma toReal_jeffreyPosterior_adjacentPairPartition_of_ne {n : ℕ} (hn : 3 ≤ n)
    {pStar p : PMF (Fin n)} (hp : ∀ i, 0 < (p i).toReal) (m : Fin (n - 1))
    {i : Fin n} (hi1 : i ≠ adjLeft hn m) (hi2 : i ≠ adjRight hn m) :
    (jeffreyPosterior pStar p (adjacentPairPartition n hn m) i).toReal = (pStar i).toReal := by
  rw [adjacentPairPartition_def]
  exact toReal_jeffreyPosterior_pairPartition_of_ne hp (adjLeft_ne_adjRight hn m) hi1 hi2

/-- Coordinate formula for `jeffreyPosterior pStar p (adjacentPairPartition n hn m)` on
`{adjLeft hn m, adjRight hn m}`. -/
lemma toReal_jeffreyPosterior_adjacentPairPartition_of_mem {n : ℕ} (hn : 3 ≤ n)
    {pStar p : PMF (Fin n)} (hp : ∀ i, 0 < (p i).toReal) (m : Fin (n - 1))
    {i : Fin n} (hi : i = adjLeft hn m ∨ i = adjRight hn m) :
    (jeffreyPosterior pStar p (adjacentPairPartition n hn m) i).toReal =
      ((pStar (adjLeft hn m)).toReal + (pStar (adjRight hn m)).toReal) /
        ((p (adjLeft hn m)).toReal + (p (adjRight hn m)).toReal) * (p i).toReal := by
  rw [adjacentPairPartition_def]
  exact toReal_jeffreyPosterior_pairPartition_of_mem hp (adjLeft_ne_adjRight hn m) hi

/-- The adjacent-pair shift $A_m = q_m(m+1) - p^*(m+1)$ for `m : Fin (n - 1)`. -/
noncomputable def adjacentShift {n : ℕ} (hn : 3 ≤ n) (pStar p : PMF (Fin n))
    (m : Fin (n - 1)) : ℝ :=
  ((p (adjRight hn m)).toReal * (pStar (adjLeft hn m)).toReal -
    (p (adjLeft hn m)).toReal * (pStar (adjRight hn m)).toReal) /
      ((p (adjLeft hn m)).toReal + (p (adjRight hn m)).toReal)

/-- Unfolding lemma for `adjacentShift`. -/
lemma adjacentShift_def {n : ℕ} (hn : 3 ≤ n) (pStar p : PMF (Fin n)) (m : Fin (n - 1)) :
    adjacentShift hn pStar p m =
      ((p (adjRight hn m)).toReal * (pStar (adjLeft hn m)).toReal -
        (p (adjLeft hn m)).toReal * (pStar (adjRight hn m)).toReal) /
          ((p (adjLeft hn m)).toReal + (p (adjRight hn m)).toReal) := by
  unfold adjacentShift; rfl

/-- Coordinatewise difference `(q_m i).toReal - (pStar i).toReal` expressed via `adjacentShift`. -/
lemma toReal_jeffreyPosterior_adjacentPairPartition_sub {n : ℕ} (hn : 3 ≤ n)
    {pStar p : PMF (Fin n)} (hp : ∀ i, 0 < (p i).toReal) (m : Fin (n - 1)) (i : Fin n) :
    (jeffreyPosterior pStar p (adjacentPairPartition n hn m) i).toReal - (pStar i).toReal =
      adjacentShift hn pStar p m *
        ((if i = adjRight hn m then (1 : ℝ) else 0) -
          (if i = adjLeft hn m then 1 else 0)) := by
  have hden : (p (adjLeft hn m)).toReal + (p (adjRight hn m)).toReal ≠ 0 :=
    (add_pos (hp (adjLeft hn m)) (hp (adjRight hn m))).ne'
  by_cases hi1 : i = adjLeft hn m
  · subst hi1
    have hne : adjLeft hn m ≠ adjRight hn m := adjLeft_ne_adjRight hn m
    rw [toReal_jeffreyPosterior_adjacentPairPartition_of_mem hn hp m (Or.inl rfl)]
    simp only [hne, ↓reduceIte, zero_sub, mul_neg, mul_one, adjacentShift_def]
    field_simp [hden]
    ring
  · by_cases hi2 : i = adjRight hn m
    · subst hi2
      have hne : adjRight hn m ≠ adjLeft hn m := (adjLeft_ne_adjRight hn m).symm
      rw [toReal_jeffreyPosterior_adjacentPairPartition_of_mem hn hp m (Or.inr rfl)]
      simp only [hne, ↓reduceIte, sub_zero, mul_one, adjacentShift_def]
      field_simp [hden]
      ring
    · rw [toReal_jeffreyPosterior_adjacentPairPartition_of_ne hn hp m hi1 hi2]
      simp [hi1, hi2]

/-- Cumulative prefix mass difference $S_m = \sum_{i \le m} (p^*(i) - p(i))$. -/
noncomputable def prefixMassDiff {n : ℕ} (pStar p : PMF (Fin n)) (m : Fin (n - 1)) : ℝ :=
  ∑ i : Fin n with i.1 ≤ m.1, ((pStar i).toReal - (p i).toReal)

/-- Unfolding lemma for `prefixMassDiff`. -/
lemma prefixMassDiff_def {n : ℕ} (pStar p : PMF (Fin n)) (m : Fin (n - 1)) :
    prefixMassDiff pStar p m = ∑ i : Fin n with i.1 ≤ m.1, ((pStar i).toReal - (p i).toReal) := by
  unfold prefixMassDiff; rfl

private lemma sum_toReal_pmf_fin {n : ℕ} (q : PMF (Fin n)) :
    ∑ i : Fin n, (q i).toReal = 1 := by
  simpa [expectedUtility_def] using expectedUtility_const q 1

/-- Suffix representation $S_m = \sum_{i > m} (p(i) - p^*(i))$ of the cumulative mass difference. -/
lemma prefixMassDiff_eq_sum_gt {n : ℕ} (pStar p : PMF (Fin n)) (m : Fin (n - 1)) :
    prefixMassDiff pStar p m = ∑ i : Fin n with m.1 < i.1, ((p i).toReal - (pStar i).toReal) := by
  have htot : ∑ i : Fin n, ((pStar i).toReal - (p i).toReal) = 0 := by
    rw [Finset.sum_sub_distrib, sum_toReal_pmf_fin pStar, sum_toReal_pmf_fin p, sub_self]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
    (fun i : Fin n ↦ i.1 ≤ m.1) (fun i : Fin n ↦ (pStar i).toReal - (p i).toReal)
  rw [htot] at hsplit
  have hnot : (Finset.univ.filter fun i : Fin n ↦ ¬ i.1 ≤ m.1) =
      (Finset.univ.filter fun i : Fin n ↦ m.1 < i.1) := by
    ext i
    simp [not_le]
  rw [hnot] at hsplit
  rw [prefixMassDiff_def]
  have hneg : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m.1 < i.1),
      ((p i).toReal - (pStar i).toReal) =
      - ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m.1 < i.1),
        ((pStar i).toReal - (p i).toReal) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Strict positivity $S_m > 0$ when $i \mapsto p(i)/p^*(i)$ is strictly increasing. -/
lemma prefixMassDiff_pos {n : ℕ} (hn : 3 ≤ n) {pStar p : PMF (Fin n)}
    (hpStar : ∀ i, 0 < (pStar i).toReal)
    (hmono : StrictMono (fun i : Fin n ↦ (p i).toReal / (pStar i).toReal))
    (m : Fin (n - 1)) :
    0 < prefixMassDiff pStar p m := by
  by_cases hle : (p (adjLeft hn m)).toReal / (pStar (adjLeft hn m)).toReal < 1
  · rw [prefixMassDiff_def]
    refine Finset.sum_pos (fun i hi ↦ ?_) ⟨adjLeft hn m, by simp [adjLeft]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hle_idx : i ≤ adjLeft hn m := Fin.le_def.mpr hi
    have hri : (p i).toReal / (pStar i).toReal < 1 :=
      lt_of_le_of_lt (hmono.monotone hle_idx) hle
    rw [div_lt_one (hpStar i)] at hri
    linarith
  · push Not at hle
    rw [prefixMassDiff_eq_sum_gt]
    refine Finset.sum_pos (fun i hi ↦ ?_) ⟨adjRight hn m, by simp [adjRight]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hlt_idx : adjLeft hn m < i := Fin.lt_def.mpr hi
    have hri : 1 < (p i).toReal / (pStar i).toReal :=
      lt_of_le_of_lt hle (hmono hlt_idx)
    rw [one_lt_div (hpStar i)] at hri
    linarith

/-- Telescoping identity expressing $(p(i) - p^*(i))$ in terms of $S_m$. -/
theorem sub_toReal_eq_sum_prefixMassDiff {n : ℕ} (hn : 3 ≤ n) (pStar p : PMF (Fin n)) (i : Fin n) :
    (p i).toReal - (pStar i).toReal =
      ∑ m : Fin (n - 1), prefixMassDiff pStar p m *
        ((if i = adjRight hn m then (1 : ℝ) else 0) -
          (if i = adjLeft hn m then 1 else 0)) := by
  have hi_lt : i.1 < n := i.2
  have hdistrib :
      (∑ m : Fin (n - 1), prefixMassDiff pStar p m *
        ((if i = adjRight hn m then (1 : ℝ) else 0) -
          (if i = adjLeft hn m then 1 else 0))) =
      (∑ m : Fin (n - 1), if i = adjRight hn m then prefixMassDiff pStar p m else 0) -
        (∑ m : Fin (n - 1), if i = adjLeft hn m then prefixMassDiff pStar p m else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> ring
  rw [hdistrib]
  have hsucc_sum :
      (∑ m : Fin (n - 1), if i = adjRight hn m then prefixMassDiff pStar p m else 0) =
        if h0 : 0 < i.1 then prefixMassDiff pStar p ⟨i.1 - 1, by omega⟩ else 0 := by
    split_ifs with h0
    · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
      · have heq : i = adjRight hn ⟨i.1 - 1, by omega⟩ := by
          ext; simp only [adjRight]; omega
        exact ite_eq_left_iff.mpr fun hne ↦ absurd heq hne
      · intro m _ hm
        have hm_val : m.1 ≠ i.1 - 1 := fun h ↦ hm (Fin.ext h)
        have hne : i ≠ adjRight hn m := by
          intro heq
          have hv := congrArg Fin.val heq
          simp only [adjRight] at hv
          omega
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hne : i ≠ adjRight hn m := by
        intro heq
        have hv := congrArg Fin.val heq
        simp only [adjRight] at hv
        omega
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
  have hcast_sum :
      (∑ m : Fin (n - 1), if i = adjLeft hn m then prefixMassDiff pStar p m else 0) =
        if htop : i.1 < n - 1 then prefixMassDiff pStar p ⟨i.1, htop⟩ else 0 := by
    split_ifs with htop
    · rw [Finset.sum_eq_single ⟨i.1, htop⟩]
      · have heq : i = adjLeft hn ⟨i.1, htop⟩ := by ext; rfl
        exact ite_eq_left_iff.mpr fun hne ↦ absurd heq hne
      · intro m _ hm
        have hne : i ≠ adjLeft hn m := by
          intro heq
          apply hm
          ext
          exact (congrArg Fin.val heq).symm
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hne : i ≠ adjLeft hn m := by
        intro heq
        have hv := congrArg Fin.val heq
        simp only [adjLeft] at hv
        omega
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
  rw [hsucc_sum, hcast_sum]
  split_ifs with h0 htop
  · have hi_sub : (i.1 - 1) + 1 = i.1 := by omega
    have hfilter :
        (Finset.univ.filter fun j : Fin n ↦ j.1 ≤ i.1) =
          insert i (Finset.univ.filter fun j : Fin n ↦ j.1 ≤ i.1 - 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : i ∉ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1 - 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [prefixMassDiff_def, prefixMassDiff_def, hfilter, Finset.sum_insert hnot]
    ring
  · have hi_eq : i.1 = n - 1 := by omega
    have hi_sub : i.1 - 1 = n - 2 := by omega
    have hfilter :
        (Finset.univ.filter fun j : Fin n ↦ j.1 ≤ i.1 - 1) = Finset.univ.erase i := by
      ext ⟨jv, hjv⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        Fin.ext_iff]
      rw [hi_sub, hi_eq]
      constructor
      · intro h; exact ⟨by omega, trivial⟩
      · intro ⟨hne, _⟩; omega
    rw [prefixMassDiff_def, hfilter, sub_zero]
    have htot : ∑ j : Fin n, ((pStar j).toReal - (p j).toReal) = 0 := by
      rw [Finset.sum_sub_distrib, sum_toReal_pmf_fin pStar, sum_toReal_pmf_fin p, sub_self]
    have herase := Finset.add_sum_erase Finset.univ
      (fun j : Fin n ↦ (pStar j).toReal - (p j).toReal) (Finset.mem_univ i)
    linarith
  · have hi_eq : i.1 = 0 := by omega
    have hfilter : (Finset.univ.filter fun j : Fin n ↦ j.1 ≤ i.1) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [prefixMassDiff_def, hfilter, Finset.sum_singleton]
    ring
  · omega

/-- Appendix Lemma (`seged`): for `3 ≤ n` and strictly increasing $i \mapsto p(i)/p^*(i)$,
$p - p^* = \sum_{m=1}^{n-1} t_m (q_{\Pi_m} - p^*)$ with $t_m \ge 1$ and $\sum_m t_m > 1$. -/
theorem exists_pos_weights_sub_eq_sum_adjacent {n : ℕ} (hn : 3 ≤ n)
    {pStar p : PMF (Fin n)} (hp : ∀ i, 0 < (p i).toReal) (hpStar : ∀ i, 0 < (pStar i).toReal)
    (hmono : StrictMono (fun i : Fin n ↦ (p i).toReal / (pStar i).toReal)) :
    ∃ t : Fin (n - 1) → ℝ,
      (∀ m, 1 ≤ t m) ∧
      1 < ∑ m : Fin (n - 1), t m ∧
      ∀ i : Fin n, (p i).toReal - (pStar i).toReal =
        ∑ m : Fin (n - 1), t m *
          ((jeffreyPosterior pStar p (adjacentPairPartition n hn m) i).toReal -
            (pStar i).toReal) := by
  let t : Fin (n - 1) → ℝ := fun m ↦ prefixMassDiff pStar p m / adjacentShift hn pStar p m
  have hA_pos : ∀ m : Fin (n - 1), 0 < adjacentShift hn pStar p m := by
    intro m
    rw [adjacentShift_def]
    have hlt := hmono (adjLeft_lt_adjRight hn m)
    rw [div_lt_div_iff₀ (hpStar (adjLeft hn m)) (hpStar (adjRight hn m))] at hlt
    exact div_pos (by linarith) (add_pos (hp (adjLeft hn m)) (hp (adjRight hn m)))
  have ht_ge_one : ∀ m : Fin (n - 1), 1 ≤ t m := by
    intro m
    change 1 ≤ prefixMassDiff pStar p m / adjacentShift hn pStar p m
    rw [one_le_div (hA_pos m), adjacentShift_def]
    set a : ℝ := (pStar (adjLeft hn m)).toReal
    set b : ℝ := (pStar (adjRight hn m)).toReal
    set u : ℝ := (p (adjLeft hn m)).toReal
    set v : ℝ := (p (adjRight hn m)).toReal
    have ha : 0 < a := hpStar (adjLeft hn m)
    have hb : 0 < b := hpStar (adjRight hn m)
    have hu : 0 < u := hp (adjLeft hn m)
    have hv : 0 < v := hp (adjRight hn m)
    have huv_lt : u * b < v * a := by
      have hlt := hmono (adjLeft_lt_adjRight hn m)
      rwa [div_lt_div_iff₀ ha hb] at hlt
    have huv_pos : 0 < u + v := add_pos hu hv
    by_cases hcase : u + v ≤ a + b
    · have hua : u ≤ a := by
        by_contra! hau
        have hvb : b < v := by nlinarith
        linarith
      have hSm_ge : a - u ≤ prefixMassDiff pStar p m := by
        rw [prefixMassDiff_def]
        have hsub : ({adjLeft hn m} : Finset (Fin n)) ⊆
            Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ m.1) := by
          intro j hj
          simp only [Finset.mem_singleton] at hj
          subst hj
          simp [adjLeft]
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hrj : (p j).toReal / (pStar j).toReal ≤ u / a :=
            hmono.monotone (Fin.le_def.mpr hj)
          have hr1 : (p j).toReal / (pStar j).toReal ≤ 1 :=
            le_trans hrj ((div_le_one ha).mpr hua)
          rw [div_le_one (hpStar j)] at hr1
          exact sub_nonneg.mpr hr1
        simpa [a, u] using hle
      have hAm_le : (v * a - u * b) / (u + v) ≤ a - u := by
        rw [div_le_iff₀ huv_pos]
        have hnonneg : 0 ≤ u * ((a + b) - (u + v)) := mul_nonneg hu.le (by linarith)
        linarith
      exact hAm_le.trans hSm_ge
    · push Not at hcase
      have hbv : b ≤ v := by
        by_contra! hvb
        have hua : u < a := by nlinarith
        linarith
      have hSm_ge : v - b ≤ prefixMassDiff pStar p m := by
        rw [prefixMassDiff_eq_sum_gt]
        have hsub : ({adjRight hn m} : Finset (Fin n)) ⊆
            Finset.univ.filter (fun i : Fin n ↦ m.1 < i.1) := by
          intro j hj
          simp only [Finset.mem_singleton] at hj
          subst hj
          simp [adjRight]
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hrj : v / b ≤ (p j).toReal / (pStar j).toReal :=
            hmono.monotone (Fin.le_def.mpr hj)
          have hr1 : 1 ≤ (p j).toReal / (pStar j).toReal :=
            le_trans ((one_le_div hb).mpr hbv) hrj
          rw [one_le_div (hpStar j)] at hr1
          exact sub_nonneg.mpr hr1
        simpa [v, b] using hle
      have hAm_le : (v * a - u * b) / (u + v) ≤ v - b := by
        rw [div_le_iff₀ huv_pos]
        have hnonneg : 0 ≤ v * ((u + v) - (a + b)) := mul_nonneg hv.le (by linarith)
        linarith
      exact hAm_le.trans hSm_ge
  refine ⟨t, ht_ge_one, ?_, ?_⟩
  · have hsum_ge : ∑ _m : Fin (n - 1), (1 : ℝ) ≤ ∑ m : Fin (n - 1), t m :=
      Finset.sum_le_sum fun m _ ↦ ht_ge_one m
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      at hsum_ge
    have hcard_ge : (2 : ℝ) ≤ (n - 1 : ℕ) := by
      exact_mod_cast (by omega : 2 ≤ n - 1)
    linarith
  · intro i
    rw [sub_toReal_eq_sum_prefixMassDiff hn pStar p i]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [toReal_jeffreyPosterior_adjacentPairPartition_sub hn hp m i]
    have hAne : adjacentShift hn pStar p m ≠ 0 := (hA_pos m).ne'
    simp only [t]
    field_simp [hAne]

end AdjacentPartitionsAndTelescoping

section Theorem24

private noncomputable def reindexPMF {X : Type*} [Fintype X] {n : ℕ} (q : PMF X) (e : X ≃ Fin n) :
    PMF (Fin n) :=
  (q.isProbDist_toProbDist.comp_equiv e.symm).toPMF

private lemma toReal_reindexPMF_apply {X : Type*} [Fintype X] {n : ℕ} (q : PMF X) (e : X ≃ Fin n)
    (k : Fin n) :
    (reindexPMF q e k).toReal = (q (e.symm k)).toReal := by
  simp [reindexPMF, PMF.toProbDist_apply]

private def pullBackPartition {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (e : X ≃ Fin n)
    (Q : Finpartition (Finset.univ : Finset (Fin n))) :
    Finpartition (Finset.univ : Finset X) :=
  let eSet : Finset (Fin n) ≃o Finset X :=
    { toFun := fun s ↦ s.map e.symm.toEmbedding
      invFun := fun t ↦ t.map e.toEmbedding
      left_inv := fun s ↦ by ext k; simp
      right_inv := fun t ↦ by ext x; simp
      map_rel_iff' := fun {s t} ↦ by simp [Finset.map_subset_map] }
  have huniv : eSet (Finset.univ : Finset (Fin n)) = Finset.univ := by
    ext x; simp [eSet]
  (Q.map eSet).copy huniv

private lemma pullBackPartition_mem_properPartitions {X : Type*} [Fintype X] [DecidableEq X]
    {n : ℕ} (e : X ≃ Fin n) {Q : Finpartition (Finset.univ : Finset (Fin n))}
    (hQ : Q ∈ properPartitions (Fin n)) :
    pullBackPartition e Q ∈ properPartitions X := by
  simp only [mem_properPartitions, Fintype.card_fin] at hQ
  rw [mem_properPartitions]
  have hcard : (pullBackPartition e Q).parts.card = Q.parts.card := by
    simp [pullBackPartition, Finpartition.copy, Finpartition.parts_map, Finset.card_map]
  have hcardX : Fintype.card X = n := by
    rw [Fintype.card_congr e, Fintype.card_fin]
  omega

private lemma toReal_jeffreyPosterior_reindexPMF {X : Type*} [Fintype X] [DecidableEq X]
    {n : ℕ} {pStar p : PMF X} (hp : ∀ i, 0 < (p i).toReal) (e : X ≃ Fin n)
    (Q : Finpartition (Finset.univ : Finset (Fin n))) (k : Fin n) :
    (jeffreyPosterior (reindexPMF pStar e) (reindexPMF p e) Q k).toReal =
      (jeffreyPosterior pStar p (pullBackPartition e Q) (e.symm k)).toReal := by
  have hp' : ∀ j : Fin n, 0 < (reindexPMF p e j).toReal := fun j ↦ by
    rw [toReal_reindexPMF_apply]; exact hp (e.symm j)
  set B : Finset (Fin n) := Q.part k
  have hB : B ∈ Q.parts := Q.part_mem.mpr (Finset.mem_univ k)
  have hk : k ∈ B := Q.mem_part_self.mpr (Finset.mem_univ k)
  let B' : Finset X := B.map e.symm.toEmbedding
  have hB' : B' ∈ (pullBackPartition e Q).parts := by
    simp only [pullBackPartition, Finpartition.copy, Finpartition.parts_map, Finset.mem_map]
    exact ⟨B, hB, rfl⟩
  have hk' : e.symm k ∈ B' := Finset.mem_map_of_mem _ hk
  rw [toReal_jeffreyPosterior_apply_of_mem hp' Q hB hk,
    toReal_jeffreyPosterior_apply_of_mem hp (pullBackPartition e Q) hB' hk']
  have hev1 : eventProb (reindexPMF pStar e) B = eventProb pStar B' := by
    simp only [eventProb_def, B', Finset.sum_map, Function.Embedding.coeFn_mk]
    refine Finset.sum_congr rfl fun j _ ↦ toReal_reindexPMF_apply pStar e j
  have hev2 : eventProb (reindexPMF p e) B = eventProb p B' := by
    simp only [eventProb_def, B', Finset.sum_map, Function.Embedding.coeFn_mk]
    refine Finset.sum_congr rfl fun j _ ↦ toReal_reindexPMF_apply p e j
  rw [hev1, hev2, toReal_reindexPMF_apply]

/-- Part 1 of Theorem 2.4: if `pStar` and `p` are strictly positive on `X` (`3 ≤ Fintype.card X`),
`0 < expectedUtility pStar d`, and `expectedUtility (jeffreyPosterior pStar p P) d ≤ 0` for all
proper non-trivial partitions `P`, then `expectedUtility p d < 0`. -/
theorem expectedUtility_prior_lt_zero_of_pos {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) {pStar p : PMF X}
    (hp : ∀ i, 0 < (p i).toReal) (hpStar : ∀ i, 0 < (pStar i).toReal) {d : X → ℝ}
    (hd : 0 < expectedUtility pStar d)
    (hinacc : ∀ P ∈ properPartitions X, expectedUtility (jeffreyPosterior pStar p P) d ≤ 0) :
    expectedUtility p d < 0 := by
  let n : ℕ := Fintype.card X
  have hn : 3 ≤ n := hX
  have hinj : Function.Injective (fun i : X ↦ (p i).toReal / (pStar i).toReal) :=
    injective_ratio_of_condInaccessible hX hp hpStar hd hinacc
  let e₀ : X ≃ Fin n := Fintype.equivFin X
  let r₀ : Fin n → ℝ := fun k ↦ (p (e₀.symm k)).toReal / (pStar (e₀.symm k)).toReal
  have hr₀_inj : Function.Injective r₀ := fun k₁ k₂ h ↦ e₀.symm.injective (hinj h)
  let σ : Equiv.Perm (Fin n) := Tuple.sort r₀
  let e : X ≃ Fin n := e₀.trans σ.symm
  let pStar' : PMF (Fin n) := reindexPMF pStar e
  let p' : PMF (Fin n) := reindexPMF p e
  let d' : Fin n → ℝ := fun k ↦ d (e.symm k)
  have hp' : ∀ k : Fin n, 0 < (p' k).toReal := fun k ↦ by
    rw [toReal_reindexPMF_apply]; exact hp (e.symm k)
  have hpStar' : ∀ k : Fin n, 0 < (pStar' k).toReal := fun k ↦ by
    rw [toReal_reindexPMF_apply]; exact hpStar (e.symm k)
  have hmono : StrictMono (fun k : Fin n ↦ (p' k).toReal / (pStar' k).toReal) := by
    have hfun : (fun k : Fin n ↦ (p' k).toReal / (pStar' k).toReal) = r₀ ∘ Tuple.sort r₀ := by
      ext k
      simp only [p', pStar', toReal_reindexPMF_apply, Function.comp_apply, r₀, e, σ,
        Equiv.symm_trans_apply, Equiv.symm_symm]
    rw [hfun]
    exact (Tuple.monotone_sort r₀).strictMono_of_injective
      (hr₀_inj.comp (Tuple.sort r₀).injective)
  obtain ⟨t, ht_ge, ht_sum, hdecomp⟩ :=
    exists_pos_weights_sub_eq_sum_adjacent hn hp' hpStar' hmono
  have hexp_pStar : expectedUtility pStar' d' = expectedUtility pStar d := by
    simp only [expectedUtility_def, d', pStar', toReal_reindexPMF_apply]
    exact Equiv.sum_comp e.symm fun x ↦ d x * (pStar x).toReal
  have hexp_p : expectedUtility p' d' = expectedUtility p d := by
    simp only [expectedUtility_def, d', p', toReal_reindexPMF_apply]
    exact Equiv.sum_comp e.symm fun x ↦ d x * (p x).toReal
  have hexp_adj : ∀ m : Fin (n - 1),
      expectedUtility (jeffreyPosterior pStar' p' (adjacentPairPartition n hn m)) d' ≤ 0 := by
    intro m
    let Q := pullBackPartition e (adjacentPairPartition n hn m)
    have heq : expectedUtility (jeffreyPosterior pStar' p' (adjacentPairPartition n hn m)) d' =
        expectedUtility (jeffreyPosterior pStar p Q) d := by
      simp only [expectedUtility_def, d']
      rw [← Equiv.sum_comp e.symm fun x ↦ d x * (jeffreyPosterior pStar p Q x).toReal]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [toReal_jeffreyPosterior_reindexPMF hp e]
    rw [heq]
    exact hinacc Q (pullBackPartition_mem_properPartitions e
      (adjacentPairPartition_mem_properPartitions n hn m))
  have hdiff : expectedUtility p' d' - expectedUtility pStar' d' =
      ∑ m : Fin (n - 1), t m *
        (expectedUtility (jeffreyPosterior pStar' p' (adjacentPairPartition n hn m)) d' -
          expectedUtility pStar' d') := by
    simp only [expectedUtility_def, ← Finset.sum_sub_distrib]
    have hlhs :
        (∑ k : Fin n, (d' k * (p' k).toReal - d' k * (pStar' k).toReal)) =
          ∑ k : Fin n, ∑ m : Fin (n - 1), d' k * (t m *
            ((jeffreyPosterior pStar' p' (adjacentPairPartition n hn m) k).toReal -
              (pStar' k).toReal)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_sub, hdecomp k, Finset.mul_sum]
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum_split :
      (∑ m : Fin (n - 1), t m *
        (expectedUtility (jeffreyPosterior pStar' p' (adjacentPairPartition n hn m)) d' -
          expectedUtility pStar' d')) =
        (∑ m : Fin (n - 1), t m *
          expectedUtility (jeffreyPosterior pStar' p' (adjacentPairPartition n hn m)) d') -
        (∑ m : Fin (n - 1), t m) * expectedUtility pStar' d' := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hnonpos :
      ∑ m : Fin (n - 1), t m *
        expectedUtility (jeffreyPosterior pStar' p' (adjacentPairPartition n hn m)) d' ≤ 0 := by
    refine Finset.sum_nonpos fun m _ ↦ ?_
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [ht_ge m]) (hexp_adj m)
  have hd' : 0 < expectedUtility pStar' d' := hexp_pStar.symm ▸ hd
  have hpos_excess : 0 < ((∑ m : Fin (n - 1), t m) - 1) * expectedUtility pStar' d' :=
    mul_pos (by linarith) hd'
  rw [← hexp_p]
  linarith

private lemma isProbDist_halfMix {X : Type*} [Fintype X] (pStar p : PMF X) :
    ProbabilityTheory.IsProbDist
      (fun i : X ↦ (1 / 2 : ℝ) * (pStar i).toReal + (1 / 2 : ℝ) * (p i).toReal) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun i ↦ add_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
    (mul_nonneg (by norm_num) ENNReal.toReal_nonneg), ?_⟩
  have h1 : ∑ i : X, (pStar i).toReal = 1 := by
    simpa [expectedUtility_def] using expectedUtility_const pStar 1
  have h2 : ∑ i : X, (p i).toReal = 1 := by
    simpa [expectedUtility_def] using expectedUtility_const p 1
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
  norm_num

private noncomputable def halfMix {X : Type*} [Fintype X] (pStar p : PMF X) : PMF X :=
  (isProbDist_halfMix pStar p).toPMF

private lemma toReal_halfMix_apply {X : Type*} [Fintype X] (pStar p : PMF X) (i : X) :
    (halfMix pStar p i).toReal = (1 / 2 : ℝ) * (pStar i).toReal + (1 / 2 : ℝ) * (p i).toReal :=
  ProbabilityTheory.IsProbDist.toReal_toPMF_apply (isProbDist_halfMix pStar p) i

private lemma toReal_halfMix_pos {X : Type*} [Fintype X] {pStar p : PMF X}
    (hp : ∀ i, 0 < (p i).toReal) (i : X) :
    0 < (halfMix pStar p i).toReal := by
  rw [toReal_halfMix_apply]
  linarith [ENNReal.toReal_nonneg (a := pStar i), hp i]

private lemma expectedUtility_halfMix {X : Type*} [Fintype X] (pStar p : PMF X) (g : X → ℝ) :
    expectedUtility (halfMix pStar p) g =
      (1 / 2 : ℝ) * expectedUtility pStar g + (1 / 2 : ℝ) * expectedUtility p g := by
  simp only [expectedUtility_def, toReal_halfMix_apply]
  have h1 : ∑ i : X, g i * ((1 / 2 : ℝ) * (pStar i).toReal) =
      (1 / 2 : ℝ) * ∑ i : X, g i * (pStar i).toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : ∑ i : X, g i * ((1 / 2 : ℝ) * (p i).toReal) =
      (1 / 2 : ℝ) * ∑ i : X, g i * (p i).toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  calc ∑ i : X, g i * ((1 / 2 : ℝ) * (pStar i).toReal + (1 / 2 : ℝ) * (p i).toReal)
      = ∑ i : X, (g i * ((1 / 2 : ℝ) * (pStar i).toReal) +
          g i * ((1 / 2 : ℝ) * (p i).toReal)) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (∑ i : X, g i * ((1 / 2 : ℝ) * (pStar i).toReal)) +
          (∑ i : X, g i * ((1 / 2 : ℝ) * (p i).toReal)) :=
        Finset.sum_add_distrib
    _ = (1 / 2 : ℝ) * ∑ i : X, g i * (pStar i).toReal +
          (1 / 2 : ℝ) * ∑ i : X, g i * (p i).toReal := by
        rw [h1, h2]

private lemma toReal_jeffreyPosterior_halfMix {X : Type*} [Fintype X] [DecidableEq X]
    {pStar p : PMF X} (hp : ∀ i, 0 < (p i).toReal)
    (P : Finpartition (Finset.univ : Finset X)) (i : X) :
    (jeffreyPosterior (halfMix pStar p) p P i).toReal =
      (1 / 2 : ℝ) * (jeffreyPosterior pStar p P i).toReal + (1 / 2 : ℝ) * (p i).toReal := by
  rw [toReal_jeffreyPosterior_apply hp P i, toReal_jeffreyPosterior_apply hp P i]
  have hB : P.part i ∈ P.parts := P.part_mem.mpr (Finset.mem_univ i)
  have hpB : eventProb p (P.part i) ≠ 0 :=
    (eventProb_pos hp (P.nonempty_of_mem_parts hB)).ne'
  have hev : eventProb (halfMix pStar p) (P.part i) =
      (1 / 2 : ℝ) * eventProb pStar (P.part i) + (1 / 2 : ℝ) * eventProb p (P.part i) := by
    simp only [eventProb_def, toReal_halfMix_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hev]
  field_simp [hpB]

private lemma expectedUtility_jeffreyPosterior_halfMix {X : Type*} [Fintype X] [DecidableEq X]
    {pStar p : PMF X} (hp : ∀ i, 0 < (p i).toReal)
    (P : Finpartition (Finset.univ : Finset X)) (g : X → ℝ) :
    expectedUtility (jeffreyPosterior (halfMix pStar p) p P) g =
      (1 / 2 : ℝ) * expectedUtility (jeffreyPosterior pStar p P) g +
        (1 / 2 : ℝ) * expectedUtility p g := by
  simp only [expectedUtility_def, toReal_jeffreyPosterior_halfMix hp P]
  have h1 : ∑ i : X, g i * ((1 / 2 : ℝ) * (jeffreyPosterior pStar p P i).toReal) =
      (1 / 2 : ℝ) * ∑ i : X, g i * (jeffreyPosterior pStar p P i).toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : ∑ i : X, g i * ((1 / 2 : ℝ) * (p i).toReal) =
      (1 / 2 : ℝ) * ∑ i : X, g i * (p i).toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  calc ∑ i : X, g i *
        ((1 / 2 : ℝ) * (jeffreyPosterior pStar p P i).toReal + (1 / 2 : ℝ) * (p i).toReal)
      = ∑ i : X, (g i * ((1 / 2 : ℝ) * (jeffreyPosterior pStar p P i).toReal) +
          g i * ((1 / 2 : ℝ) * (p i).toReal)) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (∑ i : X, g i * ((1 / 2 : ℝ) * (jeffreyPosterior pStar p P i).toReal)) +
          (∑ i : X, g i * ((1 / 2 : ℝ) * (p i).toReal)) :=
        Finset.sum_add_distrib
    _ = (1 / 2 : ℝ) * ∑ i : X, g i * (jeffreyPosterior pStar p P i).toReal +
          (1 / 2 : ℝ) * ∑ i : X, g i * (p i).toReal := by
        rw [h1, h2]

/-- Theorem 2.4 (`thm:main2`): Let $\langle (X, \mathcal{S}, p^*), f_1, f_2 \rangle$ be a decision
context on a finite state space `X` (`3 ≤ Fintype.card X`) with $\mathbb{E}_{p^*}[f_1 - f_2] > 0$,
and let `p` be a strictly positive prior on `X`. If the decision is conditionally
`p`-inaccessible ($\mathbb{E}_{q_P}[f_1 - f_2] \le 0$ for every proper non-trivial partition `P`),
then $\mathbb{E}_p[f_1 - f_2] < 0$. -/
theorem expectedUtility_prior_lt_zero {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) {pStar p : PMF X}
    (hp : ∀ i, 0 < (p i).toReal) {f₁ f₂ : X → ℝ}
    (hdec : 0 < expectedUtility pStar (fun i ↦ f₁ i - f₂ i))
    (hinacc : IsCondInaccessible pStar p f₁ f₂) :
    expectedUtility p (fun i ↦ f₁ i - f₂ i) < 0 := by
  have hinacc' := isCondInaccessible_iff.mp hinacc
  let d : X → ℝ := fun i ↦ f₁ i - f₂ i
  by_contra! hge
  let dHalf : X → ℝ := fun i ↦ d i - (1 / 2 : ℝ) * expectedUtility p d
  have hdHalf_pStar : 0 < expectedUtility (halfMix pStar p) dHalf := by
    have hlin : expectedUtility (halfMix pStar p) dHalf =
        expectedUtility (halfMix pStar p) d - (1 / 2 : ℝ) * expectedUtility p d := by
      rw [expectedUtility_sub, expectedUtility_const]
    rw [hlin, expectedUtility_halfMix]
    linarith
  have hdHalf_inacc : ∀ P ∈ properPartitions X,
      expectedUtility (jeffreyPosterior (halfMix pStar p) p P) dHalf ≤ 0 := by
    intro P hP
    have hlin : expectedUtility (jeffreyPosterior (halfMix pStar p) p P) dHalf =
        expectedUtility (jeffreyPosterior (halfMix pStar p) p P) d -
          (1 / 2 : ℝ) * expectedUtility p d := by
      rw [expectedUtility_sub, expectedUtility_const]
    rw [hlin, expectedUtility_jeffreyPosterior_halfMix hp P]
    have hP_le : expectedUtility (jeffreyPosterior pStar p P) d ≤ 0 := hinacc' P hP
    linarith
  have hlt_half : expectedUtility p dHalf < 0 :=
    expectedUtility_prior_lt_zero_of_pos hX hp (toReal_halfMix_pos hp) hdHalf_pStar hdHalf_inacc
  have heval_p : expectedUtility p dHalf = (1 / 2 : ℝ) * expectedUtility p d := by
    have hlin : expectedUtility p dHalf =
        expectedUtility p d - (1 / 2 : ℝ) * expectedUtility p d := by
      rw [expectedUtility_sub, expectedUtility_const]
    linarith
  linarith

/-- Corollary of Theorem 2.4 for a conditionally strongly `p`-inaccessible decision. -/
theorem IsStronglyCondInaccessible.expectedUtility_prior_lt_zero {X : Type*} [Fintype X]
    [DecidableEq X] (hX : 3 ≤ Fintype.card X) {pStar p : PMF X}
    (hp : ∀ i, 0 < (p i).toReal) {f₁ f₂ : X → ℝ}
    (hdec : 0 < expectedUtility pStar (fun i ↦ f₁ i - f₂ i))
    (hinacc : IsStronglyCondInaccessible pStar p f₁ f₂) :
    expectedUtility p (fun i ↦ f₁ i - f₂ i) < 0 :=
  Papers.arxiv_2605_02865.expectedUtility_prior_lt_zero hX hp hdec hinacc.isCondInaccessible

end Theorem24

end Papers.arxiv_2605_02865
