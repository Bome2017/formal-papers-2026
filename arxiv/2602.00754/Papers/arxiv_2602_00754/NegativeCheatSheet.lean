module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chandrima Kayal, Rajat Mittal, Manaswi
   Paraashar, and Nitin Saurabh, "Hardness Condensation for Decision Tree Measures by Restrictions",
   arXiv:2602.00754v1, https://arxiv.org/abs/2602.00754v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00754.CheatSheet
import CslibFrontier.Computability.DecisionTree.Restrict
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Negative Results II: Hardness Condensation for Deterministic Query Complexity

This module completes Section 4 (`sec:negative-II`) of arXiv:2602.00754v1 ("Hardness Condensation
for Decision Tree Measures by Restrictions"), proving the restricted deterministic query upper bound
for the cheat-sheet version of Tribes and deducing that deterministic decision tree complexity does
not condense beyond exponent `2/3` up to polylogarithmic factors.

## Main results

* `Papers.arxiv_2602_00754.complexity_cheatSheetTribes_comp_fill_le`: for every partial
  assignment `ρ`, `D(f_CS|_ρ) = O(k log² k)` whenever `|ρ.free| = O(D(f_CS))`
  (`lem:D-cs-restricted-ub`).
* `Papers.arxiv_2602_00754.query_condensation` and
  `Papers.arxiv_2602_00754.query_condensation_intro`: Theorems `thm:query-condensation` and
  `thm:query-condensation-intro`.
-/

public section

open Finset Cslib Cslib.BitString Cslib.QueryComplexity

namespace Papers.arxiv_2602_00754

section CheatSheetRestricted


/-- Elementary Bernoulli inequality in `ℕ`: `2 * (m - 1) ^ (m - 1) ≤ m ^ (m - 1)` for `m ≥ 2`. -/
private theorem two_mul_pred_pow_le {m : ℕ} (hm : 2 ≤ m) :
    2 * (m - 1) ^ (m - 1) ≤ m ^ (m - 1) := by
  have hm1 : 0 < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hbern : (1 : ℝ) + ((m - 1 : ℕ) : ℝ) * (1 / ((m - 1 : ℕ) : ℝ)) ≤
      (1 + 1 / ((m - 1 : ℕ) : ℝ)) ^ (m - 1) :=
    one_add_mul_le_pow (by linarith [div_nonneg zero_le_one hm1.le]) (m - 1)
  have hsimp : (1 : ℝ) + ((m - 1 : ℕ) : ℝ) * (1 / ((m - 1 : ℕ) : ℝ)) = 2 := by
    field_simp [hm1.ne']; ring
  have hfrac : (1 : ℝ) + 1 / ((m - 1 : ℕ) : ℝ) = (m : ℝ) / ((m - 1 : ℕ) : ℝ) := by
    have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast (by omega : m - 1 + 1 = m)
    field_simp [hm1.ne']
    linarith
  rw [hsimp, hfrac, div_pow, le_div_iff₀ (pow_pos hm1 (m - 1))] at hbern
  exact_mod_cast hbern

/-- Integer shrinking bound for Stage 1: after `t = (2 * r - 1) * c` shrinking steps, any set of
size `W ≤ 2 ^ c` satisfying `(2 * r) * W' ≤ (2 * r - 1) * W` at each step reaches size `≤ 1`. -/
private theorem shrink_step_bound {r c : ℕ} (hr : 2 ≤ r) :
    2 ^ c * (2 * r - 1) ^ ((2 * r - 1) * c) ≤ (2 * r) ^ ((2 * r - 1) * c) := by
  have h1 : 2 * (2 * r - 1) ^ (2 * r - 1) ≤ (2 * r) ^ (2 * r - 1) :=
    two_mul_pred_pow_le (by omega)
  calc
    2 ^ c * (2 * r - 1) ^ ((2 * r - 1) * c)
      = (2 * (2 * r - 1) ^ (2 * r - 1)) ^ c := by rw [mul_pow, pow_mul]
    _ ≤ ((2 * r) ^ (2 * r - 1)) ^ c := Nat.pow_le_pow_left h1 c
    _ = (2 * r) ^ ((2 * r - 1) * c) := (pow_mul _ _ _).symm

/-- Predicate: under restriction `ρ`, all `csB0 r` bits of the `0`-certificate chunk for tribe `j`
in slot `(ℓ, i)` are fixed by `ρ`. -/
private def isChunkFixed {r : ℕ} (ρ : BitString.PartialAssignment
      (Fin (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))))
    (i : Fin (csC r)) (j : Fin (r * r)) (ℓ : Fin (2 ^ csC r)) : Prop :=
  ∀ u : Fin (csB0 r), ρ (csCellIdx ℓ i (finProdFinEquiv (j, u))) ≠ none

private instance instDecidableIsChunkFixed {r : ℕ}
    (ρ : BitString.PartialAssignment (Fin (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))))
    (i : Fin (csC r)) (j : Fin (r * r)) (ℓ : Fin (2 ^ csC r)) :
    Decidable (isChunkFixed ρ i j ℓ) :=
  inferInstanceAs (Decidable (∀ u : Fin (csB0 r),
    ρ (csCellIdx ℓ i (finProdFinEquiv (j, u))) ≠ none))

/-- Fixed value of a completely fixed chunk `(ℓ, i, j)` under `ρ`. -/
private def fixedChunkBits {r : ℕ} (ρ : BitString.PartialAssignment
      (Fin (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))))
    (i : Fin (csC r)) (j : Fin (r * r)) (ℓ : Fin (2 ^ csC r)) : BitString (csB0 r) :=
  fun u ↦ (ρ (csCellIdx ℓ i (finProdFinEquiv (j, u)))).getD false

/-- When `isChunkFixed ρ i j ℓ`, `zeroChunk (csSlot (ρ.fill X) ℓ i) j` equals `fixedChunkBits`. -/
private theorem zeroChunk_fill_eq_fixedChunkBits {r : ℕ}
    (ρ : BitString.PartialAssignment (Fin (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))))
    (i : Fin (csC r)) (j : Fin (r * r)) (ℓ : Fin (2 ^ csC r))
    (hfix : isChunkFixed ρ i j ℓ)
    (X : BitString (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))) :
    zeroChunk (csSlot (ρ.fill X) ℓ i) j = fixedChunkBits ρ i j ℓ := by
  funext u
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (hfix u)
  rw [zeroChunk_csSlot_apply]
  simp only [fixedChunkBits, PartialAssignment.fill_of_eq_some hb, hb, Option.getD_some]

/-- Stage 1 pigeonhole lemma: if `#A₁ > #ρ.free / r²` and `#W₀ > 2 r²`, then some tribe
`j ∈ A₁` has at least `#W₀ / 2` (in fact `2 * #R_j ≥ #W₀`) cells `ℓ ∈ W₀` with chunk `(ℓ, i, j)`
completely fixed by `ρ`. -/
private theorem exists_revealed_tribe {r : ℕ} (hr : 2 ≤ r)
    (ρ : BitString.PartialAssignment (Fin (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))))
    (i : Fin (csC r)) (A₁ : Finset (Fin (r * r))) (W₀ : Finset (Fin (2 ^ csC r)))
    (hA : #ρ.free / (r * r) < #A₁) (hW : 2 * (r * r) < #W₀) :
    ∃ j ∈ A₁, #W₀ ≤ 2 * #(W₀.filter fun ℓ ↦ isChunkFixed ρ i j ℓ) := by
  classical
  by_contra hno
  push Not at hno
  -- Every pair `(j, ℓ)` with `j ∈ A₁` and `¬ isChunkFixed ρ i j ℓ` contributes a distinct free bit!
  let badPairs : Finset (Fin (r * r) × Fin (2 ^ csC r)) :=
    (A₁ ×ˢ W₀).filter fun p ↦ ¬ isChunkFixed ρ i p.1 p.2
  have hex_free : ∀ p ∈ badPairs,
      ∃ u : Fin (csB0 r), csCellIdx p.2 i (finProdFinEquiv (p.1, u)) ∈ ρ.free := by
    intro ⟨j, ℓ⟩ hp
    have hnotfix : ¬ isChunkFixed ρ i j ℓ := (mem_filter.mp hp).2
    simp only [isChunkFixed, not_forall, not_not] at hnotfix
    obtain ⟨u, hu⟩ := hnotfix
    exact ⟨u, PartialAssignment.mem_free.mpr hu⟩
  choose uFree huFree using hex_free
  have hb0_pos : 0 < csB0 r := by
    have hpow : r ^ 3 ≤ 2 ^ csB0 r := Nat.le_pow_clog (by norm_num) (r ^ 3)
    have h8 : 8 ≤ r ^ 3 := by
      have := Nat.pow_le_pow_left hr 3
      omega
    by_contra h0
    have heq : csB0 r = 0 := by omega
    rw [heq, pow_zero] at hpow
    omega
  have hcard_le : #badPairs ≤ #ρ.free := by
    refine Finset.card_le_card_of_injOn
      (fun p ↦ if hp : p ∈ badPairs then
        csCellIdx p.2 i (finProdFinEquiv (p.1, uFree p hp))
      else csCellIdx p.2 i (finProdFinEquiv (p.1, ⟨0, hb0_pos⟩))) ?_ ?_
    · intro p hp
      have hp' : p ∈ badPairs := mem_coe.mp hp
      simp only [hp', ↓reduceDIte]
      exact mem_coe.mpr (huFree p hp')
    · intro p₁ hp₁ p₂ hp₂ heq
      have hp₁' : p₁ ∈ badPairs := mem_coe.mp hp₁
      have hp₂' : p₂ ∈ badPairs := mem_coe.mp hp₂
      simp only [hp₁', hp₂', ↓reduceDIte] at heq
      have hinj := @csCellIdx_injective ((r * r) * r) (csC r) (csSlotWidth r)
        (p₁.2, i, finProdFinEquiv (p₁.1, uFree p₁ hp₁'))
        (p₂.2, i, finProdFinEquiv (p₂.1, uFree p₂ hp₂')) heq
      have hℓ : p₁.2 = p₂.2 := (Prod.mk.inj hinj).1
      have hfin := finProdFinEquiv.injective (Prod.mk.inj (Prod.mk.inj hinj).2).2
      have hj : p₁.1 = p₂.1 := (Prod.mk.inj hfin).1
      exact Prod.ext hj hℓ
  have hbad_ge : #A₁ * (r * r + 1) ≤ #badPairs := by
    have hsum : #badPairs = ∑ j ∈ A₁, #(W₀.filter fun ℓ ↦ ¬ isChunkFixed ρ i j ℓ) := by
      have h1 : badPairs = A₁.biUnion fun j ↦
          (W₀.filter fun ℓ ↦ ¬ isChunkFixed ρ i j ℓ).map
            ⟨fun ℓ ↦ (j, ℓ), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
        ext ⟨j, ℓ⟩
        simp only [badPairs, mem_filter, mem_product, mem_biUnion, mem_map]
        constructor
        · rintro ⟨⟨hj, hℓ⟩, hnf⟩
          exact ⟨j, hj, ℓ, ⟨hℓ, hnf⟩, rfl⟩
        · rintro ⟨j', hj', ℓ', ⟨hℓ', hnf⟩, heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨⟨hj', hℓ'⟩, hnf⟩
      rw [h1, card_biUnion]
      · refine sum_congr rfl fun j _ ↦ card_map _
      · intro j₁ _ j₂ _ hne
        rw [Function.onFun, disjoint_left]
        intro ⟨j, ℓ⟩ h1 h2
        simp only [mem_map] at h1 h2
        obtain ⟨_, _, h1'⟩ := h1
        obtain ⟨_, _, h2'⟩ := h2
        exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
    rw [hsum]
    calc
      #A₁ * (r * r + 1) = ∑ _j ∈ A₁, (r * r + 1) := by simp
      _ ≤ ∑ j ∈ A₁, #(W₀.filter fun ℓ ↦ ¬ isChunkFixed ρ i j ℓ) := by
          refine sum_le_sum fun j hj ↦ ?_
          have hlt := hno j hj
          have hpart := card_filter_add_card_filter_not (s := W₀) (fun ℓ ↦ isChunkFixed ρ i j ℓ)
          omega
  have hr2_pos : 0 < r * r := by nlinarith
  have hcontra : #ρ.free < #A₁ * (r * r + 1) := by
    have h1 : #ρ.free / (r * r) + 1 ≤ #A₁ := hA
    have hdiv := Nat.div_add_mod #ρ.free (r * r)
    have hmod : #ρ.free % (r * r) < r * r := Nat.mod_lt _ hr2_pos
    have h2 : #ρ.free < (#ρ.free / (r * r) + 1) * (r * r) := by nlinarith
    have h3 : (#ρ.free / (r * r) + 1) * (r * r) ≤ #A₁ * (r * r) :=
      Nat.mul_le_mul_right _ h1
    nlinarith
  omega

/-- Stage 1 tree for iteration `i`: queries at most `#A₁ + fuel` variables (where `fuel` bounds
the number of `true` outcomes shrinking `W₀`) to reach either `#A₁ ≤ #ρ.free / r²` or
`#W₀ ≤ 2 r²`, returning the pair `(A₁', W₀')` while preserving both invariants. -/
private noncomputable def stage1Tree {r : ℕ} (hr : 2 ≤ r)
    (ρ : BitString.PartialAssignment (Fin (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))))
    (i : Fin (csC r)) :
    (k : ℕ) → Finset (Fin (r * r)) → Finset (Fin (2 ^ csC r)) →
      DecisionTree (Fin (csNumVars ((r * r) * r) (csC r) (csSlotWidth r)))
        (Finset (Fin (r * r)) × Finset (Fin (2 ^ csC r)))
  | 0, A₁, W₀ => .leaf (A₁, W₀)
  | k + 1, A₁, W₀ =>
    if hcond : #ρ.free / (r * r) < #A₁ ∧ 2 * (r * r) < #W₀ then
      let j := (exists_revealed_tribe hr ρ i A₁ W₀ hcond.1 hcond.2).choose
      let R := W₀.filter fun ℓ ↦ isChunkFixed ρ i j ℓ
      -- First discard any cell `ℓ ∈ R` whose fixed chunk fails to decode to a valid `(j, u)`!
      let Rbad := R.filter fun ℓ ↦ (decodeTribeZero j (fixedChunkBits ρ i j ℓ)).isNone
      if hbad : Rbad.Nonempty then
        stage1Tree hr ρ i (k + 1) A₁ (W₀ \ Rbad)
      else
        -- Every `ℓ ∈ R` decodes to some `u(ℓ) : Fin r`. Pick the most popular `u₀ : Fin r`.
        let bucket (u : Fin r) : Finset (Fin (2 ^ csC r)) :=
          R.filter fun ℓ ↦ decodeTribeZero j (fixedChunkBits ρ i j ℓ) = some u
        let u₀ : Fin r := (Finset.exists_mem_eq_sup univ
          (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun u ↦ #(bucket u))).choose
        .node (csAddrIdx i (finProdFinEquiv (j, u₀)))
          (stage1Tree hr ρ i k (A₁.erase j) W₀)
          (stage1Tree hr ρ i k A₁ (W₀ \ bucket u₀))
    else
      .leaf (A₁, W₀)
termination_by k _A₁ W₀ => (k, #W₀)
decreasing_by
  · right
    have hsub : W₀ \ Rbad ⊂ W₀ := by
      refine sdiff_ssubset ?_ hbad
      intro ℓ hℓ
      exact (mem_filter.mp (mem_filter.mp hℓ).1).1
    exact card_lt_card hsub
  · left; exact Nat.lt_succ_self k
  · left; exact Nat.lt_succ_self k

/-- Depth of `stage1Tree hr ρ i k A₁ W₀` is at most `k`. -/
private theorem depth_stage1Tree_le {r : ℕ} (hr : 2 ≤ r)
    (ρ : BitString.PartialAssignment (Fin (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))))
    (i : Fin (csC r)) (k : ℕ) (A₁ : Finset (Fin (r * r))) (W₀ : Finset (Fin (2 ^ csC r))) :
    (stage1Tree hr ρ i k A₁ W₀).depth ≤ k := by
  classical
  -- Strong induction on `(k, #W₀)` via `Nat.strong_induction_on` on `k` then `#W₀`.
  induction k using Nat.strong_induction_on generalizing A₁ W₀ with
  | _ k ihk =>
    cases k with
    | zero => simp [stage1Tree]
    | succ k =>
      induction hWcard : #W₀ using Nat.strong_induction_on generalizing W₀ with
      | _ w ihw =>
        unfold stage1Tree
        split_ifs with hcond
        · dsimp only
          split_ifs with hbad
          · refine ihw #(W₀ \ _) ?_ _ rfl
            rw [← hWcard]
            refine card_lt_card (sdiff_ssubset ?_ hbad)
            intro ℓ hℓ
            exact (mem_filter.mp (mem_filter.mp hℓ).1).1
          · simp only [DecisionTree.depth_node]
            exact Nat.add_le_add_right
              (max_le (ihk k (Nat.lt_succ_self k) _ _) (ihk k (Nat.lt_succ_self k) _ _)) 1
        · simp

/-- Stage 1 correctness and termination guarantee: starting with `k = #A₁ + (2 * r - 1) * csC r`
and `#W₀ * (2 * r) ^ s ≤ 2 ^ (csC r) * (2 * r - 1) ^ s` (for `s = 0` initially), `stage1Tree`
always terminates in a leaf `(A₁', W₀')` satisfying `#A₁' ≤ #ρ.free / r² ∨ #W₀' ≤ 2 r²`, while
preserving both invariants. -/
private theorem stage1Tree_spec {r : ℕ} (hr : 2 ≤ r)
    (ρ : BitString.PartialAssignment (Fin (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))))
    (i : Fin (csC r)) :
    ∀ (k s : ℕ) (A₁ : Finset (Fin (r * r))) (W₀ : Finset (Fin (2 ^ csC r))),
      #A₁ + ((2 * r - 1) * csC r - s) ≤ k →
      s ≤ (2 * r - 1) * csC r →
      #W₀ * (2 * r) ^ s ≤ 2 ^ csC r * (2 * r - 1) ^ s →
      ∀ X : BitString (csNumVars ((r * r) * r) (csC r) (csSlotWidth r)),
        (∀ j ∉ A₁, ∃ u : Fin r, (ρ.fill X) (csAddrIdx i (finProdFinEquiv (j, u))) = false) →
        (cheatSheetTribes r hr (ρ.fill X) = true →
          tribesParam r (csAddr (ρ.fill X) i) = false →
          csAddress (tribesParam r) (ρ.fill X) ∈ W₀) →
        let res := (stage1Tree hr ρ i k A₁ W₀).eval (ρ.fill X)
        (#res.1 ≤ #ρ.free / (r * r) ∨ #res.2 ≤ 2 * (r * r)) ∧
        (∀ j ∉ res.1, ∃ u : Fin r, (ρ.fill X) (csAddrIdx i (finProdFinEquiv (j, u))) = false) ∧
        (cheatSheetTribes r hr (ρ.fill X) = true →
          tribesParam r (csAddr (ρ.fill X) i) = false →
          csAddress (tribesParam r) (ρ.fill X) ∈ res.2) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
    intro s A₁ W₀ hk hs hpot X hInvA hInvW
    cases k with
    | zero =>
      -- Here `#A₁ = 0` and `s = (2 * r - 1) * csC r`, so `#A₁ ≤ #ρ.free / (r * r)` trivially!
      have hA0 : #A₁ = 0 := by omega
      simp only [stage1Tree, DecisionTree.eval_leaf]
      exact ⟨Or.inl (by rw [hA0]; exact Nat.zero_le _), hInvA, hInvW⟩
    | succ k =>
      induction hWcard : #W₀ using Nat.strong_induction_on generalizing W₀ with
      | _ w ihw =>
        unfold stage1Tree
        split_ifs with hcond
        · dsimp only
          split_ifs with hbad
          · -- Pruning invalid-revealed cells preserves invariants and decreases `#W₀`.
            set j := (exists_revealed_tribe hr ρ i A₁ W₀ hcond.1 hcond.2).choose
            set R := W₀.filter fun ℓ ↦ isChunkFixed ρ i j ℓ
            set Rbad := R.filter fun ℓ ↦ (decodeTribeZero j (fixedChunkBits ρ i j ℓ)).isNone
            have hsub : W₀ \ Rbad ⊂ W₀ := by
              refine sdiff_ssubset ?_ hbad
              intro ℓ hℓ
              exact (mem_filter.mp (mem_filter.mp hℓ).1).1
            have hpot' : #(W₀ \ Rbad) * (2 * r) ^ s ≤ 2 ^ csC r * (2 * r - 1) ^ s :=
              (Nat.mul_le_mul_right _ (card_le_card sdiff_subset)).trans hpot
            have hInvW' : cheatSheetTribes r hr (ρ.fill X) = true →
                tribesParam r (csAddr (ρ.fill X) i) = false →
                csAddress (tribesParam r) (ρ.fill X) ∈ W₀ \ Rbad := fun hcs h0 ↦ by
              refine mem_sdiff.mpr ⟨hInvW hcs h0, fun hmem ↦ ?_⟩
              have hfix : isChunkFixed ρ i j (csAddress (tribesParam r) (ρ.fill X)) :=
                (mem_filter.mp (mem_filter.mp hmem).1).2
              have hnone : (decodeTribeZero j
                  (fixedChunkBits ρ i j (csAddress (tribesParam r) (ρ.fill X)))).isNone = true :=
                (mem_filter.mp hmem).2
              have hvi := (cheatSheetTribes_eq_true_iff hr (ρ.fill X)).mp hcs i
              rw [h0] at hvi
              obtain ⟨u, hdec, _⟩ := (verifyTribes_false_eq_true_iff hr _ _).mp hvi j
              rw [zeroChunk_fill_eq_fixedChunkBits ρ i j _ hfix X] at hdec
              simp [hdec] at hnone
            exact ihw #(W₀ \ Rbad) (hWcard ▸ card_lt_card hsub) (W₀ \ Rbad) hpot' hInvW' rfl
          · -- Active query of `(j, u₀)`.
            set j := (exists_revealed_tribe hr ρ i A₁ W₀ hcond.1 hcond.2).choose
            have hj_spec := (exists_revealed_tribe hr ρ i A₁ W₀ hcond.1 hcond.2).choose_spec
            have hjA : j ∈ A₁ := hj_spec.1
            have hR_card : #W₀ ≤ 2 * #(W₀.filter fun ℓ ↦ isChunkFixed ρ i j ℓ) := hj_spec.2
            set R := W₀.filter fun ℓ ↦ isChunkFixed ρ i j ℓ
            set bucket : Fin r → Finset (Fin (2 ^ csC r)) := fun u ↦
              R.filter fun ℓ ↦ decodeTribeZero j (fixedChunkBits ρ i j ℓ) = some u
            set u₀ : Fin r := (Finset.exists_mem_eq_sup univ
              (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun u ↦ #(bucket u))).choose
            have hu₀_spec : univ.sup (fun u ↦ #(bucket u)) = #(bucket u₀) :=
              (Finset.exists_mem_eq_sup univ
                (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun u ↦ #(bucket u))).choose_spec.2
            simp only [DecisionTree.eval_node]
            cases hx : (ρ.fill X) (csAddrIdx i (finProdFinEquiv (j, u₀))) with
            | false =>
              simp only [Bool.cond_false]
              have hAcard : #(A₁.erase j) + 1 = #A₁ := card_erase_add_one hjA
              refine ihk k (Nat.lt_succ_self k) s (A₁.erase j) W₀ (by omega) hs hpot X ?_ hInvW
              intro j' hj'
              by_cases hjj : j' = j
              · subst hjj; exact ⟨u₀, hx⟩
              · exact hInvA j' fun hm ↦ hj' (mem_erase.mpr ⟨hjj, hm⟩)
            | true =>
              simp only [Bool.cond_true]
              -- Prove `2 * r * #(bucket u₀) ≥ #W₀` by pigeonhole on `R`.
              have hR_sum : ∑ u : Fin r, #(bucket u) = #R := by
                have hpart : R = univ.biUnion bucket := by
                  ext ℓ
                  simp only [mem_biUnion, mem_univ, true_and, bucket, mem_filter]
                  constructor
                  · intro hℓR
                    have hnotnone : ¬ (decodeTribeZero j (fixedChunkBits ρ i j ℓ)).isNone := by
                      intro hnone
                      exact hbad ⟨ℓ, mem_filter.mpr ⟨hℓR, hnone⟩⟩
                    cases hdec : decodeTribeZero j (fixedChunkBits ρ i j ℓ) with
                    | none => simp [hdec] at hnotnone
                    | some u => exact ⟨u, hℓR, rfl⟩
                  · rintro ⟨_, hℓR, _⟩; exact hℓR
                rw [hpart, card_biUnion]
                intro u₁ _ u₂ _ hne
                rw [Function.onFun, disjoint_left]
                intro ℓ h1 h2
                have e1 := (mem_filter.mp h1).2
                have e2 := (mem_filter.mp h2).2
                exact hne (Option.some.inj (e1.symm.trans e2))
              have hbu₀_ge : #R ≤ r * #(bucket u₀) := by
                calc
                  #R = ∑ u : Fin r, #(bucket u) := hR_sum.symm
                  _ ≤ ∑ _u : Fin r, #(bucket u₀) := by
                      refine sum_le_sum fun u _ ↦ ?_
                      rw [← hu₀_spec]
                      exact Finset.le_sup (f := fun u ↦ #(bucket u)) (mem_univ u)
                  _ = r * #(bucket u₀) := by simp
              have h2r_bu₀ : #W₀ ≤ 2 * r * #(bucket u₀) := by nlinarith
              have hb_sub : bucket u₀ ⊆ W₀ := fun ℓ hℓ ↦
                (mem_filter.mp (mem_filter.mp hℓ).1).1
              have hcard_sdiff : #(W₀ \ bucket u₀) + #(bucket u₀) = #W₀ :=
                card_sdiff_add_card_eq_card hb_sub
              have hshrink : #(W₀ \ bucket u₀) * (2 * r) ≤ #W₀ * (2 * r - 1) := by
                have h1 : #(W₀ \ bucket u₀) * (2 * r) + (2 * r) * #(bucket u₀) =
                    #W₀ * (2 * r) := by
                  rw [mul_comm (2 * r), ← Nat.add_mul, hcard_sdiff]
                have h2 : #W₀ * (2 * r) = #W₀ * (2 * r - 1) + #W₀ := by
                  have : 2 * r = (2 * r - 1) + 1 := by omega
                  conv_lhs => rw [this]
                  rw [Nat.mul_add, mul_one]
                omega
              -- `s < (2 * r - 1) * csC r` must hold (else `hpot` forces `#W₀ ≤ 1 ≤ 2 r²`).
              have hs_lt : s < (2 * r - 1) * csC r := by
                by_contra hge
                have hseq : s = (2 * r - 1) * csC r := by omega
                rw [hseq] at hpot
                have h2 := shrink_step_bound (c := csC r) hr
                have hpos : 0 < (2 * r) ^ ((2 * r - 1) * csC r) := by positivity
                have hWle1 : #W₀ ≤ 1 := by nlinarith
                have := hcond.2
                nlinarith
              have hpot' : #(W₀ \ bucket u₀) * (2 * r) ^ (s + 1) ≤
                  2 ^ csC r * (2 * r - 1) ^ (s + 1) := by
                rw [pow_succ, pow_succ]
                calc
                  #(W₀ \ bucket u₀) * ((2 * r) ^ s * (2 * r))
                    = (#(W₀ \ bucket u₀) * (2 * r)) * (2 * r) ^ s := by ring
                  _ ≤ (#W₀ * (2 * r - 1)) * (2 * r) ^ s := Nat.mul_le_mul_right _ hshrink
                  _ = (#W₀ * (2 * r) ^ s) * (2 * r - 1) := by ring
                  _ ≤ (2 ^ csC r * (2 * r - 1) ^ s) * (2 * r - 1) :=
                      Nat.mul_le_mul_right _ hpot
                  _ = 2 ^ csC r * ((2 * r - 1) ^ s * (2 * r - 1)) := by ring
              refine ihk k (Nat.lt_succ_self k) (s + 1) A₁ (W₀ \ bucket u₀)
                (by omega) (by omega) hpot' X hInvA ?_
              intro hcs h0
              refine mem_sdiff.mpr ⟨hInvW hcs h0, fun hmem ↦ ?_⟩
              have hfix : isChunkFixed ρ i j (csAddress (tribesParam r) (ρ.fill X)) :=
                (mem_filter.mp (mem_filter.mp hmem).1).2
              have hdec : decodeTribeZero j
                  (fixedChunkBits ρ i j (csAddress (tribesParam r) (ρ.fill X))) = some u₀ :=
                (mem_filter.mp hmem).2
              have hvi := (cheatSheetTribes_eq_true_iff hr (ρ.fill X)).mp hcs i
              rw [h0] at hvi
              obtain ⟨u, hdec', hxf⟩ := (verifyTribes_false_eq_true_iff hr _ _).mp hvi j
              rw [zeroChunk_fill_eq_fixedChunkBits ρ i j _ hfix X] at hdec'
              have hu : u = u₀ := Option.some.inj (hdec'.symm.trans hdec)
              subst hu
              exact Bool.false_ne_true (hxf.symm.trans hx)
        · -- Stopped because `¬(#ρ.free / r² < #A₁ ∧ 2 r² < #W₀)`.
          simp only [DecisionTree.eval_leaf]
          have hstop : #A₁ ≤ #ρ.free / (r * r) ∨ #W₀ ≤ 2 * (r * r) := by omega
          exact ⟨hstop, hInvA, hInvW⟩

/-- Decision tree querying all `r` bits of every tribe in `A₁` for copy `i`, returning `true` iff
some tribe in `A₁` is all-`true`. -/
private def checkTribesList {r : ℕ} (i : Fin (csC r)) :
    List (Fin (r * r)) →
      DecisionTree (Fin (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))) Bool
  | [] => .leaf false
  | j :: rest =>
    (queryFin r fun u ↦ csAddrIdx i (finProdFinEquiv (j, u))).bind fun bits ↦
      if ∀ u : Fin r, bits u = true then .leaf true else checkTribesList i rest

private theorem depth_checkTribesList_le {r : ℕ} (i : Fin (csC r)) (L : List (Fin (r * r))) :
    (checkTribesList i L).depth ≤ L.length * r := by
  induction L with
  | nil => simp [checkTribesList]
  | cons j rest ih =>
    simp only [checkTribesList, List.length_cons]
    refine (depth_bind_le _ _ (d := rest.length * r) fun bits ↦ ?_).trans ?_
    · split_ifs
      · simp
      · exact ih
    · rw [depth_queryFin]; ring_nf; omega

private theorem eval_checkTribesList {r : ℕ} (i : Fin (csC r)) (L : List (Fin (r * r)))
    (X : BitString (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))) :
    (checkTribesList i L).eval X = true ↔
      ∃ j ∈ L, ∀ u : Fin r, X (csAddrIdx i (finProdFinEquiv (j, u))) = true := by
  induction L with
  | nil => simp [checkTribesList]
  | cons j rest ih =>
    simp only [checkTribesList, DecisionTree.eval_bind, eval_queryFin, List.mem_cons]
    split_ifs with hall
    · simp only [DecisionTree.eval_leaf, true_iff]
      exact ⟨j, Or.inl rfl, hall⟩
    · rw [ih]
      constructor
      · rintro ⟨j', hj', h⟩; exact ⟨j', Or.inr hj', h⟩
      · rintro ⟨j', rfl | hj', h⟩
        · exact absurd h hall
        · exact ⟨j', hj', h⟩

/-- One iteration `i` of the restricted query algorithm (`lem:D-cs-restricted-ub`): refines the
alive cell set `V` into a subset `V' ⊆ V` whose elements all agree on bit `i`. -/
private noncomputable def iterRestrictedTree {r : ℕ} (hr : 2 ≤ r)
    (ρ : BitString.PartialAssignment (Fin (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))))
    (i : Fin (csC r)) (V : Finset (Fin (2 ^ csC r))) :
    DecisionTree (Fin (csNumVars ((r * r) * r) (csC r) (csSlotWidth r)))
      (Finset (Fin (2 ^ csC r))) :=
  let V₀ := V.filter fun ℓ ↦ natToBits (csC r) ℓ.val i = false
  let V₁ := V.filter fun ℓ ↦ natToBits (csC r) ℓ.val i = true
  let k₁ := r * r + (2 * r - 1) * csC r
  (stage1Tree hr ρ i k₁ univ V₀).bind fun ⟨A₁, W₀⟩ ↦
    if #A₁ ≤ #ρ.free / (r * r) then
      (checkTribesList i A₁.toList).map fun b ↦ if b then V₁ else W₀
    else if #W₀ ≤ 2 * (r * r) then
      match W₀.toList with
      | [] => .leaf V₁
      | ℓ :: rest =>
        (tournamentTree hr ℓ rest).bind fun cand ↦
          (verifySlot0Tree hr cand i).map fun ok ↦ if ok then {cand} else V₁
    else
      .leaf ∅

private theorem depth_iterRestrictedTree_le {r : ℕ} (hr : 2 ≤ r)
    (ρ : BitString.PartialAssignment (Fin (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))))
    (i : Fin (csC r)) (V : Finset (Fin (2 ^ csC r))) :
    (iterRestrictedTree hr ρ i V).depth ≤
      (r * r + 2 * r * csC r) +
        (#ρ.free / r + 2 * (r * r) * (csB1 r + csB0 r + 1) + (csSlotWidth r + r * r)) := by
  classical
  dsimp only [iterRestrictedTree]
  set S2 := #ρ.free / r + 2 * (r * r) * (csB1 r + csB0 r + 1) + (csSlotWidth r + r * r)
  have hinner : ∀ p : Finset (Fin (r * r)) × Finset (Fin (2 ^ csC r)),
      (if #p.1 ≤ #ρ.free / (r * r) then
        (checkTribesList i p.1.toList).map fun b ↦
          if b then V.filter fun ℓ ↦ natToBits (csC r) ℓ.val i = true else p.2
      else if #p.2 ≤ 2 * (r * r) then
        match p.2.toList with
        | [] => .leaf (V.filter fun ℓ ↦ natToBits (csC r) ℓ.val i = true)
        | ℓ :: rest =>
          (tournamentTree hr ℓ rest).bind fun cand ↦
            (verifySlot0Tree hr cand i).map fun ok ↦
              if ok then {cand} else V.filter fun ℓ ↦ natToBits (csC r) ℓ.val i = true
      else
        .leaf ∅).depth ≤ S2 := by
    rintro ⟨A₁, W₀⟩
    dsimp only
    split_ifs with hA hW
    · rw [DecisionTree.depth_map]
      have h1 := depth_checkTribesList_le i A₁.toList
      rw [Finset.length_toList] at h1
      have hdiv : #ρ.free / (r * r) * r ≤ #ρ.free / r := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < r), mul_assoc]
        exact Nat.div_mul_le_self #ρ.free (r * r)
      have h2 : #A₁ * r ≤ #ρ.free / r := (Nat.mul_le_mul_right r hA).trans hdiv
      have h3 : #A₁ * r ≤ S2 := h2.trans (Nat.le_add_right _ _) |>.trans (Nat.le_add_right _ _)
      exact h1.trans h3
    · cases hL : W₀.toList with
      | nil => simp
      | cons ℓ rest =>
        refine (depth_bind_le _ _ (d := csSlotWidth r + r * r) fun cand ↦ ?_).trans ?_
        · rw [DecisionTree.depth_map]
          exact depth_verifySlot0Tree_le hr cand i
        · have h1 := depth_tournamentTree_le hr ℓ rest
          have hlen : rest.length + 1 = #W₀ := by
            have := congrArg List.length hL
            simpa [Finset.length_toList] using this.symm
          have h2 : rest.length * (csB1 r + csB0 r + 1) ≤
              2 * (r * r) * (csB1 r + csB0 r + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          exact Nat.add_le_add_right ((h1.trans h2).trans (Nat.le_add_left _ _)) _
    · simp
  refine (depth_bind_le _ _ hinner).trans ?_
  have h1 := depth_stage1Tree_le hr ρ i (r * r + (2 * r - 1) * csC r) univ
    (V.filter fun ℓ ↦ natToBits (csC r) ℓ.val i = false)
  have h2 : (2 * r - 1) * csC r ≤ 2 * r * csC r := Nat.mul_le_mul_right _ (by omega)
  exact Nat.add_le_add_right (h1.trans (Nat.add_le_add_left h2 _)) _

private theorem iterRestrictedTree_spec {r : ℕ} (hr : 2 ≤ r)
    (ρ : BitString.PartialAssignment (Fin (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))))
    (i : Fin (csC r)) (V : Finset (Fin (2 ^ csC r)))
    (X : BitString (csNumVars ((r * r) * r) (csC r) (csSlotWidth r)))
    (hInv : cheatSheetTribes r hr (ρ.fill X) = true →
      csAddress (tribesParam r) (ρ.fill X) ∈ V) :
    let V' := (iterRestrictedTree hr ρ i V).eval (ρ.fill X)
    V' ⊆ V ∧
    (∀ ℓ₁ ∈ V', ∀ ℓ₂ ∈ V', natToBits (csC r) ℓ₁.val i = natToBits (csC r) ℓ₂.val i) ∧
    (cheatSheetTribes r hr (ρ.fill X) = true → csAddress (tribesParam r) (ρ.fill X) ∈ V') := by
  classical
  set V₀ := V.filter fun ℓ ↦ natToBits (csC r) ℓ.val i = false
  set V₁ := V.filter fun ℓ ↦ natToBits (csC r) ℓ.val i = true
  have hV₀_sub : V₀ ⊆ V := filter_subset _ _
  have hV₁_sub : V₁ ⊆ V := filter_subset _ _
  have hV₀_bit : ∀ ℓ₁ ∈ V₀, ∀ ℓ₂ ∈ V₀,
      natToBits (csC r) ℓ₁.val i = natToBits (csC r) ℓ₂.val i := fun ℓ₁ h1 ℓ₂ h2 ↦
    (mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm
  have hV₁_bit : ∀ ℓ₁ ∈ V₁, ∀ ℓ₂ ∈ V₁,
      natToBits (csC r) ℓ₁.val i = natToBits (csC r) ℓ₂.val i := fun ℓ₁ h1 ℓ₂ h2 ↦
    (mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm
  have haddr_bit : natToBits (csC r) (csAddress (tribesParam r) (ρ.fill X)).val i =
      tribesParam r (csAddr (ρ.fill X) i) := by
    have hfn : natToBits (csC r) (csAddress (tribesParam r) (ρ.fill X)).val =
        fun j ↦ tribesParam r (csAddr (ρ.fill X) j) := by
      apply bitsToNat_injective
      rw [bitsToNat_natToBits (csAddress (tribesParam r) (ρ.fill X)).isLt]
      rfl
    exact congrFun hfn i
  have hpot0 : #V₀ * (2 * r) ^ 0 ≤ 2 ^ csC r * (2 * r - 1) ^ 0 := by
    simp only [pow_zero, mul_one]
    exact (card_le_univ V₀).trans_eq (Fintype.card_fin _)
  have hInvW0 : cheatSheetTribes r hr (ρ.fill X) = true →
      tribesParam r (csAddr (ρ.fill X) i) = false →
      csAddress (tribesParam r) (ρ.fill X) ∈ V₀ := fun hcs h0 ↦
    mem_filter.mpr ⟨hInv hcs, haddr_bit.trans h0⟩
  have hst := stage1Tree_spec hr ρ i (r * r + (2 * r - 1) * csC r) 0 univ V₀
    (by simp) (Nat.zero_le _) hpot0 X (fun j hj ↦ absurd (mem_univ j) hj) hInvW0
  -- Also note `res.2 ⊆ V₀` because `stage1Tree` only ever removes elements from `W₀`!
  have hW_sub : ∀ (k : ℕ) (A : Finset (Fin (r * r))) (W : Finset (Fin (2 ^ csC r))),
      ((stage1Tree hr ρ i k A W).eval (ρ.fill X)).2 ⊆ W := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ihk =>
      intro A W
      cases k with
      | zero => simp [stage1Tree]
      | succ k =>
        induction hWc : #W using Nat.strong_induction_on generalizing W with
        | _ w ihw =>
          unfold stage1Tree
          split_ifs with hcond
          · dsimp only
            split_ifs with hbad
            · have hsub : W \ _ ⊂ W := sdiff_ssubset (fun ℓ hℓ ↦
                (mem_filter.mp (mem_filter.mp hℓ).1).1) hbad
              exact (ihw _ (hWc ▸ card_lt_card hsub) _ rfl).trans sdiff_subset
            · simp only [DecisionTree.eval_node]
              cases (ρ.fill X) _ with
              | false => exact ihk k (Nat.lt_succ_self k) _ W
              | true => exact (ihk k (Nat.lt_succ_self k) A _).trans sdiff_subset
          · simp
  set res := (stage1Tree hr ρ i (r * r + (2 * r - 1) * csC r) univ V₀).eval (ρ.fill X)
  have hresW_sub : res.2 ⊆ V₀ := hW_sub _ univ V₀
  obtain ⟨hstop, hInvA, hInvW⟩ := hst
  have hres_eq :
      (stage1Tree hr ρ i (r * r + (2 * r - 1) * csC r) univ V₀).eval (ρ.fill X) = res := rfl
  dsimp only [iterRestrictedTree]
  rw [DecisionTree.eval_bind]
  simp only [show V.filter (fun ℓ ↦ natToBits (csC r) ℓ.val i = false) = V₀ from rfl,
    show V.filter (fun ℓ ↦ natToBits (csC r) ℓ.val i = true) = V₁ from rfl, hres_eq]
  split_ifs with hA hW
  · -- Case 2a: exhaustively checked `A₁`.
    simp only [DecisionTree.eval_map]
    cases hb : (checkTribesList i res.1.toList).eval (ρ.fill X) with
    | true =>
      simp only [↓reduceIte]
      have htribes1 : tribesParam r (csAddr (ρ.fill X) i) = true := by
        obtain ⟨j, _, hj⟩ := (eval_checkTribesList i res.1.toList (ρ.fill X)).mp hb
        exact tribes_eq_true_iff.mpr ⟨j, hj⟩
      exact ⟨hV₁_sub, hV₁_bit, fun hcs ↦ mem_filter.mpr ⟨hInv hcs, haddr_bit.trans htribes1⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have htribes0 : tribesParam r (csAddr (ρ.fill X) i) = false := by
        by_contra hne
        obtain ⟨j, hj⟩ := tribes_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hne)
        have hjA : j ∈ res.1 := by
          by_contra hnot
          obtain ⟨u, hu⟩ := hInvA j hnot
          exact Bool.false_ne_true (hu.symm.trans (hj u))
        have htrue : (checkTribesList i res.1.toList).eval (ρ.fill X) = true :=
          (eval_checkTribesList i res.1.toList (ρ.fill X)).mpr ⟨j, mem_toList.mpr hjA, hj⟩
        exact Bool.false_ne_true (hb.symm.trans htrue)
      exact ⟨hresW_sub.trans hV₀_sub,
        fun ℓ₁ h1 ℓ₂ h2 ↦ hV₀_bit ℓ₁ (hresW_sub h1) ℓ₂ (hresW_sub h2),
        fun hcs ↦ hInvW hcs htribes0⟩
  · -- Case 2b: `#res.2 ≤ 2 r²`, tournament + verify slot `i`.
    cases hL : res.2.toList with
    | nil =>
      simp only [DecisionTree.eval_leaf]
      refine ⟨hV₁_sub, hV₁_bit, fun hcs ↦ ?_⟩
      cases ht : tribesParam r (csAddr (ρ.fill X) i) with
      | true => exact mem_filter.mpr ⟨hInv hcs, haddr_bit.trans ht⟩
      | false =>
        have hmem := mem_toList.mpr (hInvW hcs ht)
        rw [hL] at hmem
        simp at hmem
    | cons ℓ rest =>
      simp only [DecisionTree.eval_bind, DecisionTree.eval_map, eval_verifySlot0Tree]
      set cand := (tournamentTree hr ℓ rest).eval (ρ.fill X)
      have hcand_mem : cand ∈ ℓ :: rest :=
        eval_tournamentTree_mem hr ℓ rest (ρ.fill X)
      have hcand_V : cand ∈ V :=
        hV₀_sub (hresW_sub (mem_toList.mp (hL.symm ▸ hcand_mem)))
      cases hok : verifyTribes r hr false (csAddr (ρ.fill X) i) (csSlot (ρ.fill X) cand i) with
      | true =>
        simp only [↓reduceIte]
        refine ⟨singleton_subset_iff.mpr hcand_V, fun ℓ₁ h1 ℓ₂ h2 ↦ ?_, fun hcs ↦ ?_⟩
        · rw [mem_singleton.mp h1, mem_singleton.mp h2]
        · have ht0 : tribesParam r (csAddr (ρ.fill X) i) = false :=
            tribesParam_eq_of_verifyTribes hr hok
          have hmem : csAddress (tribesParam r) (ρ.fill X) ∈ ℓ :: rest := by
            rw [← hL]; exact mem_toList.mpr (hInvW hcs ht0)
          have heq : cand = csAddress (tribesParam r) (ρ.fill X) :=
            eval_tournamentTree_eq hr ℓ rest hcs hmem
          exact mem_singleton.mpr heq.symm
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨hV₁_sub, hV₁_bit, fun hcs ↦ ?_⟩
        cases ht : tribesParam r (csAddr (ρ.fill X) i) with
        | true => exact mem_filter.mpr ⟨hInv hcs, haddr_bit.trans ht⟩
        | false =>
          have hmem : csAddress (tribesParam r) (ρ.fill X) ∈ ℓ :: rest := by
            rw [← hL]; exact mem_toList.mpr (hInvW hcs ht)
          have heq : cand = csAddress (tribesParam r) (ρ.fill X) :=
            eval_tournamentTree_eq hr ℓ rest hcs hmem
          have hvi := (cheatSheetTribes_eq_true_iff hr (ρ.fill X)).mp hcs i
          rw [ht, ← heq] at hvi
          exact absurd (hok.symm.trans hvi) Bool.false_ne_true
  · -- Impossible by `hstop`!
    exact absurd hstop (by push Not; exact ⟨by omega, by omega⟩)

/-- Run iterations `0, 1, ..., s - 1` of `iterRestrictedTree` starting from `V`. -/
private noncomputable def runItersRestricted {r : ℕ} (hr : 2 ≤ r)
    (ρ : BitString.PartialAssignment (Fin (csNumVars ((r * r) * r) (csC r) (csSlotWidth r)))) :
    (s : ℕ) → s ≤ csC r → Finset (Fin (2 ^ csC r)) →
      DecisionTree (Fin (csNumVars ((r * r) * r) (csC r) (csSlotWidth r)))
        (Finset (Fin (2 ^ csC r)))
  | 0, _, V => .leaf V
  | s + 1, hs, V =>
    (runItersRestricted hr ρ s (Nat.le_of_succ_le hs) V).bind fun V' ↦
      iterRestrictedTree hr ρ ⟨s, hs⟩ V'

private theorem depth_runItersRestricted_le {r : ℕ} (hr : 2 ≤ r)
    (ρ : BitString.PartialAssignment (Fin (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))))
    (s : ℕ) (hs : s ≤ csC r) (V : Finset (Fin (2 ^ csC r))) :
    (runItersRestricted hr ρ s hs V).depth ≤
      s * ((r * r + 2 * r * csC r) +
        (#ρ.free / r + 2 * (r * r) * (csB1 r + csB0 r + 1) + (csSlotWidth r + r * r))) := by
  induction s with
  | zero => simp [runItersRestricted]
  | succ s ih =>
    simp only [runItersRestricted]
    set B := (r * r + 2 * r * csC r) +
      (#ρ.free / r + 2 * (r * r) * (csB1 r + csB0 r + 1) + (csSlotWidth r + r * r))
    refine (depth_bind_le _ _ (d := B)
      fun V' ↦ depth_iterRestrictedTree_le hr ρ ⟨s, hs⟩ V').trans ?_
    have h1 := ih (Nat.le_of_succ_le hs)
    have : (s + 1) * B = s * B + B := by ring
    omega

private theorem runItersRestricted_spec {r : ℕ} (hr : 2 ≤ r)
    (ρ : BitString.PartialAssignment (Fin (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))))
    (s : ℕ) (hs : s ≤ csC r)
    (X : BitString (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))) :
    let V := (runItersRestricted hr ρ s hs univ).eval (ρ.fill X)
    (∀ ℓ₁ ∈ V, ∀ ℓ₂ ∈ V, ∀ j : Fin (csC r), j.val < s →
      natToBits (csC r) ℓ₁.val j = natToBits (csC r) ℓ₂.val j) ∧
    (cheatSheetTribes r hr (ρ.fill X) = true → csAddress (tribesParam r) (ρ.fill X) ∈ V) := by
  induction s with
  | zero =>
    simp only [runItersRestricted, DecisionTree.eval_leaf]
    exact ⟨fun _ _ _ _ _ hj ↦ absurd hj (Nat.not_lt_zero _), fun _ ↦ mem_univ _⟩
  | succ s ih =>
    simp only [runItersRestricted, DecisionTree.eval_bind]
    obtain ⟨hbits_prev, hInv_prev⟩ := ih (Nat.le_of_succ_le hs)
    set Vprev := (runItersRestricted hr ρ s (Nat.le_of_succ_le hs) univ).eval (ρ.fill X)
    obtain ⟨hsub, hbit_s, hInv_s⟩ := iterRestrictedTree_spec hr ρ ⟨s, hs⟩ Vprev X hInv_prev
    refine ⟨fun ℓ₁ h1 ℓ₂ h2 j hj ↦ ?_, hInv_s⟩
    by_cases hjs : j.val < s
    · exact hbits_prev ℓ₁ (hsub h1) ℓ₂ (hsub h2) j hjs
    · have hjeq : j = ⟨s, hs⟩ := Fin.ext (by dsimp; omega)
      subst hjeq
      exact hbit_s ℓ₁ h1 ℓ₂ h2

/-- **Lemma `lem:D-cs-restricted-ub`** (explicit non-asymptotic form): for every `r ≥ 2` and every
partial assignment `ρ` on the variables of `f_CS = cheatSheetTribes r`,
`D(f_CS|_ρ) ≤ c * (r² + 2 r c + |ρ.free| / r + 2 r² (b₁ + b₀ + 1) + r² (b₀ + 1)) + c * r² (b₀ + 1)`.
When `|ρ.free| ≤ C · D(f_CS) = O(r³ log r)`, every term is `O(r² log² r) = O(k log² k)`. -/
theorem complexity_cheatSheetTribes_comp_fill_le {r : ℕ} (hr : 2 ≤ r)
    (ρ : BitString.PartialAssignment (Fin (csNumVars ((r * r) * r) (csC r) (csSlotWidth r)))) :
    DecisionTree.complexity (cheatSheetTribes r hr ∘ ρ.fill) ≤
      csC r * ((r * r + 2 * r * csC r) +
        (#ρ.free / r + 2 * (r * r) * (csB1 r + csB0 r + 1) + (csSlotWidth r + r * r))) +
      csC r * (csSlotWidth r + r * r) := by
  classical
  let Traw : DecisionTree (Fin (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))) Bool :=
    (runItersRestricted hr ρ (csC r) le_rfl univ).bind fun V ↦
      match V.toList with
      | [] => .leaf false
      | ℓ :: _ => verifyCellTree hr ℓ
  -- Restrict `Traw` by `ρ` so `eval (Traw.restrict ρ) X = Traw.eval (ρ.fill X)`
  -- with `depth ≤ Traw.depth`.
  let T := Traw.restrict ρ
  have hcomp : T.Computes (cheatSheetTribes r hr ∘ ρ.fill) := fun X ↦ by
    simp only [T, DecisionTree.eval_restrict, Traw, DecisionTree.eval_bind, Function.comp_apply]
    obtain ⟨hbits, hInv⟩ := runItersRestricted_spec hr ρ (csC r) le_rfl X
    set V := (runItersRestricted hr ρ (csC r) le_rfl univ).eval (ρ.fill X)
    -- Every two elements of `V` agree on all `csC r` bits, hence are equal!
    have hsubsing : ∀ ℓ₁ ∈ V, ∀ ℓ₂ ∈ V, ℓ₁ = ℓ₂ := fun ℓ₁ h1 ℓ₂ h2 ↦ by
      by_contra hne
      obtain ⟨j, hj⟩ := exists_bit_ne_of_ne hne
      exact hj (hbits ℓ₁ h1 ℓ₂ h2 j j.isLt)
    cases hL : V.toList with
    | nil =>
      simp only [DecisionTree.eval_leaf]
      symm
      by_contra hne
      have hcs := Bool.eq_true_of_not_eq_false hne
      have hmem := mem_toList.mpr (hInv hcs)
      rw [hL] at hmem
      simp at hmem
    | cons ℓ rest =>
      have hℓV : ℓ ∈ V := mem_toList.mp (hL.symm ▸ List.mem_cons_self)
      cases hcs : cheatSheetTribes r hr (ρ.fill X) with
      | true =>
        have heq : csAddress (tribesParam r) (ρ.fill X) = ℓ :=
          hsubsing _ (hInv hcs) ℓ hℓV
        exact (eval_verifyCellTree hr ℓ (ρ.fill X)).mpr ⟨heq, hcs⟩
      | false =>
        by_contra hne
        have ht := Bool.eq_true_of_not_eq_false hne
        have h2 := ((eval_verifyCellTree hr ℓ (ρ.fill X)).mp ht).2
        exact Bool.false_ne_true (hcs.symm.trans h2)
  have hdepth : T.depth ≤
      csC r * ((r * r + 2 * r * csC r) +
        (#ρ.free / r + 2 * (r * r) * (csB1 r + csB0 r + 1) + (csSlotWidth r + r * r))) +
      csC r * (csSlotWidth r + r * r) := by
    refine (DecisionTree.depth_restrict_le ρ Traw).trans ?_
    refine (depth_bind_le _ _ (d := csC r * (csSlotWidth r + r * r)) fun V ↦ ?_).trans ?_
    · cases V.toList with
      | nil => simp
      | cons ℓ _ => exact depth_verifyCellTree_le hr ℓ
    · exact Nat.add_le_add_right (depth_runItersRestricted_le hr ρ (csC r) le_rfl univ) _
  exact (DecisionTree.complexity_le_depth hcomp).trans hdepth

/-- **Theorem `thm:query-condensation`** (explicit non-asymptotic constants): for every `r ≥ 2`
(with `k = r²`, `t = 2^{csC r} ∈ (r³/2, r³]`, `b₀ = csB0 r`, `b₁ = csB1 r`, `c = csC r`),
`f_CS = cheatSheetTribes r hr` on `N = r³ c + t c r² b₀ = Θ(k^{2.5} log² k)` variables satisfies:
1. `r³ / 2 < 2^c ≤ D(f_CS) ≤ 2^c (b₁ + b₀ + 1) + c (r² b₀ + r²) = Θ̃(k^{1.5})`;
2. for every `C : ℕ` and restriction `ρ` with `|ρ.free| ≤ C · D(f_CS)`,
   `D(f_CS|_ρ) ≤ c * (r² + 2 r c + C * D(f_CS) / r + 2 r² (b₁ + b₀ + 1) + 2 r² (b₀ + 1))`
   `= O(k log² k) = Õ(D(f_CS)^{2/3})`. -/
theorem query_condensation {r : ℕ} (hr : 2 ≤ r) :
    (r ^ 3 / 2 < 2 ^ csC r ∧
      2 ^ csC r ≤ DecisionTree.complexity (cheatSheetTribes r hr) ∧
      DecisionTree.complexity (cheatSheetTribes r hr) ≤
        (2 ^ csC r - 1) * (csB1 r + csB0 r + 1) + csC r * (csSlotWidth r + r * r)) ∧
    ∀ (C : ℕ) (ρ : BitString.PartialAssignment
        (Fin (csNumVars ((r * r) * r) (csC r) (csSlotWidth r)))),
      #ρ.free ≤ C * DecisionTree.complexity (cheatSheetTribes r hr) →
      DecisionTree.complexity (cheatSheetTribes r hr ∘ ρ.fill) ≤
        csC r * ((r * r + 2 * r * csC r) +
          (C * DecisionTree.complexity (cheatSheetTribes r hr) / r +
            2 * (r * r) * (csB1 r + csB0 r + 1) + 2 * (csSlotWidth r + r * r))) := by
  have hhalf : r ^ 3 / 2 < 2 ^ csC r := by
    have hlt := lt_two_pow_csC_succ (r := r)
    rw [pow_succ (2 : ℕ)] at hlt
    omega
  refine ⟨⟨hhalf, complexity_cheatSheetTribes_ge hr, complexity_cheatSheetTribes_le hr⟩,
    fun C ρ hfree ↦ ?_⟩
  have h1 := complexity_cheatSheetTribes_comp_fill_le hr ρ
  have hdiv : #ρ.free / r ≤ C * DecisionTree.complexity (cheatSheetTribes r hr) / r :=
    Nat.div_le_div_right hfree
  have h2 :
      csC r * ((r * r + 2 * r * csC r) +
        (#ρ.free / r + 2 * (r * r) * (csB1 r + csB0 r + 1) + (csSlotWidth r + r * r))) +
      csC r * (csSlotWidth r + r * r) =
      csC r * ((r * r + 2 * r * csC r) +
        (#ρ.free / r + 2 * (r * r) * (csB1 r + csB0 r + 1) + 2 * (csSlotWidth r + r * r))) := by
    ring
  rw [h2] at h1
  exact h1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.add_le_add_right hdiv _) _) _))

/-- **Theorem `thm:query-condensation-intro`**: existential formulation stating that for every
scale `r ≥ 2`, there exists an `N`-variate Boolean function `f` (`N = csNumVars (r³) (csC r)
(r² · csB0 r)`) with `D(f) = Θ̃(r³)` whose restriction to any `≤ C · D(f)` free variables has
`D(f|_ρ) = Õ(r²) = Õ(D(f)^{2/3})`. -/
theorem query_condensation_intro {r : ℕ} (hr : 2 ≤ r) :
    ∃ (f : BooleanFunction (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))),
      (r ^ 3 / 2 < 2 ^ csC r ∧
        2 ^ csC r ≤ DecisionTree.complexity f ∧
        DecisionTree.complexity f ≤
          (2 ^ csC r - 1) * (csB1 r + csB0 r + 1) + csC r * (csSlotWidth r + r * r)) ∧
      ∀ (C : ℕ) (ρ : BitString.PartialAssignment
          (Fin (csNumVars ((r * r) * r) (csC r) (csSlotWidth r)))),
        #ρ.free ≤ C * DecisionTree.complexity f →
        DecisionTree.complexity (f ∘ ρ.fill) ≤
          csC r * ((r * r + 2 * r * csC r) +
            (C * DecisionTree.complexity f / r +
              2 * (r * r) * (csB1 r + csB0 r + 1) + 2 * (csSlotWidth r + r * r))) :=
  ⟨cheatSheetTribes r hr, query_condensation hr⟩

end CheatSheetRestricted

end Papers.arxiv_2602_00754
