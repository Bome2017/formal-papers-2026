module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan F. F. da Silva, Thiago A. de Queiroz,
   Rafael C. S. Schouery, "Solving Hard Instances from Knapsack and Bounded Knapsack Problems: A
   new state-of-the-art solver", arXiv:2604.05232, https://arxiv.org/abs/2604.05232. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Papers.arxiv_2604_05232.CoreDPAndBounds

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Divisibility Bounds and Multiplicity Reduction

Formalizes Sections 4.3 and 4.4 of
*Solving Hard Instances from Knapsack and Bounded Knapsack Problems: A new state-of-the-art
solver* (`arXiv:2604.05232`, `main.tex`).

## Main definitions

* `Papers.arxiv_2604_05232.BKPInstance.trivialDivBound`: tightened knapsack capacity `W̄`
  using `gcd(I_res)` (`main.tex:307-313`, Lemma 1).
* `Papers.arxiv_2604_05232.BKPInstance.decAvailInstance`, `fixLeftOneUnfixed`,
  `modifiedCapacity`, `IsModifiedFracFeasible`, `enhancedDivUpperBound`: modified BKP/FBKP
  instance and upper bound `UB_h` for the Enhanced Divisibility Bound (`main.tex:317-333`).
* `Papers.arxiv_2604_05232.BKPInstance.IsMRReducedFeasible`, `mrForward`, `mrBackward`:
  reduced instance `Ĩ = I \ {i'}` and explicit solution transformations for multiplicity
  reduction (`main.tex:353-370,960-982`).

## Main results

* `Papers.arxiv_2604_05232.BKPInstance.lemma_trivial_div`: Lemma 1 (`lm::trivial_div`,
  `main.tex:307-313`).
* `Papers.arxiv_2604_05232.BKPInstance.theorem_div_rule2`: Theorem 2 (`th::div_rule2`,
  `main.tex:317-321`).
* `Papers.arxiv_2604_05232.BKPInstance.corollary_enhanced_div_upper_bound` and
  `corollary_enhanced_div_fix`: Corollary (`main.tex:327-332`).
* `Papers.arxiv_2604_05232.BKPInstance.theorem_I2_pairwise` and
  `theorem_I2_pairwise_card_bound`: Theorem 4 (`thm:I2-pairwise`, `main.tex:335-343`) and its
  implication for the cardinality hypothesis of Theorem 2.
* `Papers.arxiv_2604_05232.BKPInstance.theorem_mr`: Theorem 5 (`th:mr`, `main.tex:353-370`).
* `Papers.arxiv_2604_05232.BKPInstance.corollary_mr_generalized`: Corollary 6
  (`cor:mr-generalized`, `main.tex:382-384,979-982`).
* `Papers.arxiv_2604_05232.BKPInstance.item_aggregation_equiv` and `post_reduction_avail_cap`:
  item aggregation (`k = 1`, `main.tex:351`) and post-reduction fixing (`main.tex:376`).
-/

public section

namespace Papers.arxiv_2604_05232

namespace BKPInstance

variable {n : ℕ}

/-! ### Section 4.3: Divisibility Bounds (`main.tex:304-348`) -/

/-- Total weight `∑_{i < b} (d_i - u_i) w_i` of item copies fixed inside the knapsack
(`main.tex:310-312`). -/
@[expose]
def fixedLeftWeight (inst : BKPInstance n) (b : Fin n) (u : Fin n → ℕ) : ℕ :=
  ∑ i ∈ leftItems b, (inst.avail i - u i) * inst.weight i

/-- Total profit `∑_{i < b} (d_i - u_i) p_i` of item copies fixed inside the knapsack
(`main.tex:328`). -/
@[expose]
def fixedLeftProfit (inst : BKPInstance n) (b : Fin n) (u : Fin n → ℕ) : ℕ :=
  ∑ i ∈ leftItems b, (inst.avail i - u i) * inst.profit i

/-- `fixedLeftWeight` never exceeds `breakWeight`. -/
theorem fixedLeftWeight_le_breakWeight (inst : BKPInstance n) (b : Fin n) (u : Fin n → ℕ) :
    inst.fixedLeftWeight b u ≤ inst.breakWeight b := by
  unfold fixedLeftWeight
  rw [inst.breakWeight_eq_sum]
  exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (Nat.sub_le _ _)

/-- Residual capacity `W̃ = W - ∑_{i < b} (d_i - u_i) w_i` (`main.tex:312`). -/
@[expose]
def residualCapacity (inst : BKPInstance n) (b : Fin n) (u : Fin n → ℕ) : ℕ :=
  inst.capacity - inst.fixedLeftWeight b u

/-- Greatest common divisor `gcd(I_res)` of weights of all items with `u_i > 0`
(`main.tex:312`). -/
@[expose]
def residualGcd (inst : BKPInstance n) (u : Fin n → ℕ) : ℕ :=
  (residualItems u).gcd inst.weight

/-- Tightened capacity `W̄ = ∑_{i < b} (d_i - u_i) w_i + ⌊W̃ / gcd(I_res)⌋ * gcd(I_res)` from
Lemma 1 (`lm::trivial_div`, `main.tex:310`). -/
@[expose]
def trivialDivBound (inst : BKPInstance n) (b : Fin n) (u : Fin n → ℕ) : ℕ :=
  inst.fixedLeftWeight b u +
    (inst.residualCapacity b u / inst.residualGcd u) * inst.residualGcd u

/-- The tightened capacity `W̄` never exceeds `W` when `fixedLeftWeight ≤ W`. -/
theorem trivialDivBound_le_capacity {inst : BKPInstance n} {b : Fin n} {u : Fin n → ℕ}
    (hfw : inst.fixedLeftWeight b u ≤ inst.capacity) :
    inst.trivialDivBound b u ≤ inst.capacity := by
  unfold trivialDivBound residualCapacity
  have hmul : (inst.capacity - inst.fixedLeftWeight b u) / inst.residualGcd u *
      inst.residualGcd u ≤ inst.capacity - inst.fixedLeftWeight b u := by
    rw [mul_comm]
    exact Nat.mul_div_le _ _
  omega

/-- Auxiliary divisibility lemma: if `x` is feasible and respects `u` (at least `d_i - u_i` copies
for `i < b` and at most `u_i` copies for `i ≥ b`), then `totalWeight x ≤ trivialDivBound b u`. -/
theorem totalWeight_le_trivialDivBound {inst : BKPInstance n} {b : Fin n} {u : Fin n → ℕ}
    {x : Fin n → ℕ} (hx : inst.IsFeasible x)
    (hL : ∀ i, i < b → inst.avail i - u i ≤ x i) (hR : ∀ i, b ≤ i → x i ≤ u i) :
    inst.totalWeight x ≤ inst.trivialDivBound b u := by
  let y : Fin n → ℕ := fun i ↦ if i < b then x i - (inst.avail i - u i) else x i
  have hdecomp : inst.totalWeight x =
      inst.fixedLeftWeight b u + ∑ i : Fin n, y i * inst.weight i := by
    rw [inst.totalWeight_eq_sum]
    unfold fixedLeftWeight
    rw [leftItems_eq_filter]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < b) (fun i ↦ inst.weight i * x i)]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < b) (fun i ↦ y i * inst.weight i)]
    have h1 : ∑ i ∈ Finset.univ.filter (· < b), inst.weight i * x i =
        (∑ i ∈ Finset.univ.filter (· < b), (inst.avail i - u i) * inst.weight i) +
        ∑ i ∈ Finset.univ.filter (· < b), y i * inst.weight i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hlt : i < b := (Finset.mem_filter.mp hi).2
      have hle : inst.avail i - u i ≤ x i := hL i hlt
      dsimp [y]
      simp only [hlt, ↓reduceIte]
      rw [← add_mul, Nat.add_sub_of_le hle, mul_comm]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i < b), inst.weight i * x i =
        ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i < b), y i * inst.weight i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hnlt : ¬ i < b := (Finset.mem_filter.mp hi).2
      dsimp [y]
      simp only [hnlt, ↓reduceIte, mul_comm]
    omega
  have hy_zero : ∀ i, u i = 0 → y i = 0 := fun i hu0 ↦ by
    dsimp [y]
    split_ifs with hlt
    · have hle : x i ≤ inst.avail i := hx.1 i
      omega
    · have hle : x i ≤ u i := hR i (not_lt.mp hlt)
      omega
  have hsum_res : ∑ i : Fin n, y i * inst.weight i =
      ∑ i ∈ residualItems u, y i * inst.weight i := by
    rw [residualItems_eq_filter]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 < u i)
      (fun i ↦ y i * inst.weight i)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 0 < u i), y i * inst.weight i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hu0 : u i = 0 := Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hi).2
      rw [hy_zero i hu0, zero_mul]
    omega
  have hdvd : inst.residualGcd u ∣ ∑ i ∈ residualItems u, y i * inst.weight i := by
    refine Finset.dvd_sum fun i hi ↦ ?_
    exact dvd_mul_of_dvd_right (Finset.gcd_dvd hi) (y i)
  have hres_le : ∑ i ∈ residualItems u, y i * inst.weight i ≤ inst.residualCapacity b u := by
    have hcap : inst.totalWeight x ≤ inst.capacity := hx.2
    unfold residualCapacity
    omega
  rcases hdvd with ⟨q, hq⟩
  have hbound : ∑ i ∈ residualItems u, y i * inst.weight i ≤
      (inst.residualCapacity b u / inst.residualGcd u) * inst.residualGcd u := by
    by_cases hg : inst.residualGcd u = 0
    · rw [hq, hg]; simp
    · have hg_pos : 0 < inst.residualGcd u := Nat.pos_of_ne_zero hg
      have hq_le : q ≤ inst.residualCapacity b u / inst.residualGcd u := by
        rw [Nat.le_div_iff_mul_le hg_pos, mul_comm, ← hq]
        exact hres_le
      rw [hq, mul_comm]
      exact Nat.mul_le_mul_right _ hq_le
  unfold trivialDivBound
  omega

/-- Lemma 1 (`lm::trivial_div`, `main.tex:307-313`): for any valid unfixed availability vector
`u`, every improved solution contains at least `d_i - u_i` copies of every left item `i ∈ I_left`
and has total weight at most `W̄ = trivialDivBound b u`. -/
theorem lemma_trivial_div {inst : BKPInstance n} {b : Fin n} {z : ℕ} {u : Fin n → ℕ}
    (hu : inst.ValidUnfixed b z u) {x : Fin n → ℕ} (hx : inst.IsImproved z x) :
    (∀ i ∈ leftItems b, inst.avail i - u i ≤ x i) ∧
      inst.totalWeight x ≤ inst.trivialDivBound b u := by
  have hLR := hu.2 x hx
  refine ⟨fun i hi ↦ hLR.1 i (mem_leftItems.mp hi), ?_⟩
  exact totalWeight_le_trivialDivBound hx.1 hLR.1 hLR.2

/-- Instance obtained from `inst` by setting the knapsack capacity to `W'`. -/
@[expose]
def withCapacity (inst : BKPInstance n) (W' : ℕ) : BKPInstance n where
  profit := inst.profit
  weight := inst.weight
  avail := inst.avail
  capacity := W'
  weight_pos := inst.weight_pos

/-- Consequence of Lemma 1 (`main.tex:312`): replacing `W` by `W̄ = trivialDivBound b u` preserves
the exact set of improved solutions. -/
theorem isImproved_withCapacity_trivialDivBound_iff {inst : BKPInstance n} {b : Fin n} {z : ℕ}
    {u : Fin n → ℕ} (hbw : inst.breakWeight b ≤ inst.capacity) (hu : inst.ValidUnfixed b z u)
    (x : Fin n → ℕ) :
    (inst.withCapacity (inst.trivialDivBound b u)).IsImproved z x ↔ inst.IsImproved z x := by
  have hW_le : inst.trivialDivBound b u ≤ inst.capacity :=
    trivialDivBound_le_capacity (le_trans (inst.fixedLeftWeight_le_breakWeight b u) hbw)
  constructor
  · intro hx
    exact ⟨⟨hx.1.1, le_trans hx.1.2 hW_le⟩, hx.2⟩
  · intro hx
    exact ⟨⟨hx.1.1, (lemma_trivial_div hu hx).2⟩, hx.2⟩

/-- Modified BKP instance obtained by decreasing the availability of item `h` by one
(`main.tex:320,328,928`). -/
@[expose]
def decAvailInstance (inst : BKPInstance n) (h : Fin n) : BKPInstance n where
  profit := inst.profit
  weight := inst.weight
  avail := fun i ↦ if i = h then inst.avail h - 1 else inst.avail i
  capacity := inst.capacity
  weight_pos := inst.weight_pos

/-- Unfixed availability vector for the modified instance in Theorem 2 (`main.tex:930-932`):
every item in `I^1_left` is fixed (`u'_i = 0`), while all other items keep `u'_i = u_i`. -/
@[expose]
def fixLeftOneUnfixed (b : Fin n) (u : Fin n → ℕ) (i : Fin n) : ℕ :=
  if i ∈ leftOneItems b u then 0 else u i

/-- The residual item set of `fixLeftOneUnfixed b u` is `I_res \ I^1_left`, independent of `h`
(`main.tex:345,932`). -/
theorem residualItems_fixLeftOneUnfixed (b : Fin n) (u : Fin n → ℕ) :
    residualItems (fixLeftOneUnfixed b u) = residualItems u \ leftOneItems b u := by
  ext i
  simp only [mem_residualItems, Finset.mem_sdiff, fixLeftOneUnfixed]
  split_ifs with h1
  · simp [h1]
  · simp [h1]

/-- Tightened knapsack capacity `W̄_h` for the modified BKP instance via Lemma 1
(`main.tex:328,933`). -/
@[expose]
def modifiedCapacity (inst : BKPInstance n) (b : Fin n) (u : Fin n → ℕ) (h : Fin n) : ℕ :=
  (inst.decAvailInstance h).trivialDivBound b (fixLeftOneUnfixed b u)

/-- Feasibility for the modified FBKP relaxation in Theorem 2 and its Corollary
(`main.tex:320,328-331,930-934`): item `h` has availability `d_h - 1`, all copies fixed under
`fixLeftOneUnfixed b u` are enforced (`d'_i - u'_i ≤ x_i ≤ d'_i` for `i < b`, `0 ≤ x_i ≤ u'_i`
for `i ≥ b`), and total weight is at most `W̄_h`. -/
@[expose]
def IsModifiedFracFeasible (inst : BKPInstance n) (b : Fin n) (u : Fin n → ℕ) (h : Fin n)
    (x : Fin n → ℝ) : Prop :=
  let inst' := inst.decAvailInstance h
  let u' := fixLeftOneUnfixed b u
  (∀ i, 0 ≤ x i ∧ x i ≤ inst'.avail i) ∧
    (∀ i, i < b → ((inst'.avail i - u' i : ℕ) : ℝ) ≤ x i) ∧
    (∀ i, b ≤ i → x i ≤ (u' i : ℝ)) ∧
    inst.fracWeight x ≤ (inst.modifiedCapacity b u h : ℝ)

/-- Updating an unfixed availability vector `u` by fixing item `h` (`u_h = 0`). -/
@[expose]
def fixItem (u : Fin n → ℕ) (h : Fin n) (i : Fin n) : ℕ :=
  if i = h then 0 else u i

/-- Theorem 2 (`th::div_rule2`, `main.tex:317-321`, proof `926-935`):
if every improved solution contains at least `|I^1_left| - 1` unfixed copies of items in
`I^1_left`, and for some `h ∈ I^1_left` every feasible solution of the modified FBKP relaxation
(decreasing `d_h` by 1, fixing `I^1_left \ {h}`, and tightening capacity to `W̄_h`) has profit
strictly less than `z + 1`, then every improved solution includes all `d_h` copies of `h`, so
setting `u_h = 0` preserves `ValidUnfixed` without loss of optimality. -/
theorem theorem_div_rule2 {inst : BKPInstance n} {b : Fin n} {z : ℕ} {u : Fin n → ℕ}
    (hu : inst.ValidUnfixed b z u) {h : Fin n} (hh : h ∈ leftOneItems b u)
    (hcard : ∀ x, inst.IsImproved z x →
      (leftOneItems b u).card - 1 ≤ ∑ i ∈ leftOneItems b u, (x i - (inst.avail i - 1)))
    (hfbkp : ∀ x : Fin n → ℝ, inst.IsModifiedFracFeasible b u h x →
      inst.fracProfit x < ((z + 1 : ℕ) : ℝ)) :
    inst.ValidUnfixed b z (fixItem u h) := by
  have hh_lt : h < b := (mem_leftOneItems.mp hh).1
  have hh_u : u h = 1 := (mem_leftOneItems.mp hh).2
  have hh_avail : 1 ≤ inst.avail h := by
    have := hu.1 h
    omega
  refine ⟨fun i ↦ ?_, fun x hx ↦ ?_⟩
  · unfold fixItem
    split_ifs
    · exact Nat.zero_le _
    · exact hu.1 i
  · have hLR := hu.2 x hx
    suffices hxh : x h = inst.avail h by
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · unfold fixItem
        split_ifs with heq
        · rw [heq, Nat.sub_zero]; exact le_of_eq hxh.symm
        · exact hLR.1 i hi
      · unfold fixItem
        split_ifs with heq
        · exfalso; rw [heq] at hi; exact not_le_of_gt hh_lt hi
        · exact hLR.2 i hi
    -- Prove by contradiction that `x h` cannot be strictly less than `inst.avail h`.
    by_contra hne
    have hxh_le : x h ≤ inst.avail h := hx.1.1 h
    have hxh_ge : inst.avail h - 1 ≤ x h := by
      have := hLR.1 h hh_lt
      omega
    have hxh_eq : x h = inst.avail h - 1 := by omega
    -- Every other item `i ∈ I^1_left \ {h}` must have `x i = inst.avail i`.
    have hother : ∀ i ∈ leftOneItems b u, i ≠ h → x i = inst.avail i := by
      intro i hi hne_ih
      have hcard_x := hcard x hx
      have hsum_split : ∑ j ∈ leftOneItems b u, (x j - (inst.avail j - 1)) =
          (x h - (inst.avail h - 1)) +
          ∑ j ∈ (leftOneItems b u).erase h, (x j - (inst.avail j - 1)) :=
        (Finset.add_sum_erase _ _ hh).symm
      have hzero_h : x h - (inst.avail h - 1) = 0 := by omega
      rw [hzero_h, zero_add] at hsum_split
      have hcard_erase : ((leftOneItems b u).erase h).card = (leftOneItems b u).card - 1 :=
        Finset.card_erase_of_mem hh
      have hterm_le : ∀ j ∈ (leftOneItems b u).erase h, x j - (inst.avail j - 1) ≤ 1 := by
        intro j hj
        have hj_mem : j ∈ leftOneItems b u := Finset.mem_of_mem_erase hj
        have hxj_le : x j ≤ inst.avail j := hx.1.1 j
        omega
      have hi_erase : i ∈ (leftOneItems b u).erase h := Finset.mem_erase.mpr ⟨hne_ih, hi⟩
      by_contra hne_i
      have hxi_le : x i ≤ inst.avail i := hx.1.1 i
      have hxi_ge : inst.avail i - 1 ≤ x i := by
        have hi_lt : i < b := (mem_leftOneItems.mp hi).1
        have hi_u : u i = 1 := (mem_leftOneItems.mp hi).2
        have := hLR.1 i hi_lt
        omega
      have hxi_term : x i - (inst.avail i - 1) = 0 := by omega
      have hsum_le : ∑ j ∈ (leftOneItems b u).erase h, (x j - (inst.avail j - 1)) ≤
          ((leftOneItems b u).erase h).card - 1 := by
        have hsplit2 := (Finset.add_sum_erase _ (fun j ↦ x j - (inst.avail j - 1)) hi_erase).symm
        rw [hxi_term, zero_add] at hsplit2
        rw [hsplit2]
        have hsum_rest : ∑ j ∈ ((leftOneItems b u).erase h).erase i,
            (x j - (inst.avail j - 1)) ≤ (((leftOneItems b u).erase h).erase i).card := by
          calc ∑ j ∈ ((leftOneItems b u).erase h).erase i, (x j - (inst.avail j - 1))
              ≤ ∑ _j ∈ ((leftOneItems b u).erase h).erase i, 1 :=
                Finset.sum_le_sum fun j hj ↦ hterm_le j (Finset.mem_of_mem_erase hj)
            _ = (((leftOneItems b u).erase h).erase i).card := by simp
        rw [Finset.card_erase_of_mem hi_erase] at hsum_rest
        exact hsum_rest
      have hcard_pos : 1 ≤ ((leftOneItems b u).erase h).card :=
        Finset.card_pos.mpr ⟨i, hi_erase⟩
      omega
    -- Show `x` is feasible for the modified instance and respects `fixLeftOneUnfixed b u`.
    let inst' := inst.decAvailInstance h
    let u' := fixLeftOneUnfixed b u
    have hx_feas' : inst'.IsFeasible x := by
      refine ⟨fun i ↦ ?_, hx.1.2⟩
      dsimp [inst', decAvailInstance]
      split_ifs with heq
      · rw [heq]; omega
      · exact hx.1.1 i
    have hx_L' : ∀ i, i < b → inst'.avail i - u' i ≤ x i := by
      intro i hi
      dsimp [inst', decAvailInstance, u', fixLeftOneUnfixed]
      by_cases h1 : i ∈ leftOneItems b u
      · simp only [h1, ↓reduceIte, Nat.sub_zero]
        split_ifs with heq
        · rw [heq]; omega
        · exact le_of_eq (hother i h1 heq).symm
      · have hne_ih : i ≠ h := fun heq ↦ h1 (heq ▸ hh)
        simp only [h1, hne_ih, ↓reduceIte]
        exact hLR.1 i hi
    have hx_R' : ∀ i, b ≤ i → x i ≤ u' i := by
      intro i hi
      dsimp [u', fixLeftOneUnfixed]
      have hnot1 : i ∉ leftOneItems b u := fun hmem ↦
        not_le_of_gt (mem_leftOneItems.mp hmem).1 hi
      simp only [hnot1, ↓reduceIte]
      exact hLR.2 i hi
    have hw_le : inst'.totalWeight x ≤ inst.modifiedCapacity b u h :=
      totalWeight_le_trivialDivBound hx_feas' hx_L' hx_R'
    -- Therefore `x` cast to `ℝ` is feasible for the modified FBKP relaxation.
    have hx_frac : inst.IsModifiedFracFeasible b u h (fun i ↦ (x i : ℝ)) := by
      refine ⟨fun i ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (hx_feas'.1 i)⟩,
        fun i hi ↦ Nat.cast_le.mpr (hx_L' i hi),
        fun i hi ↦ Nat.cast_le.mpr (hx_R' i hi), ?_⟩
      rw [inst.fracWeight_natCast]
      exact Nat.cast_le.mpr hw_le
    have hlt := hfbkp (fun i ↦ (x i : ℝ)) hx_frac
    rw [inst.fracProfit_natCast] at hlt
    have hge : ((z + 1 : ℕ) : ℝ) ≤ (inst.totalProfit x : ℝ) := Nat.cast_le.mpr hx.2
    linarith

/-- Corollary of Theorem 2 (`main.tex:327-332`): explicit upper bound
`UB_h = p̂_h + (W̄_h - ŵ_h) * e_g` for the modified BKP/FBKP instance. -/
@[expose]
noncomputable def enhancedDivUpperBound (inst : BKPInstance n) (b : Fin n) (u : Fin n → ℕ)
    (h g : Fin n) : ℝ :=
  let inst' := inst.decAvailInstance h
  let u' := fixLeftOneUnfixed b u
  (inst'.fixedLeftProfit b u' : ℝ) +
    ((inst.modifiedCapacity b u h : ℝ) - (inst'.fixedLeftWeight b u' : ℝ)) * inst.efficiency g

/-- Corollary (`main.tex:327-332`): if `g` has the highest efficiency among all items in the
modified residual set `I_res' = I_res \ I^1_left`, then `UB_h = enhancedDivUpperBound b u h g`
is a valid upper bound for every feasible solution of the modified FBKP (and hence modified
BKP). -/
theorem corollary_enhanced_div_upper_bound {inst : BKPInstance n} {b : Fin n} {u : Fin n → ℕ}
    {h g : Fin n}
    (hg : ∀ i ∈ residualItems (fixLeftOneUnfixed b u), inst.efficiency i ≤ inst.efficiency g)
    {x : Fin n → ℝ} (hx : inst.IsModifiedFracFeasible b u h x) :
    inst.fracProfit x ≤ inst.enhancedDivUpperBound b u h g := by
  let inst' := inst.decAvailInstance h
  let u' := fixLeftOneUnfixed b u
  let y : Fin n → ℝ := fun i ↦
    if i < b then x i - ((inst'.avail i - u' i : ℕ) : ℝ) else x i
  have hy_nonneg : ∀ i, 0 ≤ y i := fun i ↦ by
    dsimp [y]
    split_ifs with hi
    · exact sub_nonneg.mpr (hx.2.1 i hi)
    · exact (hx.1 i).1
  have hy_zero : ∀ i, u' i = 0 → y i = 0 := fun i hu0 ↦ by
    dsimp [y]
    split_ifs with hi
    · have hlo : ((inst'.avail i - u' i : ℕ) : ℝ) ≤ x i := hx.2.1 i hi
      rw [hu0, Nat.sub_zero] at hlo
      have hhi : x i ≤ (inst'.avail i : ℝ) := (hx.1 i).2
      simp only [hu0, Nat.sub_zero]
      linarith
    · have hhi : x i ≤ (u' i : ℝ) := hx.2.2.1 i (not_lt.mp hi)
      rw [hu0, Nat.cast_zero] at hhi
      have hlo : 0 ≤ x i := (hx.1 i).1
      linarith
  have hprof : inst.fracProfit x =
      (inst'.fixedLeftProfit b u' : ℝ) + ∑ i ∈ residualItems u', (inst.profit i : ℝ) * y i := by
    have hfull : inst.fracProfit x =
        (inst'.fixedLeftProfit b u' : ℝ) + ∑ i : Fin n, (inst.profit i : ℝ) * y i := by
      rw [inst.fracProfit_eq_sum]
      unfold fixedLeftProfit
      rw [leftItems_eq_filter]
      push_cast
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < b)
        (fun i ↦ (inst.profit i : ℝ) * x i)]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < b)
        (fun i ↦ (inst.profit i : ℝ) * y i)]
      have h1 : ∑ i ∈ Finset.univ.filter (· < b), (inst.profit i : ℝ) * x i =
          (∑ i ∈ Finset.univ.filter (· < b),
            ((inst'.avail i - u' i : ℕ) : ℝ) * (inst'.profit i : ℝ)) +
          ∑ i ∈ Finset.univ.filter (· < b), (inst.profit i : ℝ) * y i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hlt : i < b := (Finset.mem_filter.mp hi).2
        dsimp [y, inst', decAvailInstance]
        simp only [hlt, ↓reduceIte]
        ring
      have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i < b), (inst.profit i : ℝ) * x i =
          ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i < b), (inst.profit i : ℝ) * y i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hnlt : ¬ i < b := (Finset.mem_filter.mp hi).2
        dsimp [y]
        simp only [hnlt, ↓reduceIte]
      linarith
    have hres : ∑ i : Fin n, (inst.profit i : ℝ) * y i =
        ∑ i ∈ residualItems u', (inst.profit i : ℝ) * y i := by
      rw [residualItems_eq_filter]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 < u' i)
        (fun i ↦ (inst.profit i : ℝ) * y i)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 0 < u' i), (inst.profit i : ℝ) * y i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hu0 : u' i = 0 := Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hi).2
        rw [hy_zero i hu0, mul_zero]
      linarith
    rw [hfull, hres]
  have hwt : inst.fracWeight x =
      (inst'.fixedLeftWeight b u' : ℝ) + ∑ i ∈ residualItems u', (inst.weight i : ℝ) * y i := by
    have hfull : inst.fracWeight x =
        (inst'.fixedLeftWeight b u' : ℝ) + ∑ i : Fin n, (inst.weight i : ℝ) * y i := by
      rw [inst.fracWeight_eq_sum]
      unfold fixedLeftWeight
      rw [leftItems_eq_filter]
      push_cast
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < b)
        (fun i ↦ (inst.weight i : ℝ) * x i)]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < b)
        (fun i ↦ (inst.weight i : ℝ) * y i)]
      have h1 : ∑ i ∈ Finset.univ.filter (· < b), (inst.weight i : ℝ) * x i =
          (∑ i ∈ Finset.univ.filter (· < b),
            ((inst'.avail i - u' i : ℕ) : ℝ) * (inst'.weight i : ℝ)) +
          ∑ i ∈ Finset.univ.filter (· < b), (inst.weight i : ℝ) * y i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hlt : i < b := (Finset.mem_filter.mp hi).2
        dsimp [y, inst', decAvailInstance]
        simp only [hlt, ↓reduceIte]
        ring
      have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i < b), (inst.weight i : ℝ) * x i =
          ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i < b), (inst.weight i : ℝ) * y i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hnlt : ¬ i < b := (Finset.mem_filter.mp hi).2
        dsimp [y]
        simp only [hnlt, ↓reduceIte]
      linarith
    have hres : ∑ i : Fin n, (inst.weight i : ℝ) * y i =
        ∑ i ∈ residualItems u', (inst.weight i : ℝ) * y i := by
      rw [residualItems_eq_filter]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 < u' i)
        (fun i ↦ (inst.weight i : ℝ) * y i)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 0 < u' i), (inst.weight i : ℝ) * y i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hu0 : u' i = 0 := Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hi).2
        rw [hy_zero i hu0, mul_zero]
      linarith
    rw [hfull, hres]
  have hsum_bound : ∑ i ∈ residualItems u', (inst.profit i : ℝ) * y i ≤
      (∑ i ∈ residualItems u', (inst.weight i : ℝ) * y i) * inst.efficiency g := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have he : inst.efficiency i ≤ inst.efficiency g := hg i hi
    have hmul : (inst.profit i : ℝ) ≤ (inst.weight i : ℝ) * inst.efficiency g := by
      rw [← inst.weight_mul_efficiency i]
      exact mul_le_mul_of_nonneg_left he (le_of_lt (inst.weight_pos_real i))
    have hy0 : 0 ≤ y i := hy_nonneg i
    nlinarith
  have hw_rem : ∑ i ∈ residualItems u', (inst.weight i : ℝ) * y i ≤
      (inst.modifiedCapacity b u h : ℝ) - (inst'.fixedLeftWeight b u' : ℝ) := by
    have hcap := hx.2.2.2
    linarith
  have heg_nonneg : 0 ≤ inst.efficiency g := inst.efficiency_nonneg g
  unfold enhancedDivUpperBound
  dsimp only
  nlinarith

/-- Consequence of Theorem 2 and its Corollary (`main.tex:333`): whenever `UB_h < z + 1`, we can
set `u_h = 0` without loss of optimality. -/
theorem corollary_enhanced_div_fix {inst : BKPInstance n} {b : Fin n} {z : ℕ} {u : Fin n → ℕ}
    (hu : inst.ValidUnfixed b z u) {h g : Fin n} (hh : h ∈ leftOneItems b u)
    (hcard : ∀ x, inst.IsImproved z x →
      (leftOneItems b u).card - 1 ≤ ∑ i ∈ leftOneItems b u, (x i - (inst.avail i - 1)))
    (hg : ∀ i ∈ residualItems (fixLeftOneUnfixed b u), inst.efficiency i ≤ inst.efficiency g)
    (hub : inst.enhancedDivUpperBound b u h g < ((z + 1 : ℕ) : ℝ)) :
    inst.ValidUnfixed b z (fixItem u h) :=
  theorem_div_rule2 hu hh hcard fun _ hx ↦
    lt_of_le_of_lt (corollary_enhanced_div_upper_bound hg hx) hub

/-- Theorem 4 (`thm:I2-pairwise`, `main.tex:335-343`, proof `937-958`):
if every item `i ∈ I^1_left` satisfies `WB(i, 1) ≥ z + 1` and `WB(i, 2) < z + 1`, then no two
distinct items `i, i' ∈ I^1_left` can be removed simultaneously while keeping the weak upper
bound `U - δ(i) - δ(i')` at least `z + 1`. -/
theorem theorem_I2_pairwise {inst : BKPInstance n} {b : Fin n} {z : ℕ} {u : Fin n → ℕ}
    (hwb : ∀ i ∈ leftOneItems b u,
      ((z + 1 : ℕ) : ℝ) ≤ inst.weakUpperBound b i 1 ∧
      inst.weakUpperBound b i 2 < ((z + 1 : ℕ) : ℝ))
    {i i' : Fin n} (hi : i ∈ leftOneItems b u) (hi' : i' ∈ leftOneItems b u) :
    inst.lpOptValue b - inst.singleCopyLoss b i - inst.singleCopyLoss b i' < ((z + 1 : ℕ) : ℝ) := by
  have h2i : inst.lpOptValue b - 2 * inst.singleCopyLoss b i < ((z + 1 : ℕ) : ℝ) := by
    have := (hwb i hi).2
    rwa [inst.weakUpperBound_eq_lpOptValue_sub] at this
  have h2i' : inst.lpOptValue b - 2 * inst.singleCopyLoss b i' < ((z + 1 : ℕ) : ℝ) := by
    have := (hwb i' hi').2
    rwa [inst.weakUpperBound_eq_lpOptValue_sub] at this
  rcases le_total (inst.singleCopyLoss b i) (inst.singleCopyLoss b i') with hle | hle
  · linarith
  · linarith

/-- Bridge from Theorem 4 (`thm:I2-pairwise`) to Theorem 2 (`th::div_rule2`, `main.tex:333,348`):
on a sorted instance where every `i ∈ I^1_left` satisfies `WB(i, 1) ≥ z + 1` and
`WB(i, 2) < z + 1`, every improved solution removes at most one item from `I^1_left`, and hence
contains at least `|I^1_left| - 1` unfixed copies of items in `I^1_left`. -/
theorem theorem_I2_pairwise_card_bound {inst : BKPInstance n}
    (hsort : inst.IsSortedByEfficiency) {b : Fin n} {z : ℕ} {u : Fin n → ℕ}
    (hu : inst.ValidUnfixed b z u)
    (hwb : ∀ i ∈ leftOneItems b u,
      ((z + 1 : ℕ) : ℝ) ≤ inst.weakUpperBound b i 1 ∧
      inst.weakUpperBound b i 2 < ((z + 1 : ℕ) : ℝ))
    {x : Fin n → ℕ} (hx : inst.IsImproved z x) :
    (leftOneItems b u).card - 1 ≤ ∑ i ∈ leftOneItems b u, (x i - (inst.avail i - 1)) := by
  have hLR := hu.2 x hx
  -- First show that at most one item `i ∈ I^1_left` can have `x i < inst.avail i`.
  have hatmost1 : ∀ i ∈ leftOneItems b u, ∀ i' ∈ leftOneItems b u,
      x i < inst.avail i → x i' < inst.avail i' → i = i' := by
    intro i hi i' hi' hxi hxi'
    by_contra hne
    have hrem : (1 : ℝ) ≤ (inst.avail i : ℝ) - (x i : ℝ) := by
      have : x i + 1 ≤ inst.avail i := hxi
      have : (x i : ℝ) + 1 ≤ (inst.avail i : ℝ) := by exact_mod_cast this
      linarith
    have hrem' : (1 : ℝ) ≤ (inst.avail i' : ℝ) - (x i' : ℝ) := by
      have : x i' + 1 ≤ inst.avail i' := hxi'
      have : (x i' : ℝ) + 1 ≤ (inst.avail i' : ℝ) := by exact_mod_cast this
      linarith
    have hpair := fracProfit_le_lpOptValue_sub_two_losses hsort
      (mem_leftOneItems.mp hi).1 (mem_leftOneItems.mp hi').1 hne
      hx.1.toFracFeasible hrem hrem'
    rw [inst.fracProfit_natCast] at hpair
    have hlt := theorem_I2_pairwise hwb hi hi'
    have hge : ((z + 1 : ℕ) : ℝ) ≤ (inst.totalProfit x : ℝ) := Nat.cast_le.mpr hx.2
    linarith
  -- Every item in `I^1_left` with `x i = inst.avail i` contributes `1` to the sum.
  by_cases hex : ∃ i ∈ leftOneItems b u, x i < inst.avail i
  · rcases hex with ⟨i0, hi0, hxi0⟩
    have hsplit : ∑ i ∈ leftOneItems b u, (x i - (inst.avail i - 1)) =
        (x i0 - (inst.avail i0 - 1)) +
        ∑ i ∈ (leftOneItems b u).erase i0, (x i - (inst.avail i - 1)) :=
      (Finset.add_sum_erase _ _ hi0).symm
    have hrest : ∑ i ∈ (leftOneItems b u).erase i0, (x i - (inst.avail i - 1)) =
        ((leftOneItems b u).erase i0).card := by
      calc ∑ i ∈ (leftOneItems b u).erase i0, (x i - (inst.avail i - 1))
          = ∑ _i ∈ (leftOneItems b u).erase i0, 1 := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hi_mem := Finset.mem_of_mem_erase hi
            have hne := (Finset.mem_erase.mp hi).1
            have hxi_le : x i ≤ inst.avail i := hx.1.1 i
            have hxi_ge : inst.avail i ≤ x i := by
              by_contra hlt
              exact hne (hatmost1 i hi_mem i0 hi0 (not_le.mp hlt) hxi0)
            have hui : u i = 1 := (mem_leftOneItems.mp hi_mem).2
            have hav : 1 ≤ inst.avail i := by have := hu.1 i; omega
            omega
        _ = ((leftOneItems b u).erase i0).card := by simp
    rw [Finset.card_erase_of_mem hi0] at hrest
    omega
  · push Not at hex
    have hall : ∑ i ∈ leftOneItems b u, (x i - (inst.avail i - 1)) = (leftOneItems b u).card := by
      calc ∑ i ∈ leftOneItems b u, (x i - (inst.avail i - 1))
          = ∑ _i ∈ leftOneItems b u, 1 := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hxi_le : x i ≤ inst.avail i := hx.1.1 i
            have hxi_ge : inst.avail i ≤ x i := hex i hi
            have hui : u i = 1 := (mem_leftOneItems.mp hi).2
            have hav : 1 ≤ inst.avail i := by have := hu.1 i; omega
            omega
        _ = (leftOneItems b u).card := by simp
    omega

/-! ### Section 4.4: Item Aggregation and Multiplicity Reduction (`main.tex:350-388`) -/

/-- Reduced availability `d_j^{Ĩ}` on `Ĩ = I \ {i'}` after multiplicity reduction of factor `k`
(`main.tex:361-368,981`). -/
@[expose]
def mrReducedAvail (inst : BKPInstance n) (i i' : Fin n) (k : ℕ) (j : {j : Fin n // j ≠ i'}) : ℕ :=
  if j.val = i then inst.avail i + k * inst.avail i' else inst.avail j.val

/-- Total weight of a solution `x̃` for the reduced instance `Ĩ = I \ {i'}`. -/
@[expose]
def mrReducedWeight (inst : BKPInstance n) (i' : Fin n) (x : {j : Fin n // j ≠ i'} → ℕ) : ℕ :=
  ∑ j : {j : Fin n // j ≠ i'}, inst.weight j.val * x j

/-- Total profit of a solution `x̃` for the reduced instance `Ĩ = I \ {i'}`. -/
@[expose]
def mrReducedProfit (inst : BKPInstance n) (i' : Fin n) (x : {j : Fin n // j ≠ i'} → ℕ) : ℕ :=
  ∑ j : {j : Fin n // j ≠ i'}, inst.profit j.val * x j

/-- Feasibility of a solution `x̃ : {j : Fin n // j ≠ i'} → ℕ` for the reduced instance
`Ĩ = I \ {i'}` (`main.tex:359-369`). -/
@[expose]
def IsMRReducedFeasible (inst : BKPInstance n) (i i' : Fin n) (k : ℕ)
    (x : {j : Fin n // j ≠ i'} → ℕ) : Prop :=
  (∀ j, x j ≤ inst.mrReducedAvail i i' k j) ∧ inst.mrReducedWeight i' x ≤ inst.capacity

/-- Forward map from a solution `x` of `I` to a solution `x̃` of `Ĩ = I \ {i'}`
(`main.tex:964-966`): `x̃_i = x_i + k * x_{i'}` and `x̃_j = x_j` for `j ∉ {i, i'}`. -/
@[expose]
def mrForward (i i' : Fin n) (k : ℕ) (x : Fin n → ℕ) (j : {j : Fin n // j ≠ i'}) : ℕ :=
  if j.val = i then x i + k * x i' else x j.val

/-- Backward map from a solution `x̃` of `Ĩ = I \ {i'}` to a solution `x` of `I`
(`main.tex:972-974`): `x_{i'} = max(0, ⌈(x̃_i - d_i) / k⌉)` and `x_i = x̃_i - k * x_{i'}`. -/
@[expose]
def mrBackward (inst : BKPInstance n) (i i' : Fin n) (k : ℕ)
    (x : {j : Fin n // j ≠ i'} → ℕ) (hne : i ≠ i') (j : Fin n) : ℕ :=
  let xiTilde := x ⟨i, hne⟩
  let xi' := if xiTilde ≤ inst.avail i then 0 else (xiTilde - inst.avail i + k - 1) / k
  if hj : j = i' then
    xi'
  else if j = i then
    xiTilde - k * xi'
  else
    x ⟨j, hj⟩

/-- Helper lemma splitting a sum over `Fin n` into `i'` plus `{j : Fin n // j ≠ i'}`. -/
private theorem sum_fin_eq_add_subtype_ne (i' : Fin n) (f : Fin n → ℕ) :
    ∑ j : Fin n, f j = f i' + ∑ j : {j : Fin n // j ≠ i'}, f j.val := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i')]
  congr 1
  symm
  refine Finset.sum_bij (fun j _ ↦ j.val) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩
  · intro j₁ _ j₂ _ h; exact Subtype.ext h
  · intro j hj
    exact ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

/-- Helper lemma: the forward map preserves total weight when `w_{i'} = k * w_i`. -/
private theorem mrForward_weight {inst : BKPInstance n} {i i' : Fin n} {k : ℕ}
    (hne : i ≠ i') (hw : inst.weight i' = k * inst.weight i) (x : Fin n → ℕ) :
    inst.mrReducedWeight i' (mrForward i i' k x) = inst.totalWeight x := by
  unfold mrReducedWeight
  rw [inst.totalWeight_eq_sum, sum_fin_eq_add_subtype_ne i']
  let iSub : {j : Fin n // j ≠ i'} := ⟨i, hne⟩
  rw [← Finset.add_sum_erase Finset.univ (fun j : {j : Fin n // j ≠ i'} ↦
      inst.weight j.val * mrForward i i' k x j) (Finset.mem_univ iSub)]
  rw [← Finset.add_sum_erase Finset.univ (fun j : {j : Fin n // j ≠ i'} ↦
      inst.weight j.val * x j.val) (Finset.mem_univ iSub)]
  have hrest : ∑ j ∈ Finset.univ.erase iSub, inst.weight j.val * mrForward i i' k x j =
      ∑ j ∈ Finset.univ.erase iSub, inst.weight j.val * x j.val := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hnej : j.val ≠ i := fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h)
    simp only [mrForward, hnej, ↓reduceIte]
  rw [hrest]
  simp only [mrForward, iSub, ↓reduceIte, hw]
  ring

/-- Helper lemma: the forward map preserves total profit when `p_{i'} = k * p_i`. -/
private theorem mrForward_profit {inst : BKPInstance n} {i i' : Fin n} {k : ℕ}
    (hne : i ≠ i') (hp : inst.profit i' = k * inst.profit i) (x : Fin n → ℕ) :
    inst.mrReducedProfit i' (mrForward i i' k x) = inst.totalProfit x := by
  unfold mrReducedProfit
  rw [inst.totalProfit_eq_sum, sum_fin_eq_add_subtype_ne i']
  let iSub : {j : Fin n // j ≠ i'} := ⟨i, hne⟩
  rw [← Finset.add_sum_erase Finset.univ (fun j : {j : Fin n // j ≠ i'} ↦
      inst.profit j.val * mrForward i i' k x j) (Finset.mem_univ iSub)]
  rw [← Finset.add_sum_erase Finset.univ (fun j : {j : Fin n // j ≠ i'} ↦
      inst.profit j.val * x j.val) (Finset.mem_univ iSub)]
  have hrest : ∑ j ∈ Finset.univ.erase iSub, inst.profit j.val * mrForward i i' k x j =
      ∑ j ∈ Finset.univ.erase iSub, inst.profit j.val * x j.val := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hnej : j.val ≠ i := fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h)
    simp only [mrForward, hnej, ↓reduceIte]
  rw [hrest]
  simp only [mrForward, iSub, ↓reduceIte, hp]
  ring

/-- General multiplicity reduction equivalence for any multiplier `k ≥ 1` with `d_i ≥ k - 1`:
both directions preserve feasibility, exact total weight, and exact total profit. -/
theorem multiplicity_reduction_equiv {inst : BKPInstance n} {i i' : Fin n} {k : ℕ}
    (hne : i ≠ i') (hk : 1 ≤ k)
    (hp : inst.profit i' = k * inst.profit i) (hw : inst.weight i' = k * inst.weight i)
    (hdi : k - 1 ≤ inst.avail i) :
    (∀ x : Fin n → ℕ, inst.IsFeasible x →
      inst.IsMRReducedFeasible i i' k (mrForward i i' k x) ∧
      inst.mrReducedWeight i' (mrForward i i' k x) = inst.totalWeight x ∧
      inst.mrReducedProfit i' (mrForward i i' k x) = inst.totalProfit x) ∧
    (∀ xr : {j : Fin n // j ≠ i'} → ℕ, inst.IsMRReducedFeasible i i' k xr →
      inst.IsFeasible (inst.mrBackward i i' k xr hne) ∧
      inst.totalWeight (inst.mrBackward i i' k xr hne) = inst.mrReducedWeight i' xr ∧
      inst.totalProfit (inst.mrBackward i i' k xr hne) = inst.mrReducedProfit i' xr) := by
  constructor
  · intro x hx
    have hW := mrForward_weight hne hw x
    have hP := mrForward_profit hne hp x
    refine ⟨⟨fun j ↦ ?_, by rw [hW]; exact hx.2⟩, hW, hP⟩
    unfold mrForward mrReducedAvail
    split_ifs with hji
    · have h1 : x i ≤ inst.avail i := hx.1 i
      have h2 : x i' ≤ inst.avail i' := hx.1 i'
      exact Nat.add_le_add h1 (Nat.mul_le_mul_left k h2)
    · exact hx.1 j.val
  · intro xr hxr
    let xiTilde := xr ⟨i, hne⟩
    let xi' := if xiTilde ≤ inst.avail i then 0 else (xiTilde - inst.avail i + k - 1) / k
    have hxiTilde_le : xiTilde ≤ inst.avail i + k * inst.avail i' := by
      have := hxr.1 ⟨i, hne⟩
      simpa [mrReducedAvail, xiTilde] using this
    have hxi'_le : xi' ≤ inst.avail i' := by
      dsimp [xi']
      split_ifs with hle
      · exact Nat.zero_le _
      · have hnum : xiTilde - inst.avail i + k - 1 ≤ k * inst.avail i' + (k - 1) := by omega
        have hkpos : 0 < k := by omega
        have h1 : (xiTilde - inst.avail i + k - 1) / k ≤
            (k * inst.avail i' + (k - 1)) / k := Nat.div_le_div_right hnum
        have h2 : (k * inst.avail i' + (k - 1)) / k = inst.avail i' := by
          rw [Nat.mul_add_div hkpos, Nat.div_eq_of_lt (by omega), add_zero]
        omega
    have hmul_le_xiTilde : k * xi' ≤ xiTilde := by
      dsimp [xi']
      split_ifs with hle
      · simp
      · have hkpos : 0 < k := by omega
        have hdiv : k * ((xiTilde - inst.avail i + k - 1) / k) ≤
            xiTilde - inst.avail i + k - 1 := Nat.mul_div_le _ _
        omega
    have hxi_le : xiTilde - k * xi' ≤ inst.avail i := by
      dsimp [xi']
      split_ifs with hle
      · simpa using hle
      · have hkpos : 0 < k := by omega
        have hmod : (xiTilde - inst.avail i + k - 1) % k < k := Nat.mod_lt _ hkpos
        have hdiv_eq := Nat.div_add_mod (xiTilde - inst.avail i + k - 1) k
        omega
    have hfwd_eq : mrForward i i' k (inst.mrBackward i i' k xr hne) = xr := by
      funext j
      unfold mrForward mrBackward
      by_cases hji : j.val = i
      · have hj_eq : j = ⟨i, hne⟩ := Subtype.ext hji
        rw [hj_eq]
        simp only [↓reduceIte, hne, ↓reduceDIte]
        exact Nat.sub_add_cancel hmul_le_xiTilde
      · simp only [hji, ↓reduceIte, j.property, ↓reduceDIte]
    have hW : inst.totalWeight (inst.mrBackward i i' k xr hne) = inst.mrReducedWeight i' xr := by
      rw [← mrForward_weight hne hw (inst.mrBackward i i' k xr hne), hfwd_eq]
    have hP : inst.totalProfit (inst.mrBackward i i' k xr hne) = inst.mrReducedProfit i' xr := by
      rw [← mrForward_profit hne hp (inst.mrBackward i i' k xr hne), hfwd_eq]
    refine ⟨⟨fun j ↦ ?_, by rw [hW]; exact hxr.2⟩, hW, hP⟩
    unfold mrBackward
    split_ifs with hj1 hj2
    · rw [hj1]; exact hxi'_le
    · rw [hj2]; exact hxi_le
    · have := hxr.1 ⟨j, hj1⟩
      simpa [mrReducedAvail, hj2] using this

/-- Theorem 5 (`th:mr`, `main.tex:353-370`, proof `960-977`):
if `i ≠ i'` satisfy `p_{i'} = 2 p_i`, `w_{i'} = 2 w_i`, and `d_i ≥ 1`, then removing `i'` and
increasing `d_i` by `2 d_{i'}` produces an equivalent BKP instance (every feasible solution in
either instance transforms to a feasible solution of the other with identical weight and
profit). -/
theorem theorem_mr {inst : BKPInstance n} {i i' : Fin n} (hne : i ≠ i')
    (hp : inst.profit i' = 2 * inst.profit i) (hw : inst.weight i' = 2 * inst.weight i)
    (hdi : 1 ≤ inst.avail i) :
    (∀ x : Fin n → ℕ, inst.IsFeasible x →
      inst.IsMRReducedFeasible i i' 2 (mrForward i i' 2 x) ∧
      inst.mrReducedWeight i' (mrForward i i' 2 x) = inst.totalWeight x ∧
      inst.mrReducedProfit i' (mrForward i i' 2 x) = inst.totalProfit x) ∧
    (∀ xr : {j : Fin n // j ≠ i'} → ℕ, inst.IsMRReducedFeasible i i' 2 xr →
      inst.IsFeasible (inst.mrBackward i i' 2 xr hne) ∧
      inst.totalWeight (inst.mrBackward i i' 2 xr hne) = inst.mrReducedWeight i' xr ∧
      inst.totalProfit (inst.mrBackward i i' 2 xr hne) = inst.mrReducedProfit i' xr) :=
  multiplicity_reduction_equiv hne (by decide) hp hw hdi

/-- Corollary 6 (`cor:mr-generalized`, `main.tex:382-384`, proof `979-982`):
multiplicity reduction generalizes to arbitrary integer multiplicities `k ≥ 2` whenever
`p_{i'} = k p_i`, `w_{i'} = k w_i`, and `d_i ≥ k - 1`. -/
theorem corollary_mr_generalized {inst : BKPInstance n} {i i' : Fin n} {k : ℕ}
    (hne : i ≠ i') (hk : 2 ≤ k)
    (hp : inst.profit i' = k * inst.profit i) (hw : inst.weight i' = k * inst.weight i)
    (hdi : k - 1 ≤ inst.avail i) :
    (∀ x : Fin n → ℕ, inst.IsFeasible x →
      inst.IsMRReducedFeasible i i' k (mrForward i i' k x) ∧
      inst.mrReducedWeight i' (mrForward i i' k x) = inst.totalWeight x ∧
      inst.mrReducedProfit i' (mrForward i i' k x) = inst.totalProfit x) ∧
    (∀ xr : {j : Fin n // j ≠ i'} → ℕ, inst.IsMRReducedFeasible i i' k xr →
      inst.IsFeasible (inst.mrBackward i i' k xr hne) ∧
      inst.totalWeight (inst.mrBackward i i' k xr hne) = inst.mrReducedWeight i' xr ∧
      inst.totalProfit (inst.mrBackward i i' k xr hne) = inst.mrReducedProfit i' xr) :=
  multiplicity_reduction_equiv hne (by omega) hp hw hdi

/-- Item aggregation (`main.tex:351`): identical items (`p_{i'} = p_i`, `w_{i'} = w_i`) can be
merged by summing their availabilities (`k = 1` specialization of multiplicity reduction). -/
theorem item_aggregation_equiv {inst : BKPInstance n} {i i' : Fin n} (hne : i ≠ i')
    (hp : inst.profit i' = inst.profit i) (hw : inst.weight i' = inst.weight i) :
    (∀ x : Fin n → ℕ, inst.IsFeasible x →
      inst.IsMRReducedFeasible i i' 1 (mrForward i i' 1 x) ∧
      inst.mrReducedWeight i' (mrForward i i' 1 x) = inst.totalWeight x ∧
      inst.mrReducedProfit i' (mrForward i i' 1 x) = inst.totalProfit x) ∧
    (∀ xr : {j : Fin n // j ≠ i'} → ℕ, inst.IsMRReducedFeasible i i' 1 xr →
      inst.IsFeasible (inst.mrBackward i i' 1 xr hne) ∧
      inst.totalWeight (inst.mrBackward i i' 1 xr hne) = inst.mrReducedWeight i' xr ∧
      inst.totalProfit (inst.mrBackward i i' 1 xr hne) = inst.mrReducedProfit i' xr) :=
  multiplicity_reduction_equiv hne le_rfl (by simpa using hp) (by simpa using hw) (Nat.zero_le _)

/-- Post-reduction availability cap (`main.tex:376`): every feasible solution satisfies
`x_i ≤ ⌊W / w_i⌋`, so excess copies above `⌊W / w_i⌋` can be discarded. -/
theorem post_reduction_avail_cap {inst : BKPInstance n} {x : Fin n → ℕ}
    (hx : inst.IsFeasible x) (i : Fin n) :
    x i ≤ inst.capacity / inst.weight i := by
  have hsingle : inst.weight i * x i ≤ inst.totalWeight x := by
    rw [inst.totalWeight_eq_sum]
    exact Finset.single_le_sum (f := fun j ↦ inst.weight j * x j)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hle : inst.weight i * x i ≤ inst.capacity := le_trans hsingle hx.2
  rw [Nat.le_div_iff_mul_le (inst.weight_pos i), mul_comm]
  exact hle

end BKPInstance

end Papers.arxiv_2604_05232
