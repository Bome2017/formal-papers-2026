module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pang Ern Thang, Gerard Sayson, "Some
   Generalizations of the Bridge and Torch Problem", arXiv:2608.05190 (v1),
   https://arxiv.org/abs/2608.05190v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Papers.arxiv_2608_05190.Defs

/-!
# Shared Ceiling-Division and Stride-Sum Order-Counting Machinery

Reusable order-statistics and potential-function infrastructure supporting the capacity-two
(`CapacityTwo.lean`) and capacity-three (`CapacityThree.lean`) optimality proofs for
*"Some Generalizations of the Bridge and Torch Problem"* (`arXiv:2608.05190v1`).

## Main declarations

- `Papers.arxiv_2608_05190.ceilDiv`: integer ceiling division `⌈a / b⌉`.
- `Papers.arxiv_2608_05190.strideSum`: sum of every `c`-th element of a decreasing list.
- `Papers.arxiv_2608_05190.descList`: canonical strictly decreasing sort of a `Finset ℕ`.
- `Papers.arxiv_2608_05190.normStride`: normalized stride potential
  `strideSum c (descList U) - M * ⌈U.card / c⌉`.
- `Papers.arxiv_2608_05190.normStride_sdiff_le` &
  `Papers.arxiv_2608_05190.normStride_insert_le`: exact removal and insertion inequalities for
  normalized stride potentials.

## Source correspondence

- Structural potential inequalities underlying the optimal substructure reductions in Theorem 1
  (Section 2) and Lemma 7, Proposition 8, and Theorem 4 (Section 3) of `arXiv:2608.05190v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_05190

/-- Ceiling division `⌈a / b⌉` on natural numbers (`(a + b - 1) / b`). -/
def ceilDiv (a b : ℕ) : ℕ :=
  (a + b - 1) / b

@[simp]
theorem ceilDiv_zero_left (b : ℕ) : ceilDiv 0 b = 0 := by
  simp only [ceilDiv]
  rcases b with _ | b
  · simp
  · exact Nat.div_eq_of_lt (by omega)

@[simp]
theorem ceilDiv_one_right (a : ℕ) : ceilDiv a 1 = a := by
  simp only [ceilDiv, Nat.add_sub_cancel, Nat.div_one]

theorem ceilDiv_le_iff {a b q : ℕ} (hb : 0 < b) : ceilDiv a b ≤ q ↔ a ≤ q * b := by
  rw [ceilDiv, Nat.div_le_iff_le_mul_add_pred hb, Nat.mul_comm q b]
  set p := b * q
  omega

theorem lt_ceilDiv_iff {a b q : ℕ} (hb : 0 < b) : q < ceilDiv a b ↔ q * b < a := by
  rw [← not_le, ← not_le, ceilDiv_le_iff hb]

theorem ceilDiv_pos_of_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < ceilDiv a b :=
  (lt_ceilDiv_iff hb).mpr (by simpa using ha)

theorem ceilDiv_sub_one_eq {a c : ℕ} (ha : 0 < a) (hc : 0 < c) :
    ceilDiv (a - 1 - (c - 1)) c = ceilDiv a c - 1 := by
  have hsub : a - 1 - (c - 1) = a - c := Nat.sub_sub_sub_cancel_right hc
  rw [hsub]
  apply le_antisymm
  · rw [ceilDiv_le_iff hc]
    rcases Nat.eq_zero_or_pos (ceilDiv a c) with h0 | hpos
    · have ha0 : a ≤ 0 * c := (ceilDiv_le_iff hc).mp (le_of_eq h0)
      omega
    · have ha_le : a ≤ ceilDiv a c * c := (ceilDiv_le_iff hc).mp le_rfl
      have hmul : ceilDiv a c * c = (ceilDiv a c - 1) * c + c := by
        calc
          ceilDiv a c * c = (ceilDiv a c - 1 + 1) * c := by rw [Nat.sub_add_cancel hpos]
          _ = (ceilDiv a c - 1) * c + c := Nat.succ_mul _ c
      omega
  · rw [Nat.sub_le_iff_le_add, ceilDiv_le_iff hc]
    have h1 : a - c ≤ ceilDiv (a - c) c * c := (ceilDiv_le_iff hc).mp le_rfl
    have h2 : a ≤ ceilDiv (a - c) c * c + c :=
      le_trans (Nat.le_add_of_sub_le le_rfl) (Nat.add_le_add_right h1 c)
    calc
      a ≤ ceilDiv (a - c) c * c + c := h2
      _ = (ceilDiv (a - c) c + 1) * c := (Nat.succ_mul _ c).symm

theorem ceilDiv_add_le_add_one {a k c : ℕ} (hc : 0 < c) (hk : k ≤ c) :
    ceilDiv (a + k) c ≤ ceilDiv a c + 1 := by
  rw [ceilDiv_le_iff hc]
  have ha : a ≤ ceilDiv a c * c := (ceilDiv_le_iff hc).mp le_rfl
  calc
    a + k ≤ ceilDiv a c * c + c := by omega
    _ = (ceilDiv a c + 1) * c := by ring

theorem ceilDiv_mono_left {a b c : ℕ} (hc : 0 < c) (hab : a ≤ b) :
    ceilDiv a c ≤ ceilDiv b c :=
  (ceilDiv_le_iff hc).mpr (le_trans hab ((ceilDiv_le_iff hc).mp le_rfl))

theorem mul_lt_of_lt_ceilDiv {m a c : ℕ} (hm : m < ceilDiv a c) : m * c < a := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [ceilDiv] at hm
  · exact (lt_ceilDiv_iff hc).mp hm

/-- Sum of every `c`-th element of a list starting at index `0`: `U[0] + U[c] + U[2c] + ...`. -/
def strideSum (c : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + strideSum c (xs.drop (c - 1))
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

@[simp]
theorem strideSum_nil (c : ℕ) : strideSum c [] = 0 := by
  rw [strideSum]

@[simp]
theorem strideSum_cons (c x : ℕ) (xs : List ℕ) :
    strideSum c (x :: xs) = x + strideSum c (xs.drop (c - 1)) := by
  rw [strideSum]

/-- Canonical strictly decreasing list of elements in a finite set `s : Finset ℕ`. -/
def descList (s : Finset ℕ) : List ℕ :=
  s.sort (· ≥ ·)

@[simp]
theorem mem_descList {s : Finset ℕ} {x : ℕ} : x ∈ descList s ↔ x ∈ s :=
  s.mem_sort (· ≥ ·)

@[simp]
theorem length_descList (s : Finset ℕ) : (descList s).length = s.card :=
  s.length_sort (· ≥ ·)

/-- Totalized `m * c`-th element of a list (`0` when out of bounds). -/
def listStrideNth (c : ℕ) (U : List ℕ) (m : ℕ) : ℕ :=
  if h : m * c < U.length then U[m * c] else 0

/-- Totalized `m * c`-th largest element of `s : Finset ℕ` (`0` when out of bounds). -/
def strideNth (c : ℕ) (s : Finset ℕ) (m : ℕ) : ℕ :=
  if h : m * c < (descList s).length then (descList s)[m * c] else 0

theorem strideNth_eq {c : ℕ} {s : Finset ℕ} {m : ℕ} (hm : m < ceilDiv s.card c) :
    strideNth c s m =
      (descList s)[m * c]'(by rw [length_descList]; exact mul_lt_of_lt_ceilDiv hm) := by
  have hlt : m * c < (descList s).length := by
    rw [length_descList]
    exact mul_lt_of_lt_ceilDiv hm
  unfold strideNth
  split_ifs
  rfl

theorem strideSum_eq_sum_listStrideNth {c : ℕ} (hc : 0 < c) :
    ∀ U : List ℕ,
      strideSum c U = ∑ m ∈ Finset.range (ceilDiv U.length c), listStrideNth c U m := by
  intro U
  induction hlen : U.length using Nat.strong_induction_on generalizing U with
  | _ len ih =>
    subst hlen
    rcases U with _ | ⟨x, xs⟩
    · simp
    · have hpos : 0 < ceilDiv (x :: xs).length c := ceilDiv_pos_of_pos (by simp) hc
      have hlen_lt : (xs.drop (c - 1)).length < (x :: xs).length := by
        simp only [List.length_drop, List.length_cons]
        omega
      have ih_drop := ih (xs.drop (c - 1)).length hlen_lt (xs.drop (c - 1)) rfl
      have hsub_ceil :
          ceilDiv (xs.drop (c - 1)).length c = ceilDiv (x :: xs).length c - 1 := by
        have hlen_drop : (xs.drop (c - 1)).length = (x :: xs).length - 1 - (c - 1) := by
          simp only [List.length_drop, List.length_cons]
          omega
        rw [hlen_drop]
        exact ceilDiv_sub_one_eq (by simp) hc
      rw [strideSum_cons, ih_drop]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
      rw [hk, Finset.sum_range_succ']
      have hzero : listStrideNth c (x :: xs) 0 = x := by
        simp [listStrideNth]
      rw [hzero, Nat.add_comm]
      congr 1
      have hk_eq : k = ceilDiv (xs.drop (c - 1)).length c := by omega
      rw [hk_eq]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      have hm1 : m * c < (xs.drop (c - 1)).length := mul_lt_of_lt_ceilDiv hm
      have hm2 : (m + 1) * c < (x :: xs).length := by
        have hm' : m + 1 < ceilDiv (x :: xs).length c := by omega
        exact mul_lt_of_lt_ceilDiv hm'
      simp only [listStrideNth, hm1, hm2, ↓reduceDIte, List.getElem_drop]
      have hidx : (m + 1) * c = (c - 1 + m * c) + 1 := by
        calc
          (m + 1) * c = m * c + c := Nat.succ_mul m c
          _ = (c - 1 + m * c) + 1 := by omega
      simp_rw [hidx]
      rfl

theorem strideSum_descList_eq {c : ℕ} (hc : 0 < c) (s : Finset ℕ) :
    strideSum c (descList s) = ∑ m ∈ Finset.range (ceilDiv s.card c), strideNth c s m := by
  rw [strideSum_eq_sum_listStrideNth hc, length_descList]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [strideNth, listStrideNth]

theorem descList_pairwise_gt (s : Finset ℕ) : (descList s).Pairwise (· > ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hge := (List.pairwise_iff_getElem.mp (s.pairwise_sort (· ≥ ·))) i j hi hj hij
  have hne := (List.pairwise_iff_getElem.mp (s.sort_nodup (· ≥ ·))) i j hi hj hij
  exact lt_of_le_of_ne hge hne.symm

private lemma getElem_strictAnti_of_pairwise_gt {A : List ℕ} (hA : A.Pairwise (· > ·))
    {i j : ℕ} (hi : i < A.length) (hj : j < A.length) (hij : i < j) :
    A[j] < A[i] :=
  List.pairwise_iff_getElem.mp hA i j hi hj hij

private lemma getElem_anti_of_pairwise_gt {A : List ℕ} (hA : A.Pairwise (· > ·))
    {i j : ℕ} (hi : i < A.length) (hj : j < A.length) (hij : i ≤ j) :
    A[j] ≤ A[i] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (getElem_strictAnti_of_pairwise_gt hA hi hj hlt)

private lemma filter_gt_card_le_index {s : Finset ℕ} {i : ℕ} (hi : i < (descList s).length)
    {y : ℕ} (hy : (descList s)[i] ≤ y) :
    (s.filter (fun x ↦ y < x)).card ≤ i := by
  have hmaps : ∀ x ∈ s.filter (fun x ↦ y < x), (descList s).idxOf x ∈ Finset.range i := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hx_mem : x ∈ descList s := mem_descList.mpr hx.1
    have hlt_len : (descList s).idxOf x < (descList s).length := List.idxOf_lt_length_of_mem hx_mem
    have hget : (descList s)[(descList s).idxOf x]'hlt_len = x := List.getElem_idxOf hlt_len
    rw [Finset.mem_range]
    by_contra! hle
    have hanti := getElem_anti_of_pairwise_gt (descList_pairwise_gt s) hi hlt_len hle
    omega
  have hinj : Set.InjOn (fun x ↦ (descList s).idxOf x) ↑(s.filter (fun x ↦ y < x)) := by
    intro a ha b hb hab
    have ha_mem : a ∈ descList s := mem_descList.mpr (Finset.mem_filter.mp ha).1
    have hb_mem : b ∈ descList s := mem_descList.mpr (Finset.mem_filter.mp hb).1
    have ha_lt : (descList s).idxOf a < (descList s).length := List.idxOf_lt_length_of_mem ha_mem
    have hb_lt : (descList s).idxOf b < (descList s).length := List.idxOf_lt_length_of_mem hb_mem
    calc
      a = (descList s)[(descList s).idxOf a]'ha_lt := (List.getElem_idxOf ha_lt).symm
      _ = (descList s)[(descList s).idxOf b]'hb_lt := by simp [hab]
      _ = b := List.getElem_idxOf hb_lt
  simpa using Finset.card_le_card_of_injOn (fun x ↦ (descList s).idxOf x) hmaps hinj

private lemma filter_ge_card_le_index {s : Finset ℕ} {i : ℕ} (hi : i < (descList s).length)
    {y : ℕ} (hy : (descList s)[i] ≤ y) :
    (s.filter (fun x ↦ y ≤ x)).card ≤ i + 1 := by
  have hmaps : ∀ x ∈ s.filter (fun x ↦ y ≤ x), (descList s).idxOf x ∈ Finset.range (i + 1) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hx_mem : x ∈ descList s := mem_descList.mpr hx.1
    have hlt_len : (descList s).idxOf x < (descList s).length := List.idxOf_lt_length_of_mem hx_mem
    have hget : (descList s)[(descList s).idxOf x]'hlt_len = x := List.getElem_idxOf hlt_len
    rw [Finset.mem_range]
    by_contra! hle
    have hlt_idx : i < (descList s).idxOf x := by omega
    have hanti := getElem_strictAnti_of_pairwise_gt (descList_pairwise_gt s) hi hlt_len hlt_idx
    omega
  have hinj : Set.InjOn (fun x ↦ (descList s).idxOf x) ↑(s.filter (fun x ↦ y ≤ x)) := by
    intro a ha b hb hab
    have ha_mem : a ∈ descList s := mem_descList.mpr (Finset.mem_filter.mp ha).1
    have hb_mem : b ∈ descList s := mem_descList.mpr (Finset.mem_filter.mp hb).1
    have ha_lt : (descList s).idxOf a < (descList s).length := List.idxOf_lt_length_of_mem ha_mem
    have hb_lt : (descList s).idxOf b < (descList s).length := List.idxOf_lt_length_of_mem hb_mem
    calc
      a = (descList s)[(descList s).idxOf a]'ha_lt := (List.getElem_idxOf ha_lt).symm
      _ = (descList s)[(descList s).idxOf b]'hb_lt := by simp [hab]
      _ = b := List.getElem_idxOf hb_lt
  simpa using Finset.card_le_card_of_injOn (fun x ↦ (descList s).idxOf x) hmaps hinj

/-- Core order-counting lemma: if at most `i` elements of `s` exceed `y`, then the `i`-th largest
element of `s` is at most `y`. -/
theorem descList_getElem_le_of_filter_le {s : Finset ℕ} {i : ℕ} (hi : i < (descList s).length)
    {y : ℕ} (hcnt : (s.filter (fun x ↦ y < x)).card ≤ i) :
    (descList s)[i] ≤ y := by
  by_contra! hlt
  have hA := descList_pairwise_gt s
  let f : ℕ → ℕ := fun t ↦ if ht : t < (descList s).length then (descList s)[t] else 0
  have hf_eq : ∀ (t : ℕ) (ht : t < (descList s).length), f t = (descList s)[t] := by
    intro t ht
    dsimp [f]
    split_ifs
    rfl
  have hsub : (Finset.range (i + 1)).image f ⊆ s.filter (fun x ↦ y < x) := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨t, ht, rfl⟩
    rw [Finset.mem_range] at ht
    have ht' : t < (descList s).length := by omega
    rw [hf_eq t ht', Finset.mem_filter, ← mem_descList]
    exact ⟨List.getElem_mem ht',
      lt_of_lt_of_le hlt (getElem_anti_of_pairwise_gt hA ht' hi (by omega))⟩
  have hinj : Set.InjOn f (Finset.range (i + 1)) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    have ha' : a < (descList s).length := by omega
    have hb' : b < (descList s).length := by omega
    rw [hf_eq a ha', hf_eq b hb'] at hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hlt'
    · exact absurd hab (ne_of_gt (getElem_strictAnti_of_pairwise_gt hA ha' hb' hlt'))
    · exact absurd hab (ne_of_lt (getElem_strictAnti_of_pairwise_gt hA hb' ha' hlt'))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
  omega

/-- Slack bonus when removing `D ⊆ U` (`1 ≤ D.card ≤ c`, all elements `≥ M`) from `U` of size `r`:
equals `M` when `⌈r / c⌉ = ⌈(r - k) / c⌉`, equals `1` when `c = 3`, `r % 3 = 1`, `k = 2`, and `0`
otherwise. -/
def lrSlack (c M r k : ℕ) : ℕ :=
  if ceilDiv r c = ceilDiv (r - k) c then M
  else if c = 3 ∧ r % 3 = 1 ∧ k = 2 then 1
  else 0

private lemma stride_slot_injection {c : ℕ} (hc : 0 < c) {U U' D : Finset ℕ}
    (hdisj : Disjoint U' D) (hunion : U' ∪ D = U) (hD : D.Nonempty) (hcard : D.card ≤ c) :
    let d0 := D.max' hD
    let mU := ceilDiv U.card c
    let mU' := ceilDiv U'.card c
    let val : ℕ → ℕ := fun idx ↦ match idx with
      | 0 => d0
      | m + 1 => strideNth c U' m
    ∃ slot : ℕ → ℕ,
      Set.InjOn slot (Finset.range mU) ∧
      (Finset.range mU).image slot ⊆ insert 0 ((Finset.range mU').image (· + 1)) ∧
      (∀ j ∈ Finset.range mU, strideNth c U j ≤ val (slot j)) ∧
      (∀ q : ℕ, c = 3 → U.card = 3 * q + 1 → D.card = 2 →
        strideNth c U q + 1 ≤ val (slot q)) := by
  intro d0 mU mU' val
  set jStar := ((Finset.range mU').filter (fun m ↦ d0 < strideNth c U' m)).card
  have hmem_filter : ∀ m < mU', (d0 < strideNth c U' m) ↔ m < jStar := by
    intro m hm
    have hanti : ∀ a b, a < mU' → b < mU' → a < b → strideNth c U' b < strideNth c U' a := by
      intro a b ha hb hab
      rw [strideNth_eq ha, strideNth_eq hb]
      have hmul : a * c < b * c := Nat.mul_lt_mul_of_pos_right hab hc
      exact getElem_strictAnti_of_pairwise_gt (descList_pairwise_gt U')
        (by rw [length_descList]; exact mul_lt_of_lt_ceilDiv ha)
        (by rw [length_descList]; exact mul_lt_of_lt_ceilDiv hb) hmul
    have hsub_eq :
        (Finset.range mU').filter (fun m ↦ d0 < strideNth c U' m) = Finset.range jStar := by
      ext t
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
      by_cases ht : t < mU'
      · constructor
        · intro hpt
          have hsub_r :
              Finset.range (t + 1) ⊆
                (Finset.range mU').filter (fun m ↦ d0 < strideNth c U' m) := by
            intro s hs
            rw [Finset.mem_range] at hs
            have hs' : s < mU' := by omega
            rw [Finset.mem_filter, Finset.mem_range]
            refine ⟨hs', ?_⟩
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ hs) with rfl | hst
            · exact hpt.2
            · exact lt_trans hpt.2 (hanti s t hs' ht hst)
          have hcard_r := Finset.card_le_card hsub_r
          simpa using hcard_r
        · intro hlt
          refine ⟨ht, ?_⟩
          by_contra! hle
          have hsub_r :
              (Finset.range mU').filter (fun m ↦ d0 < strideNth c U' m) ⊆ Finset.range t := by
            intro s hs
            rw [Finset.mem_filter, Finset.mem_range] at hs
            rw [Finset.mem_range]
            by_contra! hts
            rcases eq_or_lt_of_le hts with rfl | hts'
            · omega
            · have := hanti t s ht hs.1 hts'
              omega
          have hcard_r := Finset.card_le_card hsub_r
          rw [Finset.card_range] at hcard_r
          omega
      · constructor
        · intro h
          omega
        · intro h
          have hjle : jStar ≤ mU' :=
            le_trans (Finset.card_filter_le _ _) (by simp)
          omega
    have hiff :
        m ∈ (Finset.range mU').filter (fun m ↦ d0 < strideNth c U' m) ↔ m ∈ Finset.range jStar := by
      rw [hsub_eq]
    simpa [hm] using hiff
  have hjStar_le : jStar ≤ mU' := le_trans (Finset.card_filter_le _ _) (by simp)
  have hmU_le : mU ≤ mU' + 1 := by
    have hcard_u : U.card = U'.card + D.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    rw [show mU = ceilDiv U.card c from rfl, hcard_u]
    exact ceilDiv_add_le_add_one hc hcard
  let slot : ℕ → ℕ := fun j ↦ if j < jStar then j + 1 else if j = jStar then 0 else j
  refine ⟨slot, ?_, ?_, ?_, ?_⟩
  · intro a _ b _ hab
    dsimp [slot] at hab
    split_ifs at hab <;> omega
  · intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    dsimp [slot]
    split_ifs with h1 h2
    · exact Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)
    · exact Finset.mem_insert_self 0 _
    · exact Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩)
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [strideNth_eq hj]
    by_cases hj1 : j < jStar
    · have hj_mU' : j < mU' := by omega
      have hgt_d0 : d0 < strideNth c U' j := (hmem_filter j hj_mU').mpr hj1
      rw [strideNth_eq hj_mU'] at hgt_d0
      have hslot_eq : val (slot j) =
          (descList U')[j * c]'(by rw [length_descList]; exact mul_lt_of_lt_ceilDiv hj_mU') := by
        simp [slot, hj1, val, strideNth_eq hj_mU']
      rw [hslot_eq]
      apply descList_getElem_le_of_filter_le
      set y := (descList U')[j * c]'(by rw [length_descList]; exact mul_lt_of_lt_ceilDiv hj_mU')
      have hsub : U.filter (fun x ↦ y < x) ⊆ U'.filter (fun x ↦ y < x) := by
        intro x hx
        rw [Finset.mem_filter, ← hunion, Finset.mem_union] at hx
        rcases hx with ⟨hxU' | hxD, hlt⟩
        · exact Finset.mem_filter.mpr ⟨hxU', hlt⟩
        · have hxle : x ≤ d0 := Finset.le_max' D x hxD
          omega
      have hcntU' := filter_gt_card_le_index (s := U')
        (by rw [length_descList]; exact mul_lt_of_lt_ceilDiv hj_mU') (le_refl y)
      exact le_trans (Finset.card_le_card hsub) hcntU'
    · by_cases hj2 : j = jStar
      · subst hj2
        have hslot_eq : val (slot jStar) = d0 := by simp [slot, val]
        rw [hslot_eq]
        apply descList_getElem_le_of_filter_le
        have hsub : U.filter (fun x ↦ d0 < x) ⊆ U'.filter (fun x ↦ d0 < x) := by
          intro x hx
          rw [Finset.mem_filter, ← hunion, Finset.mem_union] at hx
          rcases hx with ⟨hxU' | hxD, hlt⟩
          · exact Finset.mem_filter.mpr ⟨hxU', hlt⟩
          · have hxle : x ≤ d0 := Finset.le_max' D x hxD
            omega
        have hcntU' : (U'.filter (fun x ↦ d0 < x)).card ≤ jStar * c := by
          by_cases hjmU' : jStar < mU'
          · have hnot : ¬ (d0 < strideNth c U' jStar) := by
              rw [hmem_filter jStar hjmU']
              omega
            rw [strideNth_eq hjmU'] at hnot
            exact filter_gt_card_le_index (s := U')
              (by rw [length_descList]; exact mul_lt_of_lt_ceilDiv hjmU') (by omega)
          · have hj_eq : jStar = mU' := by omega
            rw [hj_eq]
            have hleU' : U'.card ≤ mU' * c := (ceilDiv_le_iff hc).mp le_rfl
            exact le_trans (Finset.card_filter_le U' _) hleU'
        exact le_trans (Finset.card_le_card hsub) hcntU'
      · have hjgt : jStar < j := by omega
        have hj_mU' : j - 1 < mU' := by omega
        have hposj : j - 1 + 1 = j := by omega
        have hslot_eq : val (slot j) =
            (descList U')[(j - 1) * c]'(by
              rw [length_descList]
              exact mul_lt_of_lt_ceilDiv hj_mU') := by
          dsimp [slot]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hj2)]
          have hj_eq : j = (j - 1) + 1 := hposj.symm
          conv_lhs => rw [hj_eq]
          exact strideNth_eq hj_mU'
        rw [hslot_eq]
        apply descList_getElem_le_of_filter_le
        set y := (descList U')[(j - 1) * c]'(by
          rw [length_descList]
          exact mul_lt_of_lt_ceilDiv hj_mU')
        have hsub : U.filter (fun x ↦ y < x) ⊆ U'.filter (fun x ↦ y < x) ∪ D := by
          intro x hx
          rw [Finset.mem_filter, ← hunion, Finset.mem_union] at hx
          rw [Finset.mem_union, Finset.mem_filter]
          tauto
        have hcntU' := filter_gt_card_le_index (s := U')
          (by rw [length_descList]; exact mul_lt_of_lt_ceilDiv hj_mU') (le_refl y)
        set p := (j - 1) * c
        set q := j * c
        have hmul : p + c = q := by
          calc
            p + c = (j - 1 + 1) * c := (Nat.succ_mul (j - 1) c).symm
            _ = q := by rw [hposj]
        have hcard_un : (U'.filter (fun x ↦ y < x) ∪ D).card ≤
            (U'.filter (fun x ↦ y < x)).card + D.card := Finset.card_union_le _ _
        have hcard_f : (U.filter (fun x ↦ y < x)).card ≤
            (U'.filter (fun x ↦ y < x) ∪ D).card := Finset.card_le_card hsub
        omega
  · intro q rfl hUeq hD2
    have hcard_sum : U.card = U'.card + D.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hq_pos : 0 < q := by omega
    have hmU_eq : mU = q + 1 := by
      rw [show mU = ceilDiv U.card 3 from rfl, hUeq, ceilDiv]
      omega
    have hmU'_eq : mU' = q := by
      rw [show mU' = ceilDiv U'.card 3 from rfl, ceilDiv]
      omega
    have hq_lt_mU : q < mU := by omega
    rw [strideNth_eq hq_lt_mU]
    have hlast_lt : q * 3 < (descList U).length := by
      rw [length_descList]
      omega
    obtain ⟨d_min, hd_min_mem, hd_min_lt⟩ : ∃ x ∈ D, x < d0 := by
      rcases Finset.card_eq_two.mp hD2 with ⟨a, b, hab, hD_eq⟩
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · refine ⟨a, hD_eq ▸ by simp, ?_⟩
        have hb_mem : b ∈ D := hD_eq ▸ by simp
        have hle1 : b ≤ d0 := Finset.le_max' D b hb_mem
        omega
      · refine ⟨b, hD_eq ▸ by simp, ?_⟩
        have ha_mem : a ∈ D := hD_eq ▸ by simp
        have hle1 : a ≤ d0 := Finset.le_max' D a ha_mem
        omega
    have hd0_pos : 0 < d0 := by omega
    have hnot1 : ¬ (q < jStar) := by omega
    by_cases hj2 : q = jStar
    · have hslot_eq : val (slot q) = d0 := by
        dsimp [slot]
        split_ifs
        rfl
      rw [hslot_eq]
      have hcntU' : (U'.filter (fun x ↦ d0 ≤ x)).card ≤ U'.card := Finset.card_filter_le U' _
      have hsubD : D.filter (fun x ↦ d0 ≤ x) ⊆ D \ {d_min} := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨hx.1, by omega⟩
      have hcntD : (D.filter (fun x ↦ d0 ≤ x)).card ≤ 1 := by
        have h1 := Finset.card_le_card hsubD
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hd_min_mem),
          Finset.card_singleton, hD2] at h1
        exact h1
      have hsubU : U.filter (fun x ↦ d0 ≤ x) ⊆
          U'.filter (fun x ↦ d0 ≤ x) ∪ D.filter (fun x ↦ d0 ≤ x) := by
        intro x hx
        rw [Finset.mem_filter, ← hunion, Finset.mem_union] at hx
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        tauto
      have hlt_iff : ∀ x : ℕ, d0 - 1 < x ↔ d0 ≤ x := fun x ↦ by omega
      have hcntU : (U.filter (fun x ↦ d0 - 1 < x)).card ≤ q * 3 := by
        have hfilter_eq : U.filter (fun x ↦ d0 - 1 < x) = U.filter (fun x ↦ d0 ≤ x) := by
          ext x
          simp only [Finset.mem_filter, hlt_iff]
        have h1 := Finset.card_le_card hsubU
        have h2 := Finset.card_union_le (U'.filter (fun x ↦ d0 ≤ x)) (D.filter (fun x ↦ d0 ≤ x))
        rw [hfilter_eq]
        omega
      have hle_d0m1 := descList_getElem_le_of_filter_le
        (by rw [length_descList]; omega : q * 3 < (descList U).length) hcntU
      omega
    · have hqm1 : q - 1 < mU' := by omega
      have hposq : q - 1 + 1 = q := by omega
      have hslot_eq : val (slot q) =
          (descList U')[(q - 1) * 3]'(by rw [length_descList]; omega) := by
        dsimp [slot]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hj2)]
        have hq_eq : q = (q - 1) + 1 := hposq.symm
        conv_lhs => rw [hq_eq]
        exact strideNth_eq hqm1
      rw [hslot_eq]
      set y := (descList U')[(q - 1) * 3]'(by rw [length_descList]; omega)
      have hy_pos : 0 < y := by
        have hlast_U' : 3 * q - 2 < (descList U').length := by
          rw [length_descList]
          omega
        have hqm1_lt : (q - 1) * 3 < (descList U').length := by
          rw [length_descList]
          omega
        have hlt_y := getElem_strictAnti_of_pairwise_gt (descList_pairwise_gt U')
          hqm1_lt hlast_U' (by omega)
        omega
      have hcntU' : (U'.filter (fun x ↦ y ≤ x)).card ≤ (q - 1) * 3 + 1 :=
        filter_ge_card_le_index (s := U') (by rw [length_descList]; omega) (le_refl y)
      have hcntD : (D.filter (fun x ↦ y ≤ x)).card ≤ 2 := by
        have := Finset.card_filter_le D (fun x ↦ y ≤ x)
        omega
      have hsubU : U.filter (fun x ↦ y ≤ x) ⊆
          U'.filter (fun x ↦ y ≤ x) ∪ D.filter (fun x ↦ y ≤ x) := by
        intro x hx
        rw [Finset.mem_filter, ← hunion, Finset.mem_union] at hx
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        tauto
      have hlt_iff : ∀ x : ℕ, y - 1 < x ↔ y ≤ x := fun x ↦ by omega
      have hcntU : (U.filter (fun x ↦ y - 1 < x)).card ≤ q * 3 := by
        have hfilter_eq : U.filter (fun x ↦ y - 1 < x) = U.filter (fun x ↦ y ≤ x) := by
          ext x
          simp only [Finset.mem_filter, hlt_iff]
        have h1 := Finset.card_le_card hsubU
        have h2 := Finset.card_union_le (U'.filter (fun x ↦ y ≤ x)) (D.filter (fun x ↦ y ≤ x))
        rw [hfilter_eq]
        omega
      have hle_ym1 := descList_getElem_le_of_filter_le
        (by rw [length_descList]; omega : q * 3 < (descList U).length) hcntU
      omega

/-- Unified insertion/removal inequality on `strideSum`: when `Disjoint U' D`, `D.Nonempty`,
`D.card ≤ c`, `c ≥ 2`, and every element of `U' ∪ D` is at least `M`,
`strideSum c (descList (U' ∪ D)) + lrSlack c M (U'.card + D.card) D.card ≤
  D.max' hD + strideSum c (descList U')`. -/
theorem strideSum_union_slack_le {c : ℕ} (hc : 2 ≤ c) (M : ℕ) {U' D : Finset ℕ}
    (hdisj : Disjoint U' D) (hD : D.Nonempty) (hcard : D.card ≤ c)
    (hU' : ∀ x ∈ U', M ≤ x) (hD_ge : ∀ d ∈ D, M ≤ d) :
    strideSum c (descList (U' ∪ D)) + lrSlack c M (U'.card + D.card) D.card ≤
      D.max' hD + strideSum c (descList U') := by
  have hc0 : 0 < c := by omega
  set U := U' ∪ D
  have hcardU : U.card = U'.card + D.card := Finset.card_union_of_disjoint hdisj
  obtain ⟨slot, hinj, hmaps, hle_slot, hstrict_slot⟩ :=
    stride_slot_injection hc0 hdisj rfl hD hcard
  set d0 := D.max' hD
  set mU := ceilDiv U.card c
  set mU' := ceilDiv U'.card c
  let val : ℕ → ℕ := fun idx ↦ match idx with
    | 0 => d0
    | m + 1 => strideNth c U' m
  let target : Finset ℕ := insert 0 ((Finset.range mU').image (· + 1))
  have hnot : (0 : ℕ) ∉ (Finset.range mU').image (· + 1) := by simp
  have hsum_img : ∑ j ∈ Finset.range mU, val (slot j) =
      ∑ x ∈ (Finset.range mU).image slot, val x :=
    (Finset.sum_image (fun a ha b hb hab ↦ hinj ha hb hab)).symm
  have hsum_target : ∑ x ∈ target, val x = d0 + strideSum c (descList U') := by
    rw [Finset.sum_insert hnot,
      Finset.sum_image (fun a _ b _ h ↦ Nat.add_right_cancel h), strideSum_descList_eq hc0]
  rw [strideSum_descList_eq hc0]
  rw [← hcardU]
  have hsubU : U.card - D.card = U'.card := by omega
  dsimp [lrSlack]
  rw [hsubU]
  split_ifs with hceil hrem
  · have hm_eq : mU = mU' := hceil
    have hcard_target : target.card = mU + 1 := by
      rw [Finset.card_insert_of_notMem hnot,
        Finset.card_image_of_injOn (fun a _ b _ h ↦ Nat.add_right_cancel h),
        Finset.card_range, hm_eq]
    have hcard_img : ((Finset.range mU).image slot).card = mU := by
      rw [Finset.card_image_of_injOn (fun a ha b hb hab ↦ hinj ha hb hab), Finset.card_range]
    have hsdiff_pos : 0 < (target \ (Finset.range mU).image slot).card := by
      rw [Finset.card_sdiff_of_subset hmaps, hcard_target, hcard_img]
      omega
    obtain ⟨x_unused, hx_unused⟩ := Finset.card_pos.mp hsdiff_pos
    have hge_M : M ≤ val x_unused := by
      have hx_target : x_unused ∈ target := (Finset.mem_sdiff.mp hx_unused).1
      rcases Finset.mem_insert.mp hx_target with rfl | hx_im
      · exact hD_ge d0 (Finset.max'_mem D hD)
      · rw [Finset.mem_image] at hx_im
        rcases hx_im with ⟨m, hm, rfl⟩
        rw [Finset.mem_range] at hm
        rw [show val (m + 1) = strideNth c U' m from rfl, strideNth_eq hm]
        exact hU' _ (mem_descList.mp (List.getElem_mem _))
    have hsum_le : ∑ j ∈ Finset.range mU, strideNth c U j ≤ ∑ j ∈ Finset.range mU, val (slot j) :=
      Finset.sum_le_sum fun j hj ↦ hle_slot j hj
    have hsdiff_sum := Finset.sum_sdiff hmaps (f := val)
    have hunused_le : val x_unused ≤ ∑ x ∈ target \ (Finset.range mU).image slot, val x :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx_unused
    change (∑ j ∈ Finset.range mU, strideNth c U j) + M ≤ d0 + strideSum c (descList U')
    calc
      (∑ j ∈ Finset.range mU, strideNth c U j) + M
          ≤ (∑ j ∈ Finset.range mU, val (slot j)) + val x_unused := Nat.add_le_add hsum_le hge_M
      _ ≤ (∑ x ∈ (Finset.range mU).image slot, val x) +
            ∑ x ∈ target \ (Finset.range mU).image slot, val x := by
          rw [hsum_img]
          exact Nat.add_le_add_left hunused_le _
      _ = ∑ x ∈ target, val x := by
          rw [Nat.add_comm]
          exact hsdiff_sum
      _ = d0 + strideSum c (descList U') := hsum_target
  · rcases hrem with ⟨rfl, hmod, hD2⟩
    set q := U.card / 3
    have hU_eq : U.card = 3 * q + 1 := by omega
    have hmU_eq : mU = q + 1 := by
      rw [show mU = ceilDiv U.card 3 from rfl, hU_eq, ceilDiv]
      omega
    have hq_mem : q ∈ Finset.range mU := Finset.mem_range.mpr (by omega)
    have hsum_le :
        (∑ j ∈ Finset.range mU, (strideNth 3 U j + if j = q then 1 else 0)) ≤
          ∑ j ∈ Finset.range mU, val (slot j) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      by_cases hjq : j = q
      · subst hjq
        simpa using hstrict_slot q rfl hU_eq hD2
      · simpa [hjq] using hle_slot j hj
    have hsum_split :
        (∑ j ∈ Finset.range mU, (strideNth 3 U j + if j = q then 1 else 0)) =
          (∑ j ∈ Finset.range mU, strideNth 3 U j) + 1 := by
      rw [Finset.sum_add_distrib]
      congr 1
      simp [hq_mem]
    have hsub_le : ∑ x ∈ (Finset.range mU).image slot, val x ≤ ∑ x ∈ target, val x :=
      Finset.sum_le_sum_of_subset hmaps
    change (∑ j ∈ Finset.range mU, strideNth 3 U j) + 1 ≤ d0 + strideSum 3 (descList U')
    calc
      (∑ j ∈ Finset.range mU, strideNth 3 U j) + 1
          = ∑ j ∈ Finset.range mU, (strideNth 3 U j + if j = q then 1 else 0) := hsum_split.symm
      _ ≤ ∑ j ∈ Finset.range mU, val (slot j) := hsum_le
      _ = ∑ x ∈ (Finset.range mU).image slot, val x := hsum_img
      _ ≤ ∑ x ∈ target, val x := hsub_le
      _ = d0 + strideSum 3 (descList U') := hsum_target
  · have hsum_le : ∑ j ∈ Finset.range mU, strideNth c U j ≤ ∑ j ∈ Finset.range mU, val (slot j) :=
      Finset.sum_le_sum fun j hj ↦ hle_slot j hj
    have hsub_le : ∑ x ∈ (Finset.range mU).image slot, val x ≤ ∑ x ∈ target, val x :=
      Finset.sum_le_sum_of_subset hmaps
    change (∑ j ∈ Finset.range mU, strideNth c U j) + 0 ≤ d0 + strideSum c (descList U')
    calc
      (∑ j ∈ Finset.range mU, strideNth c U j) + 0
          = ∑ j ∈ Finset.range mU, strideNth c U j := by simp
      _ ≤ ∑ j ∈ Finset.range mU, val (slot j) := hsum_le
      _ = ∑ x ∈ (Finset.range mU).image slot, val x := hsum_img
      _ ≤ ∑ x ∈ target, val x := hsub_le
      _ = d0 + strideSum c (descList U') := hsum_target

/-- Normalized stride potential `normStride c M U = strideSum c (descList U) - M * ⌈U.card / c⌉`
(in `ℤ`, avoiding natural-number subtraction truncation). -/
def normStride (c M : ℕ) (U : Finset ℕ) : ℤ :=
  (strideSum c (descList U) : ℤ) - (M : ℤ) * (ceilDiv U.card c : ℤ)

/-- Removal bound on `normStride`: removing `D ⊆ U` (`1 ≤ D.card ≤ c`, all elements `≥ M`) gives
`normStride c M U + M + extra ≤ D.max' hD + normStride c M (U \ D)` where
`extra = if c = 3 ∧ U.card % 3 = 1 ∧ D.card = 2 then 1 else 0`. -/
theorem normStride_sdiff_le {c : ℕ} (hc : 2 ≤ c) (M : ℕ) {U D : Finset ℕ}
    (hsub : D ⊆ U) (hD : D.Nonempty) (hcard : D.card ≤ c) (hU : ∀ x ∈ U, M ≤ x) :
    normStride c M U + (M : ℤ) + (if c = 3 ∧ U.card % 3 = 1 ∧ D.card = 2 then 1 else 0) ≤
      (D.max' hD : ℤ) + normStride c M (U \ D) := by
  have hc0 : 0 < c := by omega
  have hdisj : Disjoint (U \ D) D := disjoint_sdiff_self_left
  have hunion : (U \ D) ∪ D = U := Finset.sdiff_union_of_subset hsub
  have hcard_eq : (U \ D).card + D.card = U.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsub_card : U.card - D.card = (U \ D).card := by omega
  have hraw := strideSum_union_slack_le hc M hdisj hD hcard
    (fun x hx ↦ hU x (Finset.sdiff_subset hx)) (fun d hd ↦ hU d (hsub hd))
  rw [hunion, hcard_eq] at hraw
  have hceil_lo : ceilDiv (U \ D).card c ≤ ceilDiv U.card c :=
    ceilDiv_mono_left hc0 (by omega)
  have hceil_hi : ceilDiv U.card c ≤ ceilDiv (U \ D).card c + 1 := by
    have h := ceilDiv_add_le_add_one hc0 (a := (U \ D).card) (k := D.card) hcard
    rwa [hcard_eq] at h
  dsimp [normStride]
  by_cases hceil : ceilDiv U.card c = ceilDiv (U \ D).card c
  · have hslack : lrSlack c M U.card D.card = M := by
      simp [lrSlack, hsub_card, hceil]
    have hnot_extra : ¬ (c = 3 ∧ U.card % 3 = 1 ∧ D.card = 2) := by
      rintro ⟨rfl, hmod, hD2⟩
      have hDle : 2 ≤ U.card := hD2 ▸ Finset.card_le_card hsub
      set q := U.card / 3
      have h1 : ceilDiv U.card 3 = q + 1 := by
        rw [ceilDiv]
        omega
      have h2 : ceilDiv (U \ D).card 3 = q := by
        rw [ceilDiv]
        omega
      omega
    rw [hslack] at hraw
    simp only [hnot_extra, ↓reduceIte]
    have hce : (ceilDiv U.card c : ℤ) = (ceilDiv (U \ D).card c : ℤ) := by omega
    rw [hce]
    omega
  · have hce : (ceilDiv U.card c : ℤ) = (ceilDiv (U \ D).card c : ℤ) + 1 := by omega
    have hslack : lrSlack c M U.card D.card =
        if c = 3 ∧ U.card % 3 = 1 ∧ D.card = 2 then 1 else 0 := by
      simp [lrSlack, hsub_card, hceil]
    rw [hslack] at hraw
    rw [hce]
    set sU : ℤ := (strideSum c (descList U) : ℤ)
    set sV : ℤ := (strideSum c (descList (U \ D)) : ℤ)
    set qV : ℤ := (ceilDiv (U \ D).card c : ℤ)
    set d0 : ℤ := (D.max' hD : ℤ)
    set ex : ℤ := if c = 3 ∧ U.card % 3 = 1 ∧ D.card = 2 then 1 else 0
    have hrawZ : sU + ex ≤ d0 + sV := by
      split_ifs at hraw ⊢ <;> omega
    calc
      sU - (M : ℤ) * (qV + 1) + (M : ℤ) + ex
          = (sU + ex) - (M : ℤ) * qV := by ring
      _ ≤ (d0 + sV) - (M : ℤ) * qV := by linarith
      _ = d0 + (sV - (M : ℤ) * qV) := by ring

/-- Symmetric insertion bound on `normStride`: inserting `D` (`Disjoint U D`, `1 ≤ D.card ≤ c`,
all elements `≥ M`) gives `normStride c M (U ∪ D) + M ≤ D.max' hD + normStride c M U`. -/
theorem normStride_insert_le {c : ℕ} (hc : 2 ≤ c) (M : ℕ) {U D : Finset ℕ}
    (hdisj : Disjoint U D) (hD : D.Nonempty) (hcard : D.card ≤ c)
    (hU : ∀ x ∈ U, M ≤ x) (hD_ge : ∀ d ∈ D, M ≤ d) :
    normStride c M (U ∪ D) + (M : ℤ) ≤ (D.max' hD : ℤ) + normStride c M U := by
  have hsub : D ⊆ U ∪ D := Finset.subset_union_right
  have hsdiff : (U ∪ D) \ D = U := Finset.union_sdiff_cancel_right hdisj
  have hunion_ge : ∀ x ∈ U ∪ D, M ≤ x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxU | hxD
    · exact hU x hxU
    · exact hD_ge x hxD
  have h := normStride_sdiff_le hc M hsub hD hcard hunion_ge
  rw [hsdiff] at h
  have hex : (0 : ℤ) ≤ (if c = 3 ∧ (U ∪ D).card % 3 = 1 ∧ D.card = 2 then 1 else 0) := by
    split_ifs <;> omega
  omega

/-- Monotonicity of `normStride c M` under set inclusion when all elements of the larger set are
at least `M`: if `1 ≤ c`, `U ⊆ V`, and `∀ x ∈ V, M ≤ x`, then
`normStride c M U ≤ normStride c M V`. -/
theorem normStride_subset_le {c : ℕ} (hc : 1 ≤ c) (M : ℕ) {U V : Finset ℕ}
    (hsub : U ⊆ V) (hV : ∀ x ∈ V, M ≤ x) :
    normStride c M U ≤ normStride c M V := by
  have hc0 : 0 < c := by omega
  set mU := ceilDiv U.card c
  set mV := ceilDiv V.card c
  have hmUV : mU ≤ mV := ceilDiv_mono_left hc0 (Finset.card_le_card hsub)
  have hterm : ∑ m ∈ Finset.range mV, (if m < mU then strideNth c U m else M) ≤
      ∑ m ∈ Finset.range mV, strideNth c V m := by
    refine Finset.sum_le_sum fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    by_cases hmu : m < mU
    · simp only [hmu, ↓reduceIte]
      rw [strideNth_eq hmu, strideNth_eq hm]
      have hiU : m * c < (descList U).length := by
        rw [length_descList]
        exact mul_lt_of_lt_ceilDiv hmu
      have hiV : m * c < (descList V).length := by
        rw [length_descList]
        exact mul_lt_of_lt_ceilDiv hm
      apply descList_getElem_le_of_filter_le hiU
      set y := (descList V)[m * c]'hiV
      have hcntV := filter_gt_card_le_index hiV (le_refl y)
      have hsubF : U.filter (fun x ↦ y < x) ⊆ V.filter (fun x ↦ y < x) :=
        Finset.filter_subset_filter _ hsub
      exact le_trans (Finset.card_le_card hsubF) hcntV
    · simp only [hmu, ↓reduceIte]
      rw [strideNth_eq hm]
      have hiV : m * c < (descList V).length := by
        rw [length_descList]
        exact mul_lt_of_lt_ceilDiv hm
      exact hV _ (mem_descList.mp (List.getElem_mem hiV))
  have hsplit : ∑ m ∈ Finset.range mV, (if m < mU then strideNth c U m else M) =
      strideSum c (descList U) + (mV - mU) * M := by
    rw [Finset.sum_ite]
    have hf1 : (Finset.range mV).filter (fun m ↦ m < mU) = Finset.range mU := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    have hf2 : (Finset.range mV).filter (fun m ↦ ¬ m < mU) = Finset.Ico mU mV := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hf1, hf2, strideSum_descList_eq hc0, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  have hsumV : strideSum c (descList V) = ∑ m ∈ Finset.range mV, strideNth c V m :=
    strideSum_descList_eq hc0 V
  dsimp [normStride]
  zify [hmUV] at hterm hsplit hsumV ⊢
  nlinarith

/-- Set of slow crossing times `{i.val + 1 | i ∈ u.left ∧ K ≤ i.val}` on the left bank. -/
def slowSet (K : ℕ) {n : ℕ} (u : BridgeState n) : Finset ℕ :=
  (u.left.filter (fun i : Fin n ↦ K ≤ i.val)).image crossingTime

/-- Set of slow crossing times `{i.val + 1 | i ∈ A ∧ K ≤ i.val}` in a crossing subset `A`. -/
def stepSlowSet (K : ℕ) {n : ℕ} (A : Finset (Fin n)) : Finset ℕ :=
  (A.filter (fun i : Fin n ↦ K ≤ i.val)).image crossingTime

theorem slowSet_ge {K n : ℕ} {u : BridgeState n} {x : ℕ} (hx : x ∈ slowSet K u) :
    K + 1 ≤ x := by
  rw [slowSet, Finset.mem_image] at hx
  rcases hx with ⟨i, hi, rfl⟩
  rw [Finset.mem_filter] at hi
  simp only [crossingTime_def]
  omega

theorem stepSlowSet_ge {K n : ℕ} {A : Finset (Fin n)} {x : ℕ} (hx : x ∈ stepSlowSet K A) :
    K + 1 ≤ x := by
  rw [stepSlowSet, Finset.mem_image] at hx
  rcases hx with ⟨i, hi, rfl⟩
  rw [Finset.mem_filter] at hi
  simp only [crossingTime_def]
  omega

theorem stepSlowSet_sdiff {K n : ℕ} {L A : Finset (Fin n)} (hsub : A ⊆ L) :
    stepSlowSet K A ⊆ slowSet K (⟨L, .left⟩ : BridgeState n) ∧
    slowSet K (⟨L \ A, .right⟩ : BridgeState n) =
      slowSet K (⟨L, .left⟩ : BridgeState n) \ stepSlowSet K A := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [stepSlowSet, Finset.mem_image] at hx
    rcases hx with ⟨i, hi, rfl⟩
    rw [Finset.mem_filter] at hi
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hsub hi.1, hi.2⟩, rfl⟩
  · ext x
    simp only [slowSet, stepSlowSet, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨i, ⟨⟨hiL, hiA⟩, hiK⟩, rfl⟩
      refine ⟨⟨i, ⟨hiL, hiK⟩, rfl⟩, ?_⟩
      rintro ⟨j, ⟨hjA, _⟩, hj_eq⟩
      have hij : j = i := strictMono_crossingTime.injective hj_eq
      exact hiA (hij ▸ hjA)
    · rintro ⟨⟨i, ⟨hiL, hiK⟩, rfl⟩, hnot⟩
      refine ⟨i, ⟨⟨hiL, fun hiA ↦ hnot ⟨i, ⟨hiA, hiK⟩, rfl⟩⟩, hiK⟩, rfl⟩

theorem stepSlowSet_union {K n : ℕ} {L A : Finset (Fin n)} (hsub : A ⊆ Lᶜ) :
    Disjoint (slowSet K (⟨L, .right⟩ : BridgeState n)) (stepSlowSet K A) ∧
    slowSet K (⟨L ∪ A, .left⟩ : BridgeState n) =
      slowSet K (⟨L, .right⟩ : BridgeState n) ∪ stepSlowSet K A := by
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    rintro x hxL hxA
    rw [slowSet, Finset.mem_image] at hxL
    rw [stepSlowSet, Finset.mem_image] at hxA
    rcases hxL with ⟨i, hi, rfl⟩
    rcases hxA with ⟨j, hj, hj_eq⟩
    have hij : j = i := strictMono_crossingTime.injective hj_eq
    have hiL : i ∈ L := (Finset.mem_filter.mp hi).1
    have hjc : j ∈ Lᶜ := hsub (Finset.mem_filter.mp hj).1
    exact Finset.mem_compl.mp hjc (hij ▸ hiL)
  · ext x
    simp only [slowSet, stepSlowSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨i, ⟨hiL | hiA, hiK⟩, rfl⟩
      · exact Or.inl ⟨i, ⟨hiL, hiK⟩, rfl⟩
      · exact Or.inr ⟨i, ⟨hiA, hiK⟩, rfl⟩
    · rintro (⟨i, ⟨hiL, hiK⟩, rfl⟩ | ⟨i, ⟨hiA, hiK⟩, rfl⟩)
      · exact ⟨i, ⟨Or.inl hiL, hiK⟩, rfl⟩
      · exact ⟨i, ⟨Or.inr hiA, hiK⟩, rfl⟩

theorem slowSet_canonicalState (K n k : ℕ) (hkn : k ≤ n) :
    slowSet K (canonicalState n k) = Finset.Icc (K + 1) k := by
  ext x
  simp only [slowSet, canonicalState_def, crossingTime_def, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_Icc]
  constructor
  · rintro ⟨i, ⟨hik, hiK⟩, rfl⟩
    omega
  · rintro ⟨hxK, hxk⟩
    refine ⟨⟨x - 1, by omega⟩, ⟨by simp only; omega, by simp only; omega⟩, ?_⟩
    simp only
    omega

theorem descList_Icc_cons (a b : ℕ) (hb : 0 < b) (hab : a ≤ b) :
    descList (Finset.Icc a b) = b :: descList (Finset.Icc a (b - 1)) := by
  have hsorted : (descList (Finset.Icc a b)).Pairwise (· ≥ ·) :=
    (Finset.Icc a b).pairwise_sort (· ≥ ·)
  have hcons : (b :: descList (Finset.Icc a (b - 1))).Pairwise (· ≥ ·) := by
    rw [List.pairwise_cons]
    refine ⟨fun x hx ↦ ?_, (Finset.Icc a (b - 1)).pairwise_sort (· ≥ ·)⟩
    rw [mem_descList, Finset.mem_Icc] at hx
    omega
  have hperm : List.Perm (descList (Finset.Icc a b)) (b :: descList (Finset.Icc a (b - 1))) := by
    have hnodup1 : (descList (Finset.Icc a b)).Nodup := (Finset.Icc a b).sort_nodup (· ≥ ·)
    have hnodup2 : (b :: descList (Finset.Icc a (b - 1))).Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, (Finset.Icc a (b - 1)).sort_nodup (· ≥ ·)⟩
      intro hb_mem
      rw [mem_descList, Finset.mem_Icc] at hb_mem
      rcases hb_mem with ⟨_, hle⟩
      omega
    rw [List.perm_ext_iff_of_nodup hnodup1 hnodup2]
    intro x
    simp only [mem_descList, List.mem_cons, Finset.mem_Icc]
    omega
  exact hperm.eq_of_pairwise' hsorted hcons

theorem strideSum_Icc_add (c K b : ℕ) (hc : 1 ≤ c) (hKb : K + c + 1 ≤ b) :
    strideSum c (descList (Finset.Icc (K + 1) b)) =
      b + strideSum c (descList (Finset.Icc (K + 1) (b - c))) := by
  induction c with
  | zero => omega
  | succ c' =>
    rw [descList_Icc_cons (K + 1) b (by omega) (by omega), strideSum_cons]
    congr 1
    have hdrop : ∀ m a hi : ℕ, 0 < a → m ≤ hi + 1 - a →
        (descList (Finset.Icc a hi)).drop m = descList (Finset.Icc a (hi - m)) := by
      intro m
      induction m with
      | zero => simp
      | succ m' ihm =>
        intro a hi ha hle
        rw [descList_Icc_cons a hi (by omega) (by omega), List.drop_succ_cons]
        have h1 := ihm a (hi - 1) ha (by omega)
        have hsub_eq : hi - 1 - m' = hi - (m' + 1) := by omega
        rwa [hsub_eq] at h1
    have hb1 : c' ≤ b - 1 + 1 - (K + 1) := by omega
    have hdrop_eq := hdrop c' (K + 1) (b - 1) (by omega) hb1
    have hsub_eq : b - 1 - c' = b - (c' + 1) := by omega
    rw [Nat.succ_sub_one, hdrop_eq, hsub_eq]

theorem ceilDiv_def (a b : ℕ) : ceilDiv a b = (a + b - 1) / b := rfl
theorem descList_def (s : Finset ℕ) : descList s = s.sort (· ≥ ·) := rfl
theorem listStrideNth_def (c : ℕ) (U : List ℕ) (m : ℕ) :
    listStrideNth c U m = if h : m * c < U.length then U[m * c] else 0 := rfl
theorem strideNth_def (c : ℕ) (s : Finset ℕ) (m : ℕ) :
    strideNth c s m =
      if h : m * c < (descList s).length then (descList s)[m * c] else 0 := rfl
theorem lrSlack_def (c M r k : ℕ) :
    lrSlack c M r k =
      if ceilDiv r c = ceilDiv (r - k) c then M
      else if c = 3 ∧ r % 3 = 1 ∧ k = 2 then 1
      else 0 := rfl
theorem normStride_def (c M : ℕ) (U : Finset ℕ) :
    normStride c M U =
      (strideSum c (descList U) : ℤ) - (M : ℤ) * (ceilDiv U.card c : ℤ) := rfl
theorem slowSet_def (K : ℕ) {n : ℕ} (u : BridgeState n) :
    slowSet K u = (u.left.filter (fun i : Fin n ↦ K ≤ i.val)).image crossingTime := rfl
theorem stepSlowSet_def (K : ℕ) {n : ℕ} (A : Finset (Fin n)) :
    stepSlowSet K A = (A.filter (fun i : Fin n ↦ K ≤ i.val)).image crossingTime := rfl

end Papers.arxiv_2608_05190
