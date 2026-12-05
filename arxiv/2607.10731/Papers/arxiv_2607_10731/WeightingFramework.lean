module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Kumar Baghel, "On the upper bound of
   the generalization of $\mathsf{FFD}$ to solve $q$BP for some special cases",
   arXiv:2607.10731, https://arxiv.org/abs/2607.10731. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10731.Defs
public import Papers.arxiv_2607_10731.Structure

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Weighting Framework, Case (A1), General Weighting Function $W^*$, and OPT Bounds

Formalizes the sound, general-$q$ ($q \ge 1$) weighting-function theorems of Section 5 of
`arXiv:2607.10731`:

- **Master Weighting Bound** (`main.tex:463-482`): `master_weighting_bound_general` and
  `master_weighting_bound`, proving that properties P1–P5 yield
  $\mathsf{FFDq}(D'_q) \le \frac{11}{9}\mathsf{OPT}(D'_q) + 3q$.
- **Proposition 3.1.1, Case (A1)** (`main.tex:501-504`): `theorem_3_1_case_A1`, proving in full
  generality for every $q \ge 1$ and every instance with $x \le \frac{2}{11}S$ that
  $\mathsf{FFDq}(D_q) = \mathsf{FFDq}(D'_q) \le \frac{11}{9}\mathsf{OPT}(D'_q) + q \le
  \frac{11}{9}\mathsf{OPT}(D_q) + 3q$.
- **General Weighting Function $W^*$** (`main.tex:585-594`): nonnegativity, boundedness by $1$,
  monotonicity (`generalWeightStarFunction`), and exact agreement with `weightHalf`, `weightCaseA`,
  and `weightCaseB` (off $((S - x)/4, S/4]$).
- **Case (a) OPT bounds** (`main.tex:610-636`): P2 ($\le 7/6 \le 11/9$), P3 ($= 1$), and P4 ($= 0$).
- **Case (b) OPT bounds** (`main.tex:638-711`): P2 ($\le 7/6 \le 71/60 \le 11/9$), P3 ($= 1$),
  and P4 ($\le 1/5 \le 2/9$).
-/

public section

namespace Papers.arxiv_2607_10731

open scoped List

/-! ## Sorted bin-size helpers -/

private theorem head_gt_of_mem_pairwise {l : List ℝ} (hp : l.Pairwise (fun x y ↦ y ≤ x))
    {c z : ℝ} (hz : z ∈ l) (hgt : c < z) :
    ∃ z₁ rest, l = z₁ :: rest ∧ c < z₁ := by
  cases l with
  | nil => simp at hz
  | cons z₁ rest =>
    refine ⟨z₁, rest, rfl, ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hgt
    · exact lt_of_lt_of_le hgt ((List.pairwise_cons.mp hp).1 z hz')

/-- In any $L$-bin, the sorted list of sizes is nonempty and starts with an element $> S / 2$. -/
theorem lBin_sortedBinSizes_head_gt_half {S : ℝ} {n : ℕ} {size : Fin n → ℝ} {b : List (Fin n)}
    (hL : IsLBin S size b) :
    ∃ z₁ rest, sortedBinSizes size b = z₁ :: rest ∧ S / 2 < z₁ := by
  rw [isLBin_iff] at hL
  obtain ⟨i, hi, hgt⟩ := hL
  have hmem : size i ∈ sortedBinSizes size b := mem_sortedBinSizes_iff.mpr ⟨i, hi, rfl⟩
  exact head_gt_of_mem_pairwise (sortedBinSizes_pairwise size b) hmem hgt

/-- If `W.weight z = 1` for all large items $z > S / 2$, then the first item of every $L$-bin
has weight $1$. -/
theorem ithItemWeight_one_eq_one_of_lBin (W : WeightingFunction) {S : ℝ} {n : ℕ}
    {size : Fin n → ℝ} {b : List (Fin n)} (hL : IsLBin S size b)
    (hW : ∀ z, S / 2 < z → W.weight z = 1) :
    ithItemWeight W size b 1 = 1 := by
  obtain ⟨z₁, rest, hsort, hgt⟩ := lBin_sortedBinSizes_head_gt_half hL
  rw [ithItemWeight_succ_eq, hsort]
  simpa using hW z₁ hgt

private theorem sum_nonneg_of_mem_nonneg {l : List ℝ} (h : ∀ z ∈ l, 0 ≤ z) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons]
    exact add_nonneg (h a List.mem_cons_self) (ih fun z hz ↦ h z (List.mem_cons_of_mem _ hz))

private theorem sum_map_eq_zero_of_forall {α : Type*} (f : α → ℝ) {l : List α}
    (h : ∀ x ∈ l, f x = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp [h a List.mem_cons_self, ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)]

private theorem sortedBinSizes_pos_of_pos {n : ℕ} {size : Fin n → ℝ} {b : List (Fin n)}
    (hpos : ∀ i ∈ b, 0 < size i) : ∀ z ∈ sortedBinSizes size b, 0 < z := by
  intro z hz
  obtain ⟨i, hi, rfl⟩ := mem_sortedBinSizes_iff.mp hz
  exact hpos i hi

private theorem lBin_sortedBinSizes_decomp {S : ℝ} {n : ℕ} {size : Fin n → ℝ} {b : List (Fin n)}
    (hpos : ∀ i ∈ b, 0 < size i) (hcap : (b.map size).sum ≤ S) (hL : IsLBin S size b) :
    ∃ z₁ rest, sortedBinSizes size b = z₁ :: rest ∧ S / 2 < z₁ ∧
      (z₁ :: rest).Pairwise (fun x y ↦ y ≤ x) ∧
      (z₁ :: rest).sum ≤ S ∧ ∀ z ∈ z₁ :: rest, 0 < z := by
  have hp := sortedBinSizes_pairwise size b
  have hsum : (sortedBinSizes size b).sum ≤ S := by rw [sortedBinSizes_sum]; exact hcap
  have hpos' := sortedBinSizes_pos_of_pos hpos
  obtain ⟨z₁, rest, hsort, hz₁⟩ := lBin_sortedBinSizes_head_gt_half hL
  rw [hsort] at hp hsum hpos'
  exact ⟨z₁, rest, hsort, hz₁, hp, hsum, hpos'⟩

/-- In any feasible $L$-bin with positive item sizes, if $x > S / 6$ and $W(z) = 0$ for $z < x$,
then every item from the 4th largest onward has weight $0$, so the bin's weight is the sum of its
first three item weights. -/
theorem binWeight_eq_sum_three_of_lBin (W : WeightingFunction) {S x : ℝ} {n : ℕ}
    {size : Fin n → ℝ} {b : List (Fin n)}
    (hpos : ∀ i ∈ b, 0 < size i) (hcap : (b.map size).sum ≤ S)
    (hL : IsLBin S size b) (hx : S / 6 < x) (hW0 : ∀ z, z < x → W.weight z = 0) :
    binWeight W size b =
      ithItemWeight W size b 1 + ithItemWeight W size b 2 + ithItemWeight W size b 3 := by
  rw [binWeight_eq_sortedBinSizes_sum, ithItemWeight_succ_eq, ithItemWeight_succ_eq,
    ithItemWeight_succ_eq]
  obtain ⟨z₁, rest, hsort, hz₁, hp, hsum, hpos'⟩ := lBin_sortedBinSizes_decomp hpos hcap hL
  rw [hsort]
  cases rest with
  | nil => simp
  | cons z₂ rest₂ =>
    cases rest₂ with
    | nil => simp
    | cons z₃ rest₃ =>
      simp only [List.map_cons, List.sum_cons, List.getElem?_cons_zero, List.getElem?_cons_succ]
      have hrest0 : (rest₃.map W.weight).sum = 0 := by
        apply sum_map_eq_zero_of_forall
        intro z hz
        apply hW0
        by_contra hge
        push Not at hge
        have hp1 := (List.pairwise_cons.mp hp).2
        have hp2 := (List.pairwise_cons.mp hp1).1
        have hp3 := (List.pairwise_cons.mp (List.pairwise_cons.mp hp1).2).1
        have hz₃ : z ≤ z₃ := hp3 z hz
        have hz₂ : z₃ ≤ z₂ := hp2 z₃ List.mem_cons_self
        have hrem : z ≤ rest₃.sum := by
          have hmem_le : ∀ (l : List ℝ) (w : ℝ), (∀ y ∈ l, 0 ≤ y) → w ∈ l → w ≤ l.sum := by
            intro l w hnn hw
            induction l with
            | nil => simp at hw
            | cons a t ih =>
              simp only [List.sum_cons]
              rcases List.mem_cons.mp hw with rfl | hw'
              · exact le_add_of_nonneg_right
                  (sum_nonneg_of_mem_nonneg fun y hy ↦ hnn y (List.mem_cons_of_mem _ hy))
              · exact le_add_of_nonneg_of_le (hnn a List.mem_cons_self)
                  (ih (fun y hy ↦ hnn y (List.mem_cons_of_mem _ hy)) hw')
          exact hmem_le rest₃ z
            (fun y hy ↦ le_of_lt (hpos' y (by simp [hy]))) hz
        simp only [List.sum_cons] at hsum
        linarith
      linarith

/-! ## Master Weighting Bound (`main.tex:463-482`) -/

private theorem sum_map_le_mul_length {α : Type*} (f : α → ℝ) (c : ℝ) (l : List α)
    (h : ∀ x ∈ l, f x ≤ c) : (l.map f).sum ≤ c * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have ha := h a List.mem_cons_self
    have ht := ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    linarith

private theorem sum_map_le_sum_map {α : Type*} (f g : α → ℝ) (l : List α)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self) (ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx))

/-- **Master weighting inequality (parametric form)** (`main.tex:463-482`):
if `ffd` and `opt` pack the same stream, `W` satisfies P1 with slack `e`, P2–P4 on `opt`,
the 3-item weight bound on $L$-bins of `opt`, and P5 with slack `c`, then
`ffd.length ≤ (11 / 9) * opt.length + e + c`. -/
theorem master_weighting_bound_general {S : ℝ} {n : ℕ} {size : Fin n → ℝ}
    {stream : List (Fin n)} {ffd opt : List (List (Fin n))}
    (hffd : IsQBPPacking S size stream ffd) (hopt : IsQBPPacking S size stream opt)
    (W : WeightingFunction) (e c : ℝ)
    (hP1 : (ffd.length : ℝ) - e ≤ wBar W S size ffd)
    (hP2 : ∀ b ∈ nonLBins S size opt, binWeight W size b ≤ 11 / 9)
    (hP3 : ∀ b ∈ lBins S size opt, ithItemWeight W size b 1 ≤ 1)
    (hP4 : ∀ b ∈ lBins S size opt, ithItemWeight W size b 3 ≤ 2 / 9)
    (hL3 : ∀ b ∈ lBins S size opt,
      binWeight W size b ≤
        ithItemWeight W size b 1 + ithItemWeight W size b 2 + ithItemWeight W size b 3)
    (hP5 : totalIthWeight W size (lBins S size opt) 2 ≤
      totalIthWeight W size (lBins S size ffd) 2 +
        totalIthWeight W size (lBins S size ffd) 3 + c) :
    (ffd.length : ℝ) ≤ (11 / 9 : ℝ) * opt.length + e + c := by
  have heq : binsWeight W size ffd = binsWeight W size opt := by
    rw [binsWeight_eq_streamWeight hffd W, binsWeight_eq_streamWeight hopt W]
  have hpart := binsWeight_eq_lBins_add_nonLBins W S size opt
  have hlen := length_eq_lBins_add_nonLBins S size opt
  have hnonL : binsWeight W size (nonLBins S size opt) ≤
      (11 / 9 : ℝ) * (nonLBins S size opt).length := by
    rw [binsWeight_eq_sum]
    exact sum_map_le_mul_length (binWeight W size) (11 / 9) (nonLBins S size opt) hP2
  have hW1 : totalIthWeight W size (lBins S size opt) 1 ≤ (lBins S size opt).length := by
    rw [totalIthWeight_eq_sum]
    simpa using sum_map_le_mul_length (fun b ↦ ithItemWeight W size b 1) 1 (lBins S size opt) hP3
  have hW3 : totalIthWeight W size (lBins S size opt) 3 ≤
      (2 / 9 : ℝ) * (lBins S size opt).length := by
    rw [totalIthWeight_eq_sum]
    exact sum_map_le_mul_length (fun b ↦ ithItemWeight W size b 3) (2 / 9) (lBins S size opt) hP4
  have hLsum : binsWeight W size (lBins S size opt) ≤
      totalIthWeight W size (lBins S size opt) 1 +
      totalIthWeight W size (lBins S size opt) 2 +
      totalIthWeight W size (lBins S size opt) 3 := by
    rw [binsWeight_eq_sum, totalIthWeight_eq_sum, totalIthWeight_eq_sum, totalIthWeight_eq_sum]
    have hsplit : ∀ l : List (List (Fin n)),
        (l.map (fun b ↦ ithItemWeight W size b 1 + ithItemWeight W size b 2 +
          ithItemWeight W size b 3)).sum =
        (l.map (fun b ↦ ithItemWeight W size b 1)).sum +
        (l.map (fun b ↦ ithItemWeight W size b 2)).sum +
        (l.map (fun b ↦ ithItemWeight W size b 3)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons]
        linarith
    rw [← hsplit]
    exact sum_map_le_sum_map (binWeight W size) _ (lBins S size opt) hL3
  rw [wBar_eq, heq, hpart] at hP1
  have hlenR : (opt.length : ℝ) =
      ((lBins S size opt).length : ℝ) + ((nonLBins S size opt).length : ℝ) := by
    exact_mod_cast hlen
  linarith

/-- **Master weighting bound of Section 5** (`main.tex:463-482`):
if $x > S / 6$, $W$ assigns $0$ below $x$, and P1–P5 hold with error $3q$ on P1 and $0$ on P5,
then $\mathsf{FFDq}(D'_q) \le \frac{11}{9}\mathsf{OPT}(D'_q) + 3q$. -/
theorem master_weighting_bound {S x : ℝ} {n : ℕ} {size : Fin n → ℝ}
    {stream : List (Fin n)} {ffd opt : List (List (Fin n))} (q : ℕ)
    (hpos : ∀ i, 0 < size i) (hx : S / 6 < x)
    (hffd : IsQBPPacking S size stream ffd) (hopt : IsQBPPacking S size stream opt)
    (W : WeightingFunction) (hW0 : ∀ z, z < x → W.weight z = 0)
    (hP1 : (ffd.length : ℝ) - 3 * (q : ℝ) ≤ wBar W S size ffd)
    (hP2 : ∀ b ∈ nonLBins S size opt, binWeight W size b ≤ 11 / 9)
    (hP4 : ∀ b ∈ lBins S size opt, ithItemWeight W size b 3 ≤ 2 / 9)
    (hP5 : totalIthWeight W size (lBins S size opt) 2 ≤
      totalIthWeight W size (lBins S size ffd) 2 +
        totalIthWeight W size (lBins S size ffd) 3) :
    (ffd.length : ℝ) ≤ (11 / 9 : ℝ) * opt.length + 3 * (q : ℝ) := by
  have h := master_weighting_bound_general hffd hopt W (3 * (q : ℝ)) 0 hP1 hP2
    (fun b _ ↦ by
      rw [ithItemWeight_succ_eq]
      cases (sortedBinSizes size b)[0]? with
      | none => norm_num
      | some z => exact W.le_one z)
    hP4
    (fun b hb ↦ by
      obtain ⟨hb_opt, hL⟩ := mem_lBins_iff.mp hb
      exact le_of_eq (binWeight_eq_sum_three_of_lBin W (fun i _ ↦ hpos i)
        (hopt.sum_le b hb_opt) hL hx hW0))
    (by simpa using hP5)
  linarith

/-! ## Case (A1) of Proposition 3.1.1 in Full Generality (`main.tex:501-504`) -/

private theorem count_take_finRange {n : ℕ} (u : Fin n) :
    ((List.finRange n).take (u.val + 1)).count u = 1 := by
  have hlt : u.val < (List.finRange n).length := by simp
  rw [List.take_succ_eq_append_getElem hlt, List.count_append, List.getElem_finRange]
  have hnot : u ∉ (List.finRange n).take u.val := by
    intro hmem
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
    rw [List.length_take, List.length_finRange, min_eq_left (le_of_lt u.isLt)] at hk
    rw [List.getElem_take, List.getElem_finRange] at hget
    have hval := congrArg Fin.val hget
    dsimp at hval
    omega
  rw [List.count_eq_zero.mpr hnot]
  simp

private theorem count_subinstanceStream (inst : QBPInstance) (q : ℕ)
    (hD : 0 < inst.numItems) (hq : 1 ≤ q) :
    (subinstanceStream inst q hD hq).count (lastBinFirstItem inst q hD hq) = q := by
  rw [subinstanceStream_eq_append, List.count_append, count_qCopies, count_take_finRange]
  omega

private theorem count_flatten_eq_sum_count {α : Type*} [BEq α]
    (a : α) (bs : List (List α)) :
    bs.flatten.count a = (bs.map (fun b ↦ b.count a)).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp [List.flatten_cons, List.count_append, ih]

private theorem length_filter_mem_le_sum_count {α : Type*} [DecidableEq α]
    (a : α) (bs : List (List α)) :
    (bs.filter (fun b ↦ decide (a ∈ b))).length ≤ (bs.map (fun b ↦ b.count a)).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    by_cases h : a ∈ b
    · have hpos : 1 ≤ b.count a := List.count_pos_iff.mpr h
      simp only [List.filter_cons, h, decide_true, ↓reduceIte, List.length_cons,
        List.map_cons, List.sum_cons]
      omega
    · simp only [List.filter_cons, h, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons]
      omega

private theorem sum_filter_le_sum {α : Type*} (p : α → Bool) (f : α → ℝ) (l : List α)
    (hnn : ∀ x ∈ l, 0 ≤ f x) :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hnn a List.mem_cons_self
    have ht := ih fun x hx ↦ hnn x (List.mem_cons_of_mem _ hx)
    cases hp : p a <;> simp [hp] <;> linarith

/-- **Proposition 3.1.1, Case (A1)** (`main.tex:501-504`):
for EVERY $q \ge 1$ and EVERY nonempty instance $D$, if the first item $x$ of the last bin of
$\mathsf{FFDq}(D_q)$ satisfies $x \le \frac{2}{11} S$, then:
1. $\mathsf{FFDq}(D_q) = \mathsf{FFDq}(D'_q)$,
2. $\mathsf{FFDq}(D'_q) \le \frac{11}{9}\mathsf{OPT}(D'_q) + q$, and
3. $\mathsf{FFDq}(D_q) \le \frac{11}{9}\mathsf{OPT}(D_q) + 3q$. -/
theorem theorem_3_1_case_A1 (inst : QBPInstance) (q : ℕ)
    (hD : 0 < inst.numItems) (hq : 1 ≤ q)
    (hx : lastBinFirstSize inst q hD hq ≤ 2 / 11 * inst.cap) :
    ffdqBins inst q = ffdqBinsSub inst q hD hq ∧
    (ffdqBinsSub inst q hD hq : ℝ) ≤
      (11 / 9 : ℝ) * (optBins inst.cap inst.size (subinstanceStream inst q hD hq) : ℝ) + q ∧
    (ffdqBins inst q : ℝ) ≤
      (11 / 9 : ℝ) * (optBins inst.cap inst.size (qCopies inst.numItems q) : ℝ) + 3 * q := by
  have hprop := proposition_3_1_same_ffdq_packing inst q hD hq
  set pack := ffdqPackSub inst q hD hq with hpack_def
  set u := lastBinFirstItem inst q hD hq with hu_def
  set stream := subinstanceStream inst q hD hq with hstream_def
  have hstream_ne : stream ≠ [] := by
    intro h
    have hcnt := count_subinstanceStream inst q hD hq
    rw [← hstream_def, h, List.count_nil] at hcnt
    omega
  have hpack_ne : pack ≠ [] := by
    rw [hpack_def, ffdqPackSub_eq_realStream]
    exact ffdqPackRealStream_ne_nil hstream_ne
  have hlast_eq : pack.getLast hpack_ne = [u] :=
    ffdqPackSub_getLast_eq_singleton inst q hD hq hpack_ne
  have hblock : ∀ b ∈ pack.dropLast, inst.cap < (b.map inst.size).sum + inst.size u ∨ u ∈ b := by
    have hb := lastBin_head_blocks_dropLast_real (S := inst.cap) (size := inst.size)
      (fun i ↦ le_of_lt (inst.size_pos i)) hstream_ne
    intro b hbm
    have hbm' : b ∈ (ffdqPackRealStream inst.cap inst.size stream).dropLast := by
      simpa [hpack_def, ffdqPackSub_eq_realStream] using hbm
    have hbu := hb b hbm'
    have hhead : ((ffdqPackRealStream inst.cap inst.size stream).getLast
        (ffdqPackRealStream_ne_nil hstream_ne)).head
        (ne_nil_of_mem_ffdqPackRealStream (List.getLast_mem _)) = u := by
      have h1 : (ffdqPackRealStream inst.cap inst.size stream).getLast
          (ffdqPackRealStream_ne_nil hstream_ne) = [u] := by
        simpa [hpack_def, ffdqPackSub_eq_realStream] using hlast_eq
      simp [h1]
    rwa [hhead] at hbu
  -- Split `pack.dropLast` into bins containing `u` and bins not containing `u`.
  set bWith := pack.dropLast.filter (fun b ↦ decide (u ∈ b))
  set bWithout := pack.dropLast.filter (fun b ↦ !decide (u ∈ b))
  have hlen_split : bWith.length + bWithout.length = pack.dropLast.length := by
    have hpart : ∀ (p : List (Fin inst.numItems) → Bool) (l : List (List (Fin inst.numItems))),
        (l.filter p).length + (l.filter (fun x ↦ !p x)).length = l.length := by
      intro p l
      induction l with
      | nil => simp
      | cons a t ih => cases hp : p a <;> simp [hp] <;> omega
    exact hpart (fun b ↦ decide (u ∈ b)) pack.dropLast
  have hlen_pack : pack.length = pack.dropLast.length + 1 := by
    have h := List.dropLast_append_getLast hpack_ne
    have hl := congrArg List.length h
    simp only [List.length_append, List.length_singleton] at hl
    omega
  -- Bound `bWith.length ≤ q - 1` using total occurrences of `u` in `stream`.
  have hpack_valid : IsQBPPacking inst.cap inst.size stream pack := by
    rw [hpack_def, ffdqPackSub_eq_realStream]
    exact isQBPPacking_ffdqPackRealStream fun i _ ↦ inst.size_le i
  have hbWith_le : bWith.length ≤ q - 1 := by
    have hcnt_pack : pack.flatten.count u = q := by
      rw [hpack_valid.perm.count_eq]
      exact count_subinstanceStream inst q hD hq
    have hsplit_pack : pack = pack.dropLast ++ [pack.getLast hpack_ne] :=
      (List.dropLast_append_getLast hpack_ne).symm
    have hsum_cnt : (pack.dropLast.map (fun b ↦ b.count u)).sum + 1 = q := by
      have h1 := count_flatten_eq_sum_count u (pack.dropLast ++ [pack.getLast hpack_ne])
      conv_lhs at h1 => rw [← hsplit_pack]
      rw [hcnt_pack, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, hlast_eq] at h1
      simp only [List.count_singleton_self] at h1
      omega
    have hle := length_filter_mem_le_sum_count u pack.dropLast
    dsimp only [bWith]
    omega
  -- Lower bound load of every bin in `bWithout` by `9/11 * S`.
  have hload_without : ∀ b ∈ bWithout, (9 / 11 : ℝ) * inst.cap ≤ (b.map inst.size).sum := by
    intro b hb
    simp only [bWithout, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hb
    rcases hblock b hb.1 with hgt | hmem
    · rw [lastBinFirstSize_eq] at hx
      linarith
    · exact absurd hmem hb.2
  -- Obtain an optimal packing of `subinstanceStream` and compare volumes.
  obtain ⟨opt, hopt_opt⟩ := exists_optimal_packing (S := inst.cap) (size := inst.size)
    (stream := stream) (fun i _ ↦ inst.size_le i)
  obtain ⟨hopt, hopt_len⟩ := isOptimalQBPPacking_iff.mp hopt_opt
  have hvol_opt : (stream.map inst.size).sum ≤ inst.cap * opt.length := hopt.sum_le_mul_length
  have hvol_pack : (pack.map (fun b ↦ (b.map inst.size).sum)).sum = (stream.map inst.size).sum := by
    rw [← (hpack_valid.perm.map inst.size).sum_eq, List.map_flatten, List.sum_flatten,
      List.map_map]
    rfl
  have hvol_drop : (pack.dropLast.map (fun b ↦ (b.map inst.size).sum)).sum ≤
      (pack.map (fun b ↦ (b.map inst.size).sum)).sum := by
    have hsplit_pack : pack = pack.dropLast ++ [pack.getLast hpack_ne] :=
      (List.dropLast_append_getLast hpack_ne).symm
    conv_rhs => rw [hsplit_pack, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
    have hnn : 0 ≤ ((pack.getLast hpack_ne).map inst.size).sum :=
      sum_nonneg_of_mem_nonneg fun z hz ↦ by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
        exact le_of_lt (inst.size_pos i)
    linarith
  have hvol_without : (bWithout.map (fun b ↦ (b.map inst.size).sum)).sum ≤
      (pack.dropLast.map (fun b ↦ (b.map inst.size).sum)).sum :=
    sum_filter_le_sum _ _ _ fun b _ ↦
      sum_nonneg_of_mem_nonneg fun z hz ↦ by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
        exact le_of_lt (inst.size_pos i)
  have hmul_without : (9 / 11 : ℝ) * inst.cap * bWithout.length ≤
      (bWithout.map (fun b ↦ (b.map inst.size).sum)).sum := by
    have hle : ∀ l : List (List (Fin inst.numItems)),
        (∀ b ∈ l, (9 / 11 : ℝ) * inst.cap ≤ (b.map inst.size).sum) →
        (9 / 11 : ℝ) * inst.cap * l.length ≤ (l.map (fun b ↦ (b.map inst.size).sum)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
        have ha := hl a List.mem_cons_self
        have ht := ih fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)
        linarith
    exact hle bWithout hload_without
  have hcap_pos : 0 < inst.cap := inst.cap_pos
  have hbWithout_bound : (bWithout.length : ℝ) ≤ (11 / 9 : ℝ) * (opt.length : ℝ) := by
    have h1 : (9 / 11 : ℝ) * inst.cap * bWithout.length ≤ inst.cap * opt.length := by linarith
    nlinarith
  have hmain : (ffdqBinsSub inst q hD hq : ℝ) ≤
      (11 / 9 : ℝ) * (optBins inst.cap inst.size stream : ℝ) + q := by
    rw [ffdqBinsSub_eq_length, ← hpack_def, ← hopt_len]
    have hlenR : (pack.length : ℝ) = (bWith.length : ℝ) + (bWithout.length : ℝ) + 1 := by
      exact_mod_cast (show pack.length = bWith.length + bWithout.length + 1 by omega)
    have hbWithR : (bWith.length : ℝ) ≤ (q : ℝ) - 1 := by
      have : bWith.length + 1 ≤ q := by omega
      have hcast : ((bWith.length + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast this
      push_cast at hcast
      linarith
    linarith
  refine ⟨hprop.symm, hmain, ?_⟩
  have hopt_le : (optBins inst.cap inst.size stream : ℝ) ≤
      (optBins inst.cap inst.size (qCopies inst.numItems q) : ℝ) := by
    exact_mod_cast optBins_subinstance_le inst q hD hq
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  rw [← hprop]
  linarith

/-! ## General Weighting Function $W^*$ (`main.tex:585-594`) -/

private theorem generalWeightStar_a_ge_two {S x : ℝ} (hx0 : 0 < x) (hx2 : x ≤ S / 2) :
    2 ≤ Nat.floor (S / x) := by
  have hS : 0 < S := by linarith
  rw [Nat.le_floor_iff (by positivity)]
  rw [le_div_iff₀ hx0]
  push_cast
  linarith

private theorem generalWeightStar_j_bounds {S x z : ℝ} (hx0 : 0 < x) (hx2 : x ≤ S / 2)
    (hz1 : S / (Nat.floor (S / x) : ℝ) < z) (hz2 : z ≤ S / 2) :
    2 ≤ Nat.floor (S / z) ∧ Nat.floor (S / z) + 1 ≤ Nat.floor (S / x) := by
  set a := Nat.floor (S / x)
  have ha2 : 2 ≤ a := generalWeightStar_a_ge_two hx0 hx2
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hS_pos : 0 < S := by linarith
  have hz_pos : 0 < z := lt_trans (div_pos hS_pos ha_pos) hz1
  have hge2 : (2 : ℝ) ≤ S / z := by
    rw [le_div_iff₀ hz_pos]
    linarith
  have hj2 : 2 ≤ Nat.floor (S / z) := by
    rw [Nat.le_floor_iff (by positivity)]
    exact_mod_cast hge2
  have hlt_a : S / z < (a : ℝ) := by
    rw [div_lt_iff₀ hz_pos]
    have h := (div_lt_iff₀ ha_pos).mp hz1
    linarith
  have hj_lt : Nat.floor (S / z) < a := (Nat.floor_lt (by positivity)).mpr hlt_a
  exact ⟨hj2, by omega⟩

private theorem one_sub_inv_div_le {a j : ℕ} (ha : 2 ≤ a) (hj : 1 ≤ j) :
    (1 - 1 / (a : ℝ)) / (j : ℝ) ≤ 1 / (j : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  apply div_le_div_of_nonneg_right _ (le_of_lt hj_pos)
  have : 0 < 1 / (a : ℝ) := div_pos one_pos ha_pos
  linarith

private theorem inv_succ_le_one_sub_inv_div {a j : ℕ} (ha : 2 ≤ a) (hj : 1 ≤ j)
    (hja : j + 1 ≤ a) :
    1 / ((j + 1 : ℕ) : ℝ) ≤ (1 - 1 / (a : ℝ)) / (j : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j + 1)
  have hjaR : (j : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hja
  rw [div_le_div_iff₀ hj1_pos hj_pos]
  push_cast
  have h1 : (j : ℝ) * (a : ℝ) ≤ ((a : ℝ) - 1) * ((j : ℝ) + 1) := by nlinarith
  have h2 : (1 - 1 / (a : ℝ)) * (a : ℝ) = (a : ℝ) - 1 := by
    field_simp
  nlinarith

/-- Nonnegativity of the general weighting function $W^*$ (`main.tex:585-594`). -/
theorem generalWeightStar_nonneg {S x : ℝ} (hx0 : 0 < x) (hx2 : x ≤ S / 2) (z : ℝ) :
    0 ≤ generalWeightStar S x z := by
  rw [generalWeightStar_apply]
  dsimp only
  set a := Nat.floor (S / x)
  have ha2 : 2 ≤ a := generalWeightStar_a_ge_two hx0 hx2
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  by_cases h1 : z < x
  · simp [h1]
  · by_cases h2 : S / 2 < z
    · simp [h1, h2]
    · by_cases h3 : z ≤ S / (a : ℝ)
      · simp only [h1, h2, h3, ↓reduceIte]; positivity
      · simp only [h1, h2, h3, ↓reduceIte]
        have hja := generalWeightStar_j_bounds hx0 hx2 (not_le.mp h3) (not_lt.mp h2)
        have hj_pos : (0 : ℝ) < (Nat.floor (S / z) : ℝ) := by
          exact_mod_cast (by omega : 0 < Nat.floor (S / z))
        split_ifs
        · have hnum : 0 ≤ 1 - 1 / (a : ℝ) := by
            have : 1 / (a : ℝ) ≤ 1 := by
              rw [div_le_one ha_pos]; exact_mod_cast (by omega : 1 ≤ a)
            linarith
          exact div_nonneg hnum (le_of_lt hj_pos)
        · positivity

/-- Upper bound $W^*(z) \le 1$ (`main.tex:585-594`). -/
theorem generalWeightStar_le_one {S x : ℝ} (hx0 : 0 < x) (hx2 : x ≤ S / 2) (z : ℝ) :
    generalWeightStar S x z ≤ 1 := by
  rw [generalWeightStar_apply]
  dsimp only
  set a := Nat.floor (S / x)
  have ha2 : 2 ≤ a := generalWeightStar_a_ge_two hx0 hx2
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  by_cases h1 : z < x
  · simp [h1]
  · by_cases h2 : S / 2 < z
    · simp [h1, h2]
    · by_cases h3 : z ≤ S / (a : ℝ)
      · simp only [h1, h2, h3, ↓reduceIte]
        rw [div_le_one ha_pos]; exact_mod_cast (by omega : 1 ≤ a)
      · simp only [h1, h2, h3, ↓reduceIte]
        have hja := generalWeightStar_j_bounds hx0 hx2 (not_le.mp h3) (not_lt.mp h2)
        have hj_pos : (0 : ℝ) < (Nat.floor (S / z) : ℝ) := by
          exact_mod_cast (by omega : 0 < Nat.floor (S / z))
        have hle1 : 1 / (Nat.floor (S / z) : ℝ) ≤ 1 := by
          rw [div_le_one hj_pos]; exact_mod_cast (by omega : 1 ≤ Nat.floor (S / z))
        split_ifs
        · exact (one_sub_inv_div_le ha2 (by omega)).trans hle1
        · exact hle1

/-- Monotonicity of the general weighting function $W^*$ (`main.tex:585-594`). -/
theorem generalWeightStar_mono {S x : ℝ} (hx0 : 0 < x) (hx2 : x ≤ S / 2) :
    Monotone (generalWeightStar S x) := by
  intro z₁ z₂ hle
  set a := Nat.floor (S / x)
  have ha2 : 2 ≤ a := generalWeightStar_a_ge_two hx0 hx2
  have hS_pos : 0 < S := by linarith
  by_cases h1 : z₁ < x
  · have hw1 : generalWeightStar S x z₁ = 0 := by
      rw [generalWeightStar_apply]; simp [h1]
    rw [hw1]
    exact generalWeightStar_nonneg hx0 hx2 z₂
  · by_cases h2 : S / 2 < z₂
    · have hw2 : generalWeightStar S x z₂ = 1 := by
        rw [generalWeightStar_apply]
        have hnot : ¬ z₂ < x := by linarith
        simp [hnot, h2]
      rw [hw2]
      exact generalWeightStar_le_one hx0 hx2 z₁
    · push Not at h1 h2
      have h1' : ¬ z₂ < x := by linarith
      have h2' : ¬ S / 2 < z₁ := by linarith
      rw [generalWeightStar_apply, generalWeightStar_apply]
      dsimp only
      simp only [not_lt.mpr h1, h2', h1', not_lt.mpr h2, ↓reduceIte]
      by_cases h3 : z₁ ≤ S / (Nat.floor (S / x) : ℝ)
      · by_cases h4 : z₂ ≤ S / (Nat.floor (S / x) : ℝ)
        · simp [h3, h4]
        · simp only [h3, h4, ↓reduceIte]
          have hja := generalWeightStar_j_bounds hx0 hx2 (not_le.mp h4) h2
          split_ifs
          · have hinv : 1 / (a : ℝ) ≤ 1 / ((Nat.floor (S / z₂) + 1 : ℕ) : ℝ) := by
              apply one_div_le_one_div_of_le
              · exact_mod_cast (by omega : 0 < Nat.floor (S / z₂) + 1)
              · exact_mod_cast hja.2
            exact hinv.trans (inv_succ_le_one_sub_inv_div ha2 (by omega) hja.2)
          · apply one_div_le_one_div_of_le
            · exact_mod_cast (by omega : 0 < Nat.floor (S / z₂))
            · exact_mod_cast (by omega : Nat.floor (S / z₂) ≤ a)
      · have h4 : ¬ z₂ ≤ S / (Nat.floor (S / x) : ℝ) := by
          have : S / (Nat.floor (S / x) : ℝ) < z₁ := not_le.mp h3
          linarith
        simp only [h3, h4, ↓reduceIte]
        have hja1 := generalWeightStar_j_bounds hx0 hx2 (not_le.mp h3) (by linarith)
        have hja2 := generalWeightStar_j_bounds hx0 hx2 (not_le.mp h4) h2
        set j₁ := Nat.floor (S / z₁)
        set j₂ := Nat.floor (S / z₂)
        have hz1_pos : 0 < z₁ := lt_of_lt_of_le hx0 h1
        have hdiv_le : S / z₂ ≤ S / z₁ :=
          div_le_div_of_nonneg_left (le_of_lt hS_pos) hz1_pos hle
        have hj_le : j₂ ≤ j₁ := Nat.floor_mono hdiv_le
        by_cases c1 : z₁ ≤ (S - x) / (j₁ : ℝ)
        · by_cases c2 : z₂ ≤ (S - x) / (j₂ : ℝ)
          · simp only [c1, c2, ↓reduceIte]
            rcases eq_or_lt_of_le hj_le with hj_eq | hlt
            · rw [hj_eq]
            · have hstep : 1 / (j₁ : ℝ) ≤ 1 / ((j₂ + 1 : ℕ) : ℝ) := by
                apply one_div_le_one_div_of_le
                · exact_mod_cast (by omega : 0 < j₂ + 1)
                · exact_mod_cast (by omega : j₂ + 1 ≤ j₁)
              exact (one_sub_inv_div_le ha2 (by omega)).trans
                (hstep.trans (inv_succ_le_one_sub_inv_div ha2 (by omega) hja2.2))
          · simp only [c1, c2, ↓reduceIte]
            have h1_le : 1 / (j₁ : ℝ) ≤ 1 / (j₂ : ℝ) := by
              apply one_div_le_one_div_of_le
              · exact_mod_cast (by omega : 0 < j₂)
              · exact_mod_cast hj_le
            exact (one_sub_inv_div_le ha2 (by omega)).trans h1_le
        · by_cases c2 : z₂ ≤ (S - x) / (j₂ : ℝ)
          · simp only [c1, c2, ↓reduceIte]
            rcases eq_or_lt_of_le hj_le with hj_eq | hlt
            · exfalso
              rw [hj_eq] at c2
              linarith
            · have hstep : 1 / (j₁ : ℝ) ≤ 1 / ((j₂ + 1 : ℕ) : ℝ) := by
                apply one_div_le_one_div_of_le
                · exact_mod_cast (by omega : 0 < j₂ + 1)
                · exact_mod_cast (by omega : j₂ + 1 ≤ j₁)
              exact hstep.trans (inv_succ_le_one_sub_inv_div ha2 (by omega) hja2.2)
          · simp only [c1, c2, ↓reduceIte]
            apply one_div_le_one_div_of_le
            · exact_mod_cast (by omega : 0 < j₂)
            · exact_mod_cast hj_le

/-- The general weighting function $W^*$ (`main.tex:585-594`) bundled as a `WeightingFunction`
whenever $0 < x \le S / 2$. -/
noncomputable def generalWeightStarFunction {S x : ℝ} (hx0 : 0 < x) (hx2 : x ≤ S / 2) :
    WeightingFunction where
  weight := generalWeightStar S x
  nonneg := generalWeightStar_nonneg hx0 hx2
  le_one := generalWeightStar_le_one hx0 hx2
  mono := generalWeightStar_mono hx0 hx2

private theorem floor_div_eq_of_bounds {S z : ℝ} {k : ℕ} (hS : 0 < S) (hk : 0 < k) (hz : 0 < z)
    (h1 : S / ((k + 1 : ℕ) : ℝ) < z) (h2 : z ≤ S / (k : ℝ)) :
    Nat.floor (S / z) = k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · rw [le_div_iff₀ hz]
    have := (le_div_iff₀ hk_pos).mp h2
    linarith
  · rw [div_lt_iff₀ hz]
    have := (div_lt_iff₀ hk1_pos).mp h1
    push_cast at this ⊢
    linarith

/-- Specialization of $W^*$ to $S/3 < x \le S/2$: agrees pointwise with `weightHalf`. -/
theorem generalWeightStar_eq_weightHalf {S x : ℝ} (hS : 0 < S) (hx1 : S / 3 < x)
    (hx2 : x ≤ S / 2) (z : ℝ) :
    generalWeightStar S x z = (weightHalf S x).weight z := by
  have hx0 : 0 < x := by linarith
  have ha : Nat.floor (S / x) = 2 :=
    floor_div_eq_of_bounds hS (k := 2) (by omega) hx0 (by linarith) (by linarith)
  rw [generalWeightStar_apply, weightHalf_apply]
  dsimp only
  rw [ha]
  by_cases h1 : z < x
  · simp [h1]
  · by_cases h2 : S / 2 < z
    · have hle : ¬ z ≤ S / 2 := not_le.mpr h2
      simp [h1, h2, hle]
    · push Not at h2
      have h2' : z ≤ S / (2 : ℕ) := by norm_num; exact h2
      simp only [h1, not_lt.mpr h2, h2', h2, ↓reduceIte]
      norm_num

/-- Specialization of $W^*$ to Case (a) ($S/4 < x \le S/3$): agrees pointwise with `weightCaseA`. -/
theorem generalWeightStar_eq_weightCaseA {S x : ℝ} (hS : 0 < S) (hx1 : S / 4 < x)
    (hx2 : x ≤ S / 3) (z : ℝ) :
    generalWeightStar S x z = (weightCaseA S x).weight z := by
  have hx0 : 0 < x := by linarith
  have ha : Nat.floor (S / x) = 3 :=
    floor_div_eq_of_bounds hS (k := 3) (by omega) hx0 (by linarith) (by linarith)
  rw [generalWeightStar_apply, weightCaseA_apply]
  dsimp only
  rw [ha]
  by_cases h1 : z < x
  · simp [h1]
  · by_cases h2 : S / 2 < z
    · have hle : ¬ z ≤ (S - x) / 2 := by linarith
      have hle2 : ¬ z ≤ S / 2 := not_le.mpr h2
      simp [h1, h2, hle, hle2]
    · push Not at h1 h2
      by_cases h3 : z ≤ S / 3
      · have h3' : z ≤ S / (3 : ℕ) := by norm_num; exact h3
        have h4 : z ≤ (S - x) / 2 := by linarith
        simp only [not_lt.mpr h1, not_lt.mpr h2, h3', h4, ↓reduceIte]
        norm_num
      · push Not at h3
        have h3' : ¬ z ≤ S / (3 : ℕ) := by norm_num; linarith
        have hj : Nat.floor (S / z) = 2 :=
          floor_div_eq_of_bounds hS (k := 2) (by omega) (by linarith) (by linarith) (by linarith)
        simp only [not_lt.mpr h1, not_lt.mpr h2, h3', hj, ↓reduceIte]
        by_cases h4 : z ≤ (S - x) / 2
        · have h4' : z ≤ (S - x) / (2 : ℕ) := by norm_num; exact h4
          simp only [h4', h4, ↓reduceIte]
          norm_num
        · have h4' : ¬ z ≤ (S - x) / (2 : ℕ) := by norm_num; exact not_le.mp h4
          simp only [h4', h4, h2, ↓reduceIte]
          norm_num

/-- Specialization of $W^*$ to Case (b) ($S/6 < x \le S/5$): agrees with `weightCaseB` at every
size $z \notin ((S - x)/4, S/4]$. -/
theorem generalWeightStar_eq_weightCaseB {S x : ℝ} (hS : 0 < S) (hx1 : S / 6 < x)
    (hx2 : x ≤ S / 5) {z : ℝ} (hgap : ¬ ((S - x) / 4 < z ∧ z ≤ S / 4)) :
    generalWeightStar S x z = (weightCaseB S x).weight z := by
  have hx0 : 0 < x := by linarith
  have ha : Nat.floor (S / x) = 5 :=
    floor_div_eq_of_bounds hS (k := 5) (by omega) hx0 (by linarith) (by linarith)
  rw [generalWeightStar_apply, weightCaseB_apply]
  dsimp only
  rw [ha]
  by_cases hlt : z < x
  · simp [hlt]
  · push Not at hlt
    by_cases hbig : S / 2 < z
    · simp only [not_lt.mpr hlt, hbig, ↓reduceIte]
      have h1 : ¬ z ≤ S / 4 := by linarith
      have h2 : ¬ z ≤ (S - x) / 3 := by linarith
      have h3 : ¬ z ≤ S / 3 := by linarith
      have h4 : ¬ z ≤ (S - x) / 2 := by linarith
      have h5 : ¬ z ≤ S / 2 := not_le.mpr hbig
      simp [h1, h2, h3, h4, h5]
    · push Not at hbig
      by_cases h5 : z ≤ S / 5
      · have h5' : z ≤ S / (5 : ℕ) := by norm_num; exact h5
        have h4 : z ≤ S / 4 := by linarith
        simp only [not_lt.mpr hlt, not_lt.mpr hbig, h5', h4, ↓reduceIte]
        norm_num
      · push Not at h5
        have h5' : ¬ z ≤ S / (5 : ℕ) := by norm_num; linarith
        by_cases h4 : z ≤ S / 4
        · have hj : Nat.floor (S / z) = 4 :=
            floor_div_eq_of_bounds hS (k := 4) (by omega) (by linarith) (by linarith) (by linarith)
          have hle4 : z ≤ (S - x) / 4 := by
            by_contra hgt
            exact hgap ⟨not_le.mp hgt, h4⟩
          have hle4' : z ≤ (S - x) / (4 : ℕ) := by norm_num; exact hle4
          simp only [not_lt.mpr hlt, not_lt.mpr hbig, h5', h4, hj, hle4', ↓reduceIte]
          norm_num
        · push Not at h4
          by_cases h3 : z ≤ S / 3
          · have hj : Nat.floor (S / z) = 3 :=
              floor_div_eq_of_bounds hS (k := 3) (by omega)
                (by linarith) (by linarith) (by linarith)
            simp only [not_lt.mpr hlt, not_lt.mpr hbig, h5', not_le.mpr h4, hj, ↓reduceIte]
            by_cases h3a : z ≤ (S - x) / 3
            · have h3a' : z ≤ (S - x) / (3 : ℕ) := by norm_num; exact h3a
              simp only [h3a', h3a, ↓reduceIte]
              norm_num
            · have h3a' : ¬ z ≤ (S - x) / (3 : ℕ) := by norm_num; exact not_le.mp h3a
              simp only [h3a', h3a, h3, ↓reduceIte]
              norm_num
          · push Not at h3
            have hj : Nat.floor (S / z) = 2 :=
              floor_div_eq_of_bounds hS (k := 2) (by omega)
                (by linarith) (by linarith) (by linarith)
            have h3a : ¬ z ≤ (S - x) / 3 := by linarith
            simp only [not_lt.mpr hlt, not_lt.mpr hbig, h5', not_le.mpr h4, h3a, not_le.mpr h3,
              hj, ↓reduceIte]
            by_cases h2a : z ≤ (S - x) / 2
            · have h2a' : z ≤ (S - x) / (2 : ℕ) := by norm_num; exact h2a
              simp only [h2a', h2a, ↓reduceIte]
              norm_num
            · have h2a' : ¬ z ≤ (S - x) / (2 : ℕ) := by norm_num; exact not_le.mp h2a
              simp only [h2a', h2a, hbig, ↓reduceIte]
              norm_num

/-! ## Case (a) OPT Weight Bounds (`main.tex:610-636`) -/

private theorem filter_ge_weight_eq {W : WeightingFunction} {x : ℝ}
    (hW0 : ∀ z, z < x → W.weight z = 0) (l : List ℝ) :
    ((l.filter (fun z ↦ @decide (x ≤ z) (Classical.propDecidable _))).map W.weight).sum =
      (l.map W.weight).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases h : x ≤ a
    · simp only [List.filter_cons, h, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, ih]
    · have hlt : a < x := not_le.mp h
      simp only [List.filter_cons, h, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons, hW0 a hlt, zero_add, ih]

private theorem sum_filter_ge_le {x : ℝ} (l : List ℝ) (hpos : ∀ z ∈ l, 0 ≤ z) :
    (l.filter (fun z ↦ @decide (x ≤ z) (Classical.propDecidable _))).sum ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hpos a List.mem_cons_self
    have ht := ih fun z hz ↦ hpos z (List.mem_cons_of_mem _ hz)
    by_cases h : x ≤ a
    · simp only [List.filter_cons, h, decide_true, ↓reduceIte, List.sum_cons]
      linarith
    · simp only [List.filter_cons, h, decide_false, Bool.false_eq_true, ↓reduceIte, List.sum_cons]
      linarith

private theorem mul_length_le_sum {c : ℝ} {l : List ℝ} (h : ∀ z ∈ l, c ≤ z) :
    c * l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.sum_cons]
    have ha := h a List.mem_cons_self
    have ht := ih fun z hz ↦ h z (List.mem_cons_of_mem _ hz)
    linarith

/-- **Case (a), Property P2** (`main.tex:628-633`): when $S/4 < x \le S/3$, every feasible
non-$L$-bin has weight at most $7/6 \le 11/9$ under `weightCaseA S x`. -/
theorem case_a_nonLBin_weight_le {S x : ℝ} {n : ℕ} {size : Fin n → ℝ} {b : List (Fin n)}
    (hx1 : S / 4 < x)
    (hpos : ∀ i ∈ b, 0 < size i) (hcap : (b.map size).sum ≤ S) (hnotL : ¬ IsLBin S size b) :
    binWeight (weightCaseA S x) size b ≤ 7 / 6 := by
  set W := weightCaseA S x
  have hW0 : ∀ z, z < x → W.weight z = 0 := fun z hz ↦ by
    rw [weightCaseA_apply]; simp [hz]
  have hW_half : ∀ z, z ≤ S / 2 → W.weight z ≤ 1 / 2 := fun z hz ↦ by
    rw [weightCaseA_apply]; split_ifs <;> linarith
  have hW_third : ∀ z, z ≤ (S - x) / 2 → W.weight z ≤ 1 / 3 := fun z hz ↦ by
    rw [weightCaseA_apply]; split_ifs <;> linarith
  rw [binWeight_eq_sortedBinSizes_sum, ← filter_ge_weight_eq hW0]
  set t := (sortedBinSizes size b).filter (fun z ↦ @decide (x ≤ z) (Classical.propDecidable _))
  have ht_mem : ∀ z ∈ t, x ≤ z ∧ z ≤ S / 2 := by
    intro z hz
    simp only [t, List.mem_filter, @decide_eq_true_eq _ (Classical.propDecidable _)] at hz
    obtain ⟨i, hi, rfl⟩ := mem_sortedBinSizes_iff.mp hz.1
    refine ⟨hz.2, ?_⟩
    by_contra hgt
    exact hnotL (isLBin_iff.mpr ⟨i, hi, not_le.mp hgt⟩)
  have ht_sum : t.sum ≤ S := by
    have h1 := sum_filter_ge_le (x := x) (sortedBinSizes size b) (fun z hz ↦ by
      obtain ⟨i, hi, rfl⟩ := mem_sortedBinSizes_iff.mp hz
      exact le_of_lt (hpos i hi))
    rw [sortedBinSizes_sum] at h1
    exact h1.trans hcap
  have ht_len : t.length ≤ 3 := by
    by_contra hgt
    have h4 : (4 : ℝ) ≤ (t.length : ℝ) := by exact_mod_cast (show 4 ≤ t.length by omega)
    have hmul := mul_length_le_sum (c := x) (l := t) fun z hz ↦ (ht_mem z hz).1
    have hS_pos : 0 < S := by
      have h0 : 0 ≤ t.sum := sum_nonneg_of_mem_nonneg fun z hz ↦ by
        obtain ⟨i, hi, rfl⟩ := mem_sortedBinSizes_iff.mp (List.mem_of_mem_filter hz)
        exact le_of_lt (hpos i hi)
      have hge4x : 4 * x ≤ t.sum := by nlinarith
      linarith
    have hx_pos : 0 < x := by linarith
    nlinarith
  match t with
  | [] => norm_num
  | [z₁] =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h1 := hW_half z₁ (ht_mem z₁ (by simp)).2
    linarith
  | [z₁, z₂] =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h1 := hW_half z₁ (ht_mem z₁ (by simp)).2
    have h2 := hW_half z₂ (ht_mem z₂ (by simp)).2
    linarith
  | [z₁, z₂, z₃] =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hm1 := ht_mem z₁ (by simp)
    have hm2 := ht_mem z₂ (by simp)
    have hm3 := ht_mem z₃ (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at ht_sum
    have h1 := hW_half z₁ hm1.2
    have h2 := hW_half z₂ hm2.2
    have h3 := hW_half z₃ hm3.2
    by_cases c1 : z₁ ≤ (S - x) / 2
    · have hw1 := hW_third z₁ c1
      by_cases c2 : z₂ ≤ (S - x) / 2
      · have hw2 := hW_third z₂ c2; linarith
      · have c3 : z₃ ≤ (S - x) / 2 := by linarith
        have hw3 := hW_third z₃ c3; linarith
    · have c2 : z₂ ≤ (S - x) / 2 := by linarith
      have c3 : z₃ ≤ (S - x) / 2 := by linarith
      have hw2 := hW_third z₂ c2
      have hw3 := hW_third z₃ c3
      linarith
  | _ :: _ :: _ :: _ :: _ =>
    simp at ht_len

/-- **Case (a), Property P3** (`main.tex:634`): the largest item of every $L$-bin has weight $1$. -/
theorem case_a_lBin_first_weight {S x : ℝ} {n : ℕ} {size : Fin n → ℝ} {b : List (Fin n)}
    (hx0 : 0 < x) (hx2 : x ≤ S / 3) (hL : IsLBin S size b) :
    ithItemWeight (weightCaseA S x) size b 1 = 1 :=
  ithItemWeight_one_eq_one_of_lBin (weightCaseA S x) hL fun z hz ↦ by
    rw [weightCaseA_apply]
    have h1 : ¬ z < x := by linarith
    have h2 : ¬ z ≤ (S - x) / 2 := by linarith
    have h3 : ¬ z ≤ S / 2 := not_le.mpr hz
    simp [h1, h2, h3]

/-- **Case (a), Property P4** (`main.tex:635`): the third largest item of every feasible $L$-bin
has weight $0$ (hence $\le 2/9$). -/
theorem case_a_lBin_third_weight {S x : ℝ} {n : ℕ} {size : Fin n → ℝ} {b : List (Fin n)}
    (hx1 : S / 4 < x) (hpos : ∀ i ∈ b, 0 < size i) (hcap : (b.map size).sum ≤ S)
    (hL : IsLBin S size b) :
    ithItemWeight (weightCaseA S x) size b 3 = 0 := by
  rw [ithItemWeight_succ_eq]
  obtain ⟨z₁, rest, hsort, hz₁, hp, hsum, hpos'⟩ := lBin_sortedBinSizes_decomp hpos hcap hL
  rw [hsort]
  cases rest with
  | nil => rfl
  | cons z₂ rest₂ =>
    cases rest₂ with
    | nil => rfl
    | cons z₃ rest₃ =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
      have hz₃_lt : z₃ < x := by
        by_contra hge
        push Not at hge
        have hz₃₂ : z₃ ≤ z₂ :=
          (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 z₃ List.mem_cons_self
        have hrem : 0 ≤ rest₃.sum :=
          sum_nonneg_of_mem_nonneg fun y hy ↦ le_of_lt (hpos' y (by simp [hy]))
        simp only [List.sum_cons] at hsum
        linarith
      rw [weightCaseA_apply]
      simp [hz₃_lt]

/-! ## Case (b) OPT Weight Bounds (`main.tex:638-711`) -/

private theorem weightCaseB_le_of_le_half (x : ℝ) {S z : ℝ} (hz : z ≤ S / 2) :
    (weightCaseB S x).weight z ≤ 1 / 2 := by
  rw [weightCaseB_apply]; split_ifs <;> linarith

private theorem weightCaseB_le_of_le_sub_div_two {S x z : ℝ} (hz : z ≤ (S - x) / 2) :
    (weightCaseB S x).weight z ≤ 2 / 5 := by
  rw [weightCaseB_apply]; split_ifs <;> linarith

private theorem weightCaseB_le_of_le_third (x : ℝ) {S z : ℝ} (hz : z ≤ S / 3) :
    (weightCaseB S x).weight z ≤ 1 / 3 := by
  rw [weightCaseB_apply]; split_ifs <;> linarith

private theorem weightCaseB_le_of_le_sub_div_three {S x z : ℝ} (hz : z ≤ (S - x) / 3) :
    (weightCaseB S x).weight z ≤ 4 / 15 := by
  rw [weightCaseB_apply]; split_ifs <;> linarith

private theorem weightCaseB_le_of_le_quarter (x : ℝ) {S z : ℝ} (hz : z ≤ S / 4) :
    (weightCaseB S x).weight z ≤ 1 / 5 := by
  rw [weightCaseB_apply]; split_ifs <;> linarith

private theorem case_b_three_items_weight_le {S x z₁ z₂ z₃ : ℝ}
    (hx2 : x ≤ S / 5)
    (h1 : x ≤ z₁ ∧ z₁ ≤ S / 2) (_h2 : x ≤ z₂ ∧ z₂ ≤ S / 2) (h3 : x ≤ z₃ ∧ z₃ ≤ S / 2)
    (hord12 : z₂ ≤ z₁) (hord23 : z₃ ≤ z₂) (hsum : z₁ + z₂ + z₃ ≤ S) :
    (weightCaseB S x).weight z₁ + (weightCaseB S x).weight z₂ +
      (weightCaseB S x).weight z₃ ≤ 7 / 6 := by
  by_cases c1 : z₁ ≤ (S - x) / 2
  · have w1 := weightCaseB_le_of_le_sub_div_two c1
    have w2 := weightCaseB_le_of_le_sub_div_two (le_trans hord12 c1)
    have c3 : z₃ ≤ S / 3 := by linarith
    have w3 := weightCaseB_le_of_le_third x c3
    linarith
  · have w1 := weightCaseB_le_of_le_half x h1.2
    have c2 : z₂ ≤ (S - x) / 2 := by linarith
    have w2 := weightCaseB_le_of_le_sub_div_two c2
    by_cases c2' : z₂ ≤ S / 3
    · have w2' := weightCaseB_le_of_le_third x c2'
      have w3' := weightCaseB_le_of_le_third x (le_trans hord23 c2')
      linarith
    · have c3 : z₃ ≤ (S - x) / 3 := by linarith
      have w3 := weightCaseB_le_of_le_sub_div_three c3
      linarith

private theorem case_b_four_items_weight_le {S x z₁ z₂ z₃ z₄ : ℝ}
    (hx1 : 2 / 11 * S < x) (hx2 : x ≤ S / 5)
    (h1 : x ≤ z₁ ∧ z₁ ≤ S / 2) (h2 : x ≤ z₂ ∧ z₂ ≤ S / 2)
    (h3 : x ≤ z₃ ∧ z₃ ≤ S / 2) (h4 : x ≤ z₄ ∧ z₄ ≤ S / 2)
    (hord12 : z₂ ≤ z₁) (hord23 : z₃ ≤ z₂) (hord34 : z₄ ≤ z₃)
    (hsum : z₁ + z₂ + z₃ + z₄ ≤ S) :
    (weightCaseB S x).weight z₁ + (weightCaseB S x).weight z₂ +
      (weightCaseB S x).weight z₃ + (weightCaseB S x).weight z₄ ≤ 7 / 6 := by
  by_cases c1a : z₁ ≤ (S - x) / 2
  · by_cases c1b : z₁ ≤ S / 3
    · by_cases c1c : z₁ ≤ (S - x) / 3
      · have w1 := weightCaseB_le_of_le_sub_div_three c1c
        have w2 := weightCaseB_le_of_le_sub_div_three (le_trans hord12 c1c)
        have w3 := weightCaseB_le_of_le_sub_div_three (le_trans hord23 (le_trans hord12 c1c))
        have c4 : z₄ ≤ S / 4 := by linarith
        have w4 := weightCaseB_le_of_le_quarter x c4
        linarith
      · have w1 := weightCaseB_le_of_le_third x c1b
        have c3 : z₃ ≤ (S - x) / 3 := by linarith
        have c4 : z₄ ≤ S / 4 := by
          by_cases c2 : z₂ ≤ (S - x) / 3
          · linarith
          · linarith
        by_cases c2 : z₂ ≤ (S - x) / 3
        · have w2 := weightCaseB_le_of_le_sub_div_three c2
          have w3 := weightCaseB_le_of_le_sub_div_three c3
          have w4 := weightCaseB_le_of_le_quarter x c4
          linarith
        · have w2 := weightCaseB_le_of_le_third x (le_trans hord12 c1b)
          have w3 := weightCaseB_le_of_le_sub_div_three c3
          have w4 := weightCaseB_le_of_le_quarter x c4
          linarith
    · have w1 := weightCaseB_le_of_le_sub_div_two c1a
      have c2 : z₂ ≤ S / 3 := by linarith
      have c3 : z₃ ≤ S / 4 := by
        by_cases c2' : z₂ ≤ (S - x) / 3
        · linarith
        · linarith
      have w2 := weightCaseB_le_of_le_third x c2
      have w3 := weightCaseB_le_of_le_quarter x c3
      have w4 := weightCaseB_le_of_le_quarter x (le_trans hord34 c3)
      linarith
  · have w1 := weightCaseB_le_of_le_half x h1.2
    have c2 : z₂ ≤ S / 4 := by linarith
    have w2 := weightCaseB_le_of_le_quarter x c2
    have w3 := weightCaseB_le_of_le_quarter x (le_trans hord23 c2)
    have w4 := weightCaseB_le_of_le_quarter x (le_trans hord34 (le_trans hord23 c2))
    linarith

private theorem case_b_five_items_weight_le {S x z₁ z₂ z₃ z₄ z₅ : ℝ}
    (hx1 : 2 / 11 * S < x)
    (h1 : x ≤ z₁) (h2 : x ≤ z₂) (h3 : x ≤ z₃) (h4 : x ≤ z₄) (h5 : x ≤ z₅)
    (hord12 : z₂ ≤ z₁) (hord23 : z₃ ≤ z₂) (hord34 : z₄ ≤ z₃) (hord45 : z₅ ≤ z₄)
    (hsum : z₁ + z₂ + z₃ + z₄ + z₅ ≤ S) :
    (weightCaseB S x).weight z₁ + (weightCaseB S x).weight z₂ +
      (weightCaseB S x).weight z₃ + (weightCaseB S x).weight z₄ +
      (weightCaseB S x).weight z₅ ≤ 7 / 6 := by
  have c1 : z₁ ≤ (S - x) / 3 := by linarith
  have c2 : z₂ ≤ S / 4 := by linarith
  have w1 := weightCaseB_le_of_le_sub_div_three c1
  have w2 := weightCaseB_le_of_le_quarter x c2
  have w3 := weightCaseB_le_of_le_quarter x (le_trans hord23 c2)
  have w4 := weightCaseB_le_of_le_quarter x (le_trans hord34 (le_trans hord23 c2))
  have w5 := weightCaseB_le_of_le_quarter x (le_trans hord45 (le_trans hord34 (le_trans hord23 c2)))
  linarith

/-- **Case (b), Property P2** (`main.tex:676-711`): when $\frac{2}{11}S < x \le S/5$, every
feasible non-$L$-bin has weight at most $7/6 \le 71/60 \le 11/9$ under `weightCaseB S x`. -/
theorem case_b_nonLBin_weight_le {S x : ℝ} {n : ℕ} {size : Fin n → ℝ} {b : List (Fin n)}
    (hx1 : 2 / 11 * S < x) (hx2 : x ≤ S / 5)
    (hpos : ∀ i ∈ b, 0 < size i) (hcap : (b.map size).sum ≤ S) (hnotL : ¬ IsLBin S size b) :
    binWeight (weightCaseB S x) size b ≤ 7 / 6 := by
  set W := weightCaseB S x
  have hW0 : ∀ z, z < x → W.weight z = 0 := fun z hz ↦ by
    rw [weightCaseB_apply]; simp [hz]
  rw [binWeight_eq_sortedBinSizes_sum, ← filter_ge_weight_eq hW0]
  set t := (sortedBinSizes size b).filter (fun z ↦ @decide (x ≤ z) (Classical.propDecidable _))
  have ht_pair : t.Pairwise (fun a c ↦ c ≤ a) :=
    (sortedBinSizes_pairwise size b).filter _
  have ht_mem : ∀ z ∈ t, x ≤ z ∧ z ≤ S / 2 := by
    intro z hz
    simp only [t, List.mem_filter, @decide_eq_true_eq _ (Classical.propDecidable _)] at hz
    obtain ⟨i, hi, rfl⟩ := mem_sortedBinSizes_iff.mp hz.1
    refine ⟨hz.2, ?_⟩
    by_contra hgt
    exact hnotL (isLBin_iff.mpr ⟨i, hi, not_le.mp hgt⟩)
  have ht_sum : t.sum ≤ S := by
    have h1 := sum_filter_ge_le (x := x) (sortedBinSizes size b) (fun z hz ↦ by
      obtain ⟨i, hi, rfl⟩ := mem_sortedBinSizes_iff.mp hz
      exact le_of_lt (hpos i hi))
    rw [sortedBinSizes_sum] at h1
    exact h1.trans hcap
  have ht_len : t.length ≤ 5 := by
    by_contra hgt
    have h6 : (6 : ℝ) ≤ (t.length : ℝ) := by exact_mod_cast (show 6 ≤ t.length by omega)
    have hmul := mul_length_le_sum (c := x) (l := t) fun z hz ↦ (ht_mem z hz).1
    have hS_pos : 0 < S := by
      have h0 : 0 ≤ t.sum := sum_nonneg_of_mem_nonneg fun z hz ↦ by
        obtain ⟨i, hi, rfl⟩ := mem_sortedBinSizes_iff.mp (List.mem_of_mem_filter hz)
        exact le_of_lt (hpos i hi)
      linarith
    have hx_pos : 0 < x := by linarith
    nlinarith
  match t with
  | [] => norm_num
  | [z₁] =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h1 := weightCaseB_le_of_le_half x (ht_mem z₁ (by simp)).2
    linarith
  | [z₁, z₂] =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h1 := weightCaseB_le_of_le_half x (ht_mem z₁ (by simp)).2
    have h2 := weightCaseB_le_of_le_half x (ht_mem z₂ (by simp)).2
    linarith
  | [z₁, z₂, z₃] =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    simp only [List.sum_cons, List.sum_nil, add_zero] at ht_sum
    have h12 : z₂ ≤ z₁ := (List.pairwise_cons.mp ht_pair).1 z₂ List.mem_cons_self
    have h23 : z₃ ≤ z₂ :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp ht_pair).2).1 z₃ List.mem_cons_self
    have hsum3 : z₁ + z₂ + z₃ ≤ S := by linarith
    have hres := case_b_three_items_weight_le hx2 (ht_mem z₁ (by simp)) (ht_mem z₂ (by simp))
      (ht_mem z₃ (by simp)) h12 h23 hsum3
    linarith
  | [z₁, z₂, z₃, z₄] =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    simp only [List.sum_cons, List.sum_nil, add_zero] at ht_sum
    have hp1 := List.pairwise_cons.mp ht_pair
    have hp2 := List.pairwise_cons.mp hp1.2
    have hp3 := List.pairwise_cons.mp hp2.2
    have h12 : z₂ ≤ z₁ := hp1.1 z₂ List.mem_cons_self
    have h23 : z₃ ≤ z₂ := hp2.1 z₃ List.mem_cons_self
    have h34 : z₄ ≤ z₃ := hp3.1 z₄ List.mem_cons_self
    have hsum4 : z₁ + z₂ + z₃ + z₄ ≤ S := by linarith
    have hres := case_b_four_items_weight_le hx1 hx2 (ht_mem z₁ (by simp))
      (ht_mem z₂ (by simp)) (ht_mem z₃ (by simp)) (ht_mem z₄ (by simp))
      h12 h23 h34 hsum4
    linarith
  | [z₁, z₂, z₃, z₄, z₅] =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    simp only [List.sum_cons, List.sum_nil, add_zero] at ht_sum
    have hp1 := List.pairwise_cons.mp ht_pair
    have hp2 := List.pairwise_cons.mp hp1.2
    have hp3 := List.pairwise_cons.mp hp2.2
    have hp4 := List.pairwise_cons.mp hp3.2
    have h12 : z₂ ≤ z₁ := hp1.1 z₂ List.mem_cons_self
    have h23 : z₃ ≤ z₂ := hp2.1 z₃ List.mem_cons_self
    have h34 : z₄ ≤ z₃ := hp3.1 z₄ List.mem_cons_self
    have h45 : z₅ ≤ z₄ := hp4.1 z₅ List.mem_cons_self
    have hsum5 : z₁ + z₂ + z₃ + z₄ + z₅ ≤ S := by linarith
    have hres := case_b_five_items_weight_le hx1 (ht_mem z₁ (by simp)).1
      (ht_mem z₂ (by simp)).1 (ht_mem z₃ (by simp)).1 (ht_mem z₄ (by simp)).1
      (ht_mem z₅ (by simp)).1 h12 h23 h34 h45 hsum5
    linarith
  | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at ht_len

/-- **Case (b), Property P3** (`main.tex:712`): the largest item of every $L$-bin has weight $1$. -/
theorem case_b_lBin_first_weight {S x : ℝ} {n : ℕ} {size : Fin n → ℝ} {b : List (Fin n)}
    (hx0 : 0 < x) (hx2 : x ≤ S / 5) (hL : IsLBin S size b) :
    ithItemWeight (weightCaseB S x) size b 1 = 1 :=
  ithItemWeight_one_eq_one_of_lBin (weightCaseB S x) hL fun z hz ↦ by
    rw [weightCaseB_apply]
    have h1 : ¬ z < x := by linarith
    have h2 : ¬ z ≤ S / 4 := by linarith
    have h3 : ¬ z ≤ (S - x) / 3 := by linarith
    have h4 : ¬ z ≤ S / 3 := by linarith
    have h5 : ¬ z ≤ (S - x) / 2 := by linarith
    have h6 : ¬ z ≤ S / 2 := not_le.mpr hz
    simp [h1, h2, h3, h4, h5, h6]

/-- **Case (b), Property P4** (`main.tex:713`): the third largest item of every feasible $L$-bin
has weight at most $1/5 \le 2/9$. -/
theorem case_b_lBin_third_weight {S x : ℝ} {n : ℕ} {size : Fin n → ℝ} {b : List (Fin n)}
    (hpos : ∀ i ∈ b, 0 < size i) (hcap : (b.map size).sum ≤ S) (hL : IsLBin S size b) :
    ithItemWeight (weightCaseB S x) size b 3 ≤ 1 / 5 := by
  rw [ithItemWeight_succ_eq]
  obtain ⟨z₁, rest, hsort, hz₁, hp, hsum, hpos'⟩ := lBin_sortedBinSizes_decomp hpos hcap hL
  rw [hsort]
  cases rest with
  | nil => norm_num
  | cons z₂ rest₂ =>
    cases rest₂ with
    | nil => norm_num
    | cons z₃ rest₃ =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
      have hz₃_le : z₃ ≤ S / 4 := by
        by_contra hgt
        push Not at hgt
        have hz₃₂ : z₃ ≤ z₂ :=
          (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 z₃ List.mem_cons_self
        have hrem : 0 ≤ rest₃.sum :=
          sum_nonneg_of_mem_nonneg fun y hy ↦ le_of_lt (hpos' y (by simp [hy]))
        simp only [List.sum_cons] at hsum
        linarith
      exact weightCaseB_le_of_le_quarter x hz₃_le

end Papers.arxiv_2607_10731
