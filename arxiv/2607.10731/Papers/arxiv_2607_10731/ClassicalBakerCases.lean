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
public import Papers.arxiv_2607_10731.WeightingFramework
public import Papers.arxiv_2607_10731.ClassicalBakerLemma

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Classical $q = 1$ (Baker 1985) Proofs of Cases (A3), (a), and (b)

Completes the $q = 1$ (classical First-Fit Decreasing) specializations of `arXiv:2607.10731` using
the $q = 1$ Baker Lemma 1 (`lemma_3_1_1_q_eq_one`), the master weighting bound
(`master_weighting_bound`), and the unified region-exception lemma
(`at_most_one_incomplete_region_bin`):

- **Case (A3) at $q = 1$** (`case_A3_q_eq_one`, `main.tex:531-565`):
  $S / 3 < x \le S / 2 \implies \mathsf{FFDq}(D_1) \le \frac{11}{9}\mathsf{OPT}(D_1) + 3$
  (via `weightHalf`).
- **Case (a) at $q = 1$** (`case_a_q_eq_one`, `main.tex:610-636`):
  $S / 4 < x \le S / 3 \implies \mathsf{FFDq}(D_1) \le \frac{11}{9}\mathsf{OPT}(D_1) + 3$
  (via `weightCaseA`).
- **Case (b) at $q = 1$** (`case_b_q_eq_one`, `main.tex:638-713`):
  $\frac{2}{11}S < x \le S / 5$ with no item in $((S - x)/4, S/4] \implies
  \mathsf{FFDq}(D_1) \le \frac{11}{9}\mathsf{OPT}(D_1) + 3$ (via `weightCaseB`).
-/

public section

namespace Papers.arxiv_2607_10731

open scoped List

/-! ## Unified Region-Exception Lemma and Deficit Helpers -/

private theorem sum_nonneg_of_pos' {n : ℕ} {size : Fin n → ℝ} (hpos : ∀ i, 0 < size i)
    (b : List (Fin n)) : 0 ≤ (b.map size).sum := by
  induction b with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [hpos a]

/-- **Unified $q = 1$ FFD transition-bin bound**: for any interval `(lo, hi]` with `k * hi ≤ S`,
at most ONE bin of $\mathsf{FFDq}(D'_1)$ starts with an item in `(lo, hi]` while containing
strictly fewer than `k` items $> \mathrm{lo}$. -/
private theorem at_most_one_incomplete_region_bin (inst : QBPInstance) (hD : 0 < inst.numItems)
    {lo hi : ℝ} {k : ℕ} (hk : (k : ℝ) * hi ≤ inst.cap) :
    let ffd := ffdqPackSub inst 1 hD (le_refl 1)
    let _ := Classical.propDecidable
    (ffd.filter (fun b ↦
      decide (∃ hne : b ≠ [], lo < inst.size (b.head hne) ∧ inst.size (b.head hne) ≤ hi ∧
        (b.filter (fun i ↦ decide (lo < inst.size i))).length < k))).length ≤ 1 := by
  let ffd := ffdqPackSub inst 1 hD (le_refl 1)
  let P : List (Fin inst.numItems) → Prop := fun b ↦
    ∃ hne : b ≠ [], lo < inst.size (b.head hne) ∧ inst.size (b.head hne) ≤ hi ∧
      (b.filter (fun i ↦ @decide (lo < inst.size i) (Classical.propDecidable _))).length < k
  have hno_two : ∀ i j (hi_lt : i < ffd.length) (hj_lt : j < ffd.length), i < j →
      P (ffd[i]'hi_lt) → P (ffd[j]'hj_lt) → False := by
    intro i j hi_lt hj_lt hij hPi hPj
    obtain ⟨hnei, _, hhi_i, hcnt_i⟩ := hPi
    obtain ⟨hnej, hlo_j, hhi_j, _⟩ := hPj
    let a := (ffd[j]'hj_lt).head hnej
    have ha_in : a ∈ ffd[j]'hj_lt := List.head_mem hnej
    have hblk := ffdqPackRealStream_earlier_blocks_item inst.size_pos
      (subinstanceStream_one_nodup inst hD) (subinstanceStream_one_sorted inst hD)
      hij (by simpa [ffd, ffdqPackSub_eq_realStream] using hj_lt) a
      (by simpa [ffd, ffdqPackSub_eq_realStream] using ha_in)
    have hbi_mem : ffd[i]'hi_lt ∈
        ffdqPackRealStream inst.cap inst.size (subinstanceStream inst 1 hD (le_refl 1)) := by
      rw [← ffdqPackSub_eq_realStream]; exact List.getElem_mem hi_lt
    have hpw_i := bin_pairwise_of_ffdqPackRealStream (S := inst.cap)
      (subinstanceStream_one_sorted inst hD) (ffd[i]'hi_lt) hbi_mem
    have hall_le_hi : ∀ z ∈ ffd[i]'hi_lt, inst.size z ≤ hi := by
      intro z hz
      cases hbi : ffd[i]'hi_lt with
      | nil => exact absurd hbi hnei
      | cons h0 t0 =>
        rw [hbi] at hz hpw_i
        have hh0_le : inst.size h0 ≤ hi := by simpa [hbi] using hhi_i
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hh0_le
        · exact le_trans ((List.pairwise_cons.mp hpw_i).1 z hz') hh0_le
    let pref := (ffd[i]'hi_lt).filter
      (fun z ↦ @decide (inst.size a ≤ inst.size z) (Classical.propDecidable _))
    have hpref_len : pref.length ≤ k - 1 := by
      have hle_filt : ∀ l : List (Fin inst.numItems),
          (l.filter
            (fun z ↦ @decide (inst.size a ≤ inst.size z) (Classical.propDecidable _))).length ≤
          (l.filter (fun z ↦ @decide (lo < inst.size z) (Classical.propDecidable _))).length := by
        intro l
        induction l with
        | nil => simp
        | cons x t ih =>
          by_cases h1 : inst.size a ≤ inst.size x
          · have h2 : lo < inst.size x := lt_of_lt_of_le hlo_j h1
            simp [h1, h2]; omega
          · by_cases h2 : lo < inst.size x <;> simp [h1, h2] <;> omega
      have h1 := hle_filt (ffd[i]'hi_lt)
      dsimp only [pref]
      omega
    have hpref_sum : (pref.map inst.size).sum ≤ ((k - 1 : ℕ) : ℝ) * hi := by
      have haux : ∀ l : List (Fin inst.numItems), (∀ z ∈ l, inst.size z ≤ hi) →
          (l.map inst.size).sum ≤ (l.length : ℝ) * hi := by
        intro l hl
        induction l with
        | nil => simp
        | cons x t ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have hx := hl x List.mem_cons_self
          have ht := ih fun z hz ↦ hl z (List.mem_cons_of_mem _ hz)
          linarith
      have h1 := haux pref (fun z hz ↦ hall_le_hi z (List.mem_of_mem_filter hz))
      have hhi_nn : 0 ≤ hi := le_trans (le_of_lt (inst.size_pos a)) hhi_j
      have hlen_R : (pref.length : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hpref_len
      nlinarith
    have hk_pos : 1 ≤ k := by omega
    have hcast_k : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel hk_pos)
    have hblk' : inst.cap < (pref.map inst.size).sum + inst.size a := by
      simpa [ffd, ffdqPackSub_eq_realStream, pref] using hblk
    have ha_le_hi : inst.size a ≤ hi := hhi_j
    have hk_eq : ((k - 1 : ℕ) : ℝ) * hi + hi = (k : ℝ) * hi := by rw [← hcast_k]; ring
    linarith
  have hlen_filter_le_one : ∀ (l : List (List (Fin inst.numItems)))
      (q : List (Fin inst.numItems) → Bool),
      (∀ i j (hi : i < l.length) (hj : j < l.length), i < j →
        q (l[i]'hi) = true → q (l[j]'hj) = true → False) →
      (l.filter q).length ≤ 1 := by
    intro l q huniq
    induction l with
    | nil => simp
    | cons b bs ih =>
      by_cases hb : q b = true
      · have hrest : bs.filter q = [] := by
          rw [List.filter_eq_nil_iff]
          intro c hc
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
          cases hqc : q (bs[j]'hj) with
          | false => simp
          | true =>
            exact absurd (huniq 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj)
              (Nat.zero_lt_succ j) hb hqc) id
        simp [hb, hrest]
      · have hbf : q b = false := Bool.eq_false_iff.mpr hb
        simp only [List.filter_cons, hbf, Bool.false_eq_true, ↓reduceIte]
        exact ih fun i j hi hj hij h1 h2 ↦
          huniq (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
            (Nat.succ_lt_succ hij) h1 h2
  exact hlen_filter_le_one ffd (fun b ↦ @decide (P b) (Classical.propDecidable _))
    fun i j hi hj hij h1 h2 ↦
      hno_two i j hi hj hij (@of_decide_eq_true _ (Classical.propDecidable _) h1)
        (@of_decide_eq_true _ (Classical.propDecidable _) h2)

private noncomputable def binContrib (W : WeightingFunction) (S : ℝ) {n : ℕ}
    (size : Fin n → ℝ) (b : List (Fin n)) : ℝ :=
  let _ := Classical.propDecidable
  if IsLBin S size b then
    binWeight W size b - ithItemWeight W size b 2 - ithItemWeight W size b 3
  else binWeight W size b

private theorem wBar_eq_sum_contrib (W : WeightingFunction) (S : ℝ) {n : ℕ}
    (size : Fin n → ℝ) (bins : List (List (Fin n))) :
    wBar W S size bins = (bins.map (binContrib W S size)).sum := by
  rw [wBar_eq]
  induction bins with
  | nil => simp
  | cons b bs ih =>
    by_cases hL : IsLBin S size b
    · rw [binsWeight_cons, lBins_cons_of_isLBin hL, totalIthWeight_cons, totalIthWeight_cons,
        List.map_cons, List.sum_cons]
      simp only [binContrib, hL, ↓reduceIte]
      linarith
    · rw [binsWeight_cons, lBins_cons_of_not_isLBin hL, List.map_cons, List.sum_cons]
      simp only [binContrib, hL, ↓reduceIte]
      linarith

private theorem lBin_contrib_eq_one_of_gt_sixth (W : WeightingFunction) {S x : ℝ} {n : ℕ}
    {size : Fin n → ℝ} {b : List (Fin n)} (hpos : ∀ i ∈ b, 0 < size i)
    (hcap : (b.map size).sum ≤ S) (hL : IsLBin S size b) (hx : S / 6 < x)
    (hW0 : ∀ z, z < x → W.weight z = 0) (hW1 : ∀ z, S / 2 < z → W.weight z = 1) :
    binWeight W size b - ithItemWeight W size b 2 - ithItemWeight W size b 3 = 1 := by
  have h3 := binWeight_eq_sum_three_of_lBin W hpos hcap hL hx hW0
  have h1 := ithItemWeight_one_eq_one_of_lBin W hL hW1
  linarith

private theorem sum_ge_length_sub_deficits {α : Type*} (f : α → ℝ) (l : List α) :
    (l.length : ℝ) - (l.map (fun a ↦ max (1 - f a) 0)).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
    have h1 : 1 - f a ≤ max (1 - f a) 0 := le_max_left _ _
    linarith

private theorem sum_deficit_le_of_filter {α : Type*} (f : α → ℝ) (p : α → Bool) (c : ℝ)
    (hc : 0 ≤ c) (l : List α)
    (hgood : ∀ a ∈ l, p a = false → 1 ≤ f a)
    (hbad : ∀ a ∈ l, p a = true → 1 - c ≤ f a) :
    (l.map (fun a ↦ max (1 - f a) 0)).sum ≤ c * ((l.filter p).length : ℝ) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    have ht := ih (fun x hx ↦ hgood x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ hbad x (List.mem_cons_of_mem _ hx))
    cases hp : p a with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hg := hgood a List.mem_cons_self hp
      have hm : max (1 - f a) 0 = 0 := max_eq_right (by linarith)
      linarith
    | true =>
      simp only [↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hb := hbad a List.mem_cons_self hp
      have hm : max (1 - f a) 0 ≤ c := max_le (by linarith) hc
      linarith

private theorem sum_ge_mul_length_of_ge {n : ℕ} {size : Fin n → ℝ} {W : WeightingFunction}
    {c : ℝ} {b : List (Fin n)} (h : ∀ i ∈ b, c ≤ W.weight (size i)) :
    (b.length : ℝ) * c ≤ binWeight W size b := by
  induction b with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, binWeight_cons]
    linarith [h a List.mem_cons_self, ih fun i hi ↦ h i (List.mem_cons_of_mem _ hi)]

private theorem binWeight_ge_of_filter_count {n : ℕ} {size : Fin n → ℝ} {W : WeightingFunction}
    {p : Fin n → Bool} {c₁ c₂ : ℝ} {b : List (Fin n)}
    (h1 : ∀ i ∈ b, p i = true → c₁ ≤ W.weight (size i))
    (h2 : ∀ i ∈ b, c₂ ≤ W.weight (size i)) :
    ((b.filter p).length : ℝ) * c₁ + ((b.length - (b.filter p).length : ℕ) : ℝ) * c₂ ≤
      binWeight W size b := by
  induction b with
  | nil => simp
  | cons a t ih =>
    have ht := ih (fun i hi ↦ h1 i (List.mem_cons_of_mem _ hi))
      (fun i hi ↦ h2 i (List.mem_cons_of_mem _ hi))
    have hfl : (t.filter p).length ≤ t.length := List.length_filter_le _ _
    cases hp : p a with
    | true =>
      simp only [List.filter_cons, hp, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one,
        Nat.succ_sub_succ_eq_sub, binWeight_cons]
      linarith [h1 a List.mem_cons_self hp]
    | false =>
      simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.length_cons,
        binWeight_cons]
      have hsub : t.length + 1 - (t.filter p).length = (t.length - (t.filter p).length) + 1 := by
        omega
      rw [hsub]
      push_cast
      linarith [h2 a List.mem_cons_self]

private theorem subinstanceStream_one_ne_nil (inst : QBPInstance) (hD : 0 < inst.numItems) :
    subinstanceStream inst 1 hD (le_refl 1) ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  rw [subinstanceStream_one_eq, List.length_take, List.length_finRange, List.length_nil] at hlen
  omega

private theorem ffdqPackSub_one_ne_nil (inst : QBPInstance) (hD : 0 < inst.numItems) :
    ffdqPackSub inst 1 hD (le_refl 1) ≠ [] := by
  rw [ffdqPackSub_eq_realStream]
  exact ffdqPackRealStream_ne_nil (subinstanceStream_one_ne_nil inst hD)

private theorem wBar_ge_length_sub_three_of_dropLast (inst : QBPInstance) (hD : 0 < inst.numItems)
    (W : WeightingFunction)
    (hx : inst.cap / 6 < lastBinFirstSize inst 1 hD (le_refl 1))
    (hW0 : ∀ z, z < lastBinFirstSize inst 1 hD (le_refl 1) → W.weight z = 0)
    (hW1 : ∀ z, inst.cap / 2 < z → W.weight z = 1)
    (hdrop :
      let ffd := ffdqPackSub inst 1 hD (le_refl 1)
      (ffd.dropLast.length : ℝ) - 2 ≤ (ffd.dropLast.map (binContrib W inst.cap inst.size)).sum) :
    ((ffdqPackSub inst 1 hD (le_refl 1)).length : ℝ) - 3 * (1 : ℕ) ≤
      wBar W inst.cap inst.size (ffdqPackSub inst 1 hD (le_refl 1)) := by
  let ffd := ffdqPackSub inst 1 hD (le_refl 1)
  have hffd_valid :
      IsQBPPacking inst.cap inst.size (subinstanceStream inst 1 hD (le_refl 1)) ffd := by
    dsimp only [ffd]
    rw [ffdqPackSub_eq_realStream]
    exact isQBPPacking_ffdqPackRealStream fun i _ ↦ inst.size_le i
  have hffd_ne : ffd ≠ [] := ffdqPackSub_one_ne_nil inst hD
  have hsplit : ffd = ffd.dropLast ++ [ffd.getLast hffd_ne] :=
    (List.dropLast_append_getLast hffd_ne).symm
  have hlast_nn : 0 ≤ binContrib W inst.cap inst.size (ffd.getLast hffd_ne) := by
    by_cases hL : IsLBin inst.cap inst.size (ffd.getLast hffd_ne)
    · simp only [binContrib, hL, ↓reduceIte]
      rw [lBin_contrib_eq_one_of_gt_sixth W (fun i _ ↦ inst.size_pos i)
        (hffd_valid.sum_le _ (List.getLast_mem hffd_ne)) hL hx hW0 hW1]
      norm_num
    · simp only [binContrib, hL, ↓reduceIte]
      exact binWeight_nonneg W inst.size _
  have hwbar_eq : wBar W inst.cap inst.size ffd =
      (ffd.dropLast.map (binContrib W inst.cap inst.size)).sum +
        binContrib W inst.cap inst.size (ffd.getLast hffd_ne) := by
    rw [wBar_eq_sum_contrib]
    conv_lhs => rw [hsplit, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
  have hlen_eq : (ffd.length : ℝ) = (ffd.dropLast.length : ℝ) + 1 := by
    have h := congrArg List.length hsplit
    simp only [List.length_append, List.length_singleton] at h
    exact_mod_cast h
  change (ffd.length : ℝ) - 3 * (1 : ℕ) ≤ wBar W inst.cap inst.size ffd
  have hdrop' : (ffd.dropLast.length : ℝ) - 2 ≤
      (ffd.dropLast.map (binContrib W inst.cap inst.size)).sum := hdrop
  rw [hwbar_eq]
  simp only [Nat.cast_one]
  linarith

private theorem baker_q1_bound_of_weights (inst : QBPInstance) (hD : 0 < inst.numItems)
    (W : WeightingFunction)
    (hx : inst.cap / 6 < lastBinFirstSize inst 1 hD (le_refl 1))
    (hW0 : ∀ z, z < lastBinFirstSize inst 1 hD (le_refl 1) → W.weight z = 0)
    (hP1 : ((ffdqPackSub inst 1 hD (le_refl 1)).length : ℝ) - 3 * (1 : ℕ) ≤
      wBar W inst.cap inst.size (ffdqPackSub inst 1 hD (le_refl 1)))
    (hP2 : ∀ (opt : List (List (Fin inst.numItems))),
      IsQBPPacking inst.cap inst.size (subinstanceStream inst 1 hD (le_refl 1)) opt →
      ∀ b ∈ nonLBins inst.cap inst.size opt, binWeight W inst.size b ≤ 11 / 9)
    (hP4 : ∀ (opt : List (List (Fin inst.numItems))),
      IsQBPPacking inst.cap inst.size (subinstanceStream inst 1 hD (le_refl 1)) opt →
      ∀ b ∈ lBins inst.cap inst.size opt, ithItemWeight W inst.size b 3 ≤ 2 / 9) :
    (ffdqBins inst 1 : ℝ) ≤
      (11 / 9 : ℝ) * (optBins inst.cap inst.size (qCopies inst.numItems 1) : ℝ) + 3 := by
  let stream := subinstanceStream inst 1 hD (le_refl 1)
  have hffd_valid :
      IsQBPPacking inst.cap inst.size stream (ffdqPackSub inst 1 hD (le_refl 1)) := by
    rw [ffdqPackSub_eq_realStream]
    exact isQBPPacking_ffdqPackRealStream fun i _ ↦ inst.size_le i
  obtain ⟨opt, hopt_opt⟩ := exists_optimal_packing (S := inst.cap) (size := inst.size)
    (stream := stream) (fun i _ ↦ inst.size_le i)
  obtain ⟨hopt, hopt_len⟩ := isOptimalQBPPacking_iff.mp hopt_opt
  have hP5 := lemma_3_1_1_q_eq_one inst hD hx opt hopt W
  have hbound := master_weighting_bound 1 inst.size_pos hx hffd_valid hopt W hW0
    hP1 (hP2 opt hopt) (hP4 opt hopt) hP5
  have hprop := proposition_3_1_same_ffdq_packing inst 1 hD (le_refl 1)
  have hopt_le : (optBins inst.cap inst.size stream : ℝ) ≤
      (optBins inst.cap inst.size (qCopies inst.numItems 1) : ℝ) := by
    exact_mod_cast optBins_subinstance_le inst 1 hD (le_refl 1)
  rw [← hprop, ffdqBinsSub_eq_length]
  rw [hopt_len] at hbound
  simp only [Nat.cast_one, mul_one] at hbound
  linarith

/-! ## 1. Case (A3) at $q = 1$ (`main.tex:531-565`, via `weightHalf`) -/

/-- **Proposition 3.1.1, Case (A3) at $q = 1$** (`main.tex:531-565`, Baker 1985):
when $q = 1$ and $S / 3 < x \le S / 2$, using `weightHalf S x`,
$\mathsf{FFDq}(D_1) = \mathsf{FFDq}(D'_1) \le \frac{11}{9}\mathsf{OPT}(D'_1) + 3 \le
\frac{11}{9}\mathsf{OPT}(D_1) + 3$. -/
theorem case_A3_q_eq_one (inst : QBPInstance) (hD : 0 < inst.numItems)
    (hx1 : inst.cap / 3 < lastBinFirstSize inst 1 hD (le_refl 1))
    (hx2 : lastBinFirstSize inst 1 hD (le_refl 1) ≤ inst.cap / 2) :
    (ffdqBins inst 1 : ℝ) ≤
      (11 / 9 : ℝ) * (optBins inst.cap inst.size (qCopies inst.numItems 1) : ℝ) + 3 := by
  let x := lastBinFirstSize inst 1 hD (le_refl 1)
  let W := weightHalf inst.cap x
  let stream := subinstanceStream inst 1 hD (le_refl 1)
  let ffd := ffdqPackSub inst 1 hD (le_refl 1)
  have hS : 0 < inst.cap := inst.cap_pos
  have hffd_valid : IsQBPPacking inst.cap inst.size stream ffd := by
    dsimp only [ffd, stream]
    rw [ffdqPackSub_eq_realStream]
    exact isQBPPacking_ffdqPackRealStream fun i _ ↦ inst.size_le i
  have hW0 : ∀ z, z < x → W.weight z = 0 := fun z hz ↦ by rw [weightHalf_apply]; simp [hz]
  have hW1 : ∀ z, inst.cap / 2 < z → W.weight z = 1 := fun z hz ↦ by
    rw [weightHalf_apply]
    have h1 : ¬ z < x := by linarith
    have h2 : ¬ z ≤ inst.cap / 2 := not_le.mpr hz
    simp [h1, h2]
  have hWhalf : ∀ z, x ≤ z → z ≤ inst.cap / 2 → W.weight z = 1 / 2 := fun z h1 h2 ↦ by
    rw [weightHalf_apply]; simp [not_lt.mpr h1, h2]
  have hP1 : (ffd.length : ℝ) - 3 * (1 : ℕ) ≤ wBar W inst.cap inst.size ffd := by
    apply wBar_ge_length_sub_three_of_dropLast inst hD W (by linarith) hW0 hW1
    let contrib := binContrib W inst.cap inst.size
    have hdrop_ge : ∀ b ∈ ffd.dropLast, (1 : ℝ) ≤ contrib b := by
      intro b hb
      have hb_in : b ∈ ffd := List.dropLast_subset ffd hb
      by_cases hL : IsLBin inst.cap inst.size b
      · simp only [contrib, binContrib, hL, ↓reduceIte]
        rw [lBin_contrib_eq_one_of_gt_sixth W (fun i _ ↦ inst.size_pos i)
          (hffd_valid.sum_le b hb_in) hL (by linarith) hW0 hW1]
      · simp only [contrib, binContrib, hL, ↓reduceIte]
        have hload := dropLast_load_gt_sub_x_q1 inst hD b hb
        have hall_half : ∀ i ∈ b, W.weight (inst.size i) = 1 / 2 := fun i hi ↦ by
          have hi_s : i ∈ stream := hffd_valid.perm.subset (List.mem_flatten.mpr ⟨b, hb_in, hi⟩)
          have hge : x ≤ inst.size i := size_ge_x_of_mem_subOne inst hD hi_s
          have hle : inst.size i ≤ inst.cap / 2 := by
            by_contra hgt; exact hL (isLBin_iff.mpr ⟨i, hi, not_le.mp hgt⟩)
          exact hWhalf _ hge hle
        cases b with
        | nil => simp at hload; linarith
        | cons i₁ t =>
          cases t with
          | nil =>
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hload
            have hle : inst.size i₁ ≤ inst.cap / 2 := by
              by_contra hgt; exact hL (isLBin_iff.mpr ⟨i₁, List.mem_cons_self, not_le.mp hgt⟩)
            linarith
          | cons i₂ rest =>
            simp only [binWeight_cons]
            have h1 := hall_half i₁ List.mem_cons_self
            have h2 := hall_half i₂ (List.mem_cons_of_mem _ List.mem_cons_self)
            have hr := binWeight_nonneg W inst.size rest
            linarith
    have hsum_drop : (ffd.dropLast.length : ℝ) ≤ (ffd.dropLast.map contrib).sum := by
      have haux : ∀ (l : List (List (Fin inst.numItems))),
          (∀ b ∈ l, (1 : ℝ) ≤ contrib b) → (l.length : ℝ) ≤ (l.map contrib).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
          linarith [hl a List.mem_cons_self, ih fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)]
      exact haux ffd.dropLast hdrop_ge
    change (ffd.dropLast.length : ℝ) - 2 ≤ (ffd.dropLast.map contrib).sum
    linarith
  apply baker_q1_bound_of_weights inst hD W (by linarith) hW0 hP1
  · intro opt hopt b hb
    obtain ⟨hb_opt, hnotL⟩ := mem_nonLBins_iff.mp hb
    have hle_half : ∀ i ∈ b, W.weight (inst.size i) ≤ 1 / 2 := fun i hi ↦ by
      have hle : inst.size i ≤ inst.cap / 2 := by
        by_contra hgt; exact hnotL (isLBin_iff.mpr ⟨i, hi, not_le.mp hgt⟩)
      rw [weightHalf_apply]; split_ifs <;> linarith
    have hlen_le2 : b.length ≤ 2 := by
      by_contra hgt
      match b with
      | [] => simp at hgt
      | [_] => simp at hgt
      | [_, _] => simp at hgt
      | i₁ :: i₂ :: i₃ :: rest =>
        have h1 := size_ge_x_of_mem_subOne inst hD
          (hopt.perm.subset (List.mem_flatten.mpr ⟨_, hb_opt, List.mem_cons_self⟩))
        have h2 := size_ge_x_of_mem_subOne inst hD
          (hopt.perm.subset (List.mem_flatten.mpr ⟨_, hb_opt,
            List.mem_cons_of_mem _ List.mem_cons_self⟩))
        have h3 := size_ge_x_of_mem_subOne inst hD
          (hopt.perm.subset (List.mem_flatten.mpr ⟨_, hb_opt,
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩))
        have hcap := hopt.sum_le _ hb_opt
        have hrem := sum_nonneg_of_pos' inst.size_pos rest
        simp only [List.map_cons, List.sum_cons] at hcap
        linarith
    match b with
    | [] => simp; norm_num
    | [i₁] =>
      simp only [binWeight_cons, binWeight_nil, add_zero]
      linarith [hle_half i₁ List.mem_cons_self]
    | [i₁, i₂] =>
      simp only [binWeight_cons, binWeight_nil, add_zero]
      linarith [hle_half i₁ List.mem_cons_self,
        hle_half i₂ (List.mem_cons_of_mem _ List.mem_cons_self)]
    | _ :: _ :: _ :: _ => simp at hlen_le2
  · intro opt hopt b hb
    obtain ⟨hb_opt, hL⟩ := mem_lBins_iff.mp hb
    rw [ithItemWeight_succ_eq]
    obtain ⟨z₁, rest, hsort, hz₁⟩ := lBin_sortedBinSizes_head_gt_half hL
    have hsum : (sortedBinSizes inst.size b).sum ≤ inst.cap := by
      rw [sortedBinSizes_sum]; exact hopt.sum_le b hb_opt
    have hpw := sortedBinSizes_pairwise inst.size b
    rw [hsort] at hsum hpw ⊢
    cases rest with
    | nil => norm_num
    | cons z₂ rest₂ =>
      cases rest₂ with
      | nil => norm_num
      | cons z₃ rest₃ =>
        exfalso
        have hz₃_mem : z₃ ∈ sortedBinSizes inst.size b := by rw [hsort]; simp
        obtain ⟨i₃, hi₃, rfl⟩ := mem_sortedBinSizes_iff.mp hz₃_mem
        have hz₃_ge : x ≤ inst.size i₃ := size_ge_x_of_mem_subOne inst hD
          (hopt.perm.subset (List.mem_flatten.mpr ⟨b, hb_opt, hi₃⟩))
        have hz₃₂ : inst.size i₃ ≤ z₂ :=
          (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 _ List.mem_cons_self
        have hrem : 0 ≤ rest₃.sum := by
          have haux : ∀ l : List ℝ, (∀ z ∈ l, 0 ≤ z) → 0 ≤ l.sum := by
            intro l hl
            induction l with
            | nil => simp
            | cons a t ih =>
              simp
              linarith [hl a List.mem_cons_self, ih fun z hz ↦ hl z (List.mem_cons_of_mem _ hz)]
          apply haux
          intro z hz
          have hm : z ∈ sortedBinSizes inst.size b := by rw [hsort]; simp [hz]
          obtain ⟨i, _, rfl⟩ := mem_sortedBinSizes_iff.mp hm
          exact le_of_lt (inst.size_pos i)
        simp only [List.sum_cons] at hsum
        linarith

/-! ## 2. Case (a) at $q = 1$ (`main.tex:610-636`, via `weightCaseA`) -/

/-- **Theorem 3.1, Case (a) at $q = 1$** (`main.tex:610-636`, Baker 1985):
when $q = 1$ and $S / 4 < x \le S / 3$, using `weightCaseA S x`,
$\mathsf{FFDq}(D_1) = \mathsf{FFDq}(D'_1) \le \frac{11}{9}\mathsf{OPT}(D'_1) + 3 \le
\frac{11}{9}\mathsf{OPT}(D_1) + 3$. -/
theorem case_a_q_eq_one (inst : QBPInstance) (hD : 0 < inst.numItems)
    (hx1 : inst.cap / 4 < lastBinFirstSize inst 1 hD (le_refl 1))
    (hx2 : lastBinFirstSize inst 1 hD (le_refl 1) ≤ inst.cap / 3) :
    (ffdqBins inst 1 : ℝ) ≤
      (11 / 9 : ℝ) * (optBins inst.cap inst.size (qCopies inst.numItems 1) : ℝ) + 3 := by
  let x := lastBinFirstSize inst 1 hD (le_refl 1)
  let W := weightCaseA inst.cap x
  let stream := subinstanceStream inst 1 hD (le_refl 1)
  let ffd := ffdqPackSub inst 1 hD (le_refl 1)
  have hS : 0 < inst.cap := inst.cap_pos
  have hx0 : 0 < x := by linarith
  have hffd_valid : IsQBPPacking inst.cap inst.size stream ffd := by
    dsimp only [ffd, stream]
    rw [ffdqPackSub_eq_realStream]
    exact isQBPPacking_ffdqPackRealStream fun i _ ↦ inst.size_le i
  have hW0 : ∀ z, z < x → W.weight z = 0 := fun z hz ↦ by rw [weightCaseA_apply]; simp [hz]
  have hW1 : ∀ z, inst.cap / 2 < z → W.weight z = 1 := fun z hz ↦ by
    rw [weightCaseA_apply]
    have h1 : ¬ z < x := by linarith
    have h2 : ¬ z ≤ (inst.cap - x) / 2 := by linarith
    have h3 : ¬ z ≤ inst.cap / 2 := not_le.mpr hz
    simp [h1, h2, h3]
  have hW_ge_third : ∀ z, x ≤ z → (1 / 3 : ℝ) ≤ W.weight z := fun z hz ↦ by
    rw [weightCaseA_apply]; simp only [not_lt.mpr hz, ↓reduceIte]; split_ifs <;> norm_num
  have hW_ge_half : ∀ z, (inst.cap - x) / 2 < z → (1 / 2 : ℝ) ≤ W.weight z := fun z hz ↦ by
    rw [weightCaseA_apply]
    have h1 : ¬ z < x := by linarith
    have h2 : ¬ z ≤ (inst.cap - x) / 2 := not_le.mpr hz
    simp only [h1, h2, ↓reduceIte]; split_ifs <;> norm_num
  have hP1 : (ffd.length : ℝ) - 3 * (1 : ℕ) ≤ wBar W inst.cap inst.size ffd := by
    apply wBar_ge_length_sub_three_of_dropLast inst hD W (by linarith) hW0 hW1
    let contrib := binContrib W inst.cap inst.size
    let badA : List (Fin inst.numItems) → Bool := fun b ↦
      @decide (∃ hne : b ≠ [], (inst.cap - x) / 2 < inst.size (b.head hne) ∧
        inst.size (b.head hne) ≤ inst.cap / 2 ∧
        (b.filter (fun i ↦ @decide ((inst.cap - x) / 2 < inst.size i)
          (Classical.propDecidable _))).length < 2) (Classical.propDecidable _)
    have hbadA_le : (ffd.dropLast.filter badA).length ≤ 1 := by
      have hsub : (ffd.dropLast.filter badA).length ≤ (ffd.filter badA).length :=
        ((List.dropLast_sublist ffd).filter badA).length_le
      exact le_trans hsub (at_most_one_incomplete_region_bin inst hD (lo := (inst.cap - x) / 2)
        (hi := inst.cap / 2) (k := 2) (by push_cast; linarith))
    have hgood : ∀ b ∈ ffd.dropLast, badA b = false → 1 ≤ contrib b := by
      intro b hb hnotbad
      have hb_in : b ∈ ffd := List.dropLast_subset ffd hb
      have hne : b ≠ [] := by
        dsimp only [ffd] at hb_in
        rw [ffdqPackSub_eq_realStream] at hb_in
        exact ne_nil_of_mem_ffdqPackRealStream hb_in
      by_cases hL : IsLBin inst.cap inst.size b
      · simp only [contrib, binContrib, hL, ↓reduceIte]
        rw [lBin_contrib_eq_one_of_gt_sixth W (fun i _ ↦ inst.size_pos i)
          (hffd_valid.sum_le b hb_in) hL (by linarith) hW0 hW1]
      · simp only [contrib, binContrib, hL, ↓reduceIte]
        have hload := dropLast_load_gt_sub_x_q1 inst hD b hb
        have hpw := bin_pairwise_of_ffdqPackRealStream (subinstanceStream_one_sorted inst hD) b
          (by simpa [ffd, ffdqPackSub_eq_realStream] using hb_in)
        have hall_x : ∀ i ∈ b, x ≤ inst.size i := fun i hi ↦
          size_ge_x_of_mem_subOne inst hD
            (hffd_valid.perm.subset (List.mem_flatten.mpr ⟨b, hb_in, hi⟩))
        have hall_le_half : ∀ i ∈ b, inst.size i ≤ inst.cap / 2 := fun i hi ↦ by
          by_contra hgt; exact hL (isLBin_iff.mpr ⟨i, hi, not_le.mp hgt⟩)
        match b with
        | [] => exact absurd rfl hne
        | [i₁] =>
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hload
          have := hall_le_half i₁ (by simp)
          linarith
        | [i₁, i₂] =>
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hload
          have h21 : inst.size i₂ ≤ inst.size i₁ :=
            (List.pairwise_cons.mp hpw).1 i₂ List.mem_cons_self
          have hgt1 : (inst.cap - x) / 2 < inst.size i₁ := by linarith
          have hle1 : inst.size i₁ ≤ inst.cap / 2 := hall_le_half i₁ (by simp)
          have hgt2 : (inst.cap - x) / 2 < inst.size i₂ := by
            by_contra hle2
            have hcnt : (([i₁, i₂]).filter (fun i ↦ @decide ((inst.cap - x) / 2 < inst.size i)
                (Classical.propDecidable _))).length < 2 := by
              simp [hgt1, hle2]
            have hbad_true : badA [i₁, i₂] = true := by
              dsimp only [badA]
              exact @decide_eq_true _ (Classical.propDecidable _)
                ⟨List.cons_ne_nil _ _, hgt1, hle1, hcnt⟩
            rw [hbad_true] at hnotbad
            cases hnotbad
          simp only [binWeight_cons, binWeight_nil, add_zero]
          linarith [hW_ge_half _ hgt1, hW_ge_half _ hgt2]
        | i₁ :: i₂ :: i₃ :: rest =>
          simp only [binWeight_cons]
          have w1 := hW_ge_third _ (hall_x i₁ (by simp))
          have w2 := hW_ge_third _ (hall_x i₂ (by simp))
          have w3 := hW_ge_third _ (hall_x i₃ (by simp))
          have wr := binWeight_nonneg W inst.size rest
          linarith
    have hbad : ∀ b ∈ ffd.dropLast, badA b = true → (0 : ℝ) ≤ contrib b := by
      intro b hb _
      have hb_in : b ∈ ffd := List.dropLast_subset ffd hb
      by_cases hL : IsLBin inst.cap inst.size b
      · simp only [contrib, binContrib, hL, ↓reduceIte]
        rw [lBin_contrib_eq_one_of_gt_sixth W (fun i _ ↦ inst.size_pos i)
          (hffd_valid.sum_le b hb_in) hL (by linarith) hW0 hW1]
        norm_num
      · simp only [contrib, binContrib, hL, ↓reduceIte]
        exact binWeight_nonneg W inst.size b
    have hdef := sum_deficit_le_of_filter contrib badA 1 (by norm_num) ffd.dropLast hgood
      (fun b hb h ↦ by linarith [hbad b hb h])
    have hge := sum_ge_length_sub_deficits contrib ffd.dropLast
    have hbadA_R : ((ffd.dropLast.filter badA).length : ℝ) ≤ 1 := by exact_mod_cast hbadA_le
    change (ffd.dropLast.length : ℝ) - 2 ≤ (ffd.dropLast.map contrib).sum
    linarith
  apply baker_q1_bound_of_weights inst hD W (by linarith) hW0 hP1
  · intro opt hopt b hb
    obtain ⟨hb_opt, hnotL⟩ := mem_nonLBins_iff.mp hb
    have h := case_a_nonLBin_weight_le hx1 (fun i _ ↦ inst.size_pos i) (hopt.sum_le b hb_opt) hnotL
    linarith
  · intro opt hopt b hb
    obtain ⟨hb_opt, hL⟩ := mem_lBins_iff.mp hb
    have h := case_a_lBin_third_weight hx1 (fun i _ ↦ inst.size_pos i) (hopt.sum_le b hb_opt) hL
    linarith

/-! ## 3. Case (b) at $q = 1$ (`main.tex:638-713`, via `weightCaseB`) -/

/-- **Theorem 3.1, Case (b) at $q = 1$** (`main.tex:638-713`, Baker 1985):
when $q = 1$, $\frac{2}{11} S < x \le S / 5$, and $D$ has no item in $((S - x)/4, S / 4]$,
using `weightCaseB S x`,
$\mathsf{FFDq}(D_1) = \mathsf{FFDq}(D'_1) \le \frac{11}{9}\mathsf{OPT}(D'_1) + 3 \le
\frac{11}{9}\mathsf{OPT}(D_1) + 3$. -/
theorem case_b_q_eq_one (inst : QBPInstance) (hD : 0 < inst.numItems)
    (hx1 : 2 / 11 * inst.cap < lastBinFirstSize inst 1 hD (le_refl 1))
    (hx2 : lastBinFirstSize inst 1 hD (le_refl 1) ≤ inst.cap / 5)
    (hgap : ∀ i : Fin inst.numItems,
      ¬ ((inst.cap - lastBinFirstSize inst 1 hD (le_refl 1)) / 4 < inst.size i ∧
         inst.size i ≤ inst.cap / 4)) :
    (ffdqBins inst 1 : ℝ) ≤
      (11 / 9 : ℝ) * (optBins inst.cap inst.size (qCopies inst.numItems 1) : ℝ) + 3 := by
  let x := lastBinFirstSize inst 1 hD (le_refl 1)
  let W := weightCaseB inst.cap x
  let stream := subinstanceStream inst 1 hD (le_refl 1)
  let ffd := ffdqPackSub inst 1 hD (le_refl 1)
  have hS : 0 < inst.cap := inst.cap_pos
  have hx0 : 0 < x := by linarith
  have hffd_valid : IsQBPPacking inst.cap inst.size stream ffd := by
    dsimp only [ffd, stream]
    rw [ffdqPackSub_eq_realStream]
    exact isQBPPacking_ffdqPackRealStream fun i _ ↦ inst.size_le i
  have hW0 : ∀ z, z < x → W.weight z = 0 := fun z hz ↦ by rw [weightCaseB_apply]; simp [hz]
  have hW1 : ∀ z, inst.cap / 2 < z → W.weight z = 1 := fun z hz ↦ by
    rw [weightCaseB_apply]
    have h1 : ¬ z < x := by linarith
    have h2 : ¬ z ≤ inst.cap / 4 := by linarith
    have h3 : ¬ z ≤ (inst.cap - x) / 3 := by linarith
    have h4 : ¬ z ≤ inst.cap / 3 := by linarith
    have h5 : ¬ z ≤ (inst.cap - x) / 2 := by linarith
    have h6 : ¬ z ≤ inst.cap / 2 := not_le.mpr hz
    simp [h1, h2, h3, h4, h5, h6]
  have hW_ge_1_5 : ∀ z, x ≤ z → (1 / 5 : ℝ) ≤ W.weight z := fun z hz ↦ by
    rw [weightCaseB_apply]; simp only [not_lt.mpr hz, ↓reduceIte]; split_ifs <;> norm_num
  have hW_ge_4_15 : ∀ z, inst.cap / 4 < z → (4 / 15 : ℝ) ≤ W.weight z := fun z hz ↦ by
    rw [weightCaseB_apply]
    have h1 : ¬ z < x := by linarith
    have h2 : ¬ z ≤ inst.cap / 4 := not_le.mpr hz
    simp only [h1, h2, ↓reduceIte]; split_ifs <;> norm_num
  have hW_ge_1_3 : ∀ z, (inst.cap - x) / 3 < z → (1 / 3 : ℝ) ≤ W.weight z := fun z hz ↦ by
    rw [weightCaseB_apply]
    have h1 : ¬ z < x := by linarith
    have h2 : ¬ z ≤ inst.cap / 4 := by linarith
    have h3 : ¬ z ≤ (inst.cap - x) / 3 := not_le.mpr hz
    simp only [h1, h2, h3, ↓reduceIte]; split_ifs <;> norm_num
  have hW_ge_2_5 : ∀ z, inst.cap / 3 < z → (2 / 5 : ℝ) ≤ W.weight z := fun z hz ↦ by
    rw [weightCaseB_apply]
    have h1 : ¬ z < x := by linarith
    have h2 : ¬ z ≤ inst.cap / 4 := by linarith
    have h3 : ¬ z ≤ (inst.cap - x) / 3 := by linarith
    have h4 : ¬ z ≤ inst.cap / 3 := not_le.mpr hz
    simp only [h1, h2, h3, h4, ↓reduceIte]; split_ifs <;> norm_num
  have hW_ge_1_2 : ∀ z, (inst.cap - x) / 2 < z → (1 / 2 : ℝ) ≤ W.weight z := fun z hz ↦ by
    rw [weightCaseB_apply]
    have h1 : ¬ z < x := by linarith
    have h2 : ¬ z ≤ inst.cap / 4 := by linarith
    have h3 : ¬ z ≤ (inst.cap - x) / 3 := by linarith
    have h4 : ¬ z ≤ inst.cap / 3 := by linarith
    have h5 : ¬ z ≤ (inst.cap - x) / 2 := not_le.mpr hz
    simp only [h1, h2, h3, h4, h5, ↓reduceIte]; split_ifs <;> norm_num
  have hP1 : (ffd.length : ℝ) - 3 * (1 : ℕ) ≤ wBar W inst.cap inst.size ffd := by
    apply wBar_ge_length_sub_three_of_dropLast inst hD W (by linarith) hW0 hW1
    let contrib := binContrib W inst.cap inst.size
    let mkBad : ℝ → ℝ → ℕ → List (Fin inst.numItems) → Bool := fun lo hi k b ↦
      @decide (∃ hne : b ≠ [], lo < inst.size (b.head hne) ∧ inst.size (b.head hne) ≤ hi ∧
        (b.filter (fun i ↦ @decide (lo < inst.size i) (Classical.propDecidable _))).length < k)
        (Classical.propDecidable _)
    let badA := mkBad ((inst.cap - x) / 2) (inst.cap / 2) 2
    let badB := mkBad (inst.cap / 3) ((inst.cap - x) / 2) 2
    let badC := mkBad ((inst.cap - x) / 3) (inst.cap / 3) 3
    let badD := mkBad (inst.cap / 4) ((inst.cap - x) / 3) 3
    have hcnt_le : ∀ (lo hi : ℝ) (k : ℕ), (k : ℝ) * hi ≤ inst.cap →
        (ffd.dropLast.filter (mkBad lo hi k)).length ≤ 1 := by
      intro lo hi k hk
      have hsub : (ffd.dropLast.filter (mkBad lo hi k)).length ≤
          (ffd.filter (mkBad lo hi k)).length :=
        ((List.dropLast_sublist ffd).filter (mkBad lo hi k)).length_le
      exact le_trans hsub (at_most_one_incomplete_region_bin inst hD hk)
    have hA_le : (ffd.dropLast.filter badA).length ≤ 1 := hcnt_le _ _ 2 (by push_cast; linarith)
    have hB_le : (ffd.dropLast.filter badB).length ≤ 1 := hcnt_le _ _ 2 (by push_cast; linarith)
    have hC_le : (ffd.dropLast.filter badC).length ≤ 1 := hcnt_le _ _ 3 (by push_cast; linarith)
    have hD_le : (ffd.dropLast.filter badD).length ≤ 1 := hcnt_le _ _ 3 (by push_cast; linarith)
    have hbin_def : ∀ b ∈ ffd.dropLast,
        max (1 - contrib b) 0 ≤
          (if badA b then (1 / 2 : ℝ) else 0) +
          (if badB b then (1 / 2 : ℝ) else 0) +
          (if badC b then (1 / 2 : ℝ) else 0) +
          (if badD b then (1 / 2 : ℝ) else 0) := by
      intro b hb
      have hb_in : b ∈ ffd := List.dropLast_subset ffd hb
      have hne : b ≠ [] := by
        dsimp only [ffd] at hb_in
        rw [ffdqPackSub_eq_realStream] at hb_in
        exact ne_nil_of_mem_ffdqPackRealStream hb_in
      have hhalf_of_nonL : ¬ IsLBin inst.cap inst.size b → (1 / 2 : ℝ) ≤ contrib b := by
        intro hnotL
        simp only [contrib, binContrib, hnotL, ↓reduceIte]
        have hload := dropLast_load_gt_sub_x_q1 inst hD b hb
        have hall_x : ∀ i ∈ b, x ≤ inst.size i := fun i hi ↦
          size_ge_x_of_mem_subOne inst hD
            (hffd_valid.perm.subset (List.mem_flatten.mpr ⟨b, hb_in, hi⟩))
        have hall_le_half : ∀ i ∈ b, inst.size i ≤ inst.cap / 2 := fun i hi ↦ by
          by_contra hgt; exact hnotL (isLBin_iff.mpr ⟨i, hi, not_le.mp hgt⟩)
        have hpw := bin_pairwise_of_ffdqPackRealStream (subinstanceStream_one_sorted inst hD) b
          (by simpa [ffd, ffdqPackSub_eq_realStream] using hb_in)
        match b with
        | [] => exact absurd rfl hne
        | [i₁] =>
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hload
          have := hall_le_half i₁ (by simp)
          linarith
        | [i₁, i₂] =>
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hload
          have h21 : inst.size i₂ ≤ inst.size i₁ :=
            (List.pairwise_cons.mp hpw).1 i₂ List.mem_cons_self
          have hgt1 : (inst.cap - x) / 2 < inst.size i₁ := by linarith
          simp only [binWeight_cons, binWeight_nil, add_zero]
          linarith [hW_ge_1_2 _ hgt1, W.nonneg (inst.size i₂)]
        | i₁ :: i₂ :: i₃ :: rest =>
          simp only [binWeight_cons]
          linarith [hW_ge_1_5 _ (hall_x i₁ (by simp)),
            hW_ge_1_5 _ (hall_x i₂ (by simp)),
            hW_ge_1_5 _ (hall_x i₃ (by simp)), binWeight_nonneg W inst.size rest]
      by_cases hL : IsLBin inst.cap inst.size b
      · have hc1 : contrib b = 1 := by
          simp only [contrib, binContrib, hL, ↓reduceIte]
          exact lBin_contrib_eq_one_of_gt_sixth W (fun i _ ↦ inst.size_pos i)
            (hffd_valid.sum_le b hb_in) hL (by linarith) hW0 hW1
        rw [hc1]
        have h0 : max ((1 : ℝ) - 1) 0 = 0 := by norm_num
        rw [h0]
        have hnn : ∀ cond : Bool, (0 : ℝ) ≤ if cond then (1 / 2 : ℝ) else 0 := fun c ↦ by
          cases c <;> norm_num
        linarith [hnn (badA b), hnn (badB b), hnn (badC b), hnn (badD b)]
      · by_cases hbad_any : badA b = true ∨ badB b = true ∨ badC b = true ∨ badD b = true
        · have hge_half := hhalf_of_nonL hL
          have hm : max (1 - contrib b) 0 ≤ 1 / 2 := max_le (by linarith) (by norm_num)
          have hnn : ∀ cond : Bool, (0 : ℝ) ≤ if cond then (1 / 2 : ℝ) else 0 := fun c ↦ by
            cases c <;> norm_num
          rcases hbad_any with hA | hB | hC | hD'
          · simp only [hA, ↓reduceIte]; linarith [hnn (badB b), hnn (badC b), hnn (badD b)]
          · simp only [hB, ↓reduceIte]; linarith [hnn (badA b), hnn (badC b), hnn (badD b)]
          · simp only [hC, ↓reduceIte]; linarith [hnn (badA b), hnn (badB b), hnn (badD b)]
          · simp only [hD', ↓reduceIte]; linarith [hnn (badA b), hnn (badB b), hnn (badC b)]
        · push Not at hbad_any
          rcases hbad_any with ⟨hA0, hB0, hC0, hD0⟩
          have hc_ge1 : 1 ≤ contrib b := by
            simp only [contrib, binContrib, hL, ↓reduceIte]
            have hload := dropLast_load_gt_sub_x_q1 inst hD b hb
            have hpw := bin_pairwise_of_ffdqPackRealStream (subinstanceStream_one_sorted inst hD) b
              (by simpa [ffd, ffdqPackSub_eq_realStream] using hb_in)
            have hall_x : ∀ i ∈ b, x ≤ inst.size i := fun i hi ↦
              size_ge_x_of_mem_subOne inst hD
                (hffd_valid.perm.subset (List.mem_flatten.mpr ⟨b, hb_in, hi⟩))
            have hhead_le_all : ∀ i ∈ b, inst.size i ≤ inst.size (b.head hne) := by
              intro i hi
              obtain ⟨h0, t0, hbi⟩ := List.exists_cons_of_ne_nil hne
              subst hbi
              rcases List.mem_cons.mp hi with rfl | hi'
              · exact le_refl _
              · exact (List.pairwise_cons.mp hpw).1 i hi'
            have hsum_le_len : (b.map inst.size).sum ≤ (b.length : ℝ) * inst.size (b.head hne) := by
              have haux : ∀ l : List (Fin inst.numItems),
                  (∀ i ∈ l, inst.size i ≤ inst.size (b.head hne)) →
                  (l.map inst.size).sum ≤ (l.length : ℝ) * inst.size (b.head hne) := by
                intro l hl
                induction l with
                | nil => simp
                | cons a t ih =>
                  simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
                    Nat.cast_one]
                  linarith [hl a List.mem_cons_self, ih fun i hi ↦ hl i (List.mem_cons_of_mem _ hi)]
              exact haux b hhead_le_all
            have hhd_le_half : inst.size (b.head hne) ≤ inst.cap / 2 := by
              by_contra hgt
              exact hL (isLBin_iff.mpr ⟨b.head hne, List.head_mem hne, not_le.mp hgt⟩)
            let hd := inst.size (b.head hne)
            by_cases rA : (inst.cap - x) / 2 < hd
            · let pA : Fin inst.numItems → Bool :=
                fun i ↦ @decide ((inst.cap - x) / 2 < inst.size i) (Classical.propDecidable _)
              have h2 : 2 ≤ (b.filter pA).length := by
                by_contra hlt
                apply hA0
                dsimp only [badA, mkBad]
                exact @decide_eq_true _ (Classical.propDecidable _)
                  ⟨hne, rA, hhd_le_half, by dsimp only [pA] at hlt; omega⟩
              have hw := binWeight_ge_of_filter_count (W := W) (size := inst.size)
                (p := pA) (c₁ := 1 / 2) (c₂ := 1 / 5) (b := b)
                (fun i _ hi ↦ hW_ge_1_2 _ (of_decide_eq_true hi))
                (fun i hi ↦ hW_ge_1_5 _ (hall_x i hi))
              have h2R : (2 : ℝ) ≤ ((b.filter pA).length : ℝ) := by exact_mod_cast h2
              have hrem_nn : (0 : ℝ) ≤ ((b.length - (b.filter pA).length : ℕ) : ℝ) :=
                Nat.cast_nonneg _
              nlinarith
            · push Not at rA
              by_cases rB : inst.cap / 3 < hd
              · have hlen3 : 3 ≤ b.length := by
                  by_contra hlt
                  have hle2 : (b.length : ℝ) ≤ 2 := by exact_mod_cast (show b.length ≤ 2 by omega)
                  have hhd_nn : 0 ≤ hd := le_of_lt (inst.size_pos _)
                  nlinarith
                let pB : Fin inst.numItems → Bool :=
                  fun i ↦ @decide (inst.cap / 3 < inst.size i) (Classical.propDecidable _)
                have h2 : 2 ≤ (b.filter pB).length := by
                  by_contra hlt
                  apply hB0
                  dsimp only [badB, mkBad]
                  exact @decide_eq_true _ (Classical.propDecidable _)
                    ⟨hne, rB, rA, by dsimp only [pB] at hlt; omega⟩
                have hw := binWeight_ge_of_filter_count (W := W) (size := inst.size)
                  (p := pB) (c₁ := 2 / 5) (c₂ := 1 / 5) (b := b)
                  (fun i _ hi ↦ hW_ge_2_5 _ (of_decide_eq_true hi))
                  (fun i hi ↦ hW_ge_1_5 _ (hall_x i hi))
                have hfl : (b.filter pB).length ≤ b.length := List.length_filter_le _ _
                have h2R : (2 : ℝ) ≤ ((b.filter pB).length : ℝ) := by exact_mod_cast h2
                have h3R : (3 : ℝ) ≤ (b.length : ℝ) := by exact_mod_cast hlen3
                have hsubR : ((b.length - (b.filter pB).length : ℕ) : ℝ) =
                    (b.length : ℝ) - ((b.filter pB).length : ℝ) := Nat.cast_sub hfl
                rw [hsubR] at hw
                linarith
              · push Not at rB
                by_cases rC : (inst.cap - x) / 3 < hd
                · let pC : Fin inst.numItems → Bool :=
                    fun i ↦ @decide ((inst.cap - x) / 3 < inst.size i) (Classical.propDecidable _)
                  have h3 : 3 ≤ (b.filter pC).length := by
                    by_contra hlt
                    apply hC0
                    dsimp only [badC, mkBad]
                    exact @decide_eq_true _ (Classical.propDecidable _)
                      ⟨hne, rC, rB, by dsimp only [pC] at hlt; omega⟩
                  have hw := binWeight_ge_of_filter_count (W := W) (size := inst.size)
                    (p := pC) (c₁ := 1 / 3) (c₂ := 1 / 5) (b := b)
                    (fun i _ hi ↦ hW_ge_1_3 _ (of_decide_eq_true hi))
                    (fun i hi ↦ hW_ge_1_5 _ (hall_x i hi))
                  have h3R : (3 : ℝ) ≤ ((b.filter pC).length : ℝ) := by exact_mod_cast h3
                  have hrem_nn : (0 : ℝ) ≤ ((b.length - (b.filter pC).length : ℕ) : ℝ) :=
                    Nat.cast_nonneg _
                  nlinarith
                · push Not at rC
                  by_cases rD : inst.cap / 4 < hd
                  · have hlen4 : 4 ≤ b.length := by
                      by_contra hlt
                      have hle3 : (b.length : ℝ) ≤ 3 := by
                        exact_mod_cast (show b.length ≤ 3 by omega)
                      have hhd_nn : 0 ≤ hd := le_of_lt (inst.size_pos _)
                      nlinarith
                    let pD : Fin inst.numItems → Bool :=
                      fun i ↦ @decide (inst.cap / 4 < inst.size i) (Classical.propDecidable _)
                    have h3 : 3 ≤ (b.filter pD).length := by
                      by_contra hlt
                      apply hD0
                      dsimp only [badD, mkBad]
                      exact @decide_eq_true _ (Classical.propDecidable _)
                        ⟨hne, rD, rC, by dsimp only [pD] at hlt; omega⟩
                    have hw := binWeight_ge_of_filter_count (W := W) (size := inst.size)
                      (p := pD) (c₁ := 4 / 15) (c₂ := 1 / 5) (b := b)
                      (fun i _ hi ↦ hW_ge_4_15 _ (of_decide_eq_true hi))
                      (fun i hi ↦ hW_ge_1_5 _ (hall_x i hi))
                    have hfl : (b.filter pD).length ≤ b.length := List.length_filter_le _ _
                    have h3R : (3 : ℝ) ≤ ((b.filter pD).length : ℝ) := by exact_mod_cast h3
                    have h4R : (4 : ℝ) ≤ (b.length : ℝ) := by exact_mod_cast hlen4
                    have hsubR : ((b.length - (b.filter pD).length : ℕ) : ℝ) =
                        (b.length : ℝ) - ((b.filter pD).length : ℝ) := Nat.cast_sub hfl
                    rw [hsubR] at hw
                    linarith
                  · push Not at rD
                    have hhd_le4 : hd ≤ (inst.cap - x) / 4 := by
                      by_contra hgt
                      exact hgap (b.head hne) ⟨not_le.mp hgt, rD⟩
                    have hlen5 : 5 ≤ b.length := by
                      by_contra hlt
                      have hle4 : (b.length : ℝ) ≤ 4 := by
                        exact_mod_cast (show b.length ≤ 4 by omega)
                      have hhd_nn : 0 ≤ hd := le_of_lt (inst.size_pos _)
                      nlinarith
                    have hw := sum_ge_mul_length_of_ge (W := W) (size := inst.size) (c := 1 / 5)
                      (b := b) fun i hi ↦ hW_ge_1_5 _ (hall_x i hi)
                    have h5R : (5 : ℝ) ≤ (b.length : ℝ) := by exact_mod_cast hlen5
                    linarith
          have h0 : max (1 - contrib b) 0 = 0 := max_eq_right (by linarith)
          rw [h0]
          have hnn : ∀ cond : Bool, (0 : ℝ) ≤ if cond then (1 / 2 : ℝ) else 0 := fun c ↦ by
            cases c <;> norm_num
          linarith [hnn (badA b), hnn (badB b), hnn (badC b), hnn (badD b)]
    have hsum_ind : ∀ (p : List (Fin inst.numItems) → Bool) (l : List (List (Fin inst.numItems))),
        (l.map (fun b ↦ if p b then (1 / 2 : ℝ) else 0)).sum =
          (1 / 2 : ℝ) * ((l.filter p).length : ℝ) := by
      intro p l
      induction l with
      | nil => simp
      | cons a t ih =>
        cases hp : p a
        · simp only [List.map_cons, List.sum_cons, List.filter_cons, hp, Bool.false_eq_true,
            ↓reduceIte, zero_add, ih]
        · simp only [List.map_cons, List.sum_cons, List.filter_cons, hp, ↓reduceIte,
            List.length_cons, Nat.cast_add, Nat.cast_one, ih]
          ring
    have hsum_def : (ffd.dropLast.map (fun b ↦ max (1 - contrib b) 0)).sum ≤ 2 := by
      have haux : ∀ (l : List (List (Fin inst.numItems))),
          (∀ b ∈ l, max (1 - contrib b) 0 ≤
            (if badA b then (1 / 2 : ℝ) else 0) + (if badB b then (1 / 2 : ℝ) else 0) +
            (if badC b then (1 / 2 : ℝ) else 0) + (if badD b then (1 / 2 : ℝ) else 0)) →
          (l.map (fun b ↦ max (1 - contrib b) 0)).sum ≤
            (l.map (fun b ↦ if badA b then (1 / 2 : ℝ) else 0)).sum +
            (l.map (fun b ↦ if badB b then (1 / 2 : ℝ) else 0)).sum +
            (l.map (fun b ↦ if badC b then (1 / 2 : ℝ) else 0)).sum +
            (l.map (fun b ↦ if badD b then (1 / 2 : ℝ) else 0)).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons]
          linarith [hl a List.mem_cons_self, ih fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)]
      have h1 := haux ffd.dropLast hbin_def
      rw [hsum_ind badA, hsum_ind badB, hsum_ind badC, hsum_ind badD] at h1
      have hAR : ((ffd.dropLast.filter badA).length : ℝ) ≤ 1 := by exact_mod_cast hA_le
      have hBR : ((ffd.dropLast.filter badB).length : ℝ) ≤ 1 := by exact_mod_cast hB_le
      have hCR : ((ffd.dropLast.filter badC).length : ℝ) ≤ 1 := by exact_mod_cast hC_le
      have hDR : ((ffd.dropLast.filter badD).length : ℝ) ≤ 1 := by exact_mod_cast hD_le
      linarith
    have hge := sum_ge_length_sub_deficits contrib ffd.dropLast
    change (ffd.dropLast.length : ℝ) - 2 ≤ (ffd.dropLast.map contrib).sum
    linarith
  apply baker_q1_bound_of_weights inst hD W (by linarith) hW0 hP1
  · intro opt hopt b hb
    obtain ⟨hb_opt, hnotL⟩ := mem_nonLBins_iff.mp hb
    have h := case_b_nonLBin_weight_le hx1 hx2 (fun i _ ↦ inst.size_pos i)
      (hopt.sum_le b hb_opt) hnotL
    linarith
  · intro opt hopt b hb
    obtain ⟨hb_opt, hL⟩ := mem_lBins_iff.mp hb
    have h : ithItemWeight W inst.size b 3 ≤ 1 / 5 :=
      case_b_lBin_third_weight (fun i _ ↦ inst.size_pos i) (hopt.sum_le b hb_opt) hL
    linarith

end Papers.arxiv_2607_10731
