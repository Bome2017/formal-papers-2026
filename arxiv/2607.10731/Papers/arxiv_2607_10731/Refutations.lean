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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexamples and Refutations of General-$q$ Claims in `arXiv:2607.10731`

Provides concrete, standard-Lean-axiom counterexamples refuting the key general-$q$ ($q \ge 2$)
lemma and auxiliary claims in `arXiv:2607.10731` under all standing and local hypotheses:

1. **Lemma 3.1.1** (`lem: 2 item in optqa at most 2 and 3 item in ffdqa`, `main.tex:363-366`):
   - `lemma_3_1_1_counterexample`, `not_lemma_3_1_1_weight`, `not_lemma_3_1_1_count`:
     $S = 110$, $q = 3$, $D = [82, 80, 22, 21, 20, 18, 17, 12, 6, 5, 2]$ ($x = 21 \in
     (\frac{2}{11}S, S/5]$, no items in $((S-x)/4, S/4]$). Both the exception-count bound ($6 - 3
     = 3 > 2 = q - 1$, holding for every positive-on-$[x, S]$ weight including `weightCaseB`) and
     the weight-excess bound ($3 - 3/2 = 3/2 > 1 = (q - 1)/2$ under `weightHalf`) are strictly
     violated.
2. **Proposition 3.1.1, Case (A2)** (`main.tex:506-509`):
   - `not_case_A2_eq`: $S = 15$, $q = 2$, $D = [12, 10, 5, 4, 3, 2]$ ($x = 10 > 15/2$) has
     $\mathsf{FFDq}(D'_2) = 5 > 4 = \mathsf{OPT}(D'_2)$, refuting $\mathsf{FFDq}(D'_q) =
     \mathsf{OPT}(D'_q)$.
3. **Proposition 3.1.1, Case (A3), Table 2 P1** (`main.tex:531-559`):
   - `not_case_A3_table2_P1`: $S = 100$, $q = 2$, $D = [40]^{21}$ ($x = 40 \in (100/3, 50]$) has
     $\overline{W}^* = 41/3 < 15 = 21 - 3 \cdot 2 = \mathsf{FFDq}(D'_2) - 3q$.
4. **Theorem 3.1, Case (a), P1 light-bin count** (`main.tex:623`):
   - `not_case_a_at_most_two_q_light_bins`: $S = 1100$, $q = 4$,
     $D = [690, 540, 372, 370, 340, 320, 300, 224, 222, 220, 110]$ ($x = 320 \in (S/4, S/3]$)
     produces $10 > 8 = 2q$ non-$L$-bins of weight $< 1$.
5. **Theorem 3.1, Case (b), P1 per-bin weight bound** (`main.tex:672`):
   - `not_case_b_bin_weight_ge_16_25`: $S = 110$, $q = 3$,
     $D = [86, 36, 22, 21, 20, 17, 15, 12, 10, 8, 4]$ ($x = 21 \in (\frac{2}{11}S, S/5]$,
     no items in $((S-x)/4, S/4]$) produces $3 > 2 = q - 1$ non-last bins of weight $< 16/25$.
-/

public section

namespace Papers.arxiv_2607_10731

open scoped List

/-! ## Computable evaluation bridges for natural-number instances -/

private abbrev mkNatQBPInstance (S : ℕ) (hS : 0 < S) (n : ℕ) (sz : Fin n → ℕ)
    (hpos : ∀ i : Fin n, 0 < sz i) (hle : ∀ i : Fin n, sz i ≤ S)
    (hanti : ∀ i j : Fin n, i ≤ j → sz j ≤ sz i) : QBPInstance where
  cap := (S : ℝ)
  cap_pos := Nat.cast_pos.mpr hS
  numItems := n
  size i := (sz i : ℝ)
  size_pos i := Nat.cast_pos.mpr (hpos i)
  size_le i := Nat.cast_le.mpr (hle i)
  antitone i j hij := Nat.cast_le.mpr (hanti i j hij)

private theorem isLBin_natCast_iff {n : ℕ} (S : ℕ) (sz : Fin n → ℕ) (b : List (Fin n)) :
    IsLBin (S : ℝ) (fun i ↦ (sz i : ℝ)) b ↔ b.any (fun i ↦ decide (S < 2 * sz i)) = true := by
  rw [isLBin_iff, List.any_eq_true]
  constructor
  · rintro ⟨i, hi, hgt⟩
    refine ⟨i, hi, decide_eq_true ?_⟩
    have h2 : (S : ℝ) < (2 * sz i : ℕ) := by push_cast; linarith
    exact_mod_cast h2
  · rintro ⟨i, hi, hdec⟩
    refine ⟨i, hi, ?_⟩
    have hlt : S < 2 * sz i := of_decide_eq_true hdec
    have hltR : (S : ℝ) < (2 * sz i : ℕ) := Nat.cast_lt.mpr hlt
    push_cast at hltR
    linarith

private theorem lBins_natCast {n : ℕ} (S : ℕ) (sz : Fin n → ℕ) (bins : List (List (Fin n))) :
    lBins (S : ℝ) (fun i ↦ (sz i : ℝ)) bins =
      bins.filter (fun b ↦ b.any (fun i ↦ decide (S < 2 * sz i))) := by
  induction bins with
  | nil => simp
  | cons b bs ih =>
    by_cases h : IsLBin (S : ℝ) (fun i ↦ (sz i : ℝ)) b
    · have hb : b.any (fun i ↦ decide (S < 2 * sz i)) = true :=
        (isLBin_natCast_iff S sz b).mp h
      rw [lBins_cons_of_isLBin h, List.filter_cons, ih]
      simp only [hb, ↓reduceIte]
    · have hb : b.any (fun i ↦ decide (S < 2 * sz i)) = false := by
        cases hval : b.any (fun i ↦ decide (S < 2 * sz i)) with
        | false => rfl
        | true => exact absurd ((isLBin_natCast_iff S sz b).mpr hval) h
      rw [lBins_cons_of_not_isLBin h, List.filter_cons, ih]
      simp only [hb, Bool.false_eq_true, ↓reduceIte]

private theorem nonLBins_natCast {n : ℕ} (S : ℕ) (sz : Fin n → ℕ) (bins : List (List (Fin n))) :
    nonLBins (S : ℝ) (fun i ↦ (sz i : ℝ)) bins =
      bins.filter (fun b ↦ !b.any (fun i ↦ decide (S < 2 * sz i))) := by
  induction bins with
  | nil => simp
  | cons b bs ih =>
    by_cases h : IsLBin (S : ℝ) (fun i ↦ (sz i : ℝ)) b
    · have hb : b.any (fun i ↦ decide (S < 2 * sz i)) = true :=
        (isLBin_natCast_iff S sz b).mp h
      rw [nonLBins_cons_of_isLBin h, List.filter_cons, ih]
      simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · have hb : b.any (fun i ↦ decide (S < 2 * sz i)) = false := by
        cases hval : b.any (fun i ↦ decide (S < 2 * sz i)) with
        | false => rfl
        | true => exact absurd ((isLBin_natCast_iff S sz b).mpr hval) h
      rw [nonLBins_cons_of_not_isLBin h, List.filter_cons, ih]
      simp only [hb, Bool.not_false, ↓reduceIte]

private def insertDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: insertDesc x ys

private def sortDesc : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

private theorem insertDesc_perm (x : ℕ) (l : List ℕ) : insertDesc x l ~ x :: l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [insertDesc]
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

private theorem sortDesc_perm (l : List ℕ) : sortDesc l ~ l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    simp only [sortDesc]
    exact (insertDesc_perm x (sortDesc xs)).trans (ih.cons x)

private theorem insertDesc_pairwise (x : ℕ) {l : List ℕ} (hp : l.Pairwise (fun a b ↦ b ≤ a)) :
    (insertDesc x l).Pairwise (fun a b ↦ b ≤ a) := by
  induction l with
  | nil => exact List.pairwise_singleton _ _
  | cons y ys ih =>
    simp only [insertDesc]
    split_ifs with h
    · rw [List.pairwise_cons] at hp ⊢
      refine ⟨fun z hz ↦ ?_, List.pairwise_cons.mpr hp⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact h
      · exact le_trans (hp.1 z hz') h
    · rw [List.pairwise_cons] at hp ⊢
      refine ⟨fun z hz ↦ ?_, ih hp.2⟩
      have hmem : z ∈ x :: ys := (insertDesc_perm x ys).subset hz
      rcases List.mem_cons.mp hmem with rfl | hz'
      · omega
      · exact hp.1 z hz'

private theorem sortDesc_pairwise (l : List ℕ) :
    (sortDesc l).Pairwise (fun a b ↦ b ≤ a) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    simp only [sortDesc]
    exact insertDesc_pairwise x ih

private theorem sortedBinSizes_natCast {n : ℕ} (sz : Fin n → ℕ) (b : List (Fin n)) :
    sortedBinSizes (fun i ↦ (sz i : ℝ)) b = (sortDesc (b.map sz)).map Nat.cast := by
  have hperm_real :
      sortedBinSizes (fun i ↦ (sz i : ℝ)) b ~ (sortDesc (b.map sz)).map Nat.cast := by
    refine (sortedBinSizes_perm (fun i ↦ (sz i : ℝ)) b).trans ?_
    have hcomp : b.map (fun i ↦ (sz i : ℝ)) = (b.map sz).map Nat.cast := by
      simp [List.map_map, Function.comp_def]
    rw [hcomp]
    exact (sortDesc_perm (b.map sz)).symm.map Nat.cast
  have hpair_real :
      ((sortDesc (b.map sz)).map (Nat.cast : ℕ → ℝ)).Pairwise (fun x y ↦ y ≤ x) :=
    List.pairwise_map.mpr ((sortDesc_pairwise (b.map sz)).imp fun h ↦ Nat.cast_le.mpr h)
  exact hperm_real.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
    (sortedBinSizes_pairwise (fun i ↦ (sz i : ℝ)) b) hpair_real

private theorem ithItemWeight_natCast (W : WeightingFunction) {n : ℕ} (sz : Fin n → ℕ)
    (b : List (Fin n)) (k : ℕ) :
    ithItemWeight W (fun i ↦ (sz i : ℝ)) b (k + 1) =
      match (sortDesc (b.map sz))[k]? with
      | some m => W.weight (m : ℝ)
      | none => 0 := by
  rw [ithItemWeight_succ_eq, sortedBinSizes_natCast, List.getElem?_map]
  cases (sortDesc (b.map sz))[k]? <;> rfl

private theorem sum_map_natCast (l : List ℕ) :
    (l.map (Nat.cast : ℕ → ℝ)).sum = (l.sum : ℝ) := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]

private theorem isQBPPacking_of_nat {n : ℕ} {S : ℕ} {sz : Fin n → ℕ}
    {stream : List (Fin n)} {bins : List (List (Fin n))}
    (hcnt : ∀ i : Fin n, bins.flatten.count i = stream.count i)
    (hnd : ∀ b ∈ bins, b.Nodup)
    (hcap : ∀ b ∈ bins, (b.map sz).sum ≤ S) :
    IsQBPPacking (S : ℝ) (fun i ↦ (sz i : ℝ)) stream bins := by
  refine ⟨List.perm_iff_count.mpr hcnt, hnd, ?_⟩
  intro b hb
  have hsum : (b.map (fun i ↦ (sz i : ℝ))).sum = ((b.map sz).sum : ℝ) := by
    have hcomp : b.map (fun i ↦ (sz i : ℝ)) = (b.map sz).map Nat.cast := by
      simp [List.map_map, Function.comp_def]
    rw [hcomp, sum_map_natCast]
  rw [hsum]
  exact Nat.cast_le.mpr (hcap b hb)

private theorem sum_natCast_eq_finset {n : ℕ} (sz : Fin n → ℕ) :
    Finset.univ.sum (fun i : Fin n ↦ (sz i : ℝ)) = (((List.finRange n).map sz).sum : ℝ) := by
  rw [Fin.sum_univ_def]
  have hcomp : (List.finRange n).map (fun i ↦ (sz i : ℝ)) =
      ((List.finRange n).map sz).map Nat.cast := by
    simp [List.map_map, Function.comp_def]
  rw [hcomp, sum_map_natCast]

private theorem sum_map_natCast_real {n : ℕ} (sz : Fin n → ℕ) (l : List (Fin n)) :
    (l.map (fun i ↦ (sz i : ℝ))).sum = ((l.map sz).sum : ℝ) := by
  have hcomp : l.map (fun i ↦ (sz i : ℝ)) = (l.map sz).map Nat.cast := by
    simp [List.map_map, Function.comp_def]
  rw [hcomp, sum_map_natCast]

/-! ## 1. Refutation of Lemma 3.1.1 (`main.tex:363-366`) -/

private def ce1SizesNat : Fin 11 → ℕ
  | ⟨0, _⟩ => 82
  | ⟨1, _⟩ => 80
  | ⟨2, _⟩ => 22
  | ⟨3, _⟩ => 21
  | ⟨4, _⟩ => 20
  | ⟨5, _⟩ => 18
  | ⟨6, _⟩ => 17
  | ⟨7, _⟩ => 12
  | ⟨8, _⟩ => 6
  | ⟨9, _⟩ => 5
  | ⟨10, _⟩ => 2

private abbrev ce1Inst : QBPInstance :=
  mkNatQBPInstance 110 (by omega) 11 ce1SizesNat (by decide) (by decide) (by decide)

private def ce1Opt : List (List (Fin 11)) :=
  [[0, 2, 8], [0, 2, 8], [0, 2, 9], [1, 3, 9], [1, 3, 10], [1, 3, 10],
   [4, 5, 6, 7], [4, 5, 6, 7]]

private theorem getLast_head_congr {α : Type*} {l₁ l₂ : List (List α)} (heq : l₁ = l₂)
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
    (hn₁ : l₁.getLast h₁ ≠ []) (hn₂ : l₂.getLast h₂ ≠ []) :
    (l₁.getLast h₁).head hn₁ = (l₂.getLast h₂).head hn₂ := by
  subst heq; rfl

private theorem ce1_lastBinFirstItem :
    lastBinFirstItem ce1Inst 3 (by decide) (by omega) = (3 : Fin 11) := by
  rw [lastBinFirstItem_eq_head]
  have hpack : ffdqPack ce1Inst 3 = ffdqPackStream 110 ce1SizesNat (qCopies 11 3) := by
    rw [ffdqPack_eq_realStream]
    exact ffdqPackRealStream_natCast 110 ce1SizesNat (qCopies 11 3)
  have hhead : ((ffdqPackStream 110 ce1SizesNat (qCopies 11 3)).getLast (by decide)).head
      (by decide) = (3 : Fin 11) := by decide
  exact (getLast_head_congr hpack _ _ _ _).trans hhead

private theorem ce1_ffdqPackSub :
    ffdqPackSub ce1Inst 3 (by decide) (by omega) =
      [[0, 2, 8], [1, 3, 9, 10], [4, 5, 6, 7, 2, 3], [0, 4, 8, 10], [1, 5, 7],
       [6, 9, 0], [1, 2], [3]] := by
  rw [ffdqPackSub_eq_realStream, subinstanceStream_eq_append, ce1_lastBinFirstItem]
  change ffdqPackRealStream (110 : ℕ) (fun i ↦ (ce1SizesNat i : ℝ))
      (qCopies 11 2 ++ (List.finRange 11).take 4) = _
  rw [ffdqPackRealStream_natCast]
  decide

private theorem ce1_opt_isOptimal :
    IsOptimalQBPPacking ce1Inst.cap ce1Inst.size
      (subinstanceStream ce1Inst 3 (by decide) (by omega)) ce1Opt := by
  rw [isOptimalQBPPacking_iff]
  have hstream : subinstanceStream ce1Inst 3 (by decide) (by omega) =
      qCopies 11 2 ++ (List.finRange 11).take 4 := by
    rw [subinstanceStream_eq_append, ce1_lastBinFirstItem]; rfl
  rw [hstream]
  have hvalid : IsQBPPacking ce1Inst.cap ce1Inst.size
      (qCopies 11 2 ++ (List.finRange 11).take 4) ce1Opt :=
    isQBPPacking_of_nat (by decide) (by decide) (by decide)
  refine ⟨hvalid, le_antisymm ?_ (optBins_le_of_isQBPPacking hvalid)⟩
  obtain ⟨opt, hopt_opt⟩ := exists_optimal_packing (S := ce1Inst.cap) (size := ce1Inst.size)
    (stream := qCopies 11 2 ++ (List.finRange 11).take 4) (fun i _ ↦ ce1Inst.size_le i)
  obtain ⟨hopt, hlen⟩ := isOptimalQBPPacking_iff.mp hopt_opt
  have hvol := hopt.sum_le_mul_length
  have hsum : ((qCopies 11 2 ++ (List.finRange 11).take 4).map ce1Inst.size).sum = 775 := by
    change ((qCopies 11 2 ++ (List.finRange 11).take 4).map
      (fun i ↦ (ce1SizesNat i : ℝ))).sum = 775
    rw [sum_map_natCast_real]
    have hnat : ((qCopies 11 2 ++ (List.finRange 11).take 4).map ce1SizesNat).sum = 775 := by
      decide
    rw [hnat]
    norm_num
  have hcap : ce1Inst.cap = 110 := by change ((110 : ℕ) : ℝ) = 110; norm_num
  rw [hsum, hcap, hlen] at hvol
  have hgt : (7 : ℝ) < (optBins ce1Inst.cap ce1Inst.size
      (qCopies 11 2 ++ (List.finRange 11).take 4) : ℝ) := by linarith
  have hgt' : 7 < optBins ce1Inst.cap ce1Inst.size
      (qCopies 11 2 ++ (List.finRange 11).take 4) := by exact_mod_cast hgt
  have hce1_len : ce1Opt.length = 8 := rfl
  omega

/-- **Explicit counterexample witness to Lemma 3.1.1** (`lem: 2 item in optqa at most 2 and 3 item
in ffdqa`, `main.tex:363-366`, `arXiv:2607.10731`):
there exists a non-degenerate $q$BP instance ($S = 110$, $q = 3$, 11 strictly distinct positive
integer item sizes summing to $285 > 110$, $x = 21 \in (\frac{2}{11}S, S/5]$ with zero items in
$((S - x)/4, S/4]$) and an optimal packing `opt` of $D'_q$ such that:
1. Under `weightHalf S x`, the total weight of 2nd items in $L$-bins of `opt` exceeds the total
   weight of 2nd and 3rd items in $L$-bins of $\mathsf{FFDq}(D'_q)$ by $3/2 > 1 = (q - 1)/2$;
2. Under the paper's own Case (b) weighting function `weightCaseB S x`, the count of positive-weight
   2nd items in $L$-bins of `opt` ($6$) exceeds the count of positive-weight 2nd and 3rd items in
   $L$-bins of $\mathsf{FFDq}(D'_q)$ ($3$) by $3 > 2 = q - 1$, and even deleting any $q - 1 = 2$
   second items from $L$-bins of `opt` leaves weight at least $4/5 > 3/5$. -/
theorem lemma_3_1_1_counterexample :
    ∃ (inst : QBPInstance) (q : ℕ) (hD : 0 < inst.numItems) (hq : 2 ≤ q)
      (opt : List (List (Fin inst.numItems))),
      Function.Injective inst.size ∧
      inst.cap < Finset.univ.sum inst.size ∧
      2 / 11 * inst.cap < lastBinFirstSize inst q hD (by omega) ∧
      lastBinFirstSize inst q hD (by omega) ≤ inst.cap / 5 ∧
      (∀ i : Fin inst.numItems,
        ¬ ((inst.cap - lastBinFirstSize inst q hD (by omega)) / 4 < inst.size i ∧
           inst.size i ≤ inst.cap / 4)) ∧
      IsOptimalQBPPacking inst.cap inst.size (subinstanceStream inst q hD (by omega)) opt ∧
      (let x := lastBinFirstSize inst q hD (by omega)
       let W := weightHalf inst.cap x
       let ffd := ffdqPackSub inst q hD (by omega)
       totalIthWeight W inst.size (lBins inst.cap inst.size ffd) 2 +
         totalIthWeight W inst.size (lBins inst.cap inst.size ffd) 3 +
         ((q - 1 : ℕ) : ℝ) / 2 <
       totalIthWeight W inst.size (lBins inst.cap inst.size opt) 2) ∧
      (let x := lastBinFirstSize inst q hD (by omega)
       let W := weightCaseB inst.cap x
       let ffd := ffdqPackSub inst q hD (by omega)
       totalIthWeight W inst.size (lBins inst.cap inst.size ffd) 2 +
         totalIthWeight W inst.size (lBins inst.cap inst.size ffd) 3 +
         ((q - 1 : ℕ) : ℝ) * (1 / 5) <
       totalIthWeight W inst.size (lBins inst.cap inst.size opt) 2) ∧
      (let x := lastBinFirstSize inst q hD (by omega)
       let ffd := ffdqPackSub inst q hD (by omega)
       ∀ (W : WeightingFunction),
         (∀ z, z < x → W.weight z = 0) →
         (∀ z, x ≤ z → 0 < W.weight z) →
         let _ := Classical.propDecidable
         ((lBins inst.cap inst.size ffd).filter
           (fun b ↦ decide (0 < ithItemWeight W inst.size b 2))).length +
         ((lBins inst.cap inst.size ffd).filter
           (fun b ↦ decide (0 < ithItemWeight W inst.size b 3))).length +
         (q - 1) <
         ((lBins inst.cap inst.size opt).filter
           (fun b ↦ decide (0 < ithItemWeight W inst.size b 2))).length) := by
  have hD : 0 < ce1Inst.numItems := by decide
  have hx : lastBinFirstSize ce1Inst 3 hD (by omega) = 21 := by
    rw [lastBinFirstSize_eq, ce1_lastBinFirstItem]
    change (ce1SizesNat ⟨3, by omega⟩ : ℝ) = 21
    norm_num [ce1SizesNat]
  have hcap : ce1Inst.cap = 110 := by change ((110 : ℕ) : ℝ) = 110; norm_num
  have hlBins_opt : lBins ce1Inst.cap ce1Inst.size ce1Opt =
      [[0, 2, 8], [0, 2, 8], [0, 2, 9], [1, 3, 9], [1, 3, 10], [1, 3, 10]] := by
    change lBins (110 : ℕ) (fun i ↦ (ce1SizesNat i : ℝ)) ce1Opt = _
    rw [lBins_natCast]
    decide
  have hlBins_ffd : lBins ce1Inst.cap ce1Inst.size (ffdqPackSub ce1Inst 3 hD (by omega)) =
      [[0, 2, 8], [1, 3, 9, 10], [0, 4, 8, 10], [1, 5, 7], [6, 9, 0], [1, 2]] := by
    rw [ce1_ffdqPackSub]
    change lBins (110 : ℕ) (fun i ↦ (ce1SizesNat i : ℝ)) _ = _
    rw [lBins_natCast]
    decide
  refine ⟨ce1Inst, 3, hD, by omega, ce1Opt, ?_, ?_, ?_, ?_, ?_, ce1_opt_isOptimal, ?_, ?_, ?_⟩
  · intro i j hij
    have hnat : ce1SizesNat i = ce1SizesNat j := Nat.cast_injective hij
    have hinj : ∀ a b : Fin 11, ce1SizesNat a = ce1SizesNat b → a = b := by decide
    exact hinj i j hnat
  · change ((110 : ℕ) : ℝ) < Finset.univ.sum (fun i : Fin 11 ↦ (ce1SizesNat i : ℝ))
    rw [sum_natCast_eq_finset]
    have hsum : ((List.finRange 11).map ce1SizesNat).sum = 285 := by decide
    rw [hsum]; norm_num
  · rw [hx, hcap]; norm_num
  · rw [hx, hcap]; norm_num
  · intro i
    rw [hx, hcap]
    change ¬ ((110 - 21) / 4 < (ce1SizesNat i : ℝ) ∧ (ce1SizesNat i : ℝ) ≤ 110 / 4)
    have hdec : ∀ k : Fin 11, 4 * ce1SizesNat k ≤ 89 ∨ 110 < 4 * ce1SizesNat k := by decide
    rcases hdec i with h1 | h2
    · intro ⟨hlt, _⟩
      have h1R : (4 * ce1SizesNat i : ℕ) ≤ 89 := h1
      have : (4 : ℝ) * (ce1SizesNat i : ℝ) ≤ 89 := by exact_mod_cast h1R
      linarith
    · intro ⟨_, hle⟩
      have h2R : (110 : ℕ) < 4 * ce1SizesNat i := h2
      have : (110 : ℝ) < (4 : ℝ) * (ce1SizesNat i : ℝ) := by exact_mod_cast h2R
      linarith
  · dsimp only
    rw [hlBins_ffd, hlBins_opt, hx]
    have h110 : ((110 : ℕ) : ℝ) = 110 := by norm_num
    rw [h110]
    simp only [totalIthWeight_cons, totalIthWeight_nil, ithItemWeight_natCast]
    have hval : ∀ z : ℝ, (weightHalf 110 21).weight z =
        let _ := Classical.propDecidable
        if z < 21 then 0 else if z ≤ 110 / 2 then 1 / 2 else 1 := fun z ↦ weightHalf_apply 110 21 z
    norm_num [ce1SizesNat, sortDesc, insertDesc, hval]
  · dsimp only
    rw [hlBins_ffd, hlBins_opt, hx]
    have h110 : ((110 : ℕ) : ℝ) = 110 := by norm_num
    rw [h110]
    simp only [totalIthWeight_cons, totalIthWeight_nil, ithItemWeight_natCast]
    have hval : ∀ z : ℝ, (weightCaseB 110 21).weight z =
        let _ := Classical.propDecidable
        if z < 21 then 0 else if z ≤ 110 / 4 then 1 / 5 else if z ≤ (110 - 21) / 3 then 4 / 15
        else if z ≤ 110 / 3 then 1 / 3 else if z ≤ (110 - 21) / 2 then 2 / 5
        else if z ≤ 110 / 2 then 1 / 2 else 1 := fun z ↦ weightCaseB_apply 110 21 z
    norm_num [ce1SizesNat, sortDesc, insertDesc, hval]
  · dsimp only
    intro W hW0 hWpos
    rw [hlBins_ffd, hlBins_opt]
    rw [hx] at hW0 hWpos
    have h22 : 0 < W.weight (22 : ℝ) := hWpos 22 (by norm_num)
    have h21 : 0 < W.weight (21 : ℝ) := hWpos 21 (by norm_num)
    have h20 : W.weight (20 : ℝ) = 0 := hW0 20 (by norm_num)
    have h18 : W.weight (18 : ℝ) = 0 := hW0 18 (by norm_num)
    have h17 : W.weight (17 : ℝ) = 0 := hW0 17 (by norm_num)
    have h12 : W.weight (12 : ℝ) = 0 := hW0 12 (by norm_num)
    have h6 : W.weight (6 : ℝ) = 0 := hW0 6 (by norm_num)
    have h5 : W.weight (5 : ℝ) = 0 := hW0 5 (by norm_num)
    have hsort : ∀ (b : List (Fin 11)) (k : ℕ),
        ithItemWeight W ce1Inst.size b (k + 1) =
          match (sortDesc (b.map ce1SizesNat))[k]? with
          | some m => W.weight (m : ℝ)
          | none => 0 := fun b k ↦ ithItemWeight_natCast W ce1SizesNat b k
    simp only [List.filter_cons, List.filter_nil, hsort]
    have hpos22 : @decide (0 < W.weight (22 : ℝ)) (Classical.propDecidable _) = true :=
      decide_eq_true h22
    have hpos21 : @decide (0 < W.weight (21 : ℝ)) (Classical.propDecidable _) = true :=
      decide_eq_true h21
    have hneg20 : @decide (0 < W.weight (20 : ℝ)) (Classical.propDecidable _) = false :=
      decide_eq_false (by linarith)
    have hneg18 : @decide (0 < W.weight (18 : ℝ)) (Classical.propDecidable _) = false :=
      decide_eq_false (by linarith)
    have hneg17 : @decide (0 < W.weight (17 : ℝ)) (Classical.propDecidable _) = false :=
      decide_eq_false (by linarith)
    have hneg12 : @decide (0 < W.weight (12 : ℝ)) (Classical.propDecidable _) = false :=
      decide_eq_false (by linarith)
    have hneg6 : @decide (0 < W.weight (6 : ℝ)) (Classical.propDecidable _) = false :=
      decide_eq_false (by linarith)
    have hneg5 : @decide (0 < W.weight (5 : ℝ)) (Classical.propDecidable _) = false :=
      decide_eq_false (by linarith)
    have hneg0 : @decide (0 < (0 : ℝ)) (Classical.propDecidable _) = false :=
      decide_eq_false (by norm_num)
    have hev : ∀ (b : List (Fin 11)) (k : ℕ) (m : ℕ),
        (sortDesc (b.map ce1SizesNat))[k]? = some m →
        (match (sortDesc (b.map ce1SizesNat))[k]? with
          | some r => W.weight (r : ℝ)
          | none => 0) = W.weight (m : ℝ) := fun b k m hm ↦ by rw [hm]
    have hnone : ∀ (b : List (Fin 11)) (k : ℕ),
        (sortDesc (b.map ce1SizesNat))[k]? = none →
        (match (sortDesc (b.map ce1SizesNat))[k]? with
          | some r => W.weight (r : ℝ)
          | none => 0) = 0 := fun b k hm ↦ by rw [hm]
    rw [hev [0, 2, 8] 1 22 (by decide), hev [1, 3, 9, 10] 1 21 (by decide),
      hev [0, 4, 8, 10] 1 20 (by decide), hev [1, 5, 7] 1 18 (by decide),
      hev [6, 9, 0] 1 17 (by decide), hev [1, 2] 1 22 (by decide),
      hev [0, 2, 8] 2 6 (by decide), hev [1, 3, 9, 10] 2 5 (by decide),
      hev [0, 4, 8, 10] 2 6 (by decide), hev [1, 5, 7] 2 12 (by decide),
      hev [6, 9, 0] 2 5 (by decide), hnone [1, 2] 2 (by decide),
      hev [0, 2, 9] 1 22 (by decide), hev [1, 3, 9] 1 21 (by decide),
      hev [1, 3, 10] 1 21 (by decide)]
    simp only [Nat.cast_ofNat, hpos22, hpos21, hneg20, hneg18, hneg17, hneg12, hneg6, hneg5, hneg0,
      Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
    omega

/-- **Refutation of Lemma 3.1.1 (weight-excess bound)** (`main.tex:363-366`, `arXiv:2607.10731`):
it is false that for every $q$BP instance with $x > \frac{2}{11}S$, every optimal packing of
$D'_q$, and every weighting function assigning $0$ below $x$, the total weight of 2nd items in
$L$-bins of `opt` exceeds that of 2nd and 3rd items in $L$-bins of $\mathsf{FFDq}(D'_q)$ by at
most $(q - 1) / 2$. -/
theorem not_lemma_3_1_1_weight :
    ¬ (∀ (inst : QBPInstance) (q : ℕ) (hD : 0 < inst.numItems) (hq : 1 ≤ q)
      (opt : List (List (Fin inst.numItems))) (W : WeightingFunction),
      2 / 11 * inst.cap < lastBinFirstSize inst q hD hq →
      IsOptimalQBPPacking inst.cap inst.size (subinstanceStream inst q hD hq) opt →
      (∀ z, z < lastBinFirstSize inst q hD hq → W.weight z = 0) →
      totalIthWeight W inst.size (lBins inst.cap inst.size opt) 2 ≤
        totalIthWeight W inst.size (lBins inst.cap inst.size (ffdqPackSub inst q hD hq)) 2 +
        totalIthWeight W inst.size (lBins inst.cap inst.size (ffdqPackSub inst q hD hq)) 3 +
        ((q - 1 : ℕ) : ℝ) / 2) := by
  intro hclaim
  obtain ⟨inst, q, hD, hq, opt, _, _, hx, _, _, hopt, hviol, _, _⟩ := lemma_3_1_1_counterexample
  have hle := hclaim inst q hD (by omega) opt
    (weightHalf inst.cap (lastBinFirstSize inst q hD (by omega))) hx hopt
    (fun z hz ↦ by rw [weightHalf_apply]; simp [hz])
  linarith

/-- **Refutation of Lemma 3.1.1 (exception-count bound)** (`main.tex:363-366`, `arXiv:2607.10731`):
it is false that at most $q - 1$ positive-weight 2nd items in $L$-bins of `opt` fail to be matched
by positive-weight 2nd and 3rd items in $L$-bins of $\mathsf{FFDq}(D'_q)$, even for strictly
distinct positive integer sizes inside Case (b) and under `weightCaseB`. -/
theorem not_lemma_3_1_1_count :
    ¬ (∀ (inst : QBPInstance) (q : ℕ) (hD : 0 < inst.numItems) (hq : 1 ≤ q)
      (opt : List (List (Fin inst.numItems))) (W : WeightingFunction),
      2 / 11 * inst.cap < lastBinFirstSize inst q hD hq →
      IsOptimalQBPPacking inst.cap inst.size (subinstanceStream inst q hD hq) opt →
      (∀ z, z < lastBinFirstSize inst q hD hq → W.weight z = 0) →
      (∀ z, lastBinFirstSize inst q hD hq ≤ z → 0 < W.weight z) →
      let _ := Classical.propDecidable
      ((lBins inst.cap inst.size opt).filter
          (fun b ↦ decide (0 < ithItemWeight W inst.size b 2))).length ≤
        ((lBins inst.cap inst.size (ffdqPackSub inst q hD hq)).filter
          (fun b ↦ decide (0 < ithItemWeight W inst.size b 2))).length +
        ((lBins inst.cap inst.size (ffdqPackSub inst q hD hq)).filter
          (fun b ↦ decide (0 < ithItemWeight W inst.size b 3))).length +
        (q - 1)) := by
  intro hclaim
  obtain ⟨inst, q, hD, hq, opt, _, _, hx, hx2, _, hopt, _, _, hcnt⟩ := lemma_3_1_1_counterexample
  have hW0 : ∀ z, z < lastBinFirstSize inst q hD (by omega) →
      (weightCaseB inst.cap (lastBinFirstSize inst q hD (by omega))).weight z = 0 := fun z hz ↦ by
    rw [weightCaseB_apply]; simp [hz]
  have hWpos : ∀ z, lastBinFirstSize inst q hD (by omega) ≤ z →
      0 < (weightCaseB inst.cap (lastBinFirstSize inst q hD (by omega))).weight z := fun z hz ↦ by
    rw [weightCaseB_apply]
    simp only [not_lt.mpr hz, ↓reduceIte]
    split_ifs <;> norm_num
  have hle := hclaim inst q hD (by omega) opt
    (weightCaseB inst.cap (lastBinFirstSize inst q hD (by omega))) hx hopt hW0 hWpos
  have hlt := hcnt (weightCaseB inst.cap (lastBinFirstSize inst q hD (by omega))) hW0 hWpos
  omega

/-! ## 2. Refutation of Proposition 3.1.1, Case (A2) (`main.tex:506-509`) -/

private def ce2SizesNat : Fin 6 → ℕ
  | ⟨0, _⟩ => 12
  | ⟨1, _⟩ => 10
  | ⟨2, _⟩ => 5
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 3
  | ⟨5, _⟩ => 2

private abbrev ce2Inst : QBPInstance :=
  mkNatQBPInstance 15 (by omega) 6 ce2SizesNat (by decide) (by decide) (by decide)

private def ce2Opt : List (List (Fin 6)) :=
  [[0, 4], [0, 5], [1, 2], [1, 3]]

/-- **Refutation of Proposition 3.1.1, Case (A2)** (`main.tex:506-509`, `arXiv:2607.10731`):
when $x > S / 2$ and $q \ge 2$, $\mathsf{FFDq}(D'_q) = \mathsf{OPT}(D'_q)$ fails. For $S = 15$,
$q = 2$, $D = [12, 10, 5, 4, 3, 2]$ ($x = 10 > 15 / 2$), $\mathsf{FFDq}(D'_2) = 5$ whereas
$\mathsf{OPT}(D'_2) = 4$. -/
theorem not_case_A2_eq :
    (∃ (inst : QBPInstance) (q : ℕ) (hD : 0 < inst.numItems) (hq : 2 ≤ q),
      Function.Injective inst.size ∧
      inst.cap < Finset.univ.sum inst.size ∧
      inst.cap / 2 < lastBinFirstSize inst q hD (by omega) ∧
      ffdqBinsSub inst q hD (by omega) = 5 ∧
      optBins inst.cap inst.size (subinstanceStream inst q hD (by omega)) = 4) ∧
    ¬ (∀ (inst : QBPInstance) (q : ℕ) (hD : 0 < inst.numItems) (hq : 1 ≤ q),
      inst.cap / 2 < lastBinFirstSize inst q hD hq →
      ffdqBinsSub inst q hD hq = optBins inst.cap inst.size (subinstanceStream inst q hD hq)) := by
  have hD : 0 < ce2Inst.numItems := by decide
  have hlast : lastBinFirstItem ce2Inst 2 hD (by omega) = (1 : Fin 6) := by
    rw [lastBinFirstItem_eq_head]
    have hpack : ffdqPack ce2Inst 2 = ffdqPackStream 15 ce2SizesNat (qCopies 6 2) := by
      rw [ffdqPack_eq_realStream]
      exact ffdqPackRealStream_natCast 15 ce2SizesNat (qCopies 6 2)
    have hhead : ((ffdqPackStream 15 ce2SizesNat (qCopies 6 2)).getLast (by decide)).head
        (by decide) = (1 : Fin 6) := by decide
    exact (getLast_head_congr hpack _ _ _ _).trans hhead
  have hx : lastBinFirstSize ce2Inst 2 hD (by omega) = 10 := by
    rw [lastBinFirstSize_eq, hlast]
    change (ce2SizesNat (1 : Fin 6) : ℝ) = 10
    norm_num [ce2SizesNat]
  have hcap : ce2Inst.cap = 15 := by change ((15 : ℕ) : ℝ) = 15; norm_num
  have hstream : subinstanceStream ce2Inst 2 hD (by omega) =
      qCopies 6 1 ++ (List.finRange 6).take 2 := by
    rw [subinstanceStream_eq_append, hlast]; rfl
  have hffd_eq : ffdqBinsSub ce2Inst 2 hD (by omega) = 5 := by
    rw [ffdqBinsSub_eq_length, ffdqPackSub_eq_realStream, hstream]
    change (ffdqPackRealStream (15 : ℕ) (fun i ↦ (ce2SizesNat i : ℝ))
      (qCopies 6 1 ++ (List.finRange 6).take 2)).length = 5
    rw [ffdqPackRealStream_natCast]
    decide
  have hopt_eq :
      optBins ce2Inst.cap ce2Inst.size (subinstanceStream ce2Inst 2 hD (by omega)) = 4 := by
    rw [hstream]
    apply le_antisymm
    · have hvalid : IsQBPPacking ce2Inst.cap ce2Inst.size
          (qCopies 6 1 ++ (List.finRange 6).take 2) ce2Opt :=
        isQBPPacking_of_nat (by decide) (by decide) (by decide)
      exact optBins_le_of_isQBPPacking hvalid
    · -- Every bin holds at most one large item (`size > 15/2`), and `stream` has 4 large items.
      obtain ⟨opt, hopt_opt⟩ := exists_optimal_packing (S := ce2Inst.cap) (size := ce2Inst.size)
        (stream := qCopies 6 1 ++ (List.finRange 6).take 2) (fun i _ ↦ ce2Inst.size_le i)
      obtain ⟨hopt, hlen⟩ := isOptimalQBPPacking_iff.mp hopt_opt
      have hlarge_bin : ∀ b ∈ opt,
          (b.filter (fun i : Fin 6 ↦ decide (i.val ≤ 1))).length ≤ 1 := by
        intro b hb
        by_contra hgt
        have h2 : 2 ≤ (b.filter (fun i : Fin 6 ↦ decide (i.val ≤ 1))).length := by omega
        match hf : b.filter (fun i : Fin 6 ↦ decide (i.val ≤ 1)) with
        | [] => rw [hf] at h2; simp at h2
        | [_] => rw [hf] at h2; simp at h2
        | i₁ :: i₂ :: rest =>
          have hsub : [i₁, i₂] <+ b := by
            have hsub1 : [i₁, i₂] <+ i₁ :: i₂ :: rest :=
              List.Sublist.cons_cons i₁ (List.Sublist.cons_cons i₂ (List.nil_sublist rest))
            rw [← hf] at hsub1
            exact hsub1.trans (List.filter_sublist)
          have hsum_le : (([i₁, i₂]).map ce2Inst.size).sum ≤ (b.map ce2Inst.size).sum := by
            have haux : ∀ {l₁ l₂ : List (Fin 6)}, l₁ <+ l₂ →
                (l₁.map ce2Inst.size).sum ≤ (l₂.map ce2Inst.size).sum := by
              intro l₁ l₂ hs
              induction hs with
              | slnil => simp
              | cons a _ ih =>
                simp only [List.map_cons, List.sum_cons]
                linarith [ce2Inst.size_pos a]
              | cons_cons a _ ih =>
                simp only [List.map_cons, List.sum_cons]
                linarith
            exact haux hsub
          have hm1 : i₁.val ≤ 1 := by
            have h := (List.mem_filter.mp (hf ▸ List.mem_cons_self)).2
            exact of_decide_eq_true h
          have hm2 : i₂.val ≤ 1 := by
            have h := (List.mem_filter.mp (hf ▸ List.mem_cons_of_mem _ List.mem_cons_self)).2
            exact of_decide_eq_true h
          have hge10 : ∀ i : Fin 6, i.val ≤ 1 → (10 : ℝ) ≤ ce2Inst.size i := by
            intro i hi
            have hnat : 10 ≤ ce2SizesNat i := by
              have hdec : ∀ k : Fin 6, k.val ≤ 1 → 10 ≤ ce2SizesNat k := by decide
              exact hdec i hi
            exact Nat.cast_le.mpr hnat
          have hsum_ge : (20 : ℝ) ≤ (([i₁, i₂]).map ce2Inst.size).sum := by
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            linarith [hge10 i₁ hm1, hge10 i₂ hm2]
          have hcap_b := hopt.sum_le b hb
          linarith
      have htot_large : (opt.flatten.filter (fun i : Fin 6 ↦ decide (i.val ≤ 1))).length = 4 := by
        rw [(hopt.perm.filter _).length_eq]
        decide
      have hsum_filt : ∀ bs : List (List (Fin 6)),
          (∀ b ∈ bs, (b.filter (fun i : Fin 6 ↦ decide (i.val ≤ 1))).length ≤ 1) →
          (bs.flatten.filter (fun i : Fin 6 ↦ decide (i.val ≤ 1))).length ≤ bs.length := by
        intro bs hbs
        induction bs with
        | nil => simp
        | cons b bs ih =>
          simp only [List.flatten_cons, List.filter_append, List.length_append, List.length_cons]
          have hb := hbs b List.mem_cons_self
          have ht := ih fun c hc ↦ hbs c (List.mem_cons_of_mem _ hc)
          omega
      have h4 := hsum_filt opt hlarge_bin
      omega
  have hwit : ∃ (inst : QBPInstance) (q : ℕ) (hD : 0 < inst.numItems) (hq : 2 ≤ q),
      Function.Injective inst.size ∧
      inst.cap < Finset.univ.sum inst.size ∧
      inst.cap / 2 < lastBinFirstSize inst q hD (by omega) ∧
      ffdqBinsSub inst q hD (by omega) = 5 ∧
      optBins inst.cap inst.size (subinstanceStream inst q hD (by omega)) = 4 := by
    refine ⟨ce2Inst, 2, hD, by omega, ?_, ?_, ?_, hffd_eq, hopt_eq⟩
    · intro i j hij
      have hnat : ce2SizesNat i = ce2SizesNat j := Nat.cast_injective hij
      have hinj : ∀ a b : Fin 6, ce2SizesNat a = ce2SizesNat b → a = b := by decide
      exact hinj i j hnat
    · change ((15 : ℕ) : ℝ) < Finset.univ.sum (fun i : Fin 6 ↦ (ce2SizesNat i : ℝ))
      rw [sum_natCast_eq_finset]
      have hsum : ((List.finRange 6).map ce2SizesNat).sum = 36 := by decide
      rw [hsum]; norm_num
    · rw [hx, hcap]; norm_num
  refine ⟨hwit, ?_⟩
  intro hclaim
  have heq := hclaim ce2Inst 2 hD (by omega) (by rw [hx, hcap]; norm_num)
  omega

/-! ## 3. Refutation of Proposition 3.1.1, Case (A3), Table 2 P1 (`main.tex:531-559`) -/

private def ce3SizesNat : Fin 21 → ℕ := fun _ ↦ 40

private abbrev ce3Inst : QBPInstance :=
  mkNatQBPInstance 100 (by omega) 21 ce3SizesNat (by decide) (by decide) (by decide)

/-- **Refutation of Proposition 3.1.1, Case (A3), Table 2 P1** (`main.tex:531-559`,
`arXiv:2607.10731`):
assigning weight $1/3$ to items in $(S/3, x]$ (Table 2, `main.tex:539`) violates Property P1
($\overline{W}^* \ge \mathsf{FFDq}(D'_q) - 3q$). For $S = 100$, $q = 2$, $D = [40]^{21}$,
we have $x = 40 \in (100/3, 50]$, $\mathsf{FFDq}(D'_2) = 21$, and
$\overline{W}^* = 41/3 < 15 = 21 - 3 \cdot 2$. -/
theorem not_case_A3_table2_P1 :
    (∃ (inst : QBPInstance) (q : ℕ) (hD : 0 < inst.numItems) (hq : 2 ≤ q),
      inst.cap < Finset.univ.sum inst.size ∧
      inst.cap / 3 < lastBinFirstSize inst q hD (by omega) ∧
      lastBinFirstSize inst q hD (by omega) ≤ inst.cap / 2 ∧
      wBar (weightCaseA3Table2 inst.cap (lastBinFirstSize inst q hD (by omega)))
        inst.cap inst.size (ffdqPackSub inst q hD (by omega)) <
        (ffdqBinsSub inst q hD (by omega) : ℝ) - 3 * (q : ℝ)) ∧
    ¬ (∀ (inst : QBPInstance) (q : ℕ) (hD : 0 < inst.numItems) (hq : 1 ≤ q),
      inst.cap / 3 < lastBinFirstSize inst q hD hq →
      lastBinFirstSize inst q hD hq ≤ inst.cap / 2 →
      (ffdqBinsSub inst q hD hq : ℝ) - 3 * (q : ℝ) ≤
        wBar (weightCaseA3Table2 inst.cap (lastBinFirstSize inst q hD hq))
          inst.cap inst.size (ffdqPackSub inst q hD hq)) := by
  have hD : 0 < ce3Inst.numItems := by decide
  have hlast : lastBinFirstItem ce3Inst 2 hD (by omega) = (19 : Fin 21) := by
    rw [lastBinFirstItem_eq_head]
    have hpack : ffdqPack ce3Inst 2 = ffdqPackStream 100 ce3SizesNat (qCopies 21 2) := by
      rw [ffdqPack_eq_realStream]
      exact ffdqPackRealStream_natCast 100 ce3SizesNat (qCopies 21 2)
    have hhead : ((ffdqPackStream 100 ce3SizesNat (qCopies 21 2)).getLast (by decide)).head
        (by decide) = (19 : Fin 21) := by decide
    exact (getLast_head_congr hpack _ _ _ _).trans hhead
  have hx : lastBinFirstSize ce3Inst 2 hD (by omega) = 40 := by
    rw [lastBinFirstSize_eq, hlast]
    change (ce3SizesNat (19 : Fin 21) : ℝ) = 40
    norm_num [ce3SizesNat]
  have hcap : ce3Inst.cap = 100 := by change ((100 : ℕ) : ℝ) = 100; norm_num
  have hstream : subinstanceStream ce3Inst 2 hD (by omega) =
      qCopies 21 1 ++ (List.finRange 21).take 20 := by
    rw [subinstanceStream_eq_append, hlast]; rfl
  have hffd_len : ffdqBinsSub ce3Inst 2 hD (by omega) = 21 := by
    rw [ffdqBinsSub_eq_length, ffdqPackSub_eq_realStream, hstream]
    change (ffdqPackRealStream (100 : ℕ) (fun i ↦ (ce3SizesNat i : ℝ))
      (qCopies 21 1 ++ (List.finRange 21).take 20)).length = 21
    rw [ffdqPackRealStream_natCast]
    decide
  have hpack_valid : IsQBPPacking ce3Inst.cap ce3Inst.size
      (subinstanceStream ce3Inst 2 hD (by omega)) (ffdqPackSub ce3Inst 2 hD (by omega)) := by
    rw [ffdqPackSub_eq_realStream]
    exact isQBPPacking_ffdqPackRealStream fun i _ ↦ ce3Inst.size_le i
  have hw_all : binsWeight (weightCaseA3Table2 ce3Inst.cap 40) ce3Inst.size
      (ffdqPackSub ce3Inst 2 hD (by omega)) = 41 / 3 := by
    rw [binsWeight_eq_streamWeight hpack_valid, streamWeight_eq_sum, hstream]
    have hlen41 : (qCopies 21 1 ++ (List.finRange 21).take 20).length = 41 := by decide
    have hitem : ∀ i : Fin 21,
        (weightCaseA3Table2 ce3Inst.cap 40).weight (ce3Inst.size i) = 1 / 3 := by
      intro i
      rw [hcap, weightCaseA3Table2_apply]
      change (let _ := Classical.propDecidable
        if (40 : ℝ) ≤ 100 / 3 then 0 else if (40 : ℝ) ≤ 40 then 1 / 3 else if (40 : ℝ) ≤ 100 / 2
        then 1 / 2 else 1) = 1 / 3
      norm_num
    have hconst : ∀ l : List (Fin 21),
        (l.map (fun i ↦ (weightCaseA3Table2 ce3Inst.cap 40).weight (ce3Inst.size i))).sum =
          (l.length : ℝ) * (1 / 3) := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.map_cons, List.sum_cons, hitem a, ih, List.length_cons]
        push_cast
        linarith
    rw [hconst, hlen41]
    norm_num
  have hno_lBins : lBins ce3Inst.cap ce3Inst.size (ffdqPackSub ce3Inst 2 hD (by omega)) = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro b hb
    obtain ⟨_, hL⟩ := mem_lBins_iff.mp hb
    rw [isLBin_iff, hcap] at hL
    obtain ⟨i, _, hgt⟩ := hL
    change (100 : ℝ) / 2 < (40 : ℝ) at hgt
    linarith
  have hwbar : wBar (weightCaseA3Table2 ce3Inst.cap (lastBinFirstSize ce3Inst 2 hD (by omega)))
      ce3Inst.cap ce3Inst.size (ffdqPackSub ce3Inst 2 hD (by omega)) = 41 / 3 := by
    rw [wBar_eq, hx, hno_lBins, totalIthWeight_nil, totalIthWeight_nil, hw_all]
    norm_num
  have hviol : wBar (weightCaseA3Table2 ce3Inst.cap (lastBinFirstSize ce3Inst 2 hD (by omega)))
      ce3Inst.cap ce3Inst.size (ffdqPackSub ce3Inst 2 hD (by omega)) <
      (ffdqBinsSub ce3Inst 2 hD (by omega) : ℝ) - 3 * (2 : ℕ) := by
    rw [hwbar, hffd_len]; norm_num
  refine ⟨⟨ce3Inst, 2, hD, by omega, ?_, ?_, ?_, hviol⟩, ?_⟩
  · change ((100 : ℕ) : ℝ) < Finset.univ.sum (fun i : Fin 21 ↦ (ce3SizesNat i : ℝ))
    rw [sum_natCast_eq_finset]
    have hsum : ((List.finRange 21).map ce3SizesNat).sum = 840 := by decide
    rw [hsum]; norm_num
  · rw [hx, hcap]; norm_num
  · rw [hx, hcap]; norm_num
  · intro hclaim
    have hle := hclaim ce3Inst 2 hD (by omega) (by rw [hx, hcap]; norm_num)
      (by rw [hx, hcap]; norm_num)
    linarith

/-! ## 4. Refutation of Case (a) P1 light-bin count (`main.tex:623`) -/

private def ce4SizesNat : Fin 11 → ℕ
  | ⟨0, _⟩ => 690
  | ⟨1, _⟩ => 540
  | ⟨2, _⟩ => 372
  | ⟨3, _⟩ => 370
  | ⟨4, _⟩ => 340
  | ⟨5, _⟩ => 320
  | ⟨6, _⟩ => 300
  | ⟨7, _⟩ => 224
  | ⟨8, _⟩ => 222
  | ⟨9, _⟩ => 220
  | ⟨10, _⟩ => 110

private abbrev ce4Inst : QBPInstance :=
  mkNatQBPInstance 1100 (by omega) 11 ce4SizesNat (by decide) (by decide) (by decide)

/-- **Refutation of Case (a) P1 light-bin count** (`main.tex:623`, `arXiv:2607.10731`):
the claim that at most $2(q - 1) + 2 = 2q$ bins of $\mathsf{FFDq}(D'_q)$ have `weightCaseA` weight
strictly less than $1$ fails for $S = 1100$, $q = 4$,
$D = [690, 540, 372, 370, 340, 320, 300, 224, 222, 220, 110]$, where $x = 320 \in (S/4, S/3]$
and $10 > 8 = 2q$ bins (all non-$L$-bins) have weight $< 1$. -/
theorem not_case_a_at_most_two_q_light_bins :
    (∃ (inst : QBPInstance) (q : ℕ) (hD : 0 < inst.numItems) (hq : 2 ≤ q),
      Function.Injective inst.size ∧
      inst.cap < Finset.univ.sum inst.size ∧
      inst.cap / 4 < lastBinFirstSize inst q hD (by omega) ∧
      lastBinFirstSize inst q hD (by omega) ≤ inst.cap / 3 ∧
      let _ := Classical.propDecidable
      2 * q < ((ffdqPackSub inst q hD (by omega)).filter
        (fun b ↦ decide
          (binWeight (weightCaseA inst.cap (lastBinFirstSize inst q hD (by omega)))
            inst.size b < 1))).length) ∧
    ¬ (∀ (inst : QBPInstance) (q : ℕ) (hD : 0 < inst.numItems) (hq : 1 ≤ q),
      inst.cap / 4 < lastBinFirstSize inst q hD hq →
      lastBinFirstSize inst q hD hq ≤ inst.cap / 3 →
      let _ := Classical.propDecidable
      ((ffdqPackSub inst q hD hq).filter
        (fun b ↦ decide
          (binWeight (weightCaseA inst.cap (lastBinFirstSize inst q hD hq))
            inst.size b < 1))).length ≤ 2 * q) := by
  have hD : 0 < ce4Inst.numItems := by decide
  have hlast : lastBinFirstItem ce4Inst 4 hD (by omega) = (5 : Fin 11) := by
    rw [lastBinFirstItem_eq_head]
    have hpack : ffdqPack ce4Inst 4 = ffdqPackStream 1100 ce4SizesNat (qCopies 11 4) := by
      rw [ffdqPack_eq_realStream]
      exact ffdqPackRealStream_natCast 1100 ce4SizesNat (qCopies 11 4)
    have hhead : ((ffdqPackStream 1100 ce4SizesNat (qCopies 11 4)).getLast (by decide)).head
        (by decide) = (5 : Fin 11) := by decide
    exact (getLast_head_congr hpack _ _ _ _).trans hhead
  have hx : lastBinFirstSize ce4Inst 4 hD (by omega) = 320 := by
    rw [lastBinFirstSize_eq, hlast]
    change (ce4SizesNat (5 : Fin 11) : ℝ) = 320
    norm_num [ce4SizesNat]
  have hcap : ce4Inst.cap = 1100 := by change ((1100 : ℕ) : ℝ) = 1100; norm_num
  have hsub : ffdqPackSub ce4Inst 4 hD (by omega) =
      [[0, 2], [1, 3, 10], [4, 5, 6, 10], [7, 8, 9, 2], [0, 3], [1, 4, 9],
       [5, 6, 7, 8], [0, 2], [1, 3, 10], [4, 5, 6], [7, 8, 9, 2], [0, 3], [1, 4], [5]] := by
    rw [ffdqPackSub_eq_realStream, subinstanceStream_eq_append, hlast]
    change ffdqPackRealStream (1100 : ℕ) (fun i ↦ (ce4SizesNat i : ℝ))
      (qCopies 11 3 ++ (List.finRange 11).take 6) = _
    rw [ffdqPackRealStream_natCast]
    decide
  have hwt_item : ∀ i : Fin 11,
      (weightCaseA ce4Inst.cap 320).weight (ce4Inst.size i) =
        if i.val = 0 then 1
        else if i.val = 1 then 1 / 2
        else if i.val ≤ 5 then 1 / 3
        else 0 := by
    intro i
    rw [hcap, weightCaseA_apply]
    change (let _ := Classical.propDecidable
      if (ce4SizesNat i : ℝ) < 320 then 0
      else if (ce4SizesNat i : ℝ) ≤ (1100 - 320) / 2 then 1 / 3
      else if (ce4SizesNat i : ℝ) ≤ 1100 / 2 then 1 / 2 else 1) = _
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩
    | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ =>
      norm_num [ce4SizesNat]
  let score4 : Fin 11 → ℕ :=
    fun i ↦ if i.val = 0 then 6 else if i.val = 1 then 3 else if i.val ≤ 5 then 2 else 0
  have hwt_lt : ∀ b : List (Fin 11),
      (b.map score4).sum < 6 →
      binWeight (weightCaseA ce4Inst.cap 320) ce4Inst.size b < 1 := by
    intro b hnat
    have h6 : ∀ l : List (Fin 11), 6 * binWeight (weightCaseA ce4Inst.cap 320) ce4Inst.size l =
        ((l.map score4).sum : ℝ) := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        have ha : 6 * (weightCaseA ce4Inst.cap 320).weight (ce4Inst.size a) = (score4 a : ℝ) := by
          rw [hwt_item a]
          dsimp only [score4]
          split_ifs <;> norm_num
        rw [binWeight_cons, List.map_cons, List.sum_cons, Nat.cast_add]
        linarith
    have h6b : 6 * binWeight (weightCaseA ce4Inst.cap 320) ce4Inst.size b ≤ 5 := by
      rw [h6 b]
      exact_mod_cast (show (b.map score4).sum ≤ 5 by omega)
    linarith
  have hgt8 :
      let _ := Classical.propDecidable
      2 * 4 < ((ffdqPackSub ce4Inst 4 hD (by omega)).filter
        (fun b ↦ decide
          (binWeight (weightCaseA ce4Inst.cap (lastBinFirstSize ce4Inst 4 hD (by omega)))
            ce4Inst.size b < 1))).length := by
    dsimp only
    rw [hsub]
    have hfilt_eq : ∀ (bs : List (List (Fin 11))) (p q : List (Fin 11) → Bool),
        (∀ b ∈ bs, p b = true → q b = true) →
        (bs.filter p).length ≤ (bs.filter q).length := by
      intro bs p q hpq
      induction bs with
      | nil => simp
      | cons b bs ih =>
        have ht := ih fun c hc ↦ hpq c (List.mem_cons_of_mem _ hc)
        cases hp : p b with
        | false =>
          simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
          cases hq : q b <;> simp <;> omega
        | true =>
          have hq := hpq b List.mem_cons_self hp
          simp only [List.filter_cons, hp, hq, ↓reduceIte, List.length_cons]
          omega
    have hten : (([[0, 2], [1, 3, 10], [4, 5, 6, 10], [7, 8, 9, 2], [0, 3], [1, 4, 9],
        [5, 6, 7, 8], [0, 2], [1, 3, 10], [4, 5, 6], [7, 8, 9, 2], [0, 3], [1, 4], [5]] :
        List (List (Fin 11))).filter (fun b ↦ decide ((b.map score4).sum < 6))).length = 10 := by
      decide
    have hle := hfilt_eq [[0, 2], [1, 3, 10], [4, 5, 6, 10], [7, 8, 9, 2], [0, 3], [1, 4, 9],
        [5, 6, 7, 8], [0, 2], [1, 3, 10], [4, 5, 6], [7, 8, 9, 2], [0, 3], [1, 4], [5]]
      (fun b ↦ decide ((b.map score4).sum < 6))
      (fun b ↦ @decide (binWeight (weightCaseA ce4Inst.cap
        (lastBinFirstSize ce4Inst 4 hD (by omega))) ce4Inst.size b < 1) (Classical.propDecidable _))
      (fun b _ h1 ↦ decide_eq_true (by rw [hx]; exact hwt_lt b (of_decide_eq_true h1)))
    exact lt_of_lt_of_le (by omega) hle
  refine ⟨⟨ce4Inst, 4, hD, by omega, ?_, ?_, ?_, ?_, hgt8⟩, ?_⟩
  · intro i j hij
    have hnat : ce4SizesNat i = ce4SizesNat j := Nat.cast_injective hij
    have hinj : ∀ a b : Fin 11, ce4SizesNat a = ce4SizesNat b → a = b := by decide
    exact hinj i j hnat
  · change ((1100 : ℕ) : ℝ) < Finset.univ.sum (fun i : Fin 11 ↦ (ce4SizesNat i : ℝ))
    rw [sum_natCast_eq_finset]
    have hsum : ((List.finRange 11).map ce4SizesNat).sum = 3708 := by decide
    rw [hsum]; norm_num
  · rw [hx, hcap]; norm_num
  · rw [hx, hcap]; norm_num
  · intro hclaim
    have hle := hclaim ce4Inst 4 hD (by omega) (by rw [hx, hcap]; norm_num)
      (by rw [hx, hcap]; norm_num)
    omega

/-! ## 5. Refutation of Case (b) P1 per-bin weight bound (`main.tex:672`) -/

private def ce5SizesNat : Fin 11 → ℕ
  | ⟨0, _⟩ => 86
  | ⟨1, _⟩ => 36
  | ⟨2, _⟩ => 22
  | ⟨3, _⟩ => 21
  | ⟨4, _⟩ => 20
  | ⟨5, _⟩ => 17
  | ⟨6, _⟩ => 15
  | ⟨7, _⟩ => 12
  | ⟨8, _⟩ => 10
  | ⟨9, _⟩ => 8
  | ⟨10, _⟩ => 4

private abbrev ce5Inst : QBPInstance :=
  mkNatQBPInstance 110 (by omega) 11 ce5SizesNat (by decide) (by decide) (by decide)

/-- **Refutation of Case (b) P1 per-bin weight bound** (`main.tex:672`, `arXiv:2607.10731`):
the claim that except for at most $q - 1$ bins and the last bin, every bin of $\mathsf{FFDq}(D'_q)$
has `weightCaseB` weight at least $16/25$, fails for $S = 110$, $q = 3$,
$D = [86, 36, 22, 21, 20, 17, 15, 12, 10, 8, 4]$ ($x = 21 \in (\frac{2}{11}S, S/5]$, zero items
in $((S - x)/4, S/4]$), where $3 > 2 = q - 1$ non-last bins have weight strictly below $16/25$
(weights $8/15$, $8/15$, and $1/3$). -/
theorem not_case_b_bin_weight_ge_16_25 :
    (∃ (inst : QBPInstance) (q : ℕ) (hD : 0 < inst.numItems) (hq : 2 ≤ q),
      Function.Injective inst.size ∧
      inst.cap < Finset.univ.sum inst.size ∧
      2 / 11 * inst.cap < lastBinFirstSize inst q hD (by omega) ∧
      lastBinFirstSize inst q hD (by omega) ≤ inst.cap / 5 ∧
      (∀ i : Fin inst.numItems,
        ¬ ((inst.cap - lastBinFirstSize inst q hD (by omega)) / 4 < inst.size i ∧
           inst.size i ≤ inst.cap / 4)) ∧
      let _ := Classical.propDecidable
      q - 1 < ((ffdqPackSub inst q hD (by omega)).dropLast.filter
        (fun b ↦ decide
          (binWeight (weightCaseB inst.cap (lastBinFirstSize inst q hD (by omega)))
            inst.size b < 16 / 25))).length) ∧
    ¬ (∀ (inst : QBPInstance) (q : ℕ) (hD : 0 < inst.numItems) (hq : 1 ≤ q),
      2 / 11 * inst.cap < lastBinFirstSize inst q hD hq →
      lastBinFirstSize inst q hD hq ≤ inst.cap / 5 →
      (∀ i : Fin inst.numItems,
        ¬ ((inst.cap - lastBinFirstSize inst q hD hq) / 4 < inst.size i ∧
           inst.size i ≤ inst.cap / 4)) →
      let _ := Classical.propDecidable
      ((ffdqPackSub inst q hD hq).dropLast.filter
        (fun b ↦ decide
          (binWeight (weightCaseB inst.cap (lastBinFirstSize inst q hD hq))
            inst.size b < 16 / 25))).length ≤ q - 1) := by
  have hD : 0 < ce5Inst.numItems := by decide
  have hlast : lastBinFirstItem ce5Inst 3 hD (by omega) = (3 : Fin 11) := by
    rw [lastBinFirstItem_eq_head]
    have hpack : ffdqPack ce5Inst 3 = ffdqPackStream 110 ce5SizesNat (qCopies 11 3) := by
      rw [ffdqPack_eq_realStream]
      exact ffdqPackRealStream_natCast 110 ce5SizesNat (qCopies 11 3)
    have hhead : ((ffdqPackStream 110 ce5SizesNat (qCopies 11 3)).getLast (by decide)).head
        (by decide) = (3 : Fin 11) := by decide
    exact (getLast_head_congr hpack _ _ _ _).trans hhead
  have hx : lastBinFirstSize ce5Inst 3 hD (by omega) = 21 := by
    rw [lastBinFirstSize_eq, hlast]
    change (ce5SizesNat (3 : Fin 11) : ℝ) = 21
    norm_num [ce5SizesNat]
  have hcap : ce5Inst.cap = 110 := by change ((110 : ℕ) : ℝ) = 110; norm_num
  have hsub : ffdqPackSub ce5Inst 3 hD (by omega) =
      [[0, 2], [1, 3, 4, 5, 6], [7, 8, 9, 10, 1, 2, 5], [0, 3],
       [4, 6, 7, 8, 9, 10, 1], [0, 2], [3]] := by
    rw [ffdqPackSub_eq_realStream, subinstanceStream_eq_append, hlast]
    change ffdqPackRealStream (110 : ℕ) (fun i ↦ (ce5SizesNat i : ℝ))
      (qCopies 11 2 ++ (List.finRange 11).take 4) = _
    rw [ffdqPackRealStream_natCast]
    decide
  have hwt_item : ∀ i : Fin 11,
      (weightCaseB ce5Inst.cap 21).weight (ce5Inst.size i) =
        if i.val = 0 then 1
        else if i.val = 1 then 1 / 3
        else if i.val ≤ 3 then 1 / 5
        else 0 := by
    intro i
    rw [hcap, weightCaseB_apply]
    change (let _ := Classical.propDecidable
      if (ce5SizesNat i : ℝ) < 21 then 0
      else if (ce5SizesNat i : ℝ) ≤ 110 / 4 then 1 / 5
      else if (ce5SizesNat i : ℝ) ≤ (110 - 21) / 3 then 4 / 15
      else if (ce5SizesNat i : ℝ) ≤ 110 / 3 then 1 / 3
      else if (ce5SizesNat i : ℝ) ≤ (110 - 21) / 2 then 2 / 5
      else if (ce5SizesNat i : ℝ) ≤ 110 / 2 then 1 / 2 else 1) = _
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩
    | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ =>
      norm_num [ce5SizesNat]
  let score5 : Fin 11 → ℕ :=
    fun i ↦ if i.val = 0 then 15 else if i.val = 1 then 5 else if i.val ≤ 3 then 3 else 0
  have hwt_lt : ∀ b : List (Fin 11),
      (b.map score5).sum ≤ 9 →
      binWeight (weightCaseB ce5Inst.cap 21) ce5Inst.size b < 16 / 25 := by
    intro b hnat
    have h15 : ∀ l : List (Fin 11), 15 * binWeight (weightCaseB ce5Inst.cap 21) ce5Inst.size l =
        ((l.map score5).sum : ℝ) := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        have ha : 15 * (weightCaseB ce5Inst.cap 21).weight (ce5Inst.size a) = (score5 a : ℝ) := by
          rw [hwt_item a]
          dsimp only [score5]
          split_ifs <;> norm_num
        rw [binWeight_cons, List.map_cons, List.sum_cons, Nat.cast_add]
        linarith
    have h15b : 15 * binWeight (weightCaseB ce5Inst.cap 21) ce5Inst.size b ≤ 9 := by
      rw [h15 b]
      exact_mod_cast hnat
    have hdiv : binWeight (weightCaseB ce5Inst.cap 21) ce5Inst.size b ≤ 9 / 15 :=
      (le_div_iff₀' (by norm_num : (0 : ℝ) < 15)).mpr h15b
    have hlt : (9 : ℝ) / 15 < 16 / 25 := by norm_num
    exact lt_of_le_of_lt hdiv hlt
  have hgap : ∀ i : Fin 11,
      ¬ ((ce5Inst.cap - lastBinFirstSize ce5Inst 3 hD (by omega)) / 4 < ce5Inst.size i ∧
         ce5Inst.size i ≤ ce5Inst.cap / 4) := by
    intro i
    rw [hx, hcap]
    change ¬ ((110 - 21) / 4 < (ce5SizesNat i : ℝ) ∧ (ce5SizesNat i : ℝ) ≤ 110 / 4)
    have hdec : ∀ k : Fin 11, 4 * ce5SizesNat k ≤ 89 ∨ 110 < 4 * ce5SizesNat k := by decide
    rcases hdec i with h1 | h2
    · intro ⟨hlt, _⟩
      have : (4 : ℝ) * (ce5SizesNat i : ℝ) ≤ 89 := by exact_mod_cast h1
      linarith
    · intro ⟨_, hle⟩
      have : (110 : ℝ) < (4 : ℝ) * (ce5SizesNat i : ℝ) := by exact_mod_cast h2
      linarith
  have hgt2 :
      let _ := Classical.propDecidable
      3 - 1 < ((ffdqPackSub ce5Inst 3 hD (by omega)).dropLast.filter
        (fun b ↦ decide
          (binWeight (weightCaseB ce5Inst.cap (lastBinFirstSize ce5Inst 3 hD (by omega)))
            ce5Inst.size b < 16 / 25))).length := by
    dsimp only
    rw [hsub]
    have hfilt_eq : ∀ (bs : List (List (Fin 11))) (p q : List (Fin 11) → Bool),
        (∀ b ∈ bs, p b = true → q b = true) →
        (bs.filter p).length ≤ (bs.filter q).length := by
      intro bs p q hpq
      induction bs with
      | nil => simp
      | cons b bs ih =>
        have ht := ih fun c hc ↦ hpq c (List.mem_cons_of_mem _ hc)
        cases hp : p b with
        | false =>
          simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
          cases hq : q b <;> simp <;> omega
        | true =>
          have hq := hpq b List.mem_cons_self hp
          simp only [List.filter_cons, hp, hq, ↓reduceIte, List.length_cons]
          omega
    have hdrop : ([[0, 2], [1, 3, 4, 5, 6], [7, 8, 9, 10, 1, 2, 5], [0, 3],
        [4, 6, 7, 8, 9, 10, 1], [0, 2], [3]] : List (List (Fin 11))).dropLast =
        [[0, 2], [1, 3, 4, 5, 6], [7, 8, 9, 10, 1, 2, 5], [0, 3],
        [4, 6, 7, 8, 9, 10, 1], [0, 2]] := rfl
    rw [hdrop]
    have hthree : (([[0, 2], [1, 3, 4, 5, 6], [7, 8, 9, 10, 1, 2, 5], [0, 3],
        [4, 6, 7, 8, 9, 10, 1], [0, 2]] : List (List (Fin 11))).filter
        (fun b ↦ decide ((b.map score5).sum ≤ 9))).length = 3 := by decide
    have hle := hfilt_eq [[0, 2], [1, 3, 4, 5, 6], [7, 8, 9, 10, 1, 2, 5], [0, 3],
        [4, 6, 7, 8, 9, 10, 1], [0, 2]]
      (fun b ↦ decide ((b.map score5).sum ≤ 9))
      (fun b ↦ @decide (binWeight (weightCaseB ce5Inst.cap
        (lastBinFirstSize ce5Inst 3 hD (by omega))) ce5Inst.size b < 16 / 25)
        (Classical.propDecidable _))
      (fun b _ h1 ↦ decide_eq_true (by rw [hx]; exact hwt_lt b (of_decide_eq_true h1)))
    exact lt_of_lt_of_le (by omega) hle
  refine ⟨⟨ce5Inst, 3, hD, by omega, ?_, ?_, ?_, ?_, hgap, hgt2⟩, ?_⟩
  · intro i j hij
    have hnat : ce5SizesNat i = ce5SizesNat j := Nat.cast_injective hij
    have hinj : ∀ a b : Fin 11, ce5SizesNat a = ce5SizesNat b → a = b := by decide
    exact hinj i j hnat
  · change ((110 : ℕ) : ℝ) < Finset.univ.sum (fun i : Fin 11 ↦ (ce5SizesNat i : ℝ))
    rw [sum_natCast_eq_finset]
    have hsum : ((List.finRange 11).map ce5SizesNat).sum = 251 := by decide
    rw [hsum]; norm_num
  · rw [hx, hcap]; norm_num
  · rw [hx, hcap]; norm_num
  · intro hclaim
    have hle := hclaim ce5Inst 3 hD (by omega) (by rw [hx, hcap]; norm_num)
      (by rw [hx, hcap]; norm_num) hgap
    omega

end Papers.arxiv_2607_10731
